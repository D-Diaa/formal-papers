/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Enum

/-!
# Removing Limit Positions from Well-Ordered Sets and Enumerator Shift Bounds

This module develops order-type dichotomies and enumerator shift bounds in `namespace Ordinal`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) when removing limit or
prelimit positions from well-ordered sets:

1. **Ordinal positions of prelimit and limit elements**:
   We relate `Order.IsSuccPrelimit` (elements without an immediate predecessor, corresponding to
   ordinal rank $0$ or a nonzero limit ordinal) and `Order.IsSuccLimit` (non-minimal elements
   without an immediate predecessor, corresponding to nonzero limit ordinal ranks) on any
   well-ordered type `[LinearOrder α] [WellFoundedLT α]` directly to `Ordinal.typein`.

2. **Removing prelimit and limit positions**:
   On subsets `S : Set X` of a well-ordered linear order, we prove exact order-type dichotomies:
   `typeLT S = typeLT S'` when `typeLT S` is a limit ordinal and `typeLT S = typeLT S' + 1`
   otherwise (unconditionally on `S.Nonempty` for `Ordinal.removePrelimits`, and for infinite
   `ω ≤ typeLT S` alongside the finite invariance law `typeLT S < ω → removeLimits S = S` for
   `Ordinal.removeLimits`).

3. **Enumerator shift bounds**:
   We evaluate `Ordinal.enumOrd` on successor and non-limit ordinals, establish shift bounds under
   removing finite sets (`enumOrd (U \ F) α ≤ enumOrd U (α + F.card)`), deduce
   `enumOrd S α < α + ω` whenever `S` contains all successor ordinals outside a finite set, and
   show that strictly monotone maps commute with `enumOrd`.

## Main definitions

* `Ordinal.removePrelimits`: subset of `S : Set X` retaining elements without prelimit rank
  (elements covering an immediate predecessor in `S`).
* `Ordinal.removeLimits`: subset of `S : Set X` retaining elements without nonzero limit rank
  (the minimum element, when present, and all successor elements of `S`).

## Main results

* `Ordinal.typein_eq_zero_iff_isMin`, `Ordinal.isSuccPrelimit_typein_iff`,
  `Ordinal.isSuccLimit_typein_iff`: equivalence between minimal, prelimit, and limit ordinal ranks
  and order-theoretic minimal, prelimit, and limit elements in a well-order.
* `Ordinal.typeLT_removePrelimits_dichotomy`, `Ordinal.removeLimits_eq_self_of_lt_omega0`,
  `Ordinal.typeLT_removeLimits_dichotomy`: exact order-type laws for `Ordinal.removePrelimits` and
  `Ordinal.removeLimits`.
* `Ordinal.enumOrd_not_isSuccPrelimit`, `Ordinal.enumOrd_not_isSuccLimit`,
  `Ordinal.enumOrd_diff_singleton_le_add_one`, `Ordinal.enumOrd_diff_finset_le_add_card`,
  `Ordinal.enumOrd_lt_add_omega0_of_not_isSuccPrelimit_diff_subset`,
  `Ordinal.enumOrd_image_of_strictMono`: enumerator formulas and shift bounds.

## References

* W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, Warsaw, 1958.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003, Chapter 2 (Ordinal
  Numbers), `ISBN 978-3-540-44085-7`, `doi:10.1007/3-540-44761-x`.

## Tags

set theory, ordinals, well-ordered sets, limit ordinals, enumerator
-/

public section

noncomputable section

open Order Set
open scoped Ordinal

universe u

namespace Ordinal

/-! ### 1. Ordinal positions and removing prelimit or limit elements from well-orders -/

section RemoveLimits

/-- In a well-ordered type `α`, an element `x` has ordinal position `0` if and only if `x` is
minimal in `α`. -/
theorem typein_eq_zero_iff_isMin {α : Type u} [LinearOrder α] [WellFoundedLT α] (x : α) :
    typein (· < · : α → α → Prop) x = 0 ↔ IsMin x := by
  rw [← type_Iio_lt, type_eq_zero_iff_isEmpty, isEmpty_subtype, isMin_iff_forall_not_lt]
  rfl

/-- In a well-ordered type `α`, the ordinal position `typein (· < ·) x` is a successor-prelimit
ordinal ($0$ or a limit ordinal) if and only if `x` is a successor-prelimit element of `α` (has no
immediate predecessor). -/
theorem isSuccPrelimit_typein_iff {α : Type u} [LinearOrder α] [WellFoundedLT α] (x : α) :
    IsSuccPrelimit (typein (· < · : α → α → Prop) x) ↔ IsSuccPrelimit x := by
  rw [← type_Iio_lt, isSuccPrelimit_type_lt_iff, isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  constructor
  · intro h y hyx
    obtain ⟨⟨z, hzx⟩, hyz⟩ := exists_gt (⟨y, hyx⟩ : Set.Iio x)
    exact ⟨z, hyz, hzx⟩
  · intro h
    refine ⟨fun ⟨y, hyx⟩ ↦ ?_⟩
    obtain ⟨z, hyz, hzx⟩ := h y hyx
    exact ⟨⟨z, hzx⟩, hyz⟩

/-- In a well-ordered type `α`, the ordinal position `typein (· < ·) x` is a nonzero limit ordinal
(`IsSuccLimit`) if and only if `x` is a successor-limit element of `α` (neither minimal nor covered
by any element). -/
theorem isSuccLimit_typein_iff {α : Type u} [LinearOrder α] [WellFoundedLT α] (x : α) :
    IsSuccLimit (typein (· < · : α → α → Prop) x) ↔ IsSuccLimit x := by
  rw [Ordinal.isSuccLimit_iff, Order.isSuccLimit_iff, ne_eq, typein_eq_zero_iff_isMin,
    isSuccPrelimit_typein_iff]

/-- The subset obtained from `S : Set X` by removing all elements at successor-prelimit positions
($0$ and nonzero limit positions in the induced order on `S`), keeping precisely the elements of
`S` that cover an immediate predecessor in `S`. -/
@[expose]
def removePrelimits {X : Type u} [Preorder X] (S : Set X) : Set X :=
  Subtype.val '' {x : S | ¬ IsSuccPrelimit x}

/-- Definitional unfolding of `Ordinal.removePrelimits`. -/
lemma removePrelimits_def {X : Type u} [Preorder X] (S : Set X) :
    removePrelimits S = Subtype.val '' {x : S | ¬ IsSuccPrelimit x} := by
  rfl

/-- Membership characterization for `Ordinal.removePrelimits`. -/
theorem mem_removePrelimits_iff {X : Type u} [Preorder X] {S : Set X} {x : X} :
    x ∈ removePrelimits S ↔ ∃ hx : x ∈ S, ¬ IsSuccPrelimit (⟨x, hx⟩ : S) := by
  simp only [removePrelimits, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
    exists_eq_right]

/-- Every element of `removePrelimits S` belongs to `S`. -/
theorem removePrelimits_subset {X : Type u} [Preorder X] (S : Set X) :
    removePrelimits S ⊆ S := by
  rintro x ⟨⟨_, hx⟩, _, rfl⟩
  exact hx

/-- Characterization of `removePrelimits S` via ordinal positions `typein` in `S`. -/
theorem mem_removePrelimits_iff_typein {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} {x : X} :
    x ∈ removePrelimits S ↔
      ∃ hx : x ∈ S, ¬ IsSuccPrelimit (typein (· < · : S → S → Prop) ⟨x, hx⟩) := by
  simp only [mem_removePrelimits_iff, isSuccPrelimit_typein_iff]

/-- Characterization of `removePrelimits S` by existence of an immediate predecessor in `S`. -/
theorem mem_removePrelimits_iff_exists_covBy {X : Type u} [LinearOrder X] {S : Set X} {x : X} :
    x ∈ removePrelimits S ↔
      x ∈ S ∧ ∃ y ∈ S, y < x ∧ ∀ z ∈ S, y < z → ¬ z < x := by
  rw [mem_removePrelimits_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    rw [not_isSuccPrelimit_iff] at hnot
    obtain ⟨⟨y, hy⟩, hcov⟩ := hnot
    refine ⟨hx, y, hy, hcov.lt, fun z hz hyz hzx ↦ ?_⟩
    exact hcov.2 (show (⟨y, hy⟩ : S) < ⟨z, hz⟩ from hyz) (show (⟨z, hz⟩ : S) < ⟨x, hx⟩ from hzx)
  · rintro ⟨hx, y, hy, hyx, hcov⟩
    refine ⟨hx, not_isSuccPrelimit_iff.mpr ⟨⟨y, hy⟩, hyx, fun {z} hyz hzx ↦ hcov z.1 z.2 hyz hzx⟩⟩

/-- The subset obtained from `S : Set X` by removing all elements at nonzero limit positions
(`IsSuccLimit` in the induced order on `S`), keeping the minimum element (when present) and all
successor elements of `S`. -/
@[expose]
def removeLimits {X : Type u} [Preorder X] (S : Set X) : Set X :=
  Subtype.val '' {x : S | ¬ IsSuccLimit x}

/-- Definitional unfolding of `Ordinal.removeLimits`. -/
lemma removeLimits_def {X : Type u} [Preorder X] (S : Set X) :
    removeLimits S = Subtype.val '' {x : S | ¬ IsSuccLimit x} := by
  rfl

/-- Membership characterization for `Ordinal.removeLimits`. -/
theorem mem_removeLimits_iff {X : Type u} [Preorder X] {S : Set X} {x : X} :
    x ∈ removeLimits S ↔ ∃ hx : x ∈ S, ¬ IsSuccLimit (⟨x, hx⟩ : S) := by
  simp only [removeLimits, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
    exists_eq_right]

/-- Every element of `removeLimits S` belongs to `S`. -/
theorem removeLimits_subset {X : Type u} [Preorder X] (S : Set X) :
    removeLimits S ⊆ S := by
  rintro x ⟨⟨_, hx⟩, _, rfl⟩
  exact hx

/-- Every element retained in `removePrelimits S` is also retained in `removeLimits S`. -/
theorem removePrelimits_subset_removeLimits {X : Type u} [Preorder X] (S : Set X) :
    removePrelimits S ⊆ removeLimits S := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, fun h ↦ hy h.isSuccPrelimit, rfl⟩

/-- Characterization of `removeLimits S` via ordinal positions `typein` in `S`. -/
theorem mem_removeLimits_iff_typein {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} {x : X} :
    x ∈ removeLimits S ↔
      ∃ hx : x ∈ S, ¬ IsSuccLimit (typein (· < · : S → S → Prop) ⟨x, hx⟩) := by
  simp only [mem_removeLimits_iff, isSuccLimit_typein_iff]

/-- Order isomorphism between a subset `T : Set S` of a subtype `S : Set X` and its ambient image
`Subtype.val '' T : Set X`. -/
private def subtypeImageOrderIso {X : Type u} [Preorder X] (S : Set X) (T : Set S) :
    T ≃o (Subtype.val '' T : Set X) where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  invFun y := ⟨⟨y.1, by obtain ⟨z, _, hEq⟩ := y.2; exact hEq ▸ z.2⟩, by
    obtain ⟨z, hz, hEq⟩ := y.2
    have hmem : y.1 ∈ S := hEq ▸ z.2
    have hz' : (⟨y.1, hmem⟩ : S) = z := Subtype.ext hEq.symm
    simpa only [hz'] using hz⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma typeLT_removePrelimits_eq_subtype {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (S : Set X) :
    typeLT (removePrelimits S) = typeLT {x : S | ¬ IsSuccPrelimit x} :=
  (type_eq.mpr ⟨(subtypeImageOrderIso S {x : S | ¬ IsSuccPrelimit x}).toRelIsoLT⟩).symm

private lemma typeLT_removeLimits_eq_subtype {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (S : Set X) :
    typeLT (removeLimits S) = typeLT {x : S | ¬ IsSuccLimit x} :=
  (type_eq.mpr ⟨(subtypeImageOrderIso S {x : S | ¬ IsSuccLimit x}).toRelIsoLT⟩).symm

private lemma pred_add_one_of_not_isSuccLimit {o : Ordinal.{u}} (hne : o ≠ 0)
    (ho : ¬ IsSuccLimit o) : Ordinal.pred o + 1 = o := by
  have hnp : ¬ IsSuccPrelimit o := fun hp ↦ ho ⟨isMin_iff_eq_bot.not.mpr hne, hp⟩
  simpa only [succ_eq_add_one] using succ_pred_eq_iff_not_isSuccPrelimit.mpr hnp

private lemma omega0_le_pred_of_not_lt_omega0 {o : Ordinal.{u}} (hω : ¬ o < ω)
    (hsp : Ordinal.pred o + 1 = o) : ω ≤ Ordinal.pred o := by
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : Ordinal.pred o + 1 < ω := by
    simpa only [succ_eq_add_one] using isSuccLimit_omega0.succ_lt hlt
  exact hω (hsp ▸ hlt')

/-- Order isomorphism from `Set.Iio β` onto `{x : α | ¬ IsSuccPrelimit x}` when
`∀ o : Ordinal, o + 1 < typeLT α ↔ o < β`. -/
private def iioOrderIsoNotIsSuccPrelimit {α : Type u} [LinearOrder α]
    [WellFoundedLT α] {β : Ordinal.{u}} (hβ : ∀ o : Ordinal.{u}, o + 1 < typeLT α ↔ o < β) :
    Set.Iio β ≃o {x : α | ¬ IsSuccPrelimit x} where
  toFun o := ⟨enum (α := α) (· < ·) ⟨o.1 + 1, (hβ o.1).mpr (Set.mem_Iio.mp o.2)⟩, by
    change ¬ IsSuccPrelimit _
    rw [← isSuccPrelimit_typein_iff, typein_enum, ← succ_eq_add_one]
    exact not_isSuccPrelimit_succ o.1⟩
  invFun x := ⟨Ordinal.pred (typein (· < · : α → α → Prop) x.1), by
    change _ < β
    rw [← hβ, ← succ_eq_add_one,
      succ_pred_eq_iff_not_isSuccPrelimit.mpr ((isSuccPrelimit_typein_iff x.1).not.mpr x.2)]
    exact typein_lt_type (· < ·) x.1⟩
  left_inv o := by
    ext
    simp only [typein_enum, pred_add_one]
  right_inv x := by
    ext1
    have hx : ¬ IsSuccPrelimit (typein (· < · : α → α → Prop) x.1) :=
      (isSuccPrelimit_typein_iff x.1).not.mpr x.2
    have hsp : Ordinal.pred (typein (· < · : α → α → Prop) x.1) + 1 =
        typein (· < · : α → α → Prop) x.1 := by
      simpa only [succ_eq_add_one] using succ_pred_eq_iff_not_isSuccPrelimit.mpr hx
    calc enum (α := α) (· < ·) ⟨Ordinal.pred (typein (· < · : α → α → Prop) x.1) + 1, _⟩
        = enum (α := α) (· < ·)
            ⟨typein (· < · : α → α → Prop) x.1, typein_lt_type (· < · : α → α → Prop) x.1⟩ := by
          congr 1; exact Subtype.ext hsp
      _ = x.1 := enum_typein (· < · : α → α → Prop) x.1
  map_rel_iff' := by
    intro a b
    change enum (α := α) (· < ·) ⟨a.1 + 1, (hβ a.1).mpr (Set.mem_Iio.mp a.2)⟩ ≤
        enum (α := α) (· < ·) ⟨b.1 + 1, (hβ b.1).mpr (Set.mem_Iio.mp b.2)⟩ ↔ a ≤ b
    rw [← not_lt, enum_lt_enum (r := (· < · : α → α → Prop))]
    change ¬ (b.1 + 1 < a.1 + 1) ↔ a ≤ b
    rw [not_lt, ← succ_eq_add_one, ← succ_eq_add_one, succ_le_succ_iff, Subtype.coe_le_coe]

/-- If `typeLT α` is a successor-limit ordinal, removing all successor-prelimit elements from `α`
preserves the order type `typeLT α`. -/
theorem typeLT_not_isSuccPrelimit_of_isSuccLimit {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (h : IsSuccLimit (typeLT α)) :
    typeLT {x : α | ¬ IsSuccPrelimit x} = typeLT α := by
  have hβ : ∀ o : Ordinal.{u}, o + 1 < typeLT α ↔ o < typeLT α := fun o ↦
    ⟨(lt_add_one o).trans, fun ho ↦ by simpa only [succ_eq_add_one] using h.succ_lt ho⟩
  have hIso := (ToType.mk.symm.trans (iioOrderIsoNotIsSuccPrelimit hβ)).toRelIsoLT
  exact (type_eq.mpr ⟨hIso⟩).symm.trans (type_toType (typeLT α))

/-- If `α` is a nonempty well-ordered type whose order type `typeLT α` is not a successor-limit
ordinal, then `typeLT α = typeLT {x : α | ¬ IsSuccPrelimit x} + 1`. -/
theorem typeLT_not_isSuccPrelimit_add_one {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [Nonempty α] (h : ¬ IsSuccLimit (typeLT α)) :
    typeLT α = typeLT {x : α | ¬ IsSuccPrelimit x} + 1 := by
  set p := Ordinal.pred (typeLT α)
  have hpred : p + 1 = typeLT α :=
    pred_add_one_of_not_isSuccLimit (type_ne_zero_iff_nonempty.mpr ‹Nonempty α›) h
  have hβ : ∀ o : Ordinal.{u}, o + 1 < typeLT α ↔ o < p := by
    intro o
    rw [← hpred, ← succ_eq_add_one, ← succ_eq_add_one, succ_lt_succ_iff]
  have hIso := (ToType.mk.symm.trans (iioOrderIsoNotIsSuccPrelimit hβ)).toRelIsoLT
  have hEq : typeLT {x : α | ¬ IsSuccPrelimit x} = p :=
    (type_eq.mpr ⟨hIso⟩).symm.trans (type_toType p)
  rw [hEq, hpred]

/-- If `typeLT S` is a successor-limit ordinal, `removePrelimits S` has the same order type as
`S`. -/
theorem typeLT_removePrelimits_of_isSuccLimit {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (h : IsSuccLimit (typeLT S)) :
    typeLT (removePrelimits S) = typeLT S := by
  rw [typeLT_removePrelimits_eq_subtype, typeLT_not_isSuccPrelimit_of_isSuccLimit h]

/-- If `S` is nonempty and `typeLT S` is not a successor-limit ordinal, then
`typeLT S = typeLT (removePrelimits S) + 1`. -/
theorem typeLT_removePrelimits_add_one {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (hS : S.Nonempty) (h : ¬ IsSuccLimit (typeLT S)) :
    typeLT S = typeLT (removePrelimits S) + 1 := by
  have : Nonempty S := hS.to_subtype
  rw [typeLT_removePrelimits_eq_subtype]
  exact typeLT_not_isSuccPrelimit_add_one h

/-- Order-type dichotomy for `removePrelimits S` on any nonempty well-ordered subset `S : Set X`:
either `typeLT S` is a limit ordinal and `typeLT (removePrelimits S) = typeLT S`, or `typeLT S` is
not a limit ordinal and `typeLT S = typeLT (removePrelimits S) + 1`. -/
theorem typeLT_removePrelimits_dichotomy {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (hS : S.Nonempty) :
    (IsSuccLimit (typeLT S) ∧ typeLT (removePrelimits S) = typeLT S) ∨
      (¬ IsSuccLimit (typeLT S) ∧ typeLT S = typeLT (removePrelimits S) + 1) := by
  by_cases h : IsSuccLimit (typeLT S)
  · exact Or.inl ⟨h, typeLT_removePrelimits_of_isSuccLimit h⟩
  · exact Or.inr ⟨h, typeLT_removePrelimits_add_one hS h⟩

/-- Auxiliary map enumerating ordinals that are not nonzero limit ordinals (`¬ IsSuccLimit`):
identity below `ω`, and `o ↦ o + 1` at and above `ω`. -/
private def nonLimitEnum (o : Ordinal.{u}) : Ordinal.{u} :=
  if o < ω then o else o + 1

private lemma strictMono_nonLimitEnum : StrictMono nonLimitEnum.{u} := by
  intro a b hab
  simp only [nonLimitEnum]
  split_ifs with ha hb hb
  · exact hab
  · exact ha.trans_le ((not_lt.mp hb).trans le_self_add)
  · exact absurd (hab.trans hb) ha
  · rw [← succ_eq_add_one, ← succ_eq_add_one, succ_lt_succ_iff]
    exact hab

private lemma not_isSuccLimit_of_lt_omega0 {o : Ordinal.{u}} (ho : o < ω) : ¬ IsSuccLimit o := by
  intro hlim
  exact ho.not_ge (omega0_le_of_isSuccLimit hlim)

private lemma not_isSuccLimit_nonLimitEnum (o : Ordinal.{u}) : ¬ IsSuccLimit (nonLimitEnum o) := by
  simp only [nonLimitEnum]
  split_ifs with ho
  · exact not_isSuccLimit_of_lt_omega0 ho
  · rw [← succ_eq_add_one]
    exact fun h ↦ not_isSuccPrelimit_succ o h.isSuccPrelimit

private lemma nonLimitEnum_inv_eq {o : Ordinal.{u}} (ho : ¬ IsSuccLimit o) :
    nonLimitEnum (if o < ω then o else Ordinal.pred o) = o := by
  by_cases hω : o < ω
  · simp only [hω, ↓reduceIte, nonLimitEnum]
  · have hne : o ≠ 0 := (omega0_pos.trans_le (not_lt.mp hω)).ne'
    have hsp : Ordinal.pred o + 1 = o := pred_add_one_of_not_isSuccLimit hne ho
    have hpred_ge : ω ≤ Ordinal.pred o := omega0_le_pred_of_not_lt_omega0 hω hsp
    simp only [hω, ↓reduceIte, nonLimitEnum, not_lt.mpr hpred_ge, hsp]

private lemma range_nonLimitEnum :
    Set.range nonLimitEnum.{u} = {o : Ordinal.{u} | ¬ IsSuccLimit o} := by
  ext o
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ not_isSuccLimit_nonLimitEnum a, fun ho ↦ ?_⟩
  exact ⟨if o < ω then o else Ordinal.pred o, nonLimitEnum_inv_eq ho⟩

/-- When `typeLT S < ω`, `S` has no nonzero limit positions, so `removeLimits S = S`. -/
theorem removeLimits_eq_self_of_lt_omega0 {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (hS : typeLT S < ω) :
    removeLimits S = S := by
  apply Subset.antisymm (removeLimits_subset S)
  intro x hx
  rw [mem_removeLimits_iff_typein]
  exact ⟨hx, not_isSuccLimit_of_lt_omega0 ((typein_lt_type (· < ·) ⟨x, hx⟩).trans hS)⟩

/-- When `typeLT S < ω`, removing nonzero limit positions leaves the order type unchanged. -/
theorem typeLT_removeLimits_of_lt_omega0 {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (hS : typeLT S < ω) :
    typeLT (removeLimits S) = typeLT S := by
  rw [removeLimits_eq_self_of_lt_omega0 hS]

/-- Order isomorphism from `Set.Iio β` onto `{x : α | ¬ IsSuccLimit x}` when
`∀ o : Ordinal, nonLimitEnum o < typeLT α ↔ o < β`. -/
private def iioOrderIsoNotIsSuccLimit {α : Type u} [LinearOrder α]
    [WellFoundedLT α] {β : Ordinal.{u}}
    (hβ : ∀ o : Ordinal.{u}, nonLimitEnum o < typeLT α ↔ o < β) :
    Set.Iio β ≃o {x : α | ¬ IsSuccLimit x} where
  toFun o :=
    ⟨enum (α := α) (· < ·) ⟨nonLimitEnum o.1, (hβ o.1).mpr (Set.mem_Iio.mp o.2)⟩, by
      change ¬ IsSuccLimit _
      rw [← isSuccLimit_typein_iff, typein_enum]
      exact not_isSuccLimit_nonLimitEnum o.1⟩
  invFun x :=
    let y := typein (· < · : α → α → Prop) x.1
    ⟨if y < ω then y else Ordinal.pred y, by
      change (if y < ω then y else Ordinal.pred y) < β
      rw [← hβ, nonLimitEnum_inv_eq ((isSuccLimit_typein_iff x.1).not.mpr x.2)]
      exact typein_lt_type (· < ·) x.1⟩
  left_inv o := by
    ext
    simp only [typein_enum]
    by_cases hω : o.1 < ω
    · simp only [nonLimitEnum, hω, ↓reduceIte]
    · have h1 : ¬ (o.1 + 1 < ω) := fun hlt ↦ hω ((lt_add_one o.1).trans hlt)
      simp only [nonLimitEnum, hω, ↓reduceIte, h1, pred_add_one]
  right_inv x := by
    ext1
    set y := typein (· < · : α → α → Prop) x.1
    have hy : ¬ IsSuccLimit y := (isSuccLimit_typein_iff x.1).not.mpr x.2
    have hEq : nonLimitEnum (if y < ω then y else Ordinal.pred y) = y := nonLimitEnum_inv_eq hy
    calc enum (α := α) (· < ·) ⟨nonLimitEnum (if y < ω then y else Ordinal.pred y), _⟩
        = enum (α := α) (· < ·)
            ⟨y, typein_lt_type (· < · : α → α → Prop) x.1⟩ := by
          congr 1; exact Subtype.ext hEq
      _ = x.1 := enum_typein (· < · : α → α → Prop) x.1
  map_rel_iff' := by
    intro a b
    change enum (α := α) (· < ·) ⟨nonLimitEnum a.1, (hβ a.1).mpr (Set.mem_Iio.mp a.2)⟩ ≤
        enum (α := α) (· < ·) ⟨nonLimitEnum b.1, (hβ b.1).mpr (Set.mem_Iio.mp b.2)⟩ ↔ a ≤ b
    rw [← not_lt, enum_lt_enum (r := (· < · : α → α → Prop))]
    change ¬ (nonLimitEnum b.1 < nonLimitEnum a.1) ↔ a ≤ b
    rw [not_lt, strictMono_nonLimitEnum.le_iff_le, Subtype.coe_le_coe]

/-- If `typeLT α` is a successor-limit ordinal, removing all nonzero-limit elements from `α`
preserves the order type `typeLT α`. -/
theorem typeLT_not_isSuccLimit_of_isSuccLimit {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (h : IsSuccLimit (typeLT α)) :
    typeLT {x : α | ¬ IsSuccLimit x} = typeLT α := by
  have hβ : ∀ o : Ordinal.{u}, nonLimitEnum o < typeLT α ↔ o < typeLT α := by
    intro o
    simp only [nonLimitEnum]
    split_ifs with ho
    · rfl
    · exact ⟨(lt_add_one o).trans, fun hlt ↦ by simpa only [succ_eq_add_one] using h.succ_lt hlt⟩
  have hIso := (ToType.mk.symm.trans (iioOrderIsoNotIsSuccLimit hβ)).toRelIsoLT
  exact (type_eq.mpr ⟨hIso⟩).symm.trans (type_toType (typeLT α))

/-- If `α` is an infinite well-ordered type (`ω ≤ typeLT α`) whose order type is not a
successor-limit ordinal, then `typeLT α = typeLT {x : α | ¬ IsSuccLimit x} + 1`. -/
theorem typeLT_not_isSuccLimit_add_one {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (hω : ω ≤ typeLT α) (h : ¬ IsSuccLimit (typeLT α)) :
    typeLT α = typeLT {x : α | ¬ IsSuccLimit x} + 1 := by
  set p := Ordinal.pred (typeLT α)
  have hne : typeLT α ≠ 0 := (omega0_pos.trans_le hω).ne'
  have hpred : p + 1 = typeLT α := pred_add_one_of_not_isSuccLimit hne h
  have hpred_ge : ω ≤ p := omega0_le_pred_of_not_lt_omega0 (not_lt.mpr hω) hpred
  have hβ : ∀ o : Ordinal.{u}, nonLimitEnum o < typeLT α ↔ o < p := by
    intro o
    simp only [nonLimitEnum]
    split_ifs with ho
    · exact ⟨fun _ ↦ ho.trans_le hpred_ge,
        fun _ ↦ hpred ▸ (ho.trans_le hpred_ge).trans (lt_add_one p)⟩
    · rw [← hpred, ← succ_eq_add_one, ← succ_eq_add_one, succ_lt_succ_iff]
  have hIso := (ToType.mk.symm.trans (iioOrderIsoNotIsSuccLimit hβ)).toRelIsoLT
  have hEq : typeLT {x : α | ¬ IsSuccLimit x} = p :=
    (type_eq.mpr ⟨hIso⟩).symm.trans (type_toType p)
  rw [hEq, hpred]

/-- If `typeLT S` is a successor-limit ordinal, `removeLimits S` has the same order type as `S`. -/
theorem typeLT_removeLimits_of_isSuccLimit {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (h : IsSuccLimit (typeLT S)) :
    typeLT (removeLimits S) = typeLT S := by
  rw [typeLT_removeLimits_eq_subtype, typeLT_not_isSuccLimit_of_isSuccLimit h]

/-- If `S` is an infinite well-ordered set (`ω ≤ typeLT S`) and `typeLT S` is not a
successor-limit ordinal, then `typeLT S = typeLT (removeLimits S) + 1`. -/
theorem typeLT_removeLimits_add_one {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (hω : ω ≤ typeLT S) (h : ¬ IsSuccLimit (typeLT S)) :
    typeLT S = typeLT (removeLimits S) + 1 := by
  rw [typeLT_removeLimits_eq_subtype]
  exact typeLT_not_isSuccLimit_add_one hω h

/-- Order-type dichotomy for `removeLimits S` on any infinite well-ordered subset `S : Set X`
(`ω ≤ typeLT S`): either `typeLT S` is a limit ordinal and `typeLT (removeLimits S) = typeLT S`,
or `typeLT S` is not a limit ordinal and `typeLT S = typeLT (removeLimits S) + 1`. -/
theorem typeLT_removeLimits_dichotomy {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (hω : ω ≤ typeLT S) :
    (IsSuccLimit (typeLT S) ∧ typeLT (removeLimits S) = typeLT S) ∨
      (¬ IsSuccLimit (typeLT S) ∧ typeLT S = typeLT (removeLimits S) + 1) := by
  by_cases h : IsSuccLimit (typeLT S)
  · exact Or.inl ⟨h, typeLT_removeLimits_of_isSuccLimit h⟩
  · exact Or.inr ⟨h, typeLT_removeLimits_add_one hω h⟩

/-! ### 2. Enumerator shift bounds under removing prelimit positions and finite sets -/

/-- The set of successor ordinals `{β | ¬ IsSuccPrelimit β}` is unbounded above. -/
theorem not_bddAbove_not_isSuccPrelimit :
    ¬ BddAbove {β : Ordinal.{u} | ¬ IsSuccPrelimit β} := by
  rw [not_bddAbove_iff]
  intro a
  refine ⟨a + 1, ?_, lt_add_one a⟩
  change ¬ IsSuccPrelimit (a + 1)
  rw [← succ_eq_add_one]
  exact not_isSuccPrelimit_succ a

/-- The enumerator `enumOrd` of `{β | ¬ IsSuccPrelimit β}` is `α ↦ α + 1`. -/
@[simp, grind =]
theorem enumOrd_not_isSuccPrelimit (α : Ordinal.{u}) :
    enumOrd {β : Ordinal.{u} | ¬ IsSuccPrelimit β} α = α + 1 := by
  have hsm : StrictMono (fun x : Ordinal.{u} ↦ x + 1) := by
    intro a b hab
    change a + 1 < b + 1
    rwa [← succ_eq_add_one, ← succ_eq_add_one, succ_lt_succ_iff]
  have hrange : Set.range (fun x : Ordinal.{u} ↦ x + 1) =
      {β : Ordinal.{u} | ¬ IsSuccPrelimit β} := by
    ext β
    simp only [Set.mem_range, Set.mem_ofPred_eq, ← succ_eq_add_one,
      not_isSuccPrelimit_iff_mem_range_succ]
  exact congrFun ((eq_enumOrd _ not_bddAbove_not_isSuccPrelimit).mpr ⟨hsm, hrange⟩) α

/-- The set of ordinals `{β | ¬ IsSuccLimit β}` is unbounded above. -/
theorem not_bddAbove_not_isSuccLimit :
    ¬ BddAbove {β : Ordinal.{u} | ¬ IsSuccLimit β} := by
  rw [← range_nonLimitEnum]
  exact strictMono_nonLimitEnum.not_bddAbove_range_of_wellFoundedLT

/-- The enumerator `enumOrd` of `{β | ¬ IsSuccLimit β}` is `α` for `α < ω` and `α + 1` for
`ω ≤ α`. -/
theorem enumOrd_not_isSuccLimit (α : Ordinal.{u}) :
    enumOrd {β : Ordinal.{u} | ¬ IsSuccLimit β} α = if α < ω then α else α + 1 := by
  have hEq := (eq_enumOrd nonLimitEnum not_bddAbove_not_isSuccLimit).mpr
    ⟨strictMono_nonLimitEnum, range_nonLimitEnum⟩
  exact congrFun hEq α

/-- Removing a single element from an unbounded set of ordinals preserves unboundedness. -/
theorem not_bddAbove_diff_singleton {U : Set Ordinal.{u}} (hU : ¬ BddAbove U)
    (x₀ : Ordinal.{u}) : ¬ BddAbove (U \ {x₀}) := by
  rw [not_bddAbove_iff] at hU ⊢
  intro a
  obtain ⟨b, hb, hab⟩ := hU (max a x₀)
  exact ⟨b, ⟨hb, (lt_of_le_of_lt (le_max_right a x₀) hab).ne'⟩,
    lt_of_le_of_lt (le_max_left a x₀) hab⟩

private lemma enumOrd_diff_singleton_eq_of_lt {U : Set Ordinal.{u}} (hU : ¬ BddAbove U)
    {x₀ α : Ordinal.{u}} (h : enumOrd U α < x₀) :
    enumOrd (U \ {x₀}) α = enumOrd U α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply le_antisymm _ (enumOrd_le_of_subset (not_bddAbove_diff_singleton hU x₀) sdiff_subset α)
    refine enumOrd_le_of_forall_lt ⟨enumOrd_mem hU α, h.ne⟩ fun b hb ↦ ?_
    have hb' : enumOrd U b < enumOrd U α := (enumOrd_strictMono hU) hb
    rw [ih b hb (hb'.trans h)]
    exact hb'

/-- Removing a single element from an unbounded set `U` shifts `enumOrd` by at most `+ 1` in the
index: `enumOrd (U \ {x₀}) α ≤ enumOrd U (α + 1)`. -/
theorem enumOrd_diff_singleton_le_add_one {U : Set Ordinal.{u}} (hU : ¬ BddAbove U)
    (x₀ α : Ordinal.{u}) :
    enumOrd (U \ {x₀}) α ≤ enumOrd U (α + 1) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases lt_or_ge (enumOrd U α) x₀ with hlt | hge
    · rw [enumOrd_diff_singleton_eq_of_lt hU hlt]
      exact (enumOrd_strictMono hU).monotone le_self_add
    · have hlt_succ : x₀ < enumOrd U (α + 1) :=
        hge.trans_lt ((enumOrd_strictMono hU) (lt_add_one α))
      refine enumOrd_le_of_forall_lt ⟨enumOrd_mem hU (α + 1), hlt_succ.ne'⟩ fun c hc ↦ ?_
      have hc1 : c + 1 ≤ α := by simpa only [succ_eq_add_one] using succ_le_of_lt hc
      exact (ih c hc).trans_lt <|
        ((enumOrd_strictMono hU).monotone hc1).trans_lt ((enumOrd_strictMono hU) (lt_add_one α))

private lemma sdiff_insert_eq {α : Type u} [DecidableEq α] (U : Set α) (x : α) (s : Finset α) :
    U \ ↑(insert x s) = (U \ ↑s) \ {x} := by
  ext y
  simp only [Finset.coe_insert, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨fun ⟨hyU, hne, hns⟩ ↦ ⟨⟨hyU, hns⟩, hne⟩, fun ⟨⟨hyU, hns⟩, hne⟩ ↦ ⟨hyU, hne, hns⟩⟩

/-- Removing a finite set `F` from an unbounded set of ordinals preserves unboundedness. -/
theorem not_bddAbove_diff_finset {U : Set Ordinal.{u}} (hU : ¬ BddAbove U)
    (F : Finset Ordinal.{u}) : ¬ BddAbove (U \ (F : Set Ordinal.{u})) := by
  classical
  induction F using Finset.induction with
  | empty => simpa only [Finset.coe_empty, sdiff_empty] using hU
  | insert x s _ ih =>
    rw [sdiff_insert_eq]
    exact not_bddAbove_diff_singleton ih x

/-- Removing a finite set `F` from an unbounded set `U` shifts `enumOrd` by at most `F.card`:
`enumOrd (U \ F) α ≤ enumOrd U (α + F.card)`. -/
theorem enumOrd_diff_finset_le_add_card {U : Set Ordinal.{u}} (hU : ¬ BddAbove U)
    (F : Finset Ordinal.{u}) (α : Ordinal.{u}) :
    enumOrd (U \ (F : Set Ordinal.{u})) α ≤ enumOrd U (α + F.card) := by
  classical
  induction F using Finset.induction generalizing α with
  | empty => simp only [Finset.coe_empty, sdiff_empty, Finset.card_empty, Nat.cast_zero, add_zero,
      le_rfl]
  | insert x s hx ih =>
    rw [sdiff_insert_eq, Finset.card_insert_of_notMem hx]
    calc enumOrd ((U \ ↑s) \ {x}) α
        ≤ enumOrd (U \ ↑s) (α + 1) :=
          enumOrd_diff_singleton_le_add_one (not_bddAbove_diff_finset hU s) x α
      _ ≤ enumOrd U ((α + 1) + s.card) := ih (α + 1)
      _ = enumOrd U (α + ↑(s.card + 1)) := by
          congr 1
          have hnat : (1 : Ordinal.{u}) + (s.card : Ordinal.{u}) = ↑(s.card + 1) := by
            rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm]
          rw [add_assoc, hnat]

/-- Any set `S` of ordinals containing `{β | ¬ IsSuccPrelimit β} \ F` for a finite set `F` is
unbounded above. -/
theorem not_bddAbove_of_not_isSuccPrelimit_diff_subset {S : Set Ordinal.{u}}
    {F : Finset Ordinal.{u}}
    (hS : {β : Ordinal.{u} | ¬ IsSuccPrelimit β} \ (F : Set Ordinal.{u}) ⊆ S) :
    ¬ BddAbove S :=
  fun h ↦ not_bddAbove_diff_finset not_bddAbove_not_isSuccPrelimit F (h.mono hS)

/-- If `S` contains all successor ordinals outside a finite set `F`, then
`enumOrd S α ≤ α + (F.card + 1 : ℕ)` and hence `enumOrd S α < α + ω`. -/
theorem enumOrd_lt_add_omega0_of_not_isSuccPrelimit_diff_subset {S : Set Ordinal.{u}}
    {F : Finset Ordinal.{u}}
    (hS : {β : Ordinal.{u} | ¬ IsSuccPrelimit β} \ (F : Set Ordinal.{u}) ⊆ S)
    (α : Ordinal.{u}) :
    enumOrd S α < α + ω := by
  have hnb := not_bddAbove_diff_finset not_bddAbove_not_isSuccPrelimit F
  calc enumOrd S α
      ≤ enumOrd ({β : Ordinal.{u} | ¬ IsSuccPrelimit β} \ (F : Set Ordinal.{u})) α :=
        enumOrd_le_of_subset hnb hS α
    _ ≤ enumOrd {β : Ordinal.{u} | ¬ IsSuccPrelimit β} (α + F.card) :=
        enumOrd_diff_finset_le_add_card not_bddAbove_not_isSuccPrelimit F α
    _ = (α + F.card) + 1 := enumOrd_not_isSuccPrelimit _
    _ = α + ↑(F.card + 1) := by rw [add_assoc, Nat.cast_add, Nat.cast_one]
    _ < α + ω := (isNormal_add_right α).strictMono (natCast_lt_omega0 (F.card + 1))

/-- Applying a strictly monotone ordinal function `f` commutes with `enumOrd` on any unbounded
subset `S : Set Ordinal`. -/
theorem enumOrd_image_of_strictMono {f : Ordinal.{u} → Ordinal.{u}} (hf : StrictMono f)
    {S : Set Ordinal.{u}} (hS : ¬ BddAbove S) (α : Ordinal.{u}) :
    enumOrd (f '' S) α = f (enumOrd S α) := by
  have hsm : StrictMono (f ∘ enumOrd S) := hf.comp (enumOrd_strictMono hS)
  have hnb : ¬ BddAbove (f '' S) := by
    have hrange : Set.range (f ∘ enumOrd S) = f '' S := by
      rw [Set.range_comp, range_enumOrd hS]
    rw [← hrange]
    exact hsm.not_bddAbove_range_of_wellFoundedLT
  have hEq : enumOrd (f '' S) = f ∘ enumOrd S := by
    rw [eq_enumOrd _ hnb]
    exact ⟨hsm, by rw [Set.range_comp, range_enumOrd hS]⟩
  exact congrFun hEq α

end RemoveLimits

end Ordinal
