/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.WellFoundedSet
public import PaperLib.Order.WellFoundedSum

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Monoid.OrderDual
import Mathlib.Data.Finsupp.Multiset

/-!
# Neumann's Finite-Multiplicity Lemma for Well-Ordered Sums

This module establishes B. H. Neumann's combinatorial finite-multiplicity theorem (1949) for
additive submonoid closures and finite sum representations in ordered cancellative commutative
additive monoids, together with its reverse-well-ordered dual for strictly negative subsets.

1. **List-sum strict equality and antichain property**: under `List.SublistForall₂ (· ≤ ·)` on
   lists of strictly positive elements, equal sums force list equality.
2. **Neumann's finite-multiplicity lemma**: if `s` is partially well-ordered (or well-founded in a
   linear order) and consists of strictly positive elements, then every target `t` admits only
   finitely many representations as a finite ordered list sum, multiset sum, or `ℕ`-valued
   finitely supported linear combination of elements of `s`.
3. **Reverse-well-ordered negative dual**: via `OrderDual`, if `s` is reverse well-ordered
   (`s.WellFoundedOn (· > ·)` or `s.PartiallyWellOrderedOn (· ≥ ·)`) and consists of nonpositive
   (resp. strictly negative) elements, then its additive submonoid closure is reverse well-ordered
   and every target `t` has only finitely many finite-sum representations.

## Main results

- `Set.eq_of_sublistForall₂_sum_eq_of_pos`, `Set.isAntichain_sublistForall₂_sum_eq_of_pos`:
  list-sum strict equality and antichain property under `List.SublistForall₂ (· ≤ ·)`.
- `Set.IsPWO.finite_list_sum_eq`, `Set.IsPWO.finite_multiset_sum_eq`,
  `Set.IsPWO.finite_finsupp_sum_eq`, `Set.IsWF.finite_list_sum_eq_of_pos`,
  `Set.IsWF.finite_multiset_sum_eq_of_pos`, `Set.IsWF.finite_finsupp_sum_eq_of_pos`: Neumann's
  finite-multiplicity theorem for partially well-ordered and well-ordered positive sets.
- `Set.PartiallyWellOrderedOn.addSubmonoid_closure_ge_of_nonpos`,
  `Set.WellFoundedOn.addSubmonoid_closure_gt_of_nonpos`,
  `Set.PartiallyWellOrderedOn.finite_list_sum_eq_of_neg`,
  `Set.PartiallyWellOrderedOn.finite_multiset_sum_eq_of_neg`,
  `Set.PartiallyWellOrderedOn.finite_finsupp_sum_eq_of_neg`,
  `Set.WellFoundedOn.finite_list_sum_eq_of_neg`,
  `Set.WellFoundedOn.finite_multiset_sum_eq_of_neg`,
  `Set.WellFoundedOn.finite_finsupp_sum_eq_of_neg`: reverse-well-ordered negative dual.

## References

- B. H. Neumann, *On Ordered Division Rings*, Trans. Amer. Math. Soc. **66** (1949), 202–252,
  `doi:10.1090/s0002-9947-1949-0032593-5`.
- G. Higman, *Ordering by divisibility in abstract algebras*, Proc. London Math. Soc. (3) **2**
  (1952), 326–336, `doi:10.1112/plms/s3-2.1.326`.

## Tags

well-quasi-order, partially well-ordered set, Neumann lemma, Higman lemma, finite multiplicity,
ordered additive monoid
-/

public section

namespace Set

section ListSumAntichain

variable {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedCancelAddMonoid α]

/-- Under `List.SublistForall₂ (· ≤ ·)` on lists whose entries in `l₂` are strictly positive,
equality of sums `l₁.sum = l₂.sum` forces `l₁ = l₂`. -/
theorem eq_of_sublistForall₂_sum_eq_of_pos {l₁ l₂ : List α}
    (hsub : List.SublistForall₂ (· ≤ ·) l₁ l₂) (hpos : ∀ x ∈ l₂, 0 < x)
    (heq : l₁.sum = l₂.sum) : l₁ = l₂ := by
  induction hsub with
  | @nil l =>
    cases l with
    | nil => rfl
    | cons b l =>
      exfalso
      have hb : 0 < b := hpos b List.mem_cons_self
      have hl : 0 ≤ l.sum := List.sum_nonneg fun x hx ↦ (hpos x (List.mem_cons_of_mem b hx)).le
      have hpos_sum : (0 : α) < (b :: l).sum := by
        simpa [List.sum_cons] using add_pos_of_pos_of_nonneg hb hl
      rw [List.sum_nil] at heq
      exact hpos_sum.ne heq
  | @cons_right b l₁ l₂ h _ =>
    exfalso
    have hb : 0 < b := hpos b List.mem_cons_self
    have hle : l₁.sum ≤ l₂.sum :=
      h.sum_le_sum fun x hx ↦ (hpos x (List.mem_cons_of_mem b hx)).le
    have hlt : l₁.sum < (b :: l₂).sum := by
      simpa [List.sum_cons] using hle.trans_lt (lt_add_of_pos_left l₂.sum hb)
    exact hlt.ne heq
  | @cons a b l₁ l₂ hab h ih =>
    have htail_le : l₁.sum ≤ l₂.sum :=
      h.sum_le_sum fun x hx ↦ (hpos x (List.mem_cons_of_mem b hx)).le
    simp only [List.sum_cons] at heq
    have hba : b ≤ a := by
      have h1 : b + l₁.sum ≤ b + l₂.sum := add_le_add_right htail_le b
      rw [← heq] at h1
      exact le_of_add_le_add_right h1
    obtain rfl : a = b := le_antisymm hab hba
    have htail_eq : l₁.sum = l₂.sum := add_left_cancel heq
    congr 1
    exact ih (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)) htail_eq

/-- The set of finite lists of elements of a strictly positive set `s` summing to `t` is an
antichain under `List.SublistForall₂ (· ≤ ·)`. -/
theorem isAntichain_sublistForall₂_sum_eq_of_pos {s : Set α} (hpos : ∀ x ∈ s, 0 < x) (t : α) :
    IsAntichain (List.SublistForall₂ (· ≤ ·)) {l : List α | (∀ x ∈ l, x ∈ s) ∧ l.sum = t} := by
  rintro l₁ hl₁ l₂ hl₂ hne hsub
  exact hne (eq_of_sublistForall₂_sum_eq_of_pos hsub (fun x hx ↦ hpos x (hl₂.1 x hx))
    (hl₁.2.trans hl₂.2.symm))

end ListSumAntichain

section PositiveNeumann

private lemma finite_multiset_sum_eq_of_list {α : Type*} [AddCommMonoid α] {s : Set α} {t : α}
    (hlist : {l : List α | (∀ x ∈ l, x ∈ s) ∧ l.sum = t}.Finite) :
    {m : Multiset α | (∀ x ∈ m, x ∈ s) ∧ m.sum = t}.Finite := by
  refine (hlist.image ((↑· : List α → Multiset α))).subset ?_
  rintro m ⟨hm_mem, hm_sum⟩
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  exact ⟨l, ⟨fun x hx ↦ hm_mem x hx, by simpa using hm_sum⟩, rfl⟩

private lemma finite_finsupp_sum_eq_of_multiset {α : Type*} [AddCommMonoid α] {s : Set α} {t : α}
    (hmult : {m : Multiset α | (∀ x ∈ m, x ∈ s) ∧ m.sum = t}.Finite) :
    {f : α →₀ ℕ | (↑f.support : Set α) ⊆ s ∧ (f.sum fun a n ↦ n • a) = t}.Finite := by
  classical
  refine (hmult.image (Multiset.toFinsupp (α := α))).subset ?_
  rintro f ⟨hf_supp, hf_sum⟩
  refine ⟨f.toMultiset, ⟨fun x hx ↦ hf_supp (by simpa using hx), ?_⟩, ?_⟩
  · simpa [Finsupp.sum_toMultiset] using hf_sum
  · exact (Multiset.toFinsupp (α := α)).symm.left_inv f

variable {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedCancelAddMonoid α]

/-- **Neumann's Finite-Multiplicity Lemma (lists, PWO).** If `s : Set α` is partially well-ordered
and consists of strictly positive elements, then for every `t : α` there are only finitely many
finite lists of elements of `s` with sum `t`. -/
theorem IsPWO.finite_list_sum_eq {s : Set α} (hs : s.IsPWO) (hpos : ∀ x ∈ s, 0 < x) (t : α) :
    {l : List α | (∀ x ∈ l, x ∈ s) ∧ l.sum = t}.Finite := by
  have hpwo : ({l : List α | ∀ x ∈ l, x ∈ s}).PartiallyWellOrderedOn
      (List.SublistForall₂ (· ≤ ·)) :=
    hs.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)
  have hsub_pwo : ({l : List α | (∀ x ∈ l, x ∈ s) ∧ l.sum = t}).PartiallyWellOrderedOn
      (List.SublistForall₂ (· ≤ ·)) :=
    hpwo.mono fun _ h ↦ h.1
  exact (isAntichain_sublistForall₂_sum_eq_of_pos hpos t).finite_of_partiallyWellOrderedOn hsub_pwo

/-- **Neumann's Finite-Multiplicity Lemma (multisets, PWO).** If `s : Set α` is partially
well-ordered and consists of strictly positive elements, then for every `t : α` there are only
finitely many finite multisets of elements of `s` with sum `t`. -/
theorem IsPWO.finite_multiset_sum_eq {s : Set α} (hs : s.IsPWO) (hpos : ∀ x ∈ s, 0 < x)
    (t : α) : {m : Multiset α | (∀ x ∈ m, x ∈ s) ∧ m.sum = t}.Finite :=
  finite_multiset_sum_eq_of_list (hs.finite_list_sum_eq hpos t)

/-- **Neumann's Finite-Multiplicity Lemma (`Finsupp`, PWO).** If `s : Set α` is partially
well-ordered and consists of strictly positive elements, then for every `t : α` there are only
finitely many finitely supported multiplicity functions `f : α →₀ ℕ` supported in `s` satisfying
`∑ a, f a • a = t`. -/
theorem IsPWO.finite_finsupp_sum_eq {s : Set α} (hs : s.IsPWO) (hpos : ∀ x ∈ s, 0 < x) (t : α) :
    {f : α →₀ ℕ | (↑f.support : Set α) ⊆ s ∧ (f.sum fun a n ↦ n • a) = t}.Finite :=
  finite_finsupp_sum_eq_of_multiset (hs.finite_multiset_sum_eq hpos t)

end PositiveNeumann

section LinearPositiveNeumann

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]

/-- **Neumann's Finite-Multiplicity Lemma (lists, linear well-ordered).** If `s : Set α` is
well-founded (`s.IsWF`) and consists of strictly positive elements, then every `t : α` has only
finitely many representations as a list sum of elements of `s`. -/
theorem IsWF.finite_list_sum_eq_of_pos {s : Set α} (hs : s.IsWF) (hpos : ∀ x ∈ s, 0 < x)
    (t : α) : {l : List α | (∀ x ∈ l, x ∈ s) ∧ l.sum = t}.Finite :=
  hs.isPWO.finite_list_sum_eq hpos t

/-- **Neumann's Finite-Multiplicity Lemma (multisets, linear well-ordered).** If `s : Set α` is
well-founded (`s.IsWF`) and consists of strictly positive elements, then every `t : α` has only
finitely many representations as a multiset sum of elements of `s`. -/
theorem IsWF.finite_multiset_sum_eq_of_pos {s : Set α} (hs : s.IsWF) (hpos : ∀ x ∈ s, 0 < x)
    (t : α) : {m : Multiset α | (∀ x ∈ m, x ∈ s) ∧ m.sum = t}.Finite :=
  hs.isPWO.finite_multiset_sum_eq hpos t

/-- **Neumann's Finite-Multiplicity Lemma (`Finsupp`, linear well-ordered).** If `s : Set α` is
well-founded (`s.IsWF`) and consists of strictly positive elements, then every `t : α` has only
finitely many representations `f : α →₀ ℕ` supported in `s` with `∑ a, f a • a = t`. -/
theorem IsWF.finite_finsupp_sum_eq_of_pos {s : Set α} (hs : s.IsWF) (hpos : ∀ x ∈ s, 0 < x)
    (t : α) : {f : α →₀ ℕ | (↑f.support : Set α) ⊆ s ∧ (f.sum fun a n ↦ n • a) = t}.Finite :=
  hs.isPWO.finite_finsupp_sum_eq hpos t

end LinearPositiveNeumann

section ReverseNegativeNeumann

section PartialDual

private def toDualAddMonoidHom (α : Type*) [AddCommMonoid α] : α →+ αᵒᵈ where
  toFun := OrderDual.toDual
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma isPWO_toDual_image_iff {α : Type*} [PartialOrder α] {s : Set α} :
    (OrderDual.toDual '' s).IsPWO ↔ s.PartiallyWellOrderedOn (· ≥ ·) := by
  rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt,
    Set.partiallyWellOrderedOn_iff_exists_lt]
  constructor
  · intro h f hf
    obtain ⟨m, n, hmn, hle⟩ := h (fun k ↦ OrderDual.toDual (f k)) fun k ↦ ⟨f k, hf k, rfl⟩
    exact ⟨m, n, hmn, hle⟩
  · intro h f hf
    choose g hg hfg using hf
    obtain ⟨m, n, hmn, hge⟩ := h g hg
    refine ⟨m, n, hmn, ?_⟩
    rw [← hfg m, ← hfg n]
    exact hge

private lemma list_map_toDual_sum {α : Type*} [AddCommMonoid α] {l : List α} :
    (l.map (OrderDual.toDual : α → αᵒᵈ)).sum = OrderDual.toDual l.sum :=
  ((toDualAddMonoidHom α).map_list_sum l).symm

variable {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedCancelAddMonoid α]

/-- Reverse-well-ordered dual of `Set.IsPWO.addSubmonoid_closure`: if `s` is partially
well-ordered under `· ≥ ·` and consists of nonpositive elements (`x ≤ 0`), then its additive
submonoid closure is partially well-ordered under `· ≥ ·`. -/
theorem PartiallyWellOrderedOn.addSubmonoid_closure_ge_of_nonpos {s : Set α}
    (hs : s.PartiallyWellOrderedOn (· ≥ ·)) (hnonpos : ∀ x ∈ s, x ≤ 0) :
    (AddSubmonoid.closure s : Set α).PartiallyWellOrderedOn (· ≥ ·) := by
  have hs_dual : (OrderDual.toDual '' s).IsPWO := isPWO_toDual_image_iff.mpr hs
  have hpos_dual : ∀ y ∈ OrderDual.toDual '' s, (0 : αᵒᵈ) ≤ y := by
    rintro _ ⟨x, hx, rfl⟩
    exact hnonpos x hx
  have hcl_dual := hs_dual.addSubmonoid_closure hpos_dual
  have himg : OrderDual.toDual '' (AddSubmonoid.closure s : Set α) =
      (AddSubmonoid.closure (OrderDual.toDual '' s) : Set αᵒᵈ) := by
    change (⇑(toDualAddMonoidHom α) '' (AddSubmonoid.closure s : Set α)) =
      (AddSubmonoid.closure (⇑(toDualAddMonoidHom α) '' s) : Set αᵒᵈ)
    rw [← AddSubmonoid.coe_map, AddMonoidHom.map_mclosure]
  rw [← isPWO_toDual_image_iff, himg]
  exact hcl_dual

/-- Reverse-well-ordered dual of `Set.IsPWO.finite_list_sum_eq`: if `s` is partially well-ordered
under `· ≥ ·` and consists of strictly negative elements, then every `t : α` has only finitely many
list-sum representations from `s`. -/
theorem PartiallyWellOrderedOn.finite_list_sum_eq_of_neg {s : Set α}
    (hs : s.PartiallyWellOrderedOn (· ≥ ·)) (hneg : ∀ x ∈ s, x < 0) (t : α) :
    {l : List α | (∀ x ∈ l, x ∈ s) ∧ l.sum = t}.Finite := by
  have hs_dual : (OrderDual.toDual '' s).IsPWO := isPWO_toDual_image_iff.mpr hs
  have hneg_dual : ∀ y ∈ OrderDual.toDual '' s, (0 : αᵒᵈ) < y := by
    rintro _ ⟨x, hx, rfl⟩
    exact hneg x hx
  have hfin_dual := hs_dual.finite_list_sum_eq hneg_dual (OrderDual.toDual t)
  have himg_sub : (List.map (OrderDual.toDual : α → αᵒᵈ) ''
      {l : List α | (∀ x ∈ l, x ∈ s) ∧ l.sum = t}) ⊆
      {l : List αᵒᵈ | (∀ y ∈ l, y ∈ OrderDual.toDual '' s) ∧ l.sum = OrderDual.toDual t} := by
    rintro _ ⟨l, ⟨hl_mem, hl_sum⟩, rfl⟩
    refine ⟨fun y hy ↦ ?_, by rw [list_map_toDual_sum, hl_sum]⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hl_mem x hx, rfl⟩
  refine Set.Finite.of_finite_image (hfin_dual.subset himg_sub) ?_
  intro l₁ _ l₂ _ h
  exact List.map_injective_iff.mpr OrderDual.toDual.injective h

/-- Reverse-well-ordered dual of `Set.IsPWO.finite_multiset_sum_eq`: if `s` is partially
well-ordered under `· ≥ ·` and consists of strictly negative elements, then every `t : α` has only
finitely many multiset-sum representations from `s`. -/
theorem PartiallyWellOrderedOn.finite_multiset_sum_eq_of_neg {s : Set α}
    (hs : s.PartiallyWellOrderedOn (· ≥ ·)) (hneg : ∀ x ∈ s, x < 0) (t : α) :
    {m : Multiset α | (∀ x ∈ m, x ∈ s) ∧ m.sum = t}.Finite :=
  finite_multiset_sum_eq_of_list (hs.finite_list_sum_eq_of_neg hneg t)

/-- Reverse-well-ordered dual of `Set.IsPWO.finite_finsupp_sum_eq`: if `s` is partially
well-ordered under `· ≥ ·` and consists of strictly negative elements, then every `t : α` has only
finitely many `Finsupp` representations supported in `s` with `∑ a, f a • a = t`. -/
theorem PartiallyWellOrderedOn.finite_finsupp_sum_eq_of_neg {s : Set α}
    (hs : s.PartiallyWellOrderedOn (· ≥ ·)) (hneg : ∀ x ∈ s, x < 0) (t : α) :
    {f : α →₀ ℕ | (↑f.support : Set α) ⊆ s ∧ (f.sum fun a n ↦ n • a) = t}.Finite :=
  finite_finsupp_sum_eq_of_multiset (hs.finite_multiset_sum_eq_of_neg hneg t)

end PartialDual

section LinearDual

private lemma isWF_toDual_iff_wellFoundedOn_gt {α : Type*} [PartialOrder α] {s : Set α} :
    (OrderDual.toDual '' s).IsWF ↔ s.WellFoundedOn (· > ·) := by
  rw [Set.IsWF, Set.wellFoundedOn_image]
  rfl

private lemma wellFoundedOn_gt_iff_partiallyWellOrderedOn_ge {α : Type*} [LinearOrder α]
    {s : Set α} :
    s.WellFoundedOn (· > ·) ↔ s.PartiallyWellOrderedOn (· ≥ ·) := by
  rw [← isWF_toDual_iff_wellFoundedOn_gt, ← isPWO_toDual_image_iff, Set.isPWO_iff_isWF]

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]

/-- **Reverse-Well-Ordered Neumann Closure Lemma.** In a linearly ordered cancellative commutative
additive monoid, if `s : Set α` is reverse well-ordered (`s.WellFoundedOn (· > ·)`) and consists
of nonpositive elements (`x ≤ 0`), then its additive submonoid closure is reverse well-ordered. -/
theorem WellFoundedOn.addSubmonoid_closure_gt_of_nonpos {s : Set α}
    (hs : s.WellFoundedOn (· > ·)) (hnonpos : ∀ x ∈ s, x ≤ 0) :
    (AddSubmonoid.closure s : Set α).WellFoundedOn (· > ·) :=
  wellFoundedOn_gt_iff_partiallyWellOrderedOn_ge.mpr
    ((wellFoundedOn_gt_iff_partiallyWellOrderedOn_ge.mp hs).addSubmonoid_closure_ge_of_nonpos
      hnonpos)

/-- **Reverse-Well-Ordered Neumann Finite-Multiplicity Lemma (lists).** If `s : Set α` is
reverse well-ordered (`s.WellFoundedOn (· > ·)`) and consists of strictly negative elements, then
every `t : α` has only finitely many list-sum representations from `s`. -/
theorem WellFoundedOn.finite_list_sum_eq_of_neg {s : Set α}
    (hs : s.WellFoundedOn (· > ·)) (hneg : ∀ x ∈ s, x < 0) (t : α) :
    {l : List α | (∀ x ∈ l, x ∈ s) ∧ l.sum = t}.Finite :=
  (wellFoundedOn_gt_iff_partiallyWellOrderedOn_ge.mp hs).finite_list_sum_eq_of_neg hneg t

/-- **Reverse-Well-Ordered Neumann Finite-Multiplicity Lemma (multisets).** If `s : Set α` is
reverse well-ordered (`s.WellFoundedOn (· > ·)`) and consists of strictly negative elements, then
every `t : α` has only finitely many multiset-sum representations from `s`. -/
theorem WellFoundedOn.finite_multiset_sum_eq_of_neg {s : Set α}
    (hs : s.WellFoundedOn (· > ·)) (hneg : ∀ x ∈ s, x < 0) (t : α) :
    {m : Multiset α | (∀ x ∈ m, x ∈ s) ∧ m.sum = t}.Finite :=
  (wellFoundedOn_gt_iff_partiallyWellOrderedOn_ge.mp hs).finite_multiset_sum_eq_of_neg hneg t

/-- **Reverse-Well-Ordered Neumann Finite-Multiplicity Lemma (`Finsupp`).** If `s : Set α` is
reverse well-ordered (`s.WellFoundedOn (· > ·)`) and consists of strictly negative elements, then
every `t : α` has only finitely many `Finsupp` representations supported in `s` summing to `t`. -/
theorem WellFoundedOn.finite_finsupp_sum_eq_of_neg {s : Set α}
    (hs : s.WellFoundedOn (· > ·)) (hneg : ∀ x ∈ s, x < 0) (t : α) :
    {f : α →₀ ℕ | (↑f.support : Set α) ⊆ s ∧ (f.sum fun a n ↦ n • a) = t}.Finite :=
  (wellFoundedOn_gt_iff_partiallyWellOrderedOn_ge.mp hs).finite_finsupp_sum_eq_of_neg hneg t

end LinearDual

end ReverseNegativeNeumann

end Set
