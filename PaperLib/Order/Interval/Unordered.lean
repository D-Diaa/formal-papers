/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Unordered Closed-Open Intervals and Boundary Decompositions

In a linear order `α`, we define the unordered closed-open interval
`PaperLib.Set.uIco a b := Set.Ico (min a b) (max a b)`, complementing Mathlib's unordered closed
interval `Set.uIcc`, unordered open-closed interval `Set.uIoc`, and unordered open interval
`Set.uIoo`.

We establish orientation reductions, symmetry, disjunctive membership and non-membership laws,
order-duality bridges exchanging `PaperLib.Set.uIco` and `Set.uIoc`, boundary and interior
set-difference identities across all four unordered interval types, `Set.OrdConnected` instances and
subtype image laws, concatenation and interior disjointness at intermediate points
`b ∈ Set.uIcc a c`, and injectivity of `PaperLib.Set.uIco` in each argument.

## Main definitions

- `PaperLib.Set.uIco`: unordered closed-open interval `Set.Ico (min a b) (max a b)` in a linear
  order.

## Main results

- `PaperLib.Set.Ico_min_max`, `PaperLib.Set.uIco_of_le`,
  `PaperLib.Set.uIco_of_ge`, `PaperLib.Set.uIco_of_lt`, `PaperLib.Set.uIco_of_gt`,
  `PaperLib.Set.uIco_comm`, `PaperLib.Set.uIco_self`, `PaperLib.Set.uIco_eq_union`,
  `PaperLib.Set.mem_uIco`, `PaperLib.Set.notMem_uIco`, `PaperLib.Set.left_mem_uIco`,
  `PaperLib.Set.right_mem_uIco`, `PaperLib.Set.nonempty_uIco`, `PaperLib.Set.Ico_subset_uIco`,
  `PaperLib.Set.Ico_subset_uIco'`, `PaperLib.Set.forall_uIco_iff`: orientation reductions,
  symmetry, membership, nonemptiness, inclusions, and universal quantification over
  `PaperLib.Set.uIco`.
- `PaperLib.Set.uIco_toDual`, `PaperLib.Set.uIco_ofDual`, `PaperLib.Set.uIoc_toDual`,
  `PaperLib.Set.uIoc_ofDual`: order-duality identities exchanging `PaperLib.Set.uIco` and
  `Set.uIoc`.
- `PaperLib.Set.uIoo_subset_uIco`, `PaperLib.Set.uIoo_subset_uIoc`,
  `PaperLib.Set.uIco_subset_uIcc`, `PaperLib.Set.uIco_inter_uIoc`, `PaperLib.Set.uIco_union_uIoc`,
  `PaperLib.Set.uIcc_sdiff_uIoo`, `PaperLib.Set.uIco_sdiff_uIoo`, `PaperLib.Set.uIoc_sdiff_uIoo`,
  `PaperLib.Set.uIcc_sdiff_pair`: inclusions, intersection/union decompositions, and boundary
  set-difference identities among `Set.uIcc`, `PaperLib.Set.uIco`, `Set.uIoc`, and `Set.uIoo`.
- `PaperLib.Set.ordConnected_uIoo`, `PaperLib.Set.ordConnected_uIco`,
  `PaperLib.Set.OrdConnected.uIco_subset`, `PaperLib.Set.OrdConnected.uIoo_subset`,
  `PaperLib.Set.image_subtype_val_uIco`, `PaperLib.Set.uIco_union_uIco`,
  `PaperLib.Set.disjoint_uIoo_of_mem_uIcc`, `PaperLib.Set.uIoo_union_uIoo_subset`,
  `PaperLib.Set.disjoint_uIco_of_mem_uIcc`, `PaperLib.Set.disjoint_uIoc_of_mem_uIcc`:
  order-connectedness, subtype images, union, and disjointness at intermediate points.
- `PaperLib.Set.uIco_injective_left`, `PaperLib.Set.uIco_injective_right`: injectivity of
  `PaperLib.Set.uIco` in either endpoint.

## References

* [G. Birkhoff, *Lattice Theory*][birkhoff1940] (1940), American Mathematical Society, Vol. 25.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, New York, doi:10.1017/CBO9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* [P. R. Halmos, *Measure Theory*][halmos1950measure] (1950), Springer-Verlag New York,
  doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.

## Tags

unordered interval, half-open interval, linear order, order duality, order-connected
-/

public section

namespace PaperLib.Set

open _root_.Set

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- The closed-open interval with unordered bounds in a linear order, defined as
`Set.Ico (min a b) (max a b)`. -/
@[expose]
def uIco (a b : α) : Set α := Ico (min a b) (max a b)

/-- Rewrites `Set.Ico (min a b) (max a b)` as the unordered closed-open interval
`PaperLib.Set.uIco a b`. -/
theorem Ico_min_max {a b : α} : Ico (min a b) (max a b) = uIco a b := rfl

/-- When `a ≤ b`, the unordered closed-open interval `PaperLib.Set.uIco a b` reduces to
`Set.Ico a b`. -/
@[simp, grind =]
theorem uIco_of_le {a b : α} (h : a ≤ b) : uIco a b = Ico a b := by
  simp [uIco, h]

/-- When `b ≤ a`, the unordered closed-open interval `PaperLib.Set.uIco a b` reduces to
`Set.Ico b a`. -/
@[simp, grind =]
theorem uIco_of_ge {a b : α} (h : b ≤ a) : uIco a b = Ico b a := by
  simp [uIco, h]

/-- When `a < b`, the unordered closed-open interval `PaperLib.Set.uIco a b` reduces to
`Set.Ico a b`. -/
theorem uIco_of_lt {a b : α} (h : a < b) : uIco a b = Ico a b :=
  uIco_of_le h.le

/-- When `b < a`, the unordered closed-open interval `PaperLib.Set.uIco a b` reduces to
`Set.Ico b a`. -/
theorem uIco_of_gt {a b : α} (h : b < a) : uIco a b = Ico b a :=
  uIco_of_ge h.le

/-- The unordered closed-open interval `PaperLib.Set.uIco a b` is symmetric in its endpoints. -/
theorem uIco_comm (a b : α) : uIco a b = uIco b a := by
  simp only [uIco, min_comm a b, max_comm a b]

/-- A degenerate unordered closed-open interval `PaperLib.Set.uIco a a` is empty. -/
@[simp high]
theorem uIco_self (a : α) : uIco a a = ∅ := by
  simp [uIco]

/-- The unordered closed-open interval `PaperLib.Set.uIco a b` equals
`Set.Ico a b ∪ Set.Ico b a`. -/
theorem uIco_eq_union {a b : α} : uIco a b = Ico a b ∪ Ico b a := by
  rcases le_total a b with h | h <;> simp [h]

/-- A point belongs to `PaperLib.Set.uIco a b` if and only if it lies in `[a, b)` or in `[b, a)`. -/
theorem mem_uIco {a b x : α} : x ∈ uIco a b ↔ a ≤ x ∧ x < b ∨ b ≤ x ∧ x < a := by
  rw [uIco_eq_union, mem_union, mem_Ico, mem_Ico]

/-- A point lies outside `PaperLib.Set.uIco a b` if and only if it is strictly below both endpoints
or at least both endpoints. -/
theorem notMem_uIco {a b x : α} : x ∉ uIco a b ↔ x < a ∧ x < b ∨ a ≤ x ∧ b ≤ x := by
  simp only [uIco, mem_Ico, not_and_or, not_le, not_lt, lt_min_iff, max_le_iff]

/-- The left argument `a` belongs to `PaperLib.Set.uIco a b` if and only if `a < b`. -/
@[simp]
theorem left_mem_uIco {a b : α} : a ∈ uIco a b ↔ a < b := by
  simp [mem_uIco]

/-- The right argument `b` belongs to `PaperLib.Set.uIco a b` if and only if `b < a`. -/
@[simp]
theorem right_mem_uIco {a b : α} : b ∈ uIco a b ↔ b < a := by
  simp [mem_uIco]

/-- The unordered closed-open interval `PaperLib.Set.uIco a b` is nonempty if and only if
`a ≠ b`. -/
@[simp]
theorem nonempty_uIco {a b : α} : (uIco a b).Nonempty ↔ a ≠ b := by
  simp [uIco, eq_comm]

/-- The oriented half-open interval `Set.Ico a b` is contained in `PaperLib.Set.uIco a b`. -/
theorem Ico_subset_uIco {a b : α} : Ico a b ⊆ uIco a b :=
  Ico_subset_Ico (min_le_left _ _) (le_max_right _ _)

/-- The reverse-oriented half-open interval `Set.Ico b a` is contained in
`PaperLib.Set.uIco a b`. -/
theorem Ico_subset_uIco' {a b : α} : Ico b a ⊆ uIco a b :=
  Ico_subset_Ico (min_le_right _ _) (le_max_left _ _)

/-- Universal quantification over `PaperLib.Set.uIco a b` splits into `Set.Ico a b` and
`Set.Ico b a`. -/
theorem forall_uIco_iff {P : α → Prop} {a b : α} :
    (∀ x ∈ uIco a b, P x) ↔ (∀ x ∈ Ico a b, P x) ∧ ∀ x ∈ Ico b a, P x := by
  simp only [uIco_eq_union, mem_union, or_imp, forall_and]

/-- Passing to `OrderDual` carries `PaperLib.Set.uIco` to the preimage of `Set.uIoc`. -/
@[simp]
theorem uIco_toDual (a b : α) :
    uIco (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.ofDual ⁻¹' uIoc a b := by
  rcases le_total a b with h | h <;> simp [h]

/-- Passing from `OrderDual` carries `PaperLib.Set.uIco` to the preimage of `Set.uIoc`. -/
@[simp]
theorem uIco_ofDual (a b : αᵒᵈ) :
    uIco (OrderDual.ofDual a) (OrderDual.ofDual b) = OrderDual.toDual ⁻¹' uIoc a b := by
  rcases le_total a b with h | h <;> simp [h]

/-- Passing to `OrderDual` carries `Set.uIoc` to the preimage of `PaperLib.Set.uIco`. -/
@[scoped simp]
theorem uIoc_toDual (a b : α) :
    uIoc (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.ofDual ⁻¹' uIco a b := by
  rcases le_total a b with h | h <;> simp [h]

/-- Passing from `OrderDual` carries `Set.uIoc` to the preimage of `PaperLib.Set.uIco`. -/
@[scoped simp]
theorem uIoc_ofDual (a b : αᵒᵈ) :
    uIoc (OrderDual.ofDual a) (OrderDual.ofDual b) = OrderDual.toDual ⁻¹' uIco a b := by
  rcases le_total a b with h | h <;> simp [h]

/-- The unordered open interval `Set.uIoo a b` is contained in `PaperLib.Set.uIco a b`. -/
theorem uIoo_subset_uIco {a b : α} : uIoo a b ⊆ uIco a b :=
  Ioo_subset_Ico_self

/-- The unordered open interval `Set.uIoo a b` is contained in `Set.uIoc a b`. -/
theorem uIoo_subset_uIoc {a b : α} : uIoo a b ⊆ uIoc a b :=
  Ioo_subset_Ioc_self

/-- The unordered closed-open interval `PaperLib.Set.uIco a b` is contained in `Set.uIcc a b`. -/
theorem uIco_subset_uIcc {a b : α} : uIco a b ⊆ uIcc a b :=
  Ico_subset_Icc_self

/-- The intersection of `PaperLib.Set.uIco a b` and `Set.uIoc a b` is the open interior
`Set.uIoo a b`. -/
@[simp]
theorem uIco_inter_uIoc {a b : α} : uIco a b ∩ uIoc a b = uIoo a b := by
  ext x
  simp only [mem_inter_iff, uIco, ← Ioo_min_max, uIoc, mem_Ico, mem_Ioc, mem_Ioo]
  exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, ⟨h.1, h.2.le⟩⟩⟩

/-- For distinct endpoints `a ≠ b`, the union of `PaperLib.Set.uIco a b` and `Set.uIoc a b` is
`Set.uIcc a b`. -/
theorem uIco_union_uIoc {a b : α} (h : a ≠ b) : uIco a b ∪ uIoc a b = uIcc a b := by
  have hlt : min a b < max a b := min_lt_max.2 h
  ext x
  simp only [mem_union, uIco, uIoc, ← Icc_min_max, mem_Ico, mem_Ioc, mem_Icc]
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨h₁, h₂.le⟩
    · exact ⟨h₁.le, h₂⟩
  · rcases h₂.lt_or_eq with h₂' | rfl
    · exact .inl ⟨h₁, h₂'⟩
    · exact .inr ⟨hlt, le_rfl⟩

/-- Removing the open interior `Set.uIoo a b` from `Set.uIcc a b` leaves `{a, b}`. -/
@[scoped simp]
theorem uIcc_sdiff_uIoo {a b : α} : uIcc a b \ uIoo a b = {a, b} := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h, uIoo_of_le h, Icc_sdiff_Ioo_same h]
  · rw [uIcc_of_ge h, uIoo_of_ge h, Icc_sdiff_Ioo_same h, pair_comm]

/-- For distinct endpoints `a ≠ b`, removing `Set.uIoo a b` from `PaperLib.Set.uIco a b` isolates
`min a b`. -/
theorem uIco_sdiff_uIoo {a b : α} (h : a ≠ b) : uIco a b \ uIoo a b = {min a b} := by
  rw [← Ico_min_max, ← Ioo_min_max, Ico_sdiff_Ioo_same (min_lt_max.2 h)]

/-- For distinct endpoints `a ≠ b`, removing `Set.uIoo a b` from `Set.uIoc a b` isolates
`max a b`. -/
theorem uIoc_sdiff_uIoo {a b : α} (h : a ≠ b) : uIoc a b \ uIoo a b = {max a b} := by
  rw [uIoc, ← Ioo_min_max, Ioc_sdiff_Ioo_same (min_lt_max.2 h)]

/-- Removing both endpoints `{a, b}` from `Set.uIcc a b` yields the open interior
`Set.uIoo a b`. -/
@[scoped simp]
theorem uIcc_sdiff_pair {a b : α} : uIcc a b \ {a, b} = uIoo a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h, uIoo_of_le h, Icc_sdiff_both]
  · rw [uIcc_of_ge h, uIoo_of_ge h, pair_comm, Icc_sdiff_both]

/-- Every unordered open interval `Set.uIoo a b` is order-connected. -/
@[scoped instance]
theorem ordConnected_uIoo {a b : α} : OrdConnected (uIoo a b) :=
  ordConnected_Ioo

/-- Every unordered closed-open interval `PaperLib.Set.uIco a b` is order-connected. -/
@[instance]
theorem ordConnected_uIco {a b : α} : OrdConnected (uIco a b) :=
  ordConnected_Ico

/-- An order-connected set containing `x` and `y` contains `PaperLib.Set.uIco x y`. -/
theorem OrdConnected.uIco_subset {s : Set α} (hs : OrdConnected s) ⦃x : α⦄ (hx : x ∈ s)
    ⦃y : α⦄ (hy : y ∈ s) : uIco x y ⊆ s :=
  uIco_subset_uIcc.trans <| hs.uIcc_subset hx hy

/-- An order-connected set containing `x` and `y` contains `Set.uIoo x y`. -/
theorem OrdConnected.uIoo_subset {s : Set α} (hs : OrdConnected s) ⦃x : α⦄ (hx : x ∈ s)
    ⦃y : α⦄ (hy : y ∈ s) : uIoo x y ⊆ s :=
  uIoo_subset_uIcc_self.trans <| hs.uIcc_subset hx hy

/-- Coercing an unordered closed-open interval in an order-connected subtype recovers the ambient
unordered closed-open interval. -/
@[simp]
theorem image_subtype_val_uIco {s : Set α} [OrdConnected s] (a b : s) :
    Subtype.val '' uIco a b = uIco a.1 b.1 := by
  simp [uIco, (Subtype.mono_coe (· ∈ s)).map_min, (Subtype.mono_coe (· ∈ s)).map_max]

/-- For an intermediate point `b ∈ Set.uIcc a c`, the adjacent unordered closed-open intervals
`PaperLib.Set.uIco a b` and `PaperLib.Set.uIco b c` concatenate to `PaperLib.Set.uIco a c`. -/
theorem uIco_union_uIco {a b c : α} (h : b ∈ uIcc a c) : uIco a b ∪ uIco b c = uIco a c := by
  rcases mem_uIcc.1 h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · rw [uIco_of_le hab, uIco_of_le hbc, uIco_of_le (hab.trans hbc), Ico_union_Ico_eq_Ico hab hbc]
  · rw [uIco_of_ge hba, uIco_of_ge hcb, uIco_of_ge (hcb.trans hba), union_comm,
      Ico_union_Ico_eq_Ico hcb hba]

/-- For an intermediate point `b ∈ Set.uIcc a c`, the unordered open intervals `Set.uIoo a b` and
`Set.uIoo b c` are disjoint. -/
theorem disjoint_uIoo_of_mem_uIcc {a b c : α} (h : b ∈ uIcc a c) :
    Disjoint (uIoo a b) (uIoo b c) := by
  rcases mem_uIcc.1 h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · rw [uIoo_of_le hab, uIoo_of_le hbc]
    exact disjoint_left.2 fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂.1
  · rw [uIoo_of_ge hba, uIoo_of_ge hcb]
    exact disjoint_left.2 fun _ hx₁ hx₂ ↦ hx₂.2.not_gt hx₁.1

/-- For an intermediate point `b ∈ Set.uIcc a c`, both `Set.uIoo a b` and `Set.uIoo b c` lie inside
`Set.uIoo a c`. -/
theorem uIoo_union_uIoo_subset {a b c : α} (h : b ∈ uIcc a c) :
    uIoo a b ∪ uIoo b c ⊆ uIoo a c := by
  rcases mem_uIcc.1 h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · rw [uIoo_of_le hab, uIoo_of_le hbc, uIoo_of_le (hab.trans hbc)]
    exact union_subset (Ioo_subset_Ioo_right hbc) (Ioo_subset_Ioo_left hab)
  · rw [uIoo_of_ge hba, uIoo_of_ge hcb, uIoo_of_ge (hcb.trans hba)]
    exact union_subset (Ioo_subset_Ioo_left hcb) (Ioo_subset_Ioo_right hba)

/-- For an intermediate point `b ∈ Set.uIcc a c`, the unordered closed-open intervals
`PaperLib.Set.uIco a b` and `PaperLib.Set.uIco b c` are disjoint. -/
theorem disjoint_uIco_of_mem_uIcc {a b c : α} (h : b ∈ uIcc a c) :
    Disjoint (uIco a b) (uIco b c) := by
  rcases mem_uIcc.1 h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · rw [uIco_of_le hab, uIco_of_le hbc]
    exact Ico_disjoint_Ico_same
  · rw [uIco_of_ge hba, uIco_of_ge hcb]
    exact Ico_disjoint_Ico_same.symm

/-- For an intermediate point `b ∈ Set.uIcc a c`, the unordered open-closed intervals `Set.uIoc a b`
and `Set.uIoc b c` are disjoint. -/
theorem disjoint_uIoc_of_mem_uIcc {a b c : α} (h : b ∈ uIcc a c) :
    Disjoint (uIoc a b) (uIoc b c) := by
  rcases mem_uIcc.1 h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · rw [uIoc_of_le hab, uIoc_of_le hbc]
    exact Ioc_disjoint_Ioc_of_le le_rfl
  · rw [uIoc_of_ge hba, uIoc_of_ge hcb]
    exact (Ioc_disjoint_Ioc_of_le le_rfl).symm

/-- Fixing the left endpoint `a`, the map `b ↦ PaperLib.Set.uIco a b` is injective. -/
theorem uIco_injective_left (a : α) : Function.Injective (uIco a) := fun b c h ↦ by
  apply OrderDual.toDual.injective
  apply uIoc_injective_left (OrderDual.toDual a)
  rw [uIoc_toDual, uIoc_toDual, h]

/-- Fixing the right endpoint `a`, the map `b ↦ PaperLib.Set.uIco b a` is injective. -/
theorem uIco_injective_right (a : α) : Function.Injective fun b ↦ uIco b a := by
  simpa only [uIco_comm] using uIco_injective_left a

end LinearOrder

end PaperLib.Set
