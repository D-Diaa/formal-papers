module

public import Mathlib.Data.Finset.Update

import TauCeti.Logic.Function.Update

/-!
# Pointwise and Finite-Set Function Updates

This module complements `Mathlib.Data.Finset.Update` with evaluation rules, agreement criteria
away from a finite set, and sharp setwise mapping, injectivity, image, surjectivity, and
bijectivity characterizations for coordinate updates of functions.

## Main results

* `PaperLib.Function.updateFinset_of_mem`, `PaperLib.Function.updateFinset_of_notMem`: evaluation
  of `Function.updateFinset x s y` inside and outside `s`.
* `PaperLib.Function.forall_notMem_updateFinset_eq_iff`,
  `PaperLib.Function.forall_notMem_updateFinset_eq_iff_of_subset`: characterization of agreement of
  `Function.updateFinset f T w` with `g` outside a finset `S`, and invariance when `T ⊆ S`.
* `PaperLib.Function.forall_mem_updateFinset_eq_of_disjoint`,
  `PaperLib.Set.eqOn_updateFinset_of_disjoint`: agreement of `Function.updateFinset f T w` with `f`
  on any set `U` disjoint from `T`.
* `PaperLib.Set.mapsTo_update_iff_of_notMem`, `PaperLib.Set.mapsTo_update_iff_of_mem`: sharp
  `Set.MapsTo` criteria for `Function.update f a v`.
* `PaperLib.Set.injOn_update_iff_of_notMem`, `PaperLib.Set.injOn_update_iff_of_mem`: sharp
  `Set.InjOn` criteria for `Function.update f a v`.
* `PaperLib.Set.image_update_of_notMem`, `PaperLib.Set.image_update_of_mem`: image of `s` under
  `Function.update f a v`.
* `PaperLib.Set.surjOn_update_iff_of_notMem`, `PaperLib.Set.surjOn_update_iff_of_mem`: sharp
  `Set.SurjOn` criteria for `Function.update f a v`.
* `PaperLib.Set.bijOn_update_iff_of_notMem`, `PaperLib.Set.bijOn_update_iff_of_mem`: sharp
  `Set.BijOn` criteria for `Function.update f a v`.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.

## Tags

function, update, updateFinset, mapsTo, injOn, surjOn, bijOn
-/

public section

namespace PaperLib.Function

section UpdateFinset

open _root_.Function (updateFinset updateFinset_def)

variable {α : Type*} [DecidableEq α]

/-- Evaluating `Function.updateFinset x s y` at `i ∈ s` yields `y ⟨i, hi⟩`. -/
@[scoped simp, scoped grind =]
theorem updateFinset_of_mem {π : α → Sort*} {x : ∀ i, π i} {s : Finset α} {y : ∀ i : ↥s, π i}
    {i : α} (hi : i ∈ s) : updateFinset x s y i = y ⟨i, hi⟩ := by
  simp only [updateFinset_def, dite_eq_left hi]

/-- Evaluating `Function.updateFinset x s y` at `i ∉ s` returns the original value `x i`. -/
@[scoped simp, scoped grind =]
theorem updateFinset_of_notMem {π : α → Sort*} {x : ∀ i, π i} {s : Finset α} {y : ∀ i : ↥s, π i}
    {i : α} (hi : i ∉ s) : updateFinset x s y i = x i := by
  simp only [updateFinset_def, dite_eq_right hi]

/-- Updating `f` on a finset `T` to `w` agrees with `g` away from `S` if and only if `f` agrees
with `g` away from `S ∪ T` and `w` agrees with `g` on `T \ S`. -/
theorem forall_notMem_updateFinset_eq_iff {β : α → Sort*} {S T : Finset α}
    {f g : ∀ x, β x} {w : ∀ x : ↥T, β x} :
    (∀ x ∉ S, updateFinset f T w x = g x) ↔
      (∀ x ∉ S ∪ T, f x = g x) ∧ ∀ (x : α) (hxT : x ∈ T), x ∉ S → w ⟨x, hxT⟩ = g x := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hxT hxS ↦ ?_⟩
    · rw [Finset.mem_union, not_or] at hx
      have hfg := h x hx.1
      rwa [updateFinset_of_notMem hx.2] at hfg
    · have hfg := h x hxS
      rwa [updateFinset_of_mem hxT] at hfg
  · rintro ⟨hf, hw⟩ x hxS
    by_cases hxT : x ∈ T
    · rw [updateFinset_of_mem hxT]
      exact hw x hxT hxS
    · rw [updateFinset_of_notMem hxT]
      exact hf x fun h ↦ (Finset.mem_union.mp h).elim hxS hxT

/-- Updating `f` on a subset `T ⊆ S` does not change whether it agrees with `g` away from `S`. -/
theorem forall_notMem_updateFinset_eq_iff_of_subset {β : α → Sort*} {S T : Finset α}
    {f g : ∀ x, β x} {w : ∀ x : ↥T, β x} (h : T ⊆ S) :
    (∀ x ∉ S, updateFinset f T w x = g x) ↔ ∀ x ∉ S, f x = g x := by
  rw [forall_notMem_updateFinset_eq_iff, Finset.union_eq_left.mpr h]
  exact and_iff_left fun x hxT hxS ↦ (hxS (h hxT)).elim

/-- Updating a dependent function `f` on a finset `T` disjoint from a set `U` preserves its values
at every point of `U`. -/
theorem forall_mem_updateFinset_eq_of_disjoint {β : α → Sort*} {U : Set α} {T : Finset α}
    (f : ∀ x, β x) (w : ∀ x : ↥T, β x) (h : Disjoint U (T : Set α)) :
    ∀ x ∈ U, updateFinset f T w x = f x :=
  fun _ hx ↦ updateFinset_of_notMem (mt Finset.mem_coe.mpr (Set.disjoint_left.mp h hx))

end UpdateFinset

end PaperLib.Function

namespace PaperLib.Set

section UpdateSetwise

open _root_.Set (BijOn EqOn InjOn MapsTo SurjOn eqOn_update_of_notMem injOn_update_of_injOn_diff
  mem_insert mem_insert_of_mem sdiff_singleton_subset_iff)

variable {α β : Type*} [DecidableEq α] {f : α → β} {s : Set α} {t : Set β} {a : α} {v : β}

/-- Updating a function on a finset `T` disjoint from a set `U` preserves its values on `U`. -/
theorem eqOn_updateFinset_of_disjoint {U : Set α} {T : Finset α} {w : ↥T → β}
    (h : Disjoint U (T : Set α)) : EqOn f (Function.updateFinset f T w) U :=
  fun x hx ↦ (PaperLib.Function.forall_mem_updateFinset_eq_of_disjoint f w h x hx).symm

/-- Updating `f` outside `s` does not change whether `f` maps `s` into `t`. -/
@[scoped simp]
theorem mapsTo_update_iff_of_notMem (ha : a ∉ s) :
    MapsTo (Function.update f a v) s t ↔ MapsTo f s t :=
  (eqOn_update_of_notMem ha v).symm.mapsTo_iff

/-- For `a ∈ s`, `Function.update f a v` maps `s` into `t` if and only if `f` maps `s \ {a}` into
`t` and `v ∈ t`. -/
theorem mapsTo_update_iff_of_mem (ha : a ∈ s) :
    MapsTo (Function.update f a v) s t ↔ MapsTo f (s \ {a}) t ∧ v ∈ t := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hxt := h hx.1
      rwa [Function.update_of_ne hx.2] at hxt
    · have hvt := h ha
      rwa [Function.update_self] at hvt
  · rintro ⟨hf, hv⟩ x hx
    rcases eq_or_ne x a with rfl | hne
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hne]
      exact hf ⟨hx, hne⟩

/-- Updating `f` outside `s` does not change whether `f` is injective on `s`. -/
@[scoped simp]
theorem injOn_update_iff_of_notMem (ha : a ∉ s) :
    InjOn (Function.update f a v) s ↔ InjOn f s :=
  (eqOn_update_of_notMem ha v).symm.injOn_iff

/-- For `a ∈ s`, `Function.update f a v` is injective on `s` if and only if `f` is injective on
`s \ {a}` and avoids `v` on `s \ {a}`. -/
theorem injOn_update_iff_of_mem (ha : a ∈ s) :
    InjOn (Function.update f a v) s ↔ InjOn f (s \ {a}) ∧ ∀ x ∈ s, x ≠ a → f x ≠ v := by
  constructor
  · intro h
    refine ⟨fun x₁ hx₁ x₂ hx₂ hfx ↦ h hx₁.1 hx₂.1 ?_, fun x hx hne hfv ↦ hne (h hx ha ?_)⟩
    · rwa [Function.update_of_ne hx₁.2, Function.update_of_ne hx₂.2]
    · rwa [Function.update_of_ne hne, Function.update_self]
  · exact fun ⟨hf, hv⟩ ↦ injOn_update_of_injOn_diff hf hv

/-- Updating `f` outside `s` leaves the image `f '' s` unchanged. -/
@[scoped simp]
theorem image_update_of_notMem (ha : a ∉ s) :
    Function.update f a v '' s = f '' s :=
  (eqOn_update_of_notMem ha v).symm.image_eq

/-- For `a ∈ s`, the image of `s` under `Function.update f a v` is `insert v (f '' (s \ {a}))`. -/
theorem image_update_of_mem (ha : a ∈ s) :
    Function.update f a v '' s = insert v (f '' (s \ {a})) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases eq_or_ne x a with rfl | hne
    · rw [Function.update_self]
      exact mem_insert v _
    · rw [Function.update_of_ne hne]
      exact mem_insert_of_mem v ⟨x, ⟨hx, hne⟩, rfl⟩
  · rintro (hy | ⟨x, ⟨hx, hne⟩, rfl⟩)
    · exact ⟨a, ha, (Function.update_self a v f).trans hy.symm⟩
    · exact ⟨x, hx, Function.update_of_ne hne v f⟩

/-- Updating `f` outside `s` does not change whether `f` maps `s` surjectively onto `t`. -/
@[scoped simp]
theorem surjOn_update_iff_of_notMem (ha : a ∉ s) :
    SurjOn (Function.update f a v) s t ↔ SurjOn f s t :=
  (eqOn_update_of_notMem ha v).symm.surjOn_iff

/-- For `a ∈ s`, `Function.update f a v` maps `s` surjectively onto `t` if and only if `f` maps
`s \ {a}` surjectively onto `t \ {v}`. -/
theorem surjOn_update_iff_of_mem (ha : a ∈ s) :
    SurjOn (Function.update f a v) s t ↔ SurjOn f (s \ {a}) (t \ {v}) := by
  rw [SurjOn, SurjOn, image_update_of_mem ha, sdiff_singleton_subset_iff]

/-- Updating `f` outside `s` does not change whether `f` restricts to a bijection from `s` onto
`t`. -/
@[scoped simp]
theorem bijOn_update_iff_of_notMem (ha : a ∉ s) :
    BijOn (Function.update f a v) s t ↔ BijOn f s t :=
  (eqOn_update_of_notMem ha v).symm.bijOn_iff

/-- For `a ∈ s`, `Function.update f a v` restricts to a bijection from `s` onto `t` if and only if
`v ∈ t` and `f` restricts to a bijection from `s \ {a}` onto `t \ {v}`. -/
theorem bijOn_update_iff_of_mem (ha : a ∈ s) :
    BijOn (Function.update f a v) s t ↔ v ∈ t ∧ BijOn f (s \ {a}) (t \ {v}) := by
  constructor
  · intro h
    obtain ⟨hm, hv⟩ := (mapsTo_update_iff_of_mem ha).mp h.mapsTo
    obtain ⟨hi, hne⟩ := (injOn_update_iff_of_mem ha).mp h.injOn
    have hs := (surjOn_update_iff_of_mem ha).mp h.surjOn
    exact ⟨hv, fun x hx ↦ ⟨hm hx, hne x hx.1 hx.2⟩, hi, hs⟩
  · rintro ⟨hv, hbij⟩
    refine ⟨(mapsTo_update_iff_of_mem ha).mpr ⟨fun x hx ↦ (hbij.mapsTo hx).1, hv⟩,
      (injOn_update_iff_of_mem ha).mpr ⟨hbij.injOn, fun x hx hne ↦ (hbij.mapsTo ⟨hx, hne⟩).2⟩,
      (surjOn_update_iff_of_mem ha).mpr hbij.surjOn⟩

end UpdateSetwise

end PaperLib.Set
