module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Equiv.Set

import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Set.Finite.Basic
import TauCeti.Logic.Equiv.Set

/-!
# Set-Stabilizing Equivalences and Finite-Set Rigidity

This module complements `Mathlib.Logic.Equiv.Set` and `TauCeti.Logic.Equiv.Set` with set-transport
characterizations for equivalences `e : α ≃ β` and finite-set rigidity for permutations
`e : Equiv.Perm α`, proved under standard Lean axioms.

## Main results

* `PaperLib.Equiv.mapsTo_and_mapsTo_symm_iff_image_eq`,
  `PaperLib.Equiv.mapsTo_and_mapsTo_symm_iff_preimage_eq`,
  `PaperLib.Equiv.bijOn_iff_mapsTo_and_mapsTo_symm`,
  `PaperLib.Equiv.bijOn_iff_preimage_eq`,
  `PaperLib.Equiv.bijOn_iff_forall_apply_mem_iff`,
  `PaperLib.Equiv.bijOn_compl_iff`: characterizations of two-sided `Set.MapsTo`, image/preimage
  equalities, `Set.BijOn`, pointwise membership transport, and complement preservation under an
  equivalence `e : α ≃ β`.
* `PaperLib.Equiv.forall_coe_eq_iff_eq_bijOn_equiv`: uniqueness characterization converse to
  `Equiv.bijOn_of_coe_eq` for the subtype equivalence `hg.equiv` induced by `hg : Set.BijOn g s t`.
* `PaperLib.Equiv.Perm.bijOn_of_mapsTo_of_finite`,
  `PaperLib.Equiv.Perm.mapsTo_symm_of_mapsTo_of_finite`,
  `PaperLib.Equiv.Perm.image_eq_self_of_mapsTo_of_finite`: finite-set rigidity for permutations
  mapping a finite set into itself.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions) & Ch. 6 (Cardinal Numbers), ISBN 978-0-12-238440-0.

## Tags

equiv, bijection, mapsTo, bijOn, finite set, permutation
-/

public section

namespace PaperLib.Equiv

section SetTransport

variable {α β : Type*}

/-- For `e : α ≃ β`, `e` maps `s` into `t` and `e.symm` maps `t` into `s` if and only if
`e '' s = t`. -/
theorem mapsTo_and_mapsTo_symm_iff_image_eq (e : α ≃ β) (s : Set α) (t : Set β) :
    Set.MapsTo e s t ∧ Set.MapsTo e.symm t s ↔ e '' s = t :=
  ⟨fun ⟨h₁, h₂⟩ ↦ Set.Subset.antisymm (Set.image_subset_iff.mpr h₁)
    (fun y hy ↦ ⟨e.symm y, h₂ hy, e.apply_symm_apply y⟩),
    by rintro rfl; exact ⟨Set.mapsTo_image e s, fun y hy ↦ by simpa using hy⟩⟩

/-- For `e : α ≃ β`, `e` maps `s` into `t` and `e.symm` maps `t` into `s` if and only if
`e ⁻¹' t = s`. -/
theorem mapsTo_and_mapsTo_symm_iff_preimage_eq (e : α ≃ β) (s : Set α) (t : Set β) :
    Set.MapsTo e s t ∧ Set.MapsTo e.symm t s ↔ e ⁻¹' t = s := by
  rw [mapsTo_and_mapsTo_symm_iff_image_eq, ← e.eq_preimage_iff_image_eq, eq_comm]

/-- For `e : α ≃ β`, `Set.BijOn e s t` holds if and only if `e` maps `s` into `t` and `e.symm`
maps `t` into `s`. -/
theorem bijOn_iff_mapsTo_and_mapsTo_symm (e : α ≃ β) (s : Set α) (t : Set β) :
    Set.BijOn e s t ↔ Set.MapsTo e s t ∧ Set.MapsTo e.symm t s := by
  rw [← e.image_eq_iff_bijOn, mapsTo_and_mapsTo_symm_iff_image_eq]

/-- For `e : α ≃ β`, `Set.BijOn e s t` holds if and only if `e ⁻¹' t = s`. -/
theorem bijOn_iff_preimage_eq (e : α ≃ β) (s : Set α) (t : Set β) :
    Set.BijOn e s t ↔ e ⁻¹' t = s := by
  rw [bijOn_iff_mapsTo_and_mapsTo_symm, mapsTo_and_mapsTo_symm_iff_preimage_eq]

/-- For `e : α ≃ β`, `Set.BijOn e s t` holds if and only if `e x ∈ t ↔ x ∈ s` for every `x : α`. -/
theorem bijOn_iff_forall_apply_mem_iff (e : α ≃ β) (s : Set α) (t : Set β) :
    Set.BijOn e s t ↔ ∀ x, e x ∈ t ↔ x ∈ s := by
  rw [bijOn_iff_mapsTo_and_mapsTo_symm, ← _root_.Equiv.forall_apply_mem_iff_iff_mapsTo]

/-- An equivalence `e : α ≃ β` maps `sᶜ` bijectively onto `tᶜ` if and only if it maps `s`
bijectively onto `t`. -/
@[scoped simp, scoped grind =]
theorem bijOn_compl_iff (e : α ≃ β) (s : Set α) (t : Set β) :
    Set.BijOn e sᶜ tᶜ ↔ Set.BijOn e s t := by
  rw [bijOn_iff_forall_apply_mem_iff, bijOn_iff_forall_apply_mem_iff]
  exact forall_congr' fun _ ↦ not_iff_not

end SetTransport

section BijOnEquiv

variable {α β : Type*} {s : Set α} {t : Set β} {g : α → β}

/-- Converse uniqueness to `Equiv.bijOn_of_coe_eq`: for `hg : Set.BijOn g s t`, an equivalence
`e' : s ≃ t` satisfies `(e' z : β) = g z` for all `z : s` if and only if `e' = hg.equiv`. -/
theorem forall_coe_eq_iff_eq_bijOn_equiv (hg : Set.BijOn g s t) (e' : s ≃ t) :
    (∀ z : s, (e' z : β) = g z) ↔ e' = hg.equiv :=
  ⟨fun h ↦ _root_.Equiv.ext fun z ↦ Subtype.ext (h z), fun h _ ↦ h ▸ rfl⟩

end BijOnEquiv

namespace Perm

section FiniteRigidity

variable {α : Type*} {e : _root_.Equiv.Perm α} {s : Set α}

/-- A permutation mapping a finite set `s` into itself maps `s` bijectively onto `s`. -/
theorem bijOn_of_mapsTo_of_finite (hs : s.Finite) (h : Set.MapsTo e s s) :
    Set.BijOn e s s :=
  (hs.injOn_iff_bijOn_of_mapsTo h).mp e.injective.injOn

/-- If a permutation `e` maps a finite set `s` into itself, then `e.symm` also maps `s` into `s`. -/
theorem mapsTo_symm_of_mapsTo_of_finite (hs : s.Finite) (h : Set.MapsTo e s s) :
    Set.MapsTo e.symm s s :=
  ((bijOn_iff_mapsTo_and_mapsTo_symm e s s).mp (bijOn_of_mapsTo_of_finite hs h)).2

/-- If a permutation `e` maps a finite set `s` into itself, then `e '' s = s`. -/
theorem image_eq_self_of_mapsTo_of_finite (hs : s.Finite) (h : Set.MapsTo e s s) :
    e '' s = s :=
  (bijOn_of_mapsTo_of_finite hs h).image_eq

end FiniteRigidity

end Perm

section IntCounterexample

-- Sharpness witnesses: finiteness cannot be omitted in `Perm.bijOn_of_mapsTo_of_finite` or
-- `Perm.mapsTo_symm_of_mapsTo_of_finite`, as shown by `n ↦ n + 1` on `{n : ℤ | 0 ≤ n}`.
private theorem mapsTo_addRight_one_nonneg_int :
    Set.MapsTo (_root_.Equiv.addRight (1 : ℤ)) {n : ℤ | 0 ≤ n} {n : ℤ | 0 ≤ n} := by
  intro n hn
  change 0 ≤ n + 1
  change 0 ≤ n at hn
  omega

private theorem not_mapsTo_symm_addRight_one_nonneg_int :
    ¬ Set.MapsTo (_root_.Equiv.addRight (1 : ℤ)).symm {n : ℤ | 0 ≤ n} {n : ℤ | 0 ≤ n} := by
  intro h
  have h0 : (0 : ℤ) ∈ {n : ℤ | 0 ≤ n} := by simp
  have hneg := h h0
  change 0 ≤ (0 : ℤ) - 1 at hneg
  omega

example :
    Set.MapsTo (_root_.Equiv.addRight (1 : ℤ)) {n : ℤ | 0 ≤ n} {n : ℤ | 0 ≤ n} ∧
    ¬ Set.MapsTo (_root_.Equiv.addRight (1 : ℤ)).symm {n : ℤ | 0 ≤ n} {n : ℤ | 0 ≤ n} ∧
    ¬ Set.BijOn (_root_.Equiv.addRight (1 : ℤ)) {n : ℤ | 0 ≤ n} {n : ℤ | 0 ≤ n} := by
  refine ⟨mapsTo_addRight_one_nonneg_int, not_mapsTo_symm_addRight_one_nonneg_int, ?_⟩
  rw [bijOn_iff_mapsTo_and_mapsTo_symm]
  exact fun h ↦ not_mapsTo_symm_addRight_one_nonneg_int h.2

end IntCounterexample

end PaperLib.Equiv
