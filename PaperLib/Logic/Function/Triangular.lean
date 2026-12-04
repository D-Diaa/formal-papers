/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.EquivFin
import TauCeti.Logic.Function.Triangular

/-!
# Injectivity and Bijectivity of Triangular Pivot Families

Given a pairing `f : κ → M → N`, a family of column elements `z : ι → M`, and a family of row
indices `π : ι → κ`, if `f (π i) (z j)` vanishes whenever `i` and `j` stand in a trichotomous
relation `r i j` while every diagonal entry `f (π j) (z j)` is distinct from the distinguished
zero element, then both `π` and `z` are injective. Specializing `r` to `<` and `>` on a linear
order recovers upper- and lower-triangular pivot distinctness (complementing
`Function.Injective.of_triangular` from `TauCeti.Logic.Function.Triangular`), and when `ι` and `κ`
are finite types of equal cardinality, injectivity of `π` upgrades to bijectivity. All results are
proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Function.Injective.of_triangular_rel`: row-pivot map `π` is injective under
  trichotomous off-diagonal vanishing and nonvanishing diagonal entries.
* `PaperLib.Function.Injective.of_triangular_rel_right`: column map `z` is injective under
  trichotomous off-diagonal vanishing and nonvanishing diagonal entries.
* `PaperLib.Function.Injective.of_triangular_right`: column map `z` is injective for an
  upper-triangular pairing over a `LinearOrder`.
* `PaperLib.Function.Injective.of_lowerTriangular`: row-pivot map `π` is injective for a
  lower-triangular pairing over a `LinearOrder`.
* `PaperLib.Function.Injective.of_lowerTriangular_right`: column map `z` is injective for a
  lower-triangular pairing over a `LinearOrder`.
* `PaperLib.Function.Bijective.of_triangular_rel`: `π` is bijective between finite types of equal
  cardinality under trichotomous triangularity.
* `PaperLib.Function.Bijective.of_triangular`: `π` is bijective between finite types of equal
  cardinality under upper triangularity.
* `PaperLib.Function.Bijective.of_lowerTriangular`: `π` is bijective between finite types of equal
  cardinality under lower triangularity.
* `PaperLib.Function.exists_triangular_pivot_int`: existence of a strictly upper-triangular
  pairing on `ℤ` with injective row and column maps.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer, ISBN 978-0-387-95385-4,
  DOI 10.1007/978-1-4613-0041-0.
* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.

## Tags

function, triangular, injective, bijective, pivot
-/

public section

namespace PaperLib.Function

open _root_.Function (Injective Bijective swap)

/-- If `r` is a trichotomous relation on `ι` such that `f (π i) (z j) = zero` whenever `r i j` and
`f (π j) (z j) ≠ zero` for every `j`, then the row-pivot map `π` is injective. -/
theorem Injective.of_triangular_rel {ι κ M N : Type*} (r : ι → ι → Prop) [Std.Trichotomous r]
    {zero : N} {f : κ → M → N} {z : ι → M} {π : ι → κ}
    (h₀ : ∀ i j, r i j → f (π i) (z j) = zero) (hp : ∀ j, f (π j) (z j) ≠ zero) :
    Injective π :=
  fun i j hij ↦ Std.Trichotomous.trichotomous (r := r) i j
    (fun h ↦ hp j (hij ▸ h₀ i j h)) (fun h ↦ hp i (hij.symm ▸ h₀ j i h))

/-- If `r` is a trichotomous relation on `ι` such that `f (π i) (z j) = zero` whenever `r i j` and
`f (π j) (z j) ≠ zero` for every `j`, then the column map `z` is injective. -/
theorem Injective.of_triangular_rel_right {ι κ M N : Type*} (r : ι → ι → Prop)
    [Std.Trichotomous r] {zero : N} {f : κ → M → N} {z : ι → M} {π : ι → κ}
    (h₀ : ∀ i j, r i j → f (π i) (z j) = zero) (hp : ∀ j, f (π j) (z j) ≠ zero) :
    Injective z :=
  fun i j hij ↦ Std.Trichotomous.trichotomous (r := r) i j
    (fun h ↦ hp i (hij.symm ▸ h₀ i j h)) (fun h ↦ hp j (hij ▸ h₀ j i h))

/-- In an upper-triangular pairing over a linearly ordered index type `ι`, if `f (π i) (z j) = 0`
for `i < j` while `f (π j) (z j) ≠ 0` for all `j`, then the column map `z` is injective. -/
theorem Injective.of_triangular_right {ι κ M N : Type*} [LinearOrder ι] [Zero N]
    {f : κ → M → N} {z : ι → M} {π : ι → κ}
    (h₀ : ∀ i j, i < j → f (π i) (z j) = 0) (hp : ∀ j, f (π j) (z j) ≠ 0) :
    Injective z :=
  Injective.of_triangular_rel_right (· < ·) h₀ hp

/-- In a lower-triangular pairing over a linearly ordered index type `ι`, if `f (π i) (z j) = 0`
for `j < i` while `f (π j) (z j) ≠ 0` for all `j`, then the row-pivot map `π` is injective. -/
theorem Injective.of_lowerTriangular {ι κ M N : Type*} [LinearOrder ι] [Zero N]
    {f : κ → M → N} {z : ι → M} {π : ι → κ}
    (h₀ : ∀ i j, j < i → f (π i) (z j) = 0) (hp : ∀ j, f (π j) (z j) ≠ 0) :
    Injective π :=
  Injective.of_triangular_rel (swap (· < ·)) h₀ hp

/-- In a lower-triangular pairing over a linearly ordered index type `ι`, if `f (π i) (z j) = 0`
for `j < i` while `f (π j) (z j) ≠ 0` for all `j`, then the column map `z` is injective. -/
theorem Injective.of_lowerTriangular_right {ι κ M N : Type*} [LinearOrder ι] [Zero N]
    {f : κ → M → N} {z : ι → M} {π : ι → κ}
    (h₀ : ∀ i j, j < i → f (π i) (z j) = 0) (hp : ∀ j, f (π j) (z j) ≠ 0) :
    Injective z :=
  Injective.of_triangular_rel_right (swap (· < ·)) h₀ hp

/-- Between finite types `ι` and `κ` of equal cardinality, a row-pivot map `π : ι → κ` of a
pairing triangular with respect to a trichotomous relation `r` is bijective. -/
theorem Bijective.of_triangular_rel {ι κ M N : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ι → Prop) [Std.Trichotomous r] {zero : N} {f : κ → M → N} {z : ι → M} {π : ι → κ}
    (h₀ : ∀ i j, r i j → f (π i) (z j) = zero) (hp : ∀ j, f (π j) (z j) ≠ zero)
    (hcard : Fintype.card ι = Fintype.card κ) : Bijective π :=
  (Fintype.bijective_iff_injective_and_card π).mpr ⟨Injective.of_triangular_rel r h₀ hp, hcard⟩

/-- Between finite types `ι` and `κ` of equal cardinality with `ι` linearly ordered, an
upper-triangular row-pivot map `π : ι → κ` is bijective. -/
theorem Bijective.of_triangular {ι κ M N : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]
    [Zero N] {f : κ → M → N} {z : ι → M} {π : ι → κ}
    (h₀ : ∀ i j, i < j → f (π i) (z j) = 0) (hp : ∀ j, f (π j) (z j) ≠ 0)
    (hcard : Fintype.card ι = Fintype.card κ) : Bijective π :=
  (Fintype.bijective_iff_injective_and_card π).mpr
    ⟨_root_.Function.Injective.of_triangular h₀ hp, hcard⟩

/-- Between finite types `ι` and `κ` of equal cardinality with `ι` linearly ordered, a
lower-triangular row-pivot map `π : ι → κ` is bijective. -/
theorem Bijective.of_lowerTriangular {ι κ M N : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]
    [Zero N] {f : κ → M → N} {z : ι → M} {π : ι → κ}
    (h₀ : ∀ i j, j < i → f (π i) (z j) = 0) (hp : ∀ j, f (π j) (z j) ≠ 0)
    (hcard : Fintype.card ι = Fintype.card κ) : Bijective π :=
  (Fintype.bijective_iff_injective_and_card π).mpr ⟨Injective.of_lowerTriangular h₀ hp, hcard⟩

/-- There exist a pairing `f : ℤ → ℤ → ℤ` and maps `z, π : ℤ → ℤ` forming a strictly
upper-triangular pivot family (`f (π i) (z j) = 0` for `i < j` and `f (π j) (z j) ≠ 0` for all
`j`) whose row and column maps `π` and `z` are injective. -/
theorem exists_triangular_pivot_int :
    ∃ (f : ℤ → ℤ → ℤ) (z π : ℤ → ℤ),
      (∀ i j, i < j → f (π i) (z j) = 0) ∧ (∀ j, f (π j) (z j) ≠ 0) ∧
      Injective π ∧ Injective z := by
  let f : ℤ → ℤ → ℤ := fun i j ↦ if i < j then 0 else 1
  have h₀ : ∀ i j, i < j → f (id i) (id j) = 0 := fun _ _ h ↦ ite_eq_left h
  have hp : ∀ j, f (id j) (id j) ≠ 0 := fun j ↦ by simp [f]
  exact ⟨f, id, id, h₀, hp, _root_.Function.Injective.of_triangular h₀ hp,
    Injective.of_triangular_right h₀ hp⟩

end PaperLib.Function
