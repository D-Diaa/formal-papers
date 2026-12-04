module

public import TauCeti.NoncommutativeGeometry.UniversalDifferential.DGAlgebra

/-!
# Basic Grading and Direct-Sum Helpers for Universal Differential Forms

This module collects shared grading, direct-sum evaluation, and additive-group instance helpers for
the graded `k`-module `⨁ n, UniversalForms k A n` of universal differential forms over a possibly
nonunital ring `A` equipped with a `k`-module structure.

## Main declarations

- `TauCeti.UniversalForms.instAddCommGroup`: scoped shortcut `AddCommGroup` instance on
  `UniversalForms k A n`.
- `TauCeti.UniversalForms.eq_of_mem_grading`: dichotomy for elements of `grading k A p` as either
  zero or a homogeneous summand `DirectSum.of _ n ω` with `p = n`.
- `TauCeti.UniversalForms.mem_grading_zero_iff`, `TauCeti.UniversalForms.mem_grading_one_iff`:
  degree-`0` and degree-`1` specializations of `mem_grading_natCast_iff`.
- `TauCeti.UniversalForms.toModule_of`: specialization of `DirectSum.toModule_lof` (via
  `DirectSum.lof_eq_of`) evaluating `DirectSum.toModule k ℕ M φ` on `DirectSum.of _ n ω`.

## Implementation notes

The declarations remain in `TauCeti.UniversalForms` to match the upstream
`TauCeti.NoncommutativeGeometry.UniversalDifferential.DGAlgebra` module and preserve compatibility
with downstream importers.
-/

public section

open scoped DirectSum

namespace TauCeti.UniversalForms

universe u v

section Grading

variable {k : Type u} {A : Type v} [CommRing k] [NonUnitalRing A] [Module k A]

/-- Scoped shortcut `AddCommGroup` instance on `UniversalForms k A n`, avoiding pending-depth
exhaustion when synthesizing `Ring (⨁ n, UniversalForms k A n)` for unital `k`-algebras `A`
without polluting global `TensorProduct` typeclass search for unrelated importers. -/
noncomputable scoped instance instAddCommGroup (n : ℕ) : AddCommGroup (UniversalForms k A n) :=
  TensorProduct.addCommGroup

/-- Every homogeneous element `x ∈ grading k A p` is either `0` (in particular whenever `p < 0`)
or of the form `DirectSum.of _ n ω` for some `n : ℕ` with `p = n` and
`ω : UniversalForms k A n`. -/
theorem eq_of_mem_grading {p : ℤ} {x : ⨁ n, UniversalForms k A n} (hx : x ∈ grading k A p) :
    x = 0 ∨ ∃ (n : ℕ) (ω : UniversalForms k A n), p = n ∧ DirectSum.of _ n ω = x := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [grading_of_neg hp, Submodule.mem_bot] at hx
    exact Or.inl hx
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨ω, hω⟩ := mem_grading_natCast_iff.mp hx
    exact Or.inr ⟨n, ω, rfl, hω⟩

/-- An element of `⨁ n, UniversalForms k A n` lies in `grading k A 0` if and only if it is the
direct-sum inclusion of a degree-`0` universal form `ω : UniversalForms k A 0`. This specializes
`mem_grading_natCast_iff` to degree `0`. -/
theorem mem_grading_zero_iff {x : ⨁ n, UniversalForms k A n} :
    x ∈ grading k A 0 ↔ ∃ ω : UniversalForms k A 0, DirectSum.of _ 0 ω = x := by
  rw [← Nat.cast_zero]
  exact mem_grading_natCast_iff

/-- An element of `⨁ n, UniversalForms k A n` lies in `grading k A 1` if and only if it is the
direct-sum inclusion of a degree-`1` universal form `ω : UniversalForms k A 1`. This specializes
`mem_grading_natCast_iff` to degree `1`. -/
theorem mem_grading_one_iff {x : ⨁ n, UniversalForms k A n} :
    x ∈ grading k A 1 ↔ ∃ ω : UniversalForms k A 1, DirectSum.of _ 1 ω = x := by
  rw [← Nat.cast_one]
  exact mem_grading_natCast_iff

end Grading

/-- Evaluating `DirectSum.toModule k ℕ M φ` on a homogeneous summand `DirectSum.of _ n ω` recovers
`φ n ω`. This specializes `DirectSum.toModule_lof` (via `DirectSum.lof_eq_of`) to
`UniversalForms k A`. -/
theorem toModule_of {k : Type u} {A : Type v} {M : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [AddCommMonoid M] [Module k M]
    (φ : ∀ n : ℕ, UniversalForms k A n →ₗ[k] M) (n : ℕ) (ω : UniversalForms k A n) :
    DirectSum.toModule k ℕ M φ (DirectSum.of _ n ω) = φ n ω := by
  rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]

end TauCeti.UniversalForms
