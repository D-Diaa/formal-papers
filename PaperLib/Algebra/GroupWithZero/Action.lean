/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.WithZero
import TauCeti.Algebra.GroupWithZero.Action.Basic

/-!
# Actions of Groups with Zero, Regular Scalars, and Unit-Orbit Decompositions

Zero-divisor-free scalar multiplication and regularity characterizations for `MulActionWithZero` of
a group with zero on a pointed type (without requiring addition on the target), decomposition of
`G₀`-orbits into `{0}` and `G₀ˣ`-orbits, and scalar-division rescaling identities extending
`TauCeti.div_mul_smul_smul_cancel_left`. All results are proved unconditionally under standard Lean
axioms.

## Main results

* `PaperLib.GroupWithZero.instNoZeroSMulDivisorsOfMulActionWithZero`: scoped `NoZeroSMulDivisors`
  instance for any `MulActionWithZero` of a group with zero on a pointed type.
* `PaperLib.MulActionWithZero.smul_eq_zero_iff`: `a • x = 0 ↔ a = 0 ∨ x = 0` for a
  `MulActionWithZero` of a group with zero.
* `PaperLib.MulActionWithZero.isSMulRegular_iff_ne_zero`: on a nontrivial pointed type,
  `IsSMulRegular M a ↔ a ≠ 0`.
* `PaperLib.MulActionWithZero.orbitRel_units_iff`: characterization of the `G₀ˣ`-orbit equivalence
  relation by nonzero scalar multiples.
* `PaperLib.MulActionWithZero.orbit_zero`, `PaperLib.MulActionWithZero.orbit_units_zero`,
  `PaperLib.MulActionWithZero.zero_mem_orbit_units_iff`: orbit characterizations of the basepoint
  `0`.
* `PaperLib.MulActionWithZero.orbit_eq_insert_zero_orbit_units`: decomposition
  `MulAction.orbit G₀ x = insert 0 (MulAction.orbit G₀ˣ x)`.
* `PaperLib.MulAction.div_mul_smul_inv_smul_cancel`,
  `PaperLib.MulAction.div_mul_smul_smul_cancel_right`: scalar-division rescaling identities valid
  even when the denominator is `0`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Chapter
  I, ISBN 3-540-64243-9, Zbl 0904.00001.
* A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups* (1964), American
  Mathematical Society, Providence, RI.
* J. S. Golan, *Semirings and their Applications* (1999), Kluwer Academic Publishers, Dordrecht,
  doi:10.1007/978-94-015-9333-5.
-/

public section

namespace PaperLib

namespace GroupWithZero

/-- Any `MulActionWithZero` of a group with zero `G₀` on a pointed type `M` has no zero scalar
divisors, without requiring an additive structure on `M`. Scoped to `PaperLib.GroupWithZero` to
avoid registering an orphan global instance on Mathlib's `NoZeroSMulDivisors`. -/
scoped instance (priority := 100) instNoZeroSMulDivisorsOfMulActionWithZero
    {G₀ M : Type*} [GroupWithZero G₀] [Zero M] [MulActionWithZero G₀ M] :
    NoZeroSMulDivisors G₀ M where
  eq_zero_or_eq_zero_of_smul_eq_zero {a x} h :=
    or_iff_not_imp_left.mpr fun ha ↦ by rw [← inv_smul_smul₀ ha x, h, smul_zero]

end GroupWithZero

namespace MulActionWithZero

section RegularAndOrbits

open scoped PaperLib.GroupWithZero

variable {G₀ M : Type*} [GroupWithZero G₀] [Zero M] [MulActionWithZero G₀ M]

/-- For an action with zero of a group with zero `G₀` on a pointed type `M`, `a • x = 0` holds if
and only if `a = 0` or `x = 0`. -/
theorem smul_eq_zero_iff {a : G₀} {x : M} : a • x = 0 ↔ a = 0 ∨ x = 0 := by
  refine ⟨eq_zero_or_eq_zero_of_smul_eq_zero, ?_⟩
  rintro (rfl | rfl)
  · exact zero_smul G₀ x
  · exact smul_zero a

/-- For an action with zero of a group with zero `G₀` on a nontrivial pointed type `M`, a scalar
`a : G₀` acts injectively on `M` if and only if `a ≠ 0`. -/
theorem isSMulRegular_iff_ne_zero [Nontrivial M] {a : G₀} :
    IsSMulRegular M a ↔ a ≠ 0 := by
  refine ⟨fun h ha ↦ ?_, fun ha x y hxy ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    exact hxy (h (by simp [ha]))
  · dsimp only at hxy
    rw [← inv_smul_smul₀ ha x, hxy, inv_smul_smul₀ ha]

/-- Two points `x, y : M` lie in the same `G₀ˣ`-orbit if and only if `c • x = y` for some nonzero
scalar `c : G₀`. -/
theorem orbitRel_units_iff {x y : M} :
    MulAction.orbitRel G₀ˣ M x y ↔ ∃ c : G₀, c ≠ 0 ∧ c • x = y := by
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(u⁻¹ : G₀ˣ), (u⁻¹ : G₀ˣ).ne_zero, ?_⟩,
    fun ⟨c, hc, hcx⟩ ↦ ⟨(Units.mk0 c hc)⁻¹, ?_⟩⟩
  · rw [← Units.smul_def, ← hu, inv_smul_smul]
  · rw [← hcx, ← Units.smul_mk0 hc, inv_smul_smul]

/-- The `G₀`-orbit of `0 : M` is `{0}`. -/
@[scoped simp, scoped grind =]
theorem orbit_zero : MulAction.orbit G₀ (0 : M) = {0} := by
  ext y
  simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨c, rfl⟩; exact smul_zero c, fun hy ↦ ⟨1, (one_smul G₀ (0 : M)).trans hy.symm⟩⟩

/-- The `G₀ˣ`-orbit of `0 : M` is `{0}`. -/
@[scoped simp, scoped grind =]
theorem orbit_units_zero : MulAction.orbit G₀ˣ (0 : M) = {0} := by
  ext y
  simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ⟨1, (one_smul G₀ˣ (0 : M)).trans hy.symm⟩⟩
  rintro ⟨u, rfl⟩
  rw [Units.smul_def, smul_zero]

/-- Zero belongs to the `G₀ˣ`-orbit of `x : M` if and only if `x = 0`. -/
@[scoped simp, scoped grind =]
theorem zero_mem_orbit_units_iff {x : M} :
    (0 : M) ∈ MulAction.orbit G₀ˣ x ↔ x = 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, ?_⟩
  · dsimp only at hu
    rw [← inv_smul_smul u x, hu, Units.smul_def, smul_zero]
  · rintro rfl
    exact MulAction.mem_orbit_self (0 : M)

/-- For any `x : M`, the `G₀`-orbit of `x` equals `insert 0 (MulAction.orbit G₀ˣ x)`. -/
theorem orbit_eq_insert_zero_orbit_units (x : M) :
    MulAction.orbit G₀ x = insert 0 (MulAction.orbit G₀ˣ x) := by
  ext y
  simp only [MulAction.mem_orbit_iff, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    obtain rfl | hc := eq_or_ne c 0
    · exact Or.inl (zero_smul G₀ x)
    · exact Or.inr ⟨Units.mk0 c hc, Units.smul_mk0 hc x⟩
  · rintro (rfl | ⟨u, rfl⟩)
    · exact ⟨0, zero_smul G₀ x⟩
    · exact ⟨u, rfl⟩

end RegularAndOrbits

end MulActionWithZero

namespace MulAction

/-- Rescaling `k⁻¹ • v` by `a / b * k` for `k ≠ 0` recovers `(a / b) • v`, even when `b = 0`. -/
theorem div_mul_smul_inv_smul_cancel {K M : Type*} [GroupWithZero K] [MulAction K M]
    {k : K} (hk : k ≠ 0) (a b : K) (v : M) :
    (a / b * k) • k⁻¹ • v = (a / b) • v := by
  rw [mul_smul, smul_inv_smul₀ hk]

/-- Over a commutative group with zero, rescaling `k • v` by `a / (b * k)` for `k ≠ 0` recovers
`(a / b) • v`, even when `b = 0`. -/
theorem div_mul_smul_smul_cancel_right {K M : Type*} [CommGroupWithZero K] [MulAction K M]
    {k : K} (hk : k ≠ 0) (a b : K) (v : M) :
    (a / (b * k)) • k • v = (a / b) • v := by
  rw [mul_comm b k, TauCeti.div_mul_smul_smul_cancel_left hk]

end MulAction

end PaperLib

-- Non-vacuity and sharpness sanity checks on the nontrivial group with zero `WithZero ℤˣ` acting
-- on itself by multiplication.
example :
    IsSMulRegular (WithZero ℤˣ) ((-1 : ℤˣ) : WithZero ℤˣ) ∧
      ¬ IsSMulRegular (WithZero ℤˣ) (0 : WithZero ℤˣ) :=
  ⟨PaperLib.MulActionWithZero.isSMulRegular_iff_ne_zero.mpr WithZero.coe_ne_zero,
    fun h ↦ (PaperLib.MulActionWithZero.isSMulRegular_iff_ne_zero.mp h) rfl⟩

example :
    (1 : WithZero ℤˣ) ≠ ((-1 : ℤˣ) : WithZero ℤˣ) ∧
      MulAction.orbitRel (WithZero ℤˣ)ˣ (WithZero ℤˣ) 1 ((-1 : ℤˣ) : WithZero ℤˣ) ∧
      ¬ MulAction.orbitRel (WithZero ℤˣ)ˣ (WithZero ℤˣ) 1 0 ∧
      (0 : WithZero ℤˣ) ∈ MulAction.orbit (WithZero ℤˣ) (1 : WithZero ℤˣ) := by
  have hne : (1 : WithZero ℤˣ) ≠ ((-1 : ℤˣ) : WithZero ℤˣ) := by
    rw [← WithZero.coe_one, ne_eq, WithZero.coe_inj]
    decide
  refine ⟨hne, ?_, ?_, ?_⟩
  · exact PaperLib.MulActionWithZero.orbitRel_units_iff.mpr
      ⟨((-1 : ℤˣ) : WithZero ℤˣ), WithZero.coe_ne_zero, mul_one _⟩
  · rw [PaperLib.MulActionWithZero.orbitRel_units_iff]
    rintro ⟨c, hc, hc0⟩
    rcases PaperLib.MulActionWithZero.smul_eq_zero_iff.mp hc0 with rfl | h1
    · exact hc rfl
    · exact one_ne_zero h1
  · rw [PaperLib.MulActionWithZero.orbit_eq_insert_zero_orbit_units]
    exact Set.mem_insert 0 _

end
