/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Submonoid.Center
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# Unit-Scaled Section Splittings, Idempotent Decompositions, and Modular Coprime Splittings

This module develops general section and retraction splittings for pairs of linear maps whose
composite is scalar multiplication by a unit, the associated idempotent projections and direct-sum
decompositions, specializations to modular quotients `ZMod m` and prime-power quotients
`ZMod (l ^ nu)`, a Maschke-style finite-group invariant averaging splitting, and sharp obstructions
demonstrating that invertibility of the scaling factor cannot be omitted.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Algebra.Module.unitScaledSection`, `PaperLib.Algebra.Module.unitScaledRetract`:
  unit-rescaled section `(u⁻¹ : Rˣ) • f` and retraction `(u⁻¹ : Rˣ) • g` over a commutative
  semiring `R`.
- `PaperLib.Algebra.Module.centralUnitScaledSection`,
  `PaperLib.Algebra.Module.centralUnitScaledRetract`: central-unit variants over an arbitrary
  semiring `R` with `u : (Submonoid.center R)ˣ`.
- `PaperLib.Algebra.Module.unitSplitProj`, `PaperLib.Algebra.Module.unitSplitEquiv`: idempotent
  projector `(unitScaledSection f u).comp g` on `N` and direct-sum isomorphism
  `N ≃ₗ[R] M × LinearMap.ker g` when `g.comp f = (u : R) • LinearMap.id`.
- `PaperLib.Algebra.Module.coprimeUnitSection`, `PaperLib.Algebra.Module.coprimeUnitRetract`,
  `PaperLib.Algebra.Module.coprimeUnitSplitEquiv`,
  `PaperLib.Algebra.Module.primePowUnitSection`: modular unit sections, retractions, and splittings
  over `ZMod m` for `Nat.Coprime d m` and over `ZMod (l ^ nu)` for `[Fact (Nat.Prime l)]` and
  `¬ l ∣ d`.
- `PaperLib.Algebra.Module.fixedPointSubmodule`, `PaperLib.Algebra.Module.invariantSum`,
  `PaperLib.Algebra.Module.unitScaledInvariantRetract`,
  `PaperLib.Algebra.Module.invariantSplitProj`,
  `PaperLib.Algebra.Module.invariantSplittingEquiv`: fixed-point submodule, group-averaging sum
  map, unit-scaled invariant retraction, and direct-sum equivalence when `(Fintype.card G : R)` is
  a unit.

## Main results

- `PaperLib.Algebra.Module.comp_unitScaledSection_eq_id`,
  `PaperLib.Algebra.Module.unitScaledRetract_comp_eq_id`,
  `PaperLib.Algebra.Module.injective_of_comp_eq_unit_smul`,
  `PaperLib.Algebra.Module.surjective_of_comp_eq_unit_smul`,
  `PaperLib.Algebra.Module.range_unitScaledSection`,
  `PaperLib.Algebra.Module.ker_unitScaledRetract`: unit-scaled section and retraction splitting
  identities, plus central-unit analogues over noncommutative semirings.
- `PaperLib.Algebra.Module.isIdempotentElem_unitSplitProj`,
  `PaperLib.Algebra.Module.range_unitSplitProj`, `PaperLib.Algebra.Module.ker_unitSplitProj`,
  `PaperLib.Algebra.Module.isCompl_range_ker_of_comp_eq_unit_smul`,
  `PaperLib.Algebra.Module.projective_of_comp_eq_unit_smul`: idempotent range/kernel
  identifications, complementary splitting, and projectivity inheritance.
- `PaperLib.Algebra.Module.comp_coprimeUnitSection_eq_id`,
  `PaperLib.Algebra.Module.not_dvd_prime_pow_coprime`,
  `PaperLib.Algebra.Module.primePow_comp_section_eq_id`,
  `PaperLib.Algebra.Module.primePow_isCompl_range_ker`: coprime and prime-power modular splittings.
- `PaperLib.Algebra.Module.invariantSum_comp_subtype`,
  `PaperLib.Algebra.Module.unitScaledInvariantRetract_comp_subtype`,
  `PaperLib.Algebra.Module.invariantSplitting`: Maschke-style finite-group invariant splitting.
- `PaperLib.Algebra.Module.exists_comp_eq_smul_not_surjective_of_not_isUnit`,
  `PaperLib.Algebra.Module.not_surjective_comp_of_not_coprime`,
  `PaperLib.Algebra.Module.not_surjective_comp_of_dvd_modulus`,
  `PaperLib.Algebra.Module.not_surjective_comp_primePow_of_dvd`: sharpness obstructions for
  non-units and non-coprime modular factors.

## References

- S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer, New York,
  2002, Ch. III, Sections 1–2; Ch. XVIII, Sections 1–2, doi:10.1007/978-1-4613-0041-0.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Ch. 1–2, doi:10.1017/cbo9781139644136.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer,
  New York, 1999, Ch. 1–2, doi:10.1007/978-1-4612-0525-8.

## Tags

linear map, split exact sequence, idempotent projection, direct sum, ZMod, Maschke splitting
-/

public section

namespace PaperLib.Algebra.Module

/-! ### 1. Unit-Scaled Sections, Retractions, and Central-Unit Variants -/

section CommSemiringSectionRetract

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Given `f : M →ₗ[R] N` and `u : Rˣ` over a commutative semiring `R`, the unit-scaled section
`(u⁻¹ : Rˣ) • f : M →ₗ[R] N`. -/
@[expose] def unitScaledSection (f : M →ₗ[R] N) (u : Rˣ) : M →ₗ[R] N :=
  (u⁻¹ : Rˣ) • f

/-- Definitional expansion of `unitScaledSection`. -/
theorem unitScaledSection_def (f : M →ₗ[R] N) (u : Rˣ) :
    unitScaledSection f u = (u⁻¹ : Rˣ) • f :=
  rfl

/-- Pointwise evaluation of `unitScaledSection`. -/
@[simp, grind =]
theorem unitScaledSection_apply (f : M →ₗ[R] N) (u : Rˣ) (x : M) :
    unitScaledSection f u x = (u⁻¹ : Rˣ) • f x :=
  rfl

/-- If `g.comp f = (u : R) • LinearMap.id`, then `unitScaledSection f u` is a right inverse to `g`
evaluated pointwise. -/
theorem comp_unitScaledSection_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) (x : M) :
    g (unitScaledSection f u x) = x := by
  have hgfx : g (f x) = (u : R) • x := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hcomp x
  rw [unitScaledSection_apply, Units.smul_def, map_smul, hgfx, ← Units.smul_def,
    ← Units.smul_def, inv_smul_smul]

/-- If `g.comp f = (u : R) • LinearMap.id`, then `g.comp (unitScaledSection f u) = LinearMap.id`. -/
theorem comp_unitScaledSection_eq_id (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    g.comp (unitScaledSection f u) = LinearMap.id :=
  LinearMap.ext (comp_unitScaledSection_apply f g u hcomp)

/-- If `g.comp f = (u : R) • LinearMap.id` for a unit `u : Rˣ`, then `f` is injective. -/
theorem injective_of_comp_eq_unit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    Function.Injective f := by
  intro x₁ x₂ hfx
  have hg : (u : R) • x₁ = (u : R) • x₂ := by
    have h1 := LinearMap.congr_fun hcomp x₁
    have h2 := LinearMap.congr_fun hcomp x₂
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, hfx, h2]
  have hu : u • x₁ = u • x₂ := hg
  simpa only [inv_smul_smul] using congrArg (fun z ↦ (u⁻¹ : Rˣ) • z) hu

/-- If `g.comp f = (u : R) • LinearMap.id` for a unit `u : Rˣ`, then `g` is surjective. -/
theorem surjective_of_comp_eq_unit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    Function.Surjective g :=
  fun x ↦ ⟨unitScaledSection f u x, comp_unitScaledSection_apply f g u hcomp x⟩

/-- If `g.comp f = (u : R) • LinearMap.id`, then `unitScaledSection f u` is injective. -/
theorem unitScaledSection_injective (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    Function.Injective (unitScaledSection f u) :=
  Function.HasLeftInverse.injective ⟨g, comp_unitScaledSection_apply f g u hcomp⟩

/-- The range of `unitScaledSection f u` coincides with `LinearMap.range f`. -/
@[simp]
theorem range_unitScaledSection (f : M →ₗ[R] N) (u : Rˣ) :
    LinearMap.range (unitScaledSection f u) = LinearMap.range f := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(u⁻¹ : Rˣ) • x, ?_⟩
    rw [unitScaledSection_apply, Units.smul_def, map_smul, ← Units.smul_def]
  · rintro ⟨x, rfl⟩
    refine ⟨u • x, ?_⟩
    rw [unitScaledSection_apply, Units.smul_def (m := u), map_smul, ← Units.smul_def,
      inv_smul_smul]

/-- The kernel of `unitScaledSection f u` coincides with `LinearMap.ker f`. -/
@[simp]
theorem ker_unitScaledSection (f : M →ₗ[R] N) (u : Rˣ) :
    LinearMap.ker (unitScaledSection f u) = LinearMap.ker f := by
  ext x
  simp only [LinearMap.mem_ker, unitScaledSection_apply]
  exact ⟨fun hx ↦ by simpa only [smul_inv_smul, smul_zero] using congrArg (u • ·) hx,
    fun hx ↦ by rw [hx, smul_zero]⟩

/-- Given `g : N →ₗ[R] M` and `u : Rˣ` over a commutative semiring `R`, the unit-scaled retraction
`(u⁻¹ : Rˣ) • g : N →ₗ[R] M`. -/
@[expose] def unitScaledRetract (g : N →ₗ[R] M) (u : Rˣ) : N →ₗ[R] M :=
  (u⁻¹ : Rˣ) • g

/-- Definitional expansion of `unitScaledRetract`. -/
theorem unitScaledRetract_def (g : N →ₗ[R] M) (u : Rˣ) :
    unitScaledRetract g u = (u⁻¹ : Rˣ) • g :=
  rfl

/-- Pointwise evaluation of `unitScaledRetract`. -/
@[simp, grind =]
theorem unitScaledRetract_apply (g : N →ₗ[R] M) (u : Rˣ) (y : N) :
    unitScaledRetract g u y = (u⁻¹ : Rˣ) • g y :=
  rfl

/-- If `g.comp f = (u : R) • LinearMap.id`, then `unitScaledRetract g u` is a left inverse to `f`
evaluated pointwise. -/
theorem unitScaledRetract_comp_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) (x : M) :
    unitScaledRetract g u (f x) = x := by
  have hgfx : g (f x) = (u : R) • x := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hcomp x
  rw [unitScaledRetract_apply, hgfx, ← Units.smul_def, inv_smul_smul]

/-- If `g.comp f = (u : R) • LinearMap.id`, then `(unitScaledRetract g u).comp f = LinearMap.id`. -/
theorem unitScaledRetract_comp_eq_id (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    (unitScaledRetract g u).comp f = LinearMap.id :=
  LinearMap.ext (unitScaledRetract_comp_apply f g u hcomp)

/-- If `g.comp f = (u : R) • LinearMap.id`, then `unitScaledRetract g u` is surjective. -/
theorem unitScaledRetract_surjective (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    Function.Surjective (unitScaledRetract g u) :=
  fun x ↦ ⟨f x, unitScaledRetract_comp_apply f g u hcomp x⟩

/-- The kernel of `unitScaledRetract g u` coincides with `LinearMap.ker g`. -/
@[simp]
theorem ker_unitScaledRetract (g : N →ₗ[R] M) (u : Rˣ) :
    LinearMap.ker (unitScaledRetract g u) = LinearMap.ker g :=
  ker_unitScaledSection g u

/-- The range of `unitScaledRetract g u` coincides with `LinearMap.range g`. -/
@[simp]
theorem range_unitScaledRetract (g : N →ₗ[R] M) (u : Rˣ) :
    LinearMap.range (unitScaledRetract g u) = LinearMap.range g :=
  range_unitScaledSection g u

/-- Dual composition identity: if `f.comp g = (u : R) • LinearMap.id`, then
`f.comp (unitScaledRetract g u) = LinearMap.id`. -/
theorem comp_unitScaledRetract_eq_id (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : f.comp g = (u : R) • LinearMap.id) :
    f.comp (unitScaledRetract g u) = LinearMap.id :=
  comp_unitScaledSection_eq_id g f u hcomp

end CommSemiringSectionRetract

section SemiringCentralUnit

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Over an arbitrary semiring `R`, the central-unit-scaled section
`(u⁻¹ : (Submonoid.center R)ˣ) • f` of a left `R`-linear map `f : M →ₗ[R] N`. -/
@[expose] def centralUnitScaledSection (f : M →ₗ[R] N) (u : (Submonoid.center R)ˣ) :
    M →ₗ[R] N :=
  (u⁻¹ : (Submonoid.center R)ˣ) • f

/-- Definitional expansion of `centralUnitScaledSection`. -/
theorem centralUnitScaledSection_def (f : M →ₗ[R] N) (u : (Submonoid.center R)ˣ) :
    centralUnitScaledSection f u = (u⁻¹ : (Submonoid.center R)ˣ) • f :=
  rfl

/-- Pointwise evaluation of `centralUnitScaledSection`. -/
@[simp, grind =]
theorem centralUnitScaledSection_apply (f : M →ₗ[R] N) (u : (Submonoid.center R)ˣ) (x : M) :
    centralUnitScaledSection f u x = (u⁻¹ : (Submonoid.center R)ˣ) • f x :=
  rfl

/-- Over an arbitrary semiring `R`, if `g.comp f = (u : Submonoid.center R) • LinearMap.id` for
`u : (Submonoid.center R)ˣ`, then `g.comp (centralUnitScaledSection f u) = LinearMap.id`. -/
theorem comp_centralUnitScaledSection_eq_id (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (u : (Submonoid.center R)ˣ) (hcomp : g.comp f = (u : Submonoid.center R) • LinearMap.id) :
    g.comp (centralUnitScaledSection f u) = LinearMap.id := by
  ext x
  have hgfx : g (f x) = (u : Submonoid.center R) • x := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hcomp x
  change g ((u⁻¹ : (Submonoid.center R)ˣ) • f x) = x
  have hsmul : g ((u⁻¹ : (Submonoid.center R)ˣ) • f x) =
      (u⁻¹ : (Submonoid.center R)ˣ) • g (f x) := by
    change g ((((u⁻¹ : (Submonoid.center R)ˣ) : Submonoid.center R) : R) • f x) =
      (((u⁻¹ : (Submonoid.center R)ˣ) : Submonoid.center R) : R) • g (f x)
    exact map_smul g _ (f x)
  rw [hsmul, hgfx, ← Units.smul_def (M := Submonoid.center R), inv_smul_smul]

/-- Over an arbitrary semiring `R`, the central-unit-scaled retraction
`(u⁻¹ : (Submonoid.center R)ˣ) • g` of `g : N →ₗ[R] M`. -/
@[expose] def centralUnitScaledRetract (g : N →ₗ[R] M) (u : (Submonoid.center R)ˣ) :
    N →ₗ[R] M :=
  (u⁻¹ : (Submonoid.center R)ˣ) • g

/-- Definitional expansion of `centralUnitScaledRetract`. -/
theorem centralUnitScaledRetract_def (g : N →ₗ[R] M) (u : (Submonoid.center R)ˣ) :
    centralUnitScaledRetract g u = (u⁻¹ : (Submonoid.center R)ˣ) • g :=
  rfl

/-- Pointwise evaluation of `centralUnitScaledRetract`. -/
@[simp, grind =]
theorem centralUnitScaledRetract_apply (g : N →ₗ[R] M) (u : (Submonoid.center R)ˣ) (y : N) :
    centralUnitScaledRetract g u y = (u⁻¹ : (Submonoid.center R)ˣ) • g y :=
  rfl

/-- Over an arbitrary semiring `R`, if `g.comp f = (u : Submonoid.center R) • LinearMap.id`, then
`(centralUnitScaledRetract g u).comp f = LinearMap.id`. -/
theorem centralUnitScaledRetract_comp_eq_id (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (u : (Submonoid.center R)ˣ) (hcomp : g.comp f = (u : Submonoid.center R) • LinearMap.id) :
    (centralUnitScaledRetract g u).comp f = LinearMap.id := by
  ext x
  have hgfx : g (f x) = (u : Submonoid.center R) • x := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hcomp x
  change (u⁻¹ : (Submonoid.center R)ˣ) • g (f x) = x
  rw [hgfx, ← Units.smul_def (M := Submonoid.center R), inv_smul_smul]

/-- Over any semiring `R` and any unit `u : Rˣ`, if `∀ x, g (f x) = (u : R) • x`, then `f` is
injective. -/
theorem injective_of_forall_apply_eq_unit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : ∀ x : M, g (f x) = (u : R) • x) :
    Function.Injective f := by
  intro x₁ x₂ hfx
  have hu : u • x₁ = u • x₂ := by
    change (u : R) • x₁ = (u : R) • x₂
    rw [← hcomp x₁, hfx, hcomp x₂]
  simpa only [inv_smul_smul] using congrArg (fun z ↦ (u⁻¹ : Rˣ) • z) hu

/-- Over any semiring `R` and any unit `u : Rˣ`, if `∀ x, g (f x) = (u : R) • x`, then `g` is
surjective. -/
theorem surjective_of_forall_apply_eq_unit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : ∀ x : M, g (f x) = (u : R) • x) :
    Function.Surjective g := by
  intro x
  refine ⟨f ((u⁻¹ : Rˣ) • x), ?_⟩
  rw [hcomp ((u⁻¹ : Rˣ) • x), ← Units.smul_def, smul_inv_smul]

/-- Over an arbitrary semiring `R`, if `u : Rˣ` commutes with all elements of `R` and
`∀ x, g (f x) = (u : R) • x`, then `g` admits an `R`-linear right inverse with range equal to
`LinearMap.range f`. -/
theorem exists_section_of_forall_comp_eq_centralUnit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (u : Rˣ) (hu : ∀ r : R, r * (u : R) = (u : R) * r)
    (hcomp : ∀ x : M, g (f x) = (u : R) • x) :
    ∃ s : M →ₗ[R] N, g.comp s = LinearMap.id ∧ LinearMap.range s = LinearMap.range f := by
  have hu_mem : (u : R) ∈ Submonoid.center R := Submonoid.mem_center_iff.mpr hu
  have hinv_mem : ((u⁻¹ : Rˣ) : R) ∈ Submonoid.center R := by
    rw [Submonoid.mem_center_iff]
    intro r
    calc
      r * ((u⁻¹ : Rˣ) : R)
          = ((u⁻¹ : Rˣ) : R) * ((u : R) * r) * ((u⁻¹ : Rˣ) : R) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : Rˣ) : R) * (r * (u : R)) * ((u⁻¹ : Rˣ) : R) := by rw [hu r]
      _ = ((u⁻¹ : Rˣ) : R) * r * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by simp only [mul_assoc]
      _ = ((u⁻¹ : Rˣ) : R) * r := by rw [Units.mul_inv, mul_one]
  let uc : (Submonoid.center R)ˣ :=
    { val := ⟨(u : R), hu_mem⟩
      inv := ⟨((u⁻¹ : Rˣ) : R), hinv_mem⟩
      val_inv := Subtype.ext u.mul_inv
      inv_val := Subtype.ext u.inv_mul }
  have hcomp' : g.comp f = (uc : Submonoid.center R) • LinearMap.id :=
    LinearMap.ext fun x ↦ hcomp x
  refine ⟨centralUnitScaledSection f uc, comp_centralUnitScaledSection_eq_id f g uc hcomp', ?_⟩
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨((uc⁻¹ : (Submonoid.center R)ˣ) : R) • x, ?_⟩
    rw [centralUnitScaledSection_apply, map_smul]
    rfl
  · rintro ⟨x, rfl⟩
    refine ⟨(uc : R) • x, ?_⟩
    rw [centralUnitScaledSection_apply, map_smul]
    change (((uc⁻¹ : (Submonoid.center R)ˣ) : Submonoid.center R) : R) •
        (((uc : (Submonoid.center R)ˣ) : Submonoid.center R) : R) • f x = f x
    rw [smul_smul, ← Submonoid.coe_mul, Units.inv_mul, OneMemClass.coe_one, one_smul]

/-- Over an arbitrary semiring `R`, if `g.comp f = (u : Submonoid.center R) • LinearMap.id` for a
central unit `u` and `N` is projective over `R`, then `M` is projective over `R`. -/
theorem projective_of_comp_eq_centralUnit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (u : (Submonoid.center R)ˣ) (hcomp : g.comp f = (u : Submonoid.center R) • LinearMap.id)
    [Module.Projective R N] :
    Module.Projective R M :=
  Module.Projective.of_split f (centralUnitScaledRetract g u)
    (centralUnitScaledRetract_comp_eq_id f g u hcomp)

end SemiringCentralUnit

/-! ### 2. Idempotent Projections, Direct-Sum Splittings, and Projectivity -/

section IdempotentSplittingMonoid

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The unit-scaled splitting projector `(unitScaledSection f u).comp g` on `N`. -/
@[expose] def unitSplitProj (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ) : N →ₗ[R] N :=
  (unitScaledSection f u).comp g

/-- Definitional expansion of `unitSplitProj`. -/
theorem unitSplitProj_def (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ) :
    unitSplitProj f g u = (unitScaledSection f u).comp g :=
  rfl

/-- Pointwise evaluation of `unitSplitProj`. -/
@[simp, grind =]
theorem unitSplitProj_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ) (y : N) :
    unitSplitProj f g u y = (u⁻¹ : Rˣ) • f (g y) :=
  rfl

/-- If `g.comp f = (u : R) • LinearMap.id`, then `unitSplitProj f g u` satisfies
`P.comp P = P`. -/
theorem unitSplitProj_comp_self (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    (unitSplitProj f g u).comp (unitSplitProj f g u) = unitSplitProj f g u := by
  rw [unitSplitProj_def, LinearMap.comp_assoc, ← LinearMap.comp_assoc g (unitScaledSection f u) g,
    comp_unitScaledSection_eq_id f g u hcomp, LinearMap.id_comp]

/-- If `g.comp f = (u : R) • LinearMap.id`, then `unitSplitProj f g u` is an idempotent element
of `Module.End R N`. -/
theorem isIdempotentElem_unitSplitProj (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    IsIdempotentElem (unitSplitProj f g u) :=
  unitSplitProj_comp_self f g u hcomp

/-- If `g.comp f = (u : R) • LinearMap.id`, then `LinearMap.range (unitSplitProj f g u)` equals
`LinearMap.range f`. -/
theorem range_unitSplitProj (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    LinearMap.range (unitSplitProj f g u) = LinearMap.range f := by
  refine le_antisymm ?_ ?_
  · rw [unitSplitProj_def, ← range_unitScaledSection f u]
    exact LinearMap.range_comp_le_range g (unitScaledSection f u)
  · rintro _ ⟨x, rfl⟩
    refine ⟨f x, ?_⟩
    have hgfx : g (f x) = (u : R) • x := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hcomp x
    rw [unitSplitProj_apply, hgfx, Units.smul_def, map_smul, ← Units.smul_def,
      ← Units.smul_def, inv_smul_smul]

/-- If `g.comp f = (u : R) • LinearMap.id`, then `LinearMap.ker (unitSplitProj f g u)` equals
`LinearMap.ker g`. -/
theorem ker_unitSplitProj (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    LinearMap.ker (unitSplitProj f g u) = LinearMap.ker g := by
  refine le_antisymm (fun y hy ↦ ?_) (LinearMap.ker_le_ker_comp g (unitScaledSection f u))
  rw [LinearMap.mem_ker] at hy ⊢
  have hg : g (unitSplitProj f g u y) = 0 := by rw [hy, map_zero]
  simpa only [unitSplitProj_def, LinearMap.comp_apply,
    comp_unitScaledSection_apply f g u hcomp] using hg

/-- If `g.comp f = (u : R) • LinearMap.id` and `N` is projective over `R`, then `M` is projective
over `R`. -/
theorem projective_of_comp_eq_unit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) [Module.Projective R N] :
    Module.Projective R M :=
  Module.Projective.of_split f (unitScaledRetract g u) (unitScaledRetract_comp_eq_id f g u hcomp)

end IdempotentSplittingMonoid

section IdempotentSplittingGroup

variable {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private lemma sub_unitSplitProj_mem_ker (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) (y : N) :
    y - unitSplitProj f g u y ∈ LinearMap.ker g := by
  rw [LinearMap.mem_ker, map_sub, unitSplitProj_def, LinearMap.comp_apply,
    comp_unitScaledSection_apply f g u hcomp, sub_self]

/-- If `g.comp f = (u : R) • LinearMap.id` for `u : Rˣ`, then `LinearMap.range f` and
`LinearMap.ker g` are complementary submodules of `N`. -/
theorem isCompl_range_ker_of_comp_eq_unit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    IsCompl (LinearMap.range f) (LinearMap.ker g) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext y
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨?_, fun hy ↦ ⟨⟨0, hy ▸ map_zero f⟩, hy ▸ map_zero g⟩⟩
    rintro ⟨⟨x, rfl⟩, hgf⟩
    have hgfx : g (f x) = (u : R) • x := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hcomp x
    have hux : u • x = 0 := hgfx.symm.trans hgf
    have hx : x = 0 := by
      simpa only [inv_smul_smul, smul_zero] using congrArg (fun z ↦ (u⁻¹ : Rˣ) • z) hux
    rw [hx, map_zero]
  · rw [Submodule.eq_top_iff']
    intro y
    refine Submodule.mem_sup.mpr ⟨unitSplitProj f g u y, ?_, y - unitSplitProj f g u y,
      sub_unitSplitProj_mem_ker f g u hcomp y, add_sub_cancel _ _⟩
    rw [← range_unitSplitProj f g u hcomp]
    exact LinearMap.mem_range_self _ y

/-- Constructive `R`-linear direct-sum isomorphism `N ≃ₗ[R] M × LinearMap.ker g` induced by
`g.comp f = (u : R) • LinearMap.id`, mapping `y` to `(g y, y - unitSplitProj f g u y)` with
inverse `(x, k) ↦ unitScaledSection f u x + k`. -/
@[expose] def unitSplitEquiv (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    N ≃ₗ[R] M × LinearMap.ker g where
  toFun y := (g y, ⟨y - unitSplitProj f g u y, by
    rw [LinearMap.mem_ker, map_sub, unitSplitProj_def, LinearMap.comp_apply,
      comp_unitScaledSection_apply f g u hcomp, sub_self]⟩)
  map_add' y₁ y₂ := by
    refine Prod.ext (map_add g y₁ y₂) (Subtype.ext ?_)
    simp only [Prod.snd_add, Submodule.coe_add, map_add]
    abel
  map_smul' r y := by
    refine Prod.ext (map_smul g r y) (Subtype.ext ?_)
    simp only [RingHom.id_apply, Prod.smul_snd, SetLike.val_smul, map_smul, smul_sub]
  invFun p := unitScaledSection f u p.fst + (p.snd : N)
  left_inv y := by
    change unitScaledSection f u (g y) + (y - unitScaledSection f u (g y)) = y
    abel
  right_inv p := by
    rcases p with ⟨x, k⟩
    have hgk : g (k : N) = 0 := LinearMap.mem_ker.mp k.property
    have hfst : g (unitScaledSection f u x + (k : N)) = x := by
      rw [map_add, comp_unitScaledSection_apply f g u hcomp, hgk, add_zero]
    refine Prod.ext hfst (Subtype.ext ?_)
    change (unitScaledSection f u x + (k : N)) -
        unitSplitProj f g u (unitScaledSection f u x + (k : N)) = (k : N)
    rw [unitSplitProj_def, LinearMap.comp_apply, hfst]
    abel

/-- Definitional record expansion of `unitSplitEquiv`. -/
theorem unitSplitEquiv_def (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) :
    unitSplitEquiv f g u hcomp =
      { toFun := fun y ↦
          (g y, ⟨y - unitSplitProj f g u y, by
            rw [LinearMap.mem_ker, map_sub, unitSplitProj_def, LinearMap.comp_apply,
              comp_unitScaledSection_apply f g u hcomp, sub_self]⟩)
        map_add' := fun y₁ y₂ ↦ by
          refine Prod.ext (map_add g y₁ y₂) (Subtype.ext ?_)
          simp only [Prod.snd_add, Submodule.coe_add, map_add]
          abel
        map_smul' := fun r y ↦ by
          refine Prod.ext (map_smul g r y) (Subtype.ext ?_)
          simp only [RingHom.id_apply, Prod.smul_snd, SetLike.val_smul, map_smul, smul_sub]
        invFun := fun p ↦ unitScaledSection f u p.fst + (p.snd : N)
        left_inv := fun y ↦ by
          change unitScaledSection f u (g y) + (y - unitScaledSection f u (g y)) = y
          abel
        right_inv := fun p ↦ by
          rcases p with ⟨x, k⟩
          have hgk : g (k : N) = 0 := LinearMap.mem_ker.mp k.property
          have hfst : g (unitScaledSection f u x + (k : N)) = x := by
            rw [map_add, comp_unitScaledSection_apply f g u hcomp, hgk, add_zero]
          refine Prod.ext hfst (Subtype.ext ?_)
          change (unitScaledSection f u x + (k : N)) -
              unitSplitProj f g u (unitScaledSection f u x + (k : N)) = (k : N)
          rw [unitSplitProj_def, LinearMap.comp_apply, hfst]
          abel } :=
  rfl

/-- Pointwise evaluation of `unitSplitEquiv`. -/
@[simp, grind =]
theorem unitSplitEquiv_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) (y : N) :
    unitSplitEquiv f g u hcomp y =
      (g y, ⟨y - unitSplitProj f g u y, by
        rw [LinearMap.mem_ker, map_sub, unitSplitProj_def, LinearMap.comp_apply,
          comp_unitScaledSection_apply f g u hcomp, sub_self]⟩) :=
  rfl

/-- First coordinate of `unitSplitEquiv f g u hcomp y`. -/
@[simp, grind =]
theorem unitSplitEquiv_apply_fst (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) (y : N) :
    (unitSplitEquiv f g u hcomp y).fst = g y :=
  rfl

/-- Ambient second coordinate of `unitSplitEquiv f g u hcomp y`. -/
@[simp, grind =]
theorem coe_unitSplitEquiv_apply_snd (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) (y : N) :
    ((unitSplitEquiv f g u hcomp y).snd : N) = y - unitSplitProj f g u y :=
  rfl

/-- Inverse evaluation of `unitSplitEquiv`. -/
@[simp, grind =]
theorem unitSplitEquiv_symm_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) (p : M × LinearMap.ker g) :
    (unitSplitEquiv f g u hcomp).symm p = unitScaledSection f u p.fst + (p.snd : N) :=
  rfl

/-- If `g.comp f = (u : R) • LinearMap.id` and `N` is projective over `R`, then `LinearMap.ker g`
is also projective over `R`. -/
theorem projective_ker_of_comp_eq_unit_smul (f : M →ₗ[R] N) (g : N →ₗ[R] M) (u : Rˣ)
    (hcomp : g.comp f = (u : R) • LinearMap.id) [Module.Projective R N] :
    Module.Projective R (LinearMap.ker g) := by
  let ret : N →ₗ[R] LinearMap.ker g :=
    (LinearMap.id - unitSplitProj f g u).codRestrict (LinearMap.ker g)
      (sub_unitSplitProj_mem_ker f g u hcomp)
  refine Module.Projective.of_split (LinearMap.ker g).subtype ret ?_
  ext k
  have hgk : g (k : N) = 0 := LinearMap.mem_ker.mp k.property
  change (k : N) - unitSplitProj f g u (k : N) = (k : N)
  rw [unitSplitProj_apply, hgk, map_zero, smul_zero, sub_zero]

end IdempotentSplittingGroup

/-! ### 3. Modular Coprime and Prime-Power Specializations (`ZMod`) -/

section ZModCoprime

private lemma nat_nsmul_id_eq_unitOfCoprime_smul {m : ℕ} {M : Type*} [AddCommMonoid M]
    [Module (ZMod m) M] (d : ℕ) (hd : Nat.Coprime d m) :
    (d • (LinearMap.id : M →ₗ[ZMod m] M)) =
      ((ZMod.unitOfCoprime d hd : (ZMod m)ˣ) : ZMod m) • LinearMap.id := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.coe_unitOfCoprime]

section ZModMonoid

variable {m : ℕ} {M N : Type*} [AddCommMonoid M] [Module (ZMod m) M]
  [AddCommMonoid N] [Module (ZMod m) N]

/-- Unit-scaled section of a `ZMod m`-linear map `f : M →ₗ[ZMod m] N` with respect to a natural
number `d` coprime to `m`. -/
@[expose] def coprimeUnitSection (f : M →ₗ[ZMod m] N) (d : ℕ) (hd : Nat.Coprime d m) :
    M →ₗ[ZMod m] N :=
  unitScaledSection f (ZMod.unitOfCoprime d hd)

/-- Definitional expansion of `coprimeUnitSection`. -/
theorem coprimeUnitSection_def (f : M →ₗ[ZMod m] N) (d : ℕ) (hd : Nat.Coprime d m) :
    coprimeUnitSection f d hd = unitScaledSection f (ZMod.unitOfCoprime d hd) :=
  rfl

/-- Pointwise evaluation of `coprimeUnitSection`. -/
@[simp, grind =]
theorem coprimeUnitSection_apply (f : M →ₗ[ZMod m] N) (d : ℕ) (hd : Nat.Coprime d m) (x : M) :
    coprimeUnitSection f d hd x = ((ZMod.unitOfCoprime d hd)⁻¹ : (ZMod m)ˣ) • f x :=
  rfl

/-- If `g.comp f = d • LinearMap.id` over `ZMod m` with `Nat.Coprime d m`, then
`g.comp (coprimeUnitSection f d hd) = LinearMap.id`. -/
theorem comp_coprimeUnitSection_eq_id (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) :
    g.comp (coprimeUnitSection f d hd) = LinearMap.id :=
  comp_unitScaledSection_eq_id f g (ZMod.unitOfCoprime d hd)
    (hcomp.trans (nat_nsmul_id_eq_unitOfCoprime_smul d hd))

/-- Unit-scaled retraction of a `ZMod m`-linear map `g : N →ₗ[ZMod m] M` with respect to `d`
coprime to `m`. -/
@[expose] def coprimeUnitRetract (g : N →ₗ[ZMod m] M) (d : ℕ) (hd : Nat.Coprime d m) :
    N →ₗ[ZMod m] M :=
  unitScaledRetract g (ZMod.unitOfCoprime d hd)

/-- Definitional expansion of `coprimeUnitRetract`. -/
theorem coprimeUnitRetract_def (g : N →ₗ[ZMod m] M) (d : ℕ) (hd : Nat.Coprime d m) :
    coprimeUnitRetract g d hd = unitScaledRetract g (ZMod.unitOfCoprime d hd) :=
  rfl

/-- Pointwise evaluation of `coprimeUnitRetract`. -/
@[simp, grind =]
theorem coprimeUnitRetract_apply (g : N →ₗ[ZMod m] M) (d : ℕ) (hd : Nat.Coprime d m) (y : N) :
    coprimeUnitRetract g d hd y = ((ZMod.unitOfCoprime d hd)⁻¹ : (ZMod m)ˣ) • g y :=
  rfl

/-- If `g.comp f = d • LinearMap.id` over `ZMod m` with `Nat.Coprime d m`, then
`(coprimeUnitRetract g d hd).comp f = LinearMap.id`. -/
theorem coprimeUnitRetract_comp_eq_id (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) :
    (coprimeUnitRetract g d hd).comp f = LinearMap.id :=
  unitScaledRetract_comp_eq_id f g (ZMod.unitOfCoprime d hd)
    (hcomp.trans (nat_nsmul_id_eq_unitOfCoprime_smul d hd))

/-- If `g.comp f = d • LinearMap.id` over `ZMod m` with `Nat.Coprime d m`, then `f` is
injective. -/
theorem coprime_injective (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) :
    Function.Injective f :=
  injective_of_comp_eq_unit_smul f g (ZMod.unitOfCoprime d hd)
    (hcomp.trans (nat_nsmul_id_eq_unitOfCoprime_smul d hd))

/-- If `g.comp f = d • LinearMap.id` over `ZMod m` with `Nat.Coprime d m`, then `g` is
surjective. -/
theorem coprime_surjective (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) :
    Function.Surjective g :=
  surjective_of_comp_eq_unit_smul f g (ZMod.unitOfCoprime d hd)
    (hcomp.trans (nat_nsmul_id_eq_unitOfCoprime_smul d hd))

end ZModMonoid

section ZModGroup

variable {m : ℕ} {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
  [AddCommGroup N] [Module (ZMod m) N]

/-- If `g.comp f = d • LinearMap.id` over `ZMod m` with `Nat.Coprime d m`, then `LinearMap.range f`
and `LinearMap.ker g` are complementary in `N`. -/
theorem coprime_isCompl_range_ker (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) :
    IsCompl (LinearMap.range f) (LinearMap.ker g) :=
  isCompl_range_ker_of_comp_eq_unit_smul f g (ZMod.unitOfCoprime d hd)
    (hcomp.trans (nat_nsmul_id_eq_unitOfCoprime_smul d hd))

/-- Constructive `ZMod m`-linear direct-sum isomorphism `N ≃ₗ[ZMod m] M × LinearMap.ker g`
induced by `g.comp f = d • LinearMap.id` with `Nat.Coprime d m`. -/
@[expose] def coprimeUnitSplitEquiv (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) :
    N ≃ₗ[ZMod m] M × LinearMap.ker g :=
  unitSplitEquiv f g (ZMod.unitOfCoprime d hd)
    (hcomp.trans (by rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.coe_unitOfCoprime]))

/-- Definitional expansion of `coprimeUnitSplitEquiv`. -/
theorem coprimeUnitSplitEquiv_def (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) :
    coprimeUnitSplitEquiv f g d hd hcomp =
      unitSplitEquiv f g (ZMod.unitOfCoprime d hd)
        (hcomp.trans (by rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.coe_unitOfCoprime])) :=
  rfl

/-- First coordinate of `coprimeUnitSplitEquiv f g d hd hcomp y`. -/
@[simp, grind =]
theorem coprimeUnitSplitEquiv_apply_fst (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) (y : N) :
    (coprimeUnitSplitEquiv f g d hd hcomp y).fst = g y :=
  rfl

/-- Inverse evaluation of `coprimeUnitSplitEquiv`. -/
@[simp, grind =]
theorem coprimeUnitSplitEquiv_symm_apply (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] M) (d : ℕ)
    (hd : Nat.Coprime d m) (hcomp : g.comp f = d • LinearMap.id) (p : M × LinearMap.ker g) :
    (coprimeUnitSplitEquiv f g d hd hcomp).symm p = coprimeUnitSection f d hd p.fst + (p.snd : N) :=
  rfl

end ZModGroup

section ZModPrimePow

/-- If `l` is prime and `¬ l ∣ d`, then `d` is coprime to `l ^ nu` for every `nu : ℕ`. -/
theorem not_dvd_prime_pow_coprime {d l nu : ℕ} [Fact (Nat.Prime l)] (hl : ¬ l ∣ d) :
    Nat.Coprime d (l ^ nu) :=
  ((Fact.out : Nat.Prime l).coprime_iff_not_dvd.mpr hl).symm.pow_right nu

variable {l nu : ℕ} [Fact (Nat.Prime l)] {M N : Type*}

/-- Prime-power specialization of `coprimeUnitSection` over `ZMod (l ^ nu)` when `¬ l ∣ d`. -/
@[expose] def primePowUnitSection [AddCommMonoid M] [Module (ZMod (l ^ nu)) M]
    [AddCommMonoid N] [Module (ZMod (l ^ nu)) N]
    (f : M →ₗ[ZMod (l ^ nu)] N) (d : ℕ) (hl : ¬ l ∣ d) :
    M →ₗ[ZMod (l ^ nu)] N :=
  coprimeUnitSection f d (not_dvd_prime_pow_coprime hl)

/-- Definitional expansion of `primePowUnitSection`. -/
theorem primePowUnitSection_def [AddCommMonoid M] [Module (ZMod (l ^ nu)) M]
    [AddCommMonoid N] [Module (ZMod (l ^ nu)) N]
    (f : M →ₗ[ZMod (l ^ nu)] N) (d : ℕ) (hl : ¬ l ∣ d) :
    primePowUnitSection f d hl = coprimeUnitSection f d (not_dvd_prime_pow_coprime hl) :=
  rfl

/-- Pointwise evaluation of `primePowUnitSection`. -/
@[simp, grind =]
theorem primePowUnitSection_apply [AddCommMonoid M] [Module (ZMod (l ^ nu)) M]
    [AddCommMonoid N] [Module (ZMod (l ^ nu)) N]
    (f : M →ₗ[ZMod (l ^ nu)] N) (d : ℕ) (hl : ¬ l ∣ d) (x : M) :
    primePowUnitSection f d hl x =
      ((ZMod.unitOfCoprime d (not_dvd_prime_pow_coprime hl))⁻¹ : (ZMod (l ^ nu))ˣ) • f x :=
  rfl

/-- Over `ZMod (l ^ nu)` with `¬ l ∣ d`, if `g.comp f = d • LinearMap.id`, then
`g.comp (primePowUnitSection f d hl) = LinearMap.id`. -/
theorem primePow_comp_section_eq_id [AddCommMonoid M] [Module (ZMod (l ^ nu)) M]
    [AddCommMonoid N] [Module (ZMod (l ^ nu)) N]
    (f : M →ₗ[ZMod (l ^ nu)] N) (g : N →ₗ[ZMod (l ^ nu)] M) (d : ℕ) (hl : ¬ l ∣ d)
    (hcomp : g.comp f = d • LinearMap.id) :
    g.comp (primePowUnitSection f d hl) = LinearMap.id :=
  comp_coprimeUnitSection_eq_id f g d (not_dvd_prime_pow_coprime hl) hcomp

/-- Over `ZMod (l ^ nu)` with `¬ l ∣ d`, if `g.comp f = d • LinearMap.id`, then `f` is
injective. -/
theorem primePow_injective [AddCommMonoid M] [Module (ZMod (l ^ nu)) M]
    [AddCommMonoid N] [Module (ZMod (l ^ nu)) N]
    (f : M →ₗ[ZMod (l ^ nu)] N) (g : N →ₗ[ZMod (l ^ nu)] M) (d : ℕ) (hl : ¬ l ∣ d)
    (hcomp : g.comp f = d • LinearMap.id) :
    Function.Injective f :=
  coprime_injective f g d (not_dvd_prime_pow_coprime hl) hcomp

/-- Over `ZMod (l ^ nu)` with `¬ l ∣ d`, if `g.comp f = d • LinearMap.id`, then `g` is
surjective. -/
theorem primePow_surjective [AddCommMonoid M] [Module (ZMod (l ^ nu)) M]
    [AddCommMonoid N] [Module (ZMod (l ^ nu)) N]
    (f : M →ₗ[ZMod (l ^ nu)] N) (g : N →ₗ[ZMod (l ^ nu)] M) (d : ℕ) (hl : ¬ l ∣ d)
    (hcomp : g.comp f = d • LinearMap.id) :
    Function.Surjective g :=
  coprime_surjective f g d (not_dvd_prime_pow_coprime hl) hcomp

/-- Over `ZMod (l ^ nu)` with `¬ l ∣ d`, if `g.comp f = d • LinearMap.id`, then `LinearMap.range f`
and `LinearMap.ker g` are complementary in `N`. -/
theorem primePow_isCompl_range_ker [AddCommGroup M] [Module (ZMod (l ^ nu)) M]
    [AddCommGroup N] [Module (ZMod (l ^ nu)) N]
    (f : M →ₗ[ZMod (l ^ nu)] N) (g : N →ₗ[ZMod (l ^ nu)] M) (d : ℕ) (hl : ¬ l ∣ d)
    (hcomp : g.comp f = d • LinearMap.id) :
    IsCompl (LinearMap.range f) (LinearMap.ker g) :=
  coprime_isCompl_range_ker f g d (not_dvd_prime_pow_coprime hl) hcomp

end ZModPrimePow

end ZModCoprime

/-! ### 4. Finite-Group Invariant Averaging Splitting (Maschke-Style) -/

section InvariantAveraging

/-- The `R`-submodule of `G`-fixed points `{y : M | ∀ g : G, g • y = y}` for a `G`-action
commuting with scalar multiplication by `R`. -/
@[expose] def fixedPointSubmodule (R G M : Type*) [Semiring R] [Monoid G] [AddCommMonoid M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M] : Submodule R M where
  carrier := MulAction.fixedPoints G M
  zero_mem' g := smul_zero g
  add_mem' hx hy g := by rw [smul_add, hx g, hy g]
  smul_mem' r _ hx g := by rw [smul_comm, hx g]

/-- Definitional carrier expansion of `fixedPointSubmodule`. -/
theorem fixedPointSubmodule_def (R G M : Type*) [Semiring R] [Monoid G] [AddCommMonoid M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    (fixedPointSubmodule R G M : Set M) = MulAction.fixedPoints G M :=
  rfl

/-- Membership characterization of `fixedPointSubmodule`. -/
@[grind =]
theorem mem_fixedPointSubmodule_iff (R G M : Type*) [Semiring R] [Monoid G] [AddCommMonoid M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (y : M) :
    y ∈ fixedPointSubmodule R G M ↔ ∀ g : G, g • y = y :=
  Iff.rfl

/-- The `R`-linear group-averaging trace map `y ↦ ∑ g : G, g • y` factoring through
`fixedPointSubmodule R G M`. -/
@[expose] def invariantSum (R G M : Type*) [Semiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    M →ₗ[R] fixedPointSubmodule R G M where
  toFun y := ⟨∑ g : G, g • y, fun h ↦ by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    rw [Equiv.coe_mulLeft, mul_smul]⟩
  map_add' y₁ y₂ := Subtype.ext <| by
    simp only [Submodule.coe_add, smul_add, Finset.sum_add_distrib]
  map_smul' r y := Subtype.ext <| by
    simp only [RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ smul_comm g r y

/-- Definitional expansion of `invariantSum`. -/
theorem invariantSum_def (R G M : Type*) [Semiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    invariantSum R G M =
      { toFun := fun y ↦ ⟨∑ g : G, g • y, fun h ↦ by
          rw [Finset.smul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
          rw [Equiv.coe_mulLeft, mul_smul]⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
          simp only [Submodule.coe_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r y ↦ Subtype.ext <| by
          simp only [RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ smul_comm g r y } :=
  rfl

/-- Ambient value of `invariantSum R G M y`. -/
@[simp, grind =]
theorem coe_invariantSum_apply (R G M : Type*) [Semiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (y : M) :
    (invariantSum R G M y : M) = ∑ g : G, g • y :=
  rfl

/-- Composing `invariantSum R G M` with the inclusion `(fixedPointSubmodule R G M).subtype`
yields scalar multiplication by `(Fintype.card G : R)`. -/
theorem invariantSum_comp_subtype (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    (invariantSum R G M).comp (fixedPointSubmodule R G M).subtype =
      (Fintype.card G : R) • LinearMap.id := by
  ext x
  change ∑ g : G, g • (x : M) = ((Fintype.card G : R) • x : fixedPointSubmodule R G M)
  have hsum : (∑ g : G, g • (x : M)) = ∑ _ : G, (x : M) :=
    Finset.sum_congr rfl fun g _ ↦ x.property g
  rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, SetLike.val_smul]

/-- Unit-scaled invariant retraction `(u⁻¹ : Rˣ) • invariantSum R G M` onto
`fixedPointSubmodule R G M`. -/
@[expose] def unitScaledInvariantRetract (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (u : Rˣ) :
    M →ₗ[R] fixedPointSubmodule R G M :=
  unitScaledRetract (invariantSum R G M) u

/-- Definitional expansion of `unitScaledInvariantRetract`. -/
theorem unitScaledInvariantRetract_def (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (u : Rˣ) :
    unitScaledInvariantRetract R G M u = unitScaledRetract (invariantSum R G M) u :=
  rfl

/-- Ambient value of `unitScaledInvariantRetract R G M u y`. -/
@[simp, grind =]
theorem coe_unitScaledInvariantRetract_apply (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (u : Rˣ)
    (y : M) :
    (unitScaledInvariantRetract R G M u y : M) = (u⁻¹ : Rˣ) • ∑ g : G, g • y :=
  rfl

/-- When `(Fintype.card G : R) = (u : R)`, `unitScaledInvariantRetract R G M u` is a left inverse
retraction of `(fixedPointSubmodule R G M).subtype`. -/
theorem unitScaledInvariantRetract_comp_subtype (R G M : Type*) [CommSemiring R] [Group G]
    [Fintype G] [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (u : Rˣ) (hu : (Fintype.card G : R) = (u : R)) :
    (unitScaledInvariantRetract R G M u).comp (fixedPointSubmodule R G M).subtype = LinearMap.id :=
  unitScaledRetract_comp_eq_id (fixedPointSubmodule R G M).subtype (invariantSum R G M) u
    ((invariantSum_comp_subtype R G M).trans (by rw [hu]))

/-- When `(Fintype.card G : R) = (u : R)`, `unitScaledInvariantRetract R G M u` is surjective onto
`fixedPointSubmodule R G M`. -/
theorem unitScaledInvariantRetract_surjective (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (u : Rˣ)
    (hu : (Fintype.card G : R) = (u : R)) :
    Function.Surjective (unitScaledInvariantRetract R G M u) :=
  unitScaledRetract_surjective (fixedPointSubmodule R G M).subtype (invariantSum R G M) u
    ((invariantSum_comp_subtype R G M).trans (by rw [hu]))

/-- Idempotent averaging projector onto `fixedPointSubmodule R G M` along
`LinearMap.ker (invariantSum R G M)`. -/
@[expose] def invariantSplitProj (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (u : Rˣ) :
    M →ₗ[R] M :=
  unitSplitProj (fixedPointSubmodule R G M).subtype (invariantSum R G M) u

/-- Definitional expansion of `invariantSplitProj`. -/
theorem invariantSplitProj_def (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (u : Rˣ) :
    invariantSplitProj R G M u =
      unitSplitProj (fixedPointSubmodule R G M).subtype (invariantSum R G M) u :=
  rfl

/-- Maschke-style invariant splitting: when `(Fintype.card G : R)` is a unit in `R`,
`fixedPointSubmodule R G M` and `LinearMap.ker (invariantSum R G M)` are complementary
submodules of `M`. -/
theorem invariantSplitting (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (hu : IsUnit (Fintype.card G : R)) :
    IsCompl (fixedPointSubmodule R G M) (LinearMap.ker (invariantSum R G M)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext y
    simp only [Submodule.mem_inf, mem_fixedPointSubmodule_iff, LinearMap.mem_ker,
      Submodule.mem_bot]
    refine ⟨fun ⟨hyG, hySum⟩ ↦ ?_, fun hy ↦ ⟨fun g ↦ by rw [hy, smul_zero], by rw [hy, map_zero]⟩⟩
    have hcard : (Fintype.card G : R) • y = 0 := by
      have hsum : (invariantSum R G M y : M) = ∑ g : G, g • y := rfl
      have h0 : (∑ g : G, g • y) = 0 := by rw [← hsum, hySum, ZeroMemClass.coe_zero]
      have hfix : (∑ g : G, g • y) = (Fintype.card G : R) • y := by
        simp only [hyG, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
      exact hfix.symm.trans h0
    have hux : hu.unit • y = 0 := by
      rw [Units.smul_def, hu.unit_spec]
      exact hcard
    simpa only [inv_smul_smul, smul_zero] using congrArg (fun z ↦ (hu.unit⁻¹ : Rˣ) • z) hux
  · rw [Submodule.eq_top_iff']
    intro y
    refine Submodule.mem_sup.mpr ⟨invariantSplitProj R G M hu.unit y, ?_,
      y - invariantSplitProj R G M hu.unit y, ?_, add_sub_cancel _ _⟩
    · simp only [invariantSplitProj_def, unitSplitProj_def, LinearMap.comp_apply,
        unitScaledSection_apply, Submodule.coe_subtype]
      exact (fixedPointSubmodule R G M).smul_mem _ (invariantSum R G M y).property
    · rw [LinearMap.mem_ker]
      apply Subtype.ext
      have hcomp : (invariantSum R G M).comp (fixedPointSubmodule R G M).subtype =
          (hu.unit : R) • LinearMap.id :=
        (invariantSum_comp_subtype R G M).trans (by rw [hu.unit_spec])
      have hsub : invariantSum R G M (invariantSplitProj R G M hu.unit y) =
          invariantSum R G M y := by
        simpa only [invariantSplitProj_def, unitSplitProj_def, LinearMap.comp_apply] using
          comp_unitScaledSection_apply (fixedPointSubmodule R G M).subtype
            (invariantSum R G M) hu.unit hcomp (invariantSum R G M y)
      have heq : (invariantSum R G M y : M) +
          (invariantSum R G M (y - invariantSplitProj R G M hu.unit y) : M) =
          (invariantSum R G M y : M) := by
        calc
          (invariantSum R G M y : M) +
              (invariantSum R G M (y - invariantSplitProj R G M hu.unit y) : M)
            = (invariantSum R G M (invariantSplitProj R G M hu.unit y) : M) +
                (invariantSum R G M (y - invariantSplitProj R G M hu.unit y) : M) := by
                rw [hsub]
          _ = (invariantSum R G M y : M) := by
                rw [← Submodule.coe_add, ← map_add, add_sub_cancel]
      exact add_left_cancel (a := (invariantSum R G M y : M)) (heq.trans (add_zero _).symm)

/-- Constructive Maschke direct-sum equivalence
`M ≃ₗ[R] fixedPointSubmodule R G M × LinearMap.ker (invariantSum R G M)` when
`IsUnit (Fintype.card G : R)`. -/
@[expose] noncomputable def invariantSplittingEquiv (R G M : Type*) [CommSemiring R] [Group G]
    [Fintype G] [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (hu : IsUnit (Fintype.card G : R)) :
    M ≃ₗ[R] fixedPointSubmodule R G M × LinearMap.ker (invariantSum R G M) where
  toFun y := (invariantSum R G M y, ⟨y - invariantSplitProj R G M hu.unit y, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hcomp : (invariantSum R G M).comp (fixedPointSubmodule R G M).subtype =
        (hu.unit : R) • LinearMap.id :=
      (invariantSum_comp_subtype R G M).trans (by rw [hu.unit_spec])
    have hsub : invariantSum R G M (invariantSplitProj R G M hu.unit y) =
        invariantSum R G M y := by
      simpa only [invariantSplitProj_def, unitSplitProj_def, LinearMap.comp_apply] using
        comp_unitScaledSection_apply (fixedPointSubmodule R G M).subtype
          (invariantSum R G M) hu.unit hcomp (invariantSum R G M y)
    have heq : (invariantSum R G M y : M) +
        (invariantSum R G M (y - invariantSplitProj R G M hu.unit y) : M) =
        (invariantSum R G M y : M) := by
      calc
        (invariantSum R G M y : M) +
            (invariantSum R G M (y - invariantSplitProj R G M hu.unit y) : M)
          = (invariantSum R G M (invariantSplitProj R G M hu.unit y) : M) +
              (invariantSum R G M (y - invariantSplitProj R G M hu.unit y) : M) := by
              rw [hsub]
        _ = (invariantSum R G M y : M) := by
              rw [← Submodule.coe_add, ← map_add, add_sub_cancel]
    exact add_left_cancel (a := (invariantSum R G M y : M)) (heq.trans (add_zero _).symm)⟩)
  map_add' y₁ y₂ := by
    refine Prod.ext (map_add (invariantSum R G M) y₁ y₂) (Subtype.ext ?_)
    simp only [Prod.snd_add, Submodule.coe_add, map_add]
    abel
  map_smul' r y := by
    refine Prod.ext (map_smul (invariantSum R G M) r y) (Subtype.ext ?_)
    simp only [RingHom.id_apply, Prod.smul_snd, SetLike.val_smul, map_smul, smul_sub]
  invFun p := ((hu.unit⁻¹ : Rˣ) : R) • (p.fst : M) + (p.snd : M)
  left_inv y := by
    change ((hu.unit⁻¹ : Rˣ) : R) • (invariantSum R G M y : M) +
      (y - invariantSplitProj R G M hu.unit y) = y
    have hproj : invariantSplitProj R G M hu.unit y =
        ((hu.unit⁻¹ : Rˣ) : R) • (invariantSum R G M y : M) := rfl
    rw [hproj]
    abel
  right_inv p := by
    rcases p with ⟨x, k⟩
    have hcomp : (invariantSum R G M).comp (fixedPointSubmodule R G M).subtype =
        (hu.unit : R) • LinearMap.id :=
      (invariantSum_comp_subtype R G M).trans (by rw [hu.unit_spec])
    have hgk : invariantSum R G M (k : M) = 0 := LinearMap.mem_ker.mp k.property
    have hsec : invariantSum R G M (((hu.unit⁻¹ : Rˣ) : R) • (x : M)) = x := by
      simpa only [unitScaledSection_apply, Submodule.coe_subtype, Units.smul_def] using
        comp_unitScaledSection_apply (fixedPointSubmodule R G M).subtype
          (invariantSum R G M) hu.unit hcomp x
    have hfst : invariantSum R G M (((hu.unit⁻¹ : Rˣ) : R) • (x : M) + (k : M)) = x := by
      rw [map_add, hsec, hgk, add_zero]
    refine Prod.ext hfst (Subtype.ext ?_)
    dsimp only
    have hproj : invariantSplitProj R G M hu.unit (((hu.unit⁻¹ : Rˣ) : R) • (x : M) + (k : M)) =
        ((hu.unit⁻¹ : Rˣ) : R) • (x : M) := by
      change ((hu.unit⁻¹ : Rˣ) : R) •
          ((invariantSum R G M (((hu.unit⁻¹ : Rˣ) : R) • (x : M) + (k : M)) : M)) =
        ((hu.unit⁻¹ : Rˣ) : R) • (x : M)
      rw [hfst]
    rw [hproj]
    abel

/-- Definitional expansion of `invariantSplittingEquiv`. -/
theorem invariantSplittingEquiv_def (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (hu : IsUnit (Fintype.card G : R)) :
    invariantSplittingEquiv R G M hu =
      { toFun := fun y ↦ (invariantSum R G M y, ⟨y - invariantSplitProj R G M hu.unit y,
          ((invariantSplittingEquiv R G M hu y).2).property⟩)
        map_add' := fun y₁ y₂ ↦ (invariantSplittingEquiv R G M hu).map_add' y₁ y₂
        map_smul' := fun r y ↦ (invariantSplittingEquiv R G M hu).map_smul' r y
        invFun := fun p ↦ ((hu.unit⁻¹ : Rˣ) : R) • (p.fst : M) + (p.snd : M)
        left_inv := fun y ↦ (invariantSplittingEquiv R G M hu).left_inv y
        right_inv := fun p ↦ (invariantSplittingEquiv R G M hu).right_inv p } :=
  rfl

/-- First coordinate of `invariantSplittingEquiv R G M hu y`. -/
@[simp, grind =]
theorem invariantSplittingEquiv_apply_fst (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (hu : IsUnit (Fintype.card G : R)) (y : M) :
    (invariantSplittingEquiv R G M hu y).fst = invariantSum R G M y :=
  rfl

/-- Inverse evaluation of `invariantSplittingEquiv`. -/
@[simp, grind =]
theorem invariantSplittingEquiv_symm_apply (R G M : Type*) [CommSemiring R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (hu : IsUnit (Fintype.card G : R))
    (p : fixedPointSubmodule R G M × LinearMap.ker (invariantSum R G M)) :
    (invariantSplittingEquiv R G M hu).symm p =
      ((hu.unit⁻¹ : Rˣ) : R) • (p.fst : M) + (p.snd : M) :=
  rfl

/-- If `M` is projective over `R` and `(Fintype.card G : R)` is a unit in `R`, then the
fixed-point submodule `fixedPointSubmodule R G M` is projective over `R`. -/
theorem projective_fixedPointSubmodule_of_isUnit_card (R G M : Type*) [CommSemiring R] [Group G]
    [Fintype G] [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    [Module.Projective R M] (hu : IsUnit (Fintype.card G : R)) :
    Module.Projective R (fixedPointSubmodule R G M) :=
  projective_of_comp_eq_unit_smul (fixedPointSubmodule R G M).subtype (invariantSum R G M) hu.unit
    ((invariantSum_comp_subtype R G M).trans (by rw [hu.unit_spec]))

end InvariantAveraging

/-! ### 5. Sharpness Obstructions for Non-Units and Ground Witnesses -/

section SharpnessObstructions

/-- For any commutative semiring `R` and any non-unit `a : R`, there exist `R`-linear maps
`f, g : R →ₗ[R] R` with `g.comp f = a • LinearMap.id` such that `g` is not surjective. -/
theorem exists_comp_eq_smul_not_surjective_of_not_isUnit {R : Type*} [CommSemiring R] {a : R}
    (ha : ¬ IsUnit a) :
    ∃ f g : R →ₗ[R] R, g.comp f = a • LinearMap.id ∧ ¬ Function.Surjective g := by
  refine ⟨LinearMap.id, a • LinearMap.id, by simp only [LinearMap.comp_id], fun hsurj ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj (1 : R)
  apply ha
  exact isUnit_iff_exists_inv.mpr ⟨x, by simpa only [LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul] using hx⟩

/-- Over `ZMod m`, whenever `¬ Nat.Coprime d m`, there exist `ZMod m`-linear maps
`f, g : ZMod m →ₗ[ZMod m] ZMod m` satisfying `g.comp f = d • LinearMap.id` with `g` not
surjective. -/
theorem not_surjective_comp_of_not_coprime {m d : ℕ} (hd : ¬ Nat.Coprime d m) :
    ∃ f g : ZMod m →ₗ[ZMod m] ZMod m, g.comp f = d • LinearMap.id ∧ ¬ Function.Surjective g := by
  have hnot : ¬ IsUnit (d : ZMod m) := by rwa [ZMod.isUnit_iff_coprime]
  simpa only [Nat.cast_smul_eq_nsmul] using
    exists_comp_eq_smul_not_surjective_of_not_isUnit hnot

/-- Over `ZMod m`, whenever `1 < d` divides `m`, there exist `ZMod m`-linear maps
`f, g : ZMod m →ₗ[ZMod m] ZMod m` satisfying `g.comp f = d • LinearMap.id` with `g` not
surjective. -/
theorem not_surjective_comp_of_dvd_modulus {m d : ℕ} (hd1 : 1 < d) (hdm : d ∣ m) :
    ∃ f g : ZMod m →ₗ[ZMod m] ZMod m, g.comp f = d • LinearMap.id ∧ ¬ Function.Surjective g :=
  not_surjective_comp_of_not_coprime (Nat.not_coprime_of_dvd_of_dvd hd1 dvd_rfl hdm)

/-- Over `ZMod (l ^ nu)` with `[Fact (Nat.Prime l)]`, `0 < nu`, and `l ∣ d`, there exist
`ZMod (l ^ nu)`-linear maps `f, g` with `g.comp f = d • LinearMap.id` such that `g` is not
surjective. -/
theorem not_surjective_comp_primePow_of_dvd {l nu d : ℕ} [Fact (Nat.Prime l)] (hnu : 0 < nu)
    (hld : l ∣ d) :
    ∃ f g : ZMod (l ^ nu) →ₗ[ZMod (l ^ nu)] ZMod (l ^ nu),
      g.comp f = d • LinearMap.id ∧ ¬ Function.Surjective g :=
  not_surjective_comp_of_not_coprime
    (Nat.not_coprime_of_dvd_of_dvd (Fact.out : Nat.Prime l).one_lt hld (dvd_pow_self l hnu.ne'))

/-! #### Ground non-vacuity and sharpness examples -/

-- Positive non-degenerate splitting witness over `ZMod (3 ^ 2)` (`= ZMod 9`) with `d = 2`:
-- `f : ZMod 9 → (ZMod 9 × ZMod 9)` (`x ↦ (2 * x, x)`) and `g : (ZMod 9 × ZMod 9) → ZMod 9`
-- (`(x, y) ↦ x`) satisfy `g.comp f = 2 • LinearMap.id`, splitting `ZMod 9 × ZMod 9` with
-- nontrivial range and kernel.
example :
    ∃ (f : ZMod (3 ^ 2) →ₗ[ZMod (3 ^ 2)] (ZMod (3 ^ 2) × ZMod (3 ^ 2)))
      (g : (ZMod (3 ^ 2) × ZMod (3 ^ 2)) →ₗ[ZMod (3 ^ 2)] ZMod (3 ^ 2)),
      let h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
      g.comp f = 2 • LinearMap.id ∧
        g.comp (@primePowUnitSection 3 2 h3 _ _ _ _ _ _ f 2 (by decide)) = LinearMap.id ∧
        IsCompl (LinearMap.range f) (LinearMap.ker g) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let f : ZMod (3 ^ 2) →ₗ[ZMod (3 ^ 2)] (ZMod (3 ^ 2) × ZMod (3 ^ 2)) :=
    (2 : ZMod (3 ^ 2)) • LinearMap.inl (ZMod (3 ^ 2)) (ZMod (3 ^ 2)) (ZMod (3 ^ 2)) +
      LinearMap.inr (ZMod (3 ^ 2)) (ZMod (3 ^ 2)) (ZMod (3 ^ 2))
  let g : (ZMod (3 ^ 2) × ZMod (3 ^ 2)) →ₗ[ZMod (3 ^ 2)] ZMod (3 ^ 2) :=
    LinearMap.fst (ZMod (3 ^ 2)) (ZMod (3 ^ 2)) (ZMod (3 ^ 2))
  have hcomp : g.comp f = (2 : ℕ) • LinearMap.id := by
    ext
    simp [f, g, two_smul]
  exact ⟨f, g, hcomp, primePow_comp_section_eq_id f g 2 (by decide) hcomp,
    primePow_isCompl_range_ker f g 2 (by decide) hcomp⟩

-- Sharpness obstruction witness over `ZMod 9` with `d = 3` (`3 ∣ 9`).
example :
    ∃ f g : ZMod 9 →ₗ[ZMod 9] ZMod 9,
      g.comp f = (3 : ℕ) • LinearMap.id ∧ ¬ Function.Surjective g :=
  not_surjective_comp_of_dvd_modulus (by decide : 1 < 3) (by decide : 3 ∣ 9)

-- Positive modular coprime surjectivity witness over `ZMod 9` for `d = 2` (`Nat.Coprime 2 9`).
example :
    ∃ f g : ZMod 9 →ₗ[ZMod 9] ZMod 9,
      g.comp f = (2 : ℕ) • LinearMap.id ∧ Function.Surjective g := by
  let f : ZMod 9 →ₗ[ZMod 9] ZMod 9 := LinearMap.id
  let g : ZMod 9 →ₗ[ZMod 9] ZMod 9 := (2 : ℕ) • LinearMap.id
  have hcomp : g.comp f = (2 : ℕ) • LinearMap.id := rfl
  exact ⟨f, g, hcomp, coprime_surjective f g 2 (by decide : Nat.Coprime 2 9) hcomp⟩

-- Non-degenerate Maschke invariant splitting witness: `(ZMod 3)ˣ` acts on `ZMod 3` (via units),
-- so `Fintype.card (ZMod 3)ˣ = 2` is a unit in `ZMod 3`.
example :
    IsCompl (fixedPointSubmodule (ZMod 3) (ZMod 3)ˣ (ZMod 3))
      (LinearMap.ker (invariantSum (ZMod 3) (ZMod 3)ˣ (ZMod 3))) ∧
    Nonempty (ZMod 3 ≃ₗ[ZMod 3]
      fixedPointSubmodule (ZMod 3) (ZMod 3)ˣ (ZMod 3) ×
        LinearMap.ker (invariantSum (ZMod 3) (ZMod 3)ˣ (ZMod 3))) ∧
    Module.Projective (ZMod 3) (fixedPointSubmodule (ZMod 3) (ZMod 3)ˣ (ZMod 3)) := by
  have hu : IsUnit (Fintype.card (ZMod 3)ˣ : ZMod 3) := by
    have hcard : Fintype.card (ZMod 3)ˣ = 2 := by decide
    rw [hcard]
    exact (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
  exact ⟨invariantSplitting (ZMod 3) (ZMod 3)ˣ (ZMod 3) hu,
    ⟨invariantSplittingEquiv (ZMod 3) (ZMod 3)ˣ (ZMod 3) hu⟩,
    projective_fixedPointSubmodule_of_isUnit_card (ZMod 3) (ZMod 3)ˣ (ZMod 3) hu⟩

-- Noncommutative central-unit section and retraction witness over `End (ZMod 5) (ZMod 5 × ZMod 5)`
-- with the central unit `2 • id`.
example :
    let R := Module.End (ZMod 5) (ZMod 5 × ZMod 5)
    ∃ (u : (Submonoid.center R)ˣ) (f : R →ₗ[R] (R × R)) (g : (R × R) →ₗ[R] R),
      g.comp f = ((u : Submonoid.center R) • LinearMap.id) ∧
      g.comp (centralUnitScaledSection f u) = LinearMap.id ∧
      (centralUnitScaledRetract g u).comp f = LinearMap.id := by
  let R := Module.End (ZMod 5) (ZMod 5 × ZMod 5)
  let c2 : Submonoid.center R :=
    ⟨((2 : ZMod 5) • (1 : R)), Submonoid.mem_center_iff.mpr fun T ↦
      LinearMap.ext fun p ↦ by simp⟩
  let c3 : Submonoid.center R :=
    ⟨((3 : ZMod 5) • (1 : R)), Submonoid.mem_center_iff.mpr fun T ↦
      LinearMap.ext fun p ↦ by simp⟩
  have h23 : c2 * c3 = 1 := by
    apply Subtype.ext
    refine LinearMap.ext fun p ↦ ?_
    change (((2 : ZMod 5) • (1 : R)) * ((3 : ZMod 5) • (1 : R))) p = p
    simp [smul_smul, show (3 : ZMod 5) * 2 = 1 by decide]
  have h32 : c3 * c2 = 1 := by
    apply Subtype.ext
    refine LinearMap.ext fun p ↦ ?_
    change (((3 : ZMod 5) • (1 : R)) * ((2 : ZMod 5) • (1 : R))) p = p
    simp [smul_smul, show (2 : ZMod 5) * 3 = 1 by decide]
  let u : (Submonoid.center R)ˣ := ⟨c2, c3, h23, h32⟩
  let f : R →ₗ[R] (R × R) := c2 • LinearMap.inl R R R + LinearMap.inr R R R
  let g : (R × R) →ₗ[R] R := LinearMap.fst R R R
  have hcomp : g.comp f = ((u : Submonoid.center R) • LinearMap.id) := by
    apply LinearMap.ext
    intro T
    simp [f, g, u, c2]
  exact ⟨u, f, g, hcomp,
    comp_centralUnitScaledSection_eq_id f g u hcomp,
    centralUnitScaledRetract_comp_eq_id f g u hcomp⟩

end SharpnessObstructions

end PaperLib.Algebra.Module

end
