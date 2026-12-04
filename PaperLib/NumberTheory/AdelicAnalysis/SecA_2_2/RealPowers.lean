/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Order.Ring.Units

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Group.Units

/-!
# Positive real power endomorphisms and unit absolute value bridges

This module provides continuous homomorphisms and topological group isomorphisms between `ℝ≥0ˣ`,
`ℝˣ`, and `Units.posSubgroup ℝ`: the real-power endomorphisms `nnrealUnitsRpowHom r : ℝ≥0ˣ →ₜ* ℝ≥0ˣ`
and automorphisms `nnrealUnitsRpowEquiv r hr : ℝ≥0ˣ ≃ₜ* ℝ≥0ˣ`, the canonical embedding
`nnrealUnitsToRealUnits : ℝ≥0ˣ →ₜ* ℝˣ`, the Euclidean absolute value homomorphism
`realUnitsAbsHom : ℝˣ →ₜ* ℝ≥0ˣ`, and the topological group isomorphism
`nnrealUnitsEquivPosSubgroup : ℝ≥0ˣ ≃ₜ* Units.posSubgroup ℝ`.

## Main declarations

* `GlobalNumberFields.nnrealUnitsRpowHom`: `t ↦ t ^ r` as a continuous endomorphism of `ℝ≥0ˣ`.
* `GlobalNumberFields.powContinuousMonoidHom`: `g ↦ g ^ n` as a continuous endomorphism.
* `GlobalNumberFields.nnrealUnitsRpowEquiv`: `t ↦ t ^ r` for `r ≠ 0` as a topological group
  automorphism of `ℝ≥0ˣ`.
* `GlobalNumberFields.nnrealUnitsToRealUnits`: the canonical embedding `ℝ≥0ˣ →ₜ* ℝˣ`.
* `GlobalNumberFields.realUnitsAbsHom`: the Euclidean absolute value `ℝˣ →ₜ* ℝ≥0ˣ`.
* `GlobalNumberFields.nnrealUnitsEquivPosSubgroup`: the topological group isomorphism
  `ℝ≥0ˣ ≃ₜ* Units.posSubgroup ℝ`.
-/

public section
noncomputable section

open scoped NNReal

namespace GlobalNumberFields

/-- Raising positive reals `ℝ≥0ˣ` to a real power `r : ℝ` as a continuous group endomorphism. -/
def nnrealUnitsRpowHom (r : ℝ) : ℝ≥0ˣ →ₜ* ℝ≥0ˣ where
  toMonoidHom := Units.map (NNReal.rpowMonoidHom r)
  continuous_toFun := by
    have hval :
        Continuous fun t : ℝ≥0ˣ ↦ ((Units.map (NNReal.rpowMonoidHom r) t : ℝ≥0ˣ) : ℝ≥0) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      change ContinuousAt (fun x : ℝ≥0ˣ ↦ (x : ℝ≥0) ^ r) t
      exact (NNReal.continuousAt_rpow_const (Or.inl t.ne_zero)).comp
        Units.continuous_val.continuousAt
    have hinv : Continuous fun t : ℝ≥0ˣ ↦
        (((Units.map (NNReal.rpowMonoidHom r) t)⁻¹ : ℝ≥0ˣ) : ℝ≥0) := by
      have heq : (fun x : ℝ≥0ˣ ↦ (((Units.map (NNReal.rpowMonoidHom r) x)⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
          fun x : ℝ≥0ˣ ↦ ((Units.map (NNReal.rpowMonoidHom r) x⁻¹ : ℝ≥0ˣ) : ℝ≥0) := by
        funext x
        rw [← map_inv]
      rw [heq]
      exact hval.comp continuous_inv
    exact Units.continuous_iff.mpr ⟨hval, hinv⟩

/-- Underlying `ℝ≥0` value of `nnrealUnitsRpowHom r t`. -/
@[simp, grind =]
theorem coe_nnrealUnitsRpowHom (r : ℝ) (t : ℝ≥0ˣ) :
    ((nnrealUnitsRpowHom r t : ℝ≥0ˣ) : ℝ≥0) = (t : ℝ≥0) ^ r :=
  (rfl)

/-- Explicit monoid-homomorphism formula for `nnrealUnitsRpowHom r`. -/
theorem nnrealUnitsRpowHom_def (r : ℝ) :
    (nnrealUnitsRpowHom r).toMonoidHom = Units.map (NNReal.rpowMonoidHom r) := by
  ext t : 1
  apply Units.ext
  simp

/-- Composition of real power endomorphisms of `ℝ≥0ˣ`. -/
@[simp]
theorem nnrealUnitsRpowHom_comp (r s : ℝ) :
    (nnrealUnitsRpowHom r).comp (nnrealUnitsRpowHom s) = nnrealUnitsRpowHom (s * r) := by
  ext t : 1
  apply Units.ext
  simp [NNReal.rpow_mul]

/-- Nested application of `nnrealUnitsRpowHom` multiplies exponents. -/
@[simp]
theorem nnrealUnitsRpowHom_apply_nnrealUnitsRpowHom (r s : ℝ) (t : ℝ≥0ˣ) :
    nnrealUnitsRpowHom r (nnrealUnitsRpowHom s t) = nnrealUnitsRpowHom (s * r) t :=
  DFunLike.congr_fun (nnrealUnitsRpowHom_comp r s) t

/-- The `1`-st power endomorphism of `ℝ≥0ˣ` is the identity. -/
@[simp]
theorem nnrealUnitsRpowHom_one : nnrealUnitsRpowHom 1 = ContinuousMonoidHom.id ℝ≥0ˣ := by
  ext t : 1
  apply Units.ext
  simp

/-- The `0`-th power endomorphism of `ℝ≥0ˣ` is the trivial homomorphism `1`. -/
@[simp]
theorem nnrealUnitsRpowHom_zero : nnrealUnitsRpowHom 0 = 1 := by
  ext t : 1
  apply Units.ext
  simp

/-- Natural powers on `ℝ≥0ˣ` agree with `nnrealUnitsRpowHom`. -/
@[simp]
theorem nnrealUnitsRpowHom_natCast (n : ℕ) (t : ℝ≥0ˣ) :
    nnrealUnitsRpowHom (n : ℝ) t = t ^ n := by
  apply Units.ext
  simp [NNReal.rpow_natCast]

/-- The `n`-th power map `g ↦ g ^ n` on any topological commutative monoid as a bundled continuous
endomorphism. -/
def powContinuousMonoidHom (G : Type*) [CommMonoid G] [TopologicalSpace G] [ContinuousMul G]
    (n : ℕ) : G →ₜ* G where
  toMonoidHom := powMonoidHom n
  continuous_toFun := continuous_pow n

/-- Evaluation of `powContinuousMonoidHom G n` at `g`. -/
@[simp, grind =]
theorem powContinuousMonoidHom_apply (G : Type*) [CommMonoid G] [TopologicalSpace G]
    [ContinuousMul G] (n : ℕ) (g : G) :
    powContinuousMonoidHom G n g = g ^ n :=
  (rfl)

/-- For a nonzero real exponent `r ≠ 0`, `t ↦ t ^ r` is an automorphism of the topological group
`ℝ≥0ˣ` with inverse `t ↦ t ^ r⁻¹`. -/
def nnrealUnitsRpowEquiv (r : ℝ) (hr : r ≠ 0) : ℝ≥0ˣ ≃ₜ* ℝ≥0ˣ where
  toFun := nnrealUnitsRpowHom r
  invFun := nnrealUnitsRpowHom r⁻¹
  left_inv t := by simp [mul_inv_cancel₀ hr]
  right_inv t := by simp [inv_mul_cancel₀ hr]
  map_mul' := map_mul (nnrealUnitsRpowHom r)
  continuous_toFun := (nnrealUnitsRpowHom r).continuous
  continuous_invFun := (nnrealUnitsRpowHom r⁻¹).continuous

/-- Forward application of `nnrealUnitsRpowEquiv r hr`. -/
@[simp, grind =]
theorem nnrealUnitsRpowEquiv_apply (r : ℝ) (hr : r ≠ 0) (t : ℝ≥0ˣ) :
    nnrealUnitsRpowEquiv r hr t = nnrealUnitsRpowHom r t :=
  (rfl)

/-- Inverse application of `nnrealUnitsRpowEquiv r hr`. -/
@[simp, grind =]
theorem nnrealUnitsRpowEquiv_symm_apply (r : ℝ) (hr : r ≠ 0) (t : ℝ≥0ˣ) :
    (nnrealUnitsRpowEquiv r hr).symm t = nnrealUnitsRpowHom r⁻¹ t :=
  (rfl)

/-- The canonical embedding `ℝ≥0ˣ →ₜ* ℝˣ` of positive reals into `ℝˣ`. -/
def nnrealUnitsToRealUnits : ℝ≥0ˣ →ₜ* ℝˣ where
  toMonoidHom := Units.map NNReal.toRealHom.toMonoidHom
  continuous_toFun := NNReal.continuous_coe.units_map _

/-- Underlying real value of `nnrealUnitsToRealUnits t`. -/
@[simp, grind =]
theorem coe_nnrealUnitsToRealUnits (t : ℝ≥0ˣ) :
    (nnrealUnitsToRealUnits t : ℝ) = ((t : ℝ≥0) : ℝ) :=
  (rfl)

/-- The image of `nnrealUnitsToRealUnits t` in `ℝ` is strictly positive. -/
theorem nnrealUnitsToRealUnits_pos (t : ℝ≥0ˣ) :
    (0 : ℝ) < (nnrealUnitsToRealUnits t : ℝ) :=
  NNReal.coe_pos.mpr t.ne_zero.bot_lt

/-- The canonical embedding `ℝ≥0ˣ →ₜ* ℝˣ` is injective. -/
theorem nnrealUnitsToRealUnits_injective : Function.Injective nnrealUnitsToRealUnits := by
  intro a b hab
  apply Units.ext
  apply NNReal.eq
  simpa using congrArg (fun u : ℝˣ ↦ (u : ℝ)) hab

/-- The Euclidean absolute value `|·|_ℝ : ℝˣ →ₜ* ℝ≥0ˣ`. -/
def realUnitsAbsHom : ℝˣ →ₜ* ℝ≥0ˣ :=
  let φ : ℝˣ →* ℝ≥0 :=
    { toFun := fun t ↦ Real.toNNReal |(t : ℝ)|
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [abs_mul, Real.toNNReal_mul (abs_nonneg _)] }
  { toMonoidHom := MonoidHom.toHomUnits φ
    continuous_toFun := by
      have h : Continuous φ :=
        continuous_real_toNNReal.comp (continuous_abs.comp Units.continuous_val)
      refine Units.continuous_iff.mpr ⟨h, ?_⟩
      exact (h.comp continuous_inv).congr fun t ↦ by
        change φ t⁻¹ = (((MonoidHom.toHomUnits φ t)⁻¹ : ℝ≥0ˣ) : ℝ≥0)
        rw [← map_inv]
        rfl }

/-- Real value of `realUnitsAbsHom t` is `|t|`. -/
@[simp, grind =]
theorem coe_realUnitsAbsHom (t : ℝˣ) :
    ((realUnitsAbsHom t : ℝ≥0) : ℝ) = |(t : ℝ)| :=
  Real.coe_toNNReal _ (abs_nonneg _)

/-- `realUnitsAbsHom` is invariant under negation in `ℝˣ`. -/
@[simp]
theorem realUnitsAbsHom_neg (t : ℝˣ) :
    realUnitsAbsHom (-t) = realUnitsAbsHom t := by
  apply Units.ext
  apply NNReal.eq
  simp

/-- On positive reals, `realUnitsAbsHom` is the left inverse of `nnrealUnitsToRealUnits`. -/
@[simp]
theorem realUnitsAbsHom_nnrealUnitsToRealUnits (t : ℝ≥0ˣ) :
    realUnitsAbsHom (nnrealUnitsToRealUnits t) = t := by
  apply Units.ext
  apply NNReal.eq
  simp

/-- The topological group isomorphism `ℝ≥0ˣ ≃ₜ* Units.posSubgroup ℝ`. -/
def nnrealUnitsEquivPosSubgroup : ℝ≥0ˣ ≃ₜ* Units.posSubgroup ℝ where
  toFun t := ⟨nnrealUnitsToRealUnits t, by
    rw [Units.mem_posSubgroup]
    exact nnrealUnitsToRealUnits_pos t⟩
  invFun u := realUnitsAbsHom u.1
  left_inv t := realUnitsAbsHom_nnrealUnitsToRealUnits t
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    have hu : (0 : ℝ) < (u.1 : ℝ) := (Units.mem_posSubgroup u.1).mp u.2
    simp [abs_of_pos hu]
  map_mul' x y := Subtype.ext (map_mul nnrealUnitsToRealUnits x y)
  continuous_toFun := nnrealUnitsToRealUnits.continuous.subtype_mk fun t ↦ by
    rw [Units.mem_posSubgroup]
    exact nnrealUnitsToRealUnits_pos t
  continuous_invFun := realUnitsAbsHom.continuous.comp continuous_subtype_val

/-- Forward formula for `nnrealUnitsEquivPosSubgroup`: the underlying real unit is
`nnrealUnitsToRealUnits t`. -/
@[simp, grind =]
theorem coe_nnrealUnitsEquivPosSubgroup (t : ℝ≥0ˣ) :
    (nnrealUnitsEquivPosSubgroup t : ℝˣ) = nnrealUnitsToRealUnits t :=
  (rfl)

/-- Inverse formula for `nnrealUnitsEquivPosSubgroup`: `realUnitsAbsHom u.1`. -/
@[simp, grind =]
theorem nnrealUnitsEquivPosSubgroup_symm_apply (u : Units.posSubgroup ℝ) :
    nnrealUnitsEquivPosSubgroup.symm u = realUnitsAbsHom u.1 :=
  (rfl)

end GlobalNumberFields
