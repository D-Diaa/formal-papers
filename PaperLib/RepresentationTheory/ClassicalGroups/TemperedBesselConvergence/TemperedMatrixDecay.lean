module

public import PaperLib.RepresentationTheory.SmoothAdmissible.MatrixCoefficient
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unitary Matrix Coefficients, Harish-Chandra Tempered Decay, and Functorial Permanence

This module develops Hilbert-space unitary group representations, sesquilinear matrix coefficients,
Harish-Chandra tempered matrix-coefficient bounds, quantitative seminorm-controlled temperedness
for uniform convergence over bounded smooth families (Y. Liu 2016, §2.1, R. N. Harris 2014, and
Cowling, Haagerup, and Howe 1988), functorial permanence of temperedness, and explicit
infinite-dimensional tempered versus one-dimensional non-tempered witnesses on `Multiplicative ℤ`.

Following Mathlib's sesquilinear inner-product convention, `@inner ℂ H _ x y` is conjugate-linear
in `x` and `ℂ`-linear in `y`. Thus `hilbertMatrixCoeff π v w g = @inner ℂ H _ (π.apply g v) w`
is conjugate-linear in `v` and `ℂ`-linear in `w`, while its complex conjugate agrees with the
algebraic Riesz functional pairing `rieszDualFunctional w (π.toRepresentation g v)` and bridges
isometrically to `Representation.smoothMatrixCoeff`.

## Main declarations

* **Unitary representations and matrix coefficients**: `UnitaryGroupRep`, `UnitaryGroupRep.ext`,
  `UnitaryGroupRep.apply`, `UnitaryGroupRep.apply_one`, `UnitaryGroupRep.apply_mul`,
  `UnitaryGroupRep.apply_inv_apply`, `UnitaryGroupRep.apply_apply_inv`,
  `UnitaryGroupRep.toLinearIsometryEquiv`, `UnitaryGroupRep.apply_zero`,
  `UnitaryGroupRep.apply_add`, `UnitaryGroupRep.apply_neg`, `UnitaryGroupRep.apply_smul`,
  `UnitaryGroupRep.norm_apply`, `UnitaryGroupRep.inner_apply_apply`,
  `UnitaryGroupRep.inner_apply_left`, `UnitaryGroupRep.toRepresentation`,
  `UnitaryGroupRep.toRepresentation_apply`, `hilbertMatrixCoeff`, `hilbertMatrixCoeff_apply`,
  `hilbertMatrixCoeff_one`, `hilbertMatrixCoeff_self_one`, `hilbertMatrixCoeff_zero_left`,
  `hilbertMatrixCoeff_zero_right`, `hilbertMatrixCoeff_add_left`, `hilbertMatrixCoeff_add_right`,
  `hilbertMatrixCoeff_neg_left`, `hilbertMatrixCoeff_neg_right`, `hilbertMatrixCoeff_smul_left`,
  `hilbertMatrixCoeff_smul_right`, `hilbertMatrixCoeff_inv`, `hilbertMatrixCoeff_apply_left`,
  `hilbertMatrixCoeff_apply_right`, `hilbertMatrixCoeff_apply_left_right`,
  `norm_hilbertMatrixCoeff_le`, `rieszDualFunctional`, `rieszDualFunctional_apply`,
  `rieszDualFunctional_toRepresentation_eq_conj`, `smoothMatrixCoeff_eq_conj_hilbertMatrixCoeff`,
  `norm_smoothMatrixCoeff_eq_norm_hilbertMatrixCoeff`.
* **Tempered decay predicates and seminorm control**: `HasTemperedMatrixBound`,
  `hasTemperedMatrixBound_iff`, `hasTemperedMatrixBound_zero`, `HasTemperedMatrixBound.of_norm_le`,
  `HasTemperedMatrixBound.mono_const`, `HasTemperedMatrixBound.mono_deg`,
  `HasTemperedMatrixBound.mono_scale`, `hasTemperedMatrixBound_of_finite_support`,
  `hasTemperedMatrixBound_smoothMatrixCoeff_iff`, `IsGInvariantSet`, `isGInvariantSet_univ`,
  `IsTemperedUnitaryRep`, `TemperedSeminormBound`, `TemperedSeminormBound.mono_deg`,
  `TemperedSeminormBound.hasTemperedMatrixBound`, `TemperedSeminormBound.isTemperedUnitaryRep`,
  `TemperedSeminormBound.uniform_on_bounded`, `temperedSeminormBound_of_one_le_scale`.
* **Functorial permanence**: `HasTemperedMatrixBound.conj`, `HasTemperedMatrixBound.comp_inv`,
  `hasTemperedMatrixBound_hilbertMatrixCoeff_inv`, `inner_conjLinearIsometryEquiv`,
  `UnitaryGroupRep.contragredientOfConj`, `UnitaryGroupRep.contragredientOfConj_apply`,
  `hilbertMatrixCoeff_contragredientOfConj`, `IsTemperedUnitaryRep.contragredientOfConj`,
  `TemperedSeminormBound.contragredientOfConj`, `HasTemperedMatrixBound.smul`,
  `HasTemperedMatrixBound.add`, `HasTemperedMatrixBound.finset_sum`, `UnitaryGroupRep.directSum`,
  `hilbertMatrixCoeff_directSum`, `IsTemperedUnitaryRep.directSum`,
  `TemperedSeminormBound.directSum`, `outerScale`, `outerScale_apply`, `outerScale_nonneg`,
  `outerLogLength`, `outerLogLength_apply`, `outerLogLength_nonneg`,
  `HasTemperedMatrixBound.mul_same`, `HasTemperedMatrixBound.outerMul`,
  `UnitaryGroupRep.outerTensor`, `UnitaryGroupRep.outerTensor_apply_tmul`,
  `hilbertMatrixCoeff_outerTensor_tmul`, `hasTemperedMatrixBound_outerTensor_tmul`,
  `norm_hilbertMatrixCoeff_outerTensor_tmul_le`, `HasTemperedMatrixBound.comp_hom`,
  `UnitaryGroupRep.compHom`, `UnitaryGroupRep.compHom_apply`, `hilbertMatrixCoeff_compHom`,
  `IsTemperedUnitaryRep.compHom`, `TemperedSeminormBound.compHom`, `UnitaryIntertwiner`,
  `UnitaryIntertwiner.apply`, `UnitaryIntertwiner.map_apply`, `hilbertMatrixCoeff_intertwiner`,
  `HasTemperedMatrixBound.of_intertwiner`, `TemperedSeminormBound.pullback_intertwiner`,
  `IsTemperedUnitaryRep.map_equiv`.
* **Infinite-dimensional `ℓ²(ℤ)` witness and non-tempered trivial sharpness**:
  `memℓp_two_shift`, `bilateralShiftIsometry`, `bilateralRegularRep`,
  `bilateralRegularRep_apply_coe`, `l2BasisVec`, `l2BasisVec_apply`, `norm_l2BasisVec`,
  `bilateralRegularRep_apply_l2BasisVec`, `hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec`,
  `hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec_self_one`,
  `hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec_eq_zero_of_natAbs_gt`,
  `l2FiniteSupportSubmodule`, `mem_l2FiniteSupportSubmodule_iff`,
  `l2BasisVec_mem_l2FiniteSupportSubmodule`, `dense_l2FiniteSupportSubmodule`,
  `isGInvariantSet_l2FiniteSupportSubmodule`,
  `finite_support_hilbertMatrixCoeff_bilateralRegularRep`, `harishChandraZScale`,
  `harishChandraZScale_one`, `harishChandraZScale_inv`, `harishChandraZScale_pos`,
  `harishChandraZScale_nonneg`, `intLogLength`, `intLogLength_one`, `intLogLength_inv`,
  `intLogLength_nonneg`, `weightedL1Seminorm`, `weightedL1Seminorm_eq_sum_of_supp_subset`,
  `temperedSeminormBound_bilateralRegularRep`,
  `hasTemperedMatrixBound_bilateralRegularRep_l2BasisVec`,
  `isTemperedUnitaryRep_bilateralRegularRep`, `isTemperedUnitaryRep_bilateralRegularRep_two`,
  `trivialUnitaryRep`, `trivialUnitaryRep_apply`, `hilbertMatrixCoeff_trivialUnitaryRep`,
  `hilbertMatrixCoeff_trivialUnitaryRep_one_one`, `tendsto_harishChandraZScale_mul_pow_atTop_zero`,
  `not_hasTemperedMatrixBound_trivialUnitaryRep_one_one`,
  `not_isTemperedUnitaryRep_trivialUnitaryRep`, `tempered_vs_nontempered_int_dichotomy`.

## Source correspondence

Companion TeX file `TemperedMatrixDecay.tex`:
* `\label{def:tmd-unitary-rep}`: `UnitaryGroupRep`, `UnitaryGroupRep.apply`,
  `UnitaryGroupRep.toLinearIsometryEquiv`, `hilbertMatrixCoeff`.
* `\label{prop:tmd-matrix-coeff-calculus}`: `hilbertMatrixCoeff_one`, `hilbertMatrixCoeff_self_one`,
  `hilbertMatrixCoeff_add_left`, `hilbertMatrixCoeff_add_right`, `hilbertMatrixCoeff_smul_left`,
  `hilbertMatrixCoeff_smul_right`, `hilbertMatrixCoeff_inv`, `hilbertMatrixCoeff_apply_left`,
  `hilbertMatrixCoeff_apply_right`, `hilbertMatrixCoeff_apply_left_right`,
  `norm_hilbertMatrixCoeff_le`.
* `\label{prop:tmd-smooth-bridge}`: `UnitaryGroupRep.toRepresentation`, `rieszDualFunctional`,
  `rieszDualFunctional_toRepresentation_eq_conj`, `smoothMatrixCoeff_eq_conj_hilbertMatrixCoeff`,
  `norm_smoothMatrixCoeff_eq_norm_hilbertMatrixCoeff`.
* `\label{def:tmd-tempered-predicates}`: `IsGInvariantSet`, `HasTemperedMatrixBound`,
  `IsTemperedUnitaryRep`, `TemperedSeminormBound`.
* `\label{prop:tmd-tempered-basic}`: `HasTemperedMatrixBound.mono_const`,
  `HasTemperedMatrixBound.mono_deg`, `HasTemperedMatrixBound.mono_scale`,
  `hasTemperedMatrixBound_smoothMatrixCoeff_iff`, `hasTemperedMatrixBound_of_finite_support`,
  `TemperedSeminormBound.isTemperedUnitaryRep`, `TemperedSeminormBound.uniform_on_bounded`,
  `temperedSeminormBound_of_one_le_scale`.
* `\label{thm:tmd-permanence-linear-contragredient}`: `HasTemperedMatrixBound.conj`,
  `HasTemperedMatrixBound.comp_inv`, `hasTemperedMatrixBound_hilbertMatrixCoeff_inv`,
  `UnitaryGroupRep.contragredientOfConj`, `hilbertMatrixCoeff_contragredientOfConj`,
  `IsTemperedUnitaryRep.contragredientOfConj`, `TemperedSeminormBound.contragredientOfConj`,
  `HasTemperedMatrixBound.smul`, `HasTemperedMatrixBound.add`, `HasTemperedMatrixBound.finset_sum`.
* `\label{thm:tmd-permanence-direct-sum}`: `UnitaryGroupRep.directSum`,
  `hilbertMatrixCoeff_directSum`, `IsTemperedUnitaryRep.directSum`,
  `TemperedSeminormBound.directSum`.
* `\label{thm:tmd-permanence-outer-tensor}`: `outerScale`, `outerLogLength`,
  `HasTemperedMatrixBound.mul_same`, `HasTemperedMatrixBound.outerMul`,
  `UnitaryGroupRep.outerTensor`, `hilbertMatrixCoeff_outerTensor_tmul`,
  `hasTemperedMatrixBound_outerTensor_tmul`, `norm_hilbertMatrixCoeff_outerTensor_tmul_le`.
* `\label{thm:tmd-permanence-restriction-intertwiner}`: `UnitaryGroupRep.compHom`,
  `hilbertMatrixCoeff_compHom`, `HasTemperedMatrixBound.comp_hom`, `IsTemperedUnitaryRep.compHom`,
  `TemperedSeminormBound.compHom`, `UnitaryIntertwiner`, `hilbertMatrixCoeff_intertwiner`,
  `TemperedSeminormBound.pullback_intertwiner`, `IsTemperedUnitaryRep.map_equiv`.
* `\label{def:tmd-bilateral-regular}`: `bilateralShiftIsometry`, `bilateralRegularRep`,
  `l2BasisVec`, `l2FiniteSupportSubmodule`, `harishChandraZScale`, `intLogLength`,
  `weightedL1Seminorm`.
* `\label{thm:tmd-bilateral-tempered}`: `hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec`,
  `hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec_eq_zero_of_natAbs_gt`,
  `dense_l2FiniteSupportSubmodule`, `isGInvariantSet_l2FiniteSupportSubmodule`,
  `finite_support_hilbertMatrixCoeff_bilateralRegularRep`,
  `temperedSeminormBound_bilateralRegularRep`,
  `hasTemperedMatrixBound_bilateralRegularRep_l2BasisVec`,
  `isTemperedUnitaryRep_bilateralRegularRep`.
* `\label{thm:tmd-trivial-nontempered}`: `trivialUnitaryRep`,
  `hilbertMatrixCoeff_trivialUnitaryRep_one_one`,
  `tendsto_harishChandraZScale_mul_pow_atTop_zero`,
  `not_hasTemperedMatrixBound_trivialUnitaryRep_one_one`,
  `not_isTemperedUnitaryRep_trivialUnitaryRep`, `tempered_vs_nontempered_int_dichotomy`.
-/

@[expose] public section

open Filter Finset
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace ClassicalGroups.TemperedBesselConvergence.TemperedMatrixDecay

/-! ### 1. Unitary group representations and sesquilinear matrix coefficients -/

/-- Bundled isometric `ℂ`-linear representation of `G` on a complex inner-product space `H`
(`\label{def:tmd-unitary-rep}`). -/
structure UnitaryGroupRep (G : Type*) [Group G] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Family of `ℂ`-linear isometries describing the group action on `H`. -/
  toLinearIsometry : G → H →ₗᵢ[ℂ] H
  /-- The identity element of `G` acts as the identity isometry on `H`. -/
  map_one' : toLinearIsometry 1 = LinearIsometry.id
  /-- Group multiplication acts by composition of linear isometries. -/
  map_mul' : ∀ g h : G, toLinearIsometry (g * h) = (toLinearIsometry g).comp (toLinearIsometry h)

namespace UnitaryGroupRep

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[ext] theorem ext {π₁ π₂ : UnitaryGroupRep G H}
    (h : ∀ g : G, ∀ v : H, π₁.toLinearIsometry g v = π₂.toLinearIsometry g v) : π₁ = π₂ := by
  cases π₁
  cases π₂
  congr
  funext g
  exact LinearIsometry.ext (h g)

/-- Action of `π : UnitaryGroupRep G H` on `v : H` at `g : G` (`\label{def:tmd-unitary-rep}`). -/
def apply (π : UnitaryGroupRep G H) (g : G) (v : H) : H := π.toLinearIsometry g v

@[simp] theorem apply_one (π : UnitaryGroupRep G H) (v : H) : π.apply 1 v = v := by
  change π.toLinearIsometry 1 v = v
  rw [π.map_one']
  rfl

theorem apply_mul (π : UnitaryGroupRep G H) (g h : G) (v : H) :
    π.apply (g * h) v = π.apply g (π.apply h v) := by
  change π.toLinearIsometry (g * h) v = π.apply g (π.apply h v)
  rw [π.map_mul']
  rfl

@[simp] theorem apply_inv_apply (π : UnitaryGroupRep G H) (g : G) (v : H) :
    π.apply g⁻¹ (π.apply g v) = v := by rw [← apply_mul, inv_mul_cancel, apply_one]

@[simp] theorem apply_apply_inv (π : UnitaryGroupRep G H) (g : G) (v : H) :
    π.apply g (π.apply g⁻¹ v) = v := by rw [← apply_mul, mul_inv_cancel, apply_one]

/-- Upgrade of `π(g)` to a surjective unitary operator `H ≃ₗᵢ[ℂ] H`
(`\label{def:tmd-unitary-rep}`). -/
noncomputable def toLinearIsometryEquiv (π : UnitaryGroupRep G H) (g : G) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv :=
    { toLinearMap := (π.toLinearIsometry g).toLinearMap
      invFun := π.apply g⁻¹
      left_inv := π.apply_inv_apply g
      right_inv := π.apply_apply_inv g }
  norm_map' v := (π.toLinearIsometry g).norm_map v

@[simp] theorem apply_zero (π : UnitaryGroupRep G H) (g : G) : π.apply g 0 = 0 :=
  map_zero (π.toLinearIsometry g)

theorem apply_add (π : UnitaryGroupRep G H) (g : G) (v w : H) :
    π.apply g (v + w) = π.apply g v + π.apply g w := map_add (π.toLinearIsometry g) v w

@[simp] theorem apply_neg (π : UnitaryGroupRep G H) (g : G) (v : H) :
    π.apply g (-v) = -π.apply g v := map_neg (π.toLinearIsometry g) v

theorem apply_smul (π : UnitaryGroupRep G H) (g : G) (c : ℂ) (v : H) :
    π.apply g (c • v) = c • π.apply g v := map_smul (π.toLinearIsometry g) c v

@[simp] theorem norm_apply (π : UnitaryGroupRep G H) (g : G) (v : H) : ‖π.apply g v‖ = ‖v‖ :=
  (π.toLinearIsometry g).norm_map v

@[simp] theorem inner_apply_apply (π : UnitaryGroupRep G H) (g : G) (v w : H) :
    @inner ℂ H _ (π.apply g v) (π.apply g w) = @inner ℂ H _ v w :=
  (π.toLinearIsometry g).inner_map_map v w

theorem inner_apply_left (π : UnitaryGroupRep G H) (g : G) (v w : H) :
    @inner ℂ H _ (π.apply g v) w = @inner ℂ H _ v (π.apply g⁻¹ w) := by
  calc
    @inner ℂ H _ (π.apply g v) w
      = @inner ℂ H _ (π.apply g⁻¹ (π.apply g v)) (π.apply g⁻¹ w) :=
        ((π.toLinearIsometry g⁻¹).inner_map_map (π.apply g v) w).symm
    _ = @inner ℂ H _ v (π.apply g⁻¹ w) := by rw [π.apply_inv_apply]

/-- Underlying algebraic `Representation ℂ G H` (`\label{prop:tmd-smooth-bridge}`). -/
def toRepresentation (π : UnitaryGroupRep G H) : Representation ℂ G H where
  toFun g := (π.toLinearIsometry g).toLinearMap
  map_one' := LinearMap.ext π.apply_one
  map_mul' g h := LinearMap.ext (π.apply_mul g h)

@[simp] theorem toRepresentation_apply (π : UnitaryGroupRep G H) (g : G) (v : H) :
    π.toRepresentation g v = π.apply g v := rfl

end UnitaryGroupRep

section UnitaryCalculus

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sesquilinear Hilbert matrix coefficient `Φ_{v,w}(g) = ⟪π(g) v, w⟫_ℂ`
(`\label{def:tmd-unitary-rep}`). -/
def hilbertMatrixCoeff (π : UnitaryGroupRep G H) (v w : H) (g : G) : ℂ :=
  @inner ℂ H _ (π.apply g v) w

theorem hilbertMatrixCoeff_apply (π : UnitaryGroupRep G H) (v w : H) (g : G) :
    hilbertMatrixCoeff π v w g = @inner ℂ H _ (π.apply g v) w := rfl

@[simp] theorem hilbertMatrixCoeff_one (π : UnitaryGroupRep G H) (v w : H) :
    hilbertMatrixCoeff π v w 1 = @inner ℂ H _ v w := by rw [hilbertMatrixCoeff_apply, π.apply_one]

theorem hilbertMatrixCoeff_self_one (π : UnitaryGroupRep G H) (v : H) :
    hilbertMatrixCoeff π v v 1 = (‖v‖ : ℂ) ^ 2 := by
  rw [hilbertMatrixCoeff_one, inner_self_eq_norm_sq_to_K]
  rfl

@[simp] theorem hilbertMatrixCoeff_zero_left (π : UnitaryGroupRep G H) (w : H) (g : G) :
    hilbertMatrixCoeff π 0 w g = 0 := by
  rw [hilbertMatrixCoeff_apply, π.apply_zero, inner_zero_left]

@[simp] theorem hilbertMatrixCoeff_zero_right (π : UnitaryGroupRep G H) (v : H) (g : G) :
    hilbertMatrixCoeff π v 0 g = 0 := by rw [hilbertMatrixCoeff_apply, inner_zero_right]

theorem hilbertMatrixCoeff_add_left (π : UnitaryGroupRep G H) (v₁ v₂ w : H) (g : G) :
    hilbertMatrixCoeff π (v₁ + v₂) w g =
      hilbertMatrixCoeff π v₁ w g + hilbertMatrixCoeff π v₂ w g := by
  rw [hilbertMatrixCoeff_apply, π.apply_add, inner_add_left]
  rfl

theorem hilbertMatrixCoeff_add_right (π : UnitaryGroupRep G H) (v w₁ w₂ : H) (g : G) :
    hilbertMatrixCoeff π v (w₁ + w₂) g =
      hilbertMatrixCoeff π v w₁ g + hilbertMatrixCoeff π v w₂ g := by
  rw [hilbertMatrixCoeff_apply, inner_add_right]
  rfl

@[simp] theorem hilbertMatrixCoeff_neg_left (π : UnitaryGroupRep G H) (v w : H) (g : G) :
    hilbertMatrixCoeff π (-v) w g = -hilbertMatrixCoeff π v w g := by
  rw [hilbertMatrixCoeff_apply, π.apply_neg, inner_neg_left]
  rfl

@[simp] theorem hilbertMatrixCoeff_neg_right (π : UnitaryGroupRep G H) (v w : H) (g : G) :
    hilbertMatrixCoeff π v (-w) g = -hilbertMatrixCoeff π v w g := by
  rw [hilbertMatrixCoeff_apply, inner_neg_right]
  rfl

theorem hilbertMatrixCoeff_smul_left (π : UnitaryGroupRep G H) (c : ℂ) (v w : H) (g : G) :
    hilbertMatrixCoeff π (c • v) w g = starRingEnd ℂ c * hilbertMatrixCoeff π v w g := by
  rw [hilbertMatrixCoeff_apply, π.apply_smul, inner_smul_left]
  rfl

theorem hilbertMatrixCoeff_smul_right (π : UnitaryGroupRep G H) (c : ℂ) (v w : H) (g : G) :
    hilbertMatrixCoeff π v (c • w) g = c * hilbertMatrixCoeff π v w g := by
  rw [hilbertMatrixCoeff_apply, inner_smul_right]
  rfl

theorem hilbertMatrixCoeff_inv (π : UnitaryGroupRep G H) (v w : H) (g : G) :
    hilbertMatrixCoeff π v w g⁻¹ = starRingEnd ℂ (hilbertMatrixCoeff π w v g) := by
  rw [hilbertMatrixCoeff_apply, hilbertMatrixCoeff_apply, π.inner_apply_left, inv_inv,
    inner_conj_symm]

theorem hilbertMatrixCoeff_apply_left (π : UnitaryGroupRep G H) (h₁ : G) (v w : H) (g : G) :
    hilbertMatrixCoeff π (π.apply h₁ v) w g = hilbertMatrixCoeff π v w (g * h₁) := by
  rw [hilbertMatrixCoeff_apply, hilbertMatrixCoeff_apply, π.apply_mul]

theorem hilbertMatrixCoeff_apply_right (π : UnitaryGroupRep G H) (h₂ : G) (v w : H) (g : G) :
    hilbertMatrixCoeff π v (π.apply h₂ w) g = hilbertMatrixCoeff π v w (h₂⁻¹ * g) := by
  calc
    hilbertMatrixCoeff π v (π.apply h₂ w) g
      = @inner ℂ H _ (π.apply h₂⁻¹ (π.apply g v)) (π.apply h₂⁻¹ (π.apply h₂ w)) :=
        ((π.toLinearIsometry h₂⁻¹).inner_map_map (π.apply g v) (π.apply h₂ w)).symm
    _ = @inner ℂ H _ (π.apply (h₂⁻¹ * g) v) w := by rw [← π.apply_mul, π.apply_inv_apply]
    _ = hilbertMatrixCoeff π v w (h₂⁻¹ * g) := rfl

theorem hilbertMatrixCoeff_apply_left_right (π : UnitaryGroupRep G H) (h₁ h₂ : G)
    (v w : H) (g : G) :
    hilbertMatrixCoeff π (π.apply h₁ v) (π.apply h₂ w) g =
      hilbertMatrixCoeff π v w (h₂⁻¹ * g * h₁) := by
  rw [hilbertMatrixCoeff_apply_right, hilbertMatrixCoeff_apply_left]

theorem norm_hilbertMatrixCoeff_le (π : UnitaryGroupRep G H) (v w : H) (g : G) :
    ‖hilbertMatrixCoeff π v w g‖ ≤ ‖v‖ * ‖w‖ := by
  calc
    ‖hilbertMatrixCoeff π v w g‖ ≤ ‖π.apply g v‖ * ‖w‖ := norm_inner_le_norm (π.apply g v) w
    _ = ‖v‖ * ‖w‖ := by rw [π.norm_apply]

/-- Algebraic Riesz linear functional `v ↦ ⟪w, v⟫_ℂ` (`\label{prop:tmd-smooth-bridge}`). -/
noncomputable def rieszDualFunctional (w : H) : Module.Dual ℂ H := (innerSL ℂ w).toLinearMap

@[simp] theorem rieszDualFunctional_apply (w v : H) :
    rieszDualFunctional w v = @inner ℂ H _ w v := rfl

theorem rieszDualFunctional_toRepresentation_eq_conj (π : UnitaryGroupRep G H)
    (v w : H) (g : G) :
    rieszDualFunctional w (π.toRepresentation g v) =
      starRingEnd ℂ (hilbertMatrixCoeff π v w g) := by
  rw [rieszDualFunctional_apply, π.toRepresentation_apply, hilbertMatrixCoeff_apply,
    inner_conj_symm]

theorem smoothMatrixCoeff_eq_conj_hilbertMatrixCoeff [TopologicalSpace G]
    (π : UnitaryGroupRep G H) (v w : H) (φ : π.toRepresentation.dual.smoothSubmodule)
    (hφ : (φ : Module.Dual ℂ H) = rieszDualFunctional w) (g : G) :
    Representation.smoothMatrixCoeff π.toRepresentation v φ g =
      starRingEnd ℂ (hilbertMatrixCoeff π v w g) := by
  rw [Representation.smoothMatrixCoeff_apply, hφ, rieszDualFunctional_toRepresentation_eq_conj]

theorem norm_smoothMatrixCoeff_eq_norm_hilbertMatrixCoeff [TopologicalSpace G]
    (π : UnitaryGroupRep G H) (v w : H) (φ : π.toRepresentation.dual.smoothSubmodule)
    (hφ : (φ : Module.Dual ℂ H) = rieszDualFunctional w) (g : G) :
    ‖Representation.smoothMatrixCoeff π.toRepresentation v φ g‖ =
      ‖hilbertMatrixCoeff π v w g‖ := by
  rw [smoothMatrixCoeff_eq_conj_hilbertMatrixCoeff π v w φ hφ g, RCLike.norm_conj]

end UnitaryCalculus

/-! ### 2. Harish-Chandra tempered matrix-coefficient decay and seminorm bounds -/

section PureFunctionBounds

variable {G : Type*}

/-- Harish-Chandra tempered decay bound `‖f g‖ ≤ C * Ξ g * (1 + σ g) ^ d`
(`\label{def:tmd-tempered-predicates}`). -/
def HasTemperedMatrixBound (Ξ σ : G → ℝ) (d : ℕ) (C : ℝ) (f : G → ℂ) : Prop :=
  0 ≤ C ∧ ∀ g : G, ‖f g‖ ≤ C * Ξ g * (1 + σ g) ^ d

@[simp] theorem hasTemperedMatrixBound_iff (Ξ σ : G → ℝ) (d : ℕ) (C : ℝ) (f : G → ℂ) :
    HasTemperedMatrixBound Ξ σ d C f ↔
      0 ≤ C ∧ ∀ g : G, ‖f g‖ ≤ C * Ξ g * (1 + σ g) ^ d := Iff.rfl

theorem hasTemperedMatrixBound_zero (Ξ σ : G → ℝ) (d : ℕ) :
    HasTemperedMatrixBound Ξ σ d 0 (0 : G → ℂ) := ⟨le_rfl, fun _ ↦ by simp⟩

theorem HasTemperedMatrixBound.of_norm_le {Ξ σ : G → ℝ} {d : ℕ} {C : ℝ} {f₁ f₂ : G → ℂ}
    (hf₂ : HasTemperedMatrixBound Ξ σ d C f₂) (hle : ∀ g : G, ‖f₁ g‖ ≤ ‖f₂ g‖) :
    HasTemperedMatrixBound Ξ σ d C f₁ := ⟨hf₂.1, fun g ↦ (hle g).trans (hf₂.2 g)⟩

theorem HasTemperedMatrixBound.mono_const {Ξ σ : G → ℝ} {d : ℕ} {C C' : ℝ} {f : G → ℂ}
    (hf : HasTemperedMatrixBound Ξ σ d C f) (hCC' : C ≤ C')
    (hΞ : ∀ g : G, 0 ≤ Ξ g) (hσ : ∀ g : G, 0 ≤ σ g) :
    HasTemperedMatrixBound Ξ σ d C' f :=
  ⟨hf.1.trans hCC', fun g ↦ (hf.2 g).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' (hΞ g))
      (pow_nonneg (by linarith [hσ g]) d)⟩

theorem HasTemperedMatrixBound.mono_deg {Ξ σ : G → ℝ} {d d' : ℕ} {C : ℝ} {f : G → ℂ}
    (hf : HasTemperedMatrixBound Ξ σ d C f) (hdd' : d ≤ d')
    (hΞ : ∀ g : G, 0 ≤ Ξ g) (hσ : ∀ g : G, 0 ≤ σ g) :
    HasTemperedMatrixBound Ξ σ d' C f :=
  ⟨hf.1, fun g ↦ (hf.2 g).trans <|
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hσ g]) hdd')
      (mul_nonneg hf.1 (hΞ g))⟩

theorem HasTemperedMatrixBound.mono_scale {Ξ Ξ' σ : G → ℝ} {d : ℕ} {C : ℝ} {f : G → ℂ}
    (hf : HasTemperedMatrixBound Ξ σ d C f) (hΞ : ∀ g : G, Ξ g ≤ Ξ' g)
    (hσ : ∀ g : G, 0 ≤ σ g) :
    HasTemperedMatrixBound Ξ' σ d C f :=
  ⟨hf.1, fun g ↦ (hf.2 g).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΞ g) hf.1)
      (pow_nonneg (by linarith [hσ g]) d)⟩

theorem hasTemperedMatrixBound_of_finite_support {Ξ σ : G → ℝ}
    (hΞ : ∀ g : G, 0 < Ξ g) (hσ : ∀ g : G, 0 ≤ σ g)
    (F : Finset G) (f : G → ℂ) (hsupp : ∀ g : G, g ∉ F → f g = 0) (d : ℕ) :
    HasTemperedMatrixBound Ξ σ d (∑ x ∈ F, ‖f x‖ / Ξ x) f := by
  have hC : 0 ≤ ∑ x ∈ F, ‖f x‖ / Ξ x :=
    Finset.sum_nonneg fun x _ ↦ div_nonneg (norm_nonneg _) (hΞ x).le
  refine ⟨hC, fun g ↦ ?_⟩
  have hone : 1 ≤ (1 + σ g) ^ d := one_le_pow₀ (by linarith [hσ g])
  by_cases hg : g ∈ F
  · have hle_sum : ‖f g‖ / Ξ g ≤ ∑ x ∈ F, ‖f x‖ / Ξ x :=
      Finset.single_le_sum (fun x _ ↦ div_nonneg (norm_nonneg _) (hΞ x).le) hg
    have hmul : ‖f g‖ ≤ (∑ x ∈ F, ‖f x‖ / Ξ x) * Ξ g := by
      calc
        ‖f g‖ = (‖f g‖ / Ξ g) * Ξ g := (div_mul_cancel₀ _ (hΞ g).ne').symm
        _ ≤ (∑ x ∈ F, ‖f x‖ / Ξ x) * Ξ g := mul_le_mul_of_nonneg_right hle_sum (hΞ g).le
    calc
      ‖f g‖ ≤ (∑ x ∈ F, ‖f x‖ / Ξ x) * Ξ g * 1 := by
        rw [mul_one]
        exact hmul
      _ ≤ (∑ x ∈ F, ‖f x‖ / Ξ x) * Ξ g * (1 + σ g) ^ d :=
        mul_le_mul_of_nonneg_left hone (mul_nonneg hC (hΞ g).le)
  · rw [hsupp g hg, norm_zero]
    exact mul_nonneg (mul_nonneg hC (hΞ g).le) (zero_le_one.trans hone)

theorem HasTemperedMatrixBound.conj {Ξ σ : G → ℝ} {d : ℕ} {C : ℝ} {f : G → ℂ}
    (hf : HasTemperedMatrixBound Ξ σ d C f) :
    HasTemperedMatrixBound Ξ σ d C (fun g ↦ starRingEnd ℂ (f g)) := by
  refine ⟨hf.1, fun g ↦ ?_⟩
  rw [RCLike.norm_conj]
  exact hf.2 g

theorem HasTemperedMatrixBound.smul {Ξ σ : G → ℝ} {d : ℕ} {C : ℝ} {f : G → ℂ}
    (c : ℂ) (hf : HasTemperedMatrixBound Ξ σ d C f) :
    HasTemperedMatrixBound Ξ σ d (‖c‖ * C) (c • f) := by
  refine ⟨mul_nonneg (norm_nonneg c) hf.1, fun g ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul]
  calc
    ‖c‖ * ‖f g‖ ≤ ‖c‖ * (C * Ξ g * (1 + σ g) ^ d) :=
      mul_le_mul_of_nonneg_left (hf.2 g) (norm_nonneg c)
    _ = ‖c‖ * C * Ξ g * (1 + σ g) ^ d := by ring

theorem HasTemperedMatrixBound.add {Ξ σ : G → ℝ} {d₁ d₂ : ℕ} {C₁ C₂ : ℝ} {f₁ f₂ : G → ℂ}
    (hf₁ : HasTemperedMatrixBound Ξ σ d₁ C₁ f₁) (hf₂ : HasTemperedMatrixBound Ξ σ d₂ C₂ f₂)
    (hΞ : ∀ g : G, 0 ≤ Ξ g) (hσ : ∀ g : G, 0 ≤ σ g) :
    HasTemperedMatrixBound Ξ σ (max d₁ d₂) (C₁ + C₂) (f₁ + f₂) := by
  have h₁ := hf₁.mono_deg (le_max_left d₁ d₂) hΞ hσ
  have h₂ := hf₂.mono_deg (le_max_right d₁ d₂) hΞ hσ
  refine ⟨add_nonneg h₁.1 h₂.1, fun g ↦ ?_⟩
  calc
    ‖(f₁ + f₂) g‖ ≤ ‖f₁ g‖ + ‖f₂ g‖ := norm_add_le (f₁ g) (f₂ g)
    _ ≤ C₁ * Ξ g * (1 + σ g) ^ max d₁ d₂ + C₂ * Ξ g * (1 + σ g) ^ max d₁ d₂ :=
      add_le_add (h₁.2 g) (h₂.2 g)
    _ = (C₁ + C₂) * Ξ g * (1 + σ g) ^ max d₁ d₂ := by ring

theorem HasTemperedMatrixBound.finset_sum {ι : Type*} {Ξ σ : G → ℝ}
    (s : Finset ι) (d : ι → ℕ) (C : ι → ℝ) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, HasTemperedMatrixBound Ξ σ (d i) (C i) (f i))
    (hΞ : ∀ g : G, 0 ≤ Ξ g) (hσ : ∀ g : G, 0 ≤ σ g) :
    HasTemperedMatrixBound Ξ σ (s.sup d) (∑ i ∈ s, C i) (fun g ↦ ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasTemperedMatrixBound_zero Ξ σ 0
  | @insert a s ha ih =>
    have ha_b := (hf a (Finset.mem_insert_self a s)).mono_deg
      (Finset.le_sup (Finset.mem_insert_self a s)) hΞ hσ
    have hs_b := (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).mono_deg
      (Finset.sup_mono (Finset.subset_insert a s)) hΞ hσ
    have hsum := ha_b.add hs_b hΞ hσ
    rw [max_self, ← Finset.sum_insert ha] at hsum
    refine hsum.of_norm_le fun g ↦ ?_
    rw [Finset.sum_insert ha, Pi.add_apply]

theorem HasTemperedMatrixBound.mul_same {Ξ₁ Ξ₂ σ : G → ℝ} {d₁ d₂ : ℕ} {C₁ C₂ : ℝ} {f₁ f₂ : G → ℂ}
    (hf₁ : HasTemperedMatrixBound Ξ₁ σ d₁ C₁ f₁) (hf₂ : HasTemperedMatrixBound Ξ₂ σ d₂ C₂ f₂) :
    HasTemperedMatrixBound (fun g ↦ Ξ₁ g * Ξ₂ g) σ (d₁ + d₂) (C₁ * C₂)
      (fun g ↦ f₁ g * f₂ g) := by
  refine ⟨mul_nonneg hf₁.1 hf₂.1, fun g ↦ ?_⟩
  rw [norm_mul]
  calc
    ‖f₁ g‖ * ‖f₂ g‖
      ≤ (C₁ * Ξ₁ g * (1 + σ g) ^ d₁) * (C₂ * Ξ₂ g * (1 + σ g) ^ d₂) :=
        mul_le_mul (hf₁.2 g) (hf₂.2 g) (norm_nonneg _) ((norm_nonneg _).trans (hf₁.2 g))
    _ = C₁ * C₂ * (Ξ₁ g * Ξ₂ g) * (1 + σ g) ^ (d₁ + d₂) := by
        rw [pow_add]
        ring

end PureFunctionBounds

section TemperedPredicates

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `G`-invariance of a subset `S ⊆ H` under `π` (`\label{def:tmd-tempered-predicates}`). -/
def IsGInvariantSet (π : UnitaryGroupRep G H) (S : Set H) : Prop :=
  ∀ g : G, ∀ v ∈ S, π.apply g v ∈ S

theorem isGInvariantSet_univ (π : UnitaryGroupRep G H) : IsGInvariantSet π Set.univ :=
  fun _ _ _ ↦ Set.mem_univ _

theorem hasTemperedMatrixBound_smoothMatrixCoeff_iff [TopologicalSpace G]
    (Ξ σ : G → ℝ) (d : ℕ) (C : ℝ) (π : UnitaryGroupRep G H) (v w : H)
    (φ : π.toRepresentation.dual.smoothSubmodule)
    (hφ : (φ : Module.Dual ℂ H) = rieszDualFunctional w) :
    HasTemperedMatrixBound Ξ σ d C (Representation.smoothMatrixCoeff π.toRepresentation v φ) ↔
      HasTemperedMatrixBound Ξ σ d C (hilbertMatrixCoeff π v w) := by
  simp only [hasTemperedMatrixBound_iff,
    norm_smoothMatrixCoeff_eq_norm_hilbertMatrixCoeff π v w φ hφ]

/-- Harish-Chandra `(Ξ, σ)`-temperedness of `π` relative to a dense `G`-invariant set `S ⊆ H`
(`\label{def:tmd-tempered-predicates}`). -/
def IsTemperedUnitaryRep (Ξ σ : G → ℝ) (π : UnitaryGroupRep G H) (S : Set H) : Prop :=
  Dense S ∧ IsGInvariantSet π S ∧
    ∀ v ∈ S, ∀ w ∈ S, ∃ d : ℕ, ∃ C : ℝ,
      HasTemperedMatrixBound Ξ σ d C (hilbertMatrixCoeff π v w)

/-- Quantitative seminorm-controlled tempered decay on `S ⊆ H`, following Liu (2016, §2.1)
(`\label{def:tmd-tempered-predicates}`). -/
def TemperedSeminormBound (Ξ σ : G → ℝ) (π : UnitaryGroupRep G H)
    (S : Set H) (p : H → ℝ) (d : ℕ) : Prop :=
  (∀ v ∈ S, 0 ≤ p v) ∧
    ∀ v ∈ S, ∀ w ∈ S, ∀ g : G,
      ‖hilbertMatrixCoeff π v w g‖ ≤ p v * p w * Ξ g * (1 + σ g) ^ d

theorem TemperedSeminormBound.mono_deg {Ξ σ : G → ℝ} {π : UnitaryGroupRep G H}
    {S : Set H} {p : H → ℝ} {d d' : ℕ} (hp : TemperedSeminormBound Ξ σ π S p d)
    (hdd' : d ≤ d') (hΞ : ∀ g : G, 0 ≤ Ξ g) (hσ : ∀ g : G, 0 ≤ σ g) :
    TemperedSeminormBound Ξ σ π S p d' :=
  ⟨hp.1, fun v hv w hw g ↦ (hp.2 v hv w hw g).trans <|
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hσ g]) hdd')
      (mul_nonneg (mul_nonneg (hp.1 v hv) (hp.1 w hw)) (hΞ g))⟩

theorem TemperedSeminormBound.hasTemperedMatrixBound {Ξ σ : G → ℝ} {π : UnitaryGroupRep G H}
    {S : Set H} {p : H → ℝ} {d : ℕ} (hp : TemperedSeminormBound Ξ σ π S p d)
    {v w : H} (hv : v ∈ S) (hw : w ∈ S) :
    HasTemperedMatrixBound Ξ σ d (p v * p w) (hilbertMatrixCoeff π v w) :=
  ⟨mul_nonneg (hp.1 v hv) (hp.1 w hw), hp.2 v hv w hw⟩

theorem TemperedSeminormBound.isTemperedUnitaryRep {Ξ σ : G → ℝ} {π : UnitaryGroupRep G H}
    {S : Set H} {p : H → ℝ} {d : ℕ} (hp : TemperedSeminormBound Ξ σ π S p d)
    (hdense : Dense S) (hinv : IsGInvariantSet π S) :
    IsTemperedUnitaryRep Ξ σ π S :=
  ⟨hdense, hinv, fun v hv w hw ↦ ⟨d, p v * p w, hp.hasTemperedMatrixBound hv hw⟩⟩

theorem TemperedSeminormBound.uniform_on_bounded {Ξ σ : G → ℝ} {π : UnitaryGroupRep G H}
    {S : Set H} {p : H → ℝ} {d : ℕ} (hp : TemperedSeminormBound Ξ σ π S p d)
    (hΞ : ∀ g : G, 0 ≤ Ξ g) (hσ : ∀ g : G, 0 ≤ σ g)
    {M : ℝ} (hM : 0 ≤ M) {v w : H} (hv : v ∈ S) (hw : w ∈ S)
    (hpv : p v ≤ M) (hpw : p w ≤ M) :
    HasTemperedMatrixBound Ξ σ d (M * M) (hilbertMatrixCoeff π v w) :=
  (hp.hasTemperedMatrixBound hv hw).mono_const (mul_le_mul hpv hpw (hp.1 w hw) hM) hΞ hσ

theorem temperedSeminormBound_of_one_le_scale {Ξ σ : G → ℝ} (π : UnitaryGroupRep G H)
    (hΞ : ∀ g : G, 1 ≤ Ξ g) :
    TemperedSeminormBound Ξ σ π Set.univ (fun v ↦ ‖v‖) 0 := by
  refine ⟨fun v _ ↦ norm_nonneg v, fun v _ w _ g ↦ ?_⟩
  rw [pow_zero, mul_one]
  calc
    ‖hilbertMatrixCoeff π v w g‖ ≤ (‖v‖ * ‖w‖) * 1 := by
      rw [mul_one]
      exact norm_hilbertMatrixCoeff_le π v w g
    _ ≤ ‖v‖ * ‖w‖ * Ξ g :=
      mul_le_mul_of_nonneg_left (hΞ g) (mul_nonneg (norm_nonneg v) (norm_nonneg w))

end TemperedPredicates

/-! ### 3. Functorial permanence of temperedness -/

section ContragredientPermanence

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem HasTemperedMatrixBound.comp_inv {Ξ σ : G → ℝ} {d : ℕ} {C : ℝ} {f : G → ℂ}
    (hf : HasTemperedMatrixBound Ξ σ d C f)
    (hΞ : ∀ g : G, Ξ g⁻¹ = Ξ g) (hσ : ∀ g : G, σ g⁻¹ = σ g) :
    HasTemperedMatrixBound Ξ σ d C (fun g ↦ f g⁻¹) := by
  refine ⟨hf.1, fun g ↦ ?_⟩
  have h := hf.2 g⁻¹
  rwa [hΞ g, hσ g] at h

theorem hasTemperedMatrixBound_hilbertMatrixCoeff_inv {Ξ σ : G → ℝ} {d : ℕ} {C : ℝ}
    {π : UnitaryGroupRep G H} {v w : H}
    (hf : HasTemperedMatrixBound Ξ σ d C (hilbertMatrixCoeff π v w))
    (hΞ : ∀ g : G, Ξ g⁻¹ = Ξ g) (hσ : ∀ g : G, σ g⁻¹ = σ g) :
    HasTemperedMatrixBound Ξ σ d C (hilbertMatrixCoeff π w v) := by
  refine (hf.comp_inv hΞ hσ).conj.of_norm_le fun g ↦ ?_
  rw [hilbertMatrixCoeff_inv, RingHomCompTriple.comp_apply, RingHom.id_apply]

theorem inner_conjLinearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (T : H ≃ₗᵢ⋆[ℂ] H') (v w : H) :
    @inner ℂ H' _ (T v) (T w) = starRingEnd ℂ (@inner ℂ H _ v w) := by
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (T v) (T w),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) v w]
  have hI : (RCLike.I : ℂ) = Complex.I := rfl
  have hconjI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
  have h1 : ‖T v + T w‖ = ‖v + w‖ := by rw [← map_add, T.norm_map]
  have h2 : ‖T v - T w‖ = ‖v - w‖ := by rw [← map_sub, T.norm_map]
  have h3 : ‖T v - (RCLike.I : ℂ) • T w‖ = ‖v + (RCLike.I : ℂ) • w‖ := by
    have heq : T (v + (RCLike.I : ℂ) • w) = T v - (RCLike.I : ℂ) • T w := by
      rw [hI, map_add, map_smulₛₗ, hconjI, neg_smul, sub_eq_add_neg]
    rw [← heq, T.norm_map]
  have h4 : ‖T v + (RCLike.I : ℂ) • T w‖ = ‖v - (RCLike.I : ℂ) • w‖ := by
    have heq : T (v - (RCLike.I : ℂ) • w) = T v + (RCLike.I : ℂ) • T w := by
      rw [hI, map_sub, map_smulₛₗ, hconjI, neg_smul, sub_neg_eq_add]
    rw [← heq, T.norm_map]
  rw [h1, h2, h3, h4, hI]
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, Complex.conj_ofReal,
    hconjI, RCLike.ofReal_eq_complex_ofReal]
  ring

/-- Contragredient unitary representation realized via `J : H ≃ₗᵢ⋆[ℂ] H`
(`\label{thm:tmd-permanence-linear-contragredient}`). -/
noncomputable def UnitaryGroupRep.contragredientOfConj (π : UnitaryGroupRep G H)
    (J : H ≃ₗᵢ⋆[ℂ] H) : UnitaryGroupRep G H where
  toLinearIsometry g :=
    LinearMap.isometryOfInner
      { toFun := fun v ↦ J.symm (π.apply g (J v))
        map_add' := fun v w ↦ by rw [map_add, π.apply_add, map_add]
        map_smul' := fun c v ↦ by
          rw [map_smulₛₗ, π.apply_smul, map_smulₛₗ, RingHomCompTriple.comp_apply,
            RingHom.id_apply] }
      (fun v w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_conjLinearIsometryEquiv,
          π.inner_apply_apply, RingHomCompTriple.comp_apply, RingHom.id_apply])
  map_one' := LinearIsometry.ext fun v ↦ by
    change J.symm (π.apply 1 (J v)) = v
    rw [π.apply_one, J.symm_apply_apply]
  map_mul' g h := LinearIsometry.ext fun v ↦ by
    change J.symm (π.apply (g * h) (J v)) = J.symm (π.apply g (J (J.symm (π.apply h (J v)))))
    rw [J.apply_symm_apply, π.apply_mul]

@[simp] theorem UnitaryGroupRep.contragredientOfConj_apply (π : UnitaryGroupRep G H)
    (J : H ≃ₗᵢ⋆[ℂ] H) (g : G) (v : H) :
    (π.contragredientOfConj J).apply g v = J.symm (π.apply g (J v)) := rfl

theorem hilbertMatrixCoeff_contragredientOfConj (π : UnitaryGroupRep G H)
    (J : H ≃ₗᵢ⋆[ℂ] H) (v w : H) (g : G) :
    hilbertMatrixCoeff (π.contragredientOfConj J) (J.symm v) (J.symm w) g =
      starRingEnd ℂ (hilbertMatrixCoeff π v w g) := by
  rw [hilbertMatrixCoeff_apply, UnitaryGroupRep.contragredientOfConj_apply,
    J.apply_symm_apply, inner_conjLinearIsometryEquiv J.symm, hilbertMatrixCoeff_apply]

theorem IsTemperedUnitaryRep.contragredientOfConj {Ξ σ : G → ℝ} {π : UnitaryGroupRep G H}
    {S : Set H} (h : IsTemperedUnitaryRep Ξ σ π S) (J : H ≃ₗᵢ⋆[ℂ] H) :
    IsTemperedUnitaryRep Ξ σ (π.contragredientOfConj J) (J.symm '' S) := by
  refine ⟨J.symm.surjective.denseRange.dense_image J.symm.continuous h.1, ?_, ?_⟩
  · rintro g _ ⟨v, hv, rfl⟩
    refine ⟨π.apply g v, h.2.1 g v hv, ?_⟩
    rw [UnitaryGroupRep.contragredientOfConj_apply, J.apply_symm_apply]
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨d, C, hbound⟩ := h.2.2 v hv w hw
    refine ⟨d, C, hbound.conj.of_norm_le fun g ↦ ?_⟩
    rw [hilbertMatrixCoeff_contragredientOfConj]

theorem TemperedSeminormBound.contragredientOfConj {Ξ σ : G → ℝ} {π : UnitaryGroupRep G H}
    {S : Set H} {p : H → ℝ} {d : ℕ} (hp : TemperedSeminormBound Ξ σ π S p d)
    (J : H ≃ₗᵢ⋆[ℂ] H) :
    TemperedSeminormBound Ξ σ (π.contragredientOfConj J)
      (J.symm '' S) (fun u ↦ p (J u)) d := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [J.apply_symm_apply]
    exact hp.1 v hv
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ g
    dsimp only
    rw [hilbertMatrixCoeff_contragredientOfConj, RCLike.norm_conj, J.apply_symm_apply,
      J.apply_symm_apply]
    exact hp.2 v hv w hw g

end ContragredientPermanence

section DirectSumPermanence

variable {G H₁ H₂ : Type*} [Group G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Orthogonal Hilbert direct sum `π₁ ⊕ π₂` on `WithLp 2 (H₁ × H₂)`
(`\label{thm:tmd-permanence-direct-sum}`). -/
noncomputable def UnitaryGroupRep.directSum
    (π₁ : UnitaryGroupRep G H₁) (π₂ : UnitaryGroupRep G H₂) :
    UnitaryGroupRep G (WithLp 2 (H₁ × H₂)) where
  toLinearIsometry g :=
    LinearMap.isometryOfInner
      { toFun := fun x ↦ WithLp.toLp 2 (π₁.apply g (WithLp.ofLp x).1, π₂.apply g (WithLp.ofLp x).2)
        map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| Prod.ext
          (π₁.apply_add g (WithLp.ofLp x).1 (WithLp.ofLp y).1)
          (π₂.apply_add g (WithLp.ofLp x).2 (WithLp.ofLp y).2)
        map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| Prod.ext
          (π₁.apply_smul g c (WithLp.ofLp x).1)
          (π₂.apply_smul g c (WithLp.ofLp x).2) }
      (fun x y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply,
          π₁.inner_apply_apply, π₂.inner_apply_apply])
  map_one' := LinearIsometry.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
    (π₁.apply_one (WithLp.ofLp x).1) (π₂.apply_one (WithLp.ofLp x).2)
  map_mul' g h := LinearIsometry.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
    (π₁.apply_mul g h (WithLp.ofLp x).1) (π₂.apply_mul g h (WithLp.ofLp x).2)

theorem hilbertMatrixCoeff_directSum
    (π₁ : UnitaryGroupRep G H₁) (π₂ : UnitaryGroupRep G H₂)
    (x y : WithLp 2 (H₁ × H₂)) (g : G) :
    hilbertMatrixCoeff (π₁.directSum π₂) x y g =
      hilbertMatrixCoeff π₁ (WithLp.ofLp x).1 (WithLp.ofLp y).1 g +
        hilbertMatrixCoeff π₂ (WithLp.ofLp x).2 (WithLp.ofLp y).2 g := rfl

theorem IsTemperedUnitaryRep.directSum {Ξ σ : G → ℝ}
    {π₁ : UnitaryGroupRep G H₁} {π₂ : UnitaryGroupRep G H₂} {S₁ : Set H₁} {S₂ : Set H₂}
    (h₁ : IsTemperedUnitaryRep Ξ σ π₁ S₁) (h₂ : IsTemperedUnitaryRep Ξ σ π₂ S₂)
    (hΞ : ∀ g : G, 0 ≤ Ξ g) (hσ : ∀ g : G, 0 ≤ σ g) :
    IsTemperedUnitaryRep Ξ σ (π₁.directSum π₂)
      {x : WithLp 2 (H₁ × H₂) | (WithLp.ofLp x).1 ∈ S₁ ∧ (WithLp.ofLp x).2 ∈ S₂} := by
  have heq : {x : WithLp 2 (H₁ × H₂) | (WithLp.ofLp x).1 ∈ S₁ ∧ (WithLp.ofLp x).2 ∈ S₂} =
      (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm '' (S₁ ×ˢ S₂) := by
    ext x
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨_, hp, hxp⟩ ↦ hxp ▸ hp⟩
  refine ⟨?_, fun g x hx ↦ ⟨h₁.2.1 g _ hx.1, h₂.2.1 g _ hx.2⟩, ?_⟩
  · rw [heq]
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.surjective.denseRange.dense_image
      (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.continuous (h₁.1.prod h₂.1)
  · intro x hx y hy
    obtain ⟨d₁, C₁, hb₁⟩ := h₁.2.2 _ hx.1 _ hy.1
    obtain ⟨d₂, C₂, hb₂⟩ := h₂.2.2 _ hx.2 _ hy.2
    refine ⟨max d₁ d₂, C₁ + C₂, (hb₁.add hb₂ hΞ hσ).of_norm_le fun g ↦ ?_⟩
    rw [hilbertMatrixCoeff_directSum, Pi.add_apply]

theorem TemperedSeminormBound.directSum {Ξ σ : G → ℝ}
    {π₁ : UnitaryGroupRep G H₁} {π₂ : UnitaryGroupRep G H₂}
    {S₁ : Set H₁} {S₂ : Set H₂} {p₁ : H₁ → ℝ} {p₂ : H₂ → ℝ} {d₁ d₂ : ℕ}
    (hp₁ : TemperedSeminormBound Ξ σ π₁ S₁ p₁ d₁) (hp₂ : TemperedSeminormBound Ξ σ π₂ S₂ p₂ d₂)
    (hΞ : ∀ g : G, 0 ≤ Ξ g) (hσ : ∀ g : G, 0 ≤ σ g) :
    TemperedSeminormBound Ξ σ (π₁.directSum π₂)
      {x : WithLp 2 (H₁ × H₂) | (WithLp.ofLp x).1 ∈ S₁ ∧ (WithLp.ofLp x).2 ∈ S₂}
      (fun x ↦ p₁ (WithLp.ofLp x).1 + p₂ (WithLp.ofLp x).2) (max d₁ d₂) := by
  have hm₁ := hp₁.mono_deg (le_max_left d₁ d₂) hΞ hσ
  have hm₂ := hp₂.mono_deg (le_max_right d₁ d₂) hΞ hσ
  refine ⟨fun x hx ↦ add_nonneg (hm₁.1 _ hx.1) (hm₂.1 _ hx.2), fun x hx y hy g ↦ ?_⟩
  rw [hilbertMatrixCoeff_directSum]
  have hcross : p₁ (WithLp.ofLp x).1 * p₁ (WithLp.ofLp y).1 +
      p₂ (WithLp.ofLp x).2 * p₂ (WithLp.ofLp y).2 ≤
      (p₁ (WithLp.ofLp x).1 + p₂ (WithLp.ofLp x).2) *
        (p₁ (WithLp.ofLp y).1 + p₂ (WithLp.ofLp y).2) := by
    nlinarith [hm₁.1 _ hx.1, hm₁.1 _ hy.1, hm₂.1 _ hx.2, hm₂.1 _ hy.2]
  have htri := (norm_add_le _ _).trans (add_le_add (hm₁.2 _ hx.1 _ hy.1 g) (hm₂.2 _ hx.2 _ hy.2 g))
  refine htri.trans ?_
  calc
    p₁ (WithLp.ofLp x).1 * p₁ (WithLp.ofLp y).1 * Ξ g * (1 + σ g) ^ max d₁ d₂ +
        p₂ (WithLp.ofLp x).2 * p₂ (WithLp.ofLp y).2 * Ξ g * (1 + σ g) ^ max d₁ d₂
      = (p₁ (WithLp.ofLp x).1 * p₁ (WithLp.ofLp y).1 +
          p₂ (WithLp.ofLp x).2 * p₂ (WithLp.ofLp y).2) * Ξ g * (1 + σ g) ^ max d₁ d₂ := by ring
    _ ≤ (p₁ (WithLp.ofLp x).1 + p₂ (WithLp.ofLp x).2) *
          (p₁ (WithLp.ofLp y).1 + p₂ (WithLp.ofLp y).2) * Ξ g * (1 + σ g) ^ max d₁ d₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcross (hΞ g))
          (pow_nonneg (by linarith [hσ g]) _)

end DirectSumPermanence

section OuterTensorFunctions

variable {G₁ G₂ : Type*}

/-- Outer tensor scale `(Ξ₁ ⊗ Ξ₂)(g₁, g₂) = Ξ₁(g₁) * Ξ₂(g₂)`
(`\label{thm:tmd-permanence-outer-tensor}`). -/
def outerScale (Ξ₁ : G₁ → ℝ) (Ξ₂ : G₂ → ℝ) (p : G₁ × G₂) : ℝ := Ξ₁ p.1 * Ξ₂ p.2

@[simp] theorem outerScale_apply (Ξ₁ : G₁ → ℝ) (Ξ₂ : G₂ → ℝ) (g₁ : G₁) (g₂ : G₂) :
    outerScale Ξ₁ Ξ₂ (g₁, g₂) = Ξ₁ g₁ * Ξ₂ g₂ := rfl

theorem outerScale_nonneg {Ξ₁ : G₁ → ℝ} {Ξ₂ : G₂ → ℝ}
    (hΞ₁ : ∀ g₁, 0 ≤ Ξ₁ g₁) (hΞ₂ : ∀ g₂, 0 ≤ Ξ₂ g₂) (p : G₁ × G₂) :
    0 ≤ outerScale Ξ₁ Ξ₂ p := mul_nonneg (hΞ₁ p.1) (hΞ₂ p.2)

/-- Additive log-length `(σ₁ ⊕ σ₂)(g₁, g₂) = σ₁(g₁) + σ₂(g₂)`
(`\label{thm:tmd-permanence-outer-tensor}`). -/
def outerLogLength (σ₁ : G₁ → ℝ) (σ₂ : G₂ → ℝ) (p : G₁ × G₂) : ℝ := σ₁ p.1 + σ₂ p.2

@[simp] theorem outerLogLength_apply (σ₁ : G₁ → ℝ) (σ₂ : G₂ → ℝ) (g₁ : G₁) (g₂ : G₂) :
    outerLogLength σ₁ σ₂ (g₁, g₂) = σ₁ g₁ + σ₂ g₂ := rfl

theorem outerLogLength_nonneg {σ₁ : G₁ → ℝ} {σ₂ : G₂ → ℝ}
    (hσ₁ : ∀ g₁, 0 ≤ σ₁ g₁) (hσ₂ : ∀ g₂, 0 ≤ σ₂ g₂) (p : G₁ × G₂) :
    0 ≤ outerLogLength σ₁ σ₂ p := add_nonneg (hσ₁ p.1) (hσ₂ p.2)

theorem HasTemperedMatrixBound.outerMul
    {Ξ₁ σ₁ : G₁ → ℝ} {Ξ₂ σ₂ : G₂ → ℝ} {d₁ d₂ : ℕ} {C₁ C₂ : ℝ} {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ}
    (hf₁ : HasTemperedMatrixBound Ξ₁ σ₁ d₁ C₁ f₁) (hf₂ : HasTemperedMatrixBound Ξ₂ σ₂ d₂ C₂ f₂)
    (hΞ₁ : ∀ g₁, 0 ≤ Ξ₁ g₁) (hΞ₂ : ∀ g₂, 0 ≤ Ξ₂ g₂)
    (hσ₁ : ∀ g₁, 0 ≤ σ₁ g₁) (hσ₂ : ∀ g₂, 0 ≤ σ₂ g₂) :
    HasTemperedMatrixBound (outerScale Ξ₁ Ξ₂) (outerLogLength σ₁ σ₂) (d₁ + d₂) (C₁ * C₂)
      (fun p ↦ f₁ p.1 * f₂ p.2) := by
  refine ⟨mul_nonneg hf₁.1 hf₂.1, fun p ↦ ?_⟩
  rw [norm_mul, outerScale_apply, outerLogLength_apply]
  have hp₁ : (1 + σ₁ p.1) ^ d₁ ≤ (1 + (σ₁ p.1 + σ₂ p.2)) ^ d₁ :=
    pow_le_pow_left₀ (by linarith [hσ₁ p.1]) (by linarith [hσ₂ p.2]) d₁
  have hp₂ : (1 + σ₂ p.2) ^ d₂ ≤ (1 + (σ₁ p.1 + σ₂ p.2)) ^ d₂ :=
    pow_le_pow_left₀ (by linarith [hσ₂ p.2]) (by linarith [hσ₁ p.1]) d₂
  have hpmul : (1 + σ₁ p.1) ^ d₁ * (1 + σ₂ p.2) ^ d₂ ≤
      (1 + (σ₁ p.1 + σ₂ p.2)) ^ (d₁ + d₂) := by
    rw [pow_add]
    exact mul_le_mul hp₁ hp₂ (pow_nonneg (by linarith [hσ₂ p.2]) d₂)
      (pow_nonneg (by linarith [hσ₁ p.1, hσ₂ p.2]) d₁)
  calc
    ‖f₁ p.1‖ * ‖f₂ p.2‖
      ≤ (C₁ * Ξ₁ p.1 * (1 + σ₁ p.1) ^ d₁) * (C₂ * Ξ₂ p.2 * (1 + σ₂ p.2) ^ d₂) :=
        mul_le_mul (hf₁.2 p.1) (hf₂.2 p.2) (norm_nonneg _) ((norm_nonneg _).trans (hf₁.2 p.1))
    _ = C₁ * C₂ * (Ξ₁ p.1 * Ξ₂ p.2) * ((1 + σ₁ p.1) ^ d₁ * (1 + σ₂ p.2) ^ d₂) := by ring
    _ ≤ C₁ * C₂ * (Ξ₁ p.1 * Ξ₂ p.2) * (1 + (σ₁ p.1 + σ₂ p.2)) ^ (d₁ + d₂) :=
        mul_le_mul_of_nonneg_left hpmul
          (mul_nonneg (mul_nonneg hf₁.1 hf₂.1) (mul_nonneg (hΞ₁ p.1) (hΞ₂ p.2)))

end OuterTensorFunctions

section OuterTensorRep

variable {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Outer tensor product unitary representation `π₁ ⊠ π₂` on `H₁ ⊗[ℂ] H₂` for `G₁ × G₂`
(`\label{thm:tmd-permanence-outer-tensor}`). -/
noncomputable def UnitaryGroupRep.outerTensor
    (π₁ : UnitaryGroupRep G₁ H₁) (π₂ : UnitaryGroupRep G₂ H₂) :
    UnitaryGroupRep (G₁ × G₂) (H₁ ⊗[ℂ] H₂) where
  toLinearIsometry p :=
    TensorProduct.mapIsometry (π₁.toLinearIsometry p.1) (π₂.toLinearIsometry p.2)
  map_one' := by
    change TensorProduct.mapIsometry (π₁.toLinearIsometry 1) (π₂.toLinearIsometry 1) =
      LinearIsometry.id
    rw [π₁.map_one', π₂.map_one', TensorProduct.mapIsometry_id_id]
  map_mul' p q := LinearIsometry.toLinearMap_inj.mp <| TensorProduct.ext' fun v₁ v₂ ↦ by
    change TensorProduct.map (π₁.toLinearIsometry (p.1 * q.1)).toLinearMap
        (π₂.toLinearIsometry (p.2 * q.2)).toLinearMap (v₁ ⊗ₜ[ℂ] v₂) =
      TensorProduct.map (π₁.toLinearIsometry p.1).toLinearMap
        (π₂.toLinearIsometry p.2).toLinearMap
        (TensorProduct.map (π₁.toLinearIsometry q.1).toLinearMap
          (π₂.toLinearIsometry q.2).toLinearMap (v₁ ⊗ₜ[ℂ] v₂))
    simp only [TensorProduct.map_tmul]
    exact congr_arg₂ _ (π₁.apply_mul p.1 q.1 v₁) (π₂.apply_mul p.2 q.2 v₂)

@[simp] theorem UnitaryGroupRep.outerTensor_apply_tmul
    (π₁ : UnitaryGroupRep G₁ H₁) (π₂ : UnitaryGroupRep G₂ H₂)
    (g₁ : G₁) (g₂ : G₂) (v₁ : H₁) (v₂ : H₂) :
    (π₁.outerTensor π₂).apply (g₁, g₂) (v₁ ⊗ₜ[ℂ] v₂) =
      π₁.apply g₁ v₁ ⊗ₜ[ℂ] π₂.apply g₂ v₂ := rfl

@[simp] theorem hilbertMatrixCoeff_outerTensor_tmul
    (π₁ : UnitaryGroupRep G₁ H₁) (π₂ : UnitaryGroupRep G₂ H₂)
    (v₁ w₁ : H₁) (v₂ w₂ : H₂) (p : G₁ × G₂) :
    hilbertMatrixCoeff (π₁.outerTensor π₂) (v₁ ⊗ₜ[ℂ] v₂) (w₁ ⊗ₜ[ℂ] w₂) p =
      hilbertMatrixCoeff π₁ v₁ w₁ p.1 * hilbertMatrixCoeff π₂ v₂ w₂ p.2 := by
  rcases p with ⟨g₁, g₂⟩
  rw [hilbertMatrixCoeff_apply, UnitaryGroupRep.outerTensor_apply_tmul,
    TensorProduct.inner_tmul, ← hilbertMatrixCoeff_apply, ← hilbertMatrixCoeff_apply]

theorem hasTemperedMatrixBound_outerTensor_tmul
    {Ξ₁ σ₁ : G₁ → ℝ} {Ξ₂ σ₂ : G₂ → ℝ} {d₁ d₂ : ℕ} {C₁ C₂ : ℝ}
    {π₁ : UnitaryGroupRep G₁ H₁} {π₂ : UnitaryGroupRep G₂ H₂}
    {v₁ w₁ : H₁} {v₂ w₂ : H₂}
    (hb₁ : HasTemperedMatrixBound Ξ₁ σ₁ d₁ C₁ (hilbertMatrixCoeff π₁ v₁ w₁))
    (hb₂ : HasTemperedMatrixBound Ξ₂ σ₂ d₂ C₂ (hilbertMatrixCoeff π₂ v₂ w₂))
    (hΞ₁ : ∀ g₁, 0 ≤ Ξ₁ g₁) (hΞ₂ : ∀ g₂, 0 ≤ Ξ₂ g₂)
    (hσ₁ : ∀ g₁, 0 ≤ σ₁ g₁) (hσ₂ : ∀ g₂, 0 ≤ σ₂ g₂) :
    HasTemperedMatrixBound (outerScale Ξ₁ Ξ₂) (outerLogLength σ₁ σ₂) (d₁ + d₂) (C₁ * C₂)
      (hilbertMatrixCoeff (π₁.outerTensor π₂) (v₁ ⊗ₜ[ℂ] v₂) (w₁ ⊗ₜ[ℂ] w₂)) := by
  refine (hb₁.outerMul hb₂ hΞ₁ hΞ₂ hσ₁ hσ₂).of_norm_le fun p ↦ ?_
  rw [hilbertMatrixCoeff_outerTensor_tmul]

theorem norm_hilbertMatrixCoeff_outerTensor_tmul_le
    {Ξ₁ σ₁ : G₁ → ℝ} {Ξ₂ σ₂ : G₂ → ℝ} {d₁ d₂ : ℕ}
    {π₁ : UnitaryGroupRep G₁ H₁} {π₂ : UnitaryGroupRep G₂ H₂}
    {S₁ : Set H₁} {S₂ : Set H₂} {p₁ : H₁ → ℝ} {p₂ : H₂ → ℝ}
    (hp₁ : TemperedSeminormBound Ξ₁ σ₁ π₁ S₁ p₁ d₁)
    (hp₂ : TemperedSeminormBound Ξ₂ σ₂ π₂ S₂ p₂ d₂)
    (hΞ₁ : ∀ g₁, 0 ≤ Ξ₁ g₁) (hΞ₂ : ∀ g₂, 0 ≤ Ξ₂ g₂)
    (hσ₁ : ∀ g₁, 0 ≤ σ₁ g₁) (hσ₂ : ∀ g₂, 0 ≤ σ₂ g₂)
    {v₁ w₁ : H₁} {v₂ w₂ : H₂}
    (hv₁ : v₁ ∈ S₁) (hw₁ : w₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) (hw₂ : w₂ ∈ S₂) (g : G₁ × G₂) :
    ‖hilbertMatrixCoeff (π₁.outerTensor π₂) (v₁ ⊗ₜ[ℂ] v₂) (w₁ ⊗ₜ[ℂ] w₂) g‖ ≤
      (p₁ v₁ * p₂ v₂) * (p₁ w₁ * p₂ w₂) *
        outerScale Ξ₁ Ξ₂ g * (1 + outerLogLength σ₁ σ₂ g) ^ (d₁ + d₂) := by
  have hb := hasTemperedMatrixBound_outerTensor_tmul
    (hp₁.hasTemperedMatrixBound hv₁ hw₁) (hp₂.hasTemperedMatrixBound hv₂ hw₂)
    hΞ₁ hΞ₂ hσ₁ hσ₂
  calc
    ‖hilbertMatrixCoeff (π₁.outerTensor π₂) (v₁ ⊗ₜ[ℂ] v₂) (w₁ ⊗ₜ[ℂ] w₂) g‖
      ≤ (p₁ v₁ * p₁ w₁) * (p₂ v₂ * p₂ w₂) *
          outerScale Ξ₁ Ξ₂ g * (1 + outerLogLength σ₁ σ₂ g) ^ (d₁ + d₂) := hb.2 g
    _ = (p₁ v₁ * p₂ v₂) * (p₁ w₁ * p₂ w₂) *
          outerScale Ξ₁ Ξ₂ g * (1 + outerLogLength σ₁ σ₂ g) ^ (d₁ + d₂) := by ring

end OuterTensorRep

section SubgroupAndIntertwiners

variable {G K : Type*} [Group G] [Group K]

theorem HasTemperedMatrixBound.comp_hom {Ξ σ : G → ℝ} {d : ℕ} {C : ℝ} {f : G → ℂ}
    (hf : HasTemperedMatrixBound Ξ σ d C f) (ι : K →* G) :
    HasTemperedMatrixBound (Ξ ∘ ι) (σ ∘ ι) d C (f ∘ ι) := ⟨hf.1, fun k ↦ hf.2 (ι k)⟩

variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Restriction of a unitary representation along `ι : K →* G`
(`\label{thm:tmd-permanence-restriction-intertwiner}`). -/
def UnitaryGroupRep.compHom (π : UnitaryGroupRep G H) (ι : K →* G) : UnitaryGroupRep K H where
  toLinearIsometry k := π.toLinearIsometry (ι k)
  map_one' := by rw [_root_.map_one, π.map_one']
  map_mul' k₁ k₂ := by rw [_root_.map_mul, π.map_mul']

@[simp] theorem UnitaryGroupRep.compHom_apply (π : UnitaryGroupRep G H) (ι : K →* G)
    (k : K) (v : H) : (π.compHom ι).apply k v = π.apply (ι k) v := rfl

@[simp] theorem hilbertMatrixCoeff_compHom (π : UnitaryGroupRep G H) (ι : K →* G)
    (v w : H) (k : K) :
    hilbertMatrixCoeff (π.compHom ι) v w k = hilbertMatrixCoeff π v w (ι k) := rfl

theorem IsTemperedUnitaryRep.compHom {Ξ σ : G → ℝ} {π : UnitaryGroupRep G H} {S : Set H}
    (h : IsTemperedUnitaryRep Ξ σ π S) (ι : K →* G) :
    IsTemperedUnitaryRep (Ξ ∘ ι) (σ ∘ ι) (π.compHom ι) S := by
  refine ⟨h.1, fun k v hv ↦ h.2.1 (ι k) v hv, fun v hv w hw ↦ ?_⟩
  obtain ⟨d, C, hb⟩ := h.2.2 v hv w hw
  exact ⟨d, C, hb.comp_hom ι⟩

theorem TemperedSeminormBound.compHom {Ξ σ : G → ℝ} {π : UnitaryGroupRep G H}
    {S : Set H} {p : H → ℝ} {d : ℕ}
    (hp : TemperedSeminormBound Ξ σ π S p d) (ι : K →* G) :
    TemperedSeminormBound (Ξ ∘ ι) (σ ∘ ι) (π.compHom ι) S p d :=
  ⟨hp.1, fun v hv w hw k ↦ hp.2 v hv w hw (ι k)⟩

/-- Bundled `G`-equivariant `ℂ`-linear isometry between unitary representations `π₁` and `π₂`
(`\label{thm:tmd-permanence-restriction-intertwiner}`). -/
structure UnitaryIntertwiner (π₁ : UnitaryGroupRep G H₁) (π₂ : UnitaryGroupRep G H₂) where
  /-- Underlying `ℂ`-linear isometry `H₁ →ₗᵢ[ℂ] H₂`. -/
  toLinearIsometry : H₁ →ₗᵢ[ℂ] H₂
  /-- Equivariance `T(π₁(g) v) = π₂(g) (T v)`. -/
  map_apply' : ∀ g : G, ∀ v : H₁,
    toLinearIsometry (π₁.apply g v) = π₂.apply g (toLinearIsometry v)

/-- Evaluation of a `UnitaryIntertwiner` on a vector. -/
def UnitaryIntertwiner.apply {π₁ : UnitaryGroupRep G H₁} {π₂ : UnitaryGroupRep G H₂}
    (T : UnitaryIntertwiner π₁ π₂) (v : H₁) : H₂ := T.toLinearIsometry v

/-- Identity `G`-equivariant linear isometry on `π`
(`\label{thm:tmd-permanence-restriction-intertwiner}`). -/
def UnitaryIntertwiner.id (π : UnitaryGroupRep G H) : UnitaryIntertwiner π π :=
  ⟨LinearIsometry.id, fun _ _ ↦ rfl⟩

@[simp] theorem UnitaryIntertwiner.map_apply {π₁ : UnitaryGroupRep G H₁} {π₂ : UnitaryGroupRep G H₂}
    (T : UnitaryIntertwiner π₁ π₂) (g : G) (v : H₁) :
    T.apply (π₁.apply g v) = π₂.apply g (T.apply v) := T.map_apply' g v

@[simp] theorem hilbertMatrixCoeff_intertwiner {π₁ : UnitaryGroupRep G H₁}
    {π₂ : UnitaryGroupRep G H₂} (T : UnitaryIntertwiner π₁ π₂) (v w : H₁) (g : G) :
    hilbertMatrixCoeff π₂ (T.apply v) (T.apply w) g = hilbertMatrixCoeff π₁ v w g := by
  rw [hilbertMatrixCoeff_apply, ← T.map_apply]
  exact T.toLinearIsometry.inner_map_map (π₁.apply g v) w

theorem HasTemperedMatrixBound.of_intertwiner {Ξ σ : G → ℝ} {d : ℕ} {C : ℝ}
    {π₁ : UnitaryGroupRep G H₁} {π₂ : UnitaryGroupRep G H₂}
    (T : UnitaryIntertwiner π₁ π₂) {v w : H₁}
    (hb : HasTemperedMatrixBound Ξ σ d C (hilbertMatrixCoeff π₂ (T.apply v) (T.apply w))) :
    HasTemperedMatrixBound Ξ σ d C (hilbertMatrixCoeff π₁ v w) := by
  refine hb.of_norm_le fun g ↦ ?_
  rw [hilbertMatrixCoeff_intertwiner]

theorem TemperedSeminormBound.pullback_intertwiner {Ξ σ : G → ℝ}
    {π₁ : UnitaryGroupRep G H₁} {π₂ : UnitaryGroupRep G H₂}
    {S₂ : Set H₂} {p₂ : H₂ → ℝ} {d : ℕ}
    (hp₂ : TemperedSeminormBound Ξ σ π₂ S₂ p₂ d) (T : UnitaryIntertwiner π₁ π₂) :
    TemperedSeminormBound Ξ σ π₁ (T.apply ⁻¹' S₂) (fun v ↦ p₂ (T.apply v)) d := by
  refine ⟨fun v hv ↦ hp₂.1 (T.apply v) hv, fun v hv w hw g ↦ ?_⟩
  rw [← hilbertMatrixCoeff_intertwiner T v w g]
  exact hp₂.2 (T.apply v) hv (T.apply w) hw g

theorem IsTemperedUnitaryRep.map_equiv {Ξ σ : G → ℝ}
    {π₁ : UnitaryGroupRep G H₁} {π₂ : UnitaryGroupRep G H₂} {S₁ : Set H₁}
    (E : H₁ ≃ₗᵢ[ℂ] H₂) (hE : ∀ g : G, ∀ v : H₁, E (π₁.apply g v) = π₂.apply g (E v))
    (h : IsTemperedUnitaryRep Ξ σ π₁ S₁) :
    IsTemperedUnitaryRep Ξ σ π₂ (E '' S₁) := by
  let T : UnitaryIntertwiner π₁ π₂ := ⟨E.toLinearIsometry, hE⟩
  refine ⟨E.surjective.denseRange.dense_image E.continuous h.1, ?_, ?_⟩
  · rintro g _ ⟨v, hv, rfl⟩
    exact ⟨π₁.apply g v, h.2.1 g v hv, hE g v⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨d, C, hb⟩ := h.2.2 v hv w hw
    exact ⟨d, C, hb.of_norm_le fun g ↦
      le_of_eq (congr_arg norm (hilbertMatrixCoeff_intertwiner T v w g))⟩

end SubgroupAndIntertwiners

/-! ### 4. Infinite-dimensional `ℓ²(ℤ)` witness versus non-tempered trivial representation -/

section BilateralRegularZ

local instance fact_one_le_two_ennreal : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem memℓp_two_shift (n : ℤ) (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun k : ℤ ↦ f (k - n)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  exact (Equiv.subRight n).summable_iff.mpr ((lp.memℓp f).summable hp)

/-- Isometric `ℂ`-linear bilateral shift operator on `lp (fun _ : ℤ ↦ ℂ) 2`
(`\label{def:tmd-bilateral-regular}`). -/
noncomputable def bilateralShiftIsometry (g : Multiplicative ℤ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.isometryOfInner
    { toFun := fun f ↦
        ⟨fun k ↦ f (k - Multiplicative.toAdd g), memℓp_two_shift (Multiplicative.toAdd g) f⟩
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl }
    (fun f₁ f₂ ↦ by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      exact (Equiv.subRight (Multiplicative.toAdd g)).tsum_eq
        (fun m : ℤ ↦ @inner ℂ ℂ _ (f₁ m) (f₂ m)))

/-- Infinite-dimensional bilateral regular unitary representation of `Multiplicative ℤ` on
`lp (fun _ : ℤ ↦ ℂ) 2` (`\label{def:tmd-bilateral-regular}`). -/
noncomputable def bilateralRegularRep :
    UnitaryGroupRep (Multiplicative ℤ) (lp (fun _ : ℤ ↦ ℂ) 2) where
  toLinearIsometry := bilateralShiftIsometry
  map_one' := LinearIsometry.ext fun f ↦ by
    ext k
    change f (k - Multiplicative.toAdd (1 : Multiplicative ℤ)) = f k
    rw [toAdd_one, sub_zero]
  map_mul' g h := LinearIsometry.ext fun f ↦ by
    ext k
    change f (k - Multiplicative.toAdd (g * h)) =
      f (k - Multiplicative.toAdd g - Multiplicative.toAdd h)
    rw [toAdd_mul, sub_sub]

@[simp] theorem bilateralRegularRep_apply_coe (g : Multiplicative ℤ)
    (f : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    (bilateralRegularRep.apply g f : ℤ → ℂ) k = f (k - Multiplicative.toAdd g) := rfl

/-- Translation by `m : ℤ` on `lp (fun _ : ℤ ↦ ℂ) 2` as a concrete ground `UnitaryIntertwiner` of
`bilateralRegularRep` with itself (`\label{def:tmd-bilateral-regular}`). -/
noncomputable def bilateralShiftIntertwiner (m : ℤ) :
    UnitaryIntertwiner bilateralRegularRep bilateralRegularRep where
  toLinearIsometry := bilateralShiftIsometry (Multiplicative.ofAdd m)
  map_apply' g f := by
    ext k
    change f (k - m - Multiplicative.toAdd g) = f (k - Multiplicative.toAdd g - m)
    exact congrArg f (by ring)

/-- Standard orthonormal basis vector `e_k = lp.single 2 k 1` in `lp (fun _ : ℤ ↦ ℂ) 2`
(`\label{def:tmd-bilateral-regular}`). -/
noncomputable def l2BasisVec (k : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 k (1 : ℂ)

theorem l2BasisVec_apply (k j : ℤ) :
    (l2BasisVec k : ℤ → ℂ) j = if j = k then 1 else 0 := by
  change (lp.single 2 k (1 : ℂ) : ℤ → ℂ) j = if j = k then 1 else 0
  rw [lp.coeFn_single, Pi.single_apply]

@[simp] theorem norm_l2BasisVec (k : ℤ) : ‖l2BasisVec k‖ = 1 := by
  rw [l2BasisVec, lp.norm_single (by norm_num), norm_one]

@[simp] theorem bilateralRegularRep_apply_l2BasisVec (g : Multiplicative ℤ) (k : ℤ) :
    bilateralRegularRep.apply g (l2BasisVec k) = l2BasisVec (k + Multiplicative.toAdd g) := by
  ext j
  rw [bilateralRegularRep_apply_coe, l2BasisVec_apply, l2BasisVec_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (by omega) h₂
  · exact absurd (by omega) h₁
  · rfl

theorem hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec (k m : ℤ) (g : Multiplicative ℤ) :
    hilbertMatrixCoeff bilateralRegularRep (l2BasisVec k) (l2BasisVec m) g =
      if Multiplicative.toAdd g = m - k then 1 else 0 := by
  rw [hilbertMatrixCoeff_apply, bilateralRegularRep_apply_l2BasisVec, l2BasisVec,
    lp.inner_single_left, l2BasisVec_apply]
  split_ifs with h₁ h₂ h₂
  · simp
  · exact absurd (by omega) h₂
  · exact absurd (by omega) h₁
  · simp

theorem hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec_self_one (k : ℤ) :
    hilbertMatrixCoeff bilateralRegularRep (l2BasisVec k) (l2BasisVec k) 1 = 1 := by
  rw [hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec]
  simp

theorem hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec_eq_zero_of_natAbs_gt
    (k m : ℤ) (g : Multiplicative ℤ)
    (hgt : (m - k).natAbs < (Multiplicative.toAdd g).natAbs) :
    hilbertMatrixCoeff bilateralRegularRep (l2BasisVec k) (l2BasisVec m) g = 0 := by
  rw [hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec]
  split_ifs with heq
  · rw [heq] at hgt
    exact absurd hgt (lt_irrefl _)
  · rfl

/-- Smooth `ℂ`-submodule of finitely supported sequences inside `lp (fun _ : ℤ ↦ ℂ) 2`
(`\label{def:tmd-bilateral-regular}`). -/
def l2FiniteSupportSubmodule : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2) where
  carrier := {f : lp (fun _ : ℤ ↦ ℂ) 2 | (Function.support (f : ℤ → ℂ)).Finite}
  zero_mem' := by
    change (Function.support ((0 : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ)).Finite
    rw [lp.coeFn_zero, Function.support_zero]
    exact Set.finite_empty
  add_mem' {f₁ f₂} hf₁ hf₂ := (hf₁.union hf₂).subset (by
    rw [lp.coeFn_add]
    exact Function.support_add (f₁ : ℤ → ℂ) (f₂ : ℤ → ℂ))
  smul_mem' c f hf := hf.subset fun k hk ↦ by
    rw [Function.mem_support, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hk
    exact right_ne_zero_of_mul hk

@[simp] theorem mem_l2FiniteSupportSubmodule_iff {f : lp (fun _ : ℤ ↦ ℂ) 2} :
    f ∈ l2FiniteSupportSubmodule ↔ (Function.support (f : ℤ → ℂ)).Finite :=
  ⟨fun h ↦ h, fun h ↦ h⟩

theorem l2BasisVec_mem_l2FiniteSupportSubmodule (k : ℤ) :
    l2BasisVec k ∈ l2FiniteSupportSubmodule := by
  rw [mem_l2FiniteSupportSubmodule_iff]
  refine (Set.finite_singleton k).subset fun j hj ↦ ?_
  rw [Function.mem_support, l2BasisVec_apply] at hj
  split_ifs at hj with heq
  · exact Set.mem_singleton_iff.mpr heq
  · exact absurd rfl hj

theorem dense_l2FiniteSupportSubmodule :
    Dense (l2FiniteSupportSubmodule : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp) f) ?_
  refine Filter.Eventually.of_forall fun s ↦ l2FiniteSupportSubmodule.sum_mem fun i _ ↦ ?_
  have hsingle : lp.single 2 i (f i) = f i • l2BasisVec i := by
    rw [l2BasisVec, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsingle]
  exact l2FiniteSupportSubmodule.smul_mem (f i) (l2BasisVec_mem_l2FiniteSupportSubmodule i)

theorem isGInvariantSet_l2FiniteSupportSubmodule :
    IsGInvariantSet bilateralRegularRep
      (l2FiniteSupportSubmodule : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  intro g f hf
  rw [SetLike.mem_coe, mem_l2FiniteSupportSubmodule_iff] at hf ⊢
  refine (hf.image (fun m ↦ m + Multiplicative.toAdd g)).subset fun k hk ↦ ?_
  rw [Function.mem_support, bilateralRegularRep_apply_coe] at hk
  exact ⟨k - Multiplicative.toAdd g, hk, sub_add_cancel k (Multiplicative.toAdd g)⟩

theorem finite_support_hilbertMatrixCoeff_bilateralRegularRep
    {v w : lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : v ∈ l2FiniteSupportSubmodule) (hw : w ∈ l2FiniteSupportSubmodule) :
    (Function.support (hilbertMatrixCoeff bilateralRegularRep v w)).Finite := by
  classical
  have hvf := mem_l2FiniteSupportSubmodule_iff.mp hv
  have hwf := mem_l2FiniteSupportSubmodule_iff.mp hw
  let FG : Finset (Multiplicative ℤ) :=
    (hwf.toFinset ×ˢ hvf.toFinset).image (fun p ↦ Multiplicative.ofAdd (p.1 - p.2))
  refine FG.finite_toSet.subset fun g hg ↦ ?_
  rw [Function.mem_support, hilbertMatrixCoeff_apply, lp.inner_eq_tsum] at hg
  have hex : ∃ k : ℤ, @inner ℂ ℂ _ ((bilateralRegularRep.apply g v : ℤ → ℂ) k) (w k) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (by simp only [hall, tsum_zero])
  obtain ⟨k, hk⟩ := hex
  rw [bilateralRegularRep_apply_coe] at hk
  have hvk : (v : ℤ → ℂ) (k - Multiplicative.toAdd g) ≠ 0 := fun hz ↦
    hk (by rw [hz, inner_zero_left])
  have hwk : (w : ℤ → ℂ) k ≠ 0 := fun hz ↦ hk (by rw [hz, inner_zero_right])
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(k, k - Multiplicative.toAdd g),
    Finset.mem_product.mpr ⟨hwf.mem_toFinset.mpr hwk, hvf.mem_toFinset.mpr hvk⟩, ?_⟩
  rw [sub_sub_cancel, ofAdd_toAdd]

/-- Decaying Harish-Chandra scale `Ξ_q(n) = q ^ (-|n| / 2)` on `Multiplicative ℤ`
(`\label{def:tmd-bilateral-regular}`). -/
noncomputable def harishChandraZScale (q : ℝ) (g : Multiplicative ℤ) : ℝ :=
  q ^ (-(|((Multiplicative.toAdd g : ℤ) : ℝ)| / 2))

@[simp] theorem harishChandraZScale_one (q : ℝ) : harishChandraZScale q 1 = 1 := by
  simp [harishChandraZScale]

@[simp] theorem harishChandraZScale_inv (q : ℝ) (g : Multiplicative ℤ) :
    harishChandraZScale q g⁻¹ = harishChandraZScale q g := by simp [harishChandraZScale]

theorem harishChandraZScale_pos {q : ℝ} (hq : 0 < q) (g : Multiplicative ℤ) :
    0 < harishChandraZScale q g := Real.rpow_pos_of_pos hq _

theorem harishChandraZScale_nonneg {q : ℝ} (hq : 0 < q) (g : Multiplicative ℤ) :
    0 ≤ harishChandraZScale q g := (harishChandraZScale_pos hq g).le

/-- Logarithmic length function `σ(n) = |n|` on `Multiplicative ℤ`
(`\label{def:tmd-bilateral-regular}`). -/
def intLogLength (g : Multiplicative ℤ) : ℝ := |((Multiplicative.toAdd g : ℤ) : ℝ)|

@[simp] theorem intLogLength_one : intLogLength 1 = 0 := by simp [intLogLength]

@[simp] theorem intLogLength_inv (g : Multiplicative ℤ) : intLogLength g⁻¹ = intLogLength g := by
  simp [intLogLength]

theorem intLogLength_nonneg (g : Multiplicative ℤ) : 0 ≤ intLogLength g := abs_nonneg _

/-- Weighted `ℓ¹`-seminorm `p_q(v) = ∑' m : ℤ, ‖v m‖ * q ^ (|m| / 2)`
(`\label{def:tmd-bilateral-regular}`). -/
noncomputable def weightedL1Seminorm (q : ℝ) (v : lp (fun _ : ℤ ↦ ℂ) 2) : ℝ :=
  ∑' m : ℤ, ‖(v : ℤ → ℂ) m‖ * q ^ (|(m : ℝ)| / 2)

theorem weightedL1Seminorm_eq_sum_of_supp_subset (q : ℝ) (v : lp (fun _ : ℤ ↦ ℂ) 2)
    (F : Finset ℤ) (hF : ∀ m : ℤ, m ∉ F → (v : ℤ → ℂ) m = 0) :
    weightedL1Seminorm q v = ∑ m ∈ F, ‖(v : ℤ → ℂ) m‖ * q ^ (|(m : ℝ)| / 2) :=
  tsum_eq_sum fun m hm ↦ by rw [hF m hm, norm_zero, zero_mul]

theorem temperedSeminormBound_bilateralRegularRep {q : ℝ} (hq : 1 < q) :
    TemperedSeminormBound (harishChandraZScale q) intLogLength bilateralRegularRep
      (l2FiniteSupportSubmodule : Set (lp (fun _ : ℤ ↦ ℂ) 2)) (weightedL1Seminorm q) 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨fun v hv ↦ ?_, fun v hv w hw g ↦ ?_⟩
  · have hvf := mem_l2FiniteSupportSubmodule_iff.mp (SetLike.mem_coe.mp hv)
    rw [weightedL1Seminorm_eq_sum_of_supp_subset q v hvf.toFinset
      (fun _ hm ↦ not_ne_iff.mp (mt hvf.mem_toFinset.mpr hm))]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq0.le _)
  · classical
    have hvf := mem_l2FiniteSupportSubmodule_iff.mp (SetLike.mem_coe.mp hv)
    have hwf := mem_l2FiniteSupportSubmodule_iff.mp (SetLike.mem_coe.mp hw)
    let Fv := hvf.toFinset
    let Fw := hwf.toFinset
    have hv_out : ∀ m : ℤ, m ∉ Fv → (v : ℤ → ℂ) m = 0 :=
      fun _ hm ↦ not_ne_iff.mp (mt hvf.mem_toFinset.mpr hm)
    have hw_out : ∀ k : ℤ, k ∉ Fw → (w : ℤ → ℂ) k = 0 :=
      fun _ hk ↦ not_ne_iff.mp (mt hwf.mem_toFinset.mpr hk)
    rw [pow_zero, mul_one,
      weightedL1Seminorm_eq_sum_of_supp_subset q v Fv hv_out,
      weightedL1Seminorm_eq_sum_of_supp_subset q w Fw hw_out]
    have hcoeff_eq : hilbertMatrixCoeff bilateralRegularRep v w g =
        ∑ k ∈ Fw, @inner ℂ ℂ _ ((v : ℤ → ℂ) (k - Multiplicative.toAdd g)) ((w : ℤ → ℂ) k) := by
      rw [hilbertMatrixCoeff_apply, lp.inner_eq_tsum]
      exact tsum_eq_sum fun k hk ↦ by rw [hw_out k hk, inner_zero_right]
    rw [hcoeff_eq]
    refine (norm_sum_le Fw _).trans ?_
    have hterm : ∀ k ∈ Fw,
        ‖@inner ℂ ℂ _ ((v : ℤ → ℂ) (k - Multiplicative.toAdd g)) ((w : ℤ → ℂ) k)‖ ≤
          ∑ m ∈ Fv, (‖(v : ℤ → ℂ) m‖ * q ^ (|(m : ℝ)| / 2)) *
            (‖(w : ℤ → ℂ) k‖ * q ^ (|(k : ℝ)| / 2)) * harishChandraZScale q g := by
      intro k _
      let termFn : ℤ → ℝ := fun m ↦
        (‖(v : ℤ → ℂ) m‖ * q ^ (|(m : ℝ)| / 2)) *
          (‖(w : ℤ → ℂ) k‖ * q ^ (|(k : ℝ)| / 2)) * harishChandraZScale q g
      have hterm_nn : ∀ m ∈ Fv, 0 ≤ termFn m := fun _ _ ↦ mul_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq0.le _))
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq0.le _)))
        (harishChandraZScale_nonneg hq0 g)
      by_cases hmem : k - Multiplicative.toAdd g ∈ Fv
      · set m₀ : ℤ := k - Multiplicative.toAdd g
        have htri : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ |(m₀ : ℝ)| + |(k : ℝ)| := by
          have heq : ((Multiplicative.toAdd g : ℤ) : ℝ) = (k : ℝ) - (m₀ : ℝ) := by
            dsimp [m₀]
            push_cast
            ring
          rw [heq]
          simpa [add_comm] using abs_sub_le (k : ℝ) 0 (m₀ : ℝ)
        have hrpow :
            1 ≤ q ^ (|(m₀ : ℝ)| / 2) * q ^ (|(k : ℝ)| / 2) * harishChandraZScale q g := by
          rw [harishChandraZScale, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
          exact Real.one_le_rpow hq.le (by linarith)
        have hcs : ‖@inner ℂ ℂ _ ((v : ℤ → ℂ) m₀) ((w : ℤ → ℂ) k)‖ ≤ termFn m₀ := by
          calc
            ‖@inner ℂ ℂ _ ((v : ℤ → ℂ) m₀) ((w : ℤ → ℂ) k)‖
              ≤ (‖(v : ℤ → ℂ) m₀‖ * ‖(w : ℤ → ℂ) k‖) * 1 := by
                rw [mul_one]
                exact norm_inner_le_norm _ _
            _ ≤ (‖(v : ℤ → ℂ) m₀‖ * ‖(w : ℤ → ℂ) k‖) *
                  (q ^ (|(m₀ : ℝ)| / 2) * q ^ (|(k : ℝ)| / 2) * harishChandraZScale q g) :=
                mul_le_mul_of_nonneg_left hrpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = termFn m₀ := by
                dsimp [termFn]
                ring
        exact hcs.trans (Finset.single_le_sum (f := termFn) hterm_nn hmem)
      · rw [hv_out _ hmem, inner_zero_left, norm_zero]
        exact Finset.sum_nonneg hterm_nn
    calc
      ∑ k ∈ Fw, ‖@inner ℂ ℂ _ ((v : ℤ → ℂ) (k - Multiplicative.toAdd g)) ((w : ℤ → ℂ) k)‖
        ≤ ∑ k ∈ Fw, ∑ m ∈ Fv,
            (‖(v : ℤ → ℂ) m‖ * q ^ (|(m : ℝ)| / 2)) *
              (‖(w : ℤ → ℂ) k‖ * q ^ (|(k : ℝ)| / 2)) * harishChandraZScale q g :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Fv, ‖(v : ℤ → ℂ) m‖ * q ^ (|(m : ℝ)| / 2)) *
            (∑ k ∈ Fw, ‖(w : ℤ → ℂ) k‖ * q ^ (|(k : ℝ)| / 2)) * harishChandraZScale q g := by
          rw [Finset.sum_mul, Finset.sum_comm]
          simp only [← Finset.sum_mul, ← Finset.mul_sum]

theorem hasTemperedMatrixBound_bilateralRegularRep_l2BasisVec
    {q : ℝ} (hq : 0 < q) (k m : ℤ) (d : ℕ) :
    HasTemperedMatrixBound (harishChandraZScale q) intLogLength d
      (q ^ (|((m - k : ℤ) : ℝ)| / 2))
      (hilbertMatrixCoeff bilateralRegularRep (l2BasisVec k) (l2BasisVec m)) := by
  refine ⟨Real.rpow_nonneg hq.le _, fun g ↦ ?_⟩
  have hone : 1 ≤ (1 + intLogLength g) ^ d :=
    one_le_pow₀ (by linarith [intLogLength_nonneg g])
  rw [hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec]
  split_ifs with h
  · rw [norm_one, harishChandraZScale, h, ← Real.rpow_add hq, add_neg_cancel,
      Real.rpow_zero, one_mul]
    exact hone
  · rw [norm_zero]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hq.le _) (harishChandraZScale_nonneg hq g))
      (zero_le_one.trans hone)

theorem isTemperedUnitaryRep_bilateralRegularRep {q : ℝ} (hq : 1 < q) :
    IsTemperedUnitaryRep (harishChandraZScale q) intLogLength bilateralRegularRep
      (l2FiniteSupportSubmodule : Set (lp (fun _ : ℤ ↦ ℂ) 2)) :=
  (temperedSeminormBound_bilateralRegularRep hq).isTemperedUnitaryRep
    dense_l2FiniteSupportSubmodule isGInvariantSet_l2FiniteSupportSubmodule

theorem isTemperedUnitaryRep_bilateralRegularRep_two :
    IsTemperedUnitaryRep (harishChandraZScale 2) intLogLength bilateralRegularRep
      (l2FiniteSupportSubmodule : Set (lp (fun _ : ℤ ↦ ℂ) 2)) :=
  isTemperedUnitaryRep_bilateralRegularRep one_lt_two

end BilateralRegularZ

section NonTemperedTrivial

/-- One-dimensional trivial unitary representation of `G` on `ℂ`
(`\label{thm:tmd-trivial-nontempered}`). -/
noncomputable def trivialUnitaryRep (G : Type*) [Group G] : UnitaryGroupRep G ℂ where
  toLinearIsometry _ := LinearIsometry.id
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem trivialUnitaryRep_apply {G : Type*} [Group G] (g : G) (z : ℂ) :
    (trivialUnitaryRep G).apply g z = z := rfl

@[simp] theorem hilbertMatrixCoeff_trivialUnitaryRep {G : Type*} [Group G] (v w : ℂ) (g : G) :
    hilbertMatrixCoeff (trivialUnitaryRep G) v w g = starRingEnd ℂ v * w := by
  rw [hilbertMatrixCoeff_apply, trivialUnitaryRep_apply, RCLike.inner_apply, mul_comm]

theorem hilbertMatrixCoeff_trivialUnitaryRep_one_one {G : Type*} [Group G] (g : G) :
    hilbertMatrixCoeff (trivialUnitaryRep G) 1 1 g = 1 := by simp

theorem tendsto_harishChandraZScale_mul_pow_atTop_zero {q : ℝ} (hq : 1 < q) (d : ℕ) :
    Tendsto (fun n : ℕ ↦
      harishChandraZScale q (Multiplicative.ofAdd (n : ℤ)) *
        (1 + intLogLength (Multiplicative.ofAdd (n : ℤ))) ^ d)
      atTop (𝓝 0) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set r : ℝ := q ^ ((1 : ℝ) / 2)
  have hr : 1 < r := Real.one_lt_rpow hq (by norm_num)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hshift := (tendsto_pow_const_div_const_pow_of_one_lt d hr).comp (tendsto_add_atTop_nat 1)
  have hmul : Tendsto (fun n : ℕ ↦ r * (((n + 1 : ℕ) : ℝ) ^ d / r ^ (n + 1))) atTop (𝓝 0) := by
    simpa [mul_zero] using hshift.const_mul r
  refine hmul.congr fun n ↦ ?_
  have hn_scale : harishChandraZScale q (Multiplicative.ofAdd (n : ℤ)) = (r ^ n)⁻¹ := by
    rw [harishChandraZScale, toAdd_ofAdd, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    have hexp : -((n : ℝ) / 2) = (1 / 2 : ℝ) * (-(n : ℝ)) := by ring
    rw [hexp, Real.rpow_mul hq0.le, Real.rpow_neg (Real.rpow_nonneg hq0.le _), Real.rpow_natCast]
  have hn_len : 1 + intLogLength (Multiplicative.ofAdd (n : ℤ)) = ((n + 1 : ℕ) : ℝ) := by
    rw [intLogLength, toAdd_ofAdd, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n),
      Nat.cast_add, Nat.cast_one, add_comm]
  rw [hn_scale, hn_len, pow_succ]
  field_simp [hr0.ne']

theorem not_hasTemperedMatrixBound_trivialUnitaryRep_one_one
    {q : ℝ} (hq : 1 < q) (d : ℕ) (C : ℝ) :
    ¬ HasTemperedMatrixBound (harishChandraZScale q) intLogLength d C
      (hilbertMatrixCoeff (trivialUnitaryRep (Multiplicative ℤ)) 1 1) := by
  intro hb
  have htend : Tendsto (fun n : ℕ ↦
      C * (harishChandraZScale q (Multiplicative.ofAdd (n : ℤ)) *
        (1 + intLogLength (Multiplicative.ofAdd (n : ℤ))) ^ d)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_harishChandraZScale_mul_pow_atTop_zero hq d).const_mul C
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 1 zero_lt_one).exists
  have hge := hb.2 (Multiplicative.ofAdd (n : ℤ))
  rw [hilbertMatrixCoeff_trivialUnitaryRep_one_one, norm_one] at hge
  linarith

theorem not_isTemperedUnitaryRep_trivialUnitaryRep {q : ℝ} (hq : 1 < q) (S : Set ℂ) :
    ¬ IsTemperedUnitaryRep (harishChandraZScale q) intLogLength
      (trivialUnitaryRep (Multiplicative ℤ)) S := by
  intro htemp
  have hopen : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hne : ({(0 : ℂ)}ᶜ : Set ℂ).Nonempty := ⟨1, one_ne_zero⟩
  obtain ⟨v, hv_compl, hvS⟩ := htemp.1.inter_open_nonempty ({(0 : ℂ)}ᶜ) hopen hne
  have hv0 : v ≠ 0 := Set.mem_compl_singleton_iff.mp hv_compl
  obtain ⟨d, C, hb⟩ := htemp.2.2 v hvS v hvS
  have hvnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have htend : Tendsto (fun n : ℕ ↦
      C * (harishChandraZScale q (Multiplicative.ofAdd (n : ℤ)) *
        (1 + intLogLength (Multiplicative.ofAdd (n : ℤ))) ^ d)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_harishChandraZScale_mul_pow_atTop_zero hq d).const_mul C
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 (‖v‖ ^ 2) hvnorm).exists
  have hge := hb.2 (Multiplicative.ofAdd (n : ℤ))
  have hnorm_vv : ‖hilbertMatrixCoeff (trivialUnitaryRep (Multiplicative ℤ)) v v
      (Multiplicative.ofAdd (n : ℤ))‖ = ‖v‖ ^ 2 := by
    rw [hilbertMatrixCoeff_trivialUnitaryRep, norm_mul, RCLike.norm_conj, sq]
  rw [hnorm_vv] at hge
  linarith

theorem tempered_vs_nontempered_int_dichotomy {q : ℝ} (hq : 1 < q) :
    IsTemperedUnitaryRep (harishChandraZScale q) intLogLength bilateralRegularRep
      (l2FiniteSupportSubmodule : Set (lp (fun _ : ℤ ↦ ℂ) 2)) ∧
      TemperedSeminormBound (harishChandraZScale q) intLogLength bilateralRegularRep
        (l2FiniteSupportSubmodule : Set (lp (fun _ : ℤ ↦ ℂ) 2)) (weightedL1Seminorm q) 0 ∧
      (∀ d : ℕ, ∀ C : ℝ,
        ¬ HasTemperedMatrixBound (harishChandraZScale q) intLogLength d C
          (hilbertMatrixCoeff (trivialUnitaryRep (Multiplicative ℤ)) 1 1)) ∧
      (∀ S : Set ℂ,
        ¬ IsTemperedUnitaryRep (harishChandraZScale q) intLogLength
          (trivialUnitaryRep (Multiplicative ℤ)) S) :=
  ⟨isTemperedUnitaryRep_bilateralRegularRep hq,
    temperedSeminormBound_bilateralRegularRep hq,
    not_hasTemperedMatrixBound_trivialUnitaryRep_one_one hq,
    not_isTemperedUnitaryRep_trivialUnitaryRep hq⟩

end NonTemperedTrivial

end ClassicalGroups.TemperedBesselConvergence.TemperedMatrixDecay
