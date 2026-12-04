/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import PaperLib.Analysis.OperatorTheory.UltrametricOperator.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum

/-!
# Ultrametric Inverse-Parameter Resolvent, Power Series, and Higher Derivatives

Theory of the inverse-parameter resolvent `R(μ, A) = (1 - μ • A)⁻¹` for bounded linear operators
`A : E →L[𝕜] E`, algebraic resolvent and commutation identities, Neumann series convergence and
analyticity on the open unit ball when `‖A ^ m‖ ≤ 1` (`m ≥ 1`), higher derivatives
`iteratedDeriv m (invResolvent A) μ = m! • A ^ m * R(μ, A) ^ (m + 1)` with termwise series
differentiation, and the Cauchy-product binomial expansion of `(R(μ, A) - 1) ^ (m + 1)`.

## Main definitions

- `PaperLib.ContinuousLinearMap.invResolventDomain`: domain `{μ : 𝕜 | IsUnit (1 - μ • A)}`.
- `PaperLib.ContinuousLinearMap.invResolvent`: inverse-parameter resolvent
  `Ring.inverse (1 - μ • A)`.

## Main results

- `PaperLib.ContinuousLinearMap.mem_invResolventDomain_iff`,
  `PaperLib.ContinuousLinearMap.zero_mem_invResolventDomain`,
  `PaperLib.ContinuousLinearMap.isOpen_invResolventDomain`: domain membership and openness in
  Banach algebras.
- `PaperLib.ContinuousLinearMap.invResolvent_def`,
  `PaperLib.ContinuousLinearMap.invResolvent_zero`,
  `PaperLib.ContinuousLinearMap.isUnit_invResolvent`,
  `PaperLib.ContinuousLinearMap.one_sub_smul_mul_invResolvent`,
  `PaperLib.ContinuousLinearMap.invResolvent_mul_one_sub_smul`,
  `PaperLib.ContinuousLinearMap.mem_invResolventDomain_iff_inv_mem_resolventSet`,
  `PaperLib.ContinuousLinearMap.invResolvent_eq_smul_resolvent`: basic identities and link to
  Mathlib's `resolventSet 𝕜 A` / `resolvent A`.
- `PaperLib.ContinuousLinearMap.commute_invResolvent`,
  `PaperLib.ContinuousLinearMap.commute_invResolvent_invResolvent`,
  `PaperLib.ContinuousLinearMap.invResolvent_sub_one`,
  `PaperLib.ContinuousLinearMap.invResolvent_sub_invResolvent`: algebraic commutation and resolvent
  identities.
- `PaperLib.ContinuousLinearMap.ball_zero_one_subset_invResolventDomain`,
  `PaperLib.ContinuousLinearMap.hasSum_smul_pow_invResolvent`,
  `PaperLib.ContinuousLinearMap.opNorm_invResolvent_le_one`,
  `PaperLib.ContinuousLinearMap.opNorm_invResolvent_sub_one_le`,
  `PaperLib.ContinuousLinearMap.hasFPowerSeriesOnBall_invResolvent_zero`,
  `PaperLib.ContinuousLinearMap.hasFPowerSeriesOnBall_invResolvent`,
  `PaperLib.ContinuousLinearMap.analyticOnNhd_invResolvent_ball_zero_one`: Neumann series
  convergence, unit-ball bounds, and analyticity on `Metric.ball 0 1` under power-contractivity.
- `PaperLib.ContinuousLinearMap.hasDerivAt_invResolvent`,
  `PaperLib.ContinuousLinearMap.differentiableOn_invResolvent`,
  `PaperLib.ContinuousLinearMap.iteratedDeriv_invResolvent`,
  `PaperLib.ContinuousLinearMap.hasSum_iteratedDeriv_invResolvent`: higher derivative formula on
  `invResolventDomain A` and termwise differentiation on `Metric.ball 0 1`.
- `PaperLib.ContinuousLinearMap.invResolvent_sub_one_pow_succ`,
  `PaperLib.ContinuousLinearMap.invResolvent_sub_one_pow_succ_eq_iteratedDeriv`,
  `PaperLib.ContinuousLinearMap.hasSum_choose_smul_pow_invResolvent_sub_one_pow_succ`: algebraic
  power identities and Cauchy-product binomial expansion of `(invResolvent A μ - 1) ^ (m + 1)`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS 12 (1962), 69–85. DOI: `10.1007/BF02684276`.
* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002.
  DOI: `10.1007/978-3-662-04728-6`.
* A. M. Robert, *A Course in p-adic Analysis*, Springer, 2000.
  DOI: `10.1007/978-1-4757-3254-2`.
-/

public section

open ContinuousLinearMap Filter Topology
open scoped PaperLib.ContinuousLinearMap ENNReal

namespace PaperLib.ContinuousLinearMap

section BasicResolvent

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Domain `{μ : 𝕜 | IsUnit (1 - μ • A)}` where `1 - μ • A` is invertible in `E →L[𝕜] E`. -/
def invResolventDomain (A : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | IsUnit (1 - μ • A)}

/-- Membership characterization for `invResolventDomain A`. -/
@[simp]
theorem mem_invResolventDomain_iff (A : E →L[𝕜] E) (μ : 𝕜) :
    μ ∈ invResolventDomain A ↔ IsUnit (1 - μ • A) :=
  Iff.rfl

/-- `0` always belongs to `invResolventDomain A`. -/
theorem zero_mem_invResolventDomain (A : E →L[𝕜] E) : (0 : 𝕜) ∈ invResolventDomain A := by
  simp [invResolventDomain]

/-- Inverse-parameter resolvent `R(μ, A) = Ring.inverse (1 - μ • A)` on `E →L[𝕜] E`. -/
noncomputable def invResolvent (A : E →L[𝕜] E) (μ : 𝕜) : E →L[𝕜] E :=
  Ring.inverse (1 - μ • A)

/-- Definitional unfolding of `invResolvent`. -/
theorem invResolvent_def (A : E →L[𝕜] E) (μ : 𝕜) :
    invResolvent A μ = Ring.inverse (1 - μ • A) := by
  rw [invResolvent]

/-- At `μ = 0`, `invResolvent A 0 = 1`. -/
@[simp]
theorem invResolvent_zero (A : E →L[𝕜] E) : invResolvent A 0 = 1 := by
  simp [invResolvent]

/-- `invResolvent A μ` is a unit whenever `μ ∈ invResolventDomain A`. -/
theorem isUnit_invResolvent {A : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ∈ invResolventDomain A) :
    IsUnit (invResolvent A μ) := by
  rw [mem_invResolventDomain_iff] at hμ
  rw [invResolvent_def, ← hμ.unit_spec, Ring.inverse_unit]
  exact hμ.unit⁻¹.isUnit

/-- Left inverse identity `(1 - μ • A) * invResolvent A μ = 1` on `invResolventDomain A`. -/
@[simp]
theorem one_sub_smul_mul_invResolvent {A : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ∈ invResolventDomain A) :
    (1 - μ • A) * invResolvent A μ = 1 := by
  rw [mem_invResolventDomain_iff] at hμ
  rw [invResolvent_def]
  exact Ring.mul_inverse_cancel _ hμ

/-- Right inverse identity `invResolvent A μ * (1 - μ • A) = 1` on `invResolventDomain A`. -/
@[simp]
theorem invResolvent_mul_one_sub_smul {A : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ∈ invResolventDomain A) :
    invResolvent A μ * (1 - μ • A) = 1 := by
  rw [mem_invResolventDomain_iff] at hμ
  rw [invResolvent_def]
  exact Ring.inverse_mul_cancel _ hμ

/-- For `μ ≠ 0`, `μ ∈ invResolventDomain A` iff `μ⁻¹ ∈ resolventSet 𝕜 A`. -/
theorem mem_invResolventDomain_iff_inv_mem_resolventSet (A : E →L[𝕜] E) {μ : 𝕜} (hμ : μ ≠ 0) :
    μ ∈ invResolventDomain A ↔ μ⁻¹ ∈ resolventSet 𝕜 A := by
  rw [mem_invResolventDomain_iff, spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one]
  have heq : 1 - μ • A = μ • (μ⁻¹ • (1 : E →L[𝕜] E) - A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  rw [heq]
  constructor
  · intro h
    have h1 := IsUnit.smul (Units.mk0 μ⁻¹ (inv_ne_zero hμ)) h
    simpa [smul_smul, inv_mul_cancel₀ hμ] using h1
  · intro h
    exact IsUnit.smul (Units.mk0 μ hμ) h

/-- For `μ ≠ 0`, `invResolvent A μ = μ⁻¹ • resolvent A μ⁻¹`. -/
theorem invResolvent_eq_smul_resolvent (A : E →L[𝕜] E) {μ : 𝕜} (hμ : μ ≠ 0) :
    invResolvent A μ = μ⁻¹ • resolvent A μ⁻¹ := by
  rw [invResolvent_def, resolvent]
  have heq : 1 - μ • A = μ • (algebraMap 𝕜 (E →L[𝕜] E) μ⁻¹ - A) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  rw [heq]
  by_cases hunit : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) μ⁻¹ - A)
  · have hmulUnit : IsUnit (μ • (algebraMap 𝕜 (E →L[𝕜] E) μ⁻¹ - A)) :=
      IsUnit.smul (Units.mk0 μ hμ) hunit
    refine hmulUnit.mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ hmulUnit, smul_mul_smul_comm, mul_inv_cancel₀ hμ, one_smul,
      Ring.mul_inverse_cancel _ hunit]
  · have hnot : ¬ IsUnit (μ • (algebraMap 𝕜 (E →L[𝕜] E) μ⁻¹ - A)) := by
      intro hu
      apply hunit
      have h1 := IsUnit.smul (Units.mk0 μ⁻¹ (inv_ne_zero hμ)) hu
      simpa [smul_smul, inv_mul_cancel₀ hμ] using h1
    rw [Ring.inverse_non_unit _ hnot, Ring.inverse_non_unit _ hunit, smul_zero]

/-- `invResolvent A μ` commutes with `A` for `μ ∈ invResolventDomain A`. -/
theorem commute_invResolvent {A : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ∈ invResolventDomain A) :
    Commute (invResolvent A μ) A := by
  have hcomm : Commute (1 - μ • A) A := by
    rw [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  calc
    invResolvent A μ * A = invResolvent A μ * (A * ((1 - μ • A) * invResolvent A μ)) := by
      rw [one_sub_smul_mul_invResolvent hμ, mul_one]
    _ = invResolvent A μ * ((A * (1 - μ • A)) * invResolvent A μ) := by rw [mul_assoc A]
    _ = invResolvent A μ * (((1 - μ • A) * A) * invResolvent A μ) := by rw [hcomm.symm.eq]
    _ = (invResolvent A μ * (1 - μ • A)) * (A * invResolvent A μ) := by
      simp only [mul_assoc]
    _ = A * invResolvent A μ := by rw [invResolvent_mul_one_sub_smul hμ, one_mul]

/-- Resolvents at two points `μ, ν ∈ invResolventDomain A` commute with each other. -/
theorem commute_invResolvent_invResolvent {A : E →L[𝕜] E} {μ ν : 𝕜}
    (hμ : μ ∈ invResolventDomain A) (hν : ν ∈ invResolventDomain A) :
    Commute (invResolvent A μ) (invResolvent A ν) := by
  have hcomm : Commute (invResolvent A μ) (1 - ν • A) := by
    rw [Commute, SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      (commute_invResolvent hμ).eq]
  calc
    invResolvent A μ * invResolvent A ν
      = (invResolvent A ν * (1 - ν • A)) * (invResolvent A μ * invResolvent A ν) := by
        rw [invResolvent_mul_one_sub_smul hν, one_mul]
    _ = invResolvent A ν * (((1 - ν • A) * invResolvent A μ) * invResolvent A ν) := by
        simp only [mul_assoc]
    _ = invResolvent A ν * ((invResolvent A μ * (1 - ν • A)) * invResolvent A ν) := by
        rw [hcomm.symm.eq]
    _ = invResolvent A ν * (invResolvent A μ * ((1 - ν • A) * invResolvent A ν)) := by
        rw [mul_assoc (invResolvent A μ)]
    _ = invResolvent A ν * invResolvent A μ := by
        rw [one_sub_smul_mul_invResolvent hν, mul_one]

/-- Algebraic difference identity `invResolvent A μ - 1 = μ • (A * invResolvent A μ)`. -/
theorem invResolvent_sub_one {A : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ∈ invResolventDomain A) :
    invResolvent A μ - 1 = μ • (A * invResolvent A μ) := by
  calc
    invResolvent A μ - 1
      = invResolvent A μ - (1 - μ • A) * invResolvent A μ := by
        rw [one_sub_smul_mul_invResolvent hμ]
    _ = (1 - (1 - μ • A)) * invResolvent A μ := by
        nth_rw 1 [← one_mul (invResolvent A μ)]
        rw [← sub_mul]
    _ = (μ • A) * invResolvent A μ := by rw [sub_sub_cancel]
    _ = μ • (A * invResolvent A μ) := smul_mul_assoc μ A _

/-- Variant of `invResolvent_sub_one` with `invResolvent A μ` on the left. -/
theorem invResolvent_sub_one_right {A : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ∈ invResolventDomain A) :
    invResolvent A μ - 1 = μ • (invResolvent A μ * A) := by
  rw [invResolvent_sub_one hμ, (commute_invResolvent hμ).eq]

/-- Algebraic resolvent identity
`invResolvent A ν - invResolvent A μ = (ν - μ) • (A * invResolvent A ν * invResolvent A μ)`. -/
theorem invResolvent_sub_invResolvent {A : E →L[𝕜] E} {μ ν : 𝕜}
    (hμ : μ ∈ invResolventDomain A) (hν : ν ∈ invResolventDomain A) :
    invResolvent A ν - invResolvent A μ =
      (ν - μ) • (A * invResolvent A ν * invResolvent A μ) := by
  have hdiff : (1 - μ • A) - (1 - ν • A) = (ν - μ) • A := by
    rw [sub_smul, sub_sub_sub_cancel_left]
  calc
    invResolvent A ν - invResolvent A μ
      = invResolvent A ν * ((1 - μ • A) * invResolvent A μ) -
          (invResolvent A ν * (1 - ν • A)) * invResolvent A μ := by
        rw [one_sub_smul_mul_invResolvent hμ, invResolvent_mul_one_sub_smul hν, mul_one, one_mul]
    _ = invResolvent A ν * ((1 - μ • A) - (1 - ν • A)) * invResolvent A μ := by
        simp only [mul_assoc, mul_sub, sub_mul]
    _ = invResolvent A ν * ((ν - μ) • A) * invResolvent A μ := by rw [hdiff]
    _ = (ν - μ) • (invResolvent A ν * A * invResolvent A μ) := by
        rw [mul_smul_comm, smul_mul_assoc]
    _ = (ν - μ) • (A * invResolvent A ν * invResolvent A μ) := by
        rw [(commute_invResolvent hν).eq]

/-- One-step shift relation `(1 - μ₀ • A) * (1 - h • (A * invResolvent A μ₀)) = 1 - (μ₀ + h) • A`
for `μ₀ ∈ invResolventDomain A`. -/
private theorem one_sub_smul_mul_one_sub_smul {A : E →L[𝕜] E} {μ₀ : 𝕜}
    (hμ₀ : μ₀ ∈ invResolventDomain A) (h : 𝕜) :
    (1 - μ₀ • A) * (1 - h • (A * invResolvent A μ₀)) = 1 - (μ₀ + h) • A := by
  calc
    (1 - μ₀ • A) * (1 - h • (A * invResolvent A μ₀))
      = (1 - μ₀ • A) - h • ((1 - μ₀ • A) * (invResolvent A μ₀ * A)) := by
        rw [mul_sub, mul_one, mul_smul_comm, (commute_invResolvent hμ₀).eq]
    _ = (1 - μ₀ • A) - h • (((1 - μ₀ • A) * invResolvent A μ₀) * A) := by
        rw [mul_assoc (1 - μ₀ • A)]
    _ = (1 - μ₀ • A) - h • A := by rw [one_sub_smul_mul_invResolvent hμ₀, one_mul]
    _ = 1 - (μ₀ + h) • A := by rw [add_smul, sub_sub]

end BasicResolvent

section ResolventDeriv

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- `invResolventDomain A` is an open subset of `𝕜` when `E` is complete. -/
theorem isOpen_invResolventDomain (A : E →L[𝕜] E) : IsOpen (invResolventDomain A) := by
  have hcont : Continuous fun μ : 𝕜 ↦ 1 - μ • A :=
    continuous_const.sub (continuous_id.smul continuous_const)
  exact Units.isOpen.preimage hcont

/-- First derivative of `invResolvent A` at `μ ∈ invResolventDomain A`:
`HasDerivAt (invResolvent A) (A * invResolvent A μ ^ 2) μ`. -/
theorem hasDerivAt_invResolvent {A : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ∈ invResolventDomain A) :
    HasDerivAt (invResolvent A) (A * invResolvent A μ ^ 2) μ := by
  have hmem : IsUnit (1 - μ • A) := (mem_invResolventDomain_iff A μ).mp hμ
  have hInv := (hasFDerivAt_ringInverse (𝕜 := 𝕜) hmem.unit).comp_hasDerivAt μ
    ((hasDerivAt_id μ).smul_const A |>.const_sub 1)
  have hinv_eq : (↑hmem.unit⁻¹ : E →L[𝕜] E) = invResolvent A μ := by
    calc
      (↑hmem.unit⁻¹ : E →L[𝕜] E) = Ring.inverse (↑hmem.unit : E →L[𝕜] E) :=
        (Ring.inverse_unit hmem.unit).symm
      _ = invResolvent A μ := by rw [hmem.unit_spec, invResolvent_def]
  have hcomm : invResolvent A μ * A * invResolvent A μ = A * invResolvent A μ ^ 2 := by
    rw [(commute_invResolvent hμ).eq, mul_assoc, pow_two]
  have hderiv :
      (-((ContinuousLinearMap.mulLeftRight 𝕜 (E →L[𝕜] E) ↑hmem.unit⁻¹) ↑hmem.unit⁻¹))
          (-((1 : 𝕜) • A)) =
        A * invResolvent A μ ^ 2 := by
    rw [neg_apply, one_smul, map_neg, neg_neg, mulLeftRight_apply, hinv_eq, hcomm]
  have hfn : (Ring.inverse ∘ fun x : 𝕜 ↦ 1 - id x • A) = invResolvent A := by
    ext x
    simp [invResolvent_def]
  rw [hfn] at hInv
  exact hderiv ▸ hInv

/-- Differentiability of `invResolvent A` on `invResolventDomain A`. -/
theorem differentiableOn_invResolvent (A : E →L[𝕜] E) :
    DifferentiableOn 𝕜 (invResolvent A) (invResolventDomain A) := fun _ hμ ↦
  (hasDerivAt_invResolvent hμ).differentiableAt.differentiableWithinAt

/-- Derivative of integer powers `(invResolvent A ·) ^ k` on `invResolventDomain A`. -/
private theorem hasDerivAt_invResolvent_pow {A : E →L[𝕜] E} {μ : 𝕜}
    (hμ : μ ∈ invResolventDomain A) (k : ℕ) :
    HasDerivAt (fun z ↦ invResolvent A z ^ k)
      ((k : 𝕜) • (A * invResolvent A μ ^ (k + 1))) μ := by
  induction k with
  | zero => simp [hasDerivAt_const]
  | succ k ih =>
    have hmul :
        HasDerivAt (fun z ↦ invResolvent A z ^ k * invResolvent A z)
          (((k : 𝕜) • (A * invResolvent A μ ^ (k + 1))) * invResolvent A μ +
            invResolvent A μ ^ k * (A * invResolvent A μ ^ 2)) μ :=
      ih.mul (hasDerivAt_invResolvent hμ)
    have hrhs :
        ((k : 𝕜) • (A * invResolvent A μ ^ (k + 1))) * invResolvent A μ +
            invResolvent A μ ^ k * (A * invResolvent A μ ^ 2) =
          ((k + 1 : ℕ) : 𝕜) • (A * invResolvent A μ ^ (k + 2)) := by
      have hcommk : invResolvent A μ ^ k * A = A * invResolvent A μ ^ k :=
        (commute_invResolvent hμ).pow_left k |>.eq
      calc
        ((k : 𝕜) • (A * invResolvent A μ ^ (k + 1))) * invResolvent A μ +
            invResolvent A μ ^ k * (A * invResolvent A μ ^ 2)
          = (k : 𝕜) • (A * invResolvent A μ ^ (k + 2)) +
              (invResolvent A μ ^ k * A) * invResolvent A μ ^ 2 := by
            rw [smul_mul_assoc, mul_assoc A, ← pow_succ, mul_assoc]
        _ = (k : 𝕜) • (A * invResolvent A μ ^ (k + 2)) +
              (A * invResolvent A μ ^ k) * invResolvent A μ ^ 2 := by rw [hcommk]
        _ = (k : 𝕜) • (A * invResolvent A μ ^ (k + 2)) + A * invResolvent A μ ^ (k + 2) := by
            rw [mul_assoc A, ← pow_add]
        _ = ((k + 1 : ℕ) : 𝕜) • (A * invResolvent A μ ^ (k + 2)) := by
            rw [Nat.cast_succ, add_smul, one_smul]
    have hpow : (fun z ↦ invResolvent A z ^ (k + 1)) =
        fun z ↦ invResolvent A z ^ k * invResolvent A z := by
      ext z; rw [pow_succ]
    rw [hpow, ← hrhs]
    exact hmul

/-- Higher derivative formula for `invResolvent A` on `invResolventDomain A`:
`iteratedDeriv m (invResolvent A) μ = m! • (A ^ m * invResolvent A μ ^ (m + 1))`. -/
theorem iteratedDeriv_invResolvent {A : E →L[𝕜] E} {μ : 𝕜}
    (hμ : μ ∈ invResolventDomain A) (m : ℕ) :
    iteratedDeriv m (invResolvent A) μ =
      (m.factorial : 𝕜) • (A ^ m * invResolvent A μ ^ (m + 1)) := by
  induction m generalizing μ with
  | zero => simp
  | succ m ih =>
    have hnhds : invResolventDomain A ∈ 𝓝 μ := (isOpen_invResolventDomain A).mem_nhds hμ
    have heq :
        iteratedDeriv m (invResolvent A) =ᶠ[𝓝 μ]
          fun z ↦ (m.factorial : 𝕜) • (A ^ m * invResolvent A z ^ (m + 1)) :=
      Eventually.mono hnhds fun z hz ↦ ih hz
    have hderiv_rhs :
        HasDerivAt (fun z ↦ (m.factorial : 𝕜) • (A ^ m * invResolvent A z ^ (m + 1)))
          (((m + 1).factorial : 𝕜) • (A ^ (m + 1) * invResolvent A μ ^ (m + 2))) μ := by
      have h1 := ((hasDerivAt_invResolvent_pow hμ (m + 1)).const_mul (A ^ m)).const_smul
        (m.factorial : 𝕜)
      have hrhs :
          (m.factorial : 𝕜) • (A ^ m * ((m + 1 : ℕ) : 𝕜) • (A * invResolvent A μ ^ (m + 2))) =
            ((m + 1).factorial : 𝕜) • (A ^ (m + 1) * invResolvent A μ ^ (m + 2)) := by
        rw [mul_smul_comm, smul_smul, ← mul_assoc (A ^ m), ← pow_succ, Nat.factorial_succ,
          Nat.cast_mul, mul_comm (m.factorial : 𝕜)]
      rwa [hrhs] at h1
    rw [iteratedDeriv_succ, heq.deriv_eq, hderiv_rhs.deriv]

end ResolventDeriv

section UltrametricSeries

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Helper: summability of the Neumann series `∑ j, μ ^ j • A ^ j` when `‖A ^ m‖ ≤ 1` and
`‖μ‖ < 1`. -/
private theorem summable_smul_pow_of_opNorm_pow_le_one {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) {μ : 𝕜} (hμ : ‖μ‖ < 1) :
    Summable fun j : ℕ ↦ ‖μ ^ j • A ^ j‖ := by
  refine (summable_geometric_of_lt_one (norm_nonneg μ) hμ).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, pow_zero, one_smul, pow_zero, one_def]
    exact norm_id_le
  · rw [norm_smul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg μ) j) (hA j hj)

/-- Helper: norm bound on the terms of the `m`-th termwise differentiated Neumann series on
`Metric.ball 0 1`. -/
private theorem opNorm_derivNeumannTerm_le [IsUltrametricDist 𝕜] {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) (m j : ℕ) (μ : 𝕜) :
    ‖((m.factorial * (j + m).choose m : ℕ) : 𝕜) • μ ^ j • A ^ (j + m)‖ ≤ ‖μ‖ ^ j := by
  rw [norm_smul, norm_smul, norm_pow]
  have hcast : ‖((m.factorial * (j + m).choose m : ℕ) : 𝕜)‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one 𝕜 _
  have hpow : ‖A ^ (j + m)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos (j + m) with h0 | hpos
    · rw [h0, pow_zero, one_def]
      exact norm_id_le
    · exact hA (j + m) hpos
  calc
    ‖((m.factorial * (j + m).choose m : ℕ) : 𝕜)‖ * (‖μ‖ ^ j * ‖A ^ (j + m)‖)
      ≤ 1 * (‖μ‖ ^ j * 1) :=
        mul_le_mul hcast (mul_le_mul_of_nonneg_left hpow (pow_nonneg (norm_nonneg μ) j))
          (by positivity) zero_le_one
    _ = ‖μ‖ ^ j := by simp

end UltrametricSeries

section CompleteNormed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- When `‖A ^ m‖ ≤ 1` for all `m ≥ 1`, every `μ ∈ Metric.ball 0 1` lies in
`invResolventDomain A`. -/
theorem ball_zero_one_subset_invResolventDomain {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) :
    Metric.ball (0 : 𝕜) 1 ⊆ invResolventDomain A := by
  intro μ hμ
  rw [Metric.mem_ball, dist_zero_right] at hμ
  have hsn : Summable fun j : ℕ ↦ ‖μ ^ j • A ^ j‖ :=
    summable_smul_pow_of_opNorm_pow_le_one hA hμ
  have hs : Summable fun j : ℕ ↦ μ ^ j • A ^ j := hsn.of_norm
  set S : E →L[𝕜] E := ∑' j : ℕ, μ ^ j • A ^ j
  have hmul : HasSum (fun j : ℕ ↦ (1 - μ • A) * (μ ^ j • A ^ j)) ((1 - μ • A) * S) :=
    hs.hasSum.mul_left (1 - μ • A)
  have hshift :
      (fun j : ℕ ↦ (1 - μ • A) * (μ ^ j • A ^ j)) =
        fun j : ℕ ↦ μ ^ j • A ^ j - μ ^ (j + 1) • A ^ (j + 1) := by
    ext j
    rw [sub_mul, one_mul, smul_mul_smul_comm, ← pow_succ', ← pow_succ']
  rw [hshift] at hmul
  have hterm : Tendsto (fun j : ℕ ↦ μ ^ j • A ^ j) atTop (𝓝 0) :=
    hs.tendsto_atTop_zero
  have ht :
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        (μ ^ j • A ^ j - μ ^ (j + 1) • A ^ (j + 1))) atTop (𝓝 1) := by
    have hpart : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, (μ ^ j • A ^ j - μ ^ (j + 1) • A ^ (j + 1)) =
          1 - μ ^ n • A ^ n := by
      intro n
      simpa using Finset.sum_range_sub' (fun j ↦ μ ^ j • A ^ j) n
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hterm
  have hleft : (1 - μ • A) * S = 1 := tendsto_nhds_unique hmul.tendsto_sum_nat ht
  have hright : S * (1 - μ • A) = 1 := by
    have hcomm : Commute (1 - μ • A) S := by
      refine Commute.tsum_right _ fun j ↦ ?_
      rw [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, (Commute.pow_self A j).eq]
    rw [← hcomm.eq, hleft]
  rw [mem_invResolventDomain_iff]
  exact ⟨⟨1 - μ • A, S, hleft, hright⟩, rfl⟩

/-- When `‖A ^ m‖ ≤ 1` for all `m ≥ 1`, the Neumann series `∑' j, μ ^ j • A ^ j` converges to
`invResolvent A μ` on `Metric.ball 0 1`. -/
theorem hasSum_smul_pow_invResolvent {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) {μ : 𝕜} (hμ : μ ∈ Metric.ball 0 1) :
    HasSum (fun j : ℕ ↦ μ ^ j • A ^ j) (invResolvent A μ) := by
  have hmem : μ ∈ invResolventDomain A := ball_zero_one_subset_invResolventDomain hA hμ
  rw [Metric.mem_ball, dist_zero_right] at hμ
  have hs : Summable fun j : ℕ ↦ μ ^ j • A ^ j :=
    (summable_smul_pow_of_opNorm_pow_le_one hA hμ).of_norm
  set S : E →L[𝕜] E := ∑' j : ℕ, μ ^ j • A ^ j
  have hmul : HasSum (fun j : ℕ ↦ (1 - μ • A) * (μ ^ j • A ^ j)) ((1 - μ • A) * S) :=
    hs.hasSum.mul_left (1 - μ • A)
  have hshift :
      (fun j : ℕ ↦ (1 - μ • A) * (μ ^ j • A ^ j)) =
        fun j : ℕ ↦ μ ^ j • A ^ j - μ ^ (j + 1) • A ^ (j + 1) := by
    ext j
    rw [sub_mul, one_mul, smul_mul_smul_comm, ← pow_succ', ← pow_succ']
  rw [hshift] at hmul
  have hleft : (1 - μ • A) * S = 1 := by
    have ht :
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
          (μ ^ j • A ^ j - μ ^ (j + 1) • A ^ (j + 1))) atTop (𝓝 1) := by
      have hpart : ∀ n : ℕ,
          ∑ j ∈ Finset.range n, (μ ^ j • A ^ j - μ ^ (j + 1) • A ^ (j + 1)) =
            1 - μ ^ n • A ^ n := by
        intro n
        simpa using Finset.sum_range_sub' (fun j ↦ μ ^ j • A ^ j) n
      simp_rw [hpart]
      simpa using tendsto_const_nhds.sub hs.tendsto_atTop_zero
    exact tendsto_nhds_unique hmul.tendsto_sum_nat ht
  have hSeq : S = invResolvent A μ := by
    calc
      S = (invResolvent A μ * (1 - μ • A)) * S := by
        rw [invResolvent_mul_one_sub_smul hmem, one_mul]
      _ = invResolvent A μ * ((1 - μ • A) * S) := mul_assoc _ _ _
      _ = invResolvent A μ := by rw [hleft, mul_one]
  simpa only [← hSeq] using hs.hasSum

/-- On `Metric.ball 0 1`, `‖invResolvent A μ‖ ≤ 1` when `‖A ^ m‖ ≤ 1` for all `m ≥ 1`. -/
theorem opNorm_invResolvent_le_one [IsUltrametricDist E] {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) {μ : 𝕜} (hμ : μ ∈ Metric.ball 0 1) :
    ‖invResolvent A μ‖ ≤ 1 := by
  have hs := hasSum_smul_pow_invResolvent hA hμ
  rw [← hs.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun j ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, pow_zero, one_smul, one_def]
    exact norm_id_le
  · rw [Metric.mem_ball, dist_zero_right] at hμ
    rw [norm_smul, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg μ) j) (hA j hj)).trans
      (pow_le_one₀ (norm_nonneg μ) hμ.le)

/-- On `Metric.ball 0 1`, `‖invResolvent A μ - 1‖ ≤ ‖μ‖` when `‖A ^ m‖ ≤ 1` for all `m ≥ 1`. -/
theorem opNorm_invResolvent_sub_one_le [IsUltrametricDist E] {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) {μ : 𝕜} (hμ : μ ∈ Metric.ball 0 1) :
    ‖invResolvent A μ - 1‖ ≤ ‖μ‖ := by
  have hmem := ball_zero_one_subset_invResolventDomain hA hμ
  rw [invResolvent_sub_one hmem, norm_smul]
  calc
    ‖μ‖ * ‖A * invResolvent A μ‖
      ≤ ‖μ‖ * (‖A‖ * ‖invResolvent A μ‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖μ‖ * (1 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul (hA 1 le_rfl)
          (opNorm_invResolvent_le_one hA hμ) (norm_nonneg _) zero_le_one
    _ = ‖μ‖ := by simp

end CompleteNormed

section UltrametricComplete

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [IsUltrametricDist E]

omit [IsUltrametricDist 𝕜] in
/-- Power series expansion of `invResolvent A` around `0` on `Metric.eball 0 1` under
power-contractivity. -/
theorem hasFPowerSeriesOnBall_invResolvent_zero {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) :
    HasFPowerSeriesOnBall (invResolvent A)
      (fun n : ℕ ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n) (A ^ n)) 0 1 where
  r_le := FormalMultilinearSeries.le_radius_of_bound _ (max 1 ‖(1 : E →L[𝕜] E)‖) (r := 1)
    fun n ↦ by
      rw [ContinuousMultilinearMap.norm_mkPiRing, NNReal.coe_one, one_pow, mul_one]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (hA n hn).trans (le_max_left _ _)
  r_pos := one_pos
  hasSum {y} hy := by
    rw [zero_add]
    have hyb : y ∈ Metric.ball (0 : 𝕜) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_eball, edist_zero_right] at hy
      rw [← coe_nnNorm, ← NNReal.coe_one, NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe,
        ENNReal.coe_one]
      exact hy
    simpa [ContinuousMultilinearMap.mkPiRing_apply] using hasSum_smul_pow_invResolvent hA hyb

/-- Power series expansion of `invResolvent A` around any `μ₀ ∈ Metric.ball 0 1` with radius `1`:
`invResolvent A (μ₀ + h) = ∑' n, h ^ n • (A ^ n * invResolvent A μ₀ ^ (n + 1))`. -/
theorem hasFPowerSeriesOnBall_invResolvent {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) {μ₀ : 𝕜} (hμ₀ : μ₀ ∈ Metric.ball 0 1) :
    HasFPowerSeriesOnBall (invResolvent A)
      (fun n : ℕ ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n)
        (A ^ n * invResolvent A μ₀ ^ (n + 1))) μ₀ 1 := by
  have hmem0 : μ₀ ∈ invResolventDomain A := ball_zero_one_subset_invResolventDomain hA hμ₀
  set B : E →L[𝕜] E := A * invResolvent A μ₀
  have hBpow : ∀ m : ℕ, B ^ m = A ^ m * invResolvent A μ₀ ^ m := fun m ↦
    (commute_invResolvent hmem0).symm.mul_pow m
  have hB : ∀ m : ℕ, 1 ≤ m → ‖B ^ m‖ ≤ 1 := by
    intro m hm
    rw [hBpow m]
    calc
      ‖A ^ m * invResolvent A μ₀ ^ m‖ ≤ ‖A ^ m‖ * ‖invResolvent A μ₀ ^ m‖ := norm_mul_le _ _
      _ ≤ 1 * 1 ^ m := by
          refine mul_le_mul (hA m hm) ?_ (norm_nonneg _) zero_le_one
          exact (norm_pow_le' (invResolvent A μ₀) hm).trans
            (pow_le_pow_left₀ (norm_nonneg _) (opNorm_invResolvent_le_one hA hμ₀) m)
      _ = 1 := by simp
  have hserB := hasFPowerSeriesOnBall_invResolvent_zero hB
  refine ⟨?_, one_pos, fun {h} hh ↦ ?_⟩
  · exact FormalMultilinearSeries.le_radius_of_bound _ (max 1 ‖(1 : E →L[𝕜] E)‖) (r := 1)
      fun n ↦ by
        rw [ContinuousMultilinearMap.norm_mkPiRing, NNReal.coe_one, one_pow, mul_one]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using (opNorm_invResolvent_le_one hA hμ₀).trans (le_max_left 1 ‖(1 : E →L[𝕜] E)‖)
        · have hBn : ‖A ^ n * invResolvent A μ₀ ^ (n + 1)‖ ≤ 1 := by
            rw [pow_succ, ← mul_assoc, ← hBpow n]
            exact (norm_mul_le _ _).trans
              ((mul_le_of_le_one_left (norm_nonneg _) (hB n hn)).trans
                (opNorm_invResolvent_le_one hA hμ₀))
          exact hBn.trans (le_max_left _ _)
  · have hhb : h ∈ Metric.ball (0 : 𝕜) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_eball, edist_zero_right] at hh
      rw [← coe_nnNorm, ← NNReal.coe_one, NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe,
        ENNReal.coe_one]
      exact hh
    have hμ₀h : μ₀ + h ∈ Metric.ball (0 : 𝕜) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hμ₀ hhb ⊢
      exact (IsUltrametricDist.norm_add_le_max μ₀ h).trans_lt (max_lt hμ₀ hhb)
    have hmem_sum : μ₀ + h ∈ invResolventDomain A :=
      ball_zero_one_subset_invResolventDomain hA hμ₀h
    have hmem_B : h ∈ invResolventDomain B := ball_zero_one_subset_invResolventDomain hB hhb
    have hprod_id :
        (1 - (μ₀ + h) • A) * (invResolvent B h * invResolvent A μ₀) = 1 := by
      calc
        (1 - (μ₀ + h) • A) * (invResolvent B h * invResolvent A μ₀)
          = ((1 - μ₀ • A) * (1 - h • B)) * (invResolvent B h * invResolvent A μ₀) := by
            rw [one_sub_smul_mul_one_sub_smul hmem0 h]
        _ = (1 - μ₀ • A) * (((1 - h • B) * invResolvent B h) * invResolvent A μ₀) := by
            simp only [mul_assoc]
        _ = (1 - μ₀ • A) * invResolvent A μ₀ := by
            rw [one_sub_smul_mul_invResolvent hmem_B, one_mul]
        _ = 1 := one_sub_smul_mul_invResolvent hmem0
    have hR_eq : invResolvent B h * invResolvent A μ₀ = invResolvent A (μ₀ + h) := by
      calc
        invResolvent B h * invResolvent A μ₀
          = (invResolvent A (μ₀ + h) * (1 - (μ₀ + h) • A)) *
              (invResolvent B h * invResolvent A μ₀) := by
            rw [invResolvent_mul_one_sub_smul hmem_sum, one_mul]
        _ = invResolvent A (μ₀ + h) *
              ((1 - (μ₀ + h) • A) * (invResolvent B h * invResolvent A μ₀)) := by
            simp only [mul_assoc]
        _ = invResolvent A (μ₀ + h) := by rw [hprod_id, mul_one]
    have hsumB := (hserB.hasSum hh).mul_right (invResolvent A μ₀)
    rw [zero_add, hR_eq] at hsumB
    refine hsumB.congr_fun fun n ↦ ?_
    simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [smul_mul_assoc, hBpow n, pow_succ (invResolvent A μ₀) n, mul_assoc]

/-- `invResolvent A` is analytic on `Metric.ball 0 1` whenever `‖A ^ m‖ ≤ 1` for all `m ≥ 1`. -/
theorem analyticOnNhd_invResolvent_ball_zero_one {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) :
    AnalyticOnNhd 𝕜 (invResolvent A) (Metric.ball 0 1) := fun _ hμ₀ ↦
  ⟨_, ⟨_, hasFPowerSeriesOnBall_invResolvent hA hμ₀⟩⟩

/-- Helper: summability of the termwise `m`-th differentiated Neumann series on
`Metric.ball 0 1`. -/
private theorem summable_derivNeumannSeries {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) (m : ℕ) {μ : 𝕜} (hμ : μ ∈ Metric.ball 0 1) :
    Summable fun j : ℕ ↦
      ((m.factorial * (j + m).choose m : ℕ) : 𝕜) • μ ^ j • A ^ (j + m) := by
  rw [Metric.mem_ball, dist_zero_right] at hμ
  exact ((summable_geometric_of_lt_one (norm_nonneg μ) hμ).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun j ↦ opNorm_derivNeumannTerm_le hA m j μ)).of_norm

/-- Helper: sum of the termwise `m`-th differentiated Neumann series. -/
private noncomputable def derivNeumannSeries (A : E →L[𝕜] E) (m : ℕ) (μ : 𝕜) : E →L[𝕜] E :=
  ∑' j : ℕ, ((m.factorial * (j + m).choose m : ℕ) : 𝕜) • μ ^ j • A ^ (j + m)

private theorem derivNeumannCoeff_eq (m j : ℕ) :
    ((j + 1) * (m.factorial * (j + 1 + m).choose m)) =
      ((m + 1).factorial * (j + (m + 1)).choose (m + 1)) := by
  have hch : (j + 1 + m).choose m * (j + 1) = (j + 1 + m).choose (m + 1) * (m + 1) := by
    have h1 := Nat.choose_succ_right_eq (j + 1 + m) m
    have hsub : j + 1 + m - m = j + 1 := by omega
    rw [hsub] at h1
    exact h1.symm
  calc
    (j + 1) * (m.factorial * (j + 1 + m).choose m)
      = m.factorial * ((j + 1 + m).choose m * (j + 1)) := by ring
    _ = m.factorial * ((j + 1 + m).choose (m + 1) * (m + 1)) := by rw [hch]
    _ = (m + 1).factorial * (j + (m + 1)).choose (m + 1) := by
        rw [Nat.factorial_succ]
        have hidx : j + 1 + m = j + (m + 1) := by omega
        rw [hidx]
        ring

private theorem derivNeumann_bin_diff_eq' {𝕜 : Type*} [Field 𝕜] (μ h : 𝕜) (k : ℕ) (hne : h ≠ 0) :
    h⁻¹ * ((μ + h) ^ (k + 1) - μ ^ (k + 1)) - ((k + 1 : ℕ) : 𝕜) * μ ^ k =
      h * ∑ r ∈ Finset.range k, ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r := by
  have hpow : (μ + h) ^ (k + 1) = ∑ i ∈ Finset.range (k + 2),
      μ ^ (k + 1 - i) * h ^ i * ((k + 1).choose i : 𝕜) := by
    rw [add_pow μ h (k + 1), ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hik, Nat.choose_symm hik]
  rw [hpow, Finset.sum_range_succ', pow_zero, mul_one, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  rcases k with _ | k
  · simp [inv_mul_cancel₀ hne]
  · rw [Finset.sum_range_succ', Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_one,
      Nat.choose_one_right]
    have hsum :
        ∑ x ∈ Finset.range (k + 1),
            μ ^ (k + 1 + 1 - (x + 2)) * h ^ (x + 2) * ((k + 2).choose (x + 2) : 𝕜) =
          h ^ 2 * ∑ r ∈ Finset.range (k + 1),
            ((k + 2).choose (r + 2) : 𝕜) * μ ^ (k + 1 - (r + 1)) * h ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub : k + 1 + 1 - (r + 2) = k + 1 - (r + 1) := by omega
      rw [hsub, pow_add h r 2]
      ring
    rw [hsum, mul_add, ← mul_assoc h⁻¹ (h ^ 2), pow_two h, ← mul_assoc h⁻¹ h h,
      inv_mul_cancel₀ hne, one_mul]
    have hterm2 : h⁻¹ * (μ ^ (k + 1) * h * ((k + 1 + 1 : ℕ) : 𝕜)) =
        ((k + 1 + 1 : ℕ) : 𝕜) * μ ^ (k + 1) := by
      calc
        h⁻¹ * (μ ^ (k + 1) * h * ((k + 1 + 1 : ℕ) : 𝕜))
          = (h⁻¹ * h) * (μ ^ (k + 1) * ((k + 1 + 1 : ℕ) : 𝕜)) := by ring
        _ = ((k + 1 + 1 : ℕ) : 𝕜) * μ ^ (k + 1) := by
            rw [inv_mul_cancel₀ hne, one_mul, mul_comm]
    rw [hterm2, add_sub_cancel_right]

omit [IsUltrametricDist 𝕜] in
private theorem derivNeumann_bin_diff_eq (μ h : 𝕜) (k : ℕ) (hne : h ≠ 0) :
    h⁻¹ * ((μ + h) ^ (k + 1) - μ ^ (k + 1)) - ((k + 1 : ℕ) : 𝕜) * μ ^ k =
      h * ∑ r ∈ Finset.range k, ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r :=
  derivNeumann_bin_diff_eq' μ h k hne

private theorem hasDerivAt_derivNeumannSeries {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) (m : ℕ) {μ : 𝕜} (hμ : μ ∈ Metric.ball 0 1) :
    HasDerivAt (derivNeumannSeries A m) (derivNeumannSeries A (m + 1) μ) μ := by
  have hμ_norm : ‖μ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hμ
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  refine ⟨min (1 - ‖μ‖) ε, lt_min (sub_pos.mpr hμ_norm) hε, fun h hne hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < 1 := hh.trans_le ((min_le_left _ _).trans (by linarith [norm_nonneg μ]))
  have hμh : μ + h ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (IsUltrametricDist.norm_add_le_max μ h).trans_lt (max_lt hμ_norm hh1)
  have hs1 := summable_derivNeumannSeries hA m hμh
  have hs0 := summable_derivNeumannSeries hA m hμ
  have hs_sub := hs1.sub hs0
  have hs_diff : Summable fun j : ℕ ↦
      h⁻¹ • (((m.factorial * (j + m).choose m : ℕ) : 𝕜) • (μ + h) ^ j • A ^ (j + m) -
        ((m.factorial * (j + m).choose m : ℕ) : 𝕜) • μ ^ j • A ^ (j + m)) :=
    hs_sub.const_smul h⁻¹
  have hs_rhs : Summable fun j : ℕ ↦
      ((m.factorial * (j + 1 + m).choose m : ℕ) : 𝕜) •
        (((j + 1 : ℕ) : 𝕜) • μ ^ j • A ^ (j + 1 + m)) := by
    refine Summable.congr (summable_derivNeumannSeries hA (m + 1) hμ) fun j ↦ ?_
    have hidx : j + (m + 1) = j + 1 + m := by omega
    rw [hidx, smul_smul, smul_smul, ← Nat.cast_mul,
      mul_comm (m.factorial * (j + 1 + m).choose m) (j + 1), derivNeumannCoeff_eq m j]
    have hidx2 : j + 1 + m = j + (m + 1) := by omega
    rw [← hidx2, smul_smul]
  have hslope_eq :
      h⁻¹ • (derivNeumannSeries A m (μ + h) - derivNeumannSeries A m μ) =
        ∑' j : ℕ, h⁻¹ • (((m.factorial * (j + m).choose m : ℕ) : 𝕜) •
          (μ + h) ^ j • A ^ (j + m) -
          ((m.factorial * (j + m).choose m : ℕ) : 𝕜) • μ ^ j • A ^ (j + m)) := by
    rw [derivNeumannSeries, derivNeumannSeries, ← hs1.tsum_sub hs0, ← hs_sub.tsum_const_smul h⁻¹]
  have hrhs_eq :
      derivNeumannSeries A (m + 1) μ =
        ∑' j : ℕ, ((m.factorial * (j + 1 + m).choose m : ℕ) : 𝕜) •
          (((j + 1 : ℕ) : 𝕜) • μ ^ j • A ^ (j + 1 + m)) := by
    rw [derivNeumannSeries]
    refine tsum_congr fun j ↦ ?_
    have hidx : j + (m + 1) = j + 1 + m := by omega
    rw [hidx, smul_smul, smul_smul, ← Nat.cast_mul,
      mul_comm (m.factorial * (j + 1 + m).choose m) (j + 1), derivNeumannCoeff_eq m j]
    have hidx2 : j + 1 + m = j + (m + 1) := by omega
    rw [← hidx2, smul_smul]
  have hs_shift :
      ∑' j : ℕ, h⁻¹ • (((m.factorial * (j + m).choose m : ℕ) : 𝕜) •
          (μ + h) ^ j • A ^ (j + m) -
          ((m.factorial * (j + m).choose m : ℕ) : 𝕜) • μ ^ j • A ^ (j + m)) =
        ∑' k : ℕ, h⁻¹ • (((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) •
          (μ + h) ^ (k + 1) • A ^ (k + 1 + m) -
          ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) • μ ^ (k + 1) • A ^ (k + 1 + m)) := by
    rw [hs_diff.tsum_eq_zero_add]
    simp only [pow_zero, one_smul, sub_self, smul_zero, zero_add]
  have hs_diff_succ :
      Summable fun k : ℕ ↦
        h⁻¹ • (((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) •
          (μ + h) ^ (k + 1) • A ^ (k + 1 + m) -
          ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) • μ ^ (k + 1) • A ^ (k + 1 + m)) :=
    hs_diff.comp_injective Nat.succ_injective
  have hmem_neq : h ≠ 0 := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hne
  rw [dist_eq_norm, hslope_eq, hs_shift, hrhs_eq, ← hs_diff_succ.tsum_sub hs_rhs]
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg h) fun k ↦ ?_).trans_lt
    (hh.trans_le (min_le_right _ _))
  have hterm_eq :
      h⁻¹ • (((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) •
          (μ + h) ^ (k + 1) • A ^ (k + 1 + m) -
          ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) • μ ^ (k + 1) • A ^ (k + 1 + m)) -
        ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) •
          (((k + 1 : ℕ) : 𝕜) • μ ^ k • A ^ (k + 1 + m)) =
      h • ((∑ r ∈ Finset.range k,
        ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r) •
          (((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) • A ^ (k + 1 + m))) := by
    have hd := derivNeumann_bin_diff_eq μ h k hmem_neq
    have hcoeff :
        h⁻¹ * ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * (μ + h) ^ (k + 1) -
          h⁻¹ * ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * μ ^ (k + 1) -
          ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * ((k + 1 : ℕ) : 𝕜) * μ ^ k =
        h * (∑ r ∈ Finset.range k,
          ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r) *
            ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) := by
      calc
        h⁻¹ * ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * (μ + h) ^ (k + 1) -
            h⁻¹ * ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * μ ^ (k + 1) -
            ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * ((k + 1 : ℕ) : 𝕜) * μ ^ k
          = ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) *
              (h⁻¹ * ((μ + h) ^ (k + 1) - μ ^ (k + 1)) - ((k + 1 : ℕ) : 𝕜) * μ ^ k) := by
            ring
        _ = ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) *
              (h * ∑ r ∈ Finset.range k,
                ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r) := by
            rw [hd]
        _ = h * (∑ r ∈ Finset.range k,
              ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r) *
                ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) := by
            ring
    calc
      h⁻¹ • (((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) •
            (μ + h) ^ (k + 1) • A ^ (k + 1 + m) -
            ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) • μ ^ (k + 1) • A ^ (k + 1 + m)) -
          ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) •
            (((k + 1 : ℕ) : 𝕜) • μ ^ k • A ^ (k + 1 + m))
        = (h⁻¹ * ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * (μ + h) ^ (k + 1) -
            h⁻¹ * ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * μ ^ (k + 1) -
            ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) * ((k + 1 : ℕ) : 𝕜) * μ ^ k) •
              A ^ (k + 1 + m) := by
          simp only [sub_smul, smul_sub, smul_smul, mul_assoc]
      _ = (h * (∑ r ∈ Finset.range k,
            ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r) *
              ((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜)) • A ^ (k + 1 + m) := by
          rw [hcoeff]
      _ = h • ((∑ r ∈ Finset.range k,
            ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r) •
              (((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜) • A ^ (k + 1 + m))) := by
          simp only [smul_smul, mul_assoc]
  rw [hterm_eq, norm_smul, norm_smul, norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg h) ?_
  have hsum_le :
      ‖∑ r ∈ Finset.range k, ((k + 1).choose (r + 2) : 𝕜) * μ ^ (k - (r + 1)) * h ^ r‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun r _ ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (pow_le_one₀ (norm_nonneg h) hh1.le)).trans
      ((mul_le_of_le_one_left (pow_nonneg (norm_nonneg μ) _)
        (IsUltrametricDist.norm_natCast_le_one 𝕜 _)).trans
        (pow_le_one₀ (norm_nonneg μ) hμ_norm.le))
  have hcast : ‖((m.factorial * (k + 1 + m).choose m : ℕ) : 𝕜)‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one 𝕜 _
  have hpow : ‖A ^ (k + 1 + m)‖ ≤ 1 := hA (k + 1 + m) (by omega)
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) hcast).trans hpow)).trans hsum_le

/-- Termwise higher differentiation of the Neumann series on `Metric.ball 0 1`:
`iteratedDeriv m (invResolvent A) μ = ∑' j, (m! * (j + m).choose m : 𝕜) • μ ^ j • A ^ (j + m)`. -/
theorem hasSum_iteratedDeriv_invResolvent {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) (m : ℕ) {μ : 𝕜} (hμ : μ ∈ Metric.ball 0 1) :
    HasSum (fun j : ℕ ↦ ((m.factorial * (j + m).choose m : ℕ) : 𝕜) • μ ^ j • A ^ (j + m))
      (iteratedDeriv m (invResolvent A) μ) := by
  have hG : ∀ m : ℕ, ∀ z ∈ Metric.ball (0 : 𝕜) 1,
      iteratedDeriv m (invResolvent A) z = derivNeumannSeries A m z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [iteratedDeriv_zero, derivNeumannSeries]
      have hs := (hasSum_smul_pow_invResolvent hA hz).tsum_eq
      rw [← hs]
      refine tsum_congr fun j ↦ ?_
      simp
    | succ n ih =>
      intro z hz
      have heq : iteratedDeriv n (invResolvent A) =ᶠ[𝓝 z] derivNeumannSeries A n :=
        Eventually.mono (Metric.isOpen_ball.mem_nhds hz) ih
      rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_derivNeumannSeries hA n hz).deriv]
  rw [hG m μ hμ]
  exact (summable_derivNeumannSeries hA m hμ).hasSum

end UltrametricComplete

section ResolventPowerIdentities

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Algebraic resolvent power identity:
`(invResolvent A μ - 1) ^ (m + 1) = μ ^ (m + 1) • (A ^ (m + 1) * invResolvent A μ ^ (m + 1))`. -/
theorem invResolvent_sub_one_pow_succ {A : E →L[𝕜] E} {μ : 𝕜}
    (hμ : μ ∈ invResolventDomain A) (m : ℕ) :
    (invResolvent A μ - 1) ^ (m + 1) =
      μ ^ (m + 1) • (A ^ (m + 1) * invResolvent A μ ^ (m + 1)) := by
  rw [invResolvent_sub_one hμ, smul_pow, (commute_invResolvent hμ).symm.mul_pow (m + 1)]

/-- Higher-derivative formula for `(invResolvent A μ - 1) ^ (m + 1)`:
`(m! : 𝕜) • (invResolvent A μ - 1) ^ (m + 1) =
  μ ^ (m + 1) • (A * iteratedDeriv m (invResolvent A) μ)`. -/
theorem invResolvent_sub_one_pow_succ_eq_iteratedDeriv [CompleteSpace E]
    {A : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ∈ invResolventDomain A) (m : ℕ) :
    (m.factorial : 𝕜) • (invResolvent A μ - 1) ^ (m + 1) =
      μ ^ (m + 1) • (A * iteratedDeriv m (invResolvent A) μ) := by
  rw [invResolvent_sub_one_pow_succ hμ m, iteratedDeriv_invResolvent hμ m, mul_smul_comm,
    smul_smul, smul_smul, mul_comm (m.factorial : 𝕜), ← mul_assoc A, ← pow_succ']

end ResolventPowerIdentities

section UltrametricBinomialSeries

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [IsUltrametricDist E]

/-- Cauchy-product binomial expansion of `(invResolvent A μ - 1) ^ (m + 1)` on `Metric.ball 0 1`:
`(invResolvent A μ - 1) ^ (m + 1) = ∑' j, ((j + m).choose m : 𝕜) • (μ • A) ^ (j + m + 1)`. -/
theorem hasSum_choose_smul_pow_invResolvent_sub_one_pow_succ {A : E →L[𝕜] E}
    (hA : ∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) {μ : 𝕜} (hμ : μ ∈ Metric.ball 0 1) (m : ℕ) :
    HasSum (fun j : ℕ ↦ ((j + m).choose m : 𝕜) • (μ • A) ^ (j + m + 1))
      ((invResolvent A μ - 1) ^ (m + 1)) := by
  have hμ_norm : ‖μ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hμ
  have hsummable : ∀ n : ℕ,
      Summable fun j : ℕ ↦ ‖((j + n).choose n : 𝕜) • (μ • A) ^ (j + n + 1)‖ := by
    intro n
    refine (summable_geometric_of_lt_one (norm_nonneg μ) hμ_norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [norm_smul, smul_pow, norm_smul, norm_pow]
    have hcast : ‖((j + n).choose n : 𝕜)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one 𝕜 _
    have hpowA : ‖A ^ (j + n + 1)‖ ≤ 1 := hA (j + n + 1) (by omega)
    have hmul : ‖μ‖ ^ (j + n + 1) * ‖A ^ (j + n + 1)‖ ≤ ‖μ‖ ^ j := by
      calc
        ‖μ‖ ^ (j + n + 1) * ‖A ^ (j + n + 1)‖
          ≤ ‖μ‖ ^ (j + n + 1) * 1 :=
            mul_le_mul_of_nonneg_left hpowA (pow_nonneg (norm_nonneg μ) _)
        _ = ‖μ‖ ^ j * ‖μ‖ ^ (n + 1) := by rw [mul_one, add_assoc, pow_add]
        _ ≤ ‖μ‖ ^ j * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg μ) hμ_norm.le)
              (pow_nonneg (norm_nonneg μ) j)
        _ = ‖μ‖ ^ j := mul_one _
    calc
      ‖((j + n).choose n : 𝕜)‖ * (‖μ‖ ^ (j + n + 1) * ‖A ^ (j + n + 1)‖)
        ≤ 1 * ‖μ‖ ^ j := mul_le_mul hcast hmul (by positivity) zero_le_one
      _ = ‖μ‖ ^ j := one_mul _
  suffices htsum :
      (invResolvent A μ - 1) ^ (m + 1) =
        ∑' j : ℕ, ((j + m).choose m : 𝕜) • (μ • A) ^ (j + m + 1) by
    simpa only [← htsum] using (hsummable m).of_norm.hasSum
  induction m with
  | zero =>
    rw [pow_one]
    have hser := hasSum_smul_pow_invResolvent hA hμ
    have h0 : invResolvent A μ - 1 = ∑' j : ℕ, (μ • A) ^ (j + 1) := by
      have ht := hser.summable.tsum_eq_zero_add
      rw [hser.tsum_eq, pow_zero, pow_zero, one_smul] at ht
      rw [sub_eq_iff_eq_add', ht]
      congr 1
      refine tsum_congr fun j ↦ ?_
      rw [smul_pow]
    simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_smul] using h0
  | succ m ih =>
    have hf : Summable fun j : ℕ ↦ ‖((j + m).choose m : 𝕜) • (μ • A) ^ (j + m + 1)‖ :=
      hsummable m
    have hg : Summable fun r : ℕ ↦ ‖(μ • A) ^ (r + 1)‖ := by
      simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_smul] using hsummable 0
    have hbase : invResolvent A μ - 1 = ∑' r : ℕ, (μ • A) ^ (r + 1) := by
      have hser := hasSum_smul_pow_invResolvent hA hμ
      have ht := hser.summable.tsum_eq_zero_add
      rw [hser.tsum_eq, pow_zero, pow_zero, one_smul] at ht
      rw [sub_eq_iff_eq_add', ht]
      congr 1
      refine tsum_congr fun j ↦ ?_
      rw [smul_pow]
    rw [pow_succ, ih, hbase]
    have hprod := hasSum_sum_range_mul_of_summable_norm hf hg
    rw [← hprod.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hterm :
        ∑ k ∈ Finset.range (n + 1),
            (((k + m).choose m : 𝕜) • (μ • A) ^ (k + m + 1)) * (μ • A) ^ (n - k + 1) =
          (∑ k ∈ Finset.range (n + 1), ((k + m).choose m : 𝕜)) • (μ • A) ^ (n + m + 2) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [smul_mul_assoc, ← pow_add]
      have hexp : k + m + 1 + (n - k + 1) = n + m + 2 := by omega
      rw [hexp]
    rw [hterm, ← Nat.cast_sum, Nat.sum_range_add_choose]
    have hid : n + (m + 1) + 1 = n + m + 2 := by omega
    rw [hid, add_assoc n m 1]

end UltrametricBinomialSeries

end PaperLib.ContinuousLinearMap
