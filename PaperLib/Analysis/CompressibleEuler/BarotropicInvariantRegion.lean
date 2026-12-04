/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompressibleEuler.BarotropicRelativeEnergy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barotropic Invariant Regions in Riemann-Invariant Coordinates

Chueh--Conley--Smoller invariant regions for the one-dimensional barotropic compressible Euler
equations defined via upper and lower bounds on the vacuum-anchored Riemann invariants
$w_1(\rho, m) = m / \rho - F_0(\rho)$ and $w_2(\rho, m) = m / \rho + F_0(\rho)$, proved under
standard Lean axioms:

1. **Invariant Region Definition and Structural Inclusions**:
   `barotropicInvariantRegion`, inclusion inside `barotropicStateSet1D`
   (`barotropicInvariantRegion_subset_stateSet`), and monotonicity in the half-width parameter $H$
   (`barotropicInvariantRegion_mono`).
2. **A Priori Velocity, Riemann-Integral, and Half-Width Bounds**:
   uniform velocity bound $|m / \rho| \le H$ (`abs_velocity_le_of_mem_barotropicInvariantRegion`),
   vacuum-anchored Riemann integral bound $F_0(\rho) \le H$
   (`vacuumRiemannIntegral_le_of_mem_barotropicInvariantRegion`), and nonnegativity $0 \le H$
   whenever the invariant region is inhabited (`nonneg_of_nonempty_barotropicInvariantRegion`).
3. **Zero-Momentum Membership and Positive/Negative Witnesses**:
   `mem_barotropicInvariantRegion_of_zero_momentum`,
   `exists_mem_barotropicInvariantRegion_polytropic`,
   `not_mem_barotropicInvariantRegion_of_nonpos_density`, and
   `not_mem_barotropicInvariantRegion_of_large_velocity`.

## Main declarations

* `CompressibleEuler.barotropicInvariantRegion`,
  `CompressibleEuler.mem_barotropicInvariantRegion_iff`
* `CompressibleEuler.barotropicInvariantRegion_subset_stateSet`,
  `CompressibleEuler.barotropicInvariantRegion_mono`
* `CompressibleEuler.abs_velocity_le_of_mem_barotropicInvariantRegion`,
  `CompressibleEuler.vacuumRiemannIntegral_le_of_mem_barotropicInvariantRegion`,
  `CompressibleEuler.nonneg_of_nonempty_barotropicInvariantRegion`
* `CompressibleEuler.mem_barotropicInvariantRegion_of_zero_momentum`,
  `CompressibleEuler.exists_mem_barotropicInvariantRegion_polytropic`,
  `CompressibleEuler.not_mem_barotropicInvariantRegion_of_nonpos_density`,
  `CompressibleEuler.not_mem_barotropicInvariantRegion_of_large_velocity`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

open Filter Interval MeasureTheory Set Topology

/-! ### 1. Barotropic Invariant Regions and Structural Properties -/

section InvariantRegionDefs

/-- Chueh--Conley--Smoller Riemann-invariant region of half-width $H$ for a 1D barotropic pressure
law $P$:
$\Sigma_H = \{(\rho, m) \in \mathbb{R}^2 : \rho > 0,\; -H \le w_1(\rho, m),\; w_2(\rho,
  m) \le H\}$. -/
def barotropicInvariantRegion (P : ℝ → ℝ) (H : ℝ) : Set (ℝ × ℝ) :=
  {U | 0 < U.1 ∧ -H ≤ vacuumRiemannInvariant1 P U ∧ vacuumRiemannInvariant2 P U ≤ H}

/-- Unfolding lemma for `CompressibleEuler.barotropicInvariantRegion`. -/
theorem barotropicInvariantRegion_def (P : ℝ → ℝ) (H : ℝ) :
    barotropicInvariantRegion P H =
      {U : ℝ × ℝ | 0 < U.1 ∧ -H ≤ vacuumRiemannInvariant1 P U ∧
        vacuumRiemannInvariant2 P U ≤ H} := rfl

@[simp, grind =]
theorem mem_barotropicInvariantRegion_iff {P : ℝ → ℝ} {H : ℝ} {U : ℝ × ℝ} :
    U ∈ barotropicInvariantRegion P H ↔
      0 < U.1 ∧ -H ≤ vacuumRiemannInvariant1 P U ∧ vacuumRiemannInvariant2 P U ≤ H := Iff.rfl

/-- Every state in `barotropicInvariantRegion P H` has strictly positive density and therefore
belongs to `barotropicStateSet1D`. -/
theorem barotropicInvariantRegion_subset_stateSet (P : ℝ → ℝ) (H : ℝ) :
    barotropicInvariantRegion P H ⊆ barotropicStateSet1D := fun _ hU ↦ hU.1

/-- Monotonicity of `barotropicInvariantRegion P H` with respect to the half-width $H$. -/
theorem barotropicInvariantRegion_mono (P : ℝ → ℝ) {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂) :
    barotropicInvariantRegion P H₁ ⊆ barotropicInvariantRegion P H₂ := fun _ hU ↦
  ⟨hU.1, by linarith [hU.2.1], by linarith [hU.2.2]⟩

end InvariantRegionDefs

/-! ### 2. A Priori Velocity and Riemann-Integral Bounds -/

section InvariantRegionBounds

/-- Uniform velocity bound $|m / \rho| \le H$ on `barotropicInvariantRegion P H` whenever the
vacuum-anchored Riemann integral $F_0(\rho)$ is nonnegative. -/
theorem abs_velocity_le_of_mem_barotropicInvariantRegion {P : ℝ → ℝ} {H : ℝ} {U : ℝ × ℝ}
    (hU : U ∈ barotropicInvariantRegion P H) (hF : 0 ≤ vacuumRiemannIntegral P U.1) :
    |U.2 / U.1| ≤ H := by
  have hw1 : -H ≤ U.2 / U.1 - vacuumRiemannIntegral P U.1 := hU.2.1
  have hw2 : U.2 / U.1 + vacuumRiemannIntegral P U.1 ≤ H := hU.2.2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- A priori upper bound $F_0(\rho) \le H$ on the vacuum-anchored Riemann integral for any state
$(\rho, m) \in \mathrm{barotropicInvariantRegion}\,P\,H$. -/
theorem vacuumRiemannIntegral_le_of_mem_barotropicInvariantRegion {P : ℝ → ℝ} {H : ℝ} {U : ℝ × ℝ}
    (hU : U ∈ barotropicInvariantRegion P H) :
    vacuumRiemannIntegral P U.1 ≤ H := by
  have hdiff := vacuumRiemannInvariant2_sub_vacuumRiemannInvariant1 P U
  have hw1 : -H ≤ vacuumRiemannInvariant1 P U := hU.2.1
  have hw2 : vacuumRiemannInvariant2 P U ≤ H := hU.2.2
  linarith

/-- Nonnegativity $0 \le H$ whenever `barotropicInvariantRegion P H` contains a state with
$F_0(\rho) \ge 0$. -/
theorem nonneg_of_nonempty_barotropicInvariantRegion {P : ℝ → ℝ} {H : ℝ} {U : ℝ × ℝ}
    (hU : U ∈ barotropicInvariantRegion P H) (hF : 0 ≤ vacuumRiemannIntegral P U.1) :
    0 ≤ H :=
  hF.trans (vacuumRiemannIntegral_le_of_mem_barotropicInvariantRegion hU)

end InvariantRegionBounds

/-! ### 3. Zero-Momentum Membership and Positive/Negative Witnesses -/

section InvariantRegionWitnesses

/-- Any quiescent state $(\rho, 0)$ with $\rho > 0$ and $F_0(\rho) \le H$ lies in
`barotropicInvariantRegion P H`. -/
theorem mem_barotropicInvariantRegion_of_zero_momentum {P : ℝ → ℝ} {H ρ : ℝ}
    (hρ : 0 < ρ) (hF : vacuumRiemannIntegral P ρ ≤ H) :
    (ρ, 0) ∈ barotropicInvariantRegion P H := by
  rw [mem_barotropicInvariantRegion_iff, vacuumRiemannInvariant1_apply,
    vacuumRiemannInvariant2_apply, zero_div, zero_sub, zero_add]
  exact ⟨hρ, neg_le_neg hF, hF⟩

private lemma deriv_sq_rpow (y : ℝ) :
    deriv (fun z : ℝ ↦ z ^ (2 : ℝ)) y = 2 * y := by
  have hfun : (fun z : ℝ ↦ z ^ (2 : ℝ)) = (fun z : ℝ ↦ z ^ 2) :=
    funext fun z ↦ Real.rpow_two z
  rw [hfun]
  simp [(hasDerivAt_pow 2 y).deriv]

private lemma hasDerivAt_quadRiemannPrimitive {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt 2 * x ^ (1 / 2 : ℝ))
      (barotropicSoundSpeed (fun z : ℝ ↦ z ^ (2 : ℝ)) y / y) y := by
  have hd := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hy.ne')).const_mul
    (2 * Real.sqrt 2)
  refine hd.congr_deriv ?_
  rw [barotropicSoundSpeed_def, deriv_sq_rpow y, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : y ^ ((1 / 2 : ℝ) - 1) * Real.sqrt y = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy]
    norm_num
  have h1 : 2 * Real.sqrt 2 * ((1 / 2 : ℝ) * y ^ ((1 / 2 : ℝ) - 1)) * y =
      Real.sqrt 2 * Real.sqrt y := by
    calc
      2 * Real.sqrt 2 * ((1 / 2 : ℝ) * y ^ ((1 / 2 : ℝ) - 1)) * y
          = Real.sqrt 2 * (y ^ ((1 / 2 : ℝ) - 1) * y) := by ring
      _ = Real.sqrt 2 * (y ^ ((1 / 2 : ℝ) - 1) * (Real.sqrt y * Real.sqrt y)) := by
          rw [Real.mul_self_sqrt hy.le]
      _ = Real.sqrt 2 * ((y ^ ((1 / 2 : ℝ) - 1) * Real.sqrt y) * Real.sqrt y) := by ring
      _ = Real.sqrt 2 * Real.sqrt y := by rw [hsq, one_mul]
  exact (eq_div_iff hy.ne').mpr h1

private lemma intervalIntegrable_quadSoundSpeed_div_id :
    IntervalIntegrable (fun y : ℝ ↦ barotropicSoundSpeed (fun z : ℝ ↦ z ^ (2 : ℝ)) y / y)
      volume 0 1 := by
  have hint_rpow : IntervalIntegrable (fun y : ℝ ↦ Real.sqrt 2 * y ^ (-1 / 2 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul
      (Real.sqrt 2)
  refine hint_rpow.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [uIoc_of_le zero_le_one] at hy
  have hypos : 0 < y := hy.1
  rw [barotropicSoundSpeed_def, deriv_sq_rpow y, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : y ^ (-1 / 2 : ℝ) * Real.sqrt y = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hypos]
    norm_num
  refine (eq_div_iff hypos.ne').mpr ?_
  calc
    Real.sqrt 2 * y ^ (-1 / 2 : ℝ) * y
        = Real.sqrt 2 * (y ^ (-1 / 2 : ℝ) * (Real.sqrt y * Real.sqrt y)) := by
        rw [Real.mul_self_sqrt hypos.le]; ring
    _ = Real.sqrt 2 * ((y ^ (-1 / 2 : ℝ) * Real.sqrt y) * Real.sqrt y) := by ring
    _ = Real.sqrt 2 * Real.sqrt y := by rw [hsq, one_mul]

/-- Positive witness: $(1, 0)$ lies in `barotropicInvariantRegion (fun ρ ↦ ρ ^ (2 : ℝ)) 10`. -/
theorem exists_mem_barotropicInvariantRegion_polytropic :
    (1, 0) ∈ barotropicInvariantRegion (fun ρ ↦ ρ ^ (2 : ℝ)) 10 := by
  refine mem_barotropicInvariantRegion_of_zero_momentum zero_lt_one ?_
  have hcont : ContinuousOn (fun x : ℝ ↦ 2 * Real.sqrt 2 * x ^ (1 / 2 : ℝ)) (Icc 0 1) :=
    continuousOn_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤
      1 / 2)).continuousOn)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ 2 * Real.sqrt 2 * z ^ (1 / 2 : ℝ))
        (barotropicSoundSpeed (fun z : ℝ ↦ z ^ (2 : ℝ)) x / x) x :=
    fun _ hx ↦ hasDerivAt_quadRiemannPrimitive hx.1
  rw [vacuumRiemannIntegral_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
      intervalIntegrable_quadSoundSpeed_div_id]
  simp only [Real.one_rpow, mul_one, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero,
    sub_zero]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith

/-- Negative witness: any state $(\rho, m)$ with nonpositive density $\rho \le 0$ lies outside
`barotropicInvariantRegion P H`. -/
theorem not_mem_barotropicInvariantRegion_of_nonpos_density {P : ℝ → ℝ} {H ρ m : ℝ}
    (hρ : ρ ≤ 0) :
    (ρ, m) ∉ barotropicInvariantRegion P H := by
  intro hU
  exact not_lt_of_ge hρ hU.1

/-- Negative witness: any state $(\rho, m)$ with $F_0(\rho) \ge 0$ and $|m / \rho| > H$ lies outside
`barotropicInvariantRegion P H`. -/
theorem not_mem_barotropicInvariantRegion_of_large_velocity {P : ℝ → ℝ} {H ρ m : ℝ}
    (hF : 0 ≤ vacuumRiemannIntegral P ρ) (hvel : H < |m / ρ|) :
    (ρ, m) ∉ barotropicInvariantRegion P H :=
  fun hU ↦ not_lt_of_ge (abs_velocity_le_of_mem_barotropicInvariantRegion hU hF) hvel

end InvariantRegionWitnesses

end CompressibleEuler
