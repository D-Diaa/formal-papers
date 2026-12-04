/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RadialQuadraticDuality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial Angular-Momentum Wronskian Identities and Accidental-Degeneracy Orthogonality

This module develops the general Sturm–Liouville Wronskian and parameter-derivative identities for
the radial Bessel–Laplace and radial Schrödinger operators `ODE.radialLaplacianOp` and
`ODE.radialSchrodingerOp`, as well as general curved-weight Sturm–Liouville radial operators on
finite intervals:

1. **Radial Wronskian and Lagrange identity** (`ODE.radialWronskian`,
   `ODE.hasDerivAt_radialWronskian_radialLaplacianOp`,
   `ODE.hasDerivAt_radialWronskian_of_radialSchrodingerOp`):
   for radial profiles `R₁, R₂ : ℝ → A` valued in a normed `ℝ`-algebra `A`, differentiating
   `r ^ (D - 1) • (R₁'(r) * R₂(r) - R₁(r) * R₂'(r))` at `r > 0` eliminates any shared potential
   `V(r)` and isolates the centrifugal difference `(L₁ - L₂) * (L₁ + L₂ + D - 2) * r ^ (D - 3)`
   against the spectral difference `κ * (E₁ - E₂) * r ^ (D - 1)`.
2. **Interval and improper `(0, ∞)` integral identities and accidental-degeneracy orthogonality**
   (`ODE.intervalIntegral_radialSchrodingerOp_wronskian`,
   `ODE.integral_Ioi_radialSchrodingerOp_wronskian`,
   `ODE.integral_Ioi_rpow_sub_three_eq_zero_of_same_energy`):
   when the boundary Wronskians vanish at `0⁺` and `+∞` and two radial eigenfunctions share the
   same energy `E₁ = E₂` at distinct angular parameters `L₁ ≠ L₂` (`L₁ + L₂ + D - 2 ≠ 0`), their
   weighted radial overlap `∫ r in Ioi 0, r ^ (D - 3) • (R₁ r * R₂ r)` vanishes identically.
3. **Diagonal parameter-derivative (Hellmann–Feynman) radial identity**
   (`ODE.integral_Ioi_rpow_sub_three_sq_of_hasDerivAt_energy`) and **curved-weight Sturm–Liouville
   analogue** (`ODE.weightedAngularWronskian`,
   `ODE.hasDerivAt_weightedAngularWronskian`,
   `ODE.intervalIntegral_weightedAngularWronskian`,
   `ODE.intervalIntegral_inv_weight_eq_zero_of_same_energy`,
   `ODE.intervalIntegral_inv_weight_sq_of_hasDerivAt_energy`), together with explicit ground-state
   non-vacuity witnesses (`ODE.radialWronskian_coulomb_ground_witness`).

## Main declarations

* `ODE.radialWronskian`, `ODE.hasDerivAt_radialWronskian_radialLaplacianOp`,
  `ODE.hasDerivAt_radialWronskian_of_radialSchrodingerOp`.
* `ODE.intervalIntegral_radialSchrodingerOp_wronskian`,
  `ODE.integral_Ioi_radialSchrodingerOp_wronskian`,
  `ODE.integral_Ioi_rpow_sub_three_eq_zero_of_same_energy`,
  `ODE.integral_Ioi_rpow_sub_three_sq_of_hasDerivAt_energy`.
* `ODE.weightedAngularWronskian`, `ODE.hasDerivAt_weightedAngularWronskian`,
  `ODE.intervalIntegral_weightedAngularWronskian`,
  `ODE.intervalIntegral_inv_weight_eq_zero_of_same_energy`,
  `ODE.intervalIntegral_inv_weight_sq_of_hasDerivAt_energy`.
* `ODE.radialWronskian_coulomb_ground_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace ODE

section RadialWronskian

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The `D`-dimensional radial Sturm–Liouville Wronskian
`r ^ (D - 1) • (R₁'(r) * R₂(r) - R₁(r) * R₂'(r))` of two radial profiles `R₁, R₂ : ℝ → A`. -/
def radialWronskian (D : ℝ) (R₁ R₂ : ℝ → A) (r : ℝ) : A :=
  (r ^ (D - 1)) • (deriv R₁ r * R₂ r - R₁ r * deriv R₂ r)

theorem radialWronskian_def (D : ℝ) (R₁ R₂ : ℝ → A) (r : ℝ) :
    radialWronskian D R₁ R₂ r =
      (r ^ (D - 1)) • (deriv R₁ r * R₂ r - R₁ r * deriv R₂ r) := by
  rw [radialWronskian]

/-- The radial Wronskian of any profile with itself vanishes identically. -/
@[simp]
theorem radialWronskian_self (D : ℝ) (R : ℝ → A) (r : ℝ) :
    radialWronskian D R R r = 0 := by
  rw [radialWronskian_def, mul_comm (R r) (deriv R r), sub_self, smul_zero]

/-- Antisymmetry of `ODE.radialWronskian` under swapping its two profile arguments. -/
theorem radialWronskian_swap (D : ℝ) (R₁ R₂ : ℝ → A) (r : ℝ) :
    radialWronskian D R₂ R₁ r = -radialWronskian D R₁ R₂ r := by
  rw [radialWronskian_def, radialWronskian_def, ← smul_neg]
  congr 1
  ring

/-- **Pointwise radial Bessel–Laplace Lagrange identity**: at every `r > 0` where `R₁, R₂` and
their first derivatives are differentiable, the derivative of `radialWronskian D R₁ R₂` expresses
the weighted difference of `radialLaplacianOp D L₁ R₁` and `radialLaplacianOp D L₂ R₂` plus the
centrifugal coupling difference `(L₁ - L₂) * (L₁ + L₂ + D - 2) * r ^ (D - 3)`. -/
theorem hasDerivAt_radialWronskian_radialLaplacianOp (D L₁ L₂ : ℝ) {R₁ R₂ : ℝ → A} {r : ℝ}
    (hr : 0 < r)
    (hR₁ : DifferentiableAt ℝ R₁ r) (hdR₁ : DifferentiableAt ℝ (deriv R₁) r)
    (hR₂ : DifferentiableAt ℝ R₂ r) (hdR₂ : DifferentiableAt ℝ (deriv R₂) r) :
    HasDerivAt (radialWronskian D R₁ R₂)
      ((r ^ (D - 1)) •
          (radialLaplacianOp D L₁ R₁ r * R₂ r - R₁ r * radialLaplacianOp D L₂ R₂ r) +
        ((L₁ - L₂) * (L₁ + L₂ + D - 2) * r ^ (D - 3)) • (R₁ r * R₂ r)) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (D - 1)) ((D - 1) * r ^ (D - 1 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hinner : HasDerivAt (fun s : ℝ ↦ deriv R₁ s * R₂ s - R₁ s * deriv R₂ s)
      ((deriv (deriv R₁) r * R₂ r + deriv R₁ r * deriv R₂ r) -
        (deriv R₁ r * deriv R₂ r + R₁ r * deriv (deriv R₂) r)) r :=
    (hdR₁.hasDerivAt.mul hR₂.hasDerivAt).sub (hR₁.hasDerivAt.mul hdR₂.hasDerivAt)
  refine (hpow.smul hinner).congr_deriv ?_
  have hr_sub2 : r ^ (D - 1 - 1) = r ^ (D - 1) / r := by
    rw [show D - 1 - 1 = (D - 1) - 1 by ring, Real.rpow_sub hr, Real.rpow_one]
  have hr_sub3 : r ^ (D - 3) = r ^ (D - 1) / r ^ 2 := by
    rw [show D - 3 = (D - 1) - 2 by ring, Real.rpow_sub hr, Real.rpow_two]
  rw [radialLaplacianOp_def, radialLaplacianOp_def, hr_sub2, hr_sub3]
  simp only [div_eq_mul_inv, Algebra.smul_def, map_add, map_sub, map_mul]
  ring

/-- **Pointwise radial Schrödinger Wronskian identity**: if `R₁` and `R₂` solve
`radialSchrodingerOp D Lᵢ κ Eᵢ V Rᵢ r = 0` at `r > 0` in the same radial potential `V`, then the
potential cancels identically and `(radialWronskian D R₁ R₂)'(r)` equals
`((L₁ - L₂)(L₁ + L₂ + D - 2) r^(D - 3) - κ (E₁ - E₂) r^(D - 1)) • (R₁ r * R₂ r)`. -/
theorem hasDerivAt_radialWronskian_of_radialSchrodingerOp (D L₁ L₂ κ E₁ E₂ : ℝ) (V : ℝ → ℝ)
    {R₁ R₂ : ℝ → A} {r : ℝ} (hr : 0 < r)
    (hR₁ : DifferentiableAt ℝ R₁ r) (hdR₁ : DifferentiableAt ℝ (deriv R₁) r)
    (hR₂ : DifferentiableAt ℝ R₂ r) (hdR₂ : DifferentiableAt ℝ (deriv R₂) r)
    (heq₁ : radialSchrodingerOp D L₁ κ E₁ V R₁ r = 0)
    (heq₂ : radialSchrodingerOp D L₂ κ E₂ V R₂ r = 0) :
    HasDerivAt (radialWronskian D R₁ R₂)
      (((L₁ - L₂) * (L₁ + L₂ + D - 2) * r ^ (D - 3) - κ * (E₁ - E₂) * r ^ (D - 1)) •
        (R₁ r * R₂ r)) r := by
  have hL₁ : radialLaplacianOp D L₁ R₁ r = -(κ * (E₁ - V r)) • R₁ r := by
    rw [radialSchrodingerOp_def] at heq₁
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left heq₁
  have hL₂ : radialLaplacianOp D L₂ R₂ r = -(κ * (E₂ - V r)) • R₂ r := by
    rw [radialSchrodingerOp_def] at heq₂
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left heq₂
  refine (hasDerivAt_radialWronskian_radialLaplacianOp D L₁ L₂ hr hR₁ hdR₁ hR₂ hdR₂).congr_deriv ?_
  rw [hL₁, hL₂]
  simp only [Algebra.smul_def, map_sub, map_mul, map_neg]
  ring

/-- **Compact-interval radial Schrödinger Wronskian identity** on `[a, b] ⊆ (0, ∞)`. -/
theorem intervalIntegral_radialSchrodingerOp_wronskian [CompleteSpace A]
    (D L₁ L₂ κ E₁ E₂ : ℝ) (V : ℝ → ℝ) {R₁ R₂ : ℝ → A} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hR₁ : ∀ r ∈ Icc a b, DifferentiableAt ℝ R₁ r ∧ DifferentiableAt ℝ (deriv R₁) r ∧
      radialSchrodingerOp D L₁ κ E₁ V R₁ r = 0)
    (hR₂ : ∀ r ∈ Icc a b, DifferentiableAt ℝ R₂ r ∧ DifferentiableAt ℝ (deriv R₂) r ∧
      radialSchrodingerOp D L₂ κ E₂ V R₂ r = 0)
    (hint3 : IntervalIntegrable (fun r ↦ (r ^ (D - 3)) • (R₁ r * R₂ r)) volume a b)
    (hint1 : IntervalIntegrable (fun r ↦ (r ^ (D - 1)) • (R₁ r * R₂ r)) volume a b) :
    radialWronskian D R₁ R₂ b - radialWronskian D R₁ R₂ a =
      ((L₁ - L₂) * (L₁ + L₂ + D - 2)) • (∫ r in a..b, (r ^ (D - 3)) • (R₁ r * R₂ r)) -
        (κ * (E₁ - E₂)) • (∫ r in a..b, (r ^ (D - 1)) • (R₁ r * R₂ r)) := by
  have hderiv : ∀ r ∈ uIcc a b,
      HasDerivAt (radialWronskian D R₁ R₂)
        (((L₁ - L₂) * (L₁ + L₂ + D - 2)) • ((r ^ (D - 3)) • (R₁ r * R₂ r)) -
          (κ * (E₁ - E₂)) • ((r ^ (D - 1)) • (R₁ r * R₂ r))) r := by
    intro r hr_u
    rw [uIcc_of_le hab] at hr_u
    have hr_pos : 0 < r := lt_of_lt_of_le ha hr_u.1
    obtain ⟨h1, hd1, he1⟩ := hR₁ r hr_u
    obtain ⟨h2, hd2, he2⟩ := hR₂ r hr_u
    refine (hasDerivAt_radialWronskian_of_radialSchrodingerOp D L₁ L₂ κ E₁ E₂ V hr_pos
      h1 hd1 h2 hd2 he1 he2).congr_deriv ?_
    rw [sub_smul, smul_smul, smul_smul]
  have hint3' : IntervalIntegrable
      (fun r ↦ ((L₁ - L₂) * (L₁ + L₂ + D - 2)) • ((r ^ (D - 3)) • (R₁ r * R₂ r))) volume a b :=
    hint3.smul ((L₁ - L₂) * (L₁ + L₂ + D - 2))
  have hint1' : IntervalIntegrable
      (fun r ↦ (κ * (E₁ - E₂)) • ((r ^ (D - 1)) • (R₁ r * R₂ r))) volume a b :=
    hint1.smul (κ * (E₁ - E₂))
  have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint3'.sub hint1')).symm
  rw [hftc, intervalIntegral.integral_sub hint3' hint1',
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]

/-- **Improper `(0, ∞)` radial Schrödinger Wronskian identity**: if `radialWronskian D R₁ R₂`
vanishes both as `r → 0⁺` and as `r → +∞`, then
`(L₁ - L₂)(L₁ + L₂ + D - 2) ∫_{r > 0} r^(D - 3) R₁ R₂ = κ (E₁ - E₂) ∫_{r > 0} r^(D - 1) R₁ R₂`. -/
theorem integral_Ioi_radialSchrodingerOp_wronskian [CompleteSpace A]
    (D L₁ L₂ κ E₁ E₂ : ℝ) (V : ℝ → ℝ) {R₁ R₂ : ℝ → A}
    (hR₁ : ∀ r > 0, DifferentiableAt ℝ R₁ r ∧ DifferentiableAt ℝ (deriv R₁) r ∧
      radialSchrodingerOp D L₁ κ E₁ V R₁ r = 0)
    (hR₂ : ∀ r > 0, DifferentiableAt ℝ R₂ r ∧ DifferentiableAt ℝ (deriv R₂) r ∧
      radialSchrodingerOp D L₂ κ E₂ V R₂ r = 0)
    (hw0 : Tendsto (radialWronskian D R₁ R₂) (𝓝[>] 0) (𝓝 0))
    (hwinf : Tendsto (radialWronskian D R₁ R₂) atTop (𝓝 0))
    (hint3 : IntegrableOn (fun r ↦ (r ^ (D - 3)) • (R₁ r * R₂ r)) (Ioi 0) volume)
    (hint1 : IntegrableOn (fun r ↦ (r ^ (D - 1)) • (R₁ r * R₂ r)) (Ioi 0) volume) :
    ((L₁ - L₂) * (L₁ + L₂ + D - 2)) • (∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R₁ r * R₂ r)) =
      (κ * (E₁ - E₂)) • (∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) • (R₁ r * R₂ r)) := by
  have hint3' : IntegrableOn
      (fun r ↦ ((L₁ - L₂) * (L₁ + L₂ + D - 2)) • ((r ^ (D - 3)) • (R₁ r * R₂ r)))
      (Ioi 0) volume :=
    hint3.smul ((L₁ - L₂) * (L₁ + L₂ + D - 2))
  have hint1' : IntegrableOn
      (fun r ↦ (κ * (E₁ - E₂)) • ((r ^ (D - 1)) • (R₁ r * R₂ r))) (Ioi 0) volume :=
    hint1.smul (κ * (E₁ - E₂))
  let g : ℝ → A := fun r ↦
    ((L₁ - L₂) * (L₁ + L₂ + D - 2)) • ((r ^ (D - 3)) • (R₁ r * R₂ r)) -
      (κ * (E₁ - E₂)) • ((r ^ (D - 1)) • (R₁ r * R₂ r))
  have hg_int : IntegrableOn g (Ioi 0) volume := hint3'.sub hint1'
  let w0 := Function.update (radialWronskian D R₁ R₂) (0 : ℝ) (0 : A)
  have hw0' : ContinuousWithinAt w0 (Ici 0) 0 := by
    rw [← Ici_sdiff_left] at hw0
    exact continuousWithinAt_update_same.mpr hw0
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt w0 (g r) r := by
    intro r (hr : 0 < r)
    obtain ⟨h1, hd1, he1⟩ := hR₁ r hr
    obtain ⟨h2, hd2, he2⟩ := hR₂ r hr
    refine ((hasDerivAt_radialWronskian_of_radialSchrodingerOp D L₁ L₂ κ E₁ E₂ V hr
      h1 hd1 h2 hd2 he1 he2).congr_deriv ?_).congr_of_eventuallyEq ?_
    · dsimp only [g]
      rw [sub_smul, smul_smul, smul_smul]
    · filter_upwards [eventually_ne_nhds hr.ne'] with s hs
      exact Function.update_of_ne hs 0 (radialWronskian D R₁ R₂)
  have hwinf' : Tendsto w0 atTop (𝓝 0) := by
    refine hwinf.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
    exact (Function.update_of_ne hs 0 (radialWronskian D R₁ R₂)).symm
  have htot : ∫ r in Ioi (0 : ℝ), g r = 0 := by
    simpa [w0] using integral_Ioi_of_hasDerivAt_of_tendsto hw0' hderiv hg_int hwinf'
  dsimp only [g] at htot
  rw [MeasureTheory.integral_sub hint3' hint1',
    MeasureTheory.integral_smul, MeasureTheory.integral_smul] at htot
  exact sub_eq_zero.mp htot

/-- **Accidental-degeneracy angular-momentum orthogonality**: if two radial Schrödinger
eigenfunctions in the same central potential `V` share the same energy `E` (`E₁ = E₂ = E`) at
distinct angular parameters `L₁ ≠ L₂` satisfying `L₁ + L₂ + D - 2 ≠ 0`, and their radial Wronskian
vanishes at `0⁺` and `+∞`, then `∫ r in Ioi 0, r ^ (D - 3) • (R₁ r * R₂ r) = 0`. -/
theorem integral_Ioi_rpow_sub_three_eq_zero_of_same_energy [CompleteSpace A]
    {D L₁ L₂ κ E : ℝ} (V : ℝ → ℝ) {R₁ R₂ : ℝ → A}
    (hL_ne : L₁ ≠ L₂) (hsum_ne : L₁ + L₂ + D - 2 ≠ 0)
    (hR₁ : ∀ r > 0, DifferentiableAt ℝ R₁ r ∧ DifferentiableAt ℝ (deriv R₁) r ∧
      radialSchrodingerOp D L₁ κ E V R₁ r = 0)
    (hR₂ : ∀ r > 0, DifferentiableAt ℝ R₂ r ∧ DifferentiableAt ℝ (deriv R₂) r ∧
      radialSchrodingerOp D L₂ κ E V R₂ r = 0)
    (hw0 : Tendsto (radialWronskian D R₁ R₂) (𝓝[>] 0) (𝓝 0))
    (hwinf : Tendsto (radialWronskian D R₁ R₂) atTop (𝓝 0))
    (hint3 : IntegrableOn (fun r ↦ (r ^ (D - 3)) • (R₁ r * R₂ r)) (Ioi 0) volume)
    (hint1 : IntegrableOn (fun r ↦ (r ^ (D - 1)) • (R₁ r * R₂ r)) (Ioi 0) volume) :
    (∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R₁ r * R₂ r)) = 0 := by
  have hid := integral_Ioi_radialSchrodingerOp_wronskian D L₁ L₂ κ E E V
    hR₁ hR₂ hw0 hwinf hint3 hint1
  rw [sub_self, mul_zero, zero_smul] at hid
  have hcoef_ne : (L₁ - L₂) * (L₁ + L₂ + D - 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hL_ne) hsum_ne
  have hinv := congrArg (fun x : A ↦ ((L₁ - L₂) * (L₁ + L₂ + D - 2))⁻¹ • x) hid
  rw [smul_smul, inv_mul_cancel₀ hcoef_ne, one_smul, smul_zero] at hinv
  exact hinv

/-- **Diagonal parameter-derivative (Hellmann–Feynman) radial expectation identity**: for a family
`L ↦ R L` of radial eigenfunctions with energies `E L` differentiable at `L₀`, passing to the
secant limit `L → L₀` in `integral_Ioi_radialSchrodingerOp_wronskian` yields
`(2 * L₀ + D - 2) • ∫ r^(D - 3) R(L₀)² = (κ * E') • ∫ r^(D - 1) R(L₀)²`. -/
theorem integral_Ioi_rpow_sub_three_sq_of_hasDerivAt_energy
    {D L₀ κ E' : ℝ} {E : ℝ → ℝ} {R : ℝ → ℝ → A}
    (hE : HasDerivAt E E' L₀)
    (hsec : ∀ᶠ L in 𝓝[≠] L₀,
      ((L - L₀) * (L + L₀ + D - 2)) •
          (∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R L r * R L₀ r)) =
        (κ * (E L - E L₀)) •
          (∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) • (R L r * R L₀ r)))
    (hcont3 : Tendsto (fun L ↦ ∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R L r * R L₀ r))
      (𝓝[≠] L₀) (𝓝 (∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R L₀ r * R L₀ r))))
    (hcont1 : Tendsto (fun L ↦ ∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) • (R L r * R L₀ r))
      (𝓝[≠] L₀) (𝓝 (∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) • (R L₀ r * R L₀ r)))) :
    (2 * L₀ + D - 2) • (∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R L₀ r * R L₀ r)) =
      (κ * E') • (∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) • (R L₀ r * R L₀ r)) := by
  have hlhs_lim : Tendsto (fun L : ℝ ↦ (L + L₀ + D - 2) •
      (∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R L r * R L₀ r)))
      (𝓝[≠] L₀)
      (𝓝 ((2 * L₀ + D - 2) • (∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R L₀ r * R L₀ r)))) := by
    have hc : Tendsto (fun L : ℝ ↦ L + L₀ + D - 2) (𝓝[≠] L₀) (𝓝 (2 * L₀ + D - 2)) := by
      have h1 : Continuous fun L : ℝ ↦ L + L₀ + D - 2 := by fun_prop
      simpa [two_mul] using h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hc.smul hcont3
  have hrhs_lim : Tendsto (fun L : ℝ ↦ (κ * ((E L - E L₀) / (L - L₀))) •
      (∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) • (R L r * R L₀ r)))
      (𝓝[≠] L₀)
      (𝓝 ((κ * E') • (∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) • (R L₀ r * R L₀ r)))) := by
    have hslope : Tendsto (fun L : ℝ ↦ (E L - E L₀) / (L - L₀)) (𝓝[≠] L₀) (𝓝 E') :=
      hE.tendsto_slope.congr fun L ↦ slope_def_field E L₀ L
    exact (tendsto_const_nhds.mul hslope).smul hcont1
  have heq_ev : (fun L : ℝ ↦ (L + L₀ + D - 2) •
      (∫ r in Ioi (0 : ℝ), (r ^ (D - 3)) • (R L r * R L₀ r))) =ᶠ[𝓝[≠] L₀]
      fun L : ℝ ↦ (κ * ((E L - E L₀) / (L - L₀))) •
        (∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) • (R L r * R L₀ r)) := by
    filter_upwards [hsec, self_mem_nhdsWithin] with L hL hne
    have hsub : L - L₀ ≠ 0 := sub_ne_zero.mpr hne
    have hdiv := congrArg (fun x : A ↦ (L - L₀)⁻¹ • x) hL
    have hc1 : (L - L₀)⁻¹ * ((L - L₀) * (L + L₀ + D - 2)) = L + L₀ + D - 2 := by
      field_simp [hsub]
    have hc2 : (L - L₀)⁻¹ * (κ * (E L - E L₀)) = κ * ((E L - E L₀) / (L - L₀)) := by ring
    rw [smul_smul, smul_smul, hc1, hc2] at hdiv
    exact hdiv
  exact tendsto_nhds_unique (hlhs_lim.congr' heq_ev) hrhs_lim

end RadialWronskian

section WeightedAngularSturmLiouville

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- Weighted Sturm–Liouville Wronskian `p(χ) • (R₁'(χ) * R₂(χ) - R₁(χ) * R₂'(χ))` for curved-space
radial equations such as `p(χ) = sin² χ` on `(0, π)`. -/
def weightedAngularWronskian (p : ℝ → ℝ) (R₁ R₂ : ℝ → A) (χ : ℝ) : A :=
  (p χ) • (deriv R₁ χ * R₂ χ - R₁ χ * deriv R₂ χ)

theorem weightedAngularWronskian_def (p : ℝ → ℝ) (R₁ R₂ : ℝ → A) (χ : ℝ) :
    weightedAngularWronskian p R₁ R₂ χ =
      (p χ) • (deriv R₁ χ * R₂ χ - R₁ χ * deriv R₂ χ) := by
  rw [weightedAngularWronskian]

/-- Pointwise derivative of `ODE.weightedAngularWronskian` for two solutions of the curved-space
Sturm–Liouville equation `(p * R')'(χ) - (Λ / p(χ)) • R(χ) + (κ * (E - V(χ)) * p(χ)) • R(χ) = 0`. -/
theorem hasDerivAt_weightedAngularWronskian {p : ℝ → ℝ} {Λ₁ Λ₂ κ E₁ E₂ : ℝ} (V : ℝ → ℝ)
    {R₁ R₂ : ℝ → A} {χ : ℝ}
    (hp : DifferentiableAt ℝ p χ)
    (hR₁ : DifferentiableAt ℝ R₁ χ) (hdR₁ : DifferentiableAt ℝ (deriv R₁) χ)
    (hR₂ : DifferentiableAt ℝ R₂ χ) (hdR₂ : DifferentiableAt ℝ (deriv R₂) χ)
    (heq₁ : deriv (fun t ↦ (p t) • deriv R₁ t) χ =
      (Λ₁ / p χ - κ * (E₁ - V χ) * p χ) • R₁ χ)
    (heq₂ : deriv (fun t ↦ (p t) • deriv R₂ t) χ =
      (Λ₂ / p χ - κ * (E₂ - V χ) * p χ) • R₂ χ) :
    HasDerivAt (weightedAngularWronskian p R₁ R₂)
      (((Λ₁ - Λ₂) / p χ - κ * (E₁ - E₂) * p χ) • (R₁ χ * R₂ χ)) χ := by
  have hd_pR₁ : HasDerivAt (fun t ↦ (p t) • deriv R₁ t)
      ((p χ) • deriv (deriv R₁) χ + deriv p χ • deriv R₁ χ) χ :=
    hp.hasDerivAt.smul hdR₁.hasDerivAt
  have hd_pR₂ : HasDerivAt (fun t ↦ (p t) • deriv R₂ t)
      ((p χ) • deriv (deriv R₂) χ + deriv p χ • deriv R₂ χ) χ :=
    hp.hasDerivAt.smul hdR₂.hasDerivAt
  have h1_eq : (p χ) • deriv (deriv R₁) χ + deriv p χ • deriv R₁ χ =
      (Λ₁ / p χ - κ * (E₁ - V χ) * p χ) • R₁ χ := by
    rw [← hd_pR₁.deriv, heq₁]
  have h2_eq : (p χ) • deriv (deriv R₂) χ + deriv p χ • deriv R₂ χ =
      (Λ₂ / p χ - κ * (E₂ - V χ) * p χ) • R₂ χ := by
    rw [← hd_pR₂.deriv, heq₂]
  have hw_eq : weightedAngularWronskian p R₁ R₂ =
      fun t ↦ ((p t) • deriv R₁ t) * R₂ t - R₁ t * ((p t) • deriv R₂ t) := by
    ext t
    rw [weightedAngularWronskian_def]
    simp only [Algebra.smul_def]
    ring
  rw [hw_eq]
  refine ((hd_pR₁.mul hR₂.hasDerivAt).sub (hR₁.hasDerivAt.mul hd_pR₂)).congr_deriv ?_
  rw [h1_eq, h2_eq]
  simp only [div_eq_mul_inv, Algebra.smul_def, map_sub, map_mul]
  ring

/-- Interval integral identity for `ODE.weightedAngularWronskian` on `[a, b]` when boundary
Wronskians tend to `0` at `a⁺` and `b⁻`. -/
theorem intervalIntegral_weightedAngularWronskian [CompleteSpace A]
    {p : ℝ → ℝ} {Λ₁ Λ₂ κ E₁ E₂ : ℝ} (V : ℝ → ℝ) {R₁ R₂ : ℝ → A} {a b : ℝ} (hab : a < b)
    (hp : ∀ χ ∈ Ioo a b, DifferentiableAt ℝ p χ)
    (hR₁ : ∀ χ ∈ Ioo a b, DifferentiableAt ℝ R₁ χ ∧ DifferentiableAt ℝ (deriv R₁) χ ∧
      deriv (fun t ↦ (p t) • deriv R₁ t) χ = (Λ₁ / p χ - κ * (E₁ - V χ) * p χ) • R₁ χ)
    (hR₂ : ∀ χ ∈ Ioo a b, DifferentiableAt ℝ R₂ χ ∧ DifferentiableAt ℝ (deriv R₂) χ ∧
      deriv (fun t ↦ (p t) • deriv R₂ t) χ = (Λ₂ / p χ - κ * (E₂ - V χ) * p χ) • R₂ χ)
    (hwa : Tendsto (weightedAngularWronskian p R₁ R₂) (𝓝[>] a) (𝓝 0))
    (hwb : Tendsto (weightedAngularWronskian p R₁ R₂) (𝓝[<] b) (𝓝 0))
    (hint_inv : IntervalIntegrable (fun χ ↦ (p χ)⁻¹ • (R₁ χ * R₂ χ)) volume a b)
    (hint_p : IntervalIntegrable (fun χ ↦ (p χ) • (R₁ χ * R₂ χ)) volume a b) :
    (Λ₁ - Λ₂) • (∫ χ in a..b, (p χ)⁻¹ • (R₁ χ * R₂ χ)) =
      (κ * (E₁ - E₂)) • (∫ χ in a..b, (p χ) • (R₁ χ * R₂ χ)) := by
  have hint_inv' : IntervalIntegrable
      (fun χ ↦ (Λ₁ - Λ₂) • ((p χ)⁻¹ • (R₁ χ * R₂ χ))) volume a b :=
    hint_inv.smul (Λ₁ - Λ₂)
  have hint_p' : IntervalIntegrable
      (fun χ ↦ (κ * (E₁ - E₂)) • ((p χ) • (R₁ χ * R₂ χ))) volume a b :=
    hint_p.smul (κ * (E₁ - E₂))
  let g : ℝ → A := fun χ ↦
    (Λ₁ - Λ₂) • ((p χ)⁻¹ • (R₁ χ * R₂ χ)) - (κ * (E₁ - E₂)) • ((p χ) • (R₁ χ * R₂ χ))
  have hg_int : IntervalIntegrable g volume a b := hint_inv'.sub hint_p'
  have hderiv : ∀ χ ∈ Ioo a b, HasDerivAt (weightedAngularWronskian p R₁ R₂) (g χ) χ := by
    intro χ hχ
    obtain ⟨h1, hd1, he1⟩ := hR₁ χ hχ
    obtain ⟨h2, hd2, he2⟩ := hR₂ χ hχ
    refine (hasDerivAt_weightedAngularWronskian V (hp χ hχ)
      h1 hd1 h2 hd2 he1 he2).congr_deriv ?_
    dsimp only [g]
    rw [sub_smul, smul_smul, smul_smul, div_eq_mul_inv]
  have htot := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    hab hderiv hg_int hwa hwb
  dsimp only [g] at htot
  rw [sub_zero, intervalIntegral.integral_sub hint_inv' hint_p',
    intervalIntegral.integral_smul, intervalIntegral.integral_smul] at htot
  exact sub_eq_zero.mp htot

/-- Accidental-degeneracy angular orthogonality on `(a, b)` for curved-weight Sturm–Liouville
eigenfunctions (`E₁ = E₂ = E`, `Λ₁ ≠ Λ₂`). -/
theorem intervalIntegral_inv_weight_eq_zero_of_same_energy [CompleteSpace A]
    {p : ℝ → ℝ} {Λ₁ Λ₂ κ E : ℝ} (V : ℝ → ℝ) {R₁ R₂ : ℝ → A} {a b : ℝ} (hab : a < b)
    (hΛ : Λ₁ ≠ Λ₂)
    (hp : ∀ χ ∈ Ioo a b, DifferentiableAt ℝ p χ)
    (hR₁ : ∀ χ ∈ Ioo a b, DifferentiableAt ℝ R₁ χ ∧ DifferentiableAt ℝ (deriv R₁) χ ∧
      deriv (fun t ↦ (p t) • deriv R₁ t) χ = (Λ₁ / p χ - κ * (E - V χ) * p χ) • R₁ χ)
    (hR₂ : ∀ χ ∈ Ioo a b, DifferentiableAt ℝ R₂ χ ∧ DifferentiableAt ℝ (deriv R₂) χ ∧
      deriv (fun t ↦ (p t) • deriv R₂ t) χ = (Λ₂ / p χ - κ * (E - V χ) * p χ) • R₂ χ)
    (hwa : Tendsto (weightedAngularWronskian p R₁ R₂) (𝓝[>] a) (𝓝 0))
    (hwb : Tendsto (weightedAngularWronskian p R₁ R₂) (𝓝[<] b) (𝓝 0))
    (hint_inv : IntervalIntegrable (fun χ ↦ (p χ)⁻¹ • (R₁ χ * R₂ χ)) volume a b)
    (hint_p : IntervalIntegrable (fun χ ↦ (p χ) • (R₁ χ * R₂ χ)) volume a b) :
    (∫ χ in a..b, (p χ)⁻¹ • (R₁ χ * R₂ χ)) = 0 := by
  have hid := intervalIntegral_weightedAngularWronskian V hab hp hR₁ hR₂ hwa hwb
    hint_inv hint_p
  rw [sub_self, mul_zero, zero_smul] at hid
  have hsub : Λ₁ - Λ₂ ≠ 0 := sub_ne_zero.mpr hΛ
  have hinv := congrArg (fun x : A ↦ (Λ₁ - Λ₂)⁻¹ • x) hid
  rw [smul_smul, inv_mul_cancel₀ hsub, one_smul, smul_zero] at hinv
  exact hinv

/-- Diagonal parameter-derivative (Hellmann–Feynman) expectation law on `(a, b)` for curved-weight
Sturm–Liouville eigenfunctions with centrifugal parameter `Λ(l) = l * (l + 1)`
(`Λ'(l₀) = 2 l₀ + 1`). -/
theorem intervalIntegral_inv_weight_sq_of_hasDerivAt_energy
    {p : ℝ → ℝ} {l₀ κ E' : ℝ} {E : ℝ → ℝ} {R : ℝ → ℝ → A} {a b : ℝ}
    (hE : HasDerivAt E E' l₀)
    (hsec : ∀ᶠ l in 𝓝[≠] l₀,
      ((l - l₀) * (l + l₀ + 1)) • (∫ χ in a..b, (p χ)⁻¹ • (R l χ * R l₀ χ)) =
        (κ * (E l - E l₀)) • (∫ χ in a..b, (p χ) • (R l χ * R l₀ χ)))
    (hcont_inv : Tendsto (fun l ↦ ∫ χ in a..b, (p χ)⁻¹ • (R l χ * R l₀ χ))
      (𝓝[≠] l₀) (𝓝 (∫ χ in a..b, (p χ)⁻¹ • (R l₀ χ * R l₀ χ))))
    (hcont_p : Tendsto (fun l ↦ ∫ χ in a..b, (p χ) • (R l χ * R l₀ χ))
      (𝓝[≠] l₀) (𝓝 (∫ χ in a..b, (p χ) • (R l₀ χ * R l₀ χ)))) :
    (2 * l₀ + 1) • (∫ χ in a..b, (p χ)⁻¹ • (R l₀ χ * R l₀ χ)) =
      (κ * E') • (∫ χ in a..b, (p χ) • (R l₀ χ * R l₀ χ)) := by
  have hlhs_lim : Tendsto (fun l : ℝ ↦ (l + l₀ + 1) •
      (∫ χ in a..b, (p χ)⁻¹ • (R l χ * R l₀ χ)))
      (𝓝[≠] l₀)
      (𝓝 ((2 * l₀ + 1) • (∫ χ in a..b, (p χ)⁻¹ • (R l₀ χ * R l₀ χ)))) := by
    have hc : Tendsto (fun l : ℝ ↦ l + l₀ + 1) (𝓝[≠] l₀) (𝓝 (2 * l₀ + 1)) := by
      have h1 : Continuous fun l : ℝ ↦ l + l₀ + 1 := by fun_prop
      simpa [two_mul] using h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hc.smul hcont_inv
  have hrhs_lim : Tendsto (fun l : ℝ ↦ (κ * ((E l - E l₀) / (l - l₀))) •
      (∫ χ in a..b, (p χ) • (R l χ * R l₀ χ)))
      (𝓝[≠] l₀)
      (𝓝 ((κ * E') • (∫ χ in a..b, (p χ) • (R l₀ χ * R l₀ χ)))) := by
    have hslope : Tendsto (fun l : ℝ ↦ (E l - E l₀) / (l - l₀)) (𝓝[≠] l₀) (𝓝 E') :=
      hE.tendsto_slope.congr fun l ↦ slope_def_field E l₀ l
    exact (tendsto_const_nhds.mul hslope).smul hcont_p
  have heq_ev : (fun l : ℝ ↦ (l + l₀ + 1) •
      (∫ χ in a..b, (p χ)⁻¹ • (R l χ * R l₀ χ))) =ᶠ[𝓝[≠] l₀]
      fun l : ℝ ↦ (κ * ((E l - E l₀) / (l - l₀))) •
        (∫ χ in a..b, (p χ) • (R l χ * R l₀ χ)) := by
    filter_upwards [hsec, self_mem_nhdsWithin] with l hl hne
    have hsub : l - l₀ ≠ 0 := sub_ne_zero.mpr hne
    have hdiv := congrArg (fun x : A ↦ (l - l₀)⁻¹ • x) hl
    have hc1 : (l - l₀)⁻¹ * ((l - l₀) * (l + l₀ + 1)) = l + l₀ + 1 := by
      field_simp [hsub]
    have hc2 : (l - l₀)⁻¹ * (κ * (E l - E l₀)) = κ * ((E l - E l₀) / (l - l₀)) := by ring
    rw [smul_smul, smul_smul, hc1, hc2] at hdiv
    exact hdiv
  exact tendsto_nhds_unique (hlhs_lim.congr' heq_ev) hrhs_lim

/-- Concrete non-vacuity witness verifying `ODE.radialWronskian` and its derivative identity on two
distinct 3D radial profiles `e^(-r)` and `e^(-2r)` at `r = 1` (`W₃(1) = e^(-3) > 0`,
`W₃'(1) = -e^(-3)`). -/
theorem radialWronskian_coulomb_ground_witness :
    let R₁ : ℝ → ℝ := fun r ↦ Real.exp (-r)
    let R₂ : ℝ → ℝ := fun r ↦ Real.exp (-2 * r)
    radialWronskian 3 R₁ R₂ 1 = Real.exp (-3) ∧
      0 < radialWronskian 3 R₁ R₂ 1 ∧
      HasDerivAt (radialWronskian 3 R₁ R₂) (-Real.exp (-3)) 1 := by
  dsimp only
  have hd1 : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := fun r ↦ by
    simpa using (hasDerivAt_id r).neg.exp
  have hd2 : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s))
      (-2 * Real.exp (-2 * r)) r := fun r ↦ by
    simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-2 : ℝ)).exp
  have hderiv1 : deriv (fun s : ℝ ↦ Real.exp (-s)) = fun r ↦ -Real.exp (-r) :=
    funext fun r ↦ (hd1 r).deriv
  have hderiv2 : deriv (fun s : ℝ ↦ Real.exp (-2 * s)) = fun r ↦ -2 * Real.exp (-2 * r) :=
    funext fun r ↦ (hd2 r).deriv
  have he12 : Real.exp (-1) * Real.exp (-2) = Real.exp (-3) := by
    rw [← Real.exp_add]; norm_num
  have hw1 : radialWronskian 3 (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp (-2 * r)) 1 =
      Real.exp (-3) := by
    rw [radialWronskian_def, hderiv1, hderiv2]
    norm_num [smul_eq_mul]
    linear_combination he12
  refine ⟨hw1, hw1 ▸ Real.exp_pos (-3), ?_⟩
  have hw := hasDerivAt_radialWronskian_radialLaplacianOp 3 0 0 zero_lt_one
    (hd1 1).differentiableAt (by rw [hderiv1]; exact (hd1 1).neg.differentiableAt)
    (hd2 1).differentiableAt (by rw [hderiv2]; exact ((hd2 1).const_mul (-2)).differentiableAt)
  refine hw.congr_deriv ?_
  have hdd1 : deriv (deriv (fun s : ℝ ↦ Real.exp (-s))) 1 = Real.exp (-1) := by
    rw [hderiv1]
    exact (((hd1 1).neg).congr_deriv (neg_neg _)).deriv
  have hdd2 : deriv (deriv (fun s : ℝ ↦ Real.exp (-2 * s))) 1 = 4 * Real.exp (-2 * 1) := by
    rw [hderiv2]
    exact (((hd2 1).const_mul (-2)).congr_deriv (by ring)).deriv
  rw [radialLaplacianOp_def, radialLaplacianOp_def, hdd1, hdd2, hderiv1, hderiv2]
  norm_num [smul_eq_mul]
  linear_combination -he12

end WeightedAngularSturmLiouville

end ODE
