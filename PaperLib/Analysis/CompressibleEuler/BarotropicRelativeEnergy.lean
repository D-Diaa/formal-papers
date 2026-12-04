/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompressibleEuler.BarotropicRiemann
public import PaperLib.Analysis.CompressibleEuler.Isentropic
public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barotropic Relative Energy, Weak Entropies, and Asymptotic Equations of State

Foundational one-dimensional barotropic compressible Euler structures, Dafermos relative internal
and mechanical energies, vacuum-anchored Riemann integrals and Riemann invariants, weak entropy
pairs vanishing on the vacuum line, higher-order relative energies, and two-exponent asymptotic
barotropic equations of state, proved under standard Lean axioms:

1. **1D Barotropic State Space, Flux, and Characteristic Speeds**:
   `barotropicStateSet1D`, `barotropicVacuumSet1D`, `barotropicFlux1D`, `barotropicWaveSpeed1`,
   `barotropicWaveSpeed2`, strict hyperbolicity away from vacuum, coalescence on the vacuum line,
   and `IsStrictlyHyperbolicGenuinelyNonlinearEOS`.
2. **General Barotropic Internal Energy and Dafermos Relative Internal Energy**:
   `barotropicInternalEnergy`, `barotropicTotalInternalEnergy`, `barotropicRelInternalEnergy`,
   nonnegativity from convexity (`barotropicRelInternalEnergy_nonneg_of_convexOn`), and exact
   bridge to polytropic isentropic internal energy (`barotropicInternalEnergy_isenPressure`,
   `barotropicRelInternalEnergy_isenPressure`).
3. **Vacuum-Anchored Riemann Integral and Riemann Invariants**:
   `vacuumRiemannIntegral`, `vacuumRiemannInvariant1`, `vacuumRiemannInvariant2`, sum and
   difference identities, and nonnegativity (`vacuumRiemannIntegral_nonneg`).
4. **Weak Entropy Pairs, Mechanical Energy, and Higher-Order Energy**:
   `IsWeakBarotropicEntropyPair`, `barotropicMechEnergy`, `barotropicMechEnergyFlux`,
   `barotropicRelMechEnergy`, `barotropicHighOrderEnergy`, and `barotropicRelHighOrderEnergy`.
5. **Two-Exponent Asymptotic Barotropic Equation of State and Witnesses**:
   `TwoExponentBarotropicEOS` with positive and negative witnesses.

## Main declarations

* `CompressibleEuler.barotropicStateSet1D`, `CompressibleEuler.barotropicVacuumSet1D`,
  `CompressibleEuler.barotropicFlux1D`, `CompressibleEuler.barotropicWaveSpeed1`,
  `CompressibleEuler.barotropicWaveSpeed2`,
  `CompressibleEuler.IsStrictlyHyperbolicGenuinelyNonlinearEOS`
* `CompressibleEuler.barotropicInternalEnergy`, `CompressibleEuler.barotropicTotalInternalEnergy`,
  `CompressibleEuler.barotropicRelInternalEnergy`,
  `CompressibleEuler.barotropicRelInternalEnergy_nonneg_of_convexOn`,
  `CompressibleEuler.barotropicRelInternalEnergy_isenPressure`
* `CompressibleEuler.vacuumRiemannIntegral`, `CompressibleEuler.vacuumRiemannInvariant1`,
  `CompressibleEuler.vacuumRiemannInvariant2`, `CompressibleEuler.vacuumRiemannIntegral_nonneg`
* `CompressibleEuler.IsWeakBarotropicEntropyPair`, `CompressibleEuler.barotropicMechEnergy`,
  `CompressibleEuler.barotropicMechEnergyFlux`, `CompressibleEuler.barotropicRelMechEnergy`,
  `CompressibleEuler.barotropicHighOrderEnergy`, `CompressibleEuler.barotropicRelHighOrderEnergy`
* `CompressibleEuler.TwoExponentBarotropicEOS`,
  `CompressibleEuler.exists_strictlyHyperbolicGenuinelyNonlinearEOS_polytropic`,
  `CompressibleEuler.not_isStrictlyHyperbolicGenuinelyNonlinearEOS_zero`,
  `CompressibleEuler.exists_twoExponentBarotropicEOS_polytropic`,
  `CompressibleEuler.not_twoExponentBarotropicEOS_gamma_ge_three`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

open Filter Interval MeasureTheory Set Topology

/-! ### 1. 1D Barotropic State Space, Flux, and Wave Speeds -/

section BarotropicStateAndFlux

/-- Open half-plane $\{(\rho, m) \in \mathbb{R}^2 : \rho > 0\}$ of non-vacuum 1D conservative
states. -/
def barotropicStateSet1D : Set (ℝ × ℝ) := {U | 0 < U.1}

/-- Unfolding lemma for `CompressibleEuler.barotropicStateSet1D`. -/
theorem barotropicStateSet1D_def :
    barotropicStateSet1D = {U : ℝ × ℝ | 0 < U.1} := rfl

@[simp, grind =]
theorem mem_barotropicStateSet1D_iff {U : ℝ × ℝ} :
    U ∈ barotropicStateSet1D ↔ 0 < U.1 := Iff.rfl

/-- `barotropicStateSet1D` is convex. -/
theorem convex_barotropicStateSet1D : Convex ℝ barotropicStateSet1D := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hU₂
  · rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hU₁
    · exact add_pos (mul_pos ha' hU₁) (mul_pos hb' hU₂)

/-- `barotropicStateSet1D` is open. -/
theorem isOpen_barotropicStateSet1D : IsOpen barotropicStateSet1D :=
  isOpen_lt continuous_const continuous_fst

/-- Vacuum line $\{(\rho, m) \in \mathbb{R}^2 : \rho = 0\}$ in 1D conservative coordinates. -/
def barotropicVacuumSet1D : Set (ℝ × ℝ) := {U | U.1 = 0}

/-- Unfolding lemma for `CompressibleEuler.barotropicVacuumSet1D`. -/
theorem barotropicVacuumSet1D_def :
    barotropicVacuumSet1D = {U : ℝ × ℝ | U.1 = 0} := rfl

@[simp, grind =]
theorem mem_barotropicVacuumSet1D_iff {U : ℝ × ℝ} :
    U ∈ barotropicVacuumSet1D ↔ U.1 = 0 := Iff.rfl

/-- One-dimensional barotropic compressible Euler flux
$F(\rho, m) = (m, m^2 / \rho + P(\rho))$. -/
def barotropicFlux1D (P : ℝ → ℝ) (U : ℝ × ℝ) : ℝ × ℝ :=
  (U.2, U.2 ^ 2 / U.1 + P U.1)

/-- Unfolding lemma for `CompressibleEuler.barotropicFlux1D`. -/
theorem barotropicFlux1D_def (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicFlux1D P U = (U.2, U.2 ^ 2 / U.1 + P U.1) := rfl

@[simp]
theorem barotropicFlux1D_apply (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicFlux1D P U = (U.2, U.2 ^ 2 / U.1 + P U.1) := rfl

/-- First characteristic wave speed $\lambda_1(\rho, m) = m / \rho - c(\rho)$. -/
def barotropicWaveSpeed1 (P : ℝ → ℝ) (U : ℝ × ℝ) : ℝ :=
  U.2 / U.1 - barotropicSoundSpeed P U.1

/-- Unfolding lemma for `CompressibleEuler.barotropicWaveSpeed1`. -/
theorem barotropicWaveSpeed1_def (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicWaveSpeed1 P U = U.2 / U.1 - barotropicSoundSpeed P U.1 := rfl

@[simp]
theorem barotropicWaveSpeed1_apply (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicWaveSpeed1 P U = U.2 / U.1 - barotropicSoundSpeed P U.1 := rfl

/-- Second characteristic wave speed $\lambda_2(\rho, m) = m / \rho + c(\rho)$. -/
def barotropicWaveSpeed2 (P : ℝ → ℝ) (U : ℝ × ℝ) : ℝ :=
  U.2 / U.1 + barotropicSoundSpeed P U.1

/-- Unfolding lemma for `CompressibleEuler.barotropicWaveSpeed2`. -/
theorem barotropicWaveSpeed2_def (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicWaveSpeed2 P U = U.2 / U.1 + barotropicSoundSpeed P U.1 := rfl

@[simp]
theorem barotropicWaveSpeed2_apply (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicWaveSpeed2 P U = U.2 / U.1 + barotropicSoundSpeed P U.1 := rfl

/-- Strict separation $\lambda_1(U) < \lambda_2(U)$ whenever $P'(U_1) > 0$. -/
theorem barotropicWaveSpeed1_lt_barotropicWaveSpeed2 {P : ℝ → ℝ} {U : ℝ × ℝ}
    (hP : 0 < deriv P U.1) :
    barotropicWaveSpeed1 P U < barotropicWaveSpeed2 P U := by
  rw [barotropicWaveSpeed1_def, barotropicWaveSpeed2_def, barotropicSoundSpeed_def]
  have hc : 0 < Real.sqrt (deriv P U.1) := Real.sqrt_pos.mpr hP
  linarith

/-- Coalescence $\lambda_1(U) = \lambda_2(U)$ on the vacuum line $U_1 = 0$ when $P'(0) = 0$. -/
theorem barotropicWaveSpeed1_eq_barotropicWaveSpeed2_at_vacuum {P : ℝ → ℝ} {U : ℝ × ℝ}
    (hU : U ∈ barotropicVacuumSet1D) (hP : deriv P 0 = 0) :
    barotropicWaveSpeed1 P U = barotropicWaveSpeed2 P U := by
  have hU1 : U.1 = 0 := hU
  rw [barotropicWaveSpeed1_def, barotropicWaveSpeed2_def, hU1, barotropicSoundSpeed_def, hP,
    Real.sqrt_zero, sub_zero, add_zero]

/-- Regularity, strict hyperbolicity ($P'(\rho) > 0$), and genuine nonlinearity
($2 P'(\rho) + \rho P''(\rho) > 0$) for a barotropic pressure law $P$. -/
def IsStrictlyHyperbolicGenuinelyNonlinearEOS (P : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 P (Ici 0) ∧ ContDiffOn ℝ 4 P (Ioi 0) ∧
    ∀ ρ > 0, 0 < deriv P ρ ∧ 0 < 2 * deriv P ρ + ρ * iteratedDeriv 2 P ρ

/-- Unfolding lemma for `CompressibleEuler.IsStrictlyHyperbolicGenuinelyNonlinearEOS`. -/
theorem isStrictlyHyperbolicGenuinelyNonlinearEOS_def (P : ℝ → ℝ) :
    IsStrictlyHyperbolicGenuinelyNonlinearEOS P ↔
      ContDiffOn ℝ 1 P (Ici 0) ∧ ContDiffOn ℝ 4 P (Ioi 0) ∧
        ∀ ρ > 0, 0 < deriv P ρ ∧ 0 < 2 * deriv P ρ + ρ * iteratedDeriv 2 P ρ := Iff.rfl

@[simp, grind =]
theorem isStrictlyHyperbolicGenuinelyNonlinearEOS_iff (P : ℝ → ℝ) :
    IsStrictlyHyperbolicGenuinelyNonlinearEOS P ↔
      ContDiffOn ℝ 1 P (Ici 0) ∧ ContDiffOn ℝ 4 P (Ioi 0) ∧
        ∀ ρ > 0, 0 < deriv P ρ ∧ 0 < 2 * deriv P ρ + ρ * iteratedDeriv 2 P ρ := Iff.rfl

/-- Every `IsStrictlyHyperbolicGenuinelyNonlinearEOS` pressure law is a $C^4$ positive-sound
equation of state on $(0, \infty)$. -/
theorem IsStrictlyHyperbolicGenuinelyNonlinearEOS.isPositiveSoundEOS {P : ℝ → ℝ}
    (hP : IsStrictlyHyperbolicGenuinelyNonlinearEOS P) : IsPositiveSoundEOS 4 P :=
  (isPositiveSoundEOS_iff 4 P).mpr ⟨hP.2.1, fun ρ hρ ↦ (hP.2.2 ρ hρ).1⟩

end BarotropicStateAndFlux

/-! ### 2. Barotropic Internal Energy and Dafermos Relative Internal Energy -/

section BarotropicInternalEnergy

/-- Specific barotropic internal energy $e(\rho) = \int_0^\rho \frac{P(y)}{y^2}\,\mathrm{d}y$. -/
def barotropicInternalEnergy (P : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..ρ, P y / y ^ 2

/-- Unfolding lemma for `CompressibleEuler.barotropicInternalEnergy`. -/
theorem barotropicInternalEnergy_def (P : ℝ → ℝ) (ρ : ℝ) :
    barotropicInternalEnergy P ρ = ∫ y in (0 : ℝ)..ρ, P y / y ^ 2 := rfl

@[simp]
theorem barotropicInternalEnergy_zero (P : ℝ → ℝ) :
    barotropicInternalEnergy P 0 = 0 := by
  rw [barotropicInternalEnergy_def]
  exact intervalIntegral.integral_same

/-- Volumetric barotropic internal energy $\rho e(\rho)$. -/
def barotropicTotalInternalEnergy (P : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ρ * barotropicInternalEnergy P ρ

/-- Unfolding lemma for `CompressibleEuler.barotropicTotalInternalEnergy`. -/
theorem barotropicTotalInternalEnergy_def (P : ℝ → ℝ) (ρ : ℝ) :
    barotropicTotalInternalEnergy P ρ = ρ * barotropicInternalEnergy P ρ := rfl

@[simp]
theorem barotropicTotalInternalEnergy_zero (P : ℝ → ℝ) :
    barotropicTotalInternalEnergy P 0 = 0 := by
  simp [barotropicTotalInternalEnergy_def]

/-- Dafermos relative internal energy
$(\rho e)(\rho \mid \rho_\infty) = (\rho e)(\rho) - (\rho e)(\rho_\infty) -
(\rho e)'(\rho_\infty)(\rho - \rho_\infty)$. -/
def barotropicRelInternalEnergy (P : ℝ → ℝ) (ρ ρInf : ℝ) : ℝ :=
  barotropicTotalInternalEnergy P ρ - barotropicTotalInternalEnergy P ρInf -
    deriv (barotropicTotalInternalEnergy P) ρInf * (ρ - ρInf)

/-- Unfolding lemma for `CompressibleEuler.barotropicRelInternalEnergy`. -/
theorem barotropicRelInternalEnergy_def (P : ℝ → ℝ) (ρ ρInf : ℝ) :
    barotropicRelInternalEnergy P ρ ρInf =
      barotropicTotalInternalEnergy P ρ - barotropicTotalInternalEnergy P ρInf -
        deriv (barotropicTotalInternalEnergy P) ρInf * (ρ - ρInf) := rfl

@[simp]
theorem barotropicRelInternalEnergy_self (P : ℝ → ℝ) (ρInf : ℝ) :
    barotropicRelInternalEnergy P ρInf ρInf = 0 := by
  simp [barotropicRelInternalEnergy_def]

/-- Nonnegativity of `barotropicRelInternalEnergy` for $\rho \ge 0$ and $\rho_\infty > 0$
whenever $\rho \mapsto (\rho e)(\rho)$ is convex on $[0, \infty)$ and differentiable at
$\rho_\infty$. -/
theorem barotropicRelInternalEnergy_nonneg_of_convexOn {P : ℝ → ℝ} {ρ ρInf : ℝ}
    (hconv : ConvexOn ℝ (Ici 0) (barotropicTotalInternalEnergy P))
    (hdiff : DifferentiableAt ℝ (barotropicTotalInternalEnergy P) ρInf)
    (hρ : 0 ≤ ρ) (hρInf : 0 < ρInf) :
    0 ≤ barotropicRelInternalEnergy P ρ ρInf := by
  rw [barotropicRelInternalEnergy_def]
  rcases lt_trichotomy ρ ρInf with hlt | rfl | hgt
  · have hsl := hconv.slope_le_deriv hρ hρInf.le hlt hdiff
    rw [slope_def_field] at hsl
    have hsub : ρ - ρInf < 0 := sub_neg.mpr hlt
    have hmul := mul_le_mul_of_nonpos_right hsl hsub.le
    have hdiv :
        (barotropicTotalInternalEnergy P ρInf - barotropicTotalInternalEnergy P ρ) /
            (ρInf - ρ) * (ρ - ρInf) =
          -(barotropicTotalInternalEnergy P ρInf - barotropicTotalInternalEnergy P ρ) := by
      field_simp [sub_ne_zero.mpr hlt.ne]
      ring
    linarith
  · simp
  · have hsl := hconv.deriv_le_slope hρInf.le hρ hgt hdiff
    rw [slope_def_field] at hsl
    have hsub : 0 < ρ - ρInf := sub_pos.mpr hgt
    have hmul := mul_le_mul_of_nonneg_right hsl hsub.le
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    linarith

private lemma hasDerivAt_isenSpecEnergy {C γ y : ℝ} (hγ : γ ≠ 1) (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ C / (γ - 1) * x ^ (γ - 1)) (isenPressure C γ y / y ^ 2) y := by
  have hd := (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hy.ne')).const_mul (C / (γ - 1))
  refine hd.congr_deriv ?_
  rw [isenPressure_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hpow : y ^ γ = y ^ (γ - 1 - 1) * y ^ 2 := by
    have h1 := Real.rpow_add hy (γ - 1 - 1) 2
    rw [show γ - 1 - 1 + 2 = γ by ring, Real.rpow_two] at h1
    exact h1
  rw [hpow]
  field_simp [hy.ne', hγ1]

private lemma intervalIntegrable_isenPressure_div_sq {C γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) :
    IntervalIntegrable (fun y : ℝ ↦ isenPressure C γ y / y ^ 2) volume 0 ρ := by
  have hint_rpow : IntervalIntegrable (fun y : ℝ ↦ C * y ^ (γ - 2)) volume 0 ρ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 2)).const_mul C
  refine hint_rpow.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [uIoc_of_le hρ.le] at hy
  have hypos : 0 < y := hy.1
  rw [isenPressure_def]
  have hpow : y ^ γ = y ^ (γ - 2) * y ^ 2 := by
    have h1 := Real.rpow_add hypos (γ - 2) 2
    rw [show γ - 2 + 2 = γ by ring, Real.rpow_two] at h1
    exact h1
  rw [hpow]
  field_simp [hypos.ne']

/-- Exact evaluation of `barotropicInternalEnergy` for a polytropic gas $P(\rho) = C \rho^\gamma$
($\gamma > 1$, $\rho > 0$): $e(\rho) = \frac{C}{\gamma - 1}\rho^{\gamma - 1}$. -/
theorem barotropicInternalEnergy_isenPressure {C γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) :
    barotropicInternalEnergy (isenPressure C γ) ρ = C / (γ - 1) * ρ ^ (γ - 1) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hcont : ContinuousOn (fun x : ℝ ↦ C / (γ - 1) * x ^ (γ - 1)) (Icc 0 ρ) :=
    continuousOn_const.mul ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤
      γ - 1)).continuousOn)
  have hderiv : ∀ x ∈ Ioo 0 ρ,
      HasDerivAt (fun z : ℝ ↦ C / (γ - 1) * z ^ (γ - 1)) (isenPressure C γ x / x ^ 2) x :=
    fun x hx ↦ hasDerivAt_isenSpecEnergy hγ.ne' hx.1
  have hint := intervalIntegrable_isenPressure_div_sq (C := C) hγ hρ
  rw [barotropicInternalEnergy_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.le hcont hderiv hint]
  simp [Real.zero_rpow hγ1]

/-- For a polytropic gas $P(\rho) = C \rho^\gamma$ ($\gamma > 1$, $\rho > 0$),
`barotropicTotalInternalEnergy` coincides with `isenInternalEnergy C γ ρ`. -/
theorem barotropicTotalInternalEnergy_isenPressure {C γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) :
    barotropicTotalInternalEnergy (isenPressure C γ) ρ = isenInternalEnergy C γ ρ := by
  rw [barotropicTotalInternalEnergy_def, barotropicInternalEnergy_isenPressure hγ hρ,
    isenInternalEnergy_def]
  have hpow : ρ ^ γ = ρ * ρ ^ (γ - 1) := by
    rw [Real.rpow_sub_one hρ.ne']; field_simp [hρ.ne']
  rw [hpow]; ring

/-- Exact coincidence between `barotropicRelInternalEnergy (isenPressure C γ)` and
`isenRelInternalEnergy C γ` for $\gamma > 1$, $\rho > 0$, and $\rho_\infty > 0$. -/
theorem barotropicRelInternalEnergy_isenPressure {C γ ρ ρInf : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hρInf : 0 < ρInf) :
    barotropicRelInternalEnergy (isenPressure C γ) ρ ρInf = isenRelInternalEnergy C γ ρ ρInf := by
  have hloc :
      (fun x ↦ barotropicTotalInternalEnergy (isenPressure C γ) x) =ᶠ[𝓝 ρInf]
        (fun x ↦ isenInternalEnergy C γ x) := by
    filter_upwards [isOpen_Ioi.mem_nhds hρInf] with x hx
    exact barotropicTotalInternalEnergy_isenPressure hγ hx
  rw [barotropicRelInternalEnergy_def, isenRelInternalEnergy_def,
    barotropicTotalInternalEnergy_isenPressure hγ hρ,
    barotropicTotalInternalEnergy_isenPressure hγ hρInf,
    Filter.EventuallyEq.deriv_eq hloc,
    (hasDerivAt_isenInternalEnergy hγ.ne' hρInf).deriv]

end BarotropicInternalEnergy

/-! ### 3. Vacuum-Anchored Riemann Integral and Riemann Invariants -/

section VacuumRiemannInvariants

/-- Vacuum-anchored Riemann density integral
$F_0(\rho) = \int_0^\rho \frac{c(y)}{y}\,\mathrm{d}y$. -/
def vacuumRiemannIntegral (P : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..ρ, barotropicSoundSpeed P y / y

/-- Unfolding lemma for `CompressibleEuler.vacuumRiemannIntegral`. -/
theorem vacuumRiemannIntegral_def (P : ℝ → ℝ) (ρ : ℝ) :
    vacuumRiemannIntegral P ρ = ∫ y in (0 : ℝ)..ρ, barotropicSoundSpeed P y / y := rfl

@[simp]
theorem vacuumRiemannIntegral_zero (P : ℝ → ℝ) :
    vacuumRiemannIntegral P 0 = 0 := by
  rw [vacuumRiemannIntegral_def]
  exact intervalIntegral.integral_same

/-- First vacuum-anchored Riemann invariant $w_1(\rho, m) = m / \rho - F_0(\rho)$. -/
def vacuumRiemannInvariant1 (P : ℝ → ℝ) (U : ℝ × ℝ) : ℝ :=
  U.2 / U.1 - vacuumRiemannIntegral P U.1

/-- Unfolding lemma for `CompressibleEuler.vacuumRiemannInvariant1`. -/
theorem vacuumRiemannInvariant1_def (P : ℝ → ℝ) (U : ℝ × ℝ) :
    vacuumRiemannInvariant1 P U = U.2 / U.1 - vacuumRiemannIntegral P U.1 := rfl

@[simp]
theorem vacuumRiemannInvariant1_apply (P : ℝ → ℝ) (U : ℝ × ℝ) :
    vacuumRiemannInvariant1 P U = U.2 / U.1 - vacuumRiemannIntegral P U.1 := rfl

/-- Second vacuum-anchored Riemann invariant $w_2(\rho, m) = m / \rho + F_0(\rho)$. -/
def vacuumRiemannInvariant2 (P : ℝ → ℝ) (U : ℝ × ℝ) : ℝ :=
  U.2 / U.1 + vacuumRiemannIntegral P U.1

/-- Unfolding lemma for `CompressibleEuler.vacuumRiemannInvariant2`. -/
theorem vacuumRiemannInvariant2_def (P : ℝ → ℝ) (U : ℝ × ℝ) :
    vacuumRiemannInvariant2 P U = U.2 / U.1 + vacuumRiemannIntegral P U.1 := rfl

@[simp]
theorem vacuumRiemannInvariant2_apply (P : ℝ → ℝ) (U : ℝ × ℝ) :
    vacuumRiemannInvariant2 P U = U.2 / U.1 + vacuumRiemannIntegral P U.1 := rfl

/-- Difference identity $w_2(U) - w_1(U) = 2 F_0(U_1)$. -/
theorem vacuumRiemannInvariant2_sub_vacuumRiemannInvariant1 (P : ℝ → ℝ) (U : ℝ × ℝ) :
    vacuumRiemannInvariant2 P U - vacuumRiemannInvariant1 P U =
      2 * vacuumRiemannIntegral P U.1 := by
  rw [vacuumRiemannInvariant2_def, vacuumRiemannInvariant1_def]
  ring

/-- Sum identity $w_1(U) + w_2(U) = 2 (U_2 / U_1)$. -/
theorem vacuumRiemannInvariant1_add_vacuumRiemannInvariant2 (P : ℝ → ℝ) (U : ℝ × ℝ) :
    vacuumRiemannInvariant1 P U + vacuumRiemannInvariant2 P U = 2 * (U.2 / U.1) := by
  rw [vacuumRiemannInvariant1_def, vacuumRiemannInvariant2_def]
  ring

/-- Nonnegativity of `vacuumRiemannIntegral P ρ` for $\rho \ge 0$. -/
theorem vacuumRiemannIntegral_nonneg {P : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ vacuumRiemannIntegral P ρ := by
  rw [vacuumRiemannIntegral_def]
  exact intervalIntegral.integral_nonneg hρ fun y hy ↦
    div_nonneg (barotropicSoundSpeed_nonneg P y) hy.1

end VacuumRiemannInvariants

/-! ### 4. Weak Entropy Pairs, Mechanical Energy, and Higher-Order Energy -/

section WeakEntropiesAndEnergies

/-- Weak barotropic entropy--entropy flux pair $(\eta, q)$ on `barotropicStateSet1D` vanishing
along the vacuum line $\rho = 0$. -/
def IsWeakBarotropicEntropyPair (P : ℝ → ℝ) (η q : ℝ × ℝ → ℝ) : Prop :=
  MeasureTheory.IsSystemEntropyPairOn barotropicStateSet1D (barotropicFlux1D P) η q ∧
    ∀ m : ℝ, η (0, m) = 0

/-- Unfolding lemma for `CompressibleEuler.IsWeakBarotropicEntropyPair`. -/
theorem isWeakBarotropicEntropyPair_def (P : ℝ → ℝ) (η q : ℝ × ℝ → ℝ) :
    IsWeakBarotropicEntropyPair P η q ↔
      MeasureTheory.IsSystemEntropyPairOn barotropicStateSet1D (barotropicFlux1D P) η q ∧
        ∀ m : ℝ, η (0, m) = 0 := Iff.rfl

@[simp, grind =]
theorem isWeakBarotropicEntropyPair_iff (P : ℝ → ℝ) (η q : ℝ × ℝ → ℝ) :
    IsWeakBarotropicEntropyPair P η q ↔
      MeasureTheory.IsSystemEntropyPairOn barotropicStateSet1D (barotropicFlux1D P) η q ∧
        ∀ m : ℝ, η (0, m) = 0 := Iff.rfl

/-- Positive witness: for any barotropic pressure law $P$ differentiable on $(0, \infty)$, the
mass-conservation pair $(\rho, m)$ is a weak barotropic entropy pair
(`IsWeakBarotropicEntropyPair`), and in particular for the quadratic pressure $P(\rho) = \rho^2$. -/
theorem isWeakBarotropicEntropyPair_fst_snd {P : ℝ → ℝ}
    (hP : ∀ ρ > 0, DifferentiableAt ℝ P ρ) :
    IsWeakBarotropicEntropyPair P (fun U : ℝ × ℝ ↦ U.1) (fun U : ℝ × ℝ ↦ U.2) := by
  refine ⟨fun U hU ↦ ?_, fun _ ↦ rfl⟩
  have hU_pos : 0 < U.1 := hU
  have hF_eq : barotropicFlux1D P = fun V : ℝ × ℝ ↦ (V.2, V.2 ^ 2 * V.1⁻¹ + P V.1) := by
    ext V <;> simp [barotropicFlux1D_apply, div_eq_mul_inv]
  have h2_sq : HasFDerivAt (fun V : ℝ × ℝ ↦ V.2 ^ 2)
      ((2 * U.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
    ((hasDerivAt_pow 2 U.2).hasFDerivAt.comp U hasFDerivAt_snd).congr_fderiv
      (by ext <;> simp [smul_eq_mul])
  have h1_inv : HasFDerivAt (fun V : ℝ × ℝ ↦ V.1⁻¹)
      ((-(U.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) U :=
    ((hasDerivAt_inv hU_pos.ne').hasFDerivAt.comp U hasFDerivAt_fst).congr_fderiv
      (by ext <;> simp [smul_eq_mul])
  have hP_comp : DifferentiableAt ℝ (fun V : ℝ × ℝ ↦ P V.1) U :=
    (hP U.1 hU_pos).comp U differentiableAt_fst
  have h2_diff : DifferentiableAt ℝ (fun V : ℝ × ℝ ↦ V.2 ^ 2 * V.1⁻¹ + P V.1) U :=
    (h2_sq.differentiableAt.mul h1_inv.differentiableAt).add hP_comp
  have hF_fd : HasFDerivAt (barotropicFlux1D P)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (fderiv ℝ (fun V : ℝ × ℝ ↦ V.2 ^ 2 * V.1⁻¹ + P V.1) U)) U := by
    rw [hF_eq]
    exact hasFDerivAt_snd.prodMk h2_diff.hasFDerivAt
  refine ⟨hF_fd.differentiableAt, differentiableAt_fst, differentiableAt_snd, fun v ↦ ?_⟩
  rw [fderiv_snd, fderiv_fst, hF_fd.fderiv]
  simp

/-- Positive unconditional witness: for $P(\rho) = \rho^2$, `(fun U ↦ U.1, fun U ↦ U.2)` is a
weak barotropic entropy pair. -/
theorem isWeakBarotropicEntropyPair_fst_snd_sq :
    IsWeakBarotropicEntropyPair (fun ρ : ℝ ↦ ρ ^ (2 : ℝ))
      (fun U : ℝ × ℝ ↦ U.1) (fun U : ℝ × ℝ ↦ U.2) :=
  isWeakBarotropicEntropyPair_fst_snd fun ρ _ ↦ by
    have hfun : (fun x : ℝ ↦ x ^ (2 : ℝ)) = (fun x : ℝ ↦ x ^ 2) := funext Real.rpow_two
    rw [hfun]
    exact (hasDerivAt_pow 2 ρ).differentiableAt

/-- Negative witness: the constant pair `(1, 0)` fails `IsWeakBarotropicEntropyPair` for every
pressure law `P` because it does not vanish along the vacuum line $\rho = 0$. -/
theorem not_isWeakBarotropicEntropyPair_const_one (P : ℝ → ℝ) :
    ¬ IsWeakBarotropicEntropyPair P (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (fun _ : ℝ × ℝ ↦ 0) := by
  intro h
  have h0 := h.2 0
  norm_num at h0

/-- Mechanical energy $\eta_{\mathrm{mech}}(\rho, m) = \frac{1}{2}\frac{m^2}{\rho} +
(\rho e)(\rho)$ for the 1D barotropic Euler system. -/
def barotropicMechEnergy (P : ℝ → ℝ) (U : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (U.2 ^ 2 / U.1) + barotropicTotalInternalEnergy P U.1

/-- Unfolding lemma for `CompressibleEuler.barotropicMechEnergy`. -/
theorem barotropicMechEnergy_def (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicMechEnergy P U =
      (1 / 2 : ℝ) * (U.2 ^ 2 / U.1) + barotropicTotalInternalEnergy P U.1 := rfl

@[simp]
theorem barotropicMechEnergy_apply (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicMechEnergy P U =
      (1 / 2 : ℝ) * (U.2 ^ 2 / U.1) + barotropicTotalInternalEnergy P U.1 := rfl

/-- Mechanical energy flux $q_{\mathrm{mech}}(\rho, m) = \frac{1}{2}\frac{m^3}{\rho^2} +
m\,(\rho e)'(\rho)$ for the 1D barotropic Euler system. -/
def barotropicMechEnergyFlux (P : ℝ → ℝ) (U : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (U.2 ^ 3 / U.1 ^ 2) + U.2 * deriv (barotropicTotalInternalEnergy P) U.1

/-- Unfolding lemma for `CompressibleEuler.barotropicMechEnergyFlux`. -/
theorem barotropicMechEnergyFlux_def (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicMechEnergyFlux P U =
      (1 / 2 : ℝ) * (U.2 ^ 3 / U.1 ^ 2) + U.2 * deriv (barotropicTotalInternalEnergy P) U.1 := rfl

@[simp]
theorem barotropicMechEnergyFlux_apply (P : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicMechEnergyFlux P U =
      (1 / 2 : ℝ) * (U.2 ^ 3 / U.1 ^ 2) + U.2 * deriv (barotropicTotalInternalEnergy P) U.1 := rfl

/-- Relative mechanical energy anchored at the far-field quiescent state $(\rho_\infty, 0)$:
$\eta_{\mathrm{mech}}(U \mid (\rho_\infty, 0)) = \frac{1}{2}\frac{m^2}{\rho} +
(\rho e)(\rho \mid \rho_\infty)$. -/
def barotropicRelMechEnergy (P : ℝ → ℝ) (ρInf : ℝ) (U : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (U.2 ^ 2 / U.1) + barotropicRelInternalEnergy P U.1 ρInf

/-- Unfolding lemma for `CompressibleEuler.barotropicRelMechEnergy`. -/
theorem barotropicRelMechEnergy_def (P : ℝ → ℝ) (ρInf : ℝ) (U : ℝ × ℝ) :
    barotropicRelMechEnergy P ρInf U =
      (1 / 2 : ℝ) * (U.2 ^ 2 / U.1) + barotropicRelInternalEnergy P U.1 ρInf := rfl

@[simp]
theorem barotropicRelMechEnergy_apply (P : ℝ → ℝ) (ρInf : ℝ) (U : ℝ × ℝ) :
    barotropicRelMechEnergy P ρInf U =
      (1 / 2 : ℝ) * (U.2 ^ 2 / U.1) + barotropicRelInternalEnergy P U.1 ρInf := rfl

theorem barotropicRelMechEnergy_farField (P : ℝ → ℝ) (ρInf : ℝ) :
    barotropicRelMechEnergy P ρInf (ρInf, 0) = 0 := by
  simp

/-- Higher-order (quartic-velocity) barotropic entropy
$\eta_{\mathrm{ho}}(\rho, m) = \frac{1}{12}\frac{m^4}{\rho^3} + \frac{e(\rho)}{\rho} m^2 +
g(\rho)$. -/
def barotropicHighOrderEnergy (P : ℝ → ℝ) (g : ℝ → ℝ) (U : ℝ × ℝ) : ℝ :=
  (1 / 12 : ℝ) * (U.2 ^ 4 / U.1 ^ 3) + (barotropicInternalEnergy P U.1 / U.1) * U.2 ^ 2 + g U.1

/-- Unfolding lemma for `CompressibleEuler.barotropicHighOrderEnergy`. -/
theorem barotropicHighOrderEnergy_def (P : ℝ → ℝ) (g : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicHighOrderEnergy P g U =
      (1 / 12 : ℝ) * (U.2 ^ 4 / U.1 ^ 3) +
        (barotropicInternalEnergy P U.1 / U.1) * U.2 ^ 2 + g U.1 := rfl

@[simp]
theorem barotropicHighOrderEnergy_apply (P : ℝ → ℝ) (g : ℝ → ℝ) (U : ℝ × ℝ) :
    barotropicHighOrderEnergy P g U =
      (1 / 12 : ℝ) * (U.2 ^ 4 / U.1 ^ 3) +
        (barotropicInternalEnergy P U.1 / U.1) * U.2 ^ 2 + g U.1 := rfl

/-- Relative higher-order barotropic energy anchored at $(\rho_\infty, 0)$. -/
def barotropicRelHighOrderEnergy (P : ℝ → ℝ) (g : ℝ → ℝ) (ρInf : ℝ) (U : ℝ × ℝ) : ℝ :=
  (1 / 12 : ℝ) * (U.2 ^ 4 / U.1 ^ 3) + (barotropicInternalEnergy P U.1 / U.1) * U.2 ^ 2 +
    (g U.1 - g ρInf - deriv g ρInf * (U.1 - ρInf))

/-- Unfolding lemma for `CompressibleEuler.barotropicRelHighOrderEnergy`. -/
theorem barotropicRelHighOrderEnergy_def (P : ℝ → ℝ) (g : ℝ → ℝ) (ρInf : ℝ) (U : ℝ × ℝ) :
    barotropicRelHighOrderEnergy P g ρInf U =
      (1 / 12 : ℝ) * (U.2 ^ 4 / U.1 ^ 3) + (barotropicInternalEnergy P U.1 / U.1) * U.2 ^ 2 +
        (g U.1 - g ρInf - deriv g ρInf * (U.1 - ρInf)) := rfl

@[simp]
theorem barotropicRelHighOrderEnergy_apply (P : ℝ → ℝ) (g : ℝ → ℝ) (ρInf : ℝ) (U : ℝ × ℝ) :
    barotropicRelHighOrderEnergy P g ρInf U =
      (1 / 12 : ℝ) * (U.2 ^ 4 / U.1 ^ 3) + (barotropicInternalEnergy P U.1 / U.1) * U.2 ^ 2 +
        (g U.1 - g ρInf - deriv g ρInf * (U.1 - ρInf)) := rfl

theorem barotropicRelHighOrderEnergy_farField (P : ℝ → ℝ) (g : ℝ → ℝ) (ρInf : ℝ) :
    barotropicRelHighOrderEnergy P g ρInf (ρInf, 0) = 0 := by
  simp

/-- Predicate characterizing the density potential $g : \mathbb{R} \to \mathbb{R}$ in the
higher-order barotropic energy $\eta_{\mathrm{ho}}$: $g(0) = 0$, $g'(0) = 0$, and
$g''(\rho) = 2 P'(\rho) e(\rho) / \rho$ for all $\rho > 0$. -/
def IsHighOrderEnergyPotential (P g : ℝ → ℝ) : Prop :=
  g 0 = 0 ∧ deriv g 0 = 0 ∧
    ∀ ρ > 0, iteratedDeriv 2 g ρ = 2 * deriv P ρ * barotropicInternalEnergy P ρ / ρ

/-- Unfolding lemma for `CompressibleEuler.IsHighOrderEnergyPotential`. -/
theorem isHighOrderEnergyPotential_def (P g : ℝ → ℝ) :
    IsHighOrderEnergyPotential P g ↔
      g 0 = 0 ∧ deriv g 0 = 0 ∧
        ∀ ρ > 0, iteratedDeriv 2 g ρ = 2 * deriv P ρ * barotropicInternalEnergy P ρ / ρ := Iff.rfl

@[simp, grind =]
theorem isHighOrderEnergyPotential_iff (P g : ℝ → ℝ) :
    IsHighOrderEnergyPotential P g ↔
      g 0 = 0 ∧ deriv g 0 = 0 ∧
        ∀ ρ > 0, iteratedDeriv 2 g ρ = 2 * deriv P ρ * barotropicInternalEnergy P ρ / ρ := Iff.rfl

/-- Positive witness: for the quadratic pressure law $P(\rho) = \rho^2$, the cubic density
potential $g(\rho) = \frac{2}{3} \rho^3$ satisfies `IsHighOrderEnergyPotential`. -/
theorem isHighOrderEnergyPotential_sq_polytropic :
    IsHighOrderEnergyPotential (fun ρ : ℝ ↦ ρ ^ (2 : ℝ)) (fun ρ : ℝ ↦ (2 / 3 : ℝ) * ρ ^ 3) := by
  refine ⟨by norm_num, ?_, fun ρ hρ ↦ ?_⟩
  · have hd0 : HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 3) ((2 / 3 : ℝ) * (3 * (0 : ℝ) ^ 2)) 0 :=
      (hasDerivAt_pow 3 0).const_mul (2 / 3 : ℝ)
    simp [hd0.deriv]
  · have hP_eq : (fun x : ℝ ↦ x ^ (2 : ℝ)) = (fun x : ℝ ↦ x ^ 2) :=
      funext fun x ↦ Real.rpow_two x
    have hP_isen : (fun x : ℝ ↦ x ^ (2 : ℝ)) = isenPressure 1 2 :=
      funext fun x ↦ by simp [isenPressure_def]
    have hdP : deriv (fun x : ℝ ↦ x ^ (2 : ℝ)) ρ = 2 * ρ := by
      rw [hP_eq]
      simp [(hasDerivAt_pow 2 ρ).deriv]
    have he : barotropicInternalEnergy (fun x : ℝ ↦ x ^ (2 : ℝ)) ρ = ρ := by
      rw [hP_isen, barotropicInternalEnergy_isenPressure (by norm_num : (1 : ℝ) < 2) hρ]
      norm_num
    have hd1_g : deriv (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 3) = fun x : ℝ ↦ 2 * x ^ 2 := by
      ext x
      have hd := (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
      rw [hd.deriv]
      ring
    have hg2 : iteratedDeriv 2 (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 3) ρ = 4 * ρ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_g]
      have hd := (hasDerivAt_pow 2 ρ).const_mul (2 : ℝ)
      rw [hd.deriv]
      ring
    rw [hg2, hdP, he]
    field_simp [hρ.ne']
    ring

/-- Negative witness: the constant potential $g(\rho) = 1$ fails
`IsHighOrderEnergyPotential`. -/
theorem not_isHighOrderEnergyPotential_const_one (P : ℝ → ℝ) :
    ¬ IsHighOrderEnergyPotential P (fun _ ↦ 1) := by
  intro hg
  norm_num at hg

end WeakEntropiesAndEnergies

/-! ### 5. Two-Exponent Asymptotic Barotropic Equation of State and Witnesses -/

section TwoExponentEOS

/-- Two-exponent asymptotic barotropic equation of state with low-density exponent
$\gamma_1 \in [\gamma_2, 3)$ on $[0, \rho_*)$ and high-density exponent $\gamma_2 \in (1, \gamma_1]$
on $[\rho^*, \infty)$. -/
def TwoExponentBarotropicEOS (P : ℝ → ℝ) (γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂ : ℝ) : Prop :=
  1 < γ₂ ∧ γ₂ ≤ γ₁ ∧ γ₁ < 3 ∧ 0 < ρStar ∧ ρStar < ρUpperStar ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
    IsStrictlyHyperbolicGenuinelyNonlinearEOS P ∧
    ∃ P₁ P₂ : ℝ → ℝ, ∃ CStar CUpperStar flat : ℝ,
      0 < CStar ∧ 0 < CUpperStar ∧ 0 < flat ∧
      ContDiffOn ℝ 4 P₁ (Ioi 0) ∧ ContDiffOn ℝ 4 P₂ (Ioi 0) ∧
      (∀ ρ ∈ Ico 0 ρStar, P ρ = κ₁ * ρ ^ γ₁ * (1 + P₁ ρ)) ∧
      (∀ ρ ∈ Ici ρUpperStar, P ρ = κ₂ * ρ ^ γ₂ * (1 + P₂ ρ)) ∧
      (∀ n ≤ 4, ∀ ρ ∈ Ioo 0 ρStar,
        ‖iteratedDeriv n P₁ ρ‖ ≤ CStar * ρ ^ (γ₁ - 1 - (n : ℝ))) ∧
      (∀ n ≤ 4, ∀ ρ ∈ Ici ρUpperStar,
        ‖iteratedDeriv n P₂ ρ‖ ≤ CUpperStar * ρ ^ (-flat - (n : ℝ)))

/-- Unfolding lemma for `CompressibleEuler.TwoExponentBarotropicEOS`. -/
theorem twoExponentBarotropicEOS_def (P : ℝ → ℝ) (γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂ : ℝ) :
    TwoExponentBarotropicEOS P γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂ ↔
      1 < γ₂ ∧ γ₂ ≤ γ₁ ∧ γ₁ < 3 ∧ 0 < ρStar ∧ ρStar < ρUpperStar ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
        IsStrictlyHyperbolicGenuinelyNonlinearEOS P ∧
        ∃ P₁ P₂ : ℝ → ℝ, ∃ CStar CUpperStar flat : ℝ,
          0 < CStar ∧ 0 < CUpperStar ∧ 0 < flat ∧
          ContDiffOn ℝ 4 P₁ (Ioi 0) ∧ ContDiffOn ℝ 4 P₂ (Ioi 0) ∧
          (∀ ρ ∈ Ico 0 ρStar, P ρ = κ₁ * ρ ^ γ₁ * (1 + P₁ ρ)) ∧
          (∀ ρ ∈ Ici ρUpperStar, P ρ = κ₂ * ρ ^ γ₂ * (1 + P₂ ρ)) ∧
          (∀ n ≤ 4, ∀ ρ ∈ Ioo 0 ρStar,
            ‖iteratedDeriv n P₁ ρ‖ ≤ CStar * ρ ^ (γ₁ - 1 - (n : ℝ))) ∧
          (∀ n ≤ 4, ∀ ρ ∈ Ici ρUpperStar,
            ‖iteratedDeriv n P₂ ρ‖ ≤ CUpperStar * ρ ^ (-flat - (n : ℝ))) := Iff.rfl

@[simp]
theorem twoExponentBarotropicEOS_iff (P : ℝ → ℝ) (γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂ : ℝ) :
    TwoExponentBarotropicEOS P γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂ ↔
      1 < γ₂ ∧ γ₂ ≤ γ₁ ∧ γ₁ < 3 ∧ 0 < ρStar ∧ ρStar < ρUpperStar ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
        IsStrictlyHyperbolicGenuinelyNonlinearEOS P ∧
        ∃ P₁ P₂ : ℝ → ℝ, ∃ CStar CUpperStar flat : ℝ,
          0 < CStar ∧ 0 < CUpperStar ∧ 0 < flat ∧
          ContDiffOn ℝ 4 P₁ (Ioi 0) ∧ ContDiffOn ℝ 4 P₂ (Ioi 0) ∧
          (∀ ρ ∈ Ico 0 ρStar, P ρ = κ₁ * ρ ^ γ₁ * (1 + P₁ ρ)) ∧
          (∀ ρ ∈ Ici ρUpperStar, P ρ = κ₂ * ρ ^ γ₂ * (1 + P₂ ρ)) ∧
          (∀ n ≤ 4, ∀ ρ ∈ Ioo 0 ρStar,
            ‖iteratedDeriv n P₁ ρ‖ ≤ CStar * ρ ^ (γ₁ - 1 - (n : ℝ))) ∧
          (∀ n ≤ 4, ∀ ρ ∈ Ici ρUpperStar,
            ‖iteratedDeriv n P₂ ρ‖ ≤ CUpperStar * ρ ^ (-flat - (n : ℝ))) := Iff.rfl

private lemma isStrictlyHyperbolicGenuinelyNonlinearEOS_sq :
    IsStrictlyHyperbolicGenuinelyNonlinearEOS (fun ρ : ℝ ↦ ρ ^ (2 : ℝ)) := by
  have hfun : (fun ρ : ℝ ↦ ρ ^ (2 : ℝ)) = (fun ρ : ℝ ↦ ρ ^ 2) :=
    funext fun ρ ↦ Real.rpow_two ρ
  rw [hfun]
  have hcd : ContDiff ℝ ⊤ (fun ρ : ℝ ↦ ρ ^ 2) := contDiff_id.pow 2
  refine ⟨hcd.contDiffOn.of_le le_top, hcd.contDiffOn.of_le le_top, fun ρ hρ ↦ ?_⟩
  have hd1 : ∀ x : ℝ, deriv (fun z : ℝ ↦ z ^ 2) x = 2 * x := fun x ↦ by
    simp [(hasDerivAt_pow 2 x).deriv]
  have hd1_eq : deriv (fun z : ℝ ↦ z ^ 2) = fun x : ℝ ↦ 2 * x := funext hd1
  have hd2 : iteratedDeriv 2 (fun z : ℝ ↦ z ^ 2) ρ = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq]
    simp [((hasDerivAt_id' ρ).const_mul (2 : ℝ)).deriv]
  rw [hd1 ρ, hd2]
  exact ⟨by linarith, by linarith⟩

/-- Positive witness: the quadratic pressure law $P(\rho) = \rho^2$ satisfies
`IsStrictlyHyperbolicGenuinelyNonlinearEOS`. -/
theorem exists_strictlyHyperbolicGenuinelyNonlinearEOS_polytropic :
    ∃ P : ℝ → ℝ, IsStrictlyHyperbolicGenuinelyNonlinearEOS P :=
  ⟨fun ρ ↦ ρ ^ (2 : ℝ), isStrictlyHyperbolicGenuinelyNonlinearEOS_sq⟩

/-- Negative witness: the identically zero pressure law fails
`IsStrictlyHyperbolicGenuinelyNonlinearEOS`. -/
theorem not_isStrictlyHyperbolicGenuinelyNonlinearEOS_zero :
    ¬ IsStrictlyHyperbolicGenuinelyNonlinearEOS (fun _ ↦ 0) := by
  intro hP
  have h1 := (hP.2.2 1 zero_lt_one).1
  simp at h1

/-- Positive witness: the quadratic polytropic gas $P(\rho) = \rho^2$ with
$\gamma_1 = \gamma_2 = 2$ satisfies `TwoExponentBarotropicEOS`. -/
theorem exists_twoExponentBarotropicEOS_polytropic :
    ∃ P γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂,
      TwoExponentBarotropicEOS P γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂ := by
  refine ⟨fun ρ ↦ ρ ^ (2 : ℝ), 2, 2, 1, 2, 1, 1, ?_⟩
  refine ⟨by norm_num, le_rfl, by norm_num, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one,
    isStrictlyHyperbolicGenuinelyNonlinearEOS_sq,
    fun _ ↦ 0, fun _ ↦ 0, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
    contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_⟩
  · intro ρ _; simp
  · intro ρ _; simp
  · intro n _ ρ hρ
    rw [iteratedDeriv_fun_const_zero, norm_zero, one_mul]
    exact Real.rpow_nonneg hρ.1.le _
  · intro n _ ρ hρ
    rw [iteratedDeriv_fun_const_zero, norm_zero, one_mul]
    have hρ_nonneg : (0 : ℝ) ≤ ρ := le_trans (by norm_num) hρ
    exact Real.rpow_nonneg hρ_nonneg _

/-- Negative witness: `TwoExponentBarotropicEOS` fails whenever $\gamma_1 \ge 3$. -/
theorem not_twoExponentBarotropicEOS_gamma_ge_three
    (P : ℝ → ℝ) (γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂ : ℝ) (hγ₁ : 3 ≤ γ₁) :
    ¬ TwoExponentBarotropicEOS P γ₁ γ₂ ρStar ρUpperStar κ₁ κ₂ := by
  intro hP
  linarith [hP.2.2.1]

end TwoExponentEOS

end CompressibleEuler
