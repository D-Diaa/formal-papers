module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.RotatingFluidOperators
public import PaperLib.Analysis.PrimitiveEquations.SlabGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Geophysical Dimensionless Numbers, Multi-Scale Regimes, and PDE Nondimensionalization

Foundational dimensionless numbers, multi-scale asymptotic scaling regimes, Besov Lipschitz
thresholds, Brunt–Väisälä buoyancy oscillations, and chain-rule nondimensionalization theorems for
compressible continuity and rotating incompressible Navier–Stokes equations on
`EuclideanSpace ℝ (Fin 3)`:

1. **Dimensionless geophysical numbers and scaling identities**: `rotationCriterion`,
   `temporalRossbyNumber`, `rossbyNumber`, `ekmanNumber`, `richardsonNumber`,
   `stratificationEnergyRatio`, `rossbyDeformationRadius`, `froudeNumber`,
   `hydraulicFroudeNumber`, `machNumber`, `reynoldsNumber`, `strouhalNumber`, geostrophic pressure
   and horizontal momentum scale ratios, obstacle stratification deflection identities, and the
   Froude–Richardson link.
2. **Multi-scale power-law regimes and Besov Lipschitz condition**: `lowStratificationRatio`,
   asymptotic vanishing for `n < m`, critical and beyond-critical scaling regimes, and
   `BesovLipschitzCondition` with $H^s(\mathbb{R}^2)$ and $B^1_{\infty,1}$ characterizations.
3. **Brunt–Väisälä frequency and buoyancy harmonic oscillation ODE**: `bruntVaisalaFreqSq`,
   positivity under stable stratification, buoyancy restoring force derivative, harmonic oscillator
   solutions, and buoyancy energy conservation.
4. **Chain-rule PDE nondimensionalization and non-degenerate witnesses**: `rescaledScalar`,
   `rescaledVec`, temporal and spatial chain-rule identities for `deriv`, `fderiv`, `gradient`,
   `TauCeti.PDE.pointwiseDiv`, `TauCeti.PDE.directionalConvection`, and `Δ`,
   `isentropic_continuity_nondim`, `rotating_navier_stokes_nondim`, and explicit nonzero
   solutions.

## Main declarations

* `GeophysicalFluid.rotationCriterion`, `GeophysicalFluid.temporalRossbyNumber`,
  `GeophysicalFluid.rossbyNumber`, `GeophysicalFluid.ekmanNumber`,
  `GeophysicalFluid.richardsonNumber`, `GeophysicalFluid.stratificationEnergyRatio`,
  `GeophysicalFluid.rossbyDeformationRadius`, `GeophysicalFluid.froudeNumber`,
  `GeophysicalFluid.hydraulicFroudeNumber`, `GeophysicalFluid.machNumber`,
  `GeophysicalFluid.reynoldsNumber`, `GeophysicalFluid.strouhalNumber`.
* `GeophysicalFluid.rotationCriterion_eq_two_pi_mul_rossbyNumber`,
  `GeophysicalFluid.stratificationEnergyRatio_eq_inv_two_richardsonNumber`,
  `GeophysicalFluid.rossbyDeformationRadius_sq`,
  `GeophysicalFluid.geostrophic_vertical_coriolis_pressure_ratio`,
  `GeophysicalFluid.geostrophic_buoyancy_pressure_ratio`,
  `GeophysicalFluid.horizontal_momentum_scale_ratios`,
  `GeophysicalFluid.obstacle_stratification_deflection`,
  `GeophysicalFluid.froudeNumber_inv_sq_eq_richardsonNumber`.
* `GeophysicalFluid.lowStratificationRatio`,
  `GeophysicalFluid.lowStratificationRatio_eq_rpow_sub`,
  `GeophysicalFluid.tendsto_lowStratificationRatio_zero`,
  `GeophysicalFluid.critical_scaling_low_stratification`,
  `GeophysicalFluid.beyond_critical_scaling_low_stratification`,
  `GeophysicalFluid.BesovLipschitzCondition`,
  `GeophysicalFluid.besovLipschitzCondition_iff_inv_toReal`,
  `GeophysicalFluid.besovLipschitzCondition_H_s_two_iff`,
  `GeophysicalFluid.besovLipschitzCondition_critical_B1_infty_1`,
  `GeophysicalFluid.not_besovLipschitzCondition_of_lt_one`.
* `GeophysicalFluid.bruntVaisalaFreqSq`, `GeophysicalFluid.bruntVaisalaFreqSq_pos`,
  `GeophysicalFluid.hasDerivAt_buoyancyForce`,
  `GeophysicalFluid.buoyancyForce_deriv_eq_neg_bruntVaisalaFreqSq`,
  `GeophysicalFluid.buoyancyForce_deriv_neg_of_stable`,
  `GeophysicalFluid.buoyancy_harmonic_oscillator_sol`,
  `GeophysicalFluid.buoyancy_oscillator_energy_const`.
* `GeophysicalFluid.rescaledScalar`, `GeophysicalFluid.rescaledVec`,
  `GeophysicalFluid.isentropic_continuity_nondim`,
  `GeophysicalFluid.rotating_navier_stokes_nondim`,
  `GeophysicalFluid.exists_rotating_navier_stokes_nondim_witness`,
  `GeophysicalFluid.exists_buoyancy_harmonic_oscillator_witness`.
-/

public section

noncomputable section

namespace GeophysicalFluid

open InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

private lemma finThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-! ### 1. Dimensionless geophysical numbers and scaling identities -/

section DimensionlessNumbers

/-- Rotation criterion $\mathrm{Cr} = \frac{2 \pi U}{\Omega L}$. -/
@[expose] def rotationCriterion (Ω U L : ℝ) : ℝ := 2 * Real.pi * U / (Ω * L)

/-- Definitional unfolding of `rotationCriterion`. -/
@[simp] theorem rotationCriterion_def (Ω U L : ℝ) :
    rotationCriterion Ω U L = 2 * Real.pi * U / (Ω * L) := rfl

/-- Temporal Rossby number $\mathrm{Ro}_T = \frac{1}{\Omega T}$. -/
@[expose] def temporalRossbyNumber (Ω T : ℝ) : ℝ := 1 / (Ω * T)

/-- Definitional unfolding of `temporalRossbyNumber`. -/
@[simp] theorem temporalRossbyNumber_def (Ω T : ℝ) :
    temporalRossbyNumber Ω T = 1 / (Ω * T) := rfl

/-- Rossby number $\mathrm{Ro} = \frac{U}{\Omega L}$. -/
@[expose] def rossbyNumber (Ω U L : ℝ) : ℝ := U / (Ω * L)

/-- Definitional unfolding of `rossbyNumber`. -/
@[simp] theorem rossbyNumber_def (Ω U L : ℝ) :
    rossbyNumber Ω U L = U / (Ω * L) := rfl

/-- Ekman number $\mathrm{Ek} = \frac{\nu}{\Omega H^2}$. -/
@[expose] def ekmanNumber (ν Ω H : ℝ) : ℝ := ν / (Ω * H ^ 2)

/-- Definitional unfolding of `ekmanNumber`. -/
@[simp] theorem ekmanNumber_def (ν Ω H : ℝ) :
    ekmanNumber ν Ω H = ν / (Ω * H ^ 2) := rfl

/-- Bulk Richardson number $\mathrm{Ri} = \frac{g H \Delta\rho}{\rho_0 U^2}$. -/
@[expose] def richardsonNumber (g H Δρ ρ₀ U : ℝ) : ℝ := g * H * Δρ / (ρ₀ * U ^ 2)

/-- Definitional unfolding of `richardsonNumber`. -/
@[simp] theorem richardsonNumber_def (g H Δρ ρ₀ U : ℝ) :
    richardsonNumber g H Δρ ρ₀ U = g * H * Δρ / (ρ₀ * U ^ 2) := rfl

/-- Ratio of kinetic to potential stratification energy
$\frac{\frac{1}{2} \rho_0 U^2}{g H \Delta\rho}$. -/
@[expose] def stratificationEnergyRatio (ρ₀ U g H Δρ : ℝ) : ℝ :=
  (1 / 2 * ρ₀ * U ^ 2) / (g * H * Δρ)

/-- Definitional unfolding of `stratificationEnergyRatio`. -/
@[simp] theorem stratificationEnergyRatio_def (ρ₀ U g H Δρ : ℝ) :
    stratificationEnergyRatio ρ₀ U g H Δρ = (1 / 2 * ρ₀ * U ^ 2) / (g * H * Δρ) := rfl

/-- Internal Rossby deformation radius $L_d = \frac{\sqrt{(\Delta\rho / \rho_0) g H}}{\Omega}$.
-/
@[expose] def rossbyDeformationRadius (Ω Δρ ρ₀ g H : ℝ) : ℝ :=
  Real.sqrt ((Δρ / ρ₀) * g * H) / Ω

/-- Definitional unfolding of `rossbyDeformationRadius`. -/
@[simp] theorem rossbyDeformationRadius_def (Ω Δρ ρ₀ g H : ℝ) :
    rossbyDeformationRadius Ω Δρ ρ₀ g H = Real.sqrt ((Δρ / ρ₀) * g * H) / Ω := rfl

/-- Internal Froude number $\mathrm{Fr} = \frac{U}{N H}$. -/
@[expose] def froudeNumber (U N H : ℝ) : ℝ := U / (N * H)

/-- Definitional unfolding of `froudeNumber`. -/
@[simp] theorem froudeNumber_def (U N H : ℝ) :
    froudeNumber U N H = U / (N * H) := rfl

/-- Hydraulic Froude number $\mathrm{Fr}_h = \frac{U}{\sqrt{g L}}$. -/
@[expose] def hydraulicFroudeNumber (U g L : ℝ) : ℝ := U / Real.sqrt (g * L)

/-- Definitional unfolding of `hydraulicFroudeNumber`. -/
@[simp] theorem hydraulicFroudeNumber_def (U g L : ℝ) :
    hydraulicFroudeNumber U g L = U / Real.sqrt (g * L) := rfl

/-- Mach number $\mathrm{Ma} = \frac{U}{c}$. -/
@[expose] def machNumber (U c : ℝ) : ℝ := U / c

/-- Definitional unfolding of `machNumber`. -/
@[simp] theorem machNumber_def (U c : ℝ) :
    machNumber U c = U / c := rfl

/-- Reynolds number $\mathrm{Re} = \frac{\rho U L}{\mu}$. -/
@[expose] def reynoldsNumber (ρ U L μ : ℝ) : ℝ := ρ * U * L / μ

/-- Definitional unfolding of `reynoldsNumber`. -/
@[simp] theorem reynoldsNumber_def (ρ U L μ : ℝ) :
    reynoldsNumber ρ U L μ = ρ * U * L / μ := rfl

/-- Strouhal number $\mathrm{St} = \frac{L}{U T}$. -/
@[expose] def strouhalNumber (L U T : ℝ) : ℝ := L / (U * T)

/-- Definitional unfolding of `strouhalNumber`. -/
@[simp] theorem strouhalNumber_def (L U T : ℝ) :
    strouhalNumber L U T = L / (U * T) := rfl

/-- Relation between the rotation criterion and the Rossby number:
$\mathrm{Cr} = 2 \pi \, \mathrm{Ro}$ for $\Omega \ne 0$ and $L \ne 0$. -/
theorem rotationCriterion_eq_two_pi_mul_rossbyNumber {Ω U L : ℝ}
    (hΩ : Ω ≠ 0) (hL : L ≠ 0) :
    rotationCriterion Ω U L = 2 * Real.pi * rossbyNumber Ω U L := by
  simp only [rotationCriterion_def, rossbyNumber_def]
  field_simp

/-- Relation between the kinetic-to-stratification energy ratio and the Richardson number:
$\frac{\frac{1}{2} \rho_0 U^2}{g H \Delta\rho} = (2 \, \mathrm{Ri})^{-1}$ for nonzero scales. -/
theorem stratificationEnergyRatio_eq_inv_two_richardsonNumber {ρ₀ U g H Δρ : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (hU : U ≠ 0) (hg : g ≠ 0) (hH : H ≠ 0) (hΔρ : Δρ ≠ 0) :
    stratificationEnergyRatio ρ₀ U g H Δρ = (2 * richardsonNumber g H Δρ ρ₀ U)⁻¹ := by
  simp only [stratificationEnergyRatio_def, richardsonNumber_def]
  field_simp

/-- Squared internal Rossby deformation radius
$L_d^2 = \frac{(\Delta\rho / \rho_0) g H}{\Omega^2}$ for $\Omega \ne 0$, $\rho_0 \ne 0$, and
non-negative reduced-gravity product. -/
theorem rossbyDeformationRadius_sq {Ω Δρ ρ₀ g H : ℝ}
    (hΩ : Ω ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hnonneg : 0 ≤ (Δρ / ρ₀) * g * H) :
    rossbyDeformationRadius Ω Δρ ρ₀ g H ^ 2 = ((Δρ / ρ₀) * g * H) / Ω ^ 2 := by
  rw [rossbyDeformationRadius_def]
  have hnonneg' : 0 ≤ Δρ * g * H / ρ₀ := by
    simpa only [div_mul_eq_mul_div] using hnonneg
  field_simp
  rw [Real.sq_sqrt hnonneg']
  field_simp

/-- At the internal Rossby deformation radius $L = L_d$ and gravity-wave speed
$U = \sqrt{(\Delta\rho / \rho_0) g H}$, both the Rossby number and Richardson number equal $1$.
-/
theorem rossbyDeformationRadius_unit_rossby_and_richardson {Ω Δρ ρ₀ g H : ℝ}
    (hΩ : 0 < Ω) (hΔρ : 0 < Δρ) (hρ₀ : 0 < ρ₀) (hg : 0 < g) (hH : 0 < H) :
    let U := Real.sqrt ((Δρ / ρ₀) * g * H)
    let L := rossbyDeformationRadius Ω Δρ ρ₀ g H
    rossbyNumber Ω U L = 1 ∧ richardsonNumber g H Δρ ρ₀ U = 1 := by
  intro U L
  have hprod : 0 < (Δρ / ρ₀) * g * H := mul_pos (mul_pos (div_pos hΔρ hρ₀) hg) hH
  have hU_pos : 0 < U := Real.sqrt_pos.mpr hprod
  have hU_sq : U ^ 2 = (Δρ / ρ₀) * g * H := Real.sq_sqrt hprod.le
  constructor
  · simp only [rossbyNumber_def, L, rossbyDeformationRadius_def]
    change U / (Ω * (U / Ω)) = 1
    rw [mul_div_cancel₀ U hΩ.ne', div_self hU_pos.ne']
  · simp only [richardsonNumber_def, hU_sq]
    field_simp

/-- Geostrophic vertical-to-Coriolis pressure gradient ratio: with
$P = \rho_0 \Omega L U$ and nonzero scales, $\frac{\Omega U}{P / (\rho_0 H)} = \frac{H}{L}$. -/
theorem geostrophic_vertical_coriolis_pressure_ratio {ρ₀ Ω U L H : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (hΩ : Ω ≠ 0) (hU : U ≠ 0) (hL : L ≠ 0) (hH : H ≠ 0) :
    let P := ρ₀ * Ω * L * U
    (Ω * U) / (P / (ρ₀ * H)) = H / L := by
  intro P
  dsimp only [P]
  field_simp

/-- Geostrophic buoyancy-to-pressure ratio: with $P = \rho_0 \Omega L U$ and nonzero
$\rho_0, \Omega, L, U$, $\frac{g H \Delta\rho}{P} = \mathrm{Ro} \cdot \mathrm{Ri}$. -/
theorem geostrophic_buoyancy_pressure_ratio {g H Δρ ρ₀ Ω L U : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (hΩ : Ω ≠ 0) (hL : L ≠ 0) (hU : U ≠ 0) :
    let P := ρ₀ * Ω * L * U
    g * H * Δρ / P = rossbyNumber Ω U L * richardsonNumber g H Δρ ρ₀ U := by
  intro P
  dsimp only [P]
  simp only [rossbyNumber_def, richardsonNumber_def]
  field_simp

/-- Horizontal momentum scale ratios obtained by dividing the unsteady, horizontal advective,
vertical advective, Coriolis, and viscous scales by $\Omega U$ for nonzero $\Omega, U, L, T, H$.
-/
theorem horizontal_momentum_scale_ratios {Ω U L T H : ℝ} (W ν : ℝ)
    (hΩ : Ω ≠ 0) (hU : U ≠ 0) (hL : L ≠ 0) (hT : T ≠ 0) (hH : H ≠ 0) :
    (U / T) / (Ω * U) = temporalRossbyNumber Ω T ∧
      (U ^ 2 / L) / (Ω * U) = rossbyNumber Ω U L ∧
      (W * U / H) / (Ω * U) = (W * L / (U * H)) * rossbyNumber Ω U L ∧
      (Ω * U) / (Ω * U) = 1 ∧
      (ν * U / H ^ 2) / (Ω * U) = ekmanNumber ν Ω H := by
  simp only [temporalRossbyNumber_def, rossbyNumber_def, ekmanNumber_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
  · exact div_self (mul_ne_zero hΩ hU)
  · field_simp

/-- Froude subcriticality characterization $\mathrm{Fr} < 1 \iff U < N H$ for $N > 0$ and $H > 0$.
-/
theorem froudeNumber_lt_one_iff {U N H : ℝ} (hN : 0 < N) (hH : 0 < H) :
    froudeNumber U N H < 1 ↔ U < N * H := by
  rw [froudeNumber_def, div_lt_one (mul_pos hN hH)]

/-- Obstacle stratification deflection identities relating streamline vertical displacement
$\Delta z$, vertical velocity $W$, pressure perturbation $\Delta P$, and internal Froude number.
-/
theorem obstacle_stratification_deflection
    {W U Δz L Δρ ρ₀ N g ΔP H : ℝ}
    (hL : L ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hg : g ≠ 0) (hU : U ≠ 0) (hN : 0 < N) (hH : 0 < H)
    (hW : W = U * Δz / L)
    (hΔρ : Δρ = (ρ₀ * N ^ 2 / g) * Δz)
    (hΔP : ΔP = g * H * Δρ)
    (hmom : U ^ 2 / L = ΔP / (ρ₀ * L)) :
    U ^ 2 = N ^ 2 * H * Δz ∧
      (W / H) / (U / L) = Δz / H ∧
      Δz / H = froudeNumber U N H ^ 2 ∧
      (froudeNumber U N H < 1 ↔ U < N * H) := by
  have hU2 : U ^ 2 = N ^ 2 * H * Δz := by
    have h1 : U ^ 2 / L = (N ^ 2 * H * Δz) / L := by
      rw [hmom, hΔP, hΔρ]
      field_simp
    exact (div_left_inj₀ hL).mp h1
  refine ⟨hU2, ?_, ?_, froudeNumber_lt_one_iff hN hH⟩
  · rw [hW]
    have hH_ne : H ≠ 0 := hH.ne'
    field_simp
  · rw [froudeNumber_def, div_pow, hU2]
    have hN_ne : N ≠ 0 := hN.ne'
    have hH_ne : H ≠ 0 := hH.ne'
    field_simp

/-- Link between the internal Froude number and bulk Richardson number:
for $U, N, \rho_0, H \ne 0$ with $N^2 = \frac{g \Delta\rho}{\rho_0 H}$,
$(\mathrm{Fr}^{-1})^2 = \mathrm{Ri}$. -/
theorem froudeNumber_inv_sq_eq_richardsonNumber {U N g H Δρ ρ₀ : ℝ}
    (hU : U ≠ 0) (hN : N ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hH : H ≠ 0)
    (hN2 : N ^ 2 = g * Δρ / (ρ₀ * H)) :
    (froudeNumber U N H)⁻¹ ^ 2 = richardsonNumber g H Δρ ρ₀ U := by
  have hFr : froudeNumber U N H ≠ 0 := div_ne_zero hU (mul_ne_zero hN hH)
  apply mul_left_cancel₀ (pow_ne_zero 2 hFr)
  rw [← mul_pow, mul_inv_cancel₀ hFr, one_pow, froudeNumber_def, richardsonNumber_def]
  field_simp
  rw [hN2]
  field_simp

end DimensionlessNumbers

/-! ### 2. Multi-scale power-law regimes and Besov Lipschitz condition -/

section MultiScaleRegimes

/-- Low-stratification power-law ratio $\varepsilon^m / \varepsilon^n$ for $\mathrm{Ma} =
\varepsilon^m$ and $\mathrm{Fr} = \varepsilon^n$. -/
@[expose] def lowStratificationRatio (m n ε : ℝ) : ℝ := ε ^ m / ε ^ n

/-- Definitional unfolding of `lowStratificationRatio`. -/
@[simp] theorem lowStratificationRatio_def (m n ε : ℝ) :
    lowStratificationRatio m n ε = ε ^ m / ε ^ n := rfl

/-- Simplification of `lowStratificationRatio` to $\varepsilon^{m - n}$ for $\varepsilon > 0$. -/
theorem lowStratificationRatio_eq_rpow_sub {m n ε : ℝ} (hε : 0 < ε) :
    lowStratificationRatio m n ε = ε ^ (m - n) := by
  rw [lowStratificationRatio_def, Real.rpow_sub hε]

/-- In the low-stratification regime $n < m$, $\varepsilon^m / \varepsilon^n \to 0$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_lowStratificationRatio_zero {m n : ℝ} (hnm : n < m) :
    Filter.Tendsto (lowStratificationRatio m n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsub_pos : 0 < m - n := sub_pos.mpr hnm
  have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ (m - n)) 0 :=
    Real.continuousAt_rpow_const 0 (m - n) (Or.inr hsub_pos.le)
  have htend : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (m - n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℝ) ^ (m - n) = 0 := Real.zero_rpow hsub_pos.ne'
    simpa only [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (lowStratificationRatio_eq_rpow_sub hε).symm

/-- Critical acoustic–stratification scaling $n = m / 2$ satisfies $n < m$ whenever $m > 0$. -/
theorem critical_scaling_low_stratification {m : ℝ} (hm : 0 < m) : m / 2 < m := by
  linarith

/-- Beyond-critical multi-scale regimes satisfy $n < m$. -/
theorem beyond_critical_scaling_low_stratification {m n : ℝ}
    (h : (1 < m ∧ m < 2 * n ∧ 2 * n ≤ m + 1) ∨ (m = 1 ∧ (1 : ℝ) / 2 < n ∧ n < 1)) :
    n < m := by
  rcases h with ⟨_, _, _⟩ | ⟨rfl, _, _⟩ <;> linarith

/-- Besov–Lipschitz embedding threshold $B^s_{p,r}(\mathbb{R}^d) \hookrightarrow
W^{1,\infty}(\mathbb{R}^d)$ for $p, r \in [1, \infty]$. -/
@[expose] def BesovLipschitzCondition (d : ℕ) (s : ℝ) (p r : ENNReal) : Prop :=
  1 ≤ p ∧ 1 ≤ r ∧
    ((p ≠ ⊤ ∧ 1 + (d : ℝ) / p.toReal < s) ∨
      (p = ⊤ ∧ 1 < s) ∨
      (p ≠ ⊤ ∧ s = 1 + (d : ℝ) / p.toReal ∧ r = 1) ∨
      (p = ⊤ ∧ s = 1 ∧ r = 1))

/-- Characterization of `BesovLipschitzCondition`. -/
@[simp] theorem besovLipschitzCondition_iff (d : ℕ) (s : ℝ) (p r : ENNReal) :
    BesovLipschitzCondition d s p r ↔
      1 ≤ p ∧ 1 ≤ r ∧
        ((p ≠ ⊤ ∧ 1 + (d : ℝ) / p.toReal < s) ∨
          (p = ⊤ ∧ 1 < s) ∨
          (p ≠ ⊤ ∧ s = 1 + (d : ℝ) / p.toReal ∧ r = 1) ∨
          (p = ⊤ ∧ s = 1 ∧ r = 1)) := Iff.rfl

/-- Unified Besov–Lipschitz characterization across all $p, r \in [1, \infty]$ using the exact
reciprocal `p⁻¹.toReal` (where `(⊤ : ENNReal)⁻¹ = 0`). -/
theorem besovLipschitzCondition_iff_inv_toReal (d : ℕ) (s : ℝ) (p r : ENNReal) :
    BesovLipschitzCondition d s p r ↔
      1 ≤ p ∧ 1 ≤ r ∧
        (1 + (d : ℝ) * p⁻¹.toReal < s ∨ (s = 1 + (d : ℝ) * p⁻¹.toReal ∧ r = 1)) := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp [ENNReal.inv_top]
  · simp [hp, ENNReal.toReal_inv, div_eq_mul_inv]

/-- Sobolev specialization $H^s(\mathbb{R}^2) = B^s_{2,2}(\mathbb{R}^2)$: the Besov–Lipschitz
condition holds if and only if $s > 2$. -/
theorem besovLipschitzCondition_H_s_two_iff (s : ℝ) :
    BesovLipschitzCondition 2 s 2 2 ↔ 2 < s := by
  rw [besovLipschitzCondition_iff_inv_toReal]
  have h12 : (1 : ENNReal) ≤ 2 := by norm_num
  have h2ne1 : (2 : ENNReal) ≠ 1 := by norm_num
  have hinv : (2 : ENNReal)⁻¹.toReal = (2 : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp only [h12, h2ne1, hinv, true_and, and_false, or_false]
  norm_num

/-- Endpoint critical Besov space $B^1_{\infty,1}(\mathbb{R}^d)$ satisfies the Besov–Lipschitz
condition in every dimension $d$. -/
theorem besovLipschitzCondition_critical_B1_infty_1 (d : ℕ) :
    BesovLipschitzCondition d 1 ⊤ 1 := by
  simp

/-- Exponents strictly below $1$ violate the Besov–Lipschitz embedding threshold condition. -/
theorem not_besovLipschitzCondition_of_lt_one {d : ℕ} {s : ℝ} {p r : ENNReal}
    (h : p < 1 ∨ r < 1) : ¬ BesovLipschitzCondition d s p r := by
  rintro ⟨hp, hr, _⟩
  rcases h with hp' | hr'
  · exact not_lt_of_ge hp hp'
  · exact not_lt_of_ge hr hr'

end MultiScaleRegimes

/-! ### 3. Brunt–Väisälä frequency and buoyancy harmonic oscillation ODE -/

section BruntVaisala

/-- Squared Brunt–Väisälä buoyancy frequency $N^2 = -\frac{g}{\rho_0} \frac{d\rho}{dz}$. -/
@[expose] def bruntVaisalaFreqSq (g ρ₀ dρdz : ℝ) : ℝ := -(g / ρ₀) * dρdz

/-- Definitional unfolding of `bruntVaisalaFreqSq`. -/
@[simp] theorem bruntVaisalaFreqSq_def (g ρ₀ dρdz : ℝ) :
    bruntVaisalaFreqSq g ρ₀ dρdz = -(g / ρ₀) * dρdz := rfl

/-- Positivity of $N^2$ under stable stratification ($g > 0$, $\rho_0 > 0$,
$\frac{d\rho}{dz} < 0$). -/
theorem bruntVaisalaFreqSq_pos {g ρ₀ dρdz : ℝ} (hg : 0 < g) (hρ₀ : 0 < ρ₀)
    (hdρ : dρdz < 0) : 0 < bruntVaisalaFreqSq g ρ₀ dρdz := by
  rw [bruntVaisalaFreqSq_def, neg_mul, neg_pos]
  exact mul_neg_of_pos_of_neg (div_pos hg hρ₀) hdρ

/-- Linearized buoyancy restoring force derivative at equilibrium displacement $h = 0$:
$\left.\frac{d}{dh}\right|_{h=0} g (\rho(z_0 + h) - \rho(z_0)) V = g \rho'(z_0) V$.
For an upward displacement $h > 0$ in a stably stratified fluid ($\rho'(z_0) < 0$), the ambient
density $\rho(z_0 + h)$ is smaller than the parcel density $\rho(z_0)$, yielding a downward
restoring force $F(h) = g (\rho(z_0 + h) - \rho(z_0)) V < 0$. -/
theorem hasDerivAt_buoyancyForce {ρ : ℝ → ℝ} {dρdz z₀ : ℝ} (g V : ℝ)
    (hρ : HasDerivAt ρ dρdz z₀) :
    HasDerivAt (fun h ↦ g * (ρ (z₀ + h) - ρ z₀) * V) (g * dρdz * V) 0 := by
  have hz : HasDerivAt (fun h : ℝ ↦ z₀ + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add z₀
  have hρ0 : HasDerivAt ρ dρdz (z₀ + 0) := by simpa only [add_zero] using hρ
  have hcomp : HasDerivAt (fun h : ℝ ↦ ρ (z₀ + h)) dρdz 0 :=
    (hρ0.comp 0 hz).congr_deriv (mul_one dρdz)
  have hdiff : HasDerivAt (fun h : ℝ ↦ ρ (z₀ + h) - ρ z₀) dρdz 0 :=
    hcomp.sub_const (ρ z₀)
  exact ((hdiff.const_mul g).mul_const V).congr_deriv (by ring)

/-- Link between the linearized buoyancy restoring-force derivative and the squared Brunt–Väisälä
frequency: for $\rho_0 \ne 0$, $g \rho'(z_0) V = -\rho_0 N^2 V$. -/
theorem buoyancyForce_deriv_eq_neg_bruntVaisalaFreqSq {g ρ₀ dρdz V : ℝ} (hρ₀ : ρ₀ ≠ 0) :
    g * dρdz * V = -(ρ₀ * bruntVaisalaFreqSq g ρ₀ dρdz * V) := by
  rw [bruntVaisalaFreqSq_def]
  field_simp

/-- Under stable stratification ($g > 0$, $\rho_0 > 0$, $V > 0$, $\rho'(z_0) < 0$), the linearized
buoyancy restoring-force derivative equals $-\rho_0 N^2 V$ and is strictly negative. -/
theorem buoyancyForce_deriv_neg_of_stable {g ρ₀ dρdz V : ℝ}
    (hg : 0 < g) (hρ₀ : 0 < ρ₀) (hV : 0 < V) (hdρ : dρdz < 0) :
    g * dρdz * V = -(ρ₀ * bruntVaisalaFreqSq g ρ₀ dρdz * V) ∧ g * dρdz * V < 0 := by
  have heq := buoyancyForce_deriv_eq_neg_bruntVaisalaFreqSq (g := g) (dρdz := dρdz) (V := V) hρ₀.ne'
  refine ⟨heq, ?_⟩
  rw [heq]
  exact neg_lt_zero.mpr (mul_pos (mul_pos hρ₀ (bruntVaisalaFreqSq_pos hg hρ₀ hdρ)) hV)

/-- Harmonic vertical parcel displacement $h(t) = A \cos(N t) + B \sin(N t)$ solves the
Brunt–Väisälä harmonic oscillator equation $h''(t) + N^2 h(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem buoyancy_harmonic_oscillator_sol (N A B t : ℝ) :
    let h : ℝ → ℝ := fun s ↦ A * Real.cos (N * s) + B * Real.sin (N * s)
    deriv (deriv h) t + N ^ 2 * h t = 0 := by
  intro h
  have hd1 : ∀ s : ℝ, HasDerivAt h (-A * N * Real.sin (N * s) + B * N * Real.cos (N * s)) s := by
    intro s
    have hNs : HasDerivAt (fun r : ℝ ↦ N * r) N s := by
      simpa using (hasDerivAt_id s).const_mul N
    have hcos : HasDerivAt (fun r : ℝ ↦ A * Real.cos (N * r))
        (-A * N * Real.sin (N * s)) s :=
      ((Real.hasDerivAt_cos (N * s)).comp s hNs).const_mul A |>.congr_deriv (by ring)
    have hsin : HasDerivAt (fun r : ℝ ↦ B * Real.sin (N * r))
        (B * N * Real.cos (N * s)) s :=
      ((Real.hasDerivAt_sin (N * s)).comp s hNs).const_mul B |>.congr_deriv (by ring)
    exact hcos.add hsin
  have hderiv_eq : deriv h = fun s ↦ -A * N * Real.sin (N * s) + B * N * Real.cos (N * s) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv h)
      (-A * N ^ 2 * Real.cos (N * t) - B * N ^ 2 * Real.sin (N * t)) t := by
    rw [hderiv_eq]
    have hNt : HasDerivAt (fun r : ℝ ↦ N * r) N t := by
      simpa using (hasDerivAt_id t).const_mul N
    have hsin : HasDerivAt (fun r : ℝ ↦ -A * N * Real.sin (N * r))
        (-A * N ^ 2 * Real.cos (N * t)) t :=
      ((Real.hasDerivAt_sin (N * t)).comp t hNt).const_mul (-A * N) |>.congr_deriv (by ring)
    have hcos : HasDerivAt (fun r : ℝ ↦ B * N * Real.cos (N * r))
        (-B * N ^ 2 * Real.sin (N * t)) t :=
      ((Real.hasDerivAt_cos (N * t)).comp t hNt).const_mul (B * N) |>.congr_deriv (by ring)
    exact (hsin.add hcos).congr_deriv (by ring)
  rw [hd2.deriv]
  dsimp only [h]
  ring

/-- Conservation of buoyancy mechanical energy: for any $C^2$ solution of
$h''(t) + N^2 h(t) = 0$, the total energy $\frac{1}{2} (h'(t))^2 + \frac{1}{2} N^2 h(t)^2$ has
zero time derivative everywhere. -/
theorem buoyancy_oscillator_energy_const {N : ℝ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hode : ∀ t, deriv (deriv h) t + N ^ 2 * h t = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2) * (deriv h s) ^ 2 + (1 / 2) * N ^ 2 * (h s) ^ 2) 0 t := by
  have hh_diff : DifferentiableAt ℝ h t := (hh.differentiable (by norm_num)) t
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ h) t :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) t
  have hh'_diff : DifferentiableAt ℝ (deriv h) t := by
    change DifferentiableAt ℝ (fun s ↦ fderiv ℝ h s 1) t
    exact hfd_diff.clm_apply (differentiableAt_const (1 : ℝ))
  have hkin : HasDerivAt (fun s ↦ (1 / 2) * (deriv h s) ^ 2)
      (deriv h t * deriv (deriv h) t) t :=
    ((hh'_diff.hasDerivAt.pow 2).const_mul (1 / 2)).congr_deriv (by ring)
  have hpot : HasDerivAt (fun s ↦ (1 / 2) * N ^ 2 * (h s) ^ 2)
      (N ^ 2 * h t * deriv h t) t :=
    ((hh_diff.hasDerivAt.pow 2).const_mul ((1 / 2) * N ^ 2)).congr_deriv (by ring)
  refine (hkin.add hpot).congr_deriv ?_
  calc deriv h t * deriv (deriv h) t + N ^ 2 * h t * deriv h t
      = deriv h t * (deriv (deriv h) t + N ^ 2 * h t) := by ring
    _ = deriv h t * 0 := by rw [hode t]
    _ = 0 := mul_zero _

/-- Time invariance of the buoyancy mechanical energy along any $C^2$ solution of
$h''(t) + N^2 h(t) = 0$. -/
theorem buoyancy_oscillator_energy_eq_init {N : ℝ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hode : ∀ t, deriv (deriv h) t + N ^ 2 * h t = 0) (t : ℝ) :
    (1 / 2) * (deriv h t) ^ 2 + (1 / 2) * N ^ 2 * (h t) ^ 2 =
      (1 / 2) * (deriv h 0) ^ 2 + (1 / 2) * N ^ 2 * (h 0) ^ 2 :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (buoyancy_oscillator_energy_const hh hode s).differentiableAt)
    (fun s ↦ (buoyancy_oscillator_energy_const hh hode s).deriv) t 0

end BruntVaisala

/-! ### 4. Chain-rule PDE nondimensionalization and non-degenerate witnesses -/

section PDENondimensionalization

/-- Dimensionless scalar field $f_*(t_*, x_*) = S^{-1} f(T t_*, L x_*)$. -/
@[expose] def rescaledScalar (T L S : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  S⁻¹ * f (T * q.1, L • q.2)

/-- Definitional unfolding of `rescaledScalar`. -/
theorem rescaledScalar_def (T L S : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) :
    rescaledScalar T L S f = fun q ↦ S⁻¹ * f (T * q.1, L • q.2) := rfl

/-- Evaluation formula for `rescaledScalar`. -/
@[simp] theorem rescaledScalar_apply (T L S : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    rescaledScalar T L S f q = S⁻¹ * f (T * q.1, L • q.2) := rfl

/-- Dimensionless vector field $u_*(t_*, x_*) = U^{-1} u(T t_*, L x_*)$. -/
@[expose] def rescaledVec (T L U : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  U⁻¹ • u (T * q.1, L • q.2)

/-- Definitional unfolding of `rescaledVec`. -/
theorem rescaledVec_def (T L U : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    rescaledVec T L U u = fun q ↦ U⁻¹ • u (T * q.1, L • q.2) := rfl

/-- Evaluation formula for `rescaledVec`. -/
@[simp] theorem rescaledVec_apply (T L U : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    rescaledVec T L U u q = U⁻¹ • u (T * q.1, L • q.2) := rfl

/-- Time derivative chain rule for `rescaledScalar`:
$\partial_{t_*} f_*(t_*, x_*) = \frac{T}{S} \partial_t f(T t_*, L x_*)$. -/
theorem deriv_rescaledScalar_time {T L S : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (fun s ↦ f (s, L • xStar)) (T * tStar)) :
    deriv (fun s ↦ rescaledScalar T L S f (s, xStar)) tStar =
      (T / S) * deriv (fun s ↦ f (s, L • xStar)) (T * tStar) := by
  have hT : HasDerivAt (fun s : ℝ ↦ T * s) T tStar := by
    simpa using (hasDerivAt_id tStar).const_mul T
  have hcomp : HasDerivAt (fun s ↦ f (T * s, L • xStar))
      (deriv (fun s ↦ f (s, L • xStar)) (T * tStar) * T) tStar :=
    hf.hasDerivAt.comp tStar hT
  have hscaled := (hcomp.const_mul S⁻¹).congr_deriv
    (show S⁻¹ * (deriv (fun s ↦ f (s, L • xStar)) (T * tStar) * T) =
      (T / S) * deriv (fun s ↦ f (s, L • xStar)) (T * tStar) by ring)
  simpa only [rescaledScalar_apply] using hscaled.deriv

/-- Time derivative chain rule for `rescaledVec`:
$\partial_{t_*} u_*(t_*, x_*) = \frac{T}{U} \partial_t u(T t_*, L x_*)$. -/
theorem deriv_rescaledVec_time {T L U : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ (fun s ↦ u (s, L • xStar)) (T * tStar)) :
    deriv (fun s ↦ rescaledVec T L U u (s, xStar)) tStar =
      (T / U) • deriv (fun s ↦ u (s, L • xStar)) (T * tStar) := by
  have hT : HasDerivAt (fun s : ℝ ↦ T * s) T tStar := by
    simpa using (hasDerivAt_id tStar).const_mul T
  have hcomp : HasDerivAt (fun s ↦ u (T * s, L • xStar))
      (T • deriv (fun s ↦ u (s, L • xStar)) (T * tStar)) tStar :=
    hu.hasDerivAt.scomp tStar hT
  have hscaled : HasDerivAt (fun s ↦ U⁻¹ • u (T * s, L • xStar))
      ((T / U) • deriv (fun s ↦ u (s, L • xStar)) (T * tStar)) tStar := by
    refine (hcomp.const_smul U⁻¹).congr_deriv ?_
    rw [smul_smul, inv_mul_eq_div]
  simpa only [rescaledVec_apply] using hscaled.deriv

private lemma fderiv_const_smul_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 3) → F} {c L : ℝ} {xStar : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (L • xStar)) :
    fderiv ℝ (fun y ↦ c • g (L • y)) xStar = (c * L) • fderiv ℝ g (L • xStar) := by
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ L • y)
      (L • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) xStar :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.const_smul L
  have hcomp : HasFDerivAt (fun y ↦ c • g (L • y))
      (c • (fderiv ℝ g (L • xStar)).comp
        (L • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) xStar :=
    (hg.hasFDerivAt.comp xStar hL).const_smul c
  rw [hcomp.fderiv]
  ext v
  simp [smul_smul]

/-- Spatial Fréchet derivative chain rule for `rescaledScalar`:
$D_{x_*} f_*(t_*, x_*) = \frac{L}{S} D_x f(T t_*, L x_*)$. -/
theorem fderiv_rescaledScalar_space {T L S : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (fun y ↦ f (T * tStar, y)) (L • xStar)) :
    fderiv ℝ (fun y ↦ rescaledScalar T L S f (tStar, y)) xStar =
      (L / S) • fderiv ℝ (fun y ↦ f (T * tStar, y)) (L • xStar) := by
  simpa only [rescaledScalar_apply, smul_eq_mul, inv_mul_eq_div] using
    fderiv_const_smul_comp_smul (c := S⁻¹) hf

/-- Spatial Fréchet derivative chain rule for `rescaledVec`:
$D_{x_*} u_*(t_*, x_*) = \frac{L}{U} D_x u(T t_*, L x_*)$. -/
theorem fderiv_rescaledVec_space {T L U : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ (fun y ↦ u (T * tStar, y)) (L • xStar)) :
    fderiv ℝ (fun y ↦ rescaledVec T L U u (tStar, y)) xStar =
      (L / U) • fderiv ℝ (fun y ↦ u (T * tStar, y)) (L • xStar) := by
  simpa only [rescaledVec_apply, inv_mul_eq_div] using
    fderiv_const_smul_comp_smul (c := U⁻¹) hu

/-- Spatial gradient chain rule for `rescaledScalar`:
$\nabla_{x_*} f_*(t_*, x_*) = \frac{L}{S} \nabla_x f(T t_*, L x_*)$. -/
theorem gradient_rescaledScalar_space {T L S : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (fun y ↦ f (T * tStar, y)) (L • xStar)) :
    ∇ (fun y ↦ rescaledScalar T L S f (tStar, y)) xStar =
      (L / S) • ∇ (fun y ↦ f (T * tStar, y)) (L • xStar) := by
  simp only [gradient, fderiv_rescaledScalar_space hf, map_smul]

/-- Pointwise divergence chain rule for `rescaledVec`:
$\mathrm{div}_{x_*} u_*(t_*, x_*) = \frac{L}{U} \mathrm{div}_x u(T t_*, L x_*)$. -/
theorem pointwiseDiv_rescaledVec_space {T L U : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ (fun y ↦ u (T * tStar, y)) (L • xStar)) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ rescaledVec T L U u (tStar, y)) xStar =
      (L / U) * TauCeti.PDE.pointwiseDiv (fun y ↦ u (T * tStar, y)) (L • xStar) := by
  simp only [TauCeti.PDE.pointwiseDiv_apply, fderiv_rescaledVec_space hu,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- Directional convection chain rule for `rescaledVec`:
$(u_* \cdot \nabla_{x_*}) v_*(t_*, x_*) = \frac{L}{U V} (u \cdot \nabla_x) v(T t_*, L x_*)$. -/
theorem directionalConvection_rescaledVec_space {T L U V : ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hv : DifferentiableAt ℝ (fun y ↦ v (T * tStar, y)) (L • xStar)) :
    TauCeti.PDE.directionalConvection
        (fun y ↦ rescaledVec T L U u (tStar, y))
        (fun y ↦ rescaledVec T L V v (tStar, y)) xStar =
      (L / (U * V)) • TauCeti.PDE.directionalConvection
        (fun y ↦ u (T * tStar, y)) (fun y ↦ v (T * tStar, y)) (L • xStar) := by
  rw [TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply,
    fderiv_rescaledVec_space hv, rescaledVec_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul]
  congr 1
  ring

private lemma laplacian_const_smul_comp_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {g : EuclideanSpace ℝ (Fin 3) → F} {c L : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)} (hg : ContDiffAt ℝ 2 g (L • xStar)) :
    Δ (fun y ↦ c • g (L • y)) xStar = (c * L ^ 2) • Δ g (L • xStar) := by
  let g₁ : EuclideanSpace ℝ (Fin 3) → F := fun z ↦ c • g z
  have h1 : Δ (fun y ↦ g₁ (L • y)) xStar = L ^ 2 • Δ g₁ (L • xStar) := by
    simp only [TauCeti.laplacian_comp_smul_right L g₁]
  have hdiff_ev : ∀ᶠ z in 𝓝 (L • xStar), DifferentiableAt ℝ g z :=
    (hg.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hfderiv_ev : fderiv ℝ g₁ =ᶠ[𝓝 (L • xStar)] fun z ↦ c • fderiv ℝ g z :=
    hdiff_ev.mono fun z hz ↦ (hz.hasFDerivAt.const_smul c).fderiv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) (L • xStar) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd2_eq : fderiv ℝ (fun z ↦ c • fderiv ℝ g z) (L • xStar) =
      c • fderiv ℝ (fderiv ℝ g) (L • xStar) :=
    (hfd_diff.hasFDerivAt.const_smul c).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ g₁) (L • xStar) = c • fderiv ℝ (fderiv ℝ g) (L • xStar) := by
    rw [hfderiv_ev.fderiv_eq, hfd2_eq]
  have hlap1 : Δ g₁ (L • xStar) = c • Δ g (L • xStar) := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfd2, map_smul]
  change Δ (fun y ↦ g₁ (L • y)) xStar = (c * L ^ 2) • Δ g (L • xStar)
  rw [h1, hlap1, smul_smul, mul_comm]

/-- Spatial Laplacian chain rule for `rescaledVec`:
$\Delta_{x_*} u_*(t_*, x_*) = \frac{L^2}{U} \Delta_x u(T t_*, L x_*)$. -/
theorem laplacian_rescaledVec_space {T L U : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffAt ℝ 2 (fun y ↦ u (T * tStar, y)) (L • xStar)) :
    Δ (fun y ↦ rescaledVec T L U u (tStar, y)) xStar =
      (L ^ 2 / U) • Δ (fun y ↦ u (T * tStar, y)) (L • xStar) := by
  simpa only [rescaledVec_apply, inv_mul_eq_div] using
    laplacian_const_smul_comp_smul (c := U⁻¹) hu

/-- Spatial Laplacian chain rule for `rescaledScalar`:
$\Delta_{x_*} f_*(t_*, x_*) = \frac{L^2}{S} \Delta_x f(T t_*, L x_*)$. -/
theorem laplacian_rescaledScalar_space {T L S : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {tStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 (fun y ↦ f (T * tStar, y)) (L • xStar)) :
    Δ (fun y ↦ rescaledScalar T L S f (tStar, y)) xStar =
      (L ^ 2 / S) • Δ (fun y ↦ f (T * tStar, y)) (L • xStar) := by
  simpa only [rescaledScalar_apply, smul_eq_mul, inv_mul_eq_div] using
    laplacian_const_smul_comp_smul (c := S⁻¹) hf

/-- **Nondimensionalization of the isentropic compressible continuity equation**:
with $T = L / U$, $S_p = \rho_0 U^2$, $S_\rho = \rho_0$, and $(t_*, x_*) = (t / T, L^{-1} x)$,
$$\mathrm{div}_x u(t, x) = -\frac{1}{\rho(t, x) c^2} \bigl(\partial_t p(t, x) +
  \langle u(t, x), \nabla_x p(t, x) \rangle\bigr)$$
holds if and only if the dimensionless fields $(\rho_*, p_*, u_*)$ satisfy
$$\mathrm{div}_{x_*} u_*(t_*, x_*) = -\frac{\mathrm{Ma}^2}{\rho_*(t_*, x_*)}
  \bigl(\partial_{t_*} p_*(t_*, x_*) +
    \langle u_*(t_*, x_*), \nabla_{x_*} p_*(t_*, x_*) \rangle\bigr).$$ -/
theorem isentropic_continuity_nondim
    {U L ρ₀ c : ℝ} (hU : U ≠ 0) (hL : L ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hc : c ≠ 0)
    {ρ p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hp : ContDiff ℝ 1 p) (hu : ContDiff ℝ 1 u)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hρ_ne : ρ (t, x) ≠ 0) :
    let T := L / U
    let S_p := ρ₀ * U ^ 2
    let S_ρ := ρ₀
    let tStar := t / T
    let xStar := L⁻¹ • x
    let ρStar := rescaledScalar T L S_ρ ρ
    let pStar := rescaledScalar T L S_p p
    let uStar := rescaledVec T L U u
    (TauCeti.PDE.pointwiseDiv (fun y ↦ u (t, y)) x =
      -(1 / (ρ (t, x) * c ^ 2)) *
        (deriv (fun s ↦ p (s, x)) t +
          ⟪u (t, x), ∇ (fun y ↦ p (t, y)) x⟫_ℝ)) ↔
    (TauCeti.PDE.pointwiseDiv (fun y ↦ uStar (tStar, y)) xStar =
      -((machNumber U c) ^ 2 / ρStar (tStar, xStar)) *
        (deriv (fun s ↦ pStar (s, xStar)) tStar +
          ⟪uStar (tStar, xStar), ∇ (fun y ↦ pStar (tStar, y)) xStar⟫_ℝ)) := by
  intro T S_p S_ρ tStar xStar ρStar pStar uStar
  have hT_ne : T ≠ 0 := div_ne_zero hL hU
  have ht_eq : T * tStar = t := mul_div_cancel₀ t hT_ne
  have hx_eq : L • xStar = x := smul_inv_smul₀ hL x
  have hp_t : DifferentiableAt ℝ (fun s ↦ p (s, L • xStar)) (T * tStar) := by
    rw [ht_eq, hx_eq]
    exact (hp.differentiable one_ne_zero (t, x)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hp_x : DifferentiableAt ℝ (fun y ↦ p (T * tStar, y)) (L • xStar) := by
    rw [ht_eq, hx_eq]
    exact (hp.differentiable one_ne_zero (t, x)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hu_x : DifferentiableAt ℝ (fun y ↦ u (T * tStar, y)) (L • xStar) := by
    rw [ht_eq, hx_eq]
    exact (hu.differentiable one_ne_zero (t, x)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hdiv : TauCeti.PDE.pointwiseDiv (fun y ↦ uStar (tStar, y)) xStar =
      (L / U) * TauCeti.PDE.pointwiseDiv (fun y ↦ u (t, y)) x := by
    rw [pointwiseDiv_rescaledVec_space hu_x, ht_eq, hx_eq]
  have hpt : deriv (fun s ↦ pStar (s, xStar)) tStar =
      (T / S_p) * deriv (fun s ↦ p (s, x)) t := by
    rw [deriv_rescaledScalar_time hp_t, ht_eq, hx_eq]
  have hpx : ∇ (fun y ↦ pStar (tStar, y)) xStar =
      (L / S_p) • ∇ (fun y ↦ p (t, y)) x := by
    rw [gradient_rescaledScalar_space hp_x, ht_eq, hx_eq]
  have hu_val : uStar (tStar, xStar) = U⁻¹ • u (t, x) := by
    simp only [uStar, rescaledVec_apply, ht_eq, hx_eq]
  have hρ_val : ρStar (tStar, xStar) = S_ρ⁻¹ * ρ (t, x) := by
    simp only [ρStar, rescaledScalar_apply, ht_eq, hx_eq]
  have hinner : ⟪uStar (tStar, xStar), ∇ (fun y ↦ pStar (tStar, y)) xStar⟫_ℝ =
      (T / S_p) * ⟪u (t, x), ∇ (fun y ↦ p (t, y)) x⟫_ℝ := by
    rw [hu_val, hpx, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    dsimp only [T, S_p]
    ring
  have hrhs_star :
      -((machNumber U c) ^ 2 / ρStar (tStar, xStar)) *
        (deriv (fun s ↦ pStar (s, xStar)) tStar +
          ⟪uStar (tStar, xStar), ∇ (fun y ↦ pStar (tStar, y)) xStar⟫_ℝ) =
      (L / U) * (-(1 / (ρ (t, x) * c ^ 2)) *
        (deriv (fun s ↦ p (s, x)) t +
          ⟪u (t, x), ∇ (fun y ↦ p (t, y)) x⟫_ℝ)) := by
    rw [hpt, hinner, hρ_val, machNumber_def]
    dsimp only [T, S_p, S_ρ]
    field_simp
  rw [hdiv, hrhs_star]
  exact (mul_right_inj' (div_ne_zero hL hU)).symm

private lemma gradient_half_norm_sq_slabHoriz (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2) * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) x =
      WithLp.toLp 2 ![x 0, x 1, 0] := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2) * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) =
      fun y ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2) := by
    ext y
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, TauCeti.PDE.slabHoriz_apply_zero, TauCeti.PDE.slabHoriz_apply_one]
  rw [heq]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hfd := ((h0.pow 2).fun_add (h1.pow 2)).const_mul (1 / 2 : ℝ)
  have hhg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2))
      (WithLp.toLp 2 ![x 0, x 1, 0]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  exact hhg.gradient

/-- **Nondimensionalization of the rotating incompressible Navier–Stokes momentum equation**:
for positive reference scales $T, L, U, \rho, \Omega, g, \mu > 0$, the dimensional rotating
Navier–Stokes momentum equation at $(t, x)$ holds if and only if the dimensionless fields
$u_*$, $p_*$, $g_* = g^{-1} g_{\mathrm{vec}}$, and
$F_*(y) = \frac{1}{2} \|\mathrm{slabHoriz}\,y\|^2$ satisfy the nondimensional momentum equation
with $\mathrm{St}$, $\mathrm{Ro}$, $\mathrm{Fr}_h$, and $\mathrm{Re}$ at
$(t_*, x_*) = (t / T, L^{-1} x)$. -/
theorem rotating_navier_stokes_nondim
    {T L U ρ Ω g μ : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hU : 0 < U) (hρ : 0 < ρ)
    (hΩ : 0 < Ω) (hg : 0 < g) (hμ : 0 < μ)
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (g_vec : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let tStar := t / T
    let xStar := L⁻¹ • x
    let uStar := rescaledVec T L U u
    let pStar := rescaledScalar T L (ρ * U ^ 2) p
    let gStar := g⁻¹ • g_vec
    let FStar : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y ↦ (1 / 2) * ‖TauCeti.PDE.slabHoriz y‖ ^ 2
    (ρ • (deriv (fun s ↦ u (s, x)) t +
        TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x +
        (2 * Ω) • RotatingFluid.coriolis3D (u (t, x))) =
      -∇ (fun y ↦ p (t, y)) x + ρ • g_vec +
        μ • Δ (fun y ↦ u (t, y)) x +
        ρ • ∇ (fun y ↦ (1 / 2) * Ω ^ 2 * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) x) ↔
    (strouhalNumber L U T • deriv (fun s ↦ uStar (s, xStar)) tStar +
        TauCeti.PDE.directionalConvection
          (fun y ↦ uStar (tStar, y)) (fun y ↦ uStar (tStar, y)) xStar +
        (2 / rossbyNumber Ω U L) • RotatingFluid.coriolis3D (uStar (tStar, xStar)) =
      -∇ (fun y ↦ pStar (tStar, y)) xStar +
        (1 / hydraulicFroudeNumber U g L ^ 2) • gStar +
        (1 / reynoldsNumber ρ U L μ) • Δ (fun y ↦ uStar (tStar, y)) xStar +
        (1 / rossbyNumber Ω U L ^ 2) • ∇ FStar xStar) := by
  intro tStar xStar uStar pStar gStar FStar
  have ht_eq : T * tStar = t := mul_div_cancel₀ t hT.ne'
  have hx_eq : L • xStar = x := smul_inv_smul₀ hL.ne' x
  have hu_t : DifferentiableAt ℝ (fun s ↦ u (s, L • xStar)) (T * tStar) := by
    rw [ht_eq, hx_eq]
    exact (hu.differentiable (by norm_num) (t, x)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hu_x_cd2 : ContDiffAt ℝ 2 (fun y ↦ u (T * tStar, y)) (L • xStar) := by
    rw [ht_eq, hx_eq]
    exact (hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hu_x : DifferentiableAt ℝ (fun y ↦ u (T * tStar, y)) (L • xStar) :=
    hu_x_cd2.differentiableAt (by norm_num)
  have hp_x : DifferentiableAt ℝ (fun y ↦ p (T * tStar, y)) (L • xStar) := by
    rw [ht_eq, hx_eq]
    exact (hp.differentiable one_ne_zero (t, x)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  set c : ℝ := L / (ρ * U ^ 2)
  have hc_ne : c ≠ 0 := by positivity
  have ht1 : strouhalNumber L U T • deriv (fun s ↦ uStar (s, xStar)) tStar =
      c • (ρ • deriv (fun s ↦ u (s, x)) t) := by
    rw [deriv_rescaledVec_time hu_t, ht_eq, hx_eq, strouhalNumber_def, smul_smul, smul_smul]
    congr 1
    dsimp only [c]
    field_simp
  have ht2 : TauCeti.PDE.directionalConvection
        (fun y ↦ uStar (tStar, y)) (fun y ↦ uStar (tStar, y)) xStar =
      c • (ρ • TauCeti.PDE.directionalConvection
        (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x) := by
    rw [directionalConvection_rescaledVec_space hu_x, ht_eq, hx_eq, smul_smul]
    congr 1
    dsimp only [c]
    field_simp
  have ht3 : (2 / rossbyNumber Ω U L) • RotatingFluid.coriolis3D (uStar (tStar, xStar)) =
      c • (ρ • ((2 * Ω) • RotatingFluid.coriolis3D (u (t, x)))) := by
    have hu_val : uStar (tStar, xStar) = U⁻¹ • u (t, x) := by
      simp only [uStar, rescaledVec_apply, ht_eq, hx_eq]
    rw [hu_val, RotatingFluid.coriolis3D_smul, rossbyNumber_def, smul_smul, smul_smul, smul_smul]
    congr 1
    dsimp only [c]
    field_simp
  have hr1 : -∇ (fun y ↦ pStar (tStar, y)) xStar = c • (-∇ (fun y ↦ p (t, y)) x) := by
    rw [gradient_rescaledScalar_space hp_x, ht_eq, hx_eq, smul_neg]
  have hr2 : (1 / hydraulicFroudeNumber U g L ^ 2) • gStar = c • (ρ • g_vec) := by
    have hgL : Real.sqrt (g * L) ^ 2 = g * L := Real.sq_sqrt (mul_pos hg hL).le
    rw [hydraulicFroudeNumber_def, div_pow, hgL]
    dsimp only [gStar]
    rw [smul_smul, smul_smul]
    congr 1
    dsimp only [c]
    field_simp
  have hr3 : (1 / reynoldsNumber ρ U L μ) • Δ (fun y ↦ uStar (tStar, y)) xStar =
      c • (μ • Δ (fun y ↦ u (t, y)) x) := by
    rw [laplacian_rescaledVec_space hu_x_cd2, ht_eq, hx_eq, reynoldsNumber_def,
      smul_smul, smul_smul]
    congr 1
    dsimp only [c]
    field_simp
  have hr4 : (1 / rossbyNumber Ω U L ^ 2) • ∇ FStar xStar =
      c • (ρ • ∇ (fun y ↦ (1 / 2) * Ω ^ 2 * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) x) := by
    have hF_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2) * Ω ^ 2 * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) = (Ω ^ 2) • FStar := by
      ext y
      dsimp only [FStar]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hF_grad : ∇ (fun y ↦ (1 / 2) * Ω ^ 2 * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) x =
        Ω ^ 2 • ∇ FStar x := by
      rw [hF_eq, TauCeti.gradient_const_smul]
      simp
    have hF_star_grad : ∇ FStar xStar = L⁻¹ • ∇ FStar x := by
      dsimp only [FStar]
      rw [gradient_half_norm_sq_slabHoriz xStar, gradient_half_norm_sq_slabHoriz x]
      refine finThree_ext ?_ ?_ ?_ <;> simp [xStar]
    rw [hF_grad, hF_star_grad, rossbyNumber_def, smul_smul, smul_smul, smul_smul]
    congr 1
    dsimp only [c]
    field_simp
  have hlhs : strouhalNumber L U T • deriv (fun s ↦ uStar (s, xStar)) tStar +
      TauCeti.PDE.directionalConvection
        (fun y ↦ uStar (tStar, y)) (fun y ↦ uStar (tStar, y)) xStar +
      (2 / rossbyNumber Ω U L) • RotatingFluid.coriolis3D (uStar (tStar, xStar)) =
      c • (ρ • (deriv (fun s ↦ u (s, x)) t +
        TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x +
        (2 * Ω) • RotatingFluid.coriolis3D (u (t, x)))) := by
    rw [ht1, ht2, ht3]
    simp only [smul_add]
  have hrhs : -∇ (fun y ↦ pStar (tStar, y)) xStar +
      (1 / hydraulicFroudeNumber U g L ^ 2) • gStar +
      (1 / reynoldsNumber ρ U L μ) • Δ (fun y ↦ uStar (tStar, y)) xStar +
      (1 / rossbyNumber Ω U L ^ 2) • ∇ FStar xStar =
      c • (-∇ (fun y ↦ p (t, y)) x + ρ • g_vec +
        μ • Δ (fun y ↦ u (t, y)) x +
        ρ • ∇ (fun y ↦ (1 / 2) * Ω ^ 2 * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) x) := by
    rw [hr1, hr2, hr3, hr4]
    simp only [smul_add]
  rw [hlhs, hrhs]
  exact (smul_right_inj hc_ne).symm

/-- Non-degenerate witness for `rotating_navier_stokes_nondim`: the stationary solid-body
rotation velocity field $u(t, x) = (-x_1, x_0, 0)$ with cyclostrophic–hydrostatic pressure
$p(t, x) = 2(x_0^2 + x_1^2) - x_2$ and gravity $g_{\mathrm{vec}} = (0, 0, -1)$ is non-constant,
solenoidal, and satisfies both the dimensional and nondimensional rotating Navier–Stokes momentum
equations identically on $\mathbb{R} \times \mathbb{R}^3$. -/
theorem exists_rotating_navier_stokes_nondim_witness :
    ∃ (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
      (g_vec : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 2 u ∧ ContDiff ℝ 1 p ∧
      u ≠ 0 ∧ g_vec ≠ 0 ∧
      (∀ t x, TauCeti.PDE.pointwiseDiv (fun y ↦ u (t, y)) x = 0) ∧
      (∀ t x,
        (1 : ℝ) • (deriv (fun s ↦ u (s, x)) t +
          TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x +
          (2 * (1 : ℝ)) • RotatingFluid.coriolis3D (u (t, x))) =
        -∇ (fun y ↦ p (t, y)) x + (1 : ℝ) • g_vec +
          (1 : ℝ) • Δ (fun y ↦ u (t, y)) x +
          (1 : ℝ) • ∇ (fun y ↦ (1 / 2) * (1 : ℝ) ^ 2 * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) x) := by
  let u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ RotatingFluid.coriolis3DCLM q.2
  let p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q ↦ 2 * (q.2 0 ^ 2 + q.2 1 ^ 2) - q.2 2
  let g_vec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1]
  have hu_cd : ContDiff ℝ 2 u :=
    (RotatingFluid.coriolis3DCLM.contDiff (n := 2)).comp contDiff_snd
  have hp_cd : ContDiff ℝ 1 p := by
    have hp0 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
    have hp1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
    have hp2 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.2 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    exact (contDiff_const.mul ((hp0.pow 2).add (hp1.pow 2))).sub hp2
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ↦
      f (0, EuclideanSpace.single 0 1) 1) h0
    simp [u, RotatingFluid.coriolis3DCLM_apply] at hval
  have hg_ne : g_vec ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    simp [g_vec] at hval
  have hdiv : ∀ t x, TauCeti.PDE.pointwiseDiv (fun y ↦ u (t, y)) x = 0 := by
    intro t x
    have hclm : (fun y ↦ u (t, y)) = ⇑RotatingFluid.coriolis3DCLM := rfl
    rw [TauCeti.PDE.pointwiseDiv_apply, hclm, RotatingFluid.coriolis3DCLM.fderiv,
      LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp [Matrix.trace, Fin.sum_univ_three, LinearMap.toMatrix_apply,
      RotatingFluid.coriolis3DCLM_apply]
  refine ⟨u, p, g_vec, hu_cd, hp_cd, hu_ne, hg_ne, hdiv, fun t x ↦ ?_⟩
  have hdt : deriv (fun s ↦ u (s, x)) t = 0 := deriv_const t (RotatingFluid.coriolis3DCLM x)
  have hconv : TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x =
      RotatingFluid.coriolis3D (RotatingFluid.coriolis3D x) := by
    have hclm : (fun y ↦ u (t, y)) = ⇑RotatingFluid.coriolis3DCLM := rfl
    rw [TauCeti.PDE.directionalConvection_apply, hclm, RotatingFluid.coriolis3DCLM.fderiv]
    simp only [u, RotatingFluid.coriolis3DCLM_apply]
  have hlap : Δ (fun y ↦ u (t, y)) x = 0 := by
    have hclm : (fun y ↦ u (t, y)) = ⇑RotatingFluid.coriolis3DCLM := rfl
    have hf1 : fderiv ℝ (⇑RotatingFluid.coriolis3DCLM) = fun _ ↦ RotatingFluid.coriolis3DCLM :=
      funext fun _ ↦ RotatingFluid.coriolis3DCLM.fderiv
    rw [hclm, TauCeti.laplacian_eq_traceL, hf1, fderiv_fun_const, Pi.zero_apply, map_zero]
  have hp_grad : ∇ (fun y ↦ p (t, y)) x = WithLp.toLp 2 ![4 * x 0, 4 * x 1, -1] := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    have hp_fd := (((h0.pow 2).fun_add (h1.pow 2)).const_mul (2 : ℝ)).fun_sub h2
    have hp_hg : HasGradientAt (fun y ↦ p (t, y))
        (WithLp.toLp 2 ![4 * x 0, 4 * x 1, -1]) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hp_fd.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    exact hp_hg.gradient
  have hcent : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2) * (1 : ℝ) ^ 2 * ‖TauCeti.PDE.slabHoriz y‖ ^ 2) =
      fun y ↦ (1 / 2) * ‖TauCeti.PDE.slabHoriz y‖ ^ 2 := by
    ext y; ring
  rw [hdt, hconv, hlap, hp_grad, hcent, gradient_half_norm_sq_slabHoriz x]
  refine finThree_ext ?_ ?_ ?_ <;>
    simp [u, g_vec, RotatingFluid.coriolis3DCLM_apply] <;> ring

/-- Non-degenerate nonzero witness for `buoyancy_harmonic_oscillator_sol`:
$h(t) = \cos(t)$ satisfies $h(0) = 1 \ne 0$, $h''(t) + h(t) = 0$, and constant positive
mechanical energy $\frac{1}{2} (h'(t))^2 + \frac{1}{2} h(t)^2 = \frac{1}{2}$. -/
theorem exists_buoyancy_harmonic_oscillator_witness :
    ∃ h : ℝ → ℝ,
      ContDiff ℝ 2 h ∧ h ≠ 0 ∧
      (∀ t, deriv (deriv h) t + (1 : ℝ) ^ 2 * h t = 0) ∧
      (∀ t, (1 / 2) * (deriv h t) ^ 2 + (1 / 2) * (1 : ℝ) ^ 2 * (h t) ^ 2 = 1 / 2) := by
  let h : ℝ → ℝ := fun s ↦ 1 * Real.cos (1 * s) + 0 * Real.sin (1 * s)
  have hh_cd : ContDiff ℝ 2 h := by
    have heq : h = Real.cos := by ext s; simp [h]
    rw [heq]
    exact Real.contDiff_cos.of_le le_top
  have hh_ne : h ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [h] at hval
  have hode : ∀ t, deriv (deriv h) t + (1 : ℝ) ^ 2 * h t = 0 :=
    fun t ↦ buoyancy_harmonic_oscillator_sol 1 1 0 t
  refine ⟨h, hh_cd, hh_ne, hode, fun t ↦ ?_⟩
  rw [buoyancy_oscillator_energy_eq_init hh_cd hode t]
  have hd0 : deriv h 0 = 0 := by
    have heq : h = Real.cos := by ext s; simp [h]
    rw [heq, Real.hasDerivAt_cos 0 |>.deriv]
    simp
  rw [hd0]
  simp [h]

end PDENondimensionalization

end GeophysicalFluid

end
