module

public import PaperLib.Analysis.PDE.StefanProblem.Defs

import PaperLib.Analysis.PDE.StefanProblem.InteriorTruncation
import PaperLib.Analysis.PDE.StefanProblem.MaximumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Enthalpy Conservation Laws, Solid Dissipation, and Interface Separation

Global enthalpy conservation laws, energy-deficit differentiability, solid-phase $L^1$ flux and
$L^2$ energy dissipation identities, quantitative Cannon–Primicerio interface margins, and enthalpy
containment sharpness for classical one-phase and two-phase Stefan solutions under standard Lean
axioms.

## Main declarations

`StefanProblem.onePhaseEnthalpy`, `StefanProblem.onePhaseEnthalpy_def`,
`StefanProblem.onePhaseEnergyDeficit`, `StefanProblem.onePhaseEnergyDeficit_def`,
`StefanProblem.onePhaseEnergyDeficit_eq_sub_enthalpy`, `StefanProblem.onePhase_enthalpy_balance`,
`StefanProblem.onePhase_energyDeficit_eq`, `StefanProblem.continuousOn_onePhase_energyDeficit`,
`StefanProblem.hasDerivAt_onePhase_energyDeficit`,
`StefanProblem.hasDerivWithinAt_onePhase_energyDeficit_zero`,
`StefanProblem.twoPhaseAsymptoticInterface`, `StefanProblem.twoPhaseAsymptoticInterface_def`,
`StefanProblem.twoPhaseEnthalpy`, `StefanProblem.twoPhaseEnthalpy_def`,
`StefanProblem.twoPhaseEnergyDeficit`, `StefanProblem.twoPhaseEnergyDeficit_def`,
`StefanProblem.twoPhaseEnergyDeficit_eq_sub_enthalpy`, `StefanProblem.twoPhase_enthalpy_balance`,
`StefanProblem.twoPhase_energyDeficit_eq`, `StefanProblem.continuousOn_twoPhase_energyDeficit`,
`StefanProblem.hasDerivAt_twoPhase_energyDeficit`,
`StefanProblem.hasDerivWithinAt_twoPhase_energyDeficit_zero`,
`StefanProblem.continuousOn_solid_submelting_integral`,
`StefanProblem.hasDerivAt_solid_submelting_integral`,
`StefanProblem.continuousOn_solid_l2_energy`, `StefanProblem.hasDerivAt_solid_l2_energy`,
`StefanProblem.twoPhase_interface_margin`,
`StefanProblem.twoPhase_interface_margin_cannonPrimicerio`,
`StefanProblem.not_twoPhase_enthalpy_nonpos_of_isothermal_solid`,
`StefanProblem.not_twoPhase_enthalpy_ge_max_of_isothermal_liquid`.
-/

public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace StefanProblem

section OnePhaseEnthalpy

/-- Total enthalpy `(k / α) * ∫₀ˢ (T(x) - T_m) dx + (k / β) * s` of a one-phase Stefan state
`(s, T)`. -/
@[expose] noncomputable def onePhaseEnthalpy (M : OnePhaseMaterial) (s : ℝ) (T : ℝ → ℝ) : ℝ :=
  (M.conductivity / M.thermalDiffusivity) * (∫ x in (0 : ℝ)..s, (T x - M.meltingTemp)) +
    (M.conductivity / M.stefanCoeff) * s

theorem onePhaseEnthalpy_def (M : OnePhaseMaterial) (s : ℝ) (T : ℝ → ℝ) :
    onePhaseEnthalpy M s T =
      (M.conductivity / M.thermalDiffusivity) * (∫ x in (0 : ℝ)..s, (T x - M.meltingTemp)) +
        (M.conductivity / M.stefanCoeff) * s := rfl

/-- One-phase energy deficit
`σ = -((k / α) * ∫₀ˢ (T(x) - T_m) dx + (k / β) * (s - s_r))` relative to an interface setpoint
`s_r`. -/
@[expose] noncomputable def onePhaseEnergyDeficit (M : OnePhaseMaterial) (s_r s : ℝ)
    (T : ℝ → ℝ) : ℝ :=
  -((M.conductivity / M.thermalDiffusivity) * (∫ x in (0 : ℝ)..s, (T x - M.meltingTemp)) +
    (M.conductivity / M.stefanCoeff) * (s - s_r))

theorem onePhaseEnergyDeficit_def (M : OnePhaseMaterial) (s_r s : ℝ) (T : ℝ → ℝ) :
    onePhaseEnergyDeficit M s_r s T =
      -((M.conductivity / M.thermalDiffusivity) * (∫ x in (0 : ℝ)..s, (T x - M.meltingTemp)) +
        (M.conductivity / M.stefanCoeff) * (s - s_r)) := rfl

/-- Algebraic relation `σ = (k / β) * s_r - E` between the one-phase energy deficit and total
enthalpy. -/
theorem onePhaseEnergyDeficit_eq_sub_enthalpy (M : OnePhaseMaterial) (s_r s : ℝ) (T : ℝ → ℝ) :
    onePhaseEnergyDeficit M s_r s T =
      (M.conductivity / M.stefanCoeff) * s_r - onePhaseEnthalpy M s T := by
  rw [onePhaseEnergyDeficit_def, onePhaseEnthalpy_def]; ring

private lemma continuousOn_onePhaseEnthalpy {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ}
    {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s) :
    ContinuousOn (fun τ ↦ onePhaseEnthalpy M (s τ) (fun x ↦ T x τ)) (Ici 0) := by
  have hint : ContinuousOn (fun τ ↦ ∫ x in (0 : ℝ)..(s τ), (T x τ - M.meltingTemp)) (Ici 0) :=
    continuousOn_liquid_integral_Ici hsol.interface_continuousOn
      (fun τ hτ ↦ (hsol.interface_pos τ hτ).le) (hsol.temp_continuousOn.sub continuousOn_const)
  exact ((continuousOn_const.mul hint).add
    (continuousOn_const.mul hsol.interface_continuousOn)).congr fun τ _ ↦
      (onePhaseEnthalpy_def M (s τ) (fun x ↦ T x τ)).symm

/-- Exact global enthalpy conservation law for classical solutions of the 1D one-phase Stefan
problem with bounded piecewise-continuous boundary heat flux `q_c`. -/
theorem onePhase_enthalpy_balance {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J) {t : ℝ} (ht : 0 ≤ t) :
    onePhaseEnthalpy M (s t) (fun x ↦ T x t) =
      onePhaseEnthalpy M s₀ T₀ + ∫ τ in (0 : ℝ)..t, q_c τ := by
  let Φ : ℝ → ℝ := fun τ ↦ onePhaseEnthalpy M (s τ) (fun x ↦ T x τ) - ∫ r in (0 : ℝ)..τ, q_c r
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    (continuousOn_onePhaseEnthalpy hsol).sub hqc.continuousOn_integral
  have hΦ_eq : ∀ τ ≥ 0, Φ τ = Φ 0 := by
    refine eq_const_on_Ici_of_eq_on_jumpFree_Icc hqc.jump_locally_finite hΦ_cont
      fun t₁ t₂ ht₁ ht₁₂ hsub ↦ ?_
    have hl1 := liquid_temp_sub_melting_l1 (α := M.thermalDiffusivity) ht₁₂ M.meltingTemp
      (fun τ hτ ↦ hsol.interface_pos τ (hsub hτ).1.le)
      (hsol.interface_continuousOn.mono fun τ hτ ↦ (hsub hτ).1.le)
      (fun τ hτ ↦ hsol.interface_differentiable_compl τ (hsub hτ))
      (hsol.interface_deriv_continuousOn.mono hsub)
      (hsol.temp_continuousOn.mono fun p hp ↦ ⟨(hsub hp.1).1.le, hp.2⟩)
      (fun τ hτ ↦ hsol.temp_interface τ (hsub hτ).1)
      (fun τ hτ x hx ↦ hsol.temp_diff2_space_interior τ (hsub hτ).1 x hx)
      (fun τ hτ x hx ↦ hsol.temp_diff_time_interior τ (hsub hτ).1 x hx)
      (hsol.temp_deriv2_space_continuousOn_interior.mono fun p hp ↦ ⟨(hsub hp.1).1, hp.2⟩)
      (hsol.temp_deriv_time_continuousOn_interior.mono fun p hp ↦ ⟨(hsub hp.1).1, hp.2⟩)
      (fun τ hτ x hx ↦ hsol.heat_eq τ (hsub hτ).1 x hx)
      (fun τ hτ ↦ hsol.temp_diffOn_space_compl τ (hsub hτ))
      (fun τ hτ x hx ↦ hsol.derivWithin_eq_deriv_interior (hsub hτ) hx)
      (hsol.temp_derivWithin_space_continuousOn.mono fun p hp ↦ ⟨hsub hp.1, hp.2⟩)
    have hmul := congrArg ((M.conductivity / M.thermalDiffusivity) * ·) hl1
    have hmul_rhs : (M.conductivity / M.thermalDiffusivity) *
        (M.thermalDiffusivity * ∫ τ in t₁..t₂,
          (derivWithin (fun y ↦ T y τ) (Icc 0 (s τ)) (s τ) -
            derivWithin (fun y ↦ T y τ) (Icc 0 (s τ)) 0)) =
        ∫ τ in t₁..t₂, (-(M.conductivity / M.stefanCoeff) * deriv s τ + q_c τ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ M.thermalDiffusivity_ne_zero,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ_c := hsub (uIcc_of_le ht₁₂.le ▸ hτ)
      have hst : M.conductivity * derivWithin (fun y ↦ T y τ) (Icc 0 (s τ)) (s τ) =
          -(M.conductivity / M.stefanCoeff) * deriv s τ := by
        rw [hsol.deriv_interface_eq hτ_c]; field_simp [M.stefanCoeff_ne_zero]
      linarith [hsol.left_neumann τ hτ_c]
    rw [hmul_rhs] at hmul
    have hint_ds : IntervalIntegrable (fun τ ↦ -(M.conductivity / M.stefanCoeff) * deriv s τ)
        volume t₁ t₂ :=
      ((continuousOn_const.mul (hsol.interface_deriv_continuousOn.mono hsub)).mono
        (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable
    have hint_qc := hqc.intervalIntegrable ht₁.le (ht₁.trans ht₁₂).le
    have hds_ftc : (∫ τ in t₁..t₂, deriv s τ) = s t₂ - s t₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ (hsol.interface_differentiable_compl τ
          (hsub (uIcc_of_le ht₁₂.le ▸ hτ))).hasDerivAt)
        ((hsol.interface_deriv_continuousOn.mono hsub).mono
          (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable
    rw [intervalIntegral.integral_add hint_ds hint_qc, intervalIntegral.integral_const_mul,
      hds_ftc] at hmul
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hqc.intervalIntegrable le_rfl ht₁.le) hint_qc
    dsimp only [Φ] at hmul ⊢
    rw [onePhaseEnthalpy_def, onePhaseEnthalpy_def]
    linarith
  have hΦ0 : Φ 0 = onePhaseEnthalpy M s₀ T₀ := by
    dsimp only [Φ]
    rw [intervalIntegral.integral_same, sub_zero, hsol.interface_init, onePhaseEnthalpy_def,
      onePhaseEnthalpy_def]
    congr 2
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hsol.temp_init x (uIcc_of_le hsol.s₀_pos.le ▸ hx)]
  have h := hΦ_eq t ht
  rw [hΦ0] at h
  dsimp only [Φ] at h
  linarith

/-- Explicit integral formula `σ(t) = σ(0) - ∫₀ᵗ q_c(τ) dτ` for the one-phase energy deficit along
every classical solution with bounded piecewise-continuous flux `q_c`. -/
theorem onePhase_energyDeficit_eq {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J) (s_r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    onePhaseEnergyDeficit M s_r (s t) (fun x ↦ T x t) =
      onePhaseEnergyDeficit M s_r s₀ T₀ - ∫ τ in (0 : ℝ)..t, q_c τ := by
  rw [onePhaseEnergyDeficit_eq_sub_enthalpy, onePhaseEnergyDeficit_eq_sub_enthalpy,
    onePhase_enthalpy_balance hsol hqc ht]
  ring

/-- Global continuity of the one-phase energy deficit `τ ↦ σ(τ)` on `[0, ∞)`. -/
theorem continuousOn_onePhase_energyDeficit {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ}
    {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s) (s_r : ℝ) :
    ContinuousOn (fun τ ↦ onePhaseEnergyDeficit M s_r (s τ) (fun x ↦ T x τ)) (Ici 0) :=
  ((continuousOn_const :
      ContinuousOn (fun _ : ℝ ↦ (M.conductivity / M.stefanCoeff) * s_r) (Ici 0)).sub
    (continuousOn_onePhaseEnthalpy hsol)).congr fun τ _ ↦ by
      change onePhaseEnergyDeficit M s_r (s τ) (fun x ↦ T x τ) =
        (M.conductivity / M.stefanCoeff) * s_r - onePhaseEnthalpy M (s τ) (fun x ↦ T x τ)
      exact onePhaseEnergyDeficit_eq_sub_enthalpy M s_r (s τ) (fun x ↦ T x τ)

/-- At every strictly positive non-jump time `t ∈ (0, ∞) \ J`, the one-phase energy deficit has
two-sided time derivative `-q_c(t)`. -/
theorem hasDerivAt_onePhase_energyDeficit {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ}
    {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J) (s_r : ℝ) {t : ℝ} (ht : t ∈ Ioi 0 \ J) :
    HasDerivAt (fun τ ↦ onePhaseEnergyDeficit M s_r (s τ) (fun x ↦ T x τ)) (-q_c t) t := by
  refine (((hasDerivAt_const t (onePhaseEnergyDeficit M s_r s₀ T₀)).sub
    (hqc.hasDerivAt_integral ht)).congr_deriv (zero_sub (q_c t))).congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht.1] with τ hτ
  exact onePhase_energyDeficit_eq hsol hqc s_r hτ

/-- Right-hand time derivative `-q_c(0)` of the one-phase energy deficit within `[0, ∞)` at
`t = 0`. -/
theorem hasDerivWithinAt_onePhase_energyDeficit_zero {M : OnePhaseMaterial} {s₀ : ℝ}
    {T₀ q_c : ℝ → ℝ} {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J) (s_r : ℝ) :
    HasDerivWithinAt (fun τ ↦ onePhaseEnergyDeficit M s_r (s τ) (fun x ↦ T x τ)) (-q_c 0)
      (Ici 0) 0 := by
  have hd := ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (onePhaseEnergyDeficit M s_r s₀ T₀)).sub
    hqc.hasDerivWithinAt_integral_zero).congr_deriv (zero_sub (q_c 0))
  refine hd.congr (fun τ hτ ↦ onePhase_energyDeficit_eq hsol hqc s_r hτ) ?_
  change onePhaseEnergyDeficit M s_r (s 0) (fun x ↦ T x 0) =
    onePhaseEnergyDeficit M s_r s₀ T₀ - ∫ τ in (0 : ℝ)..0, q_c τ
  exact onePhase_energyDeficit_eq hsol hqc s_r le_rfl

end OnePhaseEnthalpy

/-! ### 3. Two-Phase Enthalpy Balance and Solid-Phase Dissipation Laws -/

section TwoPhaseEnthalpyAndSolidDissipation

/-- Asymptotic balanced-flux interface position
`s_∞ = s₀ + (k_l / (α_l * γ)) * ∫₀^{s₀} (Tl₀ - T_m) + (k_s / (α_s * γ)) * ∫_{s₀}^L (Ts₀ - T_m)`
of the 1D two-phase Stefan problem. -/
@[expose] noncomputable def twoPhaseAsymptoticInterface (M : TwoPhaseMaterial) (s₀ : ℝ)
    (Tl₀ Ts₀ : ℝ → ℝ) : ℝ :=
  s₀ +
    (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
      (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
    (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
      (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp))

theorem twoPhaseAsymptoticInterface_def (M : TwoPhaseMaterial) (s₀ : ℝ) (Tl₀ Ts₀ : ℝ → ℝ) :
    twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ =
      s₀ +
        (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
          (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
        (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
          (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp)) := rfl

/-- Total two-phase enthalpy
`(k_l / α_l) * ∫₀ˢ (Tl - T_m) + (k_s / α_s) * ∫ˢᴸ (Ts - T_m) + γ * s` of a two-phase Stefan state
`(s, Tl, Ts)`. -/
@[expose] noncomputable def twoPhaseEnthalpy (M : TwoPhaseMaterial) (s : ℝ)
    (Tl Ts : ℝ → ℝ) : ℝ :=
  (M.liquidConductivity / M.liquidDiffusivity) *
      (∫ x in (0 : ℝ)..s, (Tl x - M.meltingTemp)) +
    (M.solidConductivity / M.solidDiffusivity) *
      (∫ x in s..M.domainLength, (Ts x - M.meltingTemp)) +
    M.latentHeatVol * s

theorem twoPhaseEnthalpy_def (M : TwoPhaseMaterial) (s : ℝ) (Tl Ts : ℝ → ℝ) :
    twoPhaseEnthalpy M s Tl Ts =
      (M.liquidConductivity / M.liquidDiffusivity) *
          (∫ x in (0 : ℝ)..s, (Tl x - M.meltingTemp)) +
        (M.solidConductivity / M.solidDiffusivity) *
          (∫ x in s..M.domainLength, (Ts x - M.meltingTemp)) +
        M.latentHeatVol * s := rfl

/-- Two-phase energy deficit
`σ = -((k_l / α_l) * ∫₀ˢ (Tl - T_m) + (k_s / α_s) * ∫ˢᴸ (Ts - T_m) + γ * (s - s_r))` relative to
an interface setpoint `s_r`. -/
@[expose] noncomputable def twoPhaseEnergyDeficit (M : TwoPhaseMaterial) (s_r s : ℝ)
    (Tl Ts : ℝ → ℝ) : ℝ :=
  -((M.liquidConductivity / M.liquidDiffusivity) *
      (∫ x in (0 : ℝ)..s, (Tl x - M.meltingTemp)) +
    (M.solidConductivity / M.solidDiffusivity) *
      (∫ x in s..M.domainLength, (Ts x - M.meltingTemp)) +
    M.latentHeatVol * (s - s_r))

theorem twoPhaseEnergyDeficit_def (M : TwoPhaseMaterial) (s_r s : ℝ) (Tl Ts : ℝ → ℝ) :
    twoPhaseEnergyDeficit M s_r s Tl Ts =
      -((M.liquidConductivity / M.liquidDiffusivity) *
          (∫ x in (0 : ℝ)..s, (Tl x - M.meltingTemp)) +
        (M.solidConductivity / M.solidDiffusivity) *
          (∫ x in s..M.domainLength, (Ts x - M.meltingTemp)) +
        M.latentHeatVol * (s - s_r)) := rfl

/-- Algebraic relation `σ = γ * s_r - E` between the two-phase energy deficit and total two-phase
enthalpy. -/
theorem twoPhaseEnergyDeficit_eq_sub_enthalpy (M : TwoPhaseMaterial) (s_r s : ℝ)
    (Tl Ts : ℝ → ℝ) :
    twoPhaseEnergyDeficit M s_r s Tl Ts = M.latentHeatVol * s_r - twoPhaseEnthalpy M s Tl Ts := by
  rw [twoPhaseEnergyDeficit_def, twoPhaseEnthalpy_def]; ring

private lemma continuousOn_twoPhaseEnthalpy {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s) :
    ContinuousOn
      (fun τ ↦ twoPhaseEnthalpy M (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ)) (Ici 0) := by
  have hl : ContinuousOn (fun τ ↦ ∫ x in (0 : ℝ)..(s τ), (Tl x τ - M.meltingTemp)) (Ici 0) :=
    continuousOn_liquid_integral_Ici hsol.interface_continuousOn
      (fun τ hτ ↦ (hsol.interface_mem_Ioo τ hτ).1.le)
      (hsol.liquid_continuousOn.sub continuousOn_const)
  have hs : ContinuousOn
      (fun τ ↦ ∫ x in (s τ)..M.domainLength, (Ts x τ - M.meltingTemp)) (Ici 0) :=
    continuousOn_solid_integral_Ici hsol.interface_continuousOn
      (fun τ hτ ↦ (hsol.interface_mem_Ioo τ hτ).2.le)
      (hsol.solid_continuousOn.sub continuousOn_const)
  exact (((continuousOn_const.mul hl).add (continuousOn_const.mul hs)).add
    (continuousOn_const.mul hsol.interface_continuousOn)).congr fun τ _ ↦
      (twoPhaseEnthalpy_def M (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ)).symm

/-- Exact global enthalpy conservation law for classical solutions of the 1D two-phase Stefan
problem with bounded piecewise-continuous boundary fluxes `q_c, q_f`. -/
theorem twoPhase_enthalpy_balance {M : TwoPhaseMaterial} {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J) {t : ℝ} (ht : 0 ≤ t) :
    twoPhaseEnthalpy M (s t) (fun x ↦ Tl x t) (fun x ↦ Ts x t) =
      M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) := by
  let Φ : ℝ → ℝ := fun τ ↦
    twoPhaseEnthalpy M (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ) -
      ∫ r in (0 : ℝ)..τ, (q_c r - q_f r)
  have hnet_cont : ContinuousOn (fun τ ↦ ∫ r in (0 : ℝ)..τ, (q_c r - q_f r)) (Ici 0) :=
    (hqc.continuousOn_integral.sub hqf.continuousOn_integral).congr fun τ (hτ : 0 ≤ τ) ↦
      intervalIntegral.integral_sub (hqc.intervalIntegrable le_rfl hτ)
        (hqf.intervalIntegrable le_rfl hτ)
  have hΦ_cont : ContinuousOn Φ (Ici 0) := (continuousOn_twoPhaseEnthalpy hsol).sub hnet_cont
  have hΦ_eq : ∀ τ ≥ 0, Φ τ = Φ 0 := by
    refine eq_const_on_Ici_of_eq_on_jumpFree_Icc hqc.jump_locally_finite hΦ_cont
      fun t₁ t₂ ht₁ ht₁₂ hsub ↦ ?_
    have hliq := liquid_temp_sub_melting_l1 (α := M.liquidDiffusivity) ht₁₂ M.meltingTemp
      (fun τ hτ ↦ (hsol.interface_mem_Ioo τ (hsub hτ).1.le).1)
      (hsol.interface_continuousOn.mono fun τ hτ ↦ (hsub hτ).1.le)
      (fun τ hτ ↦ hsol.interface_differentiable_compl τ (hsub hτ))
      (hsol.interface_deriv_continuousOn.mono hsub)
      (hsol.liquid_continuousOn.mono fun p hp ↦ ⟨(hsub hp.1).1.le, hp.2⟩)
      (fun τ hτ ↦ hsol.liquid_interface τ (hsub hτ).1)
      (fun τ hτ x hx ↦ hsol.liquid_diff2_space_interior τ (hsub hτ).1 x hx)
      (fun τ hτ x hx ↦ hsol.liquid_diff_time_interior τ (hsub hτ).1 x hx)
      (hsol.liquid_deriv2_space_continuousOn_interior.mono fun p hp ↦ ⟨(hsub hp.1).1, hp.2⟩)
      (hsol.liquid_deriv_time_continuousOn_interior.mono fun p hp ↦ ⟨(hsub hp.1).1, hp.2⟩)
      (fun τ hτ x hx ↦ hsol.liquid_heat_eq τ (hsub hτ).1 x hx)
      (fun τ hτ ↦ hsol.liquid_diffOn_space_compl τ (hsub hτ))
      (fun τ hτ x hx ↦ hsol.liquid_derivWithin_eq_deriv_interior (hsub hτ) hx)
      (hsol.liquid_derivWithin_space_continuousOn.mono fun p hp ↦ ⟨hsub hp.1, hp.2⟩)
    have hsol_l1 := (solid_submelting_l1_and_l2_sub hsol ht₁₂ hsub).1
    have hneg_sol : ∀ τ : ℝ, (∫ x in (s τ)..M.domainLength, (Ts x τ - M.meltingTemp)) =
        -(∫ x in (s τ)..M.domainLength, (M.meltingTemp - Ts x τ)) := fun τ ↦ by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hliq_mul := congrArg ((M.liquidConductivity / M.liquidDiffusivity) * ·) hliq
    have hsol_mul := congrArg (-(M.solidConductivity / M.solidDiffusivity) * ·) hsol_l1
    have hliq_rhs : (M.liquidConductivity / M.liquidDiffusivity) *
        (M.liquidDiffusivity * ∫ τ in t₁..t₂,
          (derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) (s τ) -
            derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) 0)) =
        ∫ τ in t₁..t₂,
          (M.liquidConductivity * derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) (s τ) + q_c τ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ M.liquidDiffusivity_ne_zero,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [hsol.liquid_left_neumann τ (hsub (uIcc_of_le ht₁₂.le ▸ hτ))]
      field_simp [M.liquidConductivity_ne_zero]; ring
    have hsol_rhs : -(M.solidConductivity / M.solidDiffusivity) *
        (M.solidDiffusivity * ∫ τ in t₁..t₂,
          (derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) (s τ) +
            q_f τ / M.solidConductivity)) =
        ∫ τ in t₁..t₂,
          (-M.solidConductivity * derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) (s τ) -
            q_f τ) := by
      have hc : -(M.solidConductivity / M.solidDiffusivity) * M.solidDiffusivity =
          -M.solidConductivity := by field_simp [M.solidDiffusivity_ne_zero]
      rw [← mul_assoc, hc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      field_simp [M.solidConductivity_ne_zero]; ring
    rw [hliq_rhs] at hliq_mul
    rw [hsol_rhs] at hsol_mul
    have hint_l : IntervalIntegrable
        (fun τ ↦ M.liquidConductivity * derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) (s τ) + q_c τ)
        volume t₁ t₂ := by
      have hc_l : ContinuousOn
          (fun τ ↦ M.liquidConductivity * derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) (s τ))
          (Icc t₁ t₂) :=
        continuousOn_const.mul (hsol.liquid_derivWithin_space_continuousOn.comp
          ((hsol.interface_continuousOn.mono fun τ hτ ↦ (hsub hτ).1.le).prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hsub hτ, (hsol.interface_mem_Ioo τ (hsub hτ).1.le).1.le, le_rfl⟩)
      exact ((hc_l.mono (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable).add
        (hqc.intervalIntegrable ht₁.le (ht₁.trans ht₁₂).le)
    have hint_s : IntervalIntegrable
        (fun τ ↦ -M.solidConductivity *
          derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) (s τ) - q_f τ)
        volume t₁ t₂ := by
      have hc_s : ContinuousOn
          (fun τ ↦ -M.solidConductivity *
            derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) (s τ))
          (Icc t₁ t₂) :=
        continuousOn_const.mul (hsol.solid_derivWithin_space_continuousOn.comp
          ((hsol.interface_continuousOn.mono fun τ hτ ↦ (hsub hτ).1.le).prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hsub hτ, le_rfl, (hsol.interface_mem_Ioo τ (hsub hτ).1.le).2.le⟩)
      exact ((hc_s.mono (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable).sub
        (hqf.intervalIntegrable ht₁.le (ht₁.trans ht₁₂).le)
    have hsum_int : (∫ τ in t₁..t₂,
          (M.liquidConductivity * derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) (s τ) + q_c τ)) +
        (∫ τ in t₁..t₂,
          (-M.solidConductivity *
            derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) (s τ) - q_f τ)) =
        -M.latentHeatVol * (s t₂ - s t₁) + ∫ τ in t₁..t₂, (q_c τ - q_f τ) := by
      rw [← intervalIntegral.integral_add hint_l hint_s]
      have hcongr_sum : (∫ τ in t₁..t₂,
          ((M.liquidConductivity * derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) (s τ) + q_c τ) +
            (-M.solidConductivity *
              derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) (s τ) - q_f τ))) =
          ∫ τ in t₁..t₂, (-M.latentHeatVol * deriv s τ + (q_c τ - q_f τ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        have hst : -M.latentHeatVol * deriv s τ =
            M.liquidConductivity * derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) (s τ) -
              M.solidConductivity *
                derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) (s τ) := by
          rw [hsol.deriv_interface_eq (hsub (uIcc_of_le ht₁₂.le ▸ hτ))]
          field_simp [M.latentHeatVol_ne_zero]; ring
        linarith
      rw [hcongr_sum]
      have hint_ds : IntervalIntegrable (fun τ ↦ -M.latentHeatVol * deriv s τ) volume t₁ t₂ :=
        ((continuousOn_const.mul (hsol.interface_deriv_continuousOn.mono hsub)).mono
          (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable
      have hint_net : IntervalIntegrable (fun τ ↦ q_c τ - q_f τ) volume t₁ t₂ :=
        (hqc.intervalIntegrable ht₁.le (ht₁.trans ht₁₂).le).sub
          (hqf.intervalIntegrable ht₁.le (ht₁.trans ht₁₂).le)
      have hds_ftc : (∫ τ in t₁..t₂, deriv s τ) = s t₂ - s t₁ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ (hsol.interface_differentiable_compl τ
            (hsub (uIcc_of_le ht₁₂.le ▸ hτ))).hasDerivAt)
          ((hsol.interface_deriv_continuousOn.mono hsub).mono
            (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable
      rw [intervalIntegral.integral_add hint_ds hint_net, intervalIntegral.integral_const_mul,
        hds_ftc]
    have hadj_net := intervalIntegral.integral_add_adjacent_intervals
      ((hqc.intervalIntegrable le_rfl ht₁.le).sub (hqf.intervalIntegrable le_rfl ht₁.le))
      ((hqc.intervalIntegrable ht₁.le (ht₁.trans ht₁₂).le).sub
        (hqf.intervalIntegrable ht₁.le (ht₁.trans ht₁₂).le))
    dsimp only [Φ] at hliq_mul ⊢
    rw [twoPhaseEnthalpy_def, twoPhaseEnthalpy_def, hneg_sol t₂, hneg_sol t₁]
    linarith
  have hΦ0 : Φ 0 = M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ := by
    dsimp only [Φ]
    rw [intervalIntegral.integral_same, sub_zero, hsol.interface_init, twoPhaseEnthalpy_def,
      twoPhaseAsymptoticInterface_def]
    have hl0 : (∫ x in (0 : ℝ)..s₀, (Tl x 0 - M.meltingTemp)) =
        ∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [hsol.liquid_init x (uIcc_of_le hsol.s₀_mem_Ioo.1.le ▸ hx)]
    have hs0 : (∫ x in s₀..M.domainLength, (Ts x 0 - M.meltingTemp)) =
        ∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [hsol.solid_init x (uIcc_of_le hsol.s₀_mem_Ioo.2.le ▸ hx)]
    rw [hl0, hs0]
    field_simp [M.latentHeatVol_ne_zero, M.liquidDiffusivity_ne_zero, M.solidDiffusivity_ne_zero]
    ring
  have h := hΦ_eq t ht
  rw [hΦ0] at h
  dsimp only [Φ] at h
  linarith

/-- Explicit integral formula `σ(t) = γ * (s_r - s_∞) - ∫₀ᵗ (q_c(τ) - q_f(τ)) dτ` for the
two-phase energy deficit along every classical solution with bounded piecewise-continuous boundary
fluxes. -/
theorem twoPhase_energyDeficit_eq {M : TwoPhaseMaterial} {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J) (s_r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    twoPhaseEnergyDeficit M s_r (s t) (fun x ↦ Tl x t) (fun x ↦ Ts x t) =
      M.latentHeatVol * (s_r - twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀) -
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) := by
  rw [twoPhaseEnergyDeficit_eq_sub_enthalpy, twoPhase_enthalpy_balance hsol hqc hqf ht]; ring

/-- Global continuity of the two-phase energy deficit `τ ↦ σ(τ)` on `[0, ∞)`. -/
theorem continuousOn_twoPhase_energyDeficit {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s) (s_r : ℝ) :
    ContinuousOn
      (fun τ ↦ twoPhaseEnergyDeficit M s_r (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ)) (Ici 0) :=
  ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ M.latentHeatVol * s_r) (Ici 0)).sub
    (continuousOn_twoPhaseEnthalpy hsol)).congr fun τ _ ↦ by
      change twoPhaseEnergyDeficit M s_r (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ) =
        M.latentHeatVol * s_r - twoPhaseEnthalpy M (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ)
      exact twoPhaseEnergyDeficit_eq_sub_enthalpy M s_r (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ)

/-- At every strictly positive non-jump time `t ∈ (0, ∞) \ J`, the two-phase energy deficit has
two-sided time derivative `-q_c(t) + q_f(t)`. -/
theorem hasDerivAt_twoPhase_energyDeficit {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J) (s_r : ℝ) {t : ℝ} (ht : t ∈ Ioi 0 \ J) :
    HasDerivAt (fun τ ↦ twoPhaseEnergyDeficit M s_r (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ))
      (-q_c t + q_f t) t := by
  let C : ℝ := M.latentHeatVol * (s_r - twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀)
  have hd := (((hasDerivAt_const t C).sub (hqc.hasDerivAt_integral ht)).add
    (hqf.hasDerivAt_integral ht)).congr_deriv (show (0 - q_c t) + q_f t = -q_c t + q_f t by ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht.1] with τ hτ
  change twoPhaseEnergyDeficit M s_r (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ) =
    C - (∫ r in (0 : ℝ)..τ, q_c r) + ∫ r in (0 : ℝ)..τ, q_f r
  rw [twoPhase_energyDeficit_eq hsol hqc hqf s_r hτ,
    intervalIntegral.integral_sub (hqc.intervalIntegrable le_rfl hτ)
      (hqf.intervalIntegrable le_rfl hτ)]
  dsimp only [C]; ring

/-- Right-hand time derivative `-q_c(0) + q_f(0)` of the two-phase energy deficit within `[0, ∞)` at
`t = 0`. -/
theorem hasDerivWithinAt_twoPhase_energyDeficit_zero {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J) (s_r : ℝ) :
    HasDerivWithinAt
      (fun τ ↦ twoPhaseEnergyDeficit M s_r (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ))
      (-q_c 0 + q_f 0) (Ici 0) 0 := by
  let C : ℝ := M.latentHeatVol * (s_r - twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀)
  have hd := (((hasDerivWithinAt_const (0 : ℝ) (Ici 0) C).sub
    hqc.hasDerivWithinAt_integral_zero).add hqf.hasDerivWithinAt_integral_zero).congr_deriv
      (show (0 - q_c 0) + q_f 0 = -q_c 0 + q_f 0 by ring)
  have heq : ∀ τ ∈ Ici (0 : ℝ),
      twoPhaseEnergyDeficit M s_r (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ) =
        C - (∫ r in (0 : ℝ)..τ, q_c r) + ∫ r in (0 : ℝ)..τ, q_f r := fun τ hτ ↦ by
    rw [twoPhase_energyDeficit_eq hsol hqc hqf s_r hτ,
      intervalIntegral.integral_sub (hqc.intervalIntegrable le_rfl hτ)
        (hqf.intervalIntegrable le_rfl hτ)]
    dsimp only [C]; ring
  exact hd.congr (fun τ hτ ↦ heq τ hτ) (heq 0 le_rfl)

/-- Global continuity of the solid-phase sub-melting $L^1$ integral
`τ ↦ ∫_{s(τ)}^L (T_m - Ts(x, τ)) dx` on `[0, ∞)`. -/
theorem continuousOn_solid_submelting_integral {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s) :
    ContinuousOn (fun τ ↦ ∫ x in (s τ)..M.domainLength, (M.meltingTemp - Ts x τ)) (Ici 0) :=
  continuousOn_solid_integral_Ici hsol.interface_continuousOn
    (fun τ hτ ↦ (hsol.interface_mem_Ioo τ hτ).2.le) (continuousOn_const.sub hsol.solid_continuousOn)

/-- Solid-phase sub-melting $L^1$ flux law: at every strictly positive non-jump time
`t ∈ (0, ∞) \ J`, `τ ↦ ∫_{s(τ)}^L (T_m - Ts(x, τ)) dx` has two-sided derivative
`(α_s / k_s) * q_f(t) + α_s * ∂_x Ts(s(t), t)`. -/
theorem hasDerivAt_solid_submelting_integral {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J) {t : ℝ} (ht : t ∈ Ioi 0 \ J) :
    HasDerivAt (fun τ ↦ ∫ x in (s τ)..M.domainLength, (M.meltingTemp - Ts x τ))
      ((M.solidDiffusivity / M.solidConductivity) * q_f t +
        M.solidDiffusivity * derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) (s t)) t := by
  let ψ : ℝ → ℝ := fun r ↦
    (M.solidDiffusivity / M.solidConductivity) * q_f r +
      M.solidDiffusivity * derivWithin (fun y ↦ Ts y r) (Icc (s r) M.domainLength) (s r)
  have hψ_cont : ContinuousOn ψ (Ioi 0 \ J) :=
    (continuousOn_const.mul fun r hr ↦ (hqf.continuousAt_compl hr).continuousWithinAt).add
      (continuousOn_const.mul (hsol.solid_derivWithin_space_continuousOn.comp
        ((hsol.interface_continuousOn.mono fun r (hr : r ∈ Ioi 0 \ J) ↦ hr.1.le).prodMk
          continuousOn_id)
        fun r hr ↦ ⟨hr, le_rfl, (hsol.interface_mem_Ioo r hr.1.le).2.le⟩))
  refine hasDerivAt_of_integral_sub_on_Icc hqf.isOpen_Ioi_sdiff ht hψ_cont
    fun t₁ t₂ ht₁₂ hsub ↦ ?_
  rw [(solid_submelting_l1_and_l2_sub hsol ht₁₂ hsub).1, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [ψ]; ring

/-- Global continuity of the weighted solid-phase $L^2$ energy
`τ ↦ (1 / (2 * α_s)) * ∫_{s(τ)}^L (T_m - Ts(x, τ))^2 dx` on `[0, ∞)`. -/
theorem continuousOn_solid_l2_energy {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s) :
    ContinuousOn
      (fun τ ↦ (1 / (2 * M.solidDiffusivity)) *
        ∫ x in (s τ)..M.domainLength, (M.meltingTemp - Ts x τ) ^ 2) (Ici 0) :=
  continuousOn_const.mul <|
    continuousOn_solid_integral_Ici hsol.interface_continuousOn
      (fun τ hτ ↦ (hsol.interface_mem_Ioo τ hτ).2.le)
      ((continuousOn_const.sub hsol.solid_continuousOn).pow 2)

/-- Solid-phase $L^2$ energy dissipation law: at every strictly positive non-jump time
`t ∈ (0, ∞) \ J`, `τ ↦ (1 / (2 * α_s)) * ∫_{s(τ)}^L (T_m - Ts(x, τ))^2 dx` has two-sided derivative
`(T_m - Ts(L, t)) * (q_f(t) / k_s) - ∫_{s(t)}^L (∂_x Ts(x, t))^2 dx`. -/
theorem hasDerivAt_solid_l2_energy {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J) {t : ℝ} (ht : t ∈ Ioi 0 \ J) :
    HasDerivAt
      (fun τ ↦ (1 / (2 * M.solidDiffusivity)) *
        ∫ x in (s τ)..M.domainLength, (M.meltingTemp - Ts x τ) ^ 2)
      ((M.meltingTemp - Ts M.domainLength t) * (q_f t / M.solidConductivity) -
        ∫ x in (s t)..M.domainLength,
          derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) x ^ 2) t := by
  let ψ : ℝ → ℝ := fun r ↦
    (M.meltingTemp - Ts M.domainLength r) * (q_f r / M.solidConductivity) -
      ∫ x in (s r)..M.domainLength,
        derivWithin (fun y ↦ Ts y r) (Icc (s r) M.domainLength) x ^ 2
  have hU_open : IsOpen (Ioi 0 \ J) := hqf.isOpen_Ioi_sdiff
  have hψ_cont : ContinuousOn ψ (Ioi 0 \ J) := by
    intro r₀ hr₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open r₀ hr₀
    have hε2 : 0 < ε / 2 := half_pos hε
    let a : ℝ := r₀ - ε / 2
    let b : ℝ := r₀ + ε / 2
    have hsub_ab : Icc a b ⊆ Ioi 0 \ J := fun r hr ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [a] at hr; linarith [hr.1], by dsimp [b] at hr; linarith [hr.2]⟩
    have hbnd_c : ContinuousOn (fun r ↦ M.meltingTemp - Ts M.domainLength r) (Icc a b) :=
      continuousOn_const.sub (hsol.solid_continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        fun r hr ↦ ⟨(hsub_ab hr).1.le, (hsol.interface_mem_Ioo r (hsub_ab hr).1.le).2.le, le_rfl⟩)
    have hqf_c : ContinuousOn (fun r ↦ q_f r / M.solidConductivity) (Icc a b) :=
      ContinuousOn.div_const (fun r hr ↦ (hqf.continuousAt_compl (hsub_ab hr)).continuousWithinAt) _
    have hdiss_c : ContinuousOn
        (fun r ↦ ∫ x in (s r)..M.domainLength,
          derivWithin (fun y ↦ Ts y r) (Icc (s r) M.domainLength) x ^ 2) (Icc a b) :=
      continuousOn_solid_integral_Icc (by dsimp [a, b]; linarith)
        (hsol.interface_continuousOn.mono fun r hr ↦ (hsub_ab hr).1.le)
        (fun r hr ↦ (hsol.interface_mem_Ioo r (hsub_ab hr).1.le).2.le)
        ((hsol.solid_derivWithin_space_continuousOn.pow 2).mono
          fun _ hp ↦ ⟨hsub_ab hp.1, hp.2⟩)
    exact ((hbnd_c.mul hqf_c).sub hdiss_c r₀ ⟨(sub_lt_self r₀ hε2).le,
      (lt_add_of_pos_right r₀ hε2).le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (sub_lt_self r₀ hε2) (lt_add_of_pos_right r₀ hε2)))
  refine hasDerivAt_of_integral_sub_on_Icc hU_open ht hψ_cont fun t₁ t₂ ht₁₂ hsub ↦ ?_
  rw [← mul_sub, (solid_submelting_l1_and_l2_sub hsol ht₁₂ hsub).2]

end TwoPhaseEnthalpyAndSolidDissipation

/-! ### 4. Quantitative Interface Separation and Enthalpy Window Sharpness -/

section InterfaceMarginsAndSharpness

private lemma extract_box_nonneg {M : TwoPhaseMaterial} {s₀ TlBar TsBar qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hTl₀ : ∀ x ∈ Icc 0 s₀, 0 ≤ Tl₀ x - M.meltingTemp ∧ Tl₀ x - M.meltingTemp ≤ TlBar)
    (hTs₀ : ∀ x ∈ Icc s₀ M.domainLength,
      0 ≤ M.meltingTemp - Ts₀ x ∧ M.meltingTemp - Ts₀ x ≤ TsBar)
    (hqc_bounds : ∀ τ ∈ Ioi 0 \ J, 0 ≤ q_c τ ∧ q_c τ ≤ qcBar)
    (hqf_bounds : ∀ τ ∈ Ioi 0 \ J, 0 ≤ q_f τ ∧ q_f τ ≤ qfBar) :
    0 ≤ TlBar ∧ 0 ≤ TsBar ∧ 0 ≤ qcBar ∧ 0 ≤ qfBar := by
  obtain ⟨τ₀, hτ₀_ioc, hτ₀_not⟩ :=
    ((Ioc_infinite zero_lt_one).sdiff (hqc.jump_locally_finite 1 one_pos)).nonempty
  have hτ₀ : τ₀ ∈ Ioi 0 \ J := ⟨hτ₀_ioc.1, fun hJ ↦ hτ₀_not ⟨hJ, hτ₀_ioc⟩⟩
  exact ⟨(hTl₀ 0 ⟨le_rfl, hsol.s₀_mem_Ioo.1.le⟩).1.trans (hTl₀ 0 ⟨le_rfl, hsol.s₀_mem_Ioo.1.le⟩).2,
    (hTs₀ M.domainLength ⟨hsol.s₀_mem_Ioo.2.le, le_rfl⟩).1.trans
      (hTs₀ M.domainLength ⟨hsol.s₀_mem_Ioo.2.le, le_rfl⟩).2,
    (hqc_bounds τ₀ hτ₀).1.trans (hqc_bounds τ₀ hτ₀).2,
    (hqf_bounds τ₀ hτ₀).1.trans (hqf_bounds τ₀ hτ₀).2⟩

/-- Quantitative monotonicity-free two-phase interface margins: whenever the initial temperatures
and boundary fluxes are nonnegative and bounded by `TlBar, TsBar, qcBar, qfBar` and the conserved
total enthalpy `E(t) = γ * s_∞ + ∫₀ᵗ (q_c - q_f)` lies in `[0, γ * L]`, the interface position
`s(t)` is bounded away from `0` and `L` proportionally to `E(t)` and `γ * L - E(t)`. -/
theorem twoPhase_interface_margin {M : TwoPhaseMaterial} {s₀ TlBar TsBar qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J)
    (hTl₀ : ∀ x ∈ Icc 0 s₀, 0 ≤ Tl₀ x - M.meltingTemp ∧ Tl₀ x - M.meltingTemp ≤ TlBar)
    (hTs₀ : ∀ x ∈ Icc s₀ M.domainLength,
      0 ≤ M.meltingTemp - Ts₀ x ∧ M.meltingTemp - Ts₀ x ≤ TsBar)
    (hqc_bounds : ∀ τ ∈ Ioi 0 \ J, 0 ≤ q_c τ ∧ q_c τ ≤ qcBar)
    (hqf_bounds : ∀ τ ∈ Ioi 0 \ J, 0 ≤ q_f τ ∧ q_f τ ≤ qfBar)
    {t : ℝ} (ht : 0 ≤ t)
    (hE_bounds :
      let E := M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
      0 ≤ E ∧ E ≤ M.latentHeatVol * M.domainLength) :
    let E := M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
      ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
    E / (M.latentHeatVol +
        (M.liquidConductivity / M.liquidDiffusivity) *
          (TlBar + qcBar * M.domainLength / M.liquidConductivity)) ≤ s t ∧
      s t ≤ M.domainLength -
        (M.latentHeatVol * M.domainLength - E) /
          (M.latentHeatVol +
            (M.solidConductivity / M.solidDiffusivity) *
              (TsBar + qfBar * M.domainLength / M.solidConductivity)) := by
  dsimp only at hE_bounds ⊢
  obtain ⟨hTlBar, hTsBar, hqcBar, hqfBar⟩ :=
    extract_box_nonneg hsol hqc hTl₀ hTs₀ hqc_bounds hqf_bounds
  obtain ⟨hliq_box, hsol_box⟩ := twoPhase_box_barriers hsol hqc.jump_locally_finite hTlBar hTsBar
    hqcBar hqfBar hTl₀ hTs₀ hqc_bounds hqf_bounds t ht
  have hs_pos : 0 < s t := (hsol.interface_mem_Ioo t ht).1
  have hs_lt : s t < M.domainLength := (hsol.interface_mem_Ioo t ht).2
  have hkl := M.liquidConductivity_pos; have hαl := M.liquidDiffusivity_pos
  have hks := M.solidConductivity_pos; have hαs := M.solidDiffusivity_pos
  have hγ := M.latentHeatVol_pos
  have hl_int_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), (Tl x t - M.meltingTemp) :=
    intervalIntegral.integral_nonneg hs_pos.le fun x hx ↦ (hliq_box x hx).1
  have hl_int_hi : (∫ x in (0 : ℝ)..(s t), (Tl x t - M.meltingTemp)) ≤
      (TlBar + qcBar * M.domainLength / M.liquidConductivity) * s t := by
    have hl_c : ContinuousOn (fun x ↦ Tl x t - M.meltingTemp) (Icc 0 (s t)) :=
      (hsol.liquid_continuousOn.sub continuousOn_const).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨ht, hx⟩
    have hle := intervalIntegral.integral_mono_on (μ := volume) hs_pos.le
      (hl_c.mono (uIcc_of_le hs_pos.le ▸ Subset.rfl)).intervalIntegrable
      (intervalIntegrable_const (c := TlBar + qcBar * M.domainLength / M.liquidConductivity))
      fun x hx ↦ (hliq_box x hx).2.trans <| by
        have h1 : qcBar / M.liquidConductivity * (M.domainLength - x) ≤
            qcBar / M.liquidConductivity * M.domainLength :=
          mul_le_mul_of_nonneg_left (by linarith [hx.1]) (div_nonneg hqcBar hkl.le)
        have h2 : qcBar / M.liquidConductivity * M.domainLength =
            qcBar * M.domainLength / M.liquidConductivity := div_mul_eq_mul_div _ _ _
        linarith
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] using hle
  have hs_int_nonpos : (∫ x in (s t)..M.domainLength, (Ts x t - M.meltingTemp)) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs_lt.le fun x hx ↦ by linarith [(hsol_box x hx).1]
  have hs_int_lo : -(TsBar + qfBar * M.domainLength / M.solidConductivity) *
      (M.domainLength - s t) ≤ ∫ x in (s t)..M.domainLength, (Ts x t - M.meltingTemp) := by
    have hs_c : ContinuousOn (fun x ↦ Ts x t - M.meltingTemp) (Icc (s t) M.domainLength) :=
      (hsol.solid_continuousOn.sub continuousOn_const).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨ht, hx⟩
    have hle := intervalIntegral.integral_mono_on (μ := volume) hs_lt.le
      (intervalIntegrable_const (c := -(TsBar + qfBar * M.domainLength / M.solidConductivity)))
      (hs_c.mono (uIcc_of_le hs_lt.le ▸ Subset.rfl)).intervalIntegrable fun x hx ↦ by
        have h1 : qfBar / M.solidConductivity * x ≤
            qfBar / M.solidConductivity * M.domainLength :=
          mul_le_mul_of_nonneg_left hx.2 (div_nonneg hqfBar hks.le)
        have h2 : qfBar / M.solidConductivity * M.domainLength =
            qfBar * M.domainLength / M.solidConductivity := div_mul_eq_mul_div _ _ _
        linarith [(hsol_box x hx).2]
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  have hbal := (twoPhase_enthalpy_balance hsol hqc hqf ht).symm
  rw [twoPhaseEnthalpy_def] at hbal
  let E := M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
    ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
  let Dl := M.latentHeatVol + (M.liquidConductivity / M.liquidDiffusivity) *
    (TlBar + qcBar * M.domainLength / M.liquidConductivity)
  let Ds := M.latentHeatVol + (M.solidConductivity / M.solidDiffusivity) *
    (TsBar + qfBar * M.domainLength / M.solidConductivity)
  have hDl_pos : 0 < Dl := by dsimp [Dl]; have := M.domainLength_pos; positivity
  have hDs_pos : 0 < Ds := by dsimp [Ds]; have := M.domainLength_pos; positivity
  have _ := hE_bounds
  refine ⟨(div_le_iff₀ hDl_pos).mpr ?_, ?_⟩
  · have hm1 := mul_le_mul_of_nonneg_left hl_int_hi (div_pos hkl hαl).le
    have hm2 := mul_nonpos_of_nonneg_of_nonpos (div_pos hks hαs).le hs_int_nonpos
    have hbal' : E =
        (M.liquidConductivity / M.liquidDiffusivity) *
            (∫ x in (0 : ℝ)..(s t), (Tl x t - M.meltingTemp)) +
          (M.solidConductivity / M.solidDiffusivity) *
            (∫ x in (s t)..M.domainLength, (Ts x t - M.meltingTemp)) +
          M.latentHeatVol * s t := by
      dsimp [E]; exact hbal
    calc E ≤ (M.liquidConductivity / M.liquidDiffusivity) *
          ((TlBar + qcBar * M.domainLength / M.liquidConductivity) * s t) + 0 +
          M.latentHeatVol * s t := by linarith
      _ = s t * Dl := by dsimp [Dl]; ring
  · suffices (M.latentHeatVol * M.domainLength - E) / Ds ≤ M.domainLength - s t by linarith
    rw [div_le_iff₀ hDs_pos]
    have hm1 := mul_nonneg (div_pos hkl hαl).le hl_int_nn
    have hm2 := mul_le_mul_of_nonneg_left hs_int_lo (div_pos hks hαs).le
    have hbal' : E =
        (M.liquidConductivity / M.liquidDiffusivity) *
            (∫ x in (0 : ℝ)..(s t), (Tl x t - M.meltingTemp)) +
          (M.solidConductivity / M.solidDiffusivity) *
            (∫ x in (s t)..M.domainLength, (Ts x t - M.meltingTemp)) +
          M.latentHeatVol * s t := by
      dsimp [E]; exact hbal
    calc M.latentHeatVol * M.domainLength - E ≤
          M.latentHeatVol * M.domainLength -
            (0 + (M.solidConductivity / M.solidDiffusivity) *
              (-(TsBar + qfBar * M.domainLength / M.solidConductivity) *
                (M.domainLength - s t)) + M.latentHeatVol * s t) := by linarith
      _ = (M.domainLength - s t) * Ds := by dsimp [Ds]; ring

/-- Explicit `2 E(t) / (3 γ) < s(t) < L - 2 (γ L - E(t)) / (3 γ)` interface separation under the
Cannon–Primicerio `γ / 4` smallness condition whenever `0 < E(t) < γ * L`. -/
theorem twoPhase_interface_margin_cannonPrimicerio {M : TwoPhaseMaterial}
    {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ}
    {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J)
    (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀ : ∀ x ∈ Icc 0 s₀, 0 ≤ Tl₀ x - M.meltingTemp ∧ Tl₀ x - M.meltingTemp ≤ TlBar)
    (hTs₀ : ∀ x ∈ Icc s₀ M.domainLength,
      0 ≤ M.meltingTemp - Ts₀ x ∧ M.meltingTemp - Ts₀ x ≤ TsBar)
    (hqc_bounds : ∀ τ ∈ Ioi 0 \ J, 0 ≤ q_c τ ∧ q_c τ ≤ qcBar)
    (hqf_bounds : ∀ τ ∈ Ioi 0 \ J, 0 ≤ q_f τ ∧ q_f τ ≤ qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    {t : ℝ} (ht : 0 ≤ t)
    (hE_open :
      let E := M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
      0 < E ∧ E < M.latentHeatVol * M.domainLength) :
    let E := M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
      ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
    2 * E / (3 * M.latentHeatVol) < s t ∧
      s t < M.domainLength -
        2 * (M.latentHeatVol * M.domainLength - E) / (3 * M.latentHeatVol) := by
  dsimp only at hE_open ⊢
  obtain ⟨hlo, hhi⟩ := twoPhase_interface_margin hsol hqc hqf hTl₀ hTs₀ hqc_bounds hqf_bounds ht
    ⟨hE_open.1.le, hE_open.2.le⟩
  obtain ⟨hTlBar, hTsBar, hqcBar, hqfBar⟩ :=
    extract_box_nonneg hsol hqc hTl₀ hTs₀ hqc_bounds hqf_bounds
  let E := M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
    ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
  let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
  let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
  have hεl_nn : 0 ≤ εl := hTlBar.trans (le_max_left _ _)
  have hεs_nn : 0 ≤ εs := hTsBar.trans (le_max_left _ _)
  have hkl := M.liquidConductivity_pos; have hαl := M.liquidDiffusivity_pos
  have hks := M.solidConductivity_pos; have hαs := M.solidDiffusivity_pos
  have hγ := M.latentHeatVol_pos; have hL := M.domainLength_pos
  let Dl := M.latentHeatVol + (M.liquidConductivity / M.liquidDiffusivity) *
    (TlBar + qcBar * M.domainLength / M.liquidConductivity)
  let Ds := M.latentHeatVol + (M.solidConductivity / M.solidDiffusivity) *
    (TsBar + qfBar * M.domainLength / M.solidConductivity)
  have hDl_pos : 0 < Dl := by dsimp [Dl]; positivity
  have hDs_pos : 0 < Ds := by dsimp [Ds]; positivity
  have hDl_lt : Dl < (3 / 2 : ℝ) * M.latentHeatVol := by
    have h1 : TlBar + qcBar * M.domainLength / M.liquidConductivity ≤ 2 * εl := by
      rw [div_eq_mul_inv]; linarith [le_max_left TlBar (qcBar * M.domainLength *
        M.liquidConductivity⁻¹), le_max_right TlBar (qcBar * M.domainLength *
        M.liquidConductivity⁻¹)]
    have h2 : (M.liquidConductivity / M.liquidDiffusivity) * (2 * εl) =
        2 * (M.liquidConductivity * εl / M.liquidDiffusivity) := by ring
    have h3 : M.liquidConductivity * εl / M.liquidDiffusivity ≤
        (M.liquidConductivity * εl / M.liquidDiffusivity) *
          (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [div_pos hαl (mul_pos (sq_pos_of_pos hL) hηl)])
    have h4 := (le_max_left _ _).trans_lt hsmall
    nlinarith [mul_le_mul_of_nonneg_left h1 (div_pos hkl hαl).le]
  have hDs_lt : Ds < (3 / 2 : ℝ) * M.latentHeatVol := by
    have h1 : TsBar + qfBar * M.domainLength / M.solidConductivity ≤ 2 * εs := by
      rw [div_eq_mul_inv]; linarith [le_max_left TsBar (qfBar * M.domainLength *
        M.solidConductivity⁻¹), le_max_right TsBar (qfBar * M.domainLength *
        M.solidConductivity⁻¹)]
    have h2 : (M.solidConductivity / M.solidDiffusivity) * (2 * εs) =
        2 * (M.solidConductivity * εs / M.solidDiffusivity) := by ring
    have h3 : M.solidConductivity * εs / M.solidDiffusivity ≤
        (M.solidConductivity * εs / M.solidDiffusivity) *
          (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs)) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [div_pos hαs (mul_pos (sq_pos_of_pos hL) hηs)])
    have h4 := (le_max_right _ _).trans_lt hsmall
    nlinarith [mul_le_mul_of_nonneg_left h1 (div_pos hks hαs).le]
  refine ⟨?_, ?_⟩
  · have hdiv := div_lt_div_of_pos_left hE_open.1 hDl_pos hDl_lt
    have heq : 2 * E / (3 * M.latentHeatVol) = E / ((3 / 2 : ℝ) * M.latentHeatVol) := by
      field_simp [hγ.ne']
    rw [heq]; exact hdiv.trans_le hlo
  · have hdiv := div_lt_div_of_pos_left (sub_pos.mpr hE_open.2) hDs_pos hDs_lt
    have heq : 2 * (M.latentHeatVol * M.domainLength - E) / (3 * M.latentHeatVol) =
        (M.latentHeatVol * M.domainLength - E) / ((3 / 2 : ℝ) * M.latentHeatVol) := by
      field_simp [hγ.ne']
    linarith

/-- Sharpness of the lower enthalpy window `0 < E(t)`: along any classical two-phase Stefan
solution with super-melting liquid temperature `Tl(·, t) ≥ T_m` and isothermal solid phase
`Ts(·, t) ≡ T_m` on `[s(t), L]`, the conserved enthalpy cannot satisfy `E(t) ≤ 0`. -/
theorem not_twoPhase_enthalpy_nonpos_of_isothermal_solid {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J)
    {t : ℝ} (ht : 0 ≤ t)
    (hTl_ge : ∀ x ∈ Icc 0 (s t), M.meltingTemp ≤ Tl x t)
    (hTs_iso : ∀ x ∈ Icc (s t) M.domainLength, Ts x t = M.meltingTemp) :
    ¬ (M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ≤ 0) := by
  intro hle
  have hbal := (twoPhase_enthalpy_balance hsol hqc hqf ht).symm
  rw [twoPhaseEnthalpy_def] at hbal
  have hs_pos := (hsol.interface_mem_Ioo t ht).1
  have hs_lt := (hsol.interface_mem_Ioo t ht).2
  have hl_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), (Tl x t - M.meltingTemp) :=
    intervalIntegral.integral_nonneg hs_pos.le fun x hx ↦ sub_nonneg.mpr (hTl_ge x hx)
  have hs_zero : (∫ x in (s t)..M.domainLength, (Ts x t - M.meltingTemp)) = 0 := by
    rw [intervalIntegral.integral_congr fun x hx ↦ by
      rw [hTs_iso x (uIcc_of_le hs_lt.le ▸ hx), sub_self], intervalIntegral.integral_zero]
  have hm := mul_nonneg (div_nonneg M.liquidConductivity_pos.le M.liquidDiffusivity_pos.le) hl_nn
  have hγs := mul_pos M.latentHeatVol_pos hs_pos
  rw [hs_zero, mul_zero, add_zero] at hbal
  linarith

/-- Sharpness of the upper enthalpy window `E(t) < γ * L`: along any classical two-phase Stefan
solution with isothermal liquid phase `Tl(·, t) ≡ T_m` on `[0, s(t)]` and sub-melting solid
temperature `Ts(·, t) ≤ T_m` on `[s(t), L]`, the conserved enthalpy cannot satisfy
`γ * L ≤ E(t)`. -/
theorem not_twoPhase_enthalpy_ge_max_of_isothermal_liquid {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hqc : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqf : IsBoundedPiecewiseContinuousFlux q_f J)
    {t : ℝ} (ht : 0 ≤ t)
    (hTl_iso : ∀ x ∈ Icc 0 (s t), Tl x t = M.meltingTemp)
    (hTs_le : ∀ x ∈ Icc (s t) M.domainLength, Ts x t ≤ M.meltingTemp) :
    ¬ (M.latentHeatVol * M.domainLength ≤
        M.latentHeatVol * twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
          ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)) := by
  intro hge
  have hbal := (twoPhase_enthalpy_balance hsol hqc hqf ht).symm
  rw [twoPhaseEnthalpy_def] at hbal
  have hs_pos := (hsol.interface_mem_Ioo t ht).1
  have hs_lt := (hsol.interface_mem_Ioo t ht).2
  have hl_zero : (∫ x in (0 : ℝ)..(s t), (Tl x t - M.meltingTemp)) = 0 := by
    rw [intervalIntegral.integral_congr fun x hx ↦ by
      rw [hTl_iso x (uIcc_of_le hs_pos.le ▸ hx), sub_self], intervalIntegral.integral_zero]
  have hs_np : (∫ x in (s t)..M.domainLength, (Ts x t - M.meltingTemp)) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs_lt.le fun x hx ↦ by linarith [hTs_le x hx]
  have hm := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg M.solidConductivity_pos.le M.solidDiffusivity_pos.le) hs_np
  have hγs := mul_lt_mul_of_pos_left hs_lt M.latentHeatVol_pos
  rw [hl_zero, mul_zero, zero_add] at hbal
  linarith

end InterfaceMarginsAndSharpness

end StefanProblem
