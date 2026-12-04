module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Two-Dimensional Compressible Navier–Stokes System

Non-dimensional planar two-dimensional compressible Navier–Stokes system for a calorically
perfect ideal gas with Sutherland viscosity and Fourier heat conduction:

1. **Ideal-gas thermodynamics and Sutherland viscosity law**: `IdealGasParams`, `FreestreamState`,
   `GasParamsAdmissible`, `gasConstant`, `eosPressure`, `eosTotalEnergy`, `thermalConductivity`,
   `sutherlandViscosity`, `sutherlandViscosityOfPressureDensity`, `effectiveSutherlandViscosity`,
   `effectiveSutherlandViscosityOfPressureDensity`, positivity, strict monotonicity on `(0, ∞)`,
   and differentiability.
2. **Planar Newtonian viscous stress tensor and dissipation**: `viscousTauXX`, `viscousTauYY`,
   `viscousTauXY`, `viscousStressMat`, symmetry, trace identity, and viscous dissipation bounds.
3. **Full 2D compressible Navier–Stokes PDE system and exact solutions**: partial derivative
   operators `dtField`, `dxField`, `dyField`, `dxSpatial`, `dySpatial`, `CompressibleNSState`,
   `SolvesCompressibleNS`, `SteadyCompressibleNSState`, `SolvesSteadyCompressibleNS`,
   `SolvesSteadyCompressibleNS.toUnsteady`, `uniformFreestreamState`, `parallelShearState`,
   `parallelShear_solvesSteadyCompressibleNS_iff`, `linearShear_not_solvesSteadyCompressibleNS`,
   `conservativeState2D`, `conservativeState2D_internalEnergy_pos`, and
   `exists_compressibleNS_nontrivial_witness`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

/-! ### 1. Ideal-Gas Thermodynamics and Sutherland Viscosity Law -/

section GasThermodynamics

/-- Non-dimensional ideal-gas and transport parameters
$(\gamma, \mathrm{Ma}, \mathrm{Re}, \mathrm{Pr}, S / T_{\mathrm{ref}})$. -/
@[ext] structure IdealGasParams where
  /-- Ratio of specific heats $\gamma = c_p / c_v$. -/
  gamma : ℝ
  /-- Reference Mach number $\mathrm{Ma}$. -/
  ma : ℝ
  /-- Reference Reynolds number $\mathrm{Re}$. -/
  re : ℝ
  /-- Prandtl number $\mathrm{Pr}$. -/
  pr : ℝ
  /-- Dimensionless Sutherland temperature ratio $S / T_{\mathrm{ref}}$. -/
  sutherlandRatio : ℝ

/-- Uniform planar freestream primitive state $(\rho_\infty, u_\infty, v_\infty, T_\infty)$. -/
@[ext] structure FreestreamState where
  /-- Freestream density $\rho_\infty$. -/
  rhoInf : ℝ
  /-- Freestream $x$-velocity $u_\infty$. -/
  uInf : ℝ
  /-- Freestream $y$-velocity $v_\infty$. -/
  vInf : ℝ
  /-- Freestream static temperature $T_\infty$. -/
  tInf : ℝ

/-- Physical admissibility predicate: $\gamma > 1$, $\mathrm{Ma}, \mathrm{Re}, \mathrm{Pr} > 0$,
and $S / T_{\mathrm{ref}} \ge 0$. -/
def GasParamsAdmissible (G : IdealGasParams) : Prop :=
  1 < G.gamma ∧ 0 < G.ma ∧ 0 < G.re ∧ 0 < G.pr ∧ 0 ≤ G.sutherlandRatio

@[simp, grind =]
theorem gasParamsAdmissible_iff (G : IdealGasParams) :
    GasParamsAdmissible G ↔
      1 < G.gamma ∧ 0 < G.ma ∧ 0 < G.re ∧ 0 < G.pr ∧ 0 ≤ G.sutherlandRatio := by
  rfl

/-- Dimensionless specific gas constant $R = 1 / (\gamma\,\mathrm{Ma}^2)$. -/
def gasConstant (G : IdealGasParams) : ℝ := 1 / (G.gamma * G.ma ^ 2)

theorem gasConstant_def (G : IdealGasParams) :
    gasConstant G = 1 / (G.gamma * G.ma ^ 2) := by rfl

@[simp, grind =]
theorem gasConstant_mk (γ ma re pr s : ℝ) :
    gasConstant ⟨γ, ma, re, pr, s⟩ = 1 / (γ * ma ^ 2) := by rfl

/-- Ideal-gas equation of state for pressure $p(\rho, T) = R \rho T$. -/
def eosPressure (G : IdealGasParams) (ρ T : ℝ) : ℝ := gasConstant G * ρ * T

theorem eosPressure_def (G : IdealGasParams) (ρ T : ℝ) :
    eosPressure G ρ T = gasConstant G * ρ * T := by rfl

@[simp]
theorem eosPressure_zero_rho (G : IdealGasParams) (T : ℝ) : eosPressure G 0 T = 0 := by
  simp [eosPressure_def]

@[simp]
theorem eosPressure_zero_temp (G : IdealGasParams) (ρ : ℝ) : eosPressure G ρ 0 = 0 := by
  simp [eosPressure_def]

/-- Calorically perfect ideal-gas total energy density
$E(\rho, u, v, T) = \frac{p(\rho, T)}{\gamma - 1} + \frac{1}{2}\rho(u^2 + v^2)$. -/
def eosTotalEnergy (G : IdealGasParams) (ρ u v T : ℝ) : ℝ :=
  eosPressure G ρ T / (G.gamma - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)

theorem eosTotalEnergy_def (G : IdealGasParams) (ρ u v T : ℝ) :
    eosTotalEnergy G ρ u v T =
      eosPressure G ρ T / (G.gamma - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2) := by rfl

/-- Fourier thermal conductivity $\kappa(\mu) = \frac{\gamma}{\gamma - 1}
\frac{\mu R}{\mathrm{Pr}}$ at constant Prandtl number. -/
def thermalConductivity (G : IdealGasParams) (μ : ℝ) : ℝ :=
  (G.gamma / (G.gamma - 1)) * (μ * gasConstant G / G.pr)

theorem thermalConductivity_def (G : IdealGasParams) (μ : ℝ) :
    thermalConductivity G μ = (G.gamma / (G.gamma - 1)) * (μ * gasConstant G / G.pr) := by rfl

@[simp]
theorem thermalConductivity_zero (G : IdealGasParams) : thermalConductivity G 0 = 0 := by
  simp [thermalConductivity_def]

/-- Dimensionless Sutherland dynamic viscosity law
$\mu(T) = T^{3/2} \frac{1 + S / T_{\mathrm{ref}}}{T + S / T_{\mathrm{ref}}}$. -/
def sutherlandViscosity (G : IdealGasParams) (T : ℝ) : ℝ :=
  T ^ (3 / 2 : ℝ) * ((1 + G.sutherlandRatio) / (T + G.sutherlandRatio))

theorem sutherlandViscosity_def (G : IdealGasParams) (T : ℝ) :
    sutherlandViscosity G T =
      T ^ (3 / 2 : ℝ) * ((1 + G.sutherlandRatio) / (T + G.sutherlandRatio)) := by rfl

@[simp]
theorem sutherlandViscosity_zero (G : IdealGasParams) : sutherlandViscosity G 0 = 0 := by
  rw [sutherlandViscosity_def, Real.zero_rpow (by norm_num)]; simp

/-- Sutherland dynamic viscosity expressed in terms of pressure and density via $T = p / (R \rho)$.
-/
def sutherlandViscosityOfPressureDensity (G : IdealGasParams) (p ρ : ℝ) : ℝ :=
  sutherlandViscosity G (p / (gasConstant G * ρ))

theorem sutherlandViscosityOfPressureDensity_def (G : IdealGasParams) (p ρ : ℝ) :
    sutherlandViscosityOfPressureDensity G p ρ =
      sutherlandViscosity G (p / (gasConstant G * ρ)) := by rfl

@[simp]
theorem sutherlandViscosityOfPressureDensity_zero_pressure (G : IdealGasParams) (ρ : ℝ) :
    sutherlandViscosityOfPressureDensity G 0 ρ = 0 := by
  simp [sutherlandViscosityOfPressureDensity_def]

/-- Reynolds-scaled effective Sutherland viscosity $\mu_{\mathrm{eff}}(T) = \mu(T) / \mathrm{Re}$.
-/
def effectiveSutherlandViscosity (G : IdealGasParams) (T : ℝ) : ℝ :=
  sutherlandViscosity G T / G.re

theorem effectiveSutherlandViscosity_def (G : IdealGasParams) (T : ℝ) :
    effectiveSutherlandViscosity G T = sutherlandViscosity G T / G.re := by rfl

/-- Reynolds-scaled effective Sutherland viscosity in pressure–density variables
$\mu_{\mathrm{eff}}(p, \rho) = \widetilde{\mu}(p, \rho) / \mathrm{Re}$. -/
def effectiveSutherlandViscosityOfPressureDensity (G : IdealGasParams) (p ρ : ℝ) : ℝ :=
  sutherlandViscosityOfPressureDensity G p ρ / G.re

theorem effectiveSutherlandViscosityOfPressureDensity_def (G : IdealGasParams) (p ρ : ℝ) :
    effectiveSutherlandViscosityOfPressureDensity G p ρ =
      sutherlandViscosityOfPressureDensity G p ρ / G.re := by rfl

/-- Strict positivity of `gasConstant` for admissible parameters. -/
theorem gasConstant_pos {G : IdealGasParams} (hG : GasParamsAdmissible G) :
    0 < gasConstant G := by
  have hγ : 0 < G.gamma := by linarith [hG.1]
  have hma : 0 < G.ma := hG.2.1
  rw [gasConstant_def]; positivity

/-- Strict positivity of `eosPressure` for admissible parameters and positive $\rho, T$. -/
theorem eosPressure_pos {G : IdealGasParams} (hG : GasParamsAdmissible G) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) : 0 < eosPressure G ρ T := by
  have hR := gasConstant_pos hG
  rw [eosPressure_def]; positivity

/-- Strict positivity of `thermalConductivity` for admissible parameters and positive $\mu$. -/
theorem thermalConductivity_pos {G : IdealGasParams} (hG : GasParamsAdmissible G) {μ : ℝ}
    (hμ : 0 < μ) : 0 < thermalConductivity G μ := by
  have hR := gasConstant_pos hG
  have hγ : 0 < G.gamma := by linarith [hG.1]
  have hγ1 : 0 < G.gamma - 1 := sub_pos.mpr hG.1
  have hpr : 0 < G.pr := hG.2.2.2.1
  rw [thermalConductivity_def]; positivity

/-- Strict positivity of `sutherlandViscosity` for admissible parameters and $T > 0$. -/
theorem sutherlandViscosity_pos {G : IdealGasParams} (hG : GasParamsAdmissible G) {T : ℝ}
    (hT : 0 < T) : 0 < sutherlandViscosity G T := by
  have hs : 0 ≤ G.sutherlandRatio := hG.2.2.2.2
  have hp : 0 < T ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hT _
  have h1 : 0 < 1 + G.sutherlandRatio := by linarith
  have h2 : 0 < T + G.sutherlandRatio := by linarith
  rw [sutherlandViscosity_def]; positivity

/-- At $T = 1$, `sutherlandViscosity` equals $1$ whenever $1 + S / T_{\mathrm{ref}} \ne 0$. -/
@[simp, grind =]
theorem sutherlandViscosity_one {G : IdealGasParams} (h : 1 + G.sutherlandRatio ≠ 0) :
    sutherlandViscosity G 1 = 1 := by
  rw [sutherlandViscosity_def, Real.one_rpow, div_self h, mul_one]

/-- Strict positivity of `effectiveSutherlandViscosity` for admissible parameters and $T > 0$. -/
theorem effectiveSutherlandViscosity_pos {G : IdealGasParams} (hG : GasParamsAdmissible G)
    {T : ℝ} (hT : 0 < T) : 0 < effectiveSutherlandViscosity G T := by
  rw [effectiveSutherlandViscosity_def]
  exact div_pos (sutherlandViscosity_pos hG hT) hG.2.2.1

/-- At $T = 1$, `effectiveSutherlandViscosity` equals $1 / \mathrm{Re}$ whenever
$1 + S / T_{\mathrm{ref}} \ne 0$. -/
@[simp, grind =]
theorem effectiveSutherlandViscosity_one {G : IdealGasParams} (h : 1 + G.sutherlandRatio ≠ 0) :
    effectiveSutherlandViscosity G 1 = 1 / G.re := by
  rw [effectiveSutherlandViscosity_def, sutherlandViscosity_one h]

/-- Strict monotonicity of `sutherlandViscosity G` on $(0, \infty)$ for admissible parameters. -/
theorem strictMonoOn_sutherlandViscosity {G : IdealGasParams} (hG : GasParamsAdmissible G) :
    StrictMonoOn (sutherlandViscosity G) (Set.Ioi (0 : ℝ)) := by
  intro T₁ (hT₁ : 0 < T₁) T₂ (hT₂ : 0 < T₂) h12
  have hs : 0 ≤ G.sutherlandRatio := hG.2.2.2.2
  have hden₁ : 0 < T₁ + G.sutherlandRatio := by linarith
  have hden₂ : 0 < T₂ + G.sutherlandRatio := by linarith
  have hfac : 0 < 1 + G.sutherlandRatio := by linarith
  have hpow32 : T₁ ^ (3 / 2 : ℝ) < T₂ ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow hT₁.le h12 (by norm_num)
  have hpow12 : T₁ ^ (1 / 2 : ℝ) < T₂ ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow hT₁.le h12 (by norm_num)
  have hcross1 : T₁ ^ (3 / 2 : ℝ) * T₂ < T₂ ^ (3 / 2 : ℝ) * T₁ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hT₁, Real.rpow_one,
      Real.rpow_add hT₂, Real.rpow_one]
    linarith [mul_lt_mul_of_pos_left hpow12 (mul_pos hT₁ hT₂)]
  have hcross2 : G.sutherlandRatio * T₁ ^ (3 / 2 : ℝ) ≤ G.sutherlandRatio * T₂ ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hpow32.le hs
  have hratio : T₁ ^ (3 / 2 : ℝ) / (T₁ + G.sutherlandRatio) <
      T₂ ^ (3 / 2 : ℝ) / (T₂ + G.sutherlandRatio) := by
    rw [div_lt_div_iff₀ hden₁ hden₂]; linarith
  rw [sutherlandViscosity_def, sutherlandViscosity_def,
    show T₁ ^ (3 / 2 : ℝ) * ((1 + G.sutherlandRatio) / (T₁ + G.sutherlandRatio)) =
      (1 + G.sutherlandRatio) * (T₁ ^ (3 / 2 : ℝ) / (T₁ + G.sutherlandRatio)) by ring,
    show T₂ ^ (3 / 2 : ℝ) * ((1 + G.sutherlandRatio) / (T₂ + G.sutherlandRatio)) =
      (1 + G.sutherlandRatio) * (T₂ ^ (3 / 2 : ℝ) / (T₂ + G.sutherlandRatio)) by ring]
  exact mul_lt_mul_of_pos_left hratio hfac

/-- Consistency of `sutherlandViscosityOfPressureDensity` with `eosPressure` for $\rho > 0$. -/
@[grind =]
theorem sutherlandViscosityOfPressureDensity_eosPressure {G : IdealGasParams}
    (hG : GasParamsAdmissible G) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) :
    sutherlandViscosityOfPressureDensity G (eosPressure G ρ T) ρ = sutherlandViscosity G T := by
  have hden : gasConstant G * ρ ≠ 0 := mul_ne_zero (gasConstant_pos hG).ne' hρ.ne'
  rw [sutherlandViscosityOfPressureDensity_def, eosPressure_def, mul_div_cancel_left₀ T hden]

/-- Consistency of `effectiveSutherlandViscosityOfPressureDensity` with `eosPressure` for
$\rho > 0$. -/
@[grind =]
theorem effectiveSutherlandViscosityOfPressureDensity_eosPressure {G : IdealGasParams}
    (hG : GasParamsAdmissible G) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) :
    effectiveSutherlandViscosityOfPressureDensity G (eosPressure G ρ T) ρ =
      effectiveSutherlandViscosity G T := by
  rw [effectiveSutherlandViscosityOfPressureDensity_def, effectiveSutherlandViscosity_def,
    sutherlandViscosityOfPressureDensity_eosPressure hG hρ T]

/-- Differentiability of `sutherlandViscosity G` at any $T > 0$ under `GasParamsAdmissible G`. -/
theorem differentiableAt_sutherlandViscosity {G : IdealGasParams}
    (hG : GasParamsAdmissible G) {T : ℝ} (hT : 0 < T) :
    DifferentiableAt ℝ (sutherlandViscosity G) T := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) T :=
    differentiableAt_id.rpow_const (Or.inr (by norm_num))
  have hden : T + G.sutherlandRatio ≠ 0 := by linarith [hG.2.2.2.2]
  exact h1.mul ((differentiableAt_const _).div (differentiableAt_id.add_const _) hden)

end GasThermodynamics

/-! ### 2. Planar Newtonian Viscous Stress Tensor and Dissipation -/

section ViscousStress

/-- Planar Newtonian normal viscous stress $\tau_{xx} = 2\mu(u_x - (u_x + v_y)/3)$. -/
def viscousTauXX (μ ux vy : ℝ) : ℝ := 2 * μ * (ux - (ux + vy) / 3)

theorem viscousTauXX_def (μ ux vy : ℝ) :
    viscousTauXX μ ux vy = 2 * μ * (ux - (ux + vy) / 3) := by rfl

@[simp]
theorem viscousTauXX_zero (ux vy : ℝ) : viscousTauXX 0 ux vy = 0 := by
  simp [viscousTauXX_def]

@[simp]
theorem viscousTauXX_zero_zero (μ : ℝ) : viscousTauXX μ 0 0 = 0 := by
  simp [viscousTauXX_def]

/-- Planar Newtonian normal viscous stress $\tau_{yy} = 2\mu(v_y - (u_x + v_y)/3)$. -/
def viscousTauYY (μ ux vy : ℝ) : ℝ := 2 * μ * (vy - (ux + vy) / 3)

theorem viscousTauYY_def (μ ux vy : ℝ) :
    viscousTauYY μ ux vy = 2 * μ * (vy - (ux + vy) / 3) := by rfl

@[simp]
theorem viscousTauYY_zero (ux vy : ℝ) : viscousTauYY 0 ux vy = 0 := by
  simp [viscousTauYY_def]

@[simp]
theorem viscousTauYY_zero_zero (μ : ℝ) : viscousTauYY μ 0 0 = 0 := by
  simp [viscousTauYY_def]

/-- Planar Newtonian shear viscous stress component $\tau_{xy} = \mu(u_y + v_x)$. -/
def viscousTauXY (μ uy vx : ℝ) : ℝ := μ * (uy + vx)

theorem viscousTauXY_def (μ uy vx : ℝ) : viscousTauXY μ uy vx = μ * (uy + vx) := by rfl

@[simp]
theorem viscousTauXY_zero (uy vx : ℝ) : viscousTauXY 0 uy vx = 0 := by
  simp [viscousTauXY_def]

/-- Symmetric $2 \times 2$ Newtonian viscous stress matrix under Stokes' hypothesis. -/
def viscousStressMat (μ ux uy vx vy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => viscousTauXX μ ux vy
    | 0, 1 => viscousTauXY μ uy vx
    | 1, 0 => viscousTauXY μ uy vx
    | _, _ => viscousTauYY μ ux vy

theorem viscousStressMat_def (μ ux uy vx vy : ℝ) :
    viscousStressMat μ ux uy vx vy =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => viscousTauXX μ ux vy
        | 0, 1 => viscousTauXY μ uy vx
        | 1, 0 => viscousTauXY μ uy vx
        | _, _ => viscousTauYY μ ux vy := by rfl

@[simp]
theorem viscousStressMat_zero_zero (μ ux uy vx vy : ℝ) :
    viscousStressMat μ ux uy vx vy 0 0 = viscousTauXX μ ux vy := by rfl

@[simp]
theorem viscousStressMat_zero_one (μ ux uy vx vy : ℝ) :
    viscousStressMat μ ux uy vx vy 0 1 = viscousTauXY μ uy vx := by rfl

@[simp]
theorem viscousStressMat_one_zero (μ ux uy vx vy : ℝ) :
    viscousStressMat μ ux uy vx vy 1 0 = viscousTauXY μ uy vx := by rfl

@[simp]
theorem viscousStressMat_one_one (μ ux uy vx vy : ℝ) :
    viscousStressMat μ ux uy vx vy 1 1 = viscousTauYY μ ux vy := by rfl

/-- Symmetry of the planar Newtonian viscous stress matrix. -/
theorem isSymm_viscousStressMat (μ ux uy vx vy : ℝ) :
    (viscousStressMat μ ux uy vx vy).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Trace identity $\mathrm{tr}(\boldsymbol{\tau}) = \frac{2}{3}\mu(u_x + v_y)$. -/
theorem trace_viscousStressMat (μ ux uy vx vy : ℝ) :
    (viscousStressMat μ ux uy vx vy).trace = (2 / 3) * μ * (ux + vy) := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp [viscousTauXX_def, viscousTauYY_def]; ring

/-- Sum-of-squares decomposition of planar Newtonian viscous dissipation. -/
theorem viscousDissipation_eq (μ ux uy vx vy : ℝ) :
    viscousTauXX μ ux vy * ux + viscousTauYY μ ux vy * vy + viscousTauXY μ uy vx * (uy + vx) =
      (2 / 3) * μ * ((ux - vy) ^ 2 + ux ^ 2 + vy ^ 2) + μ * (uy + vx) ^ 2 := by
  rw [viscousTauXX_def, viscousTauYY_def, viscousTauXY_def]; ring

/-- Nonnegativity of planar viscous dissipation for $\mu \ge 0$. -/
theorem viscousDissipation_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (ux uy vx vy : ℝ) :
    0 ≤ viscousTauXX μ ux vy * ux + viscousTauYY μ ux vy * vy +
      viscousTauXY μ uy vx * (uy + vx) := by
  rw [viscousDissipation_eq]; positivity

/-- Strict positivity of planar viscous dissipation for $\mu > 0$ and nonvanishing strain rate. -/
theorem viscousDissipation_pos {μ : ℝ} (hμ : 0 < μ) {ux uy vx vy : ℝ}
    (hne : ux ≠ 0 ∨ vy ≠ 0 ∨ uy + vx ≠ 0) :
    0 < viscousTauXX μ ux vy * ux + viscousTauYY μ ux vy * vy +
      viscousTauXY μ uy vx * (uy + vx) := by
  rw [viscousDissipation_eq]
  rcases hne with h | h | h <;> positivity

end ViscousStress

/-! ### 3. Full 2D Compressible Navier–Stokes PDE System and Exact Solutions -/

section CompressibleNSPDE

/-- Partial time derivative $\partial_t f(t, \mathbf{x})$ of a space-time scalar field. -/
def dtField (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ f (s, z.2)) z.1

theorem dtField_def (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    dtField f z = deriv (fun s ↦ f (s, z.2)) z.1 := by rfl

/-- Partial $x$-derivative $\partial_x f(t, x, y)$ of a space-time scalar field. -/
def dxField (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ f (z.1, WithLp.toLp 2 ![s, z.2 1])) (z.2 0)

theorem dxField_def (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    dxField f z = deriv (fun s ↦ f (z.1, WithLp.toLp 2 ![s, z.2 1])) (z.2 0) := by rfl

/-- Partial $y$-derivative $\partial_y f(t, x, y)$ of a space-time scalar field. -/
def dyField (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ f (z.1, WithLp.toLp 2 ![z.2 0, s])) (z.2 1)

theorem dyField_def (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    dyField f z = deriv (fun s ↦ f (z.1, WithLp.toLp 2 ![z.2 0, s])) (z.2 1) := by rfl

/-- Partial $x$-derivative $\partial_x g(x, y)$ of a spatial scalar field. -/
def dxSpatial (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ g (WithLp.toLp 2 ![s, x 1])) (x 0)

theorem dxSpatial_def (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dxSpatial g x = deriv (fun s ↦ g (WithLp.toLp 2 ![s, x 1])) (x 0) := by rfl

/-- Partial $y$-derivative $\partial_y g(x, y)$ of a spatial scalar field. -/
def dySpatial (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ g (WithLp.toLp 2 ![x 0, s])) (x 1)

theorem dySpatial_def (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dySpatial g x = deriv (fun s ↦ g (WithLp.toLp 2 ![x 0, s])) (x 1) := by rfl

@[simp]
theorem dtField_const (c : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    dtField (fun _ ↦ c) z = 0 := by rw [dtField_def]; exact deriv_const z.1 c

@[simp]
theorem dxField_const (c : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    dxField (fun _ ↦ c) z = 0 := by rw [dxField_def]; exact deriv_const (z.2 0) c

@[simp]
theorem dyField_const (c : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    dyField (fun _ ↦ c) z = 0 := by rw [dyField_def]; exact deriv_const (z.2 1) c

@[simp]
theorem dxSpatial_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dxSpatial (fun _ ↦ c) x = 0 := by rw [dxSpatial_def]; exact deriv_const (x 0) c

@[simp]
theorem dySpatial_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dySpatial (fun _ ↦ c) x = 0 := by rw [dySpatial_def]; exact deriv_const (x 1) c

@[simp]
theorem dtField_of_spaceOnly (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : dtField (fun w ↦ g w.2) z = 0 := by
  rw [dtField_def]; exact deriv_const z.1 (g z.2)

@[simp]
theorem dxField_of_spaceOnly (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : dxField (fun w ↦ g w.2) z = dxSpatial g z.2 := by rfl

@[simp]
theorem dyField_of_spaceOnly (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : dyField (fun w ↦ g w.2) z = dySpatial g z.2 := by rfl

@[simp]
theorem dxSpatial_of_yOnly (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dxSpatial (fun w ↦ h (w 1)) x = 0 := by
  rw [dxSpatial_def]; exact deriv_const (x 0) (h (x 1))

@[simp]
theorem dySpatial_of_yOnly (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dySpatial (fun w ↦ h (w 1)) x = deriv h (x 1) := by rfl

private lemma differentiableAt_yOnly {h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : DifferentiableAt ℝ h (x 1)) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ h (w 1)) x := by
  let coord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hcoord : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) = coord1 := by
    ext w; simp [coord1, EuclideanSpace.inner_single_left]
  exact hh.comp x (by rw [hcoord]; exact coord1.differentiableAt)

private lemma dxSpatial_eq_const (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (hfc : ∀ w, f w = c) (x : EuclideanSpace ℝ (Fin 2)) : dxSpatial f x = 0 := by
  rw [show f = fun _ ↦ c from funext hfc, dxSpatial_const]

private lemma dySpatial_eq_const (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (hfc : ∀ w, f w = c) (x : EuclideanSpace ℝ (Fin 2)) : dySpatial f x = 0 := by
  rw [show f = fun _ ↦ c from funext hfc, dySpatial_const]

private lemma dxSpatial_comp_coord1 (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : ℝ → ℝ)
    (hfg : ∀ w, f w = g (w 1)) (x : EuclideanSpace ℝ (Fin 2)) : dxSpatial f x = 0 := by
  rw [show f = fun w ↦ g (w 1) from funext hfg, dxSpatial_of_yOnly]

private lemma dySpatial_comp_coord1 (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : ℝ → ℝ)
    (hfg : ∀ w, f w = g (w 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    dySpatial f x = deriv g (x 1) := by
  rw [show f = fun w ↦ g (w 1) from funext hfg, dySpatial_of_yOnly]

/-- Two-dimensional unsteady compressible Navier–Stokes field configuration $(\rho, u, v, T, E)$
on space-time $\mathbb{R} \times \mathbb{R}^2$. -/
@[ext] structure CompressibleNSState where
  /-- Space-time density field $\rho(t, x, y)$. -/
  rho : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Space-time $x$-velocity field $u(t, x, y)$. -/
  u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Space-time $y$-velocity field $v(t, x, y)$. -/
  v : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Space-time static temperature field $T(t, x, y)$. -/
  T : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Space-time total energy density field $E(t, x, y)$. -/
  energy : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ

/-- Equation-of-state pressure field $p = R \rho T$ of `S : CompressibleNSState`. -/
def CompressibleNSState.pressure (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ := eosPressure G (S.rho z) (S.T z)

theorem CompressibleNSState.pressure_def (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : S.pressure G z = eosPressure G (S.rho z) (S.T z) := by
  rfl

/-- Sutherland dynamic viscosity field $\mu(T)$ of `S : CompressibleNSState`. -/
def CompressibleNSState.viscosity (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ := sutherlandViscosity G (S.T z)

theorem CompressibleNSState.viscosity_def (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : S.viscosity G z = sutherlandViscosity G (S.T z) := by
  rfl

/-- Fourier thermal conductivity field $\kappa(\mu)$ of `S : CompressibleNSState`. -/
def CompressibleNSState.conductivity (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ := thermalConductivity G (S.viscosity G z)

theorem CompressibleNSState.conductivity_def (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    S.conductivity G z = thermalConductivity G (S.viscosity G z) := by rfl

/-- Normal viscous stress component $\tau_{xx}$ of `S : CompressibleNSState`. -/
def CompressibleNSState.tauXX (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  viscousTauXX (S.viscosity G z) (dxField S.u z) (dyField S.v z)

theorem CompressibleNSState.tauXX_def (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    S.tauXX G z = viscousTauXX (S.viscosity G z) (dxField S.u z) (dyField S.v z) := by rfl

/-- Normal viscous stress component $\tau_{yy}$ of `S : CompressibleNSState`. -/
def CompressibleNSState.tauYY (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  viscousTauYY (S.viscosity G z) (dxField S.u z) (dyField S.v z)

theorem CompressibleNSState.tauYY_def (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    S.tauYY G z = viscousTauYY (S.viscosity G z) (dxField S.u z) (dyField S.v z) := by rfl

/-- Shear viscous stress component $\tau_{xy}$ of `S : CompressibleNSState`. -/
def CompressibleNSState.tauXY (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  viscousTauXY (S.viscosity G z) (dyField S.u z) (dxField S.v z)

theorem CompressibleNSState.tauXY_def (S : CompressibleNSState) (G : IdealGasParams)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    S.tauXY G z = viscousTauXY (S.viscosity G z) (dyField S.u z) (dxField S.v z) := by rfl

/-- Conservative state vector $(\rho, (\rho u, \rho v), E)$ of `S : CompressibleNSState` at `z`. -/
def CompressibleNSState.conservativeAt (S : CompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (S.rho z, WithLp.toLp 2 ![S.rho z * S.u z, S.rho z * S.v z], S.energy z)

theorem CompressibleNSState.conservativeAt_def (S : CompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    S.conservativeAt z =
      (S.rho z, WithLp.toLp 2 ![S.rho z * S.u z, S.rho z * S.v z], S.energy z) := by rfl

/-- Pointwise differentiability regularity of a space-time `CompressibleNSState` at `z`. -/
def CompressibleNSRegularAt (S : CompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : Prop :=
  DifferentiableAt ℝ S.rho z ∧ DifferentiableAt ℝ S.u z ∧
  DifferentiableAt ℝ S.v z ∧ DifferentiableAt ℝ S.T z ∧ DifferentiableAt ℝ S.energy z ∧
  DifferentiableAt ℝ (dxField S.u) z ∧ DifferentiableAt ℝ (dyField S.u) z ∧
  DifferentiableAt ℝ (dxField S.v) z ∧ DifferentiableAt ℝ (dyField S.v) z ∧
  DifferentiableAt ℝ (dxField S.T) z ∧ DifferentiableAt ℝ (dyField S.T) z

@[simp, grind =]
theorem compressibleNSRegularAt_iff (S : CompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    CompressibleNSRegularAt S z ↔
      DifferentiableAt ℝ S.rho z ∧ DifferentiableAt ℝ S.u z ∧
      DifferentiableAt ℝ S.v z ∧ DifferentiableAt ℝ S.T z ∧ DifferentiableAt ℝ S.energy z ∧
      DifferentiableAt ℝ (dxField S.u) z ∧ DifferentiableAt ℝ (dyField S.u) z ∧
      DifferentiableAt ℝ (dxField S.v) z ∧ DifferentiableAt ℝ (dyField S.v) z ∧
      DifferentiableAt ℝ (dxField S.T) z ∧ DifferentiableAt ℝ (dyField S.T) z := by rfl

/-- Classical solution predicate for the full 2D compressible Navier–Stokes system (including the
calorically perfect total-energy relation) on `U : Set (ℝ × EuclideanSpace ℝ (Fin 2))`. -/
def SolvesCompressibleNS (G : IdealGasParams) (S : CompressibleNSState)
    (U : Set (ℝ × EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ z ∈ U,
    0 < S.rho z ∧ 0 < S.T z ∧
    S.energy z = eosTotalEnergy G (S.rho z) (S.u z) (S.v z) (S.T z) ∧
    CompressibleNSRegularAt S z ∧
    (dtField S.rho z + dxField (fun w ↦ S.rho w * S.u w) z +
      dyField (fun w ↦ S.rho w * S.v w) z = 0) ∧
    (dtField (fun w ↦ S.rho w * S.u w) z +
        dxField (fun w ↦ S.rho w * S.u w ^ 2 + S.pressure G w) z +
        dyField (fun w ↦ S.rho w * S.u w * S.v w) z =
      (1 / G.re) * (dxField (S.tauXX G) z + dyField (S.tauXY G) z)) ∧
    (dtField (fun w ↦ S.rho w * S.v w) z +
        dxField (fun w ↦ S.rho w * S.u w * S.v w) z +
        dyField (fun w ↦ S.rho w * S.v w ^ 2 + S.pressure G w) z =
      (1 / G.re) * (dxField (S.tauXY G) z + dyField (S.tauYY G) z)) ∧
    (dtField S.energy z +
        dxField (fun w ↦ (S.energy w + S.pressure G w) * S.u w) z +
        dyField (fun w ↦ (S.energy w + S.pressure G w) * S.v w) z =
      (1 / G.re) *
        (dxField (fun w ↦ S.u w * S.tauXX G w + S.v w * S.tauXY G w +
            S.conductivity G w * dxField S.T w) z +
         dyField (fun w ↦ S.u w * S.tauXY G w + S.v w * S.tauYY G w +
            S.conductivity G w * dyField S.T w) z))

/-- Two-dimensional steady compressible Navier–Stokes field configuration on $\mathbb{R}^2$. -/
@[ext] structure SteadyCompressibleNSState where
  /-- Spatial density field $\rho(x, y)$. -/
  rho : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Spatial $x$-velocity field $u(x, y)$. -/
  u : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Spatial $y$-velocity field $v(x, y)$. -/
  v : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Spatial static temperature field $T(x, y)$. -/
  T : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Spatial total energy density field $E(x, y)$. -/
  energy : EuclideanSpace ℝ (Fin 2) → ℝ

/-- Lift of a steady configuration `S` to a time-independent `CompressibleNSState`. -/
def SteadyCompressibleNSState.toSpaceTime (S : SteadyCompressibleNSState) :
    CompressibleNSState where
  rho := fun z ↦ S.rho z.2
  u := fun z ↦ S.u z.2
  v := fun z ↦ S.v z.2
  T := fun z ↦ S.T z.2
  energy := fun z ↦ S.energy z.2

theorem SteadyCompressibleNSState.toSpaceTime_def (S : SteadyCompressibleNSState) :
    S.toSpaceTime =
      ⟨fun z ↦ S.rho z.2, fun z ↦ S.u z.2, fun z ↦ S.v z.2, fun z ↦ S.T z.2,
        fun z ↦ S.energy z.2⟩ := by rfl

@[simp, grind =]
theorem SteadyCompressibleNSState.toSpaceTime_rho (S : SteadyCompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : S.toSpaceTime.rho z = S.rho z.2 := by rfl

@[simp, grind =]
theorem SteadyCompressibleNSState.toSpaceTime_u (S : SteadyCompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : S.toSpaceTime.u z = S.u z.2 := by rfl

@[simp, grind =]
theorem SteadyCompressibleNSState.toSpaceTime_v (S : SteadyCompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : S.toSpaceTime.v z = S.v z.2 := by rfl

@[simp, grind =]
theorem SteadyCompressibleNSState.toSpaceTime_T (S : SteadyCompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : S.toSpaceTime.T z = S.T z.2 := by rfl

@[simp, grind =]
theorem SteadyCompressibleNSState.toSpaceTime_energy (S : SteadyCompressibleNSState)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : S.toSpaceTime.energy z = S.energy z.2 := by rfl

/-- Equation-of-state pressure field $p = R \rho T$ of `S : SteadyCompressibleNSState`. -/
def SteadyCompressibleNSState.pressure (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := eosPressure G (S.rho x) (S.T x)

theorem SteadyCompressibleNSState.pressure_def (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) : S.pressure G x = eosPressure G (S.rho x) (S.T x) := by rfl

/-- Sutherland dynamic viscosity field $\mu(T)$ of `S : SteadyCompressibleNSState`. -/
def SteadyCompressibleNSState.viscosity (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := sutherlandViscosity G (S.T x)

theorem SteadyCompressibleNSState.viscosity_def (S : SteadyCompressibleNSState)
    (G : IdealGasParams) (x : EuclideanSpace ℝ (Fin 2)) :
    S.viscosity G x = sutherlandViscosity G (S.T x) := by rfl

/-- Fourier thermal conductivity field $\kappa(\mu)$ of `S : SteadyCompressibleNSState`. -/
def SteadyCompressibleNSState.conductivity (S : SteadyCompressibleNSState)
    (G : IdealGasParams) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  thermalConductivity G (S.viscosity G x)

theorem SteadyCompressibleNSState.conductivity_def (S : SteadyCompressibleNSState)
    (G : IdealGasParams) (x : EuclideanSpace ℝ (Fin 2)) :
    S.conductivity G x = thermalConductivity G (S.viscosity G x) := by rfl

/-- Normal viscous stress component $\tau_{xx}$ of `S : SteadyCompressibleNSState`. -/
def SteadyCompressibleNSState.tauXX (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  viscousTauXX (S.viscosity G x) (dxSpatial S.u x) (dySpatial S.v x)

theorem SteadyCompressibleNSState.tauXX_def (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) :
    S.tauXX G x = viscousTauXX (S.viscosity G x) (dxSpatial S.u x) (dySpatial S.v x) := by rfl

/-- Normal viscous stress component $\tau_{yy}$ of `S : SteadyCompressibleNSState`. -/
def SteadyCompressibleNSState.tauYY (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  viscousTauYY (S.viscosity G x) (dxSpatial S.u x) (dySpatial S.v x)

theorem SteadyCompressibleNSState.tauYY_def (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) :
    S.tauYY G x = viscousTauYY (S.viscosity G x) (dxSpatial S.u x) (dySpatial S.v x) := by rfl

/-- Shear viscous stress component $\tau_{xy}$ of `S : SteadyCompressibleNSState`. -/
def SteadyCompressibleNSState.tauXY (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  viscousTauXY (S.viscosity G x) (dySpatial S.u x) (dxSpatial S.v x)

theorem SteadyCompressibleNSState.tauXY_def (S : SteadyCompressibleNSState) (G : IdealGasParams)
    (x : EuclideanSpace ℝ (Fin 2)) :
    S.tauXY G x = viscousTauXY (S.viscosity G x) (dySpatial S.u x) (dxSpatial S.v x) := by rfl

/-- Pointwise spatial differentiability regularity of a steady configuration `S` at `x`. -/
def SteadyCompressibleNSRegularAt (S : SteadyCompressibleNSState)
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  DifferentiableAt ℝ S.rho x ∧ DifferentiableAt ℝ S.u x ∧
  DifferentiableAt ℝ S.v x ∧ DifferentiableAt ℝ S.T x ∧ DifferentiableAt ℝ S.energy x ∧
  DifferentiableAt ℝ (dxSpatial S.u) x ∧ DifferentiableAt ℝ (dySpatial S.u) x ∧
  DifferentiableAt ℝ (dxSpatial S.v) x ∧ DifferentiableAt ℝ (dySpatial S.v) x ∧
  DifferentiableAt ℝ (dxSpatial S.T) x ∧ DifferentiableAt ℝ (dySpatial S.T) x

@[simp, grind =]
theorem steadyCompressibleNSRegularAt_iff (S : SteadyCompressibleNSState)
    (x : EuclideanSpace ℝ (Fin 2)) :
    SteadyCompressibleNSRegularAt S x ↔
      DifferentiableAt ℝ S.rho x ∧ DifferentiableAt ℝ S.u x ∧
      DifferentiableAt ℝ S.v x ∧ DifferentiableAt ℝ S.T x ∧ DifferentiableAt ℝ S.energy x ∧
      DifferentiableAt ℝ (dxSpatial S.u) x ∧ DifferentiableAt ℝ (dySpatial S.u) x ∧
      DifferentiableAt ℝ (dxSpatial S.v) x ∧ DifferentiableAt ℝ (dySpatial S.v) x ∧
      DifferentiableAt ℝ (dxSpatial S.T) x ∧ DifferentiableAt ℝ (dySpatial S.T) x := by rfl

private lemma steadyCompressibleNSRegularAt_toSpaceTime {S : SteadyCompressibleNSState}
    {z : ℝ × EuclideanSpace ℝ (Fin 2)} (h : SteadyCompressibleNSRegularAt S z.2) :
    CompressibleNSRegularAt S.toSpaceTime z := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨h1.comp z differentiableAt_snd, h2.comp z differentiableAt_snd,
    h3.comp z differentiableAt_snd, h4.comp z differentiableAt_snd,
    h5.comp z differentiableAt_snd, h6.comp z differentiableAt_snd,
    h7.comp z differentiableAt_snd, h8.comp z differentiableAt_snd,
    h9.comp z differentiableAt_snd, h10.comp z differentiableAt_snd,
    h11.comp z differentiableAt_snd⟩

/-- Classical solution predicate for the steady ($\partial_t \equiv 0$) 2D compressible
Navier–Stokes system on `Ω : Set (EuclideanSpace ℝ (Fin 2))`. -/
def SolvesSteadyCompressibleNS (G : IdealGasParams) (S : SteadyCompressibleNSState)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ Ω,
    0 < S.rho x ∧ 0 < S.T x ∧
    S.energy x = eosTotalEnergy G (S.rho x) (S.u x) (S.v x) (S.T x) ∧
    SteadyCompressibleNSRegularAt S x ∧
    (dxSpatial (fun w ↦ S.rho w * S.u w) x + dySpatial (fun w ↦ S.rho w * S.v w) x = 0) ∧
    (dxSpatial (fun w ↦ S.rho w * S.u w ^ 2 + S.pressure G w) x +
        dySpatial (fun w ↦ S.rho w * S.u w * S.v w) x =
      (1 / G.re) * (dxSpatial (S.tauXX G) x + dySpatial (S.tauXY G) x)) ∧
    (dxSpatial (fun w ↦ S.rho w * S.u w * S.v w) x +
        dySpatial (fun w ↦ S.rho w * S.v w ^ 2 + S.pressure G w) x =
      (1 / G.re) * (dxSpatial (S.tauXY G) x + dySpatial (S.tauYY G) x)) ∧
    (dxSpatial (fun w ↦ (S.energy w + S.pressure G w) * S.u w) x +
        dySpatial (fun w ↦ (S.energy w + S.pressure G w) * S.v w) x =
      (1 / G.re) *
        (dxSpatial (fun w ↦ S.u w * S.tauXX G w + S.v w * S.tauXY G w +
            S.conductivity G w * dxSpatial S.T w) x +
         dySpatial (fun w ↦ S.u w * S.tauXY G w + S.v w * S.tauYY G w +
            S.conductivity G w * dySpatial S.T w) x))

/-- Any steady solution `S` lifts to an unsteady solution `S.toSpaceTime` on `Set.univ ×ˢ Ω`. -/
theorem SolvesSteadyCompressibleNS.toUnsteady {G : IdealGasParams}
    {S : SteadyCompressibleNSState} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : SolvesSteadyCompressibleNS G S Ω) :
    SolvesCompressibleNS G S.toSpaceTime (Set.univ ×ˢ Ω) := by
  intro z hz
  obtain ⟨hρ, hT, hE, hreg, hcont, hxmom, hymom, henergy⟩ := hS z.2 hz.2
  refine ⟨hρ, hT, hE, steadyCompressibleNSRegularAt_toSpaceTime hreg, ?_, ?_, ?_, ?_⟩
  · rw [show dtField S.toSpaceTime.rho z = 0 from deriv_const z.1 (S.rho z.2), zero_add]
    exact hcont
  · rw [show dtField (fun w ↦ S.toSpaceTime.rho w * S.toSpaceTime.u w) z = 0 from
      deriv_const z.1 (S.rho z.2 * S.u z.2), zero_add]; exact hxmom
  · rw [show dtField (fun w ↦ S.toSpaceTime.rho w * S.toSpaceTime.v w) z = 0 from
      deriv_const z.1 (S.rho z.2 * S.v z.2), zero_add]; exact hymom
  · rw [show dtField S.toSpaceTime.energy z = 0 from deriv_const z.1 (S.energy z.2), zero_add]
    exact henergy

/-- Uniform freestream steady state associated with gas parameters `G` and `FreestreamState` `F`.
-/
def uniformFreestreamState (G : IdealGasParams) (F : FreestreamState) :
    SteadyCompressibleNSState where
  rho := fun _ ↦ F.rhoInf
  u := fun _ ↦ F.uInf
  v := fun _ ↦ F.vInf
  T := fun _ ↦ F.tInf
  energy := fun _ ↦ eosTotalEnergy G F.rhoInf F.uInf F.vInf F.tInf

theorem uniformFreestreamState_def (G : IdealGasParams) (F : FreestreamState) :
    uniformFreestreamState G F =
      ⟨fun _ ↦ F.rhoInf, fun _ ↦ F.uInf, fun _ ↦ F.vInf, fun _ ↦ F.tInf,
        fun _ ↦ eosTotalEnergy G F.rhoInf F.uInf F.vInf F.tInf⟩ := by rfl

private lemma steadyCompressibleNSRegularAt_const (ρ₀ u₀ v₀ T₀ E₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    SteadyCompressibleNSRegularAt
      ⟨fun _ ↦ ρ₀, fun _ ↦ u₀, fun _ ↦ v₀, fun _ ↦ T₀, fun _ ↦ E₀⟩ x := by
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [funext (dxSpatial_const u₀)]; exact differentiableAt_const 0
  · rw [funext (dySpatial_const u₀)]; exact differentiableAt_const 0
  · rw [funext (dxSpatial_const v₀)]; exact differentiableAt_const 0
  · rw [funext (dySpatial_const v₀)]; exact differentiableAt_const 0
  · rw [funext (dxSpatial_const T₀)]; exact differentiableAt_const 0
  · rw [funext (dySpatial_const T₀)]; exact differentiableAt_const 0

/-- Every uniform freestream state with positive density and temperature solves
`SolvesSteadyCompressibleNS` on `Set.univ`. -/
theorem uniformFreestream_solvesSteadyCompressibleNS (G : IdealGasParams)
    {F : FreestreamState} (hρ : 0 < F.rhoInf) (hT : 0 < F.tInf) :
    SolvesSteadyCompressibleNS G (uniformFreestreamState G F) Set.univ := by
  intro x _
  set S := uniformFreestreamState G F
  have htxx : ∀ w, S.tauXX G w = viscousTauXX (sutherlandViscosity G F.tInf) 0 0 := fun w ↦ by
    dsimp only [S]
    rw [SteadyCompressibleNSState.tauXX_def, SteadyCompressibleNSState.viscosity_def,
      uniformFreestreamState_def, dxSpatial_const, dySpatial_const]
  have htyy : ∀ w, S.tauYY G w = viscousTauYY (sutherlandViscosity G F.tInf) 0 0 := fun w ↦ by
    dsimp only [S]
    rw [SteadyCompressibleNSState.tauYY_def, SteadyCompressibleNSState.viscosity_def,
      uniformFreestreamState_def, dxSpatial_const, dySpatial_const]
  have htxy : ∀ w, S.tauXY G w = viscousTauXY (sutherlandViscosity G F.tInf) 0 0 := fun w ↦ by
    dsimp only [S]
    rw [SteadyCompressibleNSState.tauXY_def, SteadyCompressibleNSState.viscosity_def,
      uniformFreestreamState_def, dySpatial_const, dxSpatial_const]
  refine ⟨hρ, hT, rfl, steadyCompressibleNSRegularAt_const _ _ _ _ _ x, ?_, ?_, ?_, ?_⟩
  · rw [dxSpatial_eq_const (fun w ↦ S.rho w * S.u w) (F.rhoInf * F.uInf) (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ S.rho w * S.v w) (F.rhoInf * F.vInf) (fun _ ↦ rfl) x, add_zero]
  · rw [dxSpatial_eq_const (fun w ↦ S.rho w * S.u w ^ 2 + S.pressure G w)
        (F.rhoInf * F.uInf ^ 2 + eosPressure G F.rhoInf F.tInf) (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ S.rho w * S.u w * S.v w) (F.rhoInf * F.uInf * F.vInf)
        (fun _ ↦ rfl) x,
      dxSpatial_eq_const (S.tauXX G) _ htxx x, dySpatial_eq_const (S.tauXY G) _ htxy x,
      add_zero, mul_zero]
  · rw [dxSpatial_eq_const (fun w ↦ S.rho w * S.u w * S.v w) (F.rhoInf * F.uInf * F.vInf)
        (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ S.rho w * S.v w ^ 2 + S.pressure G w)
        (F.rhoInf * F.vInf ^ 2 + eosPressure G F.rhoInf F.tInf) (fun _ ↦ rfl) x,
      dxSpatial_eq_const (S.tauXY G) _ htxy x, dySpatial_eq_const (S.tauYY G) _ htyy x,
      add_zero, mul_zero]
  · rw [dxSpatial_eq_const (fun w ↦ (S.energy w + S.pressure G w) * S.u w)
        ((eosTotalEnergy G F.rhoInf F.uInf F.vInf F.tInf + eosPressure G F.rhoInf F.tInf) *
          F.uInf) (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ (S.energy w + S.pressure G w) * S.v w)
        ((eosTotalEnergy G F.rhoInf F.uInf F.vInf F.tInf + eosPressure G F.rhoInf F.tInf) *
          F.vInf) (fun _ ↦ rfl) x,
      dxSpatial_eq_const
        (fun w ↦ S.u w * S.tauXX G w + S.v w * S.tauXY G w + S.conductivity G w * dxSpatial S.T w)
        0 (fun w ↦ by
          change F.uInf * S.tauXX G w + F.vInf * S.tauXY G w +
            S.conductivity G w * dxSpatial (fun _ ↦ F.tInf) w = 0
          rw [htxx w, htxy w, dxSpatial_const]; simp [viscousTauXY_def]) x,
      dySpatial_eq_const
        (fun w ↦ S.u w * S.tauXY G w + S.v w * S.tauYY G w + S.conductivity G w * dySpatial S.T w)
        0 (fun w ↦ by
          change F.uInf * S.tauXY G w + F.vInf * S.tauYY G w +
            S.conductivity G w * dySpatial (fun _ ↦ F.tInf) w = 0
          rw [htxy w, htyy w, dySpatial_const]; simp [viscousTauXY_def]) x,
      add_zero, mul_zero]

/-- Steady planar parallel shear configuration $(u(y), 0)$ with $y$-dependent $\rho(y), T(y), E(y)$.
-/
def parallelShearState (rhoOfY uOfY tempOfY energyOfY : ℝ → ℝ) :
    SteadyCompressibleNSState where
  rho := fun x ↦ rhoOfY (x 1)
  u := fun x ↦ uOfY (x 1)
  v := fun _ ↦ 0
  T := fun x ↦ tempOfY (x 1)
  energy := fun x ↦ energyOfY (x 1)

theorem parallelShearState_def (rhoOfY uOfY tempOfY energyOfY : ℝ → ℝ) :
    parallelShearState rhoOfY uOfY tempOfY energyOfY =
      ⟨fun x ↦ rhoOfY (x 1), fun x ↦ uOfY (x 1), fun _ ↦ 0,
        fun x ↦ tempOfY (x 1), fun x ↦ energyOfY (x 1)⟩ := by rfl

private lemma parallelShear_tauXX_zero (G : IdealGasParams)
    (rhoOfY uOfY tempOfY energyOfY : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelShearState rhoOfY uOfY tempOfY energyOfY).tauXX G x = 0 := by
  rw [SteadyCompressibleNSState.tauXX_def, parallelShearState_def,
    dxSpatial_of_yOnly, dySpatial_const, viscousTauXX_zero_zero]

private lemma parallelShear_tauYY_zero (G : IdealGasParams)
    (rhoOfY uOfY tempOfY energyOfY : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelShearState rhoOfY uOfY tempOfY energyOfY).tauYY G x = 0 := by
  rw [SteadyCompressibleNSState.tauYY_def, parallelShearState_def,
    dxSpatial_of_yOnly, dySpatial_const, viscousTauYY_zero_zero]

private lemma parallelShear_tauXY_eq (G : IdealGasParams)
    (rhoOfY uOfY tempOfY energyOfY : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (parallelShearState rhoOfY uOfY tempOfY energyOfY).tauXY G x =
      sutherlandViscosity G (tempOfY (x 1)) * deriv uOfY (x 1) := by
  rw [SteadyCompressibleNSState.tauXY_def, SteadyCompressibleNSState.viscosity_def,
    parallelShearState_def, dySpatial_of_yOnly, dxSpatial_const,
    viscousTauXY_def, add_zero]

/-- Exact characterization of when a regular positive parallel shear configuration solves the
steady 2D compressible Navier–Stokes equations on `Set.univ`. -/
theorem parallelShear_solvesSteadyCompressibleNS_iff {G : IdealGasParams}
    (hG : GasParamsAdmissible G) (rhoOfY uOfY tempOfY energyOfY : ℝ → ℝ)
    (hpos : ∀ y, 0 < rhoOfY y ∧ 0 < tempOfY y)
    (henergy : ∀ y,
      energyOfY y = eosTotalEnergy G (rhoOfY y) (uOfY y) 0 (tempOfY y))
    (hreg : ∀ y,
      DifferentiableAt ℝ rhoOfY y ∧ DifferentiableAt ℝ uOfY y ∧
      DifferentiableAt ℝ tempOfY y ∧ DifferentiableAt ℝ energyOfY y ∧
      DifferentiableAt ℝ (deriv uOfY) y ∧ DifferentiableAt ℝ (deriv tempOfY) y) :
    SolvesSteadyCompressibleNS G (parallelShearState rhoOfY uOfY tempOfY energyOfY) Set.univ ↔
      (∀ y, deriv (fun s ↦ eosPressure G (rhoOfY s) (tempOfY s)) y = 0) ∧
      (∀ y, deriv (fun s ↦ sutherlandViscosity G (tempOfY s) * deriv uOfY s) y = 0) ∧
      (∀ y, deriv (fun s ↦
          uOfY s * (sutherlandViscosity G (tempOfY s) * deriv uOfY s) +
            thermalConductivity G (sutherlandViscosity G (tempOfY s)) *
              deriv tempOfY s) y = 0) := by
  set S := parallelShearState rhoOfY uOfY tempOfY energyOfY
  have hre_ne : (1 / G.re : ℝ) ≠ 0 := one_div_ne_zero hG.2.2.1.ne'
  have hregS : ∀ x, SteadyCompressibleNSRegularAt S x := fun x ↦ by
    obtain ⟨hρ, hu, hT, hE, hdu, hdT⟩ := hreg (x 1)
    refine ⟨differentiableAt_yOnly hρ, differentiableAt_yOnly hu, differentiableAt_const 0,
      differentiableAt_yOnly hT, differentiableAt_yOnly hE, ?_, differentiableAt_yOnly hdu,
      ?_, ?_, ?_, differentiableAt_yOnly hdT⟩
    · dsimp only [S]
      rw [parallelShearState_def, funext (dxSpatial_of_yOnly uOfY)]
      exact differentiableAt_const 0
    · dsimp only [S]
      rw [parallelShearState_def, funext (dxSpatial_const 0)]
      exact differentiableAt_const 0
    · dsimp only [S]
      rw [parallelShearState_def, funext (dySpatial_const 0)]
      exact differentiableAt_const 0
    · dsimp only [S]
      rw [parallelShearState_def, funext (dxSpatial_of_yOnly tempOfY)]
      exact differentiableAt_const 0
  have hcont : ∀ x, dxSpatial (fun w ↦ S.rho w * S.u w) x +
      dySpatial (fun w ↦ S.rho w * S.v w) x = 0 := fun x ↦ by
    rw [dxSpatial_comp_coord1 (fun w ↦ S.rho w * S.u w) (fun s ↦ rhoOfY s * uOfY s)
        (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ S.rho w * S.v w) 0 (fun w ↦ mul_zero (S.rho w)) x, add_zero]
  have hymom_eq : ∀ x,
      (dxSpatial (fun w ↦ S.rho w * S.u w * S.v w) x +
          dySpatial (fun w ↦ S.rho w * S.v w ^ 2 + S.pressure G w) x =
        (1 / G.re) * (dxSpatial (S.tauXY G) x + dySpatial (S.tauYY G) x)) ↔
      deriv (fun s ↦ eosPressure G (rhoOfY s) (tempOfY s)) (x 1) = 0 := fun x ↦ by
    rw [dxSpatial_eq_const (fun w ↦ S.rho w * S.u w * S.v w) 0
        (fun w ↦ mul_zero (S.rho w * S.u w)) x,
      dySpatial_comp_coord1 (fun w ↦ S.rho w * S.v w ^ 2 + S.pressure G w)
        (fun s ↦ eosPressure G (rhoOfY s) (tempOfY s)) (fun w ↦ by
          change rhoOfY (w 1) * (0 : ℝ) ^ 2 + eosPressure G (rhoOfY (w 1)) (tempOfY (w 1)) = _
          ring) x,
      dxSpatial_comp_coord1 (S.tauXY G)
        (fun s ↦ sutherlandViscosity G (tempOfY s) * deriv uOfY s)
        (parallelShear_tauXY_eq G rhoOfY uOfY tempOfY energyOfY) x,
      dySpatial_eq_const (S.tauYY G) 0
        (parallelShear_tauYY_zero G rhoOfY uOfY tempOfY energyOfY) x, zero_add, add_zero,
      mul_zero]
  have hxmom_eq : ∀ x,
      (dxSpatial (fun w ↦ S.rho w * S.u w ^ 2 + S.pressure G w) x +
          dySpatial (fun w ↦ S.rho w * S.u w * S.v w) x =
        (1 / G.re) * (dxSpatial (S.tauXX G) x + dySpatial (S.tauXY G) x)) ↔
      deriv (fun s ↦ sutherlandViscosity G (tempOfY s) * deriv uOfY s) (x 1) = 0 := fun x ↦ by
    rw [dxSpatial_comp_coord1 (fun w ↦ S.rho w * S.u w ^ 2 + S.pressure G w)
        (fun s ↦ rhoOfY s * uOfY s ^ 2 + eosPressure G (rhoOfY s) (tempOfY s))
        (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ S.rho w * S.u w * S.v w) 0
        (fun w ↦ mul_zero (S.rho w * S.u w)) x,
      dxSpatial_eq_const (S.tauXX G) 0
        (parallelShear_tauXX_zero G rhoOfY uOfY tempOfY energyOfY) x,
      dySpatial_comp_coord1 (S.tauXY G)
        (fun s ↦ sutherlandViscosity G (tempOfY s) * deriv uOfY s)
        (parallelShear_tauXY_eq G rhoOfY uOfY tempOfY energyOfY) x,
      add_zero, zero_add, eq_comm, mul_eq_zero]
    exact or_iff_right hre_ne
  have henergy_eq : ∀ x,
      (dxSpatial (fun w ↦ (S.energy w + S.pressure G w) * S.u w) x +
          dySpatial (fun w ↦ (S.energy w + S.pressure G w) * S.v w) x =
        (1 / G.re) *
          (dxSpatial (fun w ↦ S.u w * S.tauXX G w + S.v w * S.tauXY G w +
              S.conductivity G w * dxSpatial S.T w) x +
           dySpatial (fun w ↦ S.u w * S.tauXY G w + S.v w * S.tauYY G w +
              S.conductivity G w * dySpatial S.T w) x)) ↔
      deriv (fun s ↦
        uOfY s * (sutherlandViscosity G (tempOfY s) * deriv uOfY s) +
          thermalConductivity G (sutherlandViscosity G (tempOfY s)) *
            deriv tempOfY s) (x 1) = 0 := fun x ↦ by
    rw [dxSpatial_comp_coord1 (fun w ↦ (S.energy w + S.pressure G w) * S.u w)
        (fun s ↦ (energyOfY s + eosPressure G (rhoOfY s) (tempOfY s)) * uOfY s)
        (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ (S.energy w + S.pressure G w) * S.v w) 0
        (fun w ↦ mul_zero (S.energy w + S.pressure G w)) x,
      dxSpatial_eq_const
        (fun w ↦ S.u w * S.tauXX G w + S.v w * S.tauXY G w + S.conductivity G w * dxSpatial S.T w)
        0 (fun w ↦ by
          change uOfY (w 1) * S.tauXX G w + 0 * S.tauXY G w +
            S.conductivity G w * dxSpatial (fun z ↦ tempOfY (z 1)) w = 0
          rw [parallelShear_tauXX_zero, dxSpatial_of_yOnly]; ring) x,
      dySpatial_comp_coord1
        (fun w ↦ S.u w * S.tauXY G w + S.v w * S.tauYY G w + S.conductivity G w * dySpatial S.T w)
        (fun s ↦ uOfY s * (sutherlandViscosity G (tempOfY s) * deriv uOfY s) +
          thermalConductivity G (sutherlandViscosity G (tempOfY s)) * deriv tempOfY s)
        (fun w ↦ by
          change uOfY (w 1) * S.tauXY G w + 0 * S.tauYY G w +
            thermalConductivity G (sutherlandViscosity G (tempOfY (w 1))) *
              dySpatial (fun z ↦ tempOfY (z 1)) w = _
          rw [parallelShear_tauXY_eq, parallelShear_tauYY_zero, dySpatial_of_yOnly]; ring) x,
      add_zero, zero_add, eq_comm, mul_eq_zero]
    exact or_iff_right hre_ne
  constructor
  · intro hS
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨_, _, _, _, _, _, hymom, _⟩ := hS (WithLp.toLp 2 ![0, y]) (Set.mem_univ _)
      exact (hymom_eq (WithLp.toLp 2 ![0, y])).mp hymom
    · obtain ⟨_, _, _, _, _, hxmom, _, _⟩ := hS (WithLp.toLp 2 ![0, y]) (Set.mem_univ _)
      exact (hxmom_eq (WithLp.toLp 2 ![0, y])).mp hxmom
    · obtain ⟨_, _, _, _, _, _, _, henergy_pde⟩ := hS (WithLp.toLp 2 ![0, y]) (Set.mem_univ _)
      exact (henergy_eq (WithLp.toLp 2 ![0, y])).mp henergy_pde
  · rintro ⟨hp_ode, hxmom_ode, henergy_ode⟩ x _
    exact ⟨(hpos (x 1)).1, (hpos (x 1)).2, henergy (x 1), hregS x, hcont x,
      (hxmom_eq x).mpr (hxmom_ode (x 1)), (hymom_eq x).mpr (hp_ode (x 1)),
      (henergy_eq x).mpr (henergy_ode (x 1))⟩

/-- No global planar parallel shear configuration with linear velocity $u(y) = y$ can satisfy
`SolvesSteadyCompressibleNS` on `Set.univ` under admissible gas and Sutherland parameters. -/
theorem linearShear_not_solvesSteadyCompressibleNS {G : IdealGasParams}
    (hG : GasParamsAdmissible G) (rhoOfY uOfY tempOfY energyOfY : ℝ → ℝ)
    (hu : uOfY = fun y ↦ y) :
    ¬ SolvesSteadyCompressibleNS G (parallelShearState rhoOfY uOfY tempOfY energyOfY) Set.univ := by
  intro hS
  have hpos : ∀ y, 0 < rhoOfY y ∧ 0 < tempOfY y := fun y ↦
    let ⟨hρ, hT, _⟩ := hS (WithLp.toLp 2 ![0, y]) (Set.mem_univ _); ⟨hρ, hT⟩
  have henergy : ∀ y,
      energyOfY y = eosTotalEnergy G (rhoOfY y) (uOfY y) 0 (tempOfY y) := fun y ↦
    (hS (WithLp.toLp 2 ![0, y]) (Set.mem_univ _)).2.2.1
  have hreg : ∀ y,
      DifferentiableAt ℝ rhoOfY y ∧ DifferentiableAt ℝ uOfY y ∧
      DifferentiableAt ℝ tempOfY y ∧ DifferentiableAt ℝ energyOfY y ∧
      DifferentiableAt ℝ (deriv uOfY) y ∧ DifferentiableAt ℝ (deriv tempOfY) y := fun y ↦ by
    obtain ⟨_, _, _, hr, _⟩ := hS (WithLp.toLp 2 ![0, y]) (Set.mem_univ _)
    have hdx0 : ∀ (g : ℝ → ℝ),
        DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ g (w 1))
          (WithLp.toLp 2 ![0, y]) → DifferentiableAt ℝ g y := fun g hg ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y := by
        have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2))) =
            fun s : ℝ ↦ s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          ext s i; fin_cases i <;> simp
        rw [heq]
        simpa using (hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      exact (hg.hasFDerivAt.comp_hasDerivAt y hline).differentiableAt
    refine ⟨hdx0 _ hr.1, hdx0 _ hr.2.1, hdx0 _ hr.2.2.2.1, hdx0 _ hr.2.2.2.2.1,
      by rw [hu]; simp, hdx0 (deriv tempOfY) hr.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨_, hxmom, hen⟩ :=
    (parallelShear_solvesSteadyCompressibleNS_iff
      hG rhoOfY uOfY tempOfY energyOfY hpos henergy hreg).mp hS
  have hdu : ∀ s, deriv uOfY s = 1 := fun s ↦ by rw [hu]; exact deriv_id s
  have hmu_deriv : ∀ y, deriv (fun s ↦ sutherlandViscosity G (tempOfY s)) y = 0 := fun y ↦ by
    simpa [hdu] using hxmom y
  have hmu_diff : Differentiable ℝ (fun s ↦ sutherlandViscosity G (tempOfY s)) := fun y ↦
    (differentiableAt_sutherlandViscosity hG (hpos y).2).comp y (hreg y).2.2.1
  have hmu_const : ∀ y, sutherlandViscosity G (tempOfY y) = sutherlandViscosity G (tempOfY 0) :=
    fun y ↦ is_const_of_deriv_eq_zero hmu_diff hmu_deriv y 0
  have hT_const : tempOfY = fun _ ↦ tempOfY 0 := funext fun y ↦
    (strictMonoOn_sutherlandViscosity hG).injOn (hpos y).2 (hpos 0).2 (hmu_const y)
  have hdT : ∀ s, deriv tempOfY s = 0 := fun s ↦ by rw [hT_const]; simp
  have hen0 := hen 0
  have hfn : (fun s ↦
      uOfY s * (sutherlandViscosity G (tempOfY s) * deriv uOfY s) +
        thermalConductivity G (sutherlandViscosity G (tempOfY s)) * deriv tempOfY s) =
      fun s ↦ s * sutherlandViscosity G (tempOfY 0) := by
    ext s; rw [hdu, hdT, hu, hT_const]; simp
  rw [hfn] at hen0
  have hd_lin : HasDerivAt (fun s : ℝ ↦ s * sutherlandViscosity G (tempOfY 0))
      (sutherlandViscosity G (tempOfY 0)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (sutherlandViscosity G (tempOfY 0))
  rw [hd_lin.deriv] at hen0
  exact (sutherlandViscosity_pos hG (hpos 0).2).ne' hen0

/-- Conservative 2D Euler state $(\rho, (\rho u, \rho v), E) \in \mathbb{R} \times \mathbb{R}^2
\times \mathbb{R}$ associated with primitive variables $(\rho, u, v, T)$ and gas parameters `G`.
-/
def conservativeState2D (G : IdealGasParams) (ρ u v T : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (ρ, WithLp.toLp 2 ![ρ * u, ρ * v], eosTotalEnergy G ρ u v T)

theorem conservativeState2D_def (G : IdealGasParams) (ρ u v T : ℝ) :
    conservativeState2D G ρ u v T =
      (ρ, WithLp.toLp 2 ![ρ * u, ρ * v], eosTotalEnergy G ρ u v T) := by rfl

@[simp, grind =]
theorem conservativeState2D_fst (G : IdealGasParams) (ρ u v T : ℝ) :
    (conservativeState2D G ρ u v T).1 = ρ := by rfl

@[simp, grind =]
theorem conservativeState2D_momentum (G : IdealGasParams) (ρ u v T : ℝ) :
    (conservativeState2D G ρ u v T).2.1 = WithLp.toLp 2 ![ρ * u, ρ * v] := by rfl

@[simp, grind =]
theorem conservativeState2D_energy (G : IdealGasParams) (ρ u v T : ℝ) :
    (conservativeState2D G ρ u v T).2.2 = eosTotalEnergy G ρ u v T := by rfl

private lemma norm_sq_conservativeState2D_momentum (G : IdealGasParams) (ρ u v T : ℝ) :
    ‖(conservativeState2D G ρ u v T).2.1‖ ^ 2 = ρ ^ 2 * (u ^ 2 + v ^ 2) := by
  rw [conservativeState2D_momentum, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Any primitive state with $\rho > 0$ and $T > 0$ under `GasParamsAdmissible G` has strictly
positive conservative density and internal energy `E - ‖m‖ ^ 2 / (2 * ρ) = p / (γ - 1) > 0`. -/
theorem conservativeState2D_internalEnergy_pos {G : IdealGasParams}
    (hG : GasParamsAdmissible G) {ρ : ℝ} (hρ : 0 < ρ) (u v : ℝ) {T : ℝ} (hT : 0 < T) :
    let U := conservativeState2D G ρ u v T
    0 < U.1 ∧ 0 < U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1) := by
  intro U
  refine ⟨hρ, ?_⟩
  rw [show U = conservativeState2D G ρ u v T from rfl, conservativeState2D_energy,
    eosTotalEnergy_def, conservativeState2D_fst, norm_sq_conservativeState2D_momentum]
  have hid : eosPressure G ρ T / (G.gamma - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2) -
      ρ ^ 2 * (u ^ 2 + v ^ 2) / (2 * ρ) = eosPressure G ρ T / (G.gamma - 1) := by
    field_simp [hρ.ne']; ring
  rw [hid]
  exact div_pos (eosPressure_pos hG hρ hT) (sub_pos.mpr hG.1)

private lemma deriv_exp_quad_mul (R c a : ℝ) (hR : R ≠ 0) (P : ℝ → ℝ) (P' : ℝ)
    (hP : HasDerivAt P P' a) :
    HasDerivAt (fun s : ℝ ↦ Real.exp ((s ^ 2 + c) / (2 * R)) * P s)
      (Real.exp ((a ^ 2 + c) / (2 * R)) * ((a / R) * P a + P')) a := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + c) / (2 * R)) (a / R) a :=
    (((hasDerivAt_pow 2 a).add_const c).div_const (2 * R)).congr_deriv
      (by field_simp [hR]; ring)
  exact (hp.exp.mul hP).congr_deriv (by ring)

/-- Unconditional non-degenerate joint witness: constructs admissible `G : IdealGasParams`, two
distinct exact steady and unsteady compressible Navier–Stokes solutions on `Set.univ` (uniform
freestream and isothermal rigid-body rotation), and a non-constant linear shear configuration
$u(y) = y$ satisfying mass conservation, both momentum equations, calorically perfect total
energy coupling, nonzero shear stress, strictly positive viscous dissipation, and the global
viscous-heating obstruction against unforced steady energy balance. -/
theorem exists_compressibleNS_nontrivial_witness :
    ∃ (G : IdealGasParams) (S_free S_vortex S_shear : SteadyCompressibleNSState)
      (x₀ x₁ : EuclideanSpace ℝ (Fin 2)),
      GasParamsAdmissible G ∧
      S_free ≠ S_vortex ∧
      S_vortex.u x₀ ≠ S_vortex.u x₁ ∧
      SolvesSteadyCompressibleNS G S_free Set.univ ∧
      SolvesCompressibleNS G S_free.toSpaceTime Set.univ ∧
      SolvesSteadyCompressibleNS G S_vortex Set.univ ∧
      SolvesCompressibleNS G S_vortex.toSpaceTime Set.univ ∧
      S_shear.u x₀ ≠ S_shear.u x₁ ∧
      (∀ x, S_shear.energy x =
        eosTotalEnergy G (S_shear.rho x) (S_shear.u x) (S_shear.v x) (S_shear.T x)) ∧
      (∀ x, SteadyCompressibleNSRegularAt S_shear x) ∧
      (∀ x, dxSpatial (fun w ↦ S_shear.rho w * S_shear.u w) x +
        dySpatial (fun w ↦ S_shear.rho w * S_shear.v w) x = 0) ∧
      (∀ x, dxSpatial (fun w ↦ S_shear.rho w * S_shear.u w ^ 2 + S_shear.pressure G w) x +
          dySpatial (fun w ↦ S_shear.rho w * S_shear.u w * S_shear.v w) x =
        (1 / G.re) * (dxSpatial (S_shear.tauXX G) x + dySpatial (S_shear.tauXY G) x)) ∧
      (∀ x, dxSpatial (fun w ↦ S_shear.rho w * S_shear.u w * S_shear.v w) x +
          dySpatial (fun w ↦ S_shear.rho w * S_shear.v w ^ 2 + S_shear.pressure G w) x =
        (1 / G.re) * (dxSpatial (S_shear.tauXY G) x + dySpatial (S_shear.tauYY G) x)) ∧
      S_shear.tauXY G x₀ ≠ 0 ∧
      0 < S_shear.tauXX G x₀ * dxSpatial S_shear.u x₀ +
          S_shear.tauYY G x₀ * dySpatial S_shear.v x₀ +
          S_shear.tauXY G x₀ * (dySpatial S_shear.u x₀ + dxSpatial S_shear.v x₀) ∧
      ¬ SolvesSteadyCompressibleNS G S_shear Set.univ := by
  let G : IdealGasParams := ⟨7 / 5, 1 / 2, 500, 18 / 25, 1104 / 2731.5⟩
  have hG : GasParamsAdmissible G := by rw [gasParamsAdmissible_iff]; norm_num [G]
  have hR : 0 < gasConstant G := gasConstant_pos hG
  have hγ1 : G.gamma - 1 ≠ 0 := (sub_pos.mpr hG.1).ne'
  let R := gasConstant G
  let S_free := uniformFreestreamState G ⟨1, 1, 0, 1⟩
  let ρV : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp ((x 0 ^ 2 + x 1 ^ 2) / (2 * R))
  let S_vortex : SteadyCompressibleNSState :=
    { rho := ρV, u := fun x ↦ -(x 1), v := fun x ↦ x 0, T := fun _ ↦ 1,
      energy := fun x ↦ eosTotalEnergy G (ρV x) (-(x 1)) (x 0) 1 }
  let S_shear := parallelShearState (fun _ ↦ 1) (fun y ↦ y) (fun _ ↦ 1)
    (fun y ↦ eosTotalEnergy G 1 y 0 1)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hfree : SolvesSteadyCompressibleNS G S_free Set.univ :=
    uniformFreestream_solvesSteadyCompressibleNS G (by norm_num) (by norm_num)
  have hfree_u : SolvesCompressibleNS G S_free.toSpaceTime Set.univ := by
    simpa only [Set.univ_prod_univ] using hfree.toUnsteady
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let c1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hc0 : ∀ x, DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) x := fun x ↦
    c0.differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [c0, EuclideanSpace.inner_single_left])
  have hc1 : ∀ x, DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) x := fun x ↦
    c1.differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [c1, EuclideanSpace.inner_single_left])
  have hρV_diff : Differentiable ℝ ρV := by
    have hfn : ρV = fun w : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp ((w 0 * w 0 + w 1 * w 1) / (2 * R)) := by
      ext w; dsimp [ρV]; ring_nf
    rw [hfn]
    intro x
    have h0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 0) x :=
      (hc0 x).mul (hc0 x)
    have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 * w 1) x :=
      (hc1 x).mul (hc1 x)
    have h01 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 0 + w 1 * w 1) x :=
      h0.add h1
    have h01d : DifferentiableAt ℝ
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 * w 0 + w 1 * w 1) * (2 * R)⁻¹) x :=
      h01.mul_const (2 * R)⁻¹
    simpa only [div_eq_mul_inv] using h01d.exp
  have huV_diff : Differentiable ℝ S_vortex.u := fun x ↦ (hc1 x).neg
  have hvV_diff : Differentiable ℝ S_vortex.v := fun x ↦ hc0 x
  have hEV_diff : Differentiable ℝ S_vortex.energy := by
    have hfn : S_vortex.energy = fun w : EuclideanSpace ℝ (Fin 2) ↦
        (gasConstant G * 1 / (G.gamma - 1)) * ρV w +
          (1 / 2) * ρV w * (S_vortex.u w * S_vortex.u w + S_vortex.v w * S_vortex.v w) := by
      ext w; simp only [S_vortex, eosTotalEnergy_def, eosPressure_def]; ring
    rw [hfn]
    intro x
    exact ((hρV_diff x).const_mul (gasConstant G * 1 / (G.gamma - 1))).add
      (((hρV_diff x).const_mul (1 / 2)).mul
        (((huV_diff x).mul (huV_diff x)).add ((hvV_diff x).mul (hvV_diff x))))
  have hdx_uV : ∀ x, dxSpatial S_vortex.u x = 0 := fun x ↦ by
    rw [dxSpatial_def]; exact deriv_const (x 0) (-(x 1))
  have hdy_uV : ∀ x, dySpatial S_vortex.u x = -1 := fun x ↦ by
    rw [dySpatial_def]; exact (hasDerivAt_id (x 1)).neg.deriv
  have hdx_vV : ∀ x, dxSpatial S_vortex.v x = 1 := fun x ↦ by
    rw [dxSpatial_def]; exact (hasDerivAt_id (x 0)).deriv
  have hdy_vV : ∀ x, dySpatial S_vortex.v x = 0 := fun x ↦ by
    rw [dySpatial_def]; exact deriv_const (x 1) (x 0)
  have htxxV : ∀ x, S_vortex.tauXX G x = 0 := fun x ↦ by
    rw [SteadyCompressibleNSState.tauXX_def, hdx_uV, hdy_vV, viscousTauXX_zero_zero]
  have htyyV : ∀ x, S_vortex.tauYY G x = 0 := fun x ↦ by
    rw [SteadyCompressibleNSState.tauYY_def, hdx_uV, hdy_vV, viscousTauYY_zero_zero]
  have htxyV : ∀ x, S_vortex.tauXY G x = 0 := fun x ↦ by
    rw [SteadyCompressibleNSState.tauXY_def, hdy_uV, hdx_vV, viscousTauXY_def]; ring
  have hvortex : SolvesSteadyCompressibleNS G S_vortex Set.univ := by
    intro x _
    have hregV : SteadyCompressibleNSRegularAt S_vortex x := by
      refine ⟨hρV_diff x, huV_diff x, hvV_diff x, differentiableAt_const 1, hEV_diff x,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [funext hdx_uV]; exact differentiableAt_const 0
      · rw [funext hdy_uV]; exact differentiableAt_const (-1)
      · rw [funext hdx_vV]; exact differentiableAt_const 1
      · rw [funext hdy_vV]; exact differentiableAt_const 0
      · rw [funext (fun w ↦ dxSpatial_const (1 : ℝ) w)]; exact differentiableAt_const 0
      · rw [funext (fun w ↦ dySpatial_const (1 : ℝ) w)]; exact differentiableAt_const 0
    refine ⟨Real.exp_pos _, zero_lt_one, rfl, hregV, ?_, ?_, ?_, ?_⟩
    · have hx : dxSpatial (fun w ↦ S_vortex.rho w * S_vortex.u w) x =
          ρV x * ((x 0 / R) * -(x 1) + 0) := by
        have h : (fun s : ℝ ↦ S_vortex.rho !₂[s, x 1] * S_vortex.u !₂[s, x 1]) =
            fun s : ℝ ↦ Real.exp ((s ^ 2 + x 1 ^ 2) / (2 * R)) * -(x 1) := by
          ext s; simp only [S_vortex, ρV, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [dxSpatial_def, h]
        exact (deriv_exp_quad_mul R (x 1 ^ 2) (x 0) hR.ne' _ 0 (hasDerivAt_const _ _)).deriv
      have hy : dySpatial (fun w ↦ S_vortex.rho w * S_vortex.v w) x =
          ρV x * ((x 1 / R) * x 0 + 0) := by
        have h : (fun s : ℝ ↦ S_vortex.rho !₂[x 0, s] * S_vortex.v !₂[x 0, s]) =
            fun s : ℝ ↦ Real.exp ((s ^ 2 + x 0 ^ 2) / (2 * R)) * x 0 := by
          ext s; simp only [S_vortex, ρV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
        rw [dySpatial_def, h]
        simpa [add_comm] using
          (deriv_exp_quad_mul R (x 0 ^ 2) (x 1) hR.ne' _ 0 (hasDerivAt_const _ _)).deriv
      rw [hx, hy]; ring
    · have hx : dxSpatial (fun w ↦ S_vortex.rho w * S_vortex.u w ^ 2 + S_vortex.pressure G w) x =
          ρV x * ((x 0 / R) * ((-(x 1)) ^ 2 + R) + 0) := by
        have h : (fun s : ℝ ↦ S_vortex.rho !₂[s, x 1] * S_vortex.u !₂[s, x 1] ^ 2 +
              S_vortex.pressure G !₂[s, x 1]) =
            fun s : ℝ ↦ Real.exp ((s ^ 2 + x 1 ^ 2) / (2 * R)) * ((-(x 1)) ^ 2 + R) := by
          ext s
          simp only [SteadyCompressibleNSState.pressure_def, S_vortex, ρV, eosPressure_def, R,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [dxSpatial_def, h]
        exact (deriv_exp_quad_mul R (x 1 ^ 2) (x 0) hR.ne' _ 0 (hasDerivAt_const _ _)).deriv
      have hy : dySpatial (fun w ↦ S_vortex.rho w * S_vortex.u w * S_vortex.v w) x =
          ρV x * ((x 1 / R) * (-x 1 * x 0) + -(x 0)) := by
        have h : (fun s : ℝ ↦ S_vortex.rho !₂[x 0, s] * S_vortex.u !₂[x 0, s] *
              S_vortex.v !₂[x 0, s]) =
            fun s : ℝ ↦ Real.exp ((s ^ 2 + x 0 ^ 2) / (2 * R)) * (-s * x 0) := by
          ext s; simp only [S_vortex, ρV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
        rw [dySpatial_def, h]
        simpa [add_comm] using (deriv_exp_quad_mul R (x 0 ^ 2) (x 1) hR.ne'
          (fun s : ℝ ↦ -s * x 0) (-(x 0))
          (by simpa using (hasDerivAt_id (x 1)).neg.mul_const (x 0))).deriv
      have hR0 : R ≠ 0 := hR.ne'
      rw [hx, hy, dxSpatial_eq_const (S_vortex.tauXX G) 0 htxxV x,
        dySpatial_eq_const (S_vortex.tauXY G) 0 htxyV x]
      field_simp [hR0]; ring
    · have hx : dxSpatial (fun w ↦ S_vortex.rho w * S_vortex.u w * S_vortex.v w) x =
          ρV x * ((x 0 / R) * (-(x 1) * x 0) + -(x 1)) := by
        have h : (fun s : ℝ ↦ S_vortex.rho !₂[s, x 1] * S_vortex.u !₂[s, x 1] *
              S_vortex.v !₂[s, x 1]) =
            fun s : ℝ ↦ Real.exp ((s ^ 2 + x 1 ^ 2) / (2 * R)) * (-(x 1) * s) := by
          ext s; simp only [S_vortex, ρV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [dxSpatial_def, h]
        exact (deriv_exp_quad_mul R (x 1 ^ 2) (x 0) hR.ne' (fun s : ℝ ↦ -(x 1) * s) (-(x 1))
          (by simpa using (hasDerivAt_id (x 0)).const_mul (-(x 1)))).deriv
      have hy : dySpatial (fun w ↦ S_vortex.rho w * S_vortex.v w ^ 2 + S_vortex.pressure G w) x =
          ρV x * ((x 1 / R) * (x 0 ^ 2 + R) + 0) := by
        have h : (fun s : ℝ ↦ S_vortex.rho !₂[x 0, s] * S_vortex.v !₂[x 0, s] ^ 2 +
              S_vortex.pressure G !₂[x 0, s]) =
            fun s : ℝ ↦ Real.exp ((s ^ 2 + x 0 ^ 2) / (2 * R)) * (x 0 ^ 2 + R) := by
          ext s
          simp only [SteadyCompressibleNSState.pressure_def, S_vortex, ρV, eosPressure_def, R,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring_nf
        rw [dySpatial_def, h]
        simpa [add_comm] using
          (deriv_exp_quad_mul R (x 0 ^ 2) (x 1) hR.ne' _ 0 (hasDerivAt_const _ _)).deriv
      have hR0 : R ≠ 0 := hR.ne'
      rw [hx, hy, dxSpatial_eq_const (S_vortex.tauXY G) 0 htxyV x,
        dySpatial_eq_const (S_vortex.tauYY G) 0 htyyV x]
      field_simp [hR0]; ring
    · let C := G.gamma * R / (G.gamma - 1)
      have hx : dxSpatial (fun w ↦ (S_vortex.energy w + S_vortex.pressure G w) * S_vortex.u w) x =
          ρV x * ((x 0 / R) * ((C + (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)) * -(x 1)) +
            x 0 * -(x 1)) := by
        have h : (fun s : ℝ ↦ (S_vortex.energy !₂[s, x 1] +
              S_vortex.pressure G !₂[s, x 1]) * S_vortex.u !₂[s, x 1]) =
            fun s : ℝ ↦ Real.exp ((s ^ 2 + x 1 ^ 2) / (2 * R)) *
              ((C + (1 / 2) * (s ^ 2 + x 1 ^ 2)) * -(x 1)) := by
          ext s
          simp only [SteadyCompressibleNSState.pressure_def, S_vortex, ρV, eosTotalEnergy_def,
            eosPressure_def, R, C, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hγ1]; ring
        rw [dxSpatial_def, h]
        have hq : HasDerivAt (fun s : ℝ ↦ (C + (1 / 2) * (s ^ 2 + x 1 ^ 2)) * -(x 1))
            (x 0 * -(x 1)) (x 0) := by
          have h0 := ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).const_mul (1 / 2)
          exact ((h0.const_add C).mul_const (-(x 1))).congr_deriv (by ring)
        exact (deriv_exp_quad_mul R (x 1 ^ 2) (x 0) hR.ne' _ _ hq).deriv
      have hy : dySpatial (fun w ↦ (S_vortex.energy w + S_vortex.pressure G w) * S_vortex.v w) x =
          ρV x * ((x 1 / R) * ((C + (1 / 2) * (x 1 ^ 2 + x 0 ^ 2)) * x 0) + x 1 * x 0) := by
        have h : (fun s : ℝ ↦ (S_vortex.energy !₂[x 0, s] +
              S_vortex.pressure G !₂[x 0, s]) * S_vortex.v !₂[x 0, s]) =
            fun s : ℝ ↦ Real.exp ((s ^ 2 + x 0 ^ 2) / (2 * R)) *
              ((C + (1 / 2) * (s ^ 2 + x 0 ^ 2)) * x 0) := by
          ext s
          simp only [SteadyCompressibleNSState.pressure_def, S_vortex, ρV, eosTotalEnergy_def,
            eosPressure_def, R, C, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hγ1]; ring_nf
        rw [dySpatial_def, h]
        have hq : HasDerivAt (fun s : ℝ ↦ (C + (1 / 2) * (s ^ 2 + x 0 ^ 2)) * x 0)
            (x 1 * x 0) (x 1) := by
          have h0 := ((hasDerivAt_pow 2 (x 1)).add_const (x 0 ^ 2)).const_mul (1 / 2)
          exact ((h0.const_add C).mul_const (x 0)).congr_deriv (by ring)
        simpa [add_comm] using (deriv_exp_quad_mul R (x 0 ^ 2) (x 1) hR.ne' _ _ hq).deriv
      rw [hx, hy,
        dxSpatial_eq_const (fun w ↦ S_vortex.u w * S_vortex.tauXX G w +
          S_vortex.v w * S_vortex.tauXY G w + S_vortex.conductivity G w * dxSpatial S_vortex.T w) 0
          (fun w ↦ by
            rw [htxxV w, htxyV w, show dxSpatial S_vortex.T w =
              0 from dxSpatial_const 1 w]; ring) x,
        dySpatial_eq_const (fun w ↦ S_vortex.u w * S_vortex.tauXY G w +
          S_vortex.v w * S_vortex.tauYY G w + S_vortex.conductivity G w * dySpatial S_vortex.T w) 0
          (fun w ↦ by
            rw [htxyV w, htyyV w, show dySpatial S_vortex.T w =
              0 from dySpatial_const 1 w]; ring) x,
        add_zero, mul_zero]
      ring
  have hvortex_u : SolvesCompressibleNS G S_vortex.toSpaceTime Set.univ := by
    simpa only [Set.univ_prod_univ] using hvortex.toUnsteady
  have hmu1 : sutherlandViscosity G 1 = 1 :=
    sutherlandViscosity_one (by norm_num [G])
  have htxxS : ∀ x, S_shear.tauXX G x = 0 :=
    parallelShear_tauXX_zero G (fun _ ↦ 1) (fun y ↦ y) (fun _ ↦ 1)
      (fun y ↦ eosTotalEnergy G 1 y 0 1)
  have htyyS : ∀ x, S_shear.tauYY G x = 0 :=
    parallelShear_tauYY_zero G (fun _ ↦ 1) (fun y ↦ y) (fun _ ↦ 1)
      (fun y ↦ eosTotalEnergy G 1 y 0 1)
  have htxyS : ∀ x, S_shear.tauXY G x = 1 := fun x ↦ by
    rw [parallelShear_tauXY_eq, hmu1, deriv_id'', mul_one]
  refine ⟨G, S_free, S_vortex, S_shear, x₀, x₁, hG, ?_, ?_, hfree, hfree_u, hvortex, hvortex_u,
    ?_, fun _ ↦ rfl, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_,
    linearShear_not_solvesSteadyCompressibleNS hG (fun _ ↦ 1) (fun y ↦ y) (fun _ ↦ 1)
      (fun y ↦ eosTotalEnergy G 1 y 0 1) rfl⟩
  · intro heq
    have hu := congrArg (fun S : SteadyCompressibleNSState ↦ S.u x₁) heq
    simp [S_free, S_vortex, uniformFreestreamState_def, x₁] at hu
    norm_num at hu
  · simp [S_vortex, x₀, x₁]
  · simp [S_shear, parallelShearState_def, x₀, x₁]
  · refine ⟨differentiableAt_const _, differentiableAt_yOnly differentiableAt_id,
      differentiableAt_const _, differentiableAt_const _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change DifferentiableAt ℝ
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          gasConstant G * 1 * 1 / (G.gamma - 1) + 1 / 2 * 1 * (w 1 ^ 2 + 0 ^ 2)) x
      have hterm : (fun w : EuclideanSpace ℝ (Fin 2) ↦
            gasConstant G * 1 * 1 / (G.gamma - 1) + 1 / 2 * 1 * (w 1 ^ 2 + 0 ^ 2)) =
          fun w : EuclideanSpace ℝ (Fin 2) ↦
            gasConstant G * 1 * 1 / (G.gamma - 1) + (1 / 2 : ℝ) * w 1 ^ 2 := by
        ext w; ring
      rw [hterm]
      exact (differentiableAt_const _).add
        ((differentiableAt_const (1 / 2 : ℝ)).mul
          ((differentiableAt_yOnly differentiableAt_id).pow 2))
    · change DifferentiableAt ℝ (dxSpatial (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)) x
      rw [funext (dxSpatial_of_yOnly (fun y : ℝ ↦ y))]; exact differentiableAt_const 0
    · change DifferentiableAt ℝ (dySpatial (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)) x
      rw [funext (dySpatial_of_yOnly (fun y : ℝ ↦ y))]
      simp [deriv_id'', differentiableAt_const]
    · change DifferentiableAt ℝ (dxSpatial (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))) x
      rw [funext (dxSpatial_const (0 : ℝ))]; exact differentiableAt_const 0
    · change DifferentiableAt ℝ (dySpatial (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))) x
      rw [funext (dySpatial_const (0 : ℝ))]; exact differentiableAt_const 0
    · change DifferentiableAt ℝ (dxSpatial (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))) x
      rw [funext (dxSpatial_const (1 : ℝ))]; exact differentiableAt_const 0
    · change DifferentiableAt ℝ (dySpatial (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))) x
      rw [funext (dySpatial_const (1 : ℝ))]; exact differentiableAt_const 0
  · rw [dxSpatial_comp_coord1 (fun w ↦ S_shear.rho w * S_shear.u w) (fun s : ℝ ↦ 1 * s)
        (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ S_shear.rho w * S_shear.v w) 0 (fun _ ↦ mul_zero 1) x, add_zero]
  · rw [dxSpatial_comp_coord1 (fun w ↦ S_shear.rho w * S_shear.u w ^ 2 + S_shear.pressure G w)
        (fun s : ℝ ↦ 1 * s ^ 2 + eosPressure G 1 1) (fun _ ↦ rfl) x,
      dySpatial_eq_const (fun w ↦ S_shear.rho w * S_shear.u w * S_shear.v w) 0
        (fun w ↦ mul_zero _) x,
      dxSpatial_eq_const (S_shear.tauXX G) 0 htxxS x,
      dySpatial_eq_const (S_shear.tauXY G) 1 htxyS x, add_zero, mul_zero]
  · rw [dxSpatial_eq_const (fun w ↦ S_shear.rho w * S_shear.u w * S_shear.v w) 0
        (fun w ↦ mul_zero _) x,
      dySpatial_eq_const (fun w ↦ S_shear.rho w * S_shear.v w ^ 2 + S_shear.pressure G w)
        (eosPressure G 1 1) (fun _ ↦ by
          change (1 : ℝ) * (0 : ℝ) ^ 2 + eosPressure G 1 1 = _; ring) x,
      dxSpatial_eq_const (S_shear.tauXY G) 1 htxyS x,
      dySpatial_eq_const (S_shear.tauYY G) 0 htyyS x, add_zero, mul_zero]
  · rw [htxyS x₀]; norm_num
  · rw [htxxS x₀, htyyS x₀, htxyS x₀,
      show dySpatial S_shear.u x₀ = 1 from congrFun deriv_id'' (x₀ 1),
      show dxSpatial S_shear.v x₀ = 0 from dxSpatial_const 0 x₀]
    norm_num

end CompressibleNSPDE

end CompressibleNavierStokes
