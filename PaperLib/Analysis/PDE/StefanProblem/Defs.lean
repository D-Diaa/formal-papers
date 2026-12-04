module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Thermophysical Materials, Piecewise-Continuous Fluxes, and Classical Stefan Solutions

Foundational objects and explicit benchmark solutions for the one-dimensional classical one-phase
and two-phase Stefan free-boundary problems:
1. One-phase (`StefanProblem.OnePhaseMaterial`) and two-phase (`StefanProblem.TwoPhaseMaterial`)
   thermophysical material tuples with strict parameter positivity, derived thermal diffusivity and
   Stefan interface coefficients, and normalized unit material witnesses.
2. Bounded piecewise-continuous boundary heat fluxes
   (`StefanProblem.IsBoundedPiecewiseContinuousFlux`) with locally finite jump sets in `(0, ∞)`,
   interval integrability, continuity, and Fundamental Theorem of Calculus differentiation of
   `t ↦ ∫ τ in 0..t, q τ`, plus positive step-flux and negative unbounded-flux witnesses.
3. Moving liquid and solid space-time domains and classical PDE-ODE solution predicates for the 1D
   one-phase (`StefanProblem.IsOnePhaseClassicalSol`) and 1D two-phase
   (`StefanProblem.IsTwoPhaseClassicalSol`) Stefan problems, depending only on values on `[0, ∞)`
   and the respective closed phase domains.
4. Explicit global classical solutions: one-phase isothermal stationary equilibria, two-phase
   balanced-flux linear stationary equilibria, and strictly super-melting advancing exponential
   traveling waves.

## Main declarations

`StefanProblem.OnePhaseMaterial`, `StefanProblem.unitOnePhaseMaterial`,
`StefanProblem.OnePhaseMaterial.thermalDiffusivity`, `StefanProblem.OnePhaseMaterial.stefanCoeff`,
`StefanProblem.TwoPhaseMaterial`, `StefanProblem.unitTwoPhaseMaterial`,
`StefanProblem.TwoPhaseMaterial.liquidStefanCoeff`,
`StefanProblem.TwoPhaseMaterial.solidStefanCoeff`,
`StefanProblem.IsBoundedPiecewiseContinuousFlux`,
`StefanProblem.IsBoundedPiecewiseContinuousFlux.of_continuousOn_bounded`,
`StefanProblem.IsBoundedPiecewiseContinuousFlux.const`,
`StefanProblem.IsBoundedPiecewiseContinuousFlux.continuousAt_compl`,
`StefanProblem.IsBoundedPiecewiseContinuousFlux.intervalIntegrable`,
`StefanProblem.IsBoundedPiecewiseContinuousFlux.continuousOn_integral`,
`StefanProblem.IsBoundedPiecewiseContinuousFlux.hasDerivAt_integral`,
`StefanProblem.IsBoundedPiecewiseContinuousFlux.hasDerivWithinAt_integral_zero`,
`StefanProblem.isBoundedPiecewiseContinuousFlux_stepWitness`,
`StefanProblem.not_isBoundedPiecewiseContinuousFlux_id`, `StefanProblem.closedLiquidDomain`,
`StefanProblem.openLiquidDomain`, `StefanProblem.closedSolidDomain`,
`StefanProblem.openSolidDomain`, `StefanProblem.IsOnePhaseClassicalSol`,
`StefanProblem.IsOnePhaseClassicalSol.derivWithin_eq_deriv_interior`,
`StefanProblem.IsTwoPhaseClassicalSol`, `StefanProblem.isOnePhaseClassicalSol_stationary`,
`StefanProblem.isTwoPhaseClassicalSol_stationaryLinear`,
`StefanProblem.onePhaseTravelingWaveInterface`, `StefanProblem.onePhaseTravelingWaveTemp`,
`StefanProblem.onePhaseTravelingWaveFlux`,
`StefanProblem.meltingTemp_lt_onePhaseTravelingWaveTemp`,
`StefanProblem.isOnePhaseClassicalSol_travelingWave`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace StefanProblem

/-! ### 1. Thermophysical Materials -/

section Materials

/-- Thermophysical parameters `(k, ρ, C_p, ΔH*, T_m)` of a one-phase heat-conducting phase-change
material with strictly positive conductivity, density, specific heat capacity, and latent heat of
fusion. -/
@[ext]
structure OnePhaseMaterial where
  /-- Thermal conductivity `k`. -/
  conductivity : ℝ
  /-- Mass density `ρ`. -/
  density : ℝ
  /-- Specific heat capacity `C_p`. -/
  specificHeat : ℝ
  /-- Latent heat of fusion `ΔH*`. -/
  latentHeat : ℝ
  /-- Phase-change melting temperature `T_m`. -/
  meltingTemp : ℝ
  /-- Strict positivity of thermal conductivity `0 < k`. -/
  conductivity_pos : 0 < conductivity
  /-- Strict positivity of mass density `0 < ρ`. -/
  density_pos : 0 < density
  /-- Strict positivity of specific heat capacity `0 < C_p`. -/
  specificHeat_pos : 0 < specificHeat
  /-- Strict positivity of latent heat of fusion `0 < ΔH*`. -/
  latentHeat_pos : 0 < latentHeat

/-- Normalized unit one-phase thermophysical material (`k = ρ = C_p = ΔH* = 1`) at melting
temperature `Tm`. -/
def unitOnePhaseMaterial (Tm : ℝ) : OnePhaseMaterial :=
  ⟨1, 1, 1, 1, Tm, one_pos, one_pos, one_pos, one_pos⟩

@[simp, grind =] theorem unitOnePhaseMaterial_conductivity (Tm : ℝ) :
    (unitOnePhaseMaterial Tm).conductivity = 1 := rfl

@[simp, grind =] theorem unitOnePhaseMaterial_density (Tm : ℝ) :
    (unitOnePhaseMaterial Tm).density = 1 := rfl

@[simp, grind =] theorem unitOnePhaseMaterial_specificHeat (Tm : ℝ) :
    (unitOnePhaseMaterial Tm).specificHeat = 1 := rfl

@[simp, grind =] theorem unitOnePhaseMaterial_latentHeat (Tm : ℝ) :
    (unitOnePhaseMaterial Tm).latentHeat = 1 := rfl

@[simp, grind =] theorem unitOnePhaseMaterial_meltingTemp (Tm : ℝ) :
    (unitOnePhaseMaterial Tm).meltingTemp = Tm := rfl

/-- Default `OnePhaseMaterial` witness with unit coefficients and zero melting temperature. -/
instance instInhabitedOnePhaseMaterial : Inhabited OnePhaseMaterial := ⟨unitOnePhaseMaterial 0⟩

/-- `OnePhaseMaterial` has distinct inhabitants (for example with melting temperatures `0` and
`1`). -/
instance instNontrivialOnePhaseMaterial : Nontrivial OnePhaseMaterial :=
  ⟨⟨unitOnePhaseMaterial 0, unitOnePhaseMaterial 1, fun h ↦
    zero_ne_one (congrArg OnePhaseMaterial.meltingTemp h)⟩⟩

namespace OnePhaseMaterial

/-- Nonzero thermal conductivity `k ≠ 0` of a one-phase material. -/
theorem conductivity_ne_zero (M : OnePhaseMaterial) : M.conductivity ≠ 0 := M.conductivity_pos.ne'

/-- Nonzero mass density `ρ ≠ 0` of a one-phase material. -/
theorem density_ne_zero (M : OnePhaseMaterial) : M.density ≠ 0 := M.density_pos.ne'

/-- Nonzero specific heat capacity `C_p ≠ 0` of a one-phase material. -/
theorem specificHeat_ne_zero (M : OnePhaseMaterial) : M.specificHeat ≠ 0 := M.specificHeat_pos.ne'

/-- Nonzero latent heat of fusion `ΔH* ≠ 0` of a one-phase material. -/
theorem latentHeat_ne_zero (M : OnePhaseMaterial) : M.latentHeat ≠ 0 := M.latentHeat_pos.ne'

/-- Thermal diffusivity `α = k / (ρ * C_p)` of a one-phase thermophysical material. -/
noncomputable def thermalDiffusivity (M : OnePhaseMaterial) : ℝ :=
  M.conductivity / (M.density * M.specificHeat)

theorem thermalDiffusivity_def (M : OnePhaseMaterial) :
    M.thermalDiffusivity = M.conductivity / (M.density * M.specificHeat) := rfl

/-- Strict positivity `0 < α` of the thermal diffusivity of a one-phase material. -/
theorem thermalDiffusivity_pos (M : OnePhaseMaterial) : 0 < M.thermalDiffusivity :=
  div_pos M.conductivity_pos (mul_pos M.density_pos M.specificHeat_pos)

/-- Nonvanishing `α ≠ 0` of the thermal diffusivity of a one-phase material. -/
theorem thermalDiffusivity_ne_zero (M : OnePhaseMaterial) : M.thermalDiffusivity ≠ 0 :=
  M.thermalDiffusivity_pos.ne'

/-- Volumetric heat capacity identity `k / α = ρ * C_p`. -/
theorem conductivity_div_thermalDiffusivity (M : OnePhaseMaterial) :
    M.conductivity / M.thermalDiffusivity = M.density * M.specificHeat := by
  have hk := M.conductivity_ne_zero; have hρ := M.density_ne_zero; have hc := M.specificHeat_ne_zero
  rw [thermalDiffusivity_def]; field_simp

/-- Strict positivity `0 < k / α` of the volumetric heat capacity `k / α = ρ * C_p`. -/
theorem conductivity_div_thermalDiffusivity_pos (M : OnePhaseMaterial) :
    0 < M.conductivity / M.thermalDiffusivity :=
  div_pos M.conductivity_pos M.thermalDiffusivity_pos

/-- Stefan interface coefficient `β = k / (ρ * ΔH*)` of a one-phase thermophysical material. -/
noncomputable def stefanCoeff (M : OnePhaseMaterial) : ℝ :=
  M.conductivity / (M.density * M.latentHeat)

theorem stefanCoeff_def (M : OnePhaseMaterial) :
    M.stefanCoeff = M.conductivity / (M.density * M.latentHeat) := rfl

/-- Strict positivity `0 < β` of the Stefan interface coefficient of a one-phase material. -/
theorem stefanCoeff_pos (M : OnePhaseMaterial) : 0 < M.stefanCoeff :=
  div_pos M.conductivity_pos (mul_pos M.density_pos M.latentHeat_pos)

/-- Nonvanishing `β ≠ 0` of the Stefan interface coefficient of a one-phase material. -/
theorem stefanCoeff_ne_zero (M : OnePhaseMaterial) : M.stefanCoeff ≠ 0 := M.stefanCoeff_pos.ne'

/-- Volumetric latent heat identity `k / β = ρ * ΔH*`. -/
theorem conductivity_div_stefanCoeff (M : OnePhaseMaterial) :
    M.conductivity / M.stefanCoeff = M.density * M.latentHeat := by
  have hk := M.conductivity_ne_zero; have hρ := M.density_ne_zero; have hl := M.latentHeat_ne_zero
  rw [stefanCoeff_def]; field_simp

/-- Strict positivity `0 < k / β` of the volumetric latent heat `k / β = ρ * ΔH*`. -/
theorem conductivity_div_stefanCoeff_pos (M : OnePhaseMaterial) :
    0 < M.conductivity / M.stefanCoeff :=
  div_pos M.conductivity_pos M.stefanCoeff_pos

/-- Ratio identity `β / α = C_p / ΔH*` between Stefan coefficient and thermal diffusivity. -/
theorem stefanCoeff_div_thermalDiffusivity (M : OnePhaseMaterial) :
    M.stefanCoeff / M.thermalDiffusivity = M.specificHeat / M.latentHeat := by
  have hk := M.conductivity_ne_zero; have hρ := M.density_ne_zero
  have hc := M.specificHeat_ne_zero; have hl := M.latentHeat_ne_zero
  rw [stefanCoeff_def, thermalDiffusivity_def]; field_simp

/-- Strict positivity `0 < β / α` of the ratio `β / α = C_p / ΔH*`. -/
theorem stefanCoeff_div_thermalDiffusivity_pos (M : OnePhaseMaterial) :
    0 < M.stefanCoeff / M.thermalDiffusivity :=
  div_pos M.stefanCoeff_pos M.thermalDiffusivity_pos

end OnePhaseMaterial

@[simp, grind =] theorem thermalDiffusivity_unitOnePhaseMaterial (Tm : ℝ) :
    (unitOnePhaseMaterial Tm).thermalDiffusivity = 1 := by
  simp [OnePhaseMaterial.thermalDiffusivity_def]

@[simp, grind =] theorem stefanCoeff_unitOnePhaseMaterial (Tm : ℝ) :
    (unitOnePhaseMaterial Tm).stefanCoeff = 1 := by
  simp [OnePhaseMaterial.stefanCoeff_def]

/-- Thermophysical parameters `(k_l, α_l, k_s, α_s, γ, L, T_m)` of a two-phase phase-change slab on
`[0, L]` with strictly positive liquid and solid conductivities and diffusivities, volumetric
latent heat, and domain length. -/
@[ext]
structure TwoPhaseMaterial where
  /-- Liquid-phase thermal conductivity `k_l`. -/
  liquidConductivity : ℝ
  /-- Liquid-phase thermal diffusivity `α_l`. -/
  liquidDiffusivity : ℝ
  /-- Solid-phase thermal conductivity `k_s`. -/
  solidConductivity : ℝ
  /-- Solid-phase thermal diffusivity `α_s`. -/
  solidDiffusivity : ℝ
  /-- Volumetric latent heat `γ`. -/
  latentHeatVol : ℝ
  /-- Spatial slab length `L`. -/
  domainLength : ℝ
  /-- Phase-change melting temperature `T_m`. -/
  meltingTemp : ℝ
  /-- Strict positivity of liquid thermal conductivity `0 < k_l`. -/
  liquidConductivity_pos : 0 < liquidConductivity
  /-- Strict positivity of liquid thermal diffusivity `0 < α_l`. -/
  liquidDiffusivity_pos : 0 < liquidDiffusivity
  /-- Strict positivity of solid thermal conductivity `0 < k_s`. -/
  solidConductivity_pos : 0 < solidConductivity
  /-- Strict positivity of solid thermal diffusivity `0 < α_s`. -/
  solidDiffusivity_pos : 0 < solidDiffusivity
  /-- Strict positivity of volumetric latent heat `0 < γ`. -/
  latentHeatVol_pos : 0 < latentHeatVol
  /-- Strict positivity of slab length `0 < L`. -/
  domainLength_pos : 0 < domainLength

/-- Normalized unit two-phase thermophysical material (`k_l = α_l = k_s = α_s = γ = 1`) on `[0, L]`
with `0 < L` at melting temperature `Tm`. -/
def unitTwoPhaseMaterial (L : ℝ) (hL : 0 < L) (Tm : ℝ) : TwoPhaseMaterial :=
  ⟨1, 1, 1, 1, 1, L, Tm, one_pos, one_pos, one_pos, one_pos, one_pos, hL⟩

@[simp, grind =] theorem unitTwoPhaseMaterial_liquidConductivity (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).liquidConductivity = 1 := rfl

@[simp, grind =] theorem unitTwoPhaseMaterial_liquidDiffusivity (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).liquidDiffusivity = 1 := rfl

@[simp, grind =] theorem unitTwoPhaseMaterial_solidConductivity (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).solidConductivity = 1 := rfl

@[simp, grind =] theorem unitTwoPhaseMaterial_solidDiffusivity (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).solidDiffusivity = 1 := rfl

@[simp, grind =] theorem unitTwoPhaseMaterial_latentHeatVol (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).latentHeatVol = 1 := rfl

@[simp, grind =] theorem unitTwoPhaseMaterial_domainLength (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).domainLength = L := rfl

@[simp, grind =] theorem unitTwoPhaseMaterial_meltingTemp (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).meltingTemp = Tm := rfl

/-- Default `TwoPhaseMaterial` witness on `[0, 1]` with unit coefficients and zero melting
temperature. -/
instance instInhabitedTwoPhaseMaterial : Inhabited TwoPhaseMaterial :=
  ⟨unitTwoPhaseMaterial 1 one_pos 0⟩

/-- `TwoPhaseMaterial` has distinct inhabitants (for example at melting temperatures `0` and
`1`). -/
instance instNontrivialTwoPhaseMaterial : Nontrivial TwoPhaseMaterial :=
  ⟨⟨unitTwoPhaseMaterial 1 one_pos 0, unitTwoPhaseMaterial 1 one_pos 1, fun h ↦
    zero_ne_one (congrArg TwoPhaseMaterial.meltingTemp h)⟩⟩

namespace TwoPhaseMaterial

/-- Nonzero liquid thermal conductivity `k_l ≠ 0`. -/
theorem liquidConductivity_ne_zero (M : TwoPhaseMaterial) : M.liquidConductivity ≠ 0 :=
  M.liquidConductivity_pos.ne'

/-- Nonzero liquid thermal diffusivity `α_l ≠ 0`. -/
theorem liquidDiffusivity_ne_zero (M : TwoPhaseMaterial) : M.liquidDiffusivity ≠ 0 :=
  M.liquidDiffusivity_pos.ne'

/-- Nonzero solid thermal conductivity `k_s ≠ 0`. -/
theorem solidConductivity_ne_zero (M : TwoPhaseMaterial) : M.solidConductivity ≠ 0 :=
  M.solidConductivity_pos.ne'

/-- Nonzero solid thermal diffusivity `α_s ≠ 0`. -/
theorem solidDiffusivity_ne_zero (M : TwoPhaseMaterial) : M.solidDiffusivity ≠ 0 :=
  M.solidDiffusivity_pos.ne'

/-- Nonzero volumetric latent heat `γ ≠ 0`. -/
theorem latentHeatVol_ne_zero (M : TwoPhaseMaterial) : M.latentHeatVol ≠ 0 :=
  M.latentHeatVol_pos.ne'

/-- Nonzero domain length `L ≠ 0`. -/
theorem domainLength_ne_zero (M : TwoPhaseMaterial) : M.domainLength ≠ 0 := M.domainLength_pos.ne'

/-- Liquid-phase Stefan interface coefficient `k_l / γ` of a two-phase material. -/
noncomputable def liquidStefanCoeff (M : TwoPhaseMaterial) : ℝ :=
  M.liquidConductivity / M.latentHeatVol

theorem liquidStefanCoeff_def (M : TwoPhaseMaterial) :
    M.liquidStefanCoeff = M.liquidConductivity / M.latentHeatVol := rfl

/-- Strict positivity `0 < k_l / γ` of the liquid Stefan coefficient. -/
theorem liquidStefanCoeff_pos (M : TwoPhaseMaterial) : 0 < M.liquidStefanCoeff :=
  div_pos M.liquidConductivity_pos M.latentHeatVol_pos

/-- Nonvanishing `k_l / γ ≠ 0` of the liquid Stefan coefficient. -/
theorem liquidStefanCoeff_ne_zero (M : TwoPhaseMaterial) : M.liquidStefanCoeff ≠ 0 :=
  M.liquidStefanCoeff_pos.ne'

/-- Solid-phase Stefan interface coefficient `k_s / γ` of a two-phase material. -/
noncomputable def solidStefanCoeff (M : TwoPhaseMaterial) : ℝ :=
  M.solidConductivity / M.latentHeatVol

theorem solidStefanCoeff_def (M : TwoPhaseMaterial) :
    M.solidStefanCoeff = M.solidConductivity / M.latentHeatVol := rfl

/-- Strict positivity `0 < k_s / γ` of the solid Stefan coefficient. -/
theorem solidStefanCoeff_pos (M : TwoPhaseMaterial) : 0 < M.solidStefanCoeff :=
  div_pos M.solidConductivity_pos M.latentHeatVol_pos

/-- Nonvanishing `k_s / γ ≠ 0` of the solid Stefan coefficient. -/
theorem solidStefanCoeff_ne_zero (M : TwoPhaseMaterial) : M.solidStefanCoeff ≠ 0 :=
  M.solidStefanCoeff_pos.ne'

end TwoPhaseMaterial

@[simp, grind =] theorem liquidStefanCoeff_unitTwoPhaseMaterial (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).liquidStefanCoeff = 1 := by
  simp [TwoPhaseMaterial.liquidStefanCoeff_def]

@[simp, grind =] theorem solidStefanCoeff_unitTwoPhaseMaterial (L : ℝ) (hL : 0 < L) (Tm : ℝ) :
    (unitTwoPhaseMaterial L hL Tm).solidStefanCoeff = 1 := by
  simp [TwoPhaseMaterial.solidStefanCoeff_def]

end Materials

/-! ### 2. Bounded Piecewise-Continuous Boundary Flux -/

section PiecewiseFlux

/-- A boundary heat flux `q : ℝ → ℝ` on `[0, ∞)` is bounded and piecewise continuous with jump set
`J ⊆ (0, ∞)` if `q` is uniformly bounded on `[0, ∞)`, `J ∩ (0, T]` is finite for every `T > 0`, `q`
is continuous within `[0, ∞)` at every point of `[0, ∞) \ J` (in particular right-continuous at
`0`), and `q` admits finite left-hand and right-hand limits at every jump point `t₀ ∈ J`. -/
structure IsBoundedPiecewiseContinuousFlux (q : ℝ → ℝ) (J : Set ℝ) : Prop where
  /-- Every jump time lies strictly inside `(0, ∞)`. -/
  jump_subset : J ⊆ Ioi 0
  /-- Uniform bound `|q t| ≤ qBar` for all `t ≥ 0` with `qBar ≥ 0`. -/
  exists_bound : ∃ qBar ≥ 0, ∀ t ≥ 0, |q t| ≤ qBar
  /-- Every bounded horizon `(0, T]` (`T > 0`) contains only finitely many jump points. -/
  jump_locally_finite : ∀ T > 0, (J ∩ Ioc 0 T).Finite
  /-- Continuity within `[0, ∞)` outside `J`, including right-continuity at `t = 0`. -/
  continuousWithinAt_compl : ∀ t ∈ Ici 0 \ J, ContinuousWithinAt q (Ici 0) t
  /-- Existence of finite left-hand limits at every jump point `t₀ ∈ J`. -/
  exists_left_limit : ∀ t₀ ∈ J, ∃ l : ℝ, Tendsto q (𝓝[<] t₀) (𝓝 l)
  /-- Existence of finite right-hand limits at every jump point `t₀ ∈ J`. -/
  exists_right_limit : ∀ t₀ ∈ J, ∃ r : ℝ, Tendsto q (𝓝[>] t₀) (𝓝 r)

namespace IsBoundedPiecewiseContinuousFlux

/-- Zero is never a jump point of a bounded piecewise-continuous boundary flux. -/
theorem zero_notMem {q : ℝ → ℝ} {J : Set ℝ} (hq : IsBoundedPiecewiseContinuousFlux q J) :
    (0 : ℝ) ∉ J := fun h0 ↦ lt_irrefl (0 : ℝ) (hq.jump_subset h0)

/-- Right-continuity of `q` within `[0, ∞)` at `t = 0`. -/
theorem continuousWithinAt_zero {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) : ContinuousWithinAt q (Ici 0) 0 :=
  hq.continuousWithinAt_compl 0 ⟨(le_rfl : (0 : ℝ) ∈ Ici 0), hq.zero_notMem⟩

/-- Every continuous, uniformly bounded function on `[0, ∞)` is a bounded piecewise-continuous
boundary flux with empty jump set `∅`. -/
theorem of_continuousOn_bounded {q : ℝ → ℝ} (hcont : ContinuousOn q (Ici 0))
    (hbdd : ∃ qBar ≥ 0, ∀ t ≥ 0, |q t| ≤ qBar) : IsBoundedPiecewiseContinuousFlux q ∅ :=
  ⟨empty_subset _, hbdd, fun _ _ ↦ by simp, fun t ht ↦ hcont t ht.1,
    fun _ ht ↦ False.elim ht, fun _ ht ↦ False.elim ht⟩

/-- Every constant function on `ℝ` is a bounded piecewise-continuous boundary flux with empty jump
set `∅`. -/
theorem const (c : ℝ) : IsBoundedPiecewiseContinuousFlux (fun _ ↦ c) ∅ :=
  of_continuousOn_bounded continuousOn_const ⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩

/-- At every strictly positive non-jump time `t ∈ (0, ∞) \ J`, `q` is two-sided continuous. -/
theorem continuousAt_compl {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) {t : ℝ} (ht : t ∈ Ioi 0 \ J) : ContinuousAt q t :=
  (hq.continuousWithinAt_compl t ⟨ht.1.le, ht.2⟩).continuousAt (Ici_mem_nhds ht.1)

/-- The jump set `J` of a bounded piecewise-continuous boundary flux is countable. -/
theorem jump_countable {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) : J.Countable := by
  have hsub : J ⊆ ⋃ n : ℕ, J ∩ Ioc 0 ((n : ℝ) + 1) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨n, ht, hq.jump_subset ht, by linarith⟩
  exact (Set.countable_iUnion fun n : ℕ ↦
    (hq.jump_locally_finite ((n : ℝ) + 1)
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)).countable).mono hsub

/-- Because `J ∩ (0, T]` is finite for every `T > 0`, the jump-free positive ray `(0, ∞) \ J` is
open in `ℝ`. -/
theorem isOpen_Ioi_sdiff {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) : IsOpen (Ioi 0 \ J) := by
  rw [isOpen_iff_mem_nhds]; intro t ht
  have hopen : IsOpen (Ioo 0 (t + 1) \ (J ∩ Ioc 0 (t + 1))) :=
    isOpen_Ioo.sdiff (hq.jump_locally_finite (t + 1) (add_pos ht.1 one_pos)).isClosed
  have hmem : t ∈ Ioo 0 (t + 1) \ (J ∩ Ioc 0 (t + 1)) := ⟨⟨ht.1, lt_add_one t⟩, fun h ↦ ht.2 h.1⟩
  exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun s hs ↦
    ⟨hs.1.1, fun hsJ ↦ hs.2 ⟨hsJ, hs.1.1, hs.1.2.le⟩⟩

private theorem stronglyMeasurable_posExt {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) :
    StronglyMeasurable (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else q t) := by
  set qPos : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else q t
  refine StronglyMeasurable.of_countable_not_continuousAt (hq.jump_countable.insert 0 |>.mono ?_)
  intro t ht; by_contra hnot
  rcases not_or.mp (mem_insert_iff.not.mp hnot) with ⟨ht0, htJ⟩
  apply ht
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · have heq : qPos =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h
    exact continuousAt_const.congr heq.symm
  · have heq : qPos =ᶠ[𝓝 t] q := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)
    exact (hq.continuousAt_compl ⟨hgt, htJ⟩).congr heq.symm

private theorem aestronglyMeasurable_Ioi {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) :
    AEStronglyMeasurable q (volume.restrict (Ioi (0 : ℝ))) := by
  refine hq.stronglyMeasurable_posExt.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun t (ht : 0 < t) ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

private theorem integrableOn_Ioc_of_nonneg {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn q (Ioc a b) volume := by
  obtain ⟨qBar, _, hbound⟩ := hq.exists_bound
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := qBar))
    (hq.aestronglyMeasurable_Ioi.mono_set fun t ht ↦ lt_of_le_of_lt ha ht.1) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun t ht ↦ (Real.norm_eq_abs _).trans_le (hbound t (ha.trans ht.1.le))

/-- Every bounded piecewise-continuous boundary flux is interval integrable across `[a, b]` for all
`0 ≤ a` and `0 ≤ b`. -/
theorem intervalIntegrable {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable q volume a b :=
  ⟨hq.integrableOn_Ioc_of_nonneg ha, hq.integrableOn_Ioc_of_nonneg hb⟩

/-- Continuity of the cumulative flux integral `t ↦ ∫ τ in 0..t, q τ` on `[0, ∞)`. -/
theorem continuousOn_integral {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, q τ) (Ici 0) := by
  obtain ⟨qBar, hq0, hbound⟩ := hq.exists_bound
  set K : NNReal := ⟨qBar, hq0⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := K) fun x hx y hy ↦ ?_).continuousOn
  have hsub : (∫ τ in (0 : ℝ)..x, q τ) - ∫ τ in (0 : ℝ)..y, q τ = ∫ τ in y..x, q τ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable le_rfl hy) (hq.intervalIntegrable hy hx)]; ring
  have hK : (K : ℝ) = qBar := rfl
  rw [Real.dist_eq, hsub, Real.dist_eq, hK]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := qBar)
    fun t ht ↦ (Real.norm_eq_abs _).trans_le
      (hbound t (le_trans (le_min hy hx) (uIoc_subset_uIcc ht).1))
  rwa [Real.norm_eq_abs] at hle

/-- At every strictly positive non-jump time `t ∈ (0, ∞) \ J`, the cumulative flux integral
`s ↦ ∫ τ in 0..s, q τ` has two-sided derivative `q t`. -/
theorem hasDerivAt_integral {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) {t : ℝ} (ht : t ∈ Ioi 0 \ J) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, q τ) (q t) t :=
  intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable le_rfl ht.1.le)
    ⟨Ioi 0, Ioi_mem_nhds ht.1, hq.aestronglyMeasurable_Ioi⟩ (hq.continuousAt_compl ht)

/-- Right-hand derivative of the cumulative flux integral `s ↦ ∫ τ in 0..s, q τ` within `[0, ∞)` at
`t = 0` equals `q 0`. -/
theorem hasDerivWithinAt_integral_zero {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) :
    HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, q τ) (q 0) (Ici 0) 0 :=
  intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0)
    (hq.intervalIntegrable le_rfl le_rfl)
    ⟨Ioi 0, self_mem_nhdsWithin, hq.aestronglyMeasurable_Ioi⟩
    (hq.continuousWithinAt_zero.mono Ioi_subset_Ici_self)

end IsBoundedPiecewiseContinuousFlux

/-- Explicit positive step-function witness `t ↦ if t < 1 then 1 else 2` for
`IsBoundedPiecewiseContinuousFlux` with single jump at `J = {1}`. -/
theorem isBoundedPiecewiseContinuousFlux_stepWitness :
    IsBoundedPiecewiseContinuousFlux (fun t ↦ if t < 1 then (1 : ℝ) else 2) {1} where
  jump_subset _ ht := (mem_singleton_iff.mp ht).symm ▸ one_pos
  exists_bound := ⟨2, by positivity, fun _ _ ↦ by split_ifs <;> norm_num⟩
  jump_locally_finite _ _ := (finite_singleton (1 : ℝ)).inter_of_left _
  continuousWithinAt_compl t ht := by
    rcases lt_or_gt_of_ne (mem_singleton_iff.not.mp ht.2) with hlt | hgt
    · have heq : (fun s ↦ if s < 1 then (1 : ℝ) else 2) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
      exact (continuousAt_const.congr heq.symm).continuousWithinAt
    · have heq : (fun s ↦ if s < 1 then (1 : ℝ) else 2) =ᶠ[𝓝 t] fun _ ↦ (2 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.le)
      exact (continuousAt_const.congr heq.symm).continuousWithinAt
  exists_left_limit t₀ ht₀ := by
    rw [mem_singleton_iff.mp ht₀]; refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
  exists_right_limit t₀ ht₀ := by
    rw [mem_singleton_iff.mp ht₀]; refine ⟨2, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.le)).symm

/-- Negative witness: the unbounded linear ramp `id : ℝ → ℝ` is not a bounded piecewise-continuous
boundary flux for any candidate jump set `J`. -/
theorem not_isBoundedPiecewiseContinuousFlux_id :
    ∀ J : Set ℝ, ¬ IsBoundedPiecewiseContinuousFlux id J := fun _ h ↦ by
  obtain ⟨qBar, hq0, hbound⟩ := h.exists_bound
  have hle := hbound (qBar + 1) (by linarith)
  rw [id_eq, abs_of_nonneg (by linarith)] at hle; linarith

end PiecewiseFlux

/-! ### 3. Space-Time Domains and Classical Stefan Solutions -/

section ClassicalSolutions

/-- Closed liquid space-time domain `{(x, t) | 0 ≤ t ∧ x ∈ [0, s(t)]}`. -/
def closedLiquidDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.1 ∈ Icc 0 (s p.2)}

theorem closedLiquidDomain_def (s : ℝ → ℝ) :
    closedLiquidDomain s = {p | 0 ≤ p.2 ∧ p.1 ∈ Icc 0 (s p.2)} := rfl

@[simp, grind =] theorem mem_closedLiquidDomain {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ closedLiquidDomain s ↔ 0 ≤ p.2 ∧ p.1 ∈ Icc 0 (s p.2) := Iff.rfl

/-- Open liquid space-time interior `{(x, t) | 0 < t ∧ x ∈ (0, s(t))}`. -/
def openLiquidDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ∈ Ioo 0 (s p.2)}

theorem openLiquidDomain_def (s : ℝ → ℝ) :
    openLiquidDomain s = {p | 0 < p.2 ∧ p.1 ∈ Ioo 0 (s p.2)} := rfl

@[simp, grind =] theorem mem_openLiquidDomain {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ openLiquidDomain s ↔ 0 < p.2 ∧ p.1 ∈ Ioo 0 (s p.2) := Iff.rfl

/-- Inclusion of the open liquid interior in the closed liquid domain. -/
theorem openLiquidDomain_subset_closedLiquidDomain (s : ℝ → ℝ) :
    openLiquidDomain s ⊆ closedLiquidDomain s :=
  fun _ hp ↦ ⟨hp.1.le, Ioo_subset_Icc_self hp.2⟩

/-- Closed solid space-time domain `{(x, t) | 0 ≤ t ∧ x ∈ [s(t), L]}` on `[0, L]`. -/
def closedSolidDomain (L : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.1 ∈ Icc (s p.2) L}

theorem closedSolidDomain_def (L : ℝ) (s : ℝ → ℝ) :
    closedSolidDomain L s = {p | 0 ≤ p.2 ∧ p.1 ∈ Icc (s p.2) L} := rfl

@[simp, grind =] theorem mem_closedSolidDomain {L : ℝ} {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ closedSolidDomain L s ↔ 0 ≤ p.2 ∧ p.1 ∈ Icc (s p.2) L := Iff.rfl

/-- Open solid space-time interior `{(x, t) | 0 < t ∧ x ∈ (s(t), L)}` on `[0, L]`. -/
def openSolidDomain (L : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ∈ Ioo (s p.2) L}

theorem openSolidDomain_def (L : ℝ) (s : ℝ → ℝ) :
    openSolidDomain L s = {p | 0 < p.2 ∧ p.1 ∈ Ioo (s p.2) L} := rfl

@[simp, grind =] theorem mem_openSolidDomain {L : ℝ} {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ openSolidDomain L s ↔ 0 < p.2 ∧ p.1 ∈ Ioo (s p.2) L := Iff.rfl

/-- Inclusion of the open solid interior in the closed solid domain. -/
theorem openSolidDomain_subset_closedSolidDomain (L : ℝ) (s : ℝ → ℝ) :
    openSolidDomain L s ⊆ closedSolidDomain L s :=
  fun _ hp ↦ ⟨hp.1.le, Ioo_subset_Icc_self hp.2⟩

/-- Classical global solution `(T, s)` of the 1D one-phase Stefan problem on `[0, ∞)` for material
`M`, initial interface position `s₀`, initial temperature profile `T₀`, boundary heat flux `q_c`,
and jump set `J`. Every requirement depends only on values of `s` on `[0, ∞)` and values of `T` on
`closedLiquidDomain s`. -/
structure IsOnePhaseClassicalSol (M : OnePhaseMaterial) (s₀ : ℝ) (T₀ q_c : ℝ → ℝ)
    (J : Set ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop where
  /-- Initial interface position `s(0) = s₀`. -/
  interface_init : s 0 = s₀
  /-- Strict positivity of the liquid domain width `0 < s(t)` for all `t ≥ 0`. -/
  interface_pos : ∀ t ≥ 0, 0 < s t
  /-- Global continuity of the interface `s` on `[0, ∞)`. -/
  interface_continuousOn : ContinuousOn s (Ici 0)
  /-- Local Lipschitz regularity of `s` on every compact subinterval `[a, b] ⊆ (0, ∞)`. -/
  interface_locally_lipschitz :
    ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K : NNReal, LipschitzOnWith K s (Icc a b)
  /-- Differentiability of `s` at every non-jump time `t ∈ (0, ∞) \ J`. -/
  interface_differentiable_compl : ∀ t ∈ Ioi 0 \ J, DifferentiableAt ℝ s t
  /-- Continuity of `deriv s` on `(0, ∞) \ J`. -/
  interface_deriv_continuousOn : ContinuousOn (deriv s) (Ioi 0 \ J)
  /-- Joint continuity of `T` on the closed liquid domain `closedLiquidDomain s`. -/
  temp_continuousOn : ContinuousOn (Function.uncurry T) (closedLiquidDomain s)
  /-- Initial temperature condition `T(x, 0) = T₀(x)` for `x ∈ [0, s₀]`. -/
  temp_init : ∀ x ∈ Icc 0 s₀, T x 0 = T₀ x
  /-- Isothermal melting-temperature condition `T(s(t), t) = T_m` for all `t > 0`. -/
  temp_interface : ∀ t > 0, T (s t) t = M.meltingTemp
  /-- Interior spatial differentiability of `T(·, t)` on `(0, s(t))` for `t > 0`. -/
  temp_diff_space_interior : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun y ↦ T y t) x
  /-- Interior second spatial differentiability of `T(·, t)` on `(0, s(t))` for `t > 0`. -/
  temp_diff2_space_interior :
    ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (deriv (fun y ↦ T y t)) x
  /-- Interior temporal differentiability of `T(x, ·)` at `t > 0` for `x ∈ (0, s(t))`. -/
  temp_diff_time_interior : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun τ ↦ T x τ) t
  /-- Joint continuity of `T_x` on `openLiquidDomain s`. -/
  temp_deriv_space_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ T y p.2) p.1) (openLiquidDomain s)
  /-- Joint continuity of `T_{xx}` on `openLiquidDomain s`. -/
  temp_deriv2_space_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ T y p.2)) p.1) (openLiquidDomain s)
  /-- Joint continuity of `T_t` on `openLiquidDomain s`. -/
  temp_deriv_time_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ T p.1 τ) p.2) (openLiquidDomain s)
  /-- Interior Fourier heat equation `T_t(x, t) = α * T_{xx}(x, t)` on `openLiquidDomain s`. -/
  heat_eq : ∀ t > 0, ∀ x ∈ Ioo 0 (s t),
    deriv (fun τ ↦ T x τ) t = M.thermalDiffusivity * deriv (deriv (fun y ↦ T y t)) x
  /-- Spatial differentiability up to the lateral boundaries `[0, s(t)]` for `t ∈ (0, ∞) \ J`. -/
  temp_diffOn_space_compl : ∀ t ∈ Ioi 0 \ J, DifferentiableOn ℝ (fun y ↦ T y t) (Icc 0 (s t))
  /-- Joint continuity of `derivWithin (T · t) [0, s(t)]` over `(0, ∞) \ J`. -/
  temp_derivWithin_space_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ T y p.2) (Icc 0 (s p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Ioi 0 \ J ∧ p.1 ∈ Icc 0 (s p.2)}
  /-- Left boundary Neumann heat-flux law `-k * T_x(0, t) = q_c(t)` for `t ∈ (0, ∞) \ J`. -/
  left_neumann :
    ∀ t ∈ Ioi 0 \ J, -M.conductivity * derivWithin (fun y ↦ T y t) (Icc 0 (s t)) 0 = q_c t
  /-- Moving-interface Stefan law `s'(t) = -β * T_x(s(t), t)` for `t ∈ (0, ∞) \ J`. -/
  stefan_cond : ∀ t ∈ Ioi 0 \ J,
    HasDerivAt s (-M.stefanCoeff * derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t)) t
  /-- Up-to-the-boundary `C^{2,1}` regularity on jump-free open time intervals `(a, b)` where the
  boundary heat flux `q_c` is `C^1`. -/
  smooth_flux_regularity :
    ∀ a b : ℝ, 0 < a → a < b → Ioo a b ⊆ Ioi 0 \ J → ContDiffOn ℝ 1 q_c (Ioo a b) →
      ∃ Txx Tt : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry Txx)
          {p : ℝ × ℝ | p.2 ∈ Ioo a b ∧ p.1 ∈ Icc 0 (s p.2)} ∧
        ContinuousOn (Function.uncurry Tt)
          {p : ℝ × ℝ | p.2 ∈ Ioo a b ∧ p.1 ∈ Icc 0 (s p.2)} ∧
        (∀ t ∈ Ioo a b, ∀ x ∈ Icc 0 (s t),
          HasDerivWithinAt (derivWithin (fun y ↦ T y t) (Icc 0 (s t)))
            (Txx x t) (Icc 0 (s t)) x) ∧
        (∀ t ∈ Ioo a b, ∀ x ∈ Ico 0 (s t), HasDerivAt (fun τ ↦ T x τ) (Tt x t) t) ∧
        (∀ t ∈ Ioo a b, ∀ x ∈ Icc 0 (s t), Tt x t = M.thermalDiffusivity * Txx x t)

namespace IsOnePhaseClassicalSol

/-- Strict positivity `0 < s₀` of the initial interface position of a one-phase classical
solution. -/
theorem s₀_pos {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s) : 0 < s₀ :=
  hsol.interface_init ▸ hsol.interface_pos 0 le_rfl

/-- On the open spatial interior `x ∈ (0, s(t))` at `t ∈ (0, ∞) \ J`, the relative derivative
`derivWithin (T · t) [0, s(t)] x` agrees with the two-sided derivative `deriv (T · t) x`. -/
theorem derivWithin_eq_deriv_interior {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ}
    {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    {t : ℝ} (ht : t ∈ Ioi 0 \ J) {x : ℝ} (hx : x ∈ Ioo 0 (s t)) :
    derivWithin (fun y ↦ T y t) (Icc 0 (s t)) x = deriv (fun y ↦ T y t) x := by
  have hdiff := hsol.temp_diffOn_space_compl t ht x (Ioo_subset_Icc_self hx)
  have huniq := uniqueDiffOn_Icc (hsol.interface_pos t ht.1.le) x (Ioo_subset_Icc_self hx)
  rw [hdiff.hasDerivWithinAt.derivWithin huniq,
    (hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]

/-- Pointwise Stefan interface velocity identity `deriv s t = -β * T_x(s(t), t)` for
`t ∈ (0, ∞) \ J`. -/
theorem deriv_interface_eq {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s) {t : ℝ} (ht : t ∈ Ioi 0 \ J) :
    deriv s t = -M.stefanCoeff * derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) :=
  (hsol.stefan_cond t ht).deriv

end IsOnePhaseClassicalSol

/-- Classical global solution `(Tl, Ts, s)` of the 1D two-phase Stefan problem on `[0, ∞)` inside
`(0, L)` for material `M`, initial interface position `s₀`, initial liquid and solid temperature
profiles `Tl₀, Ts₀`, boundary heat fluxes `q_c, q_f`, and jump set `J`. Every requirement depends
only on values of `s` on `[0, ∞)`, `Tl` on `closedLiquidDomain s`, and `Ts` on
`closedSolidDomain M.domainLength s`. -/
structure IsTwoPhaseClassicalSol (M : TwoPhaseMaterial) (s₀ : ℝ) (Tl₀ Ts₀ q_c q_f : ℝ → ℝ)
    (J : Set ℝ) (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop where
  /-- Initial interface position `s(0) = s₀`. -/
  interface_init : s 0 = s₀
  /-- Strict containment of the interface inside `(0, L)` for all `t ≥ 0`. -/
  interface_mem_Ioo : ∀ t ≥ 0, s t ∈ Ioo 0 M.domainLength
  /-- Global continuity of the interface `s` on `[0, ∞)`. -/
  interface_continuousOn : ContinuousOn s (Ici 0)
  /-- Local Lipschitz regularity of `s` on every compact subinterval `[a, b] ⊆ (0, ∞)`. -/
  interface_locally_lipschitz :
    ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K : NNReal, LipschitzOnWith K s (Icc a b)
  /-- Differentiability of `s` at every non-jump time `t ∈ (0, ∞) \ J`. -/
  interface_differentiable_compl : ∀ t ∈ Ioi 0 \ J, DifferentiableAt ℝ s t
  /-- Continuity of `deriv s` on `(0, ∞) \ J`. -/
  interface_deriv_continuousOn : ContinuousOn (deriv s) (Ioi 0 \ J)
  /-- Joint continuity of `Tl` on `closedLiquidDomain s`. -/
  liquid_continuousOn : ContinuousOn (Function.uncurry Tl) (closedLiquidDomain s)
  /-- Initial liquid temperature condition `Tl(x, 0) = Tl₀(x)` on `[0, s₀]`. -/
  liquid_init : ∀ x ∈ Icc 0 s₀, Tl x 0 = Tl₀ x
  /-- Liquid-side melting-temperature condition `Tl(s(t), t) = T_m` for `t > 0`. -/
  liquid_interface : ∀ t > 0, Tl (s t) t = M.meltingTemp
  /-- Interior spatial differentiability of `Tl(·, t)` on `(0, s(t))` for `t > 0`. -/
  liquid_diff_space_interior : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun y ↦ Tl y t) x
  /-- Interior second spatial differentiability of `Tl(·, t)` on `(0, s(t))` for `t > 0`. -/
  liquid_diff2_space_interior :
    ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (deriv (fun y ↦ Tl y t)) x
  /-- Interior temporal differentiability of `Tl(x, ·)` at `t > 0` for `x ∈ (0, s(t))`. -/
  liquid_diff_time_interior : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun τ ↦ Tl x τ) t
  /-- Joint continuity of `∂_x Tl` on `openLiquidDomain s`. -/
  liquid_deriv_space_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ Tl y p.2) p.1) (openLiquidDomain s)
  /-- Joint continuity of `∂_{xx} Tl` on `openLiquidDomain s`. -/
  liquid_deriv2_space_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ Tl y p.2)) p.1) (openLiquidDomain s)
  /-- Joint continuity of `∂_t Tl` on `openLiquidDomain s`. -/
  liquid_deriv_time_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Tl p.1 τ) p.2) (openLiquidDomain s)
  /-- Liquid-phase heat equation `∂_t Tl = α_l * ∂_{xx} Tl` on `openLiquidDomain s`. -/
  liquid_heat_eq : ∀ t > 0, ∀ x ∈ Ioo 0 (s t),
    deriv (fun τ ↦ Tl x τ) t = M.liquidDiffusivity * deriv (deriv (fun y ↦ Tl y t)) x
  /-- Spatial differentiability of `Tl(·, t)` on `[0, s(t)]` for `t ∈ (0, ∞) \ J`. -/
  liquid_diffOn_space_compl : ∀ t ∈ Ioi 0 \ J, DifferentiableOn ℝ (fun y ↦ Tl y t) (Icc 0 (s t))
  /-- Joint continuity of `derivWithin (Tl · t) [0, s(t)]` over `(0, ∞) \ J`. -/
  liquid_derivWithin_space_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ Tl y p.2) (Icc 0 (s p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Ioi 0 \ J ∧ p.1 ∈ Icc 0 (s p.2)}
  /-- Left Neumann flux condition `∂_x Tl(0, t) = -q_c(t) / k_l` for `t ∈ (0, ∞) \ J`. -/
  liquid_left_neumann : ∀ t ∈ Ioi 0 \ J,
    derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)) 0 = -q_c t / M.liquidConductivity
  /-- Joint continuity of `Ts` on `closedSolidDomain M.domainLength s`. -/
  solid_continuousOn : ContinuousOn (Function.uncurry Ts) (closedSolidDomain M.domainLength s)
  /-- Initial solid temperature condition `Ts(x, 0) = Ts₀(x)` on `[s₀, L]`. -/
  solid_init : ∀ x ∈ Icc s₀ M.domainLength, Ts x 0 = Ts₀ x
  /-- Solid-side melting-temperature condition `Ts(s(t), t) = T_m` for `t > 0`. -/
  solid_interface : ∀ t > 0, Ts (s t) t = M.meltingTemp
  /-- Interior spatial differentiability of `Ts(·, t)` on `(s(t), L)` for `t > 0`. -/
  solid_diff_space_interior :
    ∀ t > 0, ∀ x ∈ Ioo (s t) M.domainLength, DifferentiableAt ℝ (fun y ↦ Ts y t) x
  /-- Interior second spatial differentiability of `Ts(·, t)` on `(s(t), L)` for `t > 0`. -/
  solid_diff2_space_interior :
    ∀ t > 0, ∀ x ∈ Ioo (s t) M.domainLength, DifferentiableAt ℝ (deriv (fun y ↦ Ts y t)) x
  /-- Interior temporal differentiability of `Ts(x, ·)` at `t > 0` for `x ∈ (s(t), L)`. -/
  solid_diff_time_interior :
    ∀ t > 0, ∀ x ∈ Ioo (s t) M.domainLength, DifferentiableAt ℝ (fun τ ↦ Ts x τ) t
  /-- Joint continuity of `∂_x Ts` on `openSolidDomain M.domainLength s`. -/
  solid_deriv_space_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ Ts y p.2) p.1) (openSolidDomain M.domainLength s)
  /-- Joint continuity of `∂_{xx} Ts` on `openSolidDomain M.domainLength s`. -/
  solid_deriv2_space_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ Ts y p.2)) p.1)
      (openSolidDomain M.domainLength s)
  /-- Joint continuity of `∂_t Ts` on `openSolidDomain M.domainLength s`. -/
  solid_deriv_time_continuousOn_interior :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Ts p.1 τ) p.2) (openSolidDomain M.domainLength s)
  /-- Solid-phase heat equation `∂_t Ts = α_s * ∂_{xx} Ts` on `openSolidDomain M.domainLength s`. -/
  solid_heat_eq : ∀ t > 0, ∀ x ∈ Ioo (s t) M.domainLength,
    deriv (fun τ ↦ Ts x τ) t = M.solidDiffusivity * deriv (deriv (fun y ↦ Ts y t)) x
  /-- Spatial differentiability of `Ts(·, t)` on `[s(t), L]` for `t ∈ (0, ∞) \ J`. -/
  solid_diffOn_space_compl :
    ∀ t ∈ Ioi 0 \ J, DifferentiableOn ℝ (fun y ↦ Ts y t) (Icc (s t) M.domainLength)
  /-- Joint continuity of `derivWithin (Ts · t) [s(t), L]` over `(0, ∞) \ J`. -/
  solid_derivWithin_space_continuousOn :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ Ts y p.2) (Icc (s p.2) M.domainLength) p.1)
      {p : ℝ × ℝ | p.2 ∈ Ioi 0 \ J ∧ p.1 ∈ Icc (s p.2) M.domainLength}
  /-- Right Neumann flux condition `∂_x Ts(L, t) = -q_f(t) / k_s` for `t ∈ (0, ∞) \ J`. -/
  solid_right_neumann : ∀ t ∈ Ioi 0 \ J,
    derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) M.domainLength =
      -q_f t / M.solidConductivity
  /-- Two-phase Stefan interface flux-jump law
  `s'(t) = (-k_l * ∂_x Tl(s(t), t) + k_s * ∂_x Ts(s(t), t)) / γ` for `t ∈ (0, ∞) \ J`. -/
  stefan_cond : ∀ t ∈ Ioi 0 \ J,
    HasDerivAt s
      ((-M.liquidConductivity * derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)) (s t) +
        M.solidConductivity *
          derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) (s t)) / M.latentHeatVol) t
  /-- Up-to-the-boundary `C^{2,1}` regularity of `Tl` on jump-free open time intervals `(a, b)`
  where the left boundary flux `q_c` is `C^1`. -/
  liquid_smooth_flux_regularity :
    ∀ a b : ℝ, 0 < a → a < b → Ioo a b ⊆ Ioi 0 \ J → ContDiffOn ℝ 1 q_c (Ioo a b) →
      ∃ Tlxx Tlt : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry Tlxx)
          {p : ℝ × ℝ | p.2 ∈ Ioo a b ∧ p.1 ∈ Icc 0 (s p.2)} ∧
        ContinuousOn (Function.uncurry Tlt)
          {p : ℝ × ℝ | p.2 ∈ Ioo a b ∧ p.1 ∈ Icc 0 (s p.2)} ∧
        (∀ t ∈ Ioo a b, ∀ x ∈ Icc 0 (s t),
          HasDerivWithinAt (derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)))
            (Tlxx x t) (Icc 0 (s t)) x) ∧
        (∀ t ∈ Ioo a b, ∀ x ∈ Ico 0 (s t), HasDerivAt (fun τ ↦ Tl x τ) (Tlt x t) t) ∧
        (∀ t ∈ Ioo a b, ∀ x ∈ Icc 0 (s t), Tlt x t = M.liquidDiffusivity * Tlxx x t)

namespace IsTwoPhaseClassicalSol

/-- Containment `s₀ ∈ (0, L)` of the initial interface position of a two-phase classical
solution. -/
theorem s₀_mem_Ioo {M : TwoPhaseMaterial} {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ}
    {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s) :
    s₀ ∈ Ioo 0 M.domainLength :=
  hsol.interface_init ▸ hsol.interface_mem_Ioo 0 le_rfl

/-- Agreement of `derivWithin` and `deriv` for `Tl(·, t)` on the open liquid interior
`x ∈ (0, s(t))` at `t ∈ (0, ∞) \ J`. -/
theorem liquid_derivWithin_eq_deriv_interior {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    {t : ℝ} (ht : t ∈ Ioi 0 \ J) {x : ℝ} (hx : x ∈ Ioo 0 (s t)) :
    derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)) x = deriv (fun y ↦ Tl y t) x := by
  have hdiff := hsol.liquid_diffOn_space_compl t ht x (Ioo_subset_Icc_self hx)
  have huniq := uniqueDiffOn_Icc (hsol.interface_mem_Ioo t ht.1.le).1 x (Ioo_subset_Icc_self hx)
  rw [hdiff.hasDerivWithinAt.derivWithin huniq,
    (hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]

/-- Agreement of `derivWithin` and `deriv` for `Ts(·, t)` on the open solid interior
`x ∈ (s(t), L)` at `t ∈ (0, ∞) \ J`. -/
theorem solid_derivWithin_eq_deriv_interior {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    {t : ℝ} (ht : t ∈ Ioi 0 \ J) {x : ℝ} (hx : x ∈ Ioo (s t) M.domainLength) :
    derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) x = deriv (fun y ↦ Ts y t) x := by
  have hdiff := hsol.solid_diffOn_space_compl t ht x (Ioo_subset_Icc_self hx)
  have huniq := uniqueDiffOn_Icc (hsol.interface_mem_Ioo t ht.1.le).2 x (Ioo_subset_Icc_self hx)
  rw [hdiff.hasDerivWithinAt.derivWithin huniq,
    (hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]

/-- Pointwise two-phase Stefan velocity identity for `t ∈ (0, ∞) \ J`. -/
theorem deriv_interface_eq {M : TwoPhaseMaterial} {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    {t : ℝ} (ht : t ∈ Ioi 0 \ J) :
    deriv s t =
      (-M.liquidConductivity * derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)) (s t) +
        M.solidConductivity *
          derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) (s t)) / M.latentHeatVol :=
  (hsol.stefan_cond t ht).deriv

end IsTwoPhaseClassicalSol

end ClassicalSolutions

/-! ### 4. Explicit Classical Solution Witnesses -/

section ExplicitWitnesses

private lemma hasDerivAt_linear_sub (a b c x : ℝ) :
    HasDerivAt (fun y ↦ a + b * (c - y)) (-b) x := by
  convert (((hasDerivAt_id' x).const_sub c).const_mul b).const_add a using 1; ring

private lemma hasDerivAt_sub_linear (a b c x : ℝ) :
    HasDerivAt (fun y ↦ a - b * (y - c)) (-b) x := by
  convert (((hasDerivAt_id' x).sub_const c).const_mul b).const_sub a using 1; ring

/-- Stationary linear-profile two-phase classical solution with constant interface `s(t) = s₀`
(`s₀ ∈ (0, L)`), liquid temperature `Tl(x, t) = T_m + (q₀ / k_l) * (s₀ - x)`, solid temperature
`Ts(x, t) = T_m - (q₀ / k_s) * (x - s₀)`, balanced constant boundary fluxes `q_c = q_f = q₀`, and
empty jump set `J = ∅`. -/
theorem isTwoPhaseClassicalSol_stationaryLinear (M : TwoPhaseMaterial) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo 0 M.domainLength) (q₀ : ℝ) :
    IsTwoPhaseClassicalSol M s₀
      (fun x ↦ M.meltingTemp + (q₀ / M.liquidConductivity) * (s₀ - x))
      (fun x ↦ M.meltingTemp - (q₀ / M.solidConductivity) * (x - s₀))
      (fun _ ↦ q₀) (fun _ ↦ q₀) ∅
      (fun x _ ↦ M.meltingTemp + (q₀ / M.liquidConductivity) * (s₀ - x))
      (fun x _ ↦ M.meltingTemp - (q₀ / M.solidConductivity) * (x - s₀))
      (fun _ ↦ s₀) := by
  have hTl_d : ∀ y : ℝ,
      deriv (fun z ↦ M.meltingTemp + (q₀ / M.liquidConductivity) * (s₀ - z)) y =
        -q₀ / M.liquidConductivity := fun y ↦ by
    rw [(hasDerivAt_linear_sub _ _ _ y).deriv, neg_div]
  have hTs_d : ∀ y : ℝ,
      deriv (fun z ↦ M.meltingTemp - (q₀ / M.solidConductivity) * (z - s₀)) y =
        -q₀ / M.solidConductivity := fun y ↦ by
    rw [(hasDerivAt_sub_linear _ _ _ y).deriv, neg_div]
  have hTl_dw : ∀ x ∈ Icc 0 s₀,
      derivWithin (fun z ↦ M.meltingTemp + (q₀ / M.liquidConductivity) * (s₀ - z)) (Icc 0 s₀) x =
        -q₀ / M.liquidConductivity := fun x hx ↦ by
    rw [((hasDerivAt_linear_sub _ _ _ x).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hs₀.1 x hx), neg_div]
  have hTs_dw : ∀ x ∈ Icc s₀ M.domainLength,
      derivWithin (fun z ↦ M.meltingTemp - (q₀ / M.solidConductivity) * (z - s₀))
        (Icc s₀ M.domainLength) x = -q₀ / M.solidConductivity := fun x hx ↦ by
    rw [((hasDerivAt_sub_linear _ _ _ x).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hs₀.2 x hx), neg_div]
  refine
    { interface_init := rfl
      interface_mem_Ioo := fun _ _ ↦ hs₀
      interface_continuousOn := continuousOn_const
      interface_locally_lipschitz := fun _ _ _ _ ↦ ⟨0, (LipschitzWith.const' s₀).lipschitzOnWith⟩
      interface_differentiable_compl := fun _ _ ↦ differentiableAt_const s₀
      interface_deriv_continuousOn :=
        (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ deriv_const t s₀
      liquid_continuousOn := by fun_prop
      liquid_init := fun _ _ ↦ rfl
      liquid_interface := fun _ _ ↦ by simp
      liquid_diff_space_interior := fun _ _ x _ ↦
        (hasDerivAt_linear_sub _ _ _ x).differentiableAt
      liquid_diff2_space_interior := fun _ _ _ _ ↦ by
        rw [funext hTl_d]; exact differentiableAt_const _
      liquid_diff_time_interior := fun _ _ _ _ ↦ differentiableAt_const _
      liquid_deriv_space_continuousOn_interior :=
        (continuousOn_const (c := -q₀ / M.liquidConductivity)).congr fun p _ ↦ hTl_d p.1
      liquid_deriv2_space_continuousOn_interior :=
        (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by rw [funext hTl_d, deriv_const]
      liquid_deriv_time_continuousOn_interior :=
        (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ deriv_const p.2 _
      liquid_heat_eq := fun _ _ _ _ ↦ by rw [funext hTl_d, deriv_const, deriv_const, mul_zero]
      liquid_diffOn_space_compl := fun _ _ x _ ↦
        (hasDerivAt_linear_sub _ _ _ x).differentiableAt.differentiableWithinAt
      liquid_derivWithin_space_continuousOn :=
        (continuousOn_const (c := -q₀ / M.liquidConductivity)).congr fun p hp ↦ hTl_dw p.1 hp.2
      liquid_left_neumann := fun _ _ ↦ hTl_dw 0 (left_mem_Icc.mpr hs₀.1.le)
      solid_continuousOn := by fun_prop
      solid_init := fun _ _ ↦ rfl
      solid_interface := fun _ _ ↦ by simp
      solid_diff_space_interior := fun _ _ x _ ↦
        (hasDerivAt_sub_linear _ _ _ x).differentiableAt
      solid_diff2_space_interior := fun _ _ _ _ ↦ by
        rw [funext hTs_d]; exact differentiableAt_const _
      solid_diff_time_interior := fun _ _ _ _ ↦ differentiableAt_const _
      solid_deriv_space_continuousOn_interior :=
        (continuousOn_const (c := -q₀ / M.solidConductivity)).congr fun p _ ↦ hTs_d p.1
      solid_deriv2_space_continuousOn_interior :=
        (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by rw [funext hTs_d, deriv_const]
      solid_deriv_time_continuousOn_interior :=
        (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ deriv_const p.2 _
      solid_heat_eq := fun _ _ _ _ ↦ by rw [funext hTs_d, deriv_const, deriv_const, mul_zero]
      solid_diffOn_space_compl := fun _ _ x _ ↦
        (hasDerivAt_sub_linear _ _ _ x).differentiableAt.differentiableWithinAt
      solid_derivWithin_space_continuousOn :=
        (continuousOn_const (c := -q₀ / M.solidConductivity)).congr fun p hp ↦ hTs_dw p.1 hp.2
      solid_right_neumann := fun _ _ ↦ hTs_dw M.domainLength (right_mem_Icc.mpr hs₀.2.le)
      stefan_cond := fun t _ ↦ ?_
      liquid_smooth_flux_regularity := fun _ _ _ _ _ _ ↦ ?_ }
  · rw [hTl_dw s₀ (right_mem_Icc.mpr hs₀.1.le), hTs_dw s₀ (left_mem_Icc.mpr hs₀.2.le)]
    have hzero :
        (-M.liquidConductivity * (-q₀ / M.liquidConductivity) +
          M.solidConductivity * (-q₀ / M.solidConductivity)) / M.latentHeatVol = 0 := by
      have hkl := M.liquidConductivity_ne_zero; have hks := M.solidConductivity_ne_zero
      field_simp; ring
    rw [hzero]; exact hasDerivAt_const t s₀
  · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, continuousOn_const, continuousOn_const,
      fun _ _ x hx ↦ (hasDerivWithinAt_const x (Icc 0 s₀) (-q₀ / M.liquidConductivity)).congr
        (fun y hy ↦ hTl_dw y hy) (hTl_dw x hx),
      fun t _ _ _ ↦ hasDerivAt_const t _, fun _ _ _ _ ↦ by simp⟩

/-- Advancing linear traveling-wave interface `s(t) = s₀ + c * t`. -/
def onePhaseTravelingWaveInterface (s₀ c t : ℝ) : ℝ := s₀ + c * t

theorem onePhaseTravelingWaveInterface_def (s₀ c : ℝ) :
    onePhaseTravelingWaveInterface s₀ c = fun t ↦ s₀ + c * t := rfl

@[simp, grind =] theorem onePhaseTravelingWaveInterface_apply (s₀ c t : ℝ) :
    onePhaseTravelingWaveInterface s₀ c t = s₀ + c * t := rfl

/-- Exponential traveling-wave liquid temperature profile
`T(x, t) = T_m + (α / β) * (exp ((c / α) * (s₀ + c * t - x)) - 1)` for a one-phase Stefan material
`M`. -/
noncomputable def onePhaseTravelingWaveTemp (M : OnePhaseMaterial) (s₀ c x t : ℝ) : ℝ :=
  M.meltingTemp +
    (M.thermalDiffusivity / M.stefanCoeff) *
      (Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x)) - 1)

theorem onePhaseTravelingWaveTemp_def (M : OnePhaseMaterial) (s₀ c : ℝ) :
    onePhaseTravelingWaveTemp M s₀ c = fun x t ↦
      M.meltingTemp +
        (M.thermalDiffusivity / M.stefanCoeff) *
          (Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x)) - 1) := rfl

@[simp, grind =] theorem onePhaseTravelingWaveTemp_apply (M : OnePhaseMaterial) (s₀ c x t : ℝ) :
    onePhaseTravelingWaveTemp M s₀ c x t =
      M.meltingTemp +
        (M.thermalDiffusivity / M.stefanCoeff) *
          (Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x)) - 1) := rfl

/-- Boundary heat flux `q_c(t) = (k * c / β) * exp ((c / α) * (s₀ + c * t))` driving the one-phase
exponential traveling wave at speed `c`. -/
noncomputable def onePhaseTravelingWaveFlux (M : OnePhaseMaterial) (s₀ c t : ℝ) : ℝ :=
  (M.conductivity * c / M.stefanCoeff) *
    Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t))

theorem onePhaseTravelingWaveFlux_def (M : OnePhaseMaterial) (s₀ c : ℝ) :
    onePhaseTravelingWaveFlux M s₀ c = fun t ↦
      (M.conductivity * c / M.stefanCoeff) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t)) := rfl

@[simp, grind =] theorem onePhaseTravelingWaveFlux_apply (M : OnePhaseMaterial) (s₀ c t : ℝ) :
    onePhaseTravelingWaveFlux M s₀ c t =
      (M.conductivity * c / M.stefanCoeff) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t)) := rfl

/-- Strict super-melting temperature inequality `T_m < T(x, t)` behind the advancing traveling-wave
interface (`x < s₀ + c * t`) for speed `c > 0`. -/
theorem meltingTemp_lt_onePhaseTravelingWaveTemp (M : OnePhaseMaterial) {s₀ c x t : ℝ}
    (hc : 0 < c) (hx : x < s₀ + c * t) :
    M.meltingTemp < onePhaseTravelingWaveTemp M s₀ c x t := by
  rw [onePhaseTravelingWaveTemp_apply, lt_add_iff_pos_right]
  refine mul_pos (div_pos M.thermalDiffusivity_pos M.stefanCoeff_pos) ?_
  rw [sub_pos, Real.one_lt_exp_iff]
  exact mul_pos (div_pos hc M.thermalDiffusivity_pos) (sub_pos.mpr hx)

private lemma hasDerivAt_travelingWave_space (M : OnePhaseMaterial) (s₀ c x t : ℝ) :
    HasDerivAt (fun y ↦ onePhaseTravelingWaveTemp M s₀ c y t)
      (-(c / M.stefanCoeff) * Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x))) x := by
  have hα := M.thermalDiffusivity_ne_zero; have hβ := M.stefanCoeff_ne_zero
  have hinner := ((hasDerivAt_id' x).const_sub (s₀ + c * t)).const_mul (c / M.thermalDiffusivity)
  have hfull :=
    ((hinner.exp.sub_const 1).const_mul (M.thermalDiffusivity / M.stefanCoeff)).const_add
      M.meltingTemp
  change HasDerivAt (fun y ↦ M.meltingTemp + (M.thermalDiffusivity / M.stefanCoeff) *
    (Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - y)) - 1)) _ x
  convert hfull using 1; field_simp

private lemma hasDerivAt_travelingWave_space2 (M : OnePhaseMaterial) (s₀ c x t : ℝ) :
    HasDerivAt
      (fun y ↦ -(c / M.stefanCoeff) * Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - y)))
      ((c ^ 2 / (M.thermalDiffusivity * M.stefanCoeff)) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x))) x := by
  have hα := M.thermalDiffusivity_ne_zero; have hβ := M.stefanCoeff_ne_zero
  have hinner := ((hasDerivAt_id' x).const_sub (s₀ + c * t)).const_mul (c / M.thermalDiffusivity)
  convert hinner.exp.const_mul (-(c / M.stefanCoeff)) using 1; field_simp

private lemma hasDerivAt_travelingWave_time (M : OnePhaseMaterial) (s₀ c x t : ℝ) :
    HasDerivAt (fun τ ↦ onePhaseTravelingWaveTemp M s₀ c x τ)
      ((c ^ 2 / M.stefanCoeff) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x))) t := by
  have hα := M.thermalDiffusivity_ne_zero; have hβ := M.stefanCoeff_ne_zero
  have hinner :=
    ((((hasDerivAt_id' t).const_mul c).const_add s₀).sub_const x).const_mul
      (c / M.thermalDiffusivity)
  have hfull :=
    ((hinner.exp.sub_const 1).const_mul (M.thermalDiffusivity / M.stefanCoeff)).const_add
      M.meltingTemp
  change HasDerivAt (fun τ ↦ M.meltingTemp + (M.thermalDiffusivity / M.stefanCoeff) *
    (Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * τ - x)) - 1)) _ t
  convert hfull using 1; field_simp

private theorem isOnePhaseClassicalSol_travelingWave_of_nonneg (M : OnePhaseMaterial) {s₀ c : ℝ}
    (hs₀ : 0 < s₀) (hc : 0 ≤ c) :
    IsOnePhaseClassicalSol M s₀
      (fun x ↦ onePhaseTravelingWaveTemp M s₀ c x 0) (onePhaseTravelingWaveFlux M s₀ c) ∅
      (onePhaseTravelingWaveTemp M s₀ c) (onePhaseTravelingWaveInterface s₀ c) := by
  have hs_pos : ∀ t ≥ 0, 0 < onePhaseTravelingWaveInterface s₀ c t := fun t ht ↦ by
    rw [onePhaseTravelingWaveInterface_apply]; nlinarith
  have hs_deriv : ∀ t : ℝ, HasDerivAt (onePhaseTravelingWaveInterface s₀ c) c t := fun t ↦ by
    rw [onePhaseTravelingWaveInterface_def]
    convert ((hasDerivAt_id' t).const_mul c).const_add s₀ using 1; ring
  have hTx_eq : ∀ t : ℝ, deriv (fun y ↦ onePhaseTravelingWaveTemp M s₀ c y t) =
      fun y ↦ -(c / M.stefanCoeff) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - y)) :=
    fun t ↦ funext fun y ↦ (hasDerivAt_travelingWave_space M s₀ c y t).deriv
  have hTx_dw : ∀ t ≥ 0, ∀ x ∈ Icc 0 (onePhaseTravelingWaveInterface s₀ c t),
      derivWithin (fun y ↦ onePhaseTravelingWaveTemp M s₀ c y t)
        (Icc 0 (onePhaseTravelingWaveInterface s₀ c t)) x =
        -(c / M.stefanCoeff) * Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x)) :=
    fun t ht x hx ↦ ((hasDerivAt_travelingWave_space M s₀ c x t).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc (hs_pos t ht) x hx)
  refine
    { interface_init := by simp
      interface_pos := hs_pos
      interface_continuousOn := by rw [onePhaseTravelingWaveInterface_def]; fun_prop
      interface_locally_lipschitz := fun _ _ _ _ ↦ by
        set K : NNReal := ⟨c, hc⟩
        refine ⟨K, LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ ?_⟩
        have hK : (K : ℝ) = c := rfl
        rw [onePhaseTravelingWaveInterface_apply, onePhaseTravelingWaveInterface_apply,
          Real.dist_eq, Real.dist_eq, hK]
        have hsub : s₀ + c * t₁ - (s₀ + c * t₂) = c * (t₁ - t₂) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hc]
      interface_differentiable_compl := fun t _ ↦ (hs_deriv t).differentiableAt
      interface_deriv_continuousOn :=
        (continuousOn_const (c := c)).congr fun t _ ↦ (hs_deriv t).deriv
      temp_continuousOn := (show Continuous (Function.uncurry (onePhaseTravelingWaveTemp M s₀ c))
        by unfold Function.uncurry; simp only [onePhaseTravelingWaveTemp_apply]; fun_prop
        ).continuousOn
      temp_init := fun _ _ ↦ rfl
      temp_interface := fun _ _ ↦ by simp
      temp_diff_space_interior := fun t _ x _ ↦
        (hasDerivAt_travelingWave_space M s₀ c x t).differentiableAt
      temp_diff2_space_interior := fun t _ x _ ↦ by
        rw [hTx_eq t]; exact (hasDerivAt_travelingWave_space2 M s₀ c x t).differentiableAt
      temp_diff_time_interior := fun t _ x _ ↦
        (hasDerivAt_travelingWave_time M s₀ c x t).differentiableAt
      temp_deriv_space_continuousOn_interior :=
        (show Continuous (fun p : ℝ × ℝ ↦ -(c / M.stefanCoeff) *
          Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * p.2 - p.1))) by fun_prop
          ).continuousOn.congr fun p _ ↦ (hasDerivAt_travelingWave_space M s₀ c p.1 p.2).deriv
      temp_deriv2_space_continuousOn_interior :=
        (show Continuous (fun p : ℝ × ℝ ↦ (c ^ 2 / (M.thermalDiffusivity * M.stefanCoeff)) *
          Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * p.2 - p.1))) by fun_prop
          ).continuousOn.congr fun p _ ↦ by
            rw [hTx_eq p.2, (hasDerivAt_travelingWave_space2 M s₀ c p.1 p.2).deriv]
      temp_deriv_time_continuousOn_interior :=
        (show Continuous (fun p : ℝ × ℝ ↦ (c ^ 2 / M.stefanCoeff) *
          Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * p.2 - p.1))) by fun_prop
          ).continuousOn.congr fun p _ ↦ (hasDerivAt_travelingWave_time M s₀ c p.1 p.2).deriv
      heat_eq := fun t _ x _ ↦ by
        rw [(hasDerivAt_travelingWave_time M s₀ c x t).deriv, hTx_eq t,
          (hasDerivAt_travelingWave_space2 M s₀ c x t).deriv]
        have hα := M.thermalDiffusivity_ne_zero; have hβ := M.stefanCoeff_ne_zero; field_simp
      temp_diffOn_space_compl := fun t _ x _ ↦
        (hasDerivAt_travelingWave_space M s₀ c x t).differentiableAt.differentiableWithinAt
      temp_derivWithin_space_continuousOn :=
        (show Continuous (fun p : ℝ × ℝ ↦ -(c / M.stefanCoeff) *
          Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * p.2 - p.1))) by fun_prop
          ).continuousOn.congr fun p hp ↦ hTx_dw p.2 hp.1.1.le p.1 hp.2
      left_neumann := fun t ht ↦ ?_
      stefan_cond := fun t ht ↦ ?_
      smooth_flux_regularity := fun a b ha _ _ _ ↦ ?_ }
  · rw [hTx_dw t ht.1.le 0 (left_mem_Icc.mpr (hs_pos t ht.1.le).le),
      onePhaseTravelingWaveFlux_apply, sub_zero]
    have hβ := M.stefanCoeff_ne_zero; field_simp
  · rw [hTx_dw t ht.1.le _ (right_mem_Icc.mpr (hs_pos t ht.1.le).le)]
    simp only [onePhaseTravelingWaveInterface_apply, sub_self, mul_zero, Real.exp_zero, mul_one]
    have hc_eq : -M.stefanCoeff * -(c / M.stefanCoeff) = c := by
      have hβ := M.stefanCoeff_ne_zero; field_simp
    rw [hc_eq]; exact hs_deriv t
  · refine ⟨fun x t ↦ (c ^ 2 / (M.thermalDiffusivity * M.stefanCoeff)) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x)),
      fun x t ↦ (c ^ 2 / M.stefanCoeff) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * t - x)),
      (show Continuous (fun p : ℝ × ℝ ↦ (c ^ 2 / (M.thermalDiffusivity * M.stefanCoeff)) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * p.2 - p.1))) by fun_prop).continuousOn,
      (show Continuous (fun p : ℝ × ℝ ↦ (c ^ 2 / M.stefanCoeff) *
        Real.exp ((c / M.thermalDiffusivity) * (s₀ + c * p.2 - p.1))) by fun_prop).continuousOn,
      fun t ht x hx ↦ ((hasDerivAt_travelingWave_space2 M s₀ c x t).hasDerivWithinAt).congr
        (fun y hy ↦ hTx_dw t (lt_trans ha ht.1).le y hy)
        (hTx_dw t (lt_trans ha ht.1).le x hx),
      fun t _ x _ ↦ hasDerivAt_travelingWave_time M s₀ c x t,
      fun _ _ _ _ ↦ by
        have hα := M.thermalDiffusivity_ne_zero; have hβ := M.stefanCoeff_ne_zero; field_simp⟩

/-- For any `s₀ > 0` and wave speed `c > 0`, the advancing exponential traveling wave
`(onePhaseTravelingWaveTemp M s₀ c, onePhaseTravelingWaveInterface s₀ c)` driven by
`onePhaseTravelingWaveFlux M s₀ c` is a global classical solution of the 1D one-phase Stefan
problem with empty jump set `J = ∅`. -/
theorem isOnePhaseClassicalSol_travelingWave (M : OnePhaseMaterial) {s₀ c : ℝ}
    (hs₀ : 0 < s₀) (hc : 0 < c) :
    IsOnePhaseClassicalSol M s₀
      (fun x ↦ onePhaseTravelingWaveTemp M s₀ c x 0)
      (onePhaseTravelingWaveFlux M s₀ c) ∅
      (onePhaseTravelingWaveTemp M s₀ c)
      (onePhaseTravelingWaveInterface s₀ c) :=
  isOnePhaseClassicalSol_travelingWave_of_nonneg M hs₀ hc.le

/-- Stationary isothermal one-phase classical solution `T(x, t) = T_m`, `s(t) = s₀` (`s₀ > 0`)
under zero boundary heat flux `q_c = 0` and empty jump set `J = ∅`. -/
theorem isOnePhaseClassicalSol_stationary (M : OnePhaseMaterial) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    IsOnePhaseClassicalSol M s₀ (fun _ ↦ M.meltingTemp) (fun _ ↦ 0) ∅
      (fun _ _ ↦ M.meltingTemp) (fun _ ↦ s₀) := by
  simpa [onePhaseTravelingWaveTemp_def, onePhaseTravelingWaveInterface_def,
    onePhaseTravelingWaveFlux_def] using
    isOnePhaseClassicalSol_travelingWave_of_nonneg M hs₀ (le_rfl : (0 : ℝ) ≤ 0)

end ExplicitWitnesses

end StefanProblem
