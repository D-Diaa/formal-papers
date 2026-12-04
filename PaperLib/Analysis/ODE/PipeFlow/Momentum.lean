/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pipe Kinematics, Turbulent Friction Laws, and Stationary 1D Darcy–Weisbach Momentum

This module formalizes the foundational kinematic, turbulent friction, and stationary
one-dimensional momentum balance equations for fluid flow in circular pipes:

1. **Circular pipe kinematics (`crossSectionArea`, `massFlowRate`, `massFlowVelocityLinearEquiv`,
   `reynoldsNumber`)**: cross-sectional area $A(D) = \pi D^2 / 4$, axial mass flow rate
   $Q_m(\rho, v, D) = \rho v A(D)$, the explicit $\mathbb{R}$-linear equivalence between velocity
   and mass flow rate for $\rho \neq 0$ and $D \neq 0$, and the mass-flow Reynolds number
   $\mathrm{Re}(Q_m, \mu, D) = 4 |Q_m| / (\pi \mu D)$.
2. **Turbulent friction laws (`nikuradseFriction`, `hoferInnerArg`, `hoferFriction`)**: Nikuradse's
   fully-rough law and Hofer's explicit turbulent correlation, including positivity, strict
   roughness monotonicity, Nikuradse–Hofer comparison, uniform sub-unit inner argument bounds, and
   the high-Reynolds limit $\lim_{\mathrm{Re} \to \infty} \lambda_{\mathrm{H}}(r, \mathrm{Re})
   = \lambda_{\mathrm{N}}(r)$.
3. **Signed Darcy–Weisbach gradient and stationary 1D momentum ODE (`darcyWeisbachGrad`,
   `pipeDropRate`, `IsStationaryPipeMomentum`)**: exact integration under constant density and
   mass flow rate via the mean value theorem, hydrostatic dominance vs friction drop criteria,
   flat-pipe pressure drop, downstream-pinned terrain comparisons, and nontrivial positive and
   negative witnesses.

## Main definitions

- `PaperLib.PipeFlow.crossSectionArea`: circular pipe cross-sectional area $A(D) = \pi D^2 / 4$.
- `PaperLib.PipeFlow.massFlowRate`: axial mass flow rate $Q_m(\rho, v, D) = \rho v A(D)$.
- `PaperLib.PipeFlow.massFlowVelocityLinearEquiv`: $\mathbb{R}$-linear equivalence between axial
  velocity and mass flow rate for $\rho \neq 0$ and $D \neq 0$.
- `PaperLib.PipeFlow.reynoldsNumber`: mass-flow pipe Reynolds number
  $\mathrm{Re}(Q_m, \mu, D) = 4 |Q_m| / (\pi \mu D)$.
- `PaperLib.PipeFlow.nikuradseFriction`: Nikuradse fully-rough turbulent friction factor.
- `PaperLib.PipeFlow.hoferInnerArg`, `PaperLib.PipeFlow.hoferFriction`: Hofer's explicit turbulent
  friction correlation and its inner logarithmic argument.
- `PaperLib.PipeFlow.darcyWeisbachGrad`, `PaperLib.PipeFlow.pipeDropRate`: signed Darcy–Weisbach
  friction pressure gradient and mass-flow friction drop rate.
- `PaperLib.PipeFlow.IsStationaryPipeMomentum`: stationary 1D circular pipe momentum ODE on
  `[0, L]`.

## Main results

- `PaperLib.PipeFlow.crossSectionArea_pos`, `PaperLib.PipeFlow.crossSectionArea_ne_zero`,
  `PaperLib.PipeFlow.crossSectionArea_strictMonoOn`, `PaperLib.PipeFlow.crossSectionArea_mul`.
- `PaperLib.PipeFlow.reynoldsNumber_massFlowRate`, `PaperLib.PipeFlow.reynoldsNumber_nonneg`,
  `PaperLib.PipeFlow.reynoldsNumber_pos`, `PaperLib.PipeFlow.reynoldsNumber_neg`.
- `PaperLib.PipeFlow.nikuradseFriction_pos`, `PaperLib.PipeFlow.nikuradseFriction_strictMonoOn`.
- `PaperLib.PipeFlow.hoferInnerArg_pos`, `PaperLib.PipeFlow.hoferInnerArg_lt_one_of_le`,
  `PaperLib.PipeFlow.hoferFriction_pos`, `PaperLib.PipeFlow.nikuradseFriction_lt_hoferFriction`,
  `PaperLib.PipeFlow.hoferFriction_lt_of_relRough_lt`,
  `PaperLib.PipeFlow.tendsto_hoferFriction_atTop`.
- `PaperLib.PipeFlow.darcyWeisbachGrad_neg_vel`, `PaperLib.PipeFlow.darcyWeisbachGrad_neg_of_pos`,
  `PaperLib.PipeFlow.darcyWeisbachGrad_pos_of_neg_vel`,
  `PaperLib.PipeFlow.darcyWeisbachGrad_massFlowVelocityLinearEquiv_symm`.
- `PaperLib.PipeFlow.pipeDropRate_pos`, `PaperLib.PipeFlow.pipeDropRate_lt_of_diameter_lt`.
- `PaperLib.PipeFlow.pressure_sub_of_const_density_massFlow_on`,
  `PaperLib.PipeFlow.pressure_sub_of_const_density_massFlow`,
  `PaperLib.PipeFlow.pressure_gt_iff_hydrostatic_gt_friction`,
  `PaperLib.PipeFlow.elevation_lt_of_pressure_lt`, `PaperLib.PipeFlow.pressure_lt_of_flat_pipe`,
  `PaperLib.PipeFlow.inlet_pinned_upstream_pressure_sub`,
  `PaperLib.PipeFlow.inlet_pinned_upstream_pressure_lt`,
  `PaperLib.PipeFlow.exists_isStationaryPipeMomentum`,
  `PaperLib.PipeFlow.exists_not_isStationaryPipeMomentum`.

## References

- A. J. Chorin and J. E. Marsden, *A Mathematical Introduction to Fluid Mechanics*, Springer,
  1979. DOI: `10.1007/978-1-4684-0082-3`.
- D. Clamond, *Efficient Resolution of the Colebrook Equation*, Industrial & Engineering Chemistry
  Research 48 (2009), no. 7, 3665–3671. DOI: `10.1021/ie801626g`.
- A. A. More, *Analytical solutions for the Colebrook and White equation and for pressure drop in
  ideal gas flow in pipes*, Chemical Engineering Science 61 (2006), no. 16, 5515–5519.
  DOI: `10.1016/j.ces.2006.04.003`.
- S. Wu, R. Z. Ríos-Mercado, E. A. Boyd, and L. R. Scott, *Model relaxations for the fuel cost
  minimization of steady-state gas pipeline networks*, Mathematical and Computer Modelling 31
  (2000), no. 2–3, 197–220. DOI: `10.1016/s0895-7177(99)00232-0`.
-/

public section

namespace PaperLib.PipeFlow

open Filter Set
open scoped Topology

/-! ### 1. Circular Pipe Kinematics and Reynolds Number -/

section Kinematics

/-- The circular cross-sectional area $A(D) = \pi D^2 / 4$ of a pipe of inner diameter `D`. -/
noncomputable def crossSectionArea (D : ℝ) : ℝ :=
  Real.pi * D ^ 2 / 4

/-- Definitional expansion of `crossSectionArea`. -/
theorem crossSectionArea_def (D : ℝ) :
    crossSectionArea D = Real.pi * D ^ 2 / 4 := by rfl

@[simp, grind =]
theorem crossSectionArea_zero : crossSectionArea 0 = 0 := by
  simp [crossSectionArea_def]

@[simp, grind =]
theorem crossSectionArea_neg (D : ℝ) : crossSectionArea (-D) = crossSectionArea D := by
  simp [crossSectionArea_def]

/-- The circular cross-sectional area is nonnegative for every diameter `D`. -/
theorem crossSectionArea_nonneg (D : ℝ) : 0 ≤ crossSectionArea D := by
  rw [crossSectionArea_def]
  positivity

/-- The circular cross-sectional area is strictly positive for positive diameter `D > 0`. -/
theorem crossSectionArea_pos {D : ℝ} (hD : 0 < D) : 0 < crossSectionArea D := by
  rw [crossSectionArea_def]
  positivity

/-- The circular cross-sectional area is nonzero for any nonzero diameter `D ≠ 0`. -/
theorem crossSectionArea_ne_zero {D : ℝ} (hD : D ≠ 0) : crossSectionArea D ≠ 0 := by
  rw [crossSectionArea_def]
  positivity

/-- Scaling the diameter by `c` scales the circular cross-sectional area by `c ^ 2`. -/
@[simp, grind =]
theorem crossSectionArea_mul (c D : ℝ) :
    crossSectionArea (c * D) = c ^ 2 * crossSectionArea D := by
  rw [crossSectionArea_def, crossSectionArea_def]
  ring

/-- The circular cross-sectional area is strictly increasing on `[0, ∞)`. -/
theorem crossSectionArea_strictMonoOn : StrictMonoOn crossSectionArea (Ici 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  rw [crossSectionArea_def, crossSectionArea_def]
  have hsq : D₁ ^ 2 < D₂ ^ 2 := by nlinarith [mem_Ici.mp hD₁, mem_Ici.mp hD₂]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- The axial mass flow rate $Q_m(\rho, v, D) = \rho v A(D)$ through a circular pipe of diameter
`D` with fluid density `ρ` and cross-sectionally averaged velocity `v`. -/
noncomputable def massFlowRate (ρ v D : ℝ) : ℝ :=
  ρ * v * crossSectionArea D

/-- Definitional expansion of `massFlowRate`. -/
theorem massFlowRate_def (ρ v D : ℝ) :
    massFlowRate ρ v D = ρ * v * crossSectionArea D := by rfl

/-- Explicit formula for `massFlowRate` in terms of `π` and `D ^ 2`. -/
theorem massFlowRate_eq (ρ v D : ℝ) :
    massFlowRate ρ v D = ρ * v * Real.pi * D ^ 2 / 4 := by
  rw [massFlowRate_def, crossSectionArea_def]
  ring

@[simp, grind =]
theorem massFlowRate_zero_vel (ρ D : ℝ) : massFlowRate ρ 0 D = 0 := by
  simp [massFlowRate_def]

@[simp, grind =]
theorem massFlowRate_neg_vel (ρ v D : ℝ) : massFlowRate ρ (-v) D = -massFlowRate ρ v D := by
  rw [massFlowRate_def, massFlowRate_def]
  ring

@[simp, grind =]
theorem massFlowRate_add_vel (ρ v₁ v₂ D : ℝ) :
    massFlowRate ρ (v₁ + v₂) D = massFlowRate ρ v₁ D + massFlowRate ρ v₂ D := by
  rw [massFlowRate_def, massFlowRate_def, massFlowRate_def]
  ring

@[simp, grind =]
theorem massFlowRate_smul_vel (c ρ v D : ℝ) :
    massFlowRate ρ (c * v) D = c * massFlowRate ρ v D := by
  rw [massFlowRate_def, massFlowRate_def]
  ring

/-- The `ℝ`-linear equivalence sending axial velocity `v` to mass flow rate `massFlowRate ρ v D`
for nonzero fluid density `ρ` and nonzero pipe diameter `D`, with explicit inverse
`Q_m ↦ 4 * Q_m / (ρ * Real.pi * D ^ 2)`. -/
noncomputable def massFlowVelocityLinearEquiv {ρ D : ℝ} (hρ : ρ ≠ 0) (hD : D ≠ 0) :
    ℝ ≃ₗ[ℝ] ℝ where
  toFun v := massFlowRate ρ v D
  invFun Q_m := 4 * Q_m / (ρ * Real.pi * D ^ 2)
  map_add' v₁ v₂ := massFlowRate_add_vel ρ v₁ v₂ D
  map_smul' c v := by
    simp only [smul_eq_mul, RingHom.id_apply]
    exact massFlowRate_smul_vel c ρ v D
  left_inv v := by
    dsimp only
    rw [massFlowRate_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  right_inv Q_m := by
    dsimp only
    rw [massFlowRate_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp

@[simp, grind =]
theorem massFlowVelocityLinearEquiv_apply {ρ D : ℝ} (hρ : ρ ≠ 0) (hD : D ≠ 0) (v : ℝ) :
    massFlowVelocityLinearEquiv hρ hD v = massFlowRate ρ v D := by rfl

@[simp, grind =]
theorem massFlowVelocityLinearEquiv_symm_apply {ρ D : ℝ} (hρ : ρ ≠ 0) (hD : D ≠ 0) (Q_m : ℝ) :
    (massFlowVelocityLinearEquiv hρ hD).symm Q_m = 4 * Q_m / (ρ * Real.pi * D ^ 2) := by rfl

/-- The pipe Reynolds number $\mathrm{Re}(Q_m, \mu, D) = 4 |Q_m| / (\pi \mu D)$ expressed in terms
of axial mass flow rate `Q_m`, dynamic viscosity `μVisc`, and pipe inner diameter `D`. -/
noncomputable def reynoldsNumber (Q_m μVisc D : ℝ) : ℝ :=
  4 * |Q_m| / (Real.pi * μVisc * D)

/-- Definitional expansion of `reynoldsNumber`. -/
theorem reynoldsNumber_def (Q_m μVisc D : ℝ) :
    reynoldsNumber Q_m μVisc D = 4 * |Q_m| / (Real.pi * μVisc * D) := by rfl

@[simp, grind =]
theorem reynoldsNumber_zero (μVisc D : ℝ) : reynoldsNumber 0 μVisc D = 0 := by
  simp [reynoldsNumber_def]

/-- The pipe Reynolds number is invariant under flow reversal `Q_m ↦ -Q_m`. -/
@[simp, grind =]
theorem reynoldsNumber_neg (Q_m μVisc D : ℝ) :
    reynoldsNumber (-Q_m) μVisc D = reynoldsNumber Q_m μVisc D := by
  simp [reynoldsNumber_def]

/-- Substituting `Q_m = massFlowRate ρ v D` with `0 < ρ` and `0 < D` recovers the velocity form
$\mathrm{Re} = \rho |v| D / \mu$. -/
theorem reynoldsNumber_massFlowRate {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) (v μVisc : ℝ) :
    reynoldsNumber (massFlowRate ρ v D) μVisc D = ρ * |v| * D / μVisc := by
  rw [reynoldsNumber_def, massFlowRate_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |ρ * v * Real.pi * D ^ 2 / 4| = ρ * |v| * Real.pi * D ^ 2 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_mul, abs_mul, abs_mul, abs_of_pos hρ, abs_of_pos hpi,
      abs_of_pos (sq_pos_of_pos hD)]
  rw [habs]
  by_cases hμ : μVisc = 0
  · simp [hμ]
  · field_simp [hpi.ne', hD.ne', hμ]

/-- The pipe Reynolds number is nonnegative when dynamic viscosity `μVisc > 0` and diameter
`D > 0`. -/
theorem reynoldsNumber_nonneg (Q_m : ℝ) {μVisc D : ℝ} (hμ : 0 < μVisc) (hD : 0 < D) :
    0 ≤ reynoldsNumber Q_m μVisc D := by
  rw [reynoldsNumber_def]
  positivity

/-- The pipe Reynolds number is strictly positive when `Q_m ≠ 0`, `μVisc > 0`, and `D > 0`. -/
theorem reynoldsNumber_pos {Q_m μVisc D : ℝ} (hQ : Q_m ≠ 0) (hμ : 0 < μVisc) (hD : 0 < D) :
    0 < reynoldsNumber Q_m μVisc D := by
  rw [reynoldsNumber_def]
  exact div_pos (mul_pos (by norm_num) (abs_pos.mpr hQ)) (mul_pos (mul_pos Real.pi_pos hμ) hD)

end Kinematics

/-! ### 2. Turbulent Friction Laws (Nikuradse and Hofer) -/

section TurbulentFriction

/-- Helper: `u ↦ (-2 * Real.logb 10 u)⁻¹ ^ 2` is strictly positive on `(0, 1)`. -/
private lemma inv_sq_neg_two_logb_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < 1 / (-2 * Real.logb 10 u) ^ 2 := by
  have hlog : Real.logb 10 u < 0 := Real.logb_neg (by norm_num) hu0 hu1
  have hpos : 0 < -2 * Real.logb 10 u := by linarith
  positivity

/-- Helper: `u ↦ 1 / (-2 * Real.logb 10 u) ^ 2` is strictly increasing on `(0, 1)`. -/
private lemma inv_sq_neg_two_logb_lt {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (h12 : u₁ < u₂) (hu₂ : u₂ < 1) :
    1 / (-2 * Real.logb 10 u₁) ^ 2 < 1 / (-2 * Real.logb 10 u₂) ^ 2 := by
  have hlog₂ : Real.logb 10 u₂ < 0 := Real.logb_neg (by norm_num) (hu₁.trans h12) hu₂
  have hlog_lt : Real.logb 10 u₁ < Real.logb 10 u₂ := Real.logb_lt_logb (by norm_num) hu₁ h12
  have ha₂ : 0 < -2 * Real.logb 10 u₂ := by linarith
  have ha_lt : -2 * Real.logb 10 u₂ < -2 * Real.logb 10 u₁ := by linarith
  have hsq : (-2 * Real.logb 10 u₂) ^ 2 < (-2 * Real.logb 10 u₁) ^ 2 := by nlinarith [ha_lt]
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos ha₂) hsq

/-- Helper: `2 < Real.log 10`. -/
private lemma two_lt_log_ten : (2 : ℝ) < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (1 : ℝ)]

/-- The Nikuradse fully-rough turbulent friction factor
$\lambda_{\mathrm{N}}(r) = (-2 \log_{10}(r / 3.71))^{-2}$ as a function of relative pipe roughness
`relRough`. -/
noncomputable def nikuradseFriction (relRough : ℝ) : ℝ :=
  1 / (-2 * Real.logb 10 (relRough / 3.71)) ^ 2

/-- Definitional expansion of `nikuradseFriction`. -/
theorem nikuradseFriction_def (relRough : ℝ) :
    nikuradseFriction relRough = 1 / (-2 * Real.logb 10 (relRough / 3.71)) ^ 2 := by rfl

/-- The Nikuradse friction factor is strictly positive for `0 < relRough < 3.71`. -/
theorem nikuradseFriction_pos {relRough : ℝ} (h0 : 0 < relRough) (h1 : relRough < 3.71) :
    0 < nikuradseFriction relRough := by
  rw [nikuradseFriction_def]
  exact inv_sq_neg_two_logb_pos (by positivity) ((div_lt_one (by norm_num)).mpr h1)

/-- The Nikuradse friction factor is strictly increasing on `(0, 3.71)`. -/
theorem nikuradseFriction_strictMonoOn :
    StrictMonoOn nikuradseFriction (Ioo 0 3.71) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [nikuradseFriction_def, nikuradseFriction_def]
  exact inv_sq_neg_two_logb_lt (div_pos hr₁.1 (by norm_num))
    (div_lt_div_of_pos_right hlt (by norm_num)) ((div_lt_one (by norm_num)).mpr hr₂.2)

/-- The inner logarithmic argument
$\alpha(r, \mathrm{Re}) = r / 3.71 + 4.518 \log_{10}(\mathrm{Re} / 7) / \mathrm{Re}$
appearing in Hofer's explicit turbulent friction correlation. -/
noncomputable def hoferInnerArg (relRough Re : ℝ) : ℝ :=
  relRough / 3.71 + 4.518 * Real.logb 10 (Re / 7) / Re

/-- Definitional expansion of `hoferInnerArg`. -/
theorem hoferInnerArg_def (relRough Re : ℝ) :
    hoferInnerArg relRough Re = relRough / 3.71 + 4.518 * Real.logb 10 (Re / 7) / Re := by rfl

/-- The Hofer inner argument strictly exceeds `relRough / 3.71` whenever `7 < Re`. -/
theorem relRough_div_lt_hoferInnerArg (relRough : ℝ) {Re : ℝ} (hRe : 7 < Re) :
    relRough / 3.71 < hoferInnerArg relRough Re := by
  rw [hoferInnerArg_def]
  have hlog : 0 < Real.logb 10 (Re / 7) := Real.logb_pos (by norm_num) (by linarith)
  have hRe_pos : 0 < Re := by linarith
  have hterm : 0 < 4.518 * Real.logb 10 (Re / 7) / Re :=
    div_pos (mul_pos (by norm_num) hlog) hRe_pos
  linarith

/-- The Hofer inner argument is strictly positive whenever `0 < relRough` and `7 < Re`. -/
theorem hoferInnerArg_pos {relRough Re : ℝ} (hr : 0 < relRough) (hRe : 7 < Re) :
    0 < hoferInnerArg relRough Re := by
  have h1 : relRough / 3.71 < hoferInnerArg relRough Re :=
    relRough_div_lt_hoferInnerArg relRough hRe
  have h0 : 0 < relRough / 3.71 := div_pos hr (by norm_num)
  linarith

/-- Uniform sub-unit upper bound on the Hofer inner argument: if `relRough ≤ 2.9` and `7 < Re`,
then `hoferInnerArg relRough Re < 1`. -/
theorem hoferInnerArg_lt_one_of_le {relRough Re : ℝ} (hr : relRough ≤ 2.9) (hRe : 7 < Re) :
    hoferInnerArg relRough Re < 1 := by
  rw [hoferInnerArg_def, Real.logb]
  have hRe_pos : 0 < Re := by linarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog10_gt : (2 : ℝ) < Real.log 10 := two_lt_log_ten
  have hlog10_pos : 0 < Real.log 10 := by linarith
  have hx_pos : 0 < Re / (7 * Real.exp 1) := by positivity
  have hlog_sub : Real.log (Re / (7 * Real.exp 1)) ≤ Re / (7 * Real.exp 1) - 1 :=
    Real.log_le_sub_one_of_pos hx_pos
  have hlog_eq : Real.log (Re / 7) = Real.log (Re / (7 * Real.exp 1)) + 1 := by
    have hdiv : Re / 7 = (Re / (7 * Real.exp 1)) * Real.exp 1 := by
      field_simp [he_pos.ne']
    rw [hdiv, Real.log_mul hx_pos.ne' he_pos.ne', Real.log_exp]
  have hlog_le : Real.log (Re / 7) ≤ Re / (7 * Real.exp 1) := by linarith
  have hdenom_gt : (28 : ℝ) < 7 * Real.exp 1 * Real.log 10 := by nlinarith
  have hfrac_le :
      4.518 * (Real.log (Re / 7) / Real.log 10) / Re ≤ 4.518 / (7 * Real.exp 1 * Real.log 10) := by
    have h1 :
        4.518 * (Real.log (Re / 7) / Real.log 10) / Re
          ≤ 4.518 * ((Re / (7 * Real.exp 1)) / Real.log 10) / Re := by
      gcongr
    have h2 :
        4.518 * ((Re / (7 * Real.exp 1)) / Real.log 10) / Re
          = 4.518 / (7 * Real.exp 1 * Real.log 10) := by
      field_simp [hRe_pos.ne', he_pos.ne', hlog10_pos.ne']
    linarith
  have hfrac_lt : 4.518 / (7 * Real.exp 1 * Real.log 10) < 4.518 / 28 := by
    gcongr
  have hr_le : relRough / 3.71 ≤ 2.9 / 3.71 := div_le_div_of_nonneg_right hr (by norm_num)
  have hnum : (2.9 : ℝ) / 3.71 + 4.518 / 28 < 1 := by norm_num
  linarith [hnum]

/-- Hofer's explicit turbulent pipe friction factor
$\lambda_{\mathrm{H}}(r, \mathrm{Re}) = (-2 \log_{10}(\alpha(r, \mathrm{Re})))^{-2}$. -/
noncomputable def hoferFriction (relRough Re : ℝ) : ℝ :=
  1 / (-2 * Real.logb 10 (hoferInnerArg relRough Re)) ^ 2

/-- Definitional expansion of `hoferFriction`. -/
theorem hoferFriction_def (relRough Re : ℝ) :
    hoferFriction relRough Re = 1 / (-2 * Real.logb 10 (hoferInnerArg relRough Re)) ^ 2 := by rfl

/-- Hofer's friction factor is strictly positive when `0 < relRough`, `7 < Re`, and
`hoferInnerArg relRough Re < 1`. -/
theorem hoferFriction_pos {relRough Re : ℝ} (hr : 0 < relRough) (hRe : 7 < Re)
    (harg : hoferInnerArg relRough Re < 1) :
    0 < hoferFriction relRough Re := by
  rw [hoferFriction_def]
  exact inv_sq_neg_two_logb_pos (hoferInnerArg_pos hr hRe) harg

/-- At any finite Reynolds number `Re > 7` with `hoferInnerArg relRough Re < 1`, Hofer's friction
factor strictly exceeds Nikuradse's fully-rough limit `nikuradseFriction relRough`. -/
theorem nikuradseFriction_lt_hoferFriction {relRough Re : ℝ} (hr : 0 < relRough) (hRe : 7 < Re)
    (harg : hoferInnerArg relRough Re < 1) :
    nikuradseFriction relRough < hoferFriction relRough Re := by
  rw [nikuradseFriction_def, hoferFriction_def]
  exact inv_sq_neg_two_logb_lt (div_pos hr (by norm_num))
    (relRough_div_lt_hoferInnerArg relRough hRe) harg

/-- Hofer's friction factor is strictly increasing in relative roughness `relRough` whenever
`0 < r₁ < r₂`, `7 < Re`, and `hoferInnerArg r₂ Re < 1`. -/
theorem hoferFriction_lt_of_relRough_lt {r₁ r₂ Re : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hRe : 7 < Re) (harg₂ : hoferInnerArg r₂ Re < 1) :
    hoferFriction r₁ Re < hoferFriction r₂ Re := by
  rw [hoferFriction_def, hoferFriction_def]
  have harg_lt : hoferInnerArg r₁ Re < hoferInnerArg r₂ Re := by
    rw [hoferInnerArg_def, hoferInnerArg_def]
    have hdiv : r₁ / 3.71 < r₂ / 3.71 := div_lt_div_of_pos_right h12 (by norm_num)
    linarith
  exact inv_sq_neg_two_logb_lt (hoferInnerArg_pos hr₁ hRe) harg_lt harg₂

/-- High-Reynolds asymptotics: for any relative roughness `relRough : ℝ`, the Hofer
inner argument converges to `relRough / 3.71` as `Re → ∞`. -/
theorem tendsto_hoferInnerArg_atTop (relRough : ℝ) :
    Tendsto (fun Re ↦ hoferInnerArg relRough Re) atTop (𝓝 (relRough / 3.71)) := by
  have hlog_div : Tendsto (fun Re : ℝ ↦ Real.log Re / Re) atTop (𝓝 0) := by
    simpa [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have hconst_div : Tendsto (fun Re : ℝ ↦ Real.log 7 / Re) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun Re : ℝ ↦ Real.log Re / Re - Real.log 7 / Re) atTop (𝓝 0) := by
    simpa using hlog_div.sub hconst_div
  have hscale :
      Tendsto (fun Re : ℝ ↦ (4.518 / Real.log 10) * (Real.log Re / Re - Real.log 7 / Re))
        atTop (𝓝 0) := by
    simpa using hsub.const_mul (4.518 / Real.log 10)
  have hterm :
      Tendsto (fun Re : ℝ ↦ 4.518 * Real.logb 10 (Re / 7) / Re) atTop (𝓝 0) := by
    refine hscale.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Re hRe
    rw [Real.logb, Real.log_div hRe.ne' (by norm_num : (7 : ℝ) ≠ 0)]
    ring
  simpa [hoferInnerArg_def] using tendsto_const_nhds.add hterm

/-- High-Reynolds limit: for every relative roughness `0 < relRough < 3.71`, Hofer's friction
factor converges to Nikuradse's fully-rough friction factor as `Re → ∞`. -/
theorem tendsto_hoferFriction_atTop {relRough : ℝ} (h0 : 0 < relRough) (h1 : relRough < 3.71) :
    Tendsto (fun Re ↦ hoferFriction relRough Re) atTop (𝓝 (nikuradseFriction relRough)) := by
  have harg : Tendsto (fun Re ↦ hoferInnerArg relRough Re) atTop (𝓝 (relRough / 3.71)) :=
    tendsto_hoferInnerArg_atTop relRough
  have hlog_cont : ContinuousAt (Real.logb 10) (relRough / 3.71) :=
    Real.continuousAt_logb (by positivity)
  have hlog :
      Tendsto (fun Re ↦ Real.logb 10 (hoferInnerArg relRough Re))
        atTop (𝓝 (Real.logb 10 (relRough / 3.71))) :=
    hlog_cont.tendsto.comp harg
  have hmul :
      Tendsto (fun Re ↦ -2 * Real.logb 10 (hoferInnerArg relRough Re))
        atTop (𝓝 (-2 * Real.logb 10 (relRough / 3.71))) :=
    hlog.const_mul (-2)
  have hsq :
      Tendsto (fun Re ↦ (-2 * Real.logb 10 (hoferInnerArg relRough Re)) ^ 2)
        atTop (𝓝 ((-2 * Real.logb 10 (relRough / 3.71)) ^ 2)) :=
    hmul.pow 2
  have hlog_neg : Real.logb 10 (relRough / 3.71) < 0 :=
    Real.logb_neg (by norm_num) (div_pos h0 (by norm_num)) ((div_lt_one (by norm_num)).mpr h1)
  have hden_ne : (-2 * Real.logb 10 (relRough / 3.71)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by linarith)
  have hdiv :
      Tendsto (fun Re ↦ (1 : ℝ) / (-2 * Real.logb 10 (hoferInnerArg relRough Re)) ^ 2)
        atTop (𝓝 ((1 : ℝ) / (-2 * Real.logb 10 (relRough / 3.71)) ^ 2)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hsq hden_ne
  simpa only [hoferFriction_def, nikuradseFriction_def] using hdiv

end TurbulentFriction

/-! ### 3. Signed Darcy–Weisbach Gradient and Stationary 1D Pipe Momentum ODE -/

section MomentumODE

/-- The signed Darcy–Weisbach friction pressure gradient
$\mathcal{G}_{\mathrm{DW}}(\lambda, D, \rho, v) = -(\lambda / (2 D)) \rho v |v|$. -/
noncomputable def darcyWeisbachGrad (lam D ρ v : ℝ) : ℝ :=
  -(lam / (2 * D)) * ρ * v * |v|

/-- Definitional expansion of `darcyWeisbachGrad`. -/
theorem darcyWeisbachGrad_def (lam D ρ v : ℝ) :
    darcyWeisbachGrad lam D ρ v = -(lam / (2 * D)) * ρ * v * |v| := by rfl

@[simp, grind =]
theorem darcyWeisbachGrad_zero_vel (lam D ρ : ℝ) : darcyWeisbachGrad lam D ρ 0 = 0 := by
  simp [darcyWeisbachGrad_def]

@[simp, grind =]
theorem darcyWeisbachGrad_zero_lam (D ρ v : ℝ) : darcyWeisbachGrad 0 D ρ v = 0 := by
  simp [darcyWeisbachGrad_def]

/-- The Darcy–Weisbach friction gradient is odd in axial velocity `v`. -/
@[simp, grind =]
theorem darcyWeisbachGrad_neg_vel (lam D ρ v : ℝ) :
    darcyWeisbachGrad lam D ρ (-v) = -darcyWeisbachGrad lam D ρ v := by
  rw [darcyWeisbachGrad_def, darcyWeisbachGrad_def, abs_neg]
  ring

/-- Positive forward flow (`v > 0`) with positive friction factor, diameter, and density produces
a strictly negative Darcy–Weisbach pressure gradient. -/
theorem darcyWeisbachGrad_neg_of_pos {lam D ρ v : ℝ} (hlam : 0 < lam) (hD : 0 < D) (hρ : 0 < ρ)
    (hv : 0 < v) :
    darcyWeisbachGrad lam D ρ v < 0 := by
  rw [darcyWeisbachGrad_def, abs_of_pos hv]
  have hpos : 0 < lam / (2 * D) * ρ * v * v := by positivity
  linarith

/-- Reversed flow (`v < 0`) with positive friction factor, diameter, and density produces a
strictly positive Darcy–Weisbach pressure gradient. -/
theorem darcyWeisbachGrad_pos_of_neg_vel {lam D ρ v : ℝ} (hlam : 0 < lam) (hD : 0 < D) (hρ : 0 < ρ)
    (hv : v < 0) :
    0 < darcyWeisbachGrad lam D ρ v := by
  have hneg := darcyWeisbachGrad_neg_of_pos hlam hD hρ (neg_pos.mpr hv)
  rw [darcyWeisbachGrad_neg_vel] at hneg
  linarith

/-- The mass-flow Darcy–Weisbach friction drop rate
$\mathcal{D}(\lambda, D, \rho, Q_m) = 8 \lambda Q_m |Q_m| / (\pi^2 D^5 \rho)$. -/
noncomputable def pipeDropRate (lam D ρ Q_m : ℝ) : ℝ :=
  8 * lam * Q_m * |Q_m| / (Real.pi ^ 2 * D ^ 5 * ρ)

/-- Definitional expansion of `pipeDropRate`. -/
theorem pipeDropRate_def (lam D ρ Q_m : ℝ) :
    pipeDropRate lam D ρ Q_m = 8 * lam * Q_m * |Q_m| / (Real.pi ^ 2 * D ^ 5 * ρ) := by rfl

@[simp, grind =]
theorem pipeDropRate_zero_flow (lam D ρ : ℝ) : pipeDropRate lam D ρ 0 = 0 := by
  simp [pipeDropRate_def]

@[simp, grind =]
theorem pipeDropRate_neg_flow (lam D ρ Q_m : ℝ) :
    pipeDropRate lam D ρ (-Q_m) = -pipeDropRate lam D ρ Q_m := by
  rw [pipeDropRate_def, pipeDropRate_def, abs_neg]
  ring

/-- The mass-flow friction drop rate is strictly positive when `lam > 0`, `D > 0`, `ρ > 0`, and
`Q_m > 0`. -/
theorem pipeDropRate_pos {lam D ρ Q_m : ℝ} (hlam : 0 < lam) (hD : 0 < D) (hρ : 0 < ρ)
    (hQ : 0 < Q_m) :
    0 < pipeDropRate lam D ρ Q_m := by
  rw [pipeDropRate_def, abs_of_pos hQ]
  positivity

/-- The mass-flow friction drop rate is strictly decreasing in pipe diameter `D > 0` (the fifth-
power diameter law): for `0 < D₁ < D₂`, `pipeDropRate lam D₂ ρ Q_m < pipeDropRate lam D₁ ρ Q_m`. -/
theorem pipeDropRate_lt_of_diameter_lt {lam D₁ D₂ ρ Q_m : ℝ} (hlam : 0 < lam) (hD₁ : 0 < D₁)
    (h12 : D₁ < D₂) (hρ : 0 < ρ) (hQ : 0 < Q_m) :
    pipeDropRate lam D₂ ρ Q_m < pipeDropRate lam D₁ ρ Q_m := by
  rw [pipeDropRate_def, pipeDropRate_def, abs_of_pos hQ]
  have hpow : D₁ ^ 5 < D₂ ^ 5 := pow_lt_pow_left₀ h12 hD₁.le (by norm_num)
  have hnum : 0 < 8 * lam * Q_m * Q_m := by positivity
  have hden₁ : 0 < Real.pi ^ 2 * D₁ ^ 5 * ρ := by positivity
  have hden_lt : Real.pi ^ 2 * D₁ ^ 5 * ρ < Real.pi ^ 2 * D₂ ^ 5 * ρ := by
    have hcoeff : 0 < Real.pi ^ 2 * ρ := by positivity
    nlinarith
  exact div_lt_div_of_pos_left hnum hden₁ hden_lt

/-- Expressing the Darcy–Weisbach friction gradient in mass-flow coordinates via
`(massFlowVelocityLinearEquiv hρ.ne' hD).symm` yields `-8 * lam * Q_m * |Q_m| / (π² D⁵ ρ)`. -/
theorem darcyWeisbachGrad_massFlowVelocityLinearEquiv_symm {ρ D : ℝ} (hρ : 0 < ρ) (hD : D ≠ 0)
    (lam Q_m : ℝ) :
    darcyWeisbachGrad lam D ρ ((massFlowVelocityLinearEquiv hρ.ne' hD).symm Q_m) =
      -8 * lam * Q_m * |Q_m| / (Real.pi ^ 2 * D ^ 5 * ρ) := by
  rw [darcyWeisbachGrad_def, massFlowVelocityLinearEquiv_symm_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |4 * Q_m / (ρ * Real.pi * D ^ 2)| = 4 * |Q_m| / (ρ * Real.pi * D ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by positivity : 0 < ρ * Real.pi * D ^ 2)]
  rw [habs]
  field_simp [hρ.ne', hD, hpi.ne']
  ring

/-- Equivalently, in mass-flow coordinates `darcyWeisbachGrad` equals `-pipeDropRate`. -/
theorem darcyWeisbachGrad_massFlowVelocityLinearEquiv_symm_eq_neg_pipeDropRate {ρ D : ℝ}
    (hρ : 0 < ρ) (hD : D ≠ 0) (lam Q_m : ℝ) :
    darcyWeisbachGrad lam D ρ ((massFlowVelocityLinearEquiv hρ.ne' hD).symm Q_m) =
      -pipeDropRate lam D ρ Q_m := by
  rw [darcyWeisbachGrad_massFlowVelocityLinearEquiv_symm hρ hD lam Q_m, pipeDropRate_def]
  ring

/-- The stationary one-dimensional circular pipe momentum ODE on `[0, L]`: pipe diameter `D` is
nonzero, length `L` is positive, and at every axial coordinate `x ∈ [0, L]` the pressure `P`,
convective momentum flux `s ↦ ρ s * v s ^ 2`, and elevation profile `h` admit derivatives within
`[0, L]` balancing friction, convection, and hydrostatics:
$$P'(x) = \mathcal{G}_{\mathrm{DW}}(\lambda, D, \rho(x), v(x)) - (\rho v^2)'(x)
  - \rho(x) g h'(x).$$ -/
def IsStationaryPipeMomentum (lam D g L : ℝ) (ρ v h P : ℝ → ℝ) : Prop :=
  D ≠ 0 ∧ 0 < L ∧
    ∀ x ∈ Icc 0 L, ∃ pDeriv convDeriv hDeriv : ℝ,
      HasDerivWithinAt P pDeriv (Icc 0 L) x ∧
      HasDerivWithinAt (fun s ↦ ρ s * v s ^ 2) convDeriv (Icc 0 L) x ∧
      HasDerivWithinAt h hDeriv (Icc 0 L) x ∧
      pDeriv = darcyWeisbachGrad lam D (ρ x) (v x) - convDeriv - ρ x * g * hDeriv

/-- Definitional characterization of `IsStationaryPipeMomentum`. -/
@[grind =]
theorem isStationaryPipeMomentum_iff (lam D g L : ℝ) (ρ v h P : ℝ → ℝ) :
    IsStationaryPipeMomentum lam D g L ρ v h P ↔
      D ≠ 0 ∧ 0 < L ∧
        ∀ x ∈ Icc 0 L, ∃ pDeriv convDeriv hDeriv : ℝ,
          HasDerivWithinAt P pDeriv (Icc 0 L) x ∧
          HasDerivWithinAt (fun s ↦ ρ s * v s ^ 2) convDeriv (Icc 0 L) x ∧
          HasDerivWithinAt h hDeriv (Icc 0 L) x ∧
          pDeriv = darcyWeisbachGrad lam D (ρ x) (v x) - convDeriv - ρ x * g * hDeriv := by
  rfl

/-- Exact integration along `[0, L]` of the stationary one-dimensional pipe momentum ODE under
constant density `ρ₀ > 0` and constant axial mass flow rate `Q_m`. -/
theorem pressure_sub_of_const_density_massFlow_on {lam D g L ρ₀ Q_m : ℝ} {ρ v h P : ℝ → ℝ}
    (hstat : IsStationaryPipeMomentum lam D g L ρ v h P)
    (hρ₀ : 0 < ρ₀)
    (hρ : ∀ x ∈ Icc 0 L, ρ x = ρ₀)
    (hQ : ∀ x ∈ Icc 0 L, massFlowRate (ρ x) (v x) D = Q_m)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    P x - P 0 =
      (-8 * lam * Q_m * |Q_m| / (Real.pi ^ 2 * D ^ 5 * ρ₀)) * x - ρ₀ * g * (h x - h 0) := by
  rcases hstat with ⟨hD, hL, hode⟩
  let v₀ : ℝ := (massFlowVelocityLinearEquiv hρ₀.ne' hD).symm Q_m
  let G₀ : ℝ := darcyWeisbachGrad lam D ρ₀ v₀
  have hv : ∀ s ∈ Icc 0 L, v s = v₀ := by
    intro s hs
    have hms : massFlowVelocityLinearEquiv hρ₀.ne' hD (v s) = Q_m := by
      rw [massFlowVelocityLinearEquiv_apply, ← hρ s hs]
      exact hQ s hs
    calc
      v s = (massFlowVelocityLinearEquiv hρ₀.ne' hD).symm
            (massFlowVelocityLinearEquiv hρ₀.ne' hD (v s)) :=
        ((massFlowVelocityLinearEquiv hρ₀.ne' hD).symm_apply_apply (v s)).symm
      _ = v₀ := by rw [hms]
  have hG₀ : G₀ = -8 * lam * Q_m * |Q_m| / (Real.pi ^ 2 * D ^ 5 * ρ₀) :=
    darcyWeisbachGrad_massFlowVelocityLinearEquiv_symm hρ₀ hD lam Q_m
  let F : ℝ → ℝ := fun s ↦ P s + ρ₀ * g * h s - G₀ * s
  have huniq : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hFderiv : ∀ s ∈ Icc 0 L, HasDerivWithinAt F 0 (Icc 0 L) s := by
    intro s hs
    obtain ⟨pDeriv, convDeriv, hDeriv, hP', hconv', hh', hbal⟩ := hode s hs
    have hconv_const : HasDerivWithinAt (fun t ↦ ρ t * v t ^ 2) 0 (Icc 0 L) s := by
      refine (hasDerivWithinAt_const s (Icc 0 L) (ρ₀ * v₀ ^ 2)).congr (fun t ht ↦ ?_) ?_
      · rw [hρ t ht, hv t ht]
      · rw [hρ s hs, hv s hs]
    have hconv0 : convDeriv = 0 := by
      have h1 := hconv'.derivWithin (huniq s hs)
      have h2 := hconv_const.derivWithin (huniq s hs)
      linarith
    have hp_val : pDeriv = G₀ - ρ₀ * g * hDeriv := by
      rw [hbal, hρ s hs, hv s hs, hconv0]
      ring
    have hF' :
        HasDerivWithinAt F (pDeriv + ρ₀ * g * hDeriv - G₀) (Icc 0 L) s := by
      have h1 : HasDerivWithinAt (fun t ↦ P t + ρ₀ * g * h t)
          (pDeriv + ρ₀ * g * hDeriv) (Icc 0 L) s :=
        hP'.add (hh'.const_mul (ρ₀ * g))
      have h2 : HasDerivWithinAt (fun t ↦ G₀ * t) G₀ (Icc 0 L) s := by
        simpa using (hasDerivWithinAt_id s (Icc 0 L)).const_mul G₀
      exact h1.sub h2
    have hzero : pDeriv + ρ₀ * g * hDeriv - G₀ = 0 := by linarith
    rwa [hzero] at hF'
  have hFdiff : DifferentiableOn ℝ F (Icc 0 L) :=
    fun s hs ↦ (hFderiv s hs).differentiableWithinAt
  have hFfderiv : ∀ s ∈ Icc 0 L, fderivWithin ℝ F (Icc 0 L) s = 0 := by
    intro s hs
    have hfd := (hFderiv s hs).hasFDerivWithinAt
    rw [hfd.fderivWithin (huniq s hs)]
    ext
    simp
  have h0mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hconst : F x = F 0 :=
    (convex_Icc 0 L).is_const_of_fderivWithin_eq_zero hFdiff hFfderiv hx h0mem
  dsimp only [F] at hconst
  rw [← hG₀]
  linarith

/-- Outlet specialization (`x = L`) of `pressure_sub_of_const_density_massFlow_on`. -/
theorem pressure_sub_of_const_density_massFlow {lam D g L ρ₀ Q_m : ℝ} {ρ v h P : ℝ → ℝ}
    (hstat : IsStationaryPipeMomentum lam D g L ρ v h P)
    (hρ₀ : 0 < ρ₀)
    (hρ : ∀ x ∈ Icc 0 L, ρ x = ρ₀)
    (hQ : ∀ x ∈ Icc 0 L, massFlowRate (ρ x) (v x) D = Q_m) :
    P L - P 0 =
      (-8 * lam * Q_m * |Q_m| / (Real.pi ^ 2 * D ^ 5 * ρ₀)) * L - ρ₀ * g * (h L - h 0) :=
  pressure_sub_of_const_density_massFlow_on hstat hρ₀ hρ hQ ⟨hstat.2.1.le, le_rfl⟩

/-- Hydrostatic dominance criterion for nonnegative mass flow `0 ≤ Q_m`: outlet pressure strictly
exceeds inlet pressure if and only if the hydrostatic gain `ρ₀ * g * (h 0 - h L)` strictly exceeds
the total Darcy–Weisbach friction drop `(8 * lam * Q_m ^ 2 / (π² D⁵ ρ₀)) * L`. -/
theorem pressure_gt_iff_hydrostatic_gt_friction {lam D g L ρ₀ Q_m : ℝ} {ρ v h P : ℝ → ℝ}
    (hstat : IsStationaryPipeMomentum lam D g L ρ v h P)
    (hρ₀ : 0 < ρ₀)
    (hρ : ∀ x ∈ Icc 0 L, ρ x = ρ₀)
    (hQ : ∀ x ∈ Icc 0 L, massFlowRate (ρ x) (v x) D = Q_m)
    (hQ_nonneg : 0 ≤ Q_m) :
    P 0 < P L ↔
      (8 * lam * Q_m ^ 2 / (Real.pi ^ 2 * D ^ 5 * ρ₀)) * L < ρ₀ * g * (h 0 - h L) := by
  have heq := pressure_sub_of_const_density_massFlow hstat hρ₀ hρ hQ
  rw [abs_of_nonneg hQ_nonneg] at heq
  have hrew :
      (-8 * lam * Q_m * Q_m / (Real.pi ^ 2 * D ^ 5 * ρ₀)) * L
        = -((8 * lam * Q_m ^ 2 / (Real.pi ^ 2 * D ^ 5 * ρ₀)) * L) := by
    ring
  rw [hrew] at heq
  constructor <;> intro hlt <;> linarith

/-- Under nonnegative friction and flow (`0 ≤ lam`, `0 < D`, `0 < g`, `0 < ρ₀`, `0 ≤ Q_m`),
a net pressure increase `P 0 < P L` along the pipe forces a strict elevation drop `h L < h 0`. -/
theorem elevation_lt_of_pressure_lt {lam D g L ρ₀ Q_m : ℝ} {ρ v h P : ℝ → ℝ}
    (hstat : IsStationaryPipeMomentum lam D g L ρ v h P)
    (hlam : 0 ≤ lam) (hD : 0 < D) (hg : 0 < g) (hρ₀ : 0 < ρ₀)
    (hρ : ∀ x ∈ Icc 0 L, ρ x = ρ₀)
    (hQ : ∀ x ∈ Icc 0 L, massFlowRate (ρ x) (v x) D = Q_m)
    (hQ_nonneg : 0 ≤ Q_m) (hP : P 0 < P L) :
    h L < h 0 := by
  have hdom := (pressure_gt_iff_hydrostatic_gt_friction hstat hρ₀ hρ hQ hQ_nonneg).mp hP
  have hL : 0 < L := hstat.2.1
  have hfric_nonneg : 0 ≤ (8 * lam * Q_m ^ 2 / (Real.pi ^ 2 * D ^ 5 * ρ₀)) * L := by
    positivity
  have hhydro_pos : 0 < ρ₀ * g * (h 0 - h L) := lt_of_le_of_lt hfric_nonneg hdom
  have hcoeff : 0 < ρ₀ * g := by positivity
  have hdiff : 0 < h 0 - h L := by nlinarith [hhydro_pos]
  linarith

/-- Along a flat pipe (`h L = h 0`) with positive friction, diameter, density, and forward mass
flow rate, the outlet pressure is strictly below the inlet pressure (`P L < P 0`). -/
theorem pressure_lt_of_flat_pipe {lam D g L ρ₀ Q_m : ℝ} {ρ v h P : ℝ → ℝ}
    (hstat : IsStationaryPipeMomentum lam D g L ρ v h P)
    (hlam : 0 < lam) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (hρ : ∀ x ∈ Icc 0 L, ρ x = ρ₀)
    (hQ : ∀ x ∈ Icc 0 L, massFlowRate (ρ x) (v x) D = Q_m)
    (hQ_pos : 0 < Q_m) (hflat : h L = h 0) :
    P L < P 0 := by
  have heq := pressure_sub_of_const_density_massFlow hstat hρ₀ hρ hQ
  rw [hflat, sub_self, mul_zero, sub_zero] at heq
  have hdrop : 0 < pipeDropRate lam D ρ₀ Q_m := pipeDropRate_pos hlam hD hρ₀ hQ_pos
  have hL : 0 < L := hstat.2.1
  have hprod : 0 < pipeDropRate lam D ρ₀ Q_m * L := mul_pos hdrop hL
  have hneg : (-8 * lam * Q_m * |Q_m| / (Real.pi ^ 2 * D ^ 5 * ρ₀)) * L =
      -(pipeDropRate lam D ρ₀ Q_m * L) := by
    rw [pipeDropRate_def]
    ring
  linarith

/-- Downstream-pinned terrain comparison: comparing a terrain-varying stationary solution `(ρ_t,
v_t, h_t, P_t)` against a flat stationary solution `(ρ_f, v_f, h_f, P_f)` with identical
parameters, constant density `ρ₀ > 0`, constant mass flow rate `Q_m`, and identical outlet
pressure `P_t L = P_f L`, the upstream pressure difference equals `ρ₀ * g * (h_t L - h_t 0)`. -/
theorem inlet_pinned_upstream_pressure_sub {lam D g L ρ₀ Q_m : ℝ}
    {ρ_t v_t h_t P_t ρ_f v_f h_f P_f : ℝ → ℝ}
    (hstat_t : IsStationaryPipeMomentum lam D g L ρ_t v_t h_t P_t)
    (hstat_f : IsStationaryPipeMomentum lam D g L ρ_f v_f h_f P_f)
    (hρ₀ : 0 < ρ₀)
    (hρ_t : ∀ x ∈ Icc 0 L, ρ_t x = ρ₀)
    (hQ_t : ∀ x ∈ Icc 0 L, massFlowRate (ρ_t x) (v_t x) D = Q_m)
    (hρ_f : ∀ x ∈ Icc 0 L, ρ_f x = ρ₀)
    (hQ_f : ∀ x ∈ Icc 0 L, massFlowRate (ρ_f x) (v_f x) D = Q_m)
    (hflat_f : h_f L = h_f 0)
    (hpin : P_t L = P_f L) :
    P_t 0 - P_f 0 = ρ₀ * g * (h_t L - h_t 0) := by
  have ht := pressure_sub_of_const_density_massFlow hstat_t hρ₀ hρ_t hQ_t
  have hf := pressure_sub_of_const_density_massFlow hstat_f hρ₀ hρ_f hQ_f
  rw [hflat_f, sub_self, mul_zero, sub_zero] at hf
  linarith

/-- Downstream-pinned terrain inequality: if `g > 0` and the terrain descends (`h_t L < h_t 0`),
then pinning the outlet pressure `P_t L = P_f L` yields a strictly lower required inlet pressure
`P_t 0 < P_f 0` than in the flat pipe. -/
theorem inlet_pinned_upstream_pressure_lt {lam D g L ρ₀ Q_m : ℝ}
    {ρ_t v_t h_t P_t ρ_f v_f h_f P_f : ℝ → ℝ}
    (hstat_t : IsStationaryPipeMomentum lam D g L ρ_t v_t h_t P_t)
    (hstat_f : IsStationaryPipeMomentum lam D g L ρ_f v_f h_f P_f)
    (hg : 0 < g) (hρ₀ : 0 < ρ₀)
    (hρ_t : ∀ x ∈ Icc 0 L, ρ_t x = ρ₀)
    (hQ_t : ∀ x ∈ Icc 0 L, massFlowRate (ρ_t x) (v_t x) D = Q_m)
    (hρ_f : ∀ x ∈ Icc 0 L, ρ_f x = ρ₀)
    (hQ_f : ∀ x ∈ Icc 0 L, massFlowRate (ρ_f x) (v_f x) D = Q_m)
    (hflat_f : h_f L = h_f 0)
    (hpin : P_t L = P_f L)
    (hdesc : h_t L < h_t 0) :
    P_t 0 < P_f 0 := by
  have hsub :=
    inlet_pinned_upstream_pressure_sub hstat_t hstat_f hρ₀ hρ_t hQ_t hρ_f hQ_f hflat_f hpin
  have hcoeff : 0 < ρ₀ * g := by positivity
  nlinarith

/-! ### 4. Nontrivial Non-Vacuity and Non-Tautology Witnesses -/

/-- Positive non-vacuity witness: there exists a nontrivial solution (with positive friction,
diameter, gravity, length, density, velocity, and non-constant linear pressure profile) satisfying
`IsStationaryPipeMomentum`. -/
theorem exists_isStationaryPipeMomentum :
    ∃ (lam D g L : ℝ) (ρ v h P : ℝ → ℝ),
      0 < lam ∧ 0 < D ∧ 0 < g ∧ 0 < L ∧
      IsStationaryPipeMomentum lam D g L ρ v h P := by
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0,
    fun x ↦ 10 + darcyWeisbachGrad 1 1 1 1 * x,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [isStationaryPipeMomentum_iff]
  refine ⟨by norm_num, by norm_num, fun x _ ↦ ?_⟩
  refine ⟨darcyWeisbachGrad 1 1 1 1, 0, 0, ?_, ?_, ?_, by ring⟩
  · have hlin :
        HasDerivWithinAt (fun y : ℝ ↦ darcyWeisbachGrad 1 1 1 1 * y)
          (darcyWeisbachGrad 1 1 1 1) (Icc 0 1) x := by
      simpa using (hasDerivWithinAt_id x (Icc 0 1)).const_mul (darcyWeisbachGrad 1 1 1 1)
    exact hlin.const_add (10 : ℝ)
  · exact hasDerivWithinAt_const x (Icc 0 1) ((1 : ℝ) * (1 : ℝ) ^ 2)
  · exact hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ)

/-- Negative non-tautology witness: a flat constant-pressure profile with positive friction,
diameter, density, and velocity fails `IsStationaryPipeMomentum`. -/
theorem exists_not_isStationaryPipeMomentum :
    ∃ (lam D g L : ℝ) (ρ v h P : ℝ → ℝ),
      0 < lam ∧ 0 < D ∧ 0 < g ∧ 0 < L ∧
      ¬ IsStationaryPipeMomentum lam D g L ρ v h P := by
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 10,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro hstat
  have hQ_pos : 0 < massFlowRate 1 1 1 := by
    rw [massFlowRate_def]
    have hA : 0 < crossSectionArea 1 := crossSectionArea_pos (by norm_num)
    linarith
  have hlt : (10 : ℝ) < 10 :=
    pressure_lt_of_flat_pipe hstat (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hQ_pos rfl
  exact lt_irrefl _ hlt

end MomentumODE

end PaperLib.PipeFlow
