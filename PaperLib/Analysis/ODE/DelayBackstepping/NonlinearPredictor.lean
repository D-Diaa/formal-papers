module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Nonlinear Volterra Predictors, Transport-Delay Cascades, and Spatial Transition Operators

This module develops general, universe-polymorphic foundations (under standard Lean axioms) for
nonlinear predictor feedback and delay-adaptive ODE--transport PDE cascades on normed and real
inner product spaces:

1. **Transport PDE and adaptive actuator shift representations**:
   the constant-delay actuator profile `ODE.transportActuator D U x t = U (t + D * (x - 1))`
   solving `D • ∂_t u = ∂_x u` with `u(1, t) = U(t)` and `u(0, t) = U(t - D)`, its `L¹` and `L²`
   change-of-variables integral identities over `[t - D, t]`, and the time-varying adaptive
   actuator estimate `ODE.adaptiveTransportActuator D_hat U x t = U (t + D_hat t * (x - 1))`
   solving `D_hat(t) • ∂_t û = (1 + D_hat'(t) * (x - 1)) • ∂_x û`.
2. **Nonlinear Volterra predictor operator (`ODE.volterraPredictor`)**:
   the Volterra predictor equation `P(s) - X - φ • ∫ θ in 0..s, f (P θ) (U θ) = 0` on `[0, 1]`,
   its canonical flow realization `ODE.volterraPredictor f X U φ`, radial closed-ball retraction
   on real inner product spaces (`1`-Lipschitz metric clamping), existence and uniqueness under
   compact-tube Lipschitz bounds, the uniform Grönwall state bound `ODE.predictorUniformBound`,
   and the joint Lipschitz continuity estimate in `(X, U, φ)` with explicit constant
   `ODE.predictorLipschitzConst`.
3. **Linearized spatial state transition operator (`ODE.spatialTransition`)**:
   the evolution family `Φ(x, y)` of `r'(x) = A(x) (r(x))` on `[0, 1]`, diagonal identity,
   spatial derivative, linearity, exponential norm bound `‖Φ(x, y) v‖ ≤ exp (M * |x - y|) * ‖v‖`,
   and the inhomogeneous variation-of-constants formula
   `r(x) = Φ(x, 0) (r 0) + ∫ y in 0..x, Φ(x, y) (b y)`.

## Main declarations

* Transport & adaptive shift profiles: `ODE.transportActuator`, `ODE.transportActuator_def`,
  `ODE.transportActuator_one`, `ODE.transportActuator_zero`, `ODE.hasDerivAt_transportActuator_x`,
  `ODE.hasDerivAt_transportActuator_t`, `ODE.transportActuator_pde_eq`,
  `ODE.integral_delay_eq_transportActuator`, `ODE.integral_sq_delay_eq_transportActuator`,
  `ODE.integral_norm_delay_eq_transportActuator`, `ODE.adaptiveTransportActuator`,
  `ODE.adaptiveTransportActuator_def`, `ODE.adaptiveTransportActuator_one`,
  `ODE.adaptiveTransportActuator_zero`, `ODE.adaptiveTransportActuator_pde_eq`.
* Volterra predictor operator: `ODE.IsVolterraPredictorOn`, `ODE.isVolterraPredictorOn_def`,
  `ODE.isVolterraPredictorOn_iff`, `ODE.volterraPredictor`, `ODE.volterraPredictor_def`,
  `ODE.volterraPredictor_zero_left`, `ODE.volterraPredictor_zero_delay`,
  `ODE.predictorUniformBound`, `ODE.predictorUniformBound_def`, `ODE.predictorXi`,
  `ODE.predictorXi_def`, `ODE.predictorLipschitzConst`, `ODE.predictorLipschitzConst_def`,
  `ODE.isVolterraPredictorOn_volterraPredictor`,
  `ODE.eqOn_volterraPredictor_of_isVolterraPredictorOn`,
  `ODE.norm_volterraPredictor_le`, `ODE.norm_volterraPredictor_sub_le`.
* Spatial transition & variation of constants: `ODE.spatialTransition`,
  `ODE.spatialTransition_def`, `ODE.spatialTransition_diag`,
  `ODE.hasDerivWithinAt_spatialTransition`, `ODE.norm_spatialTransition_le`,
  `ODE.variation_of_constants_spatialTransition`.
* Sharpness & base-case examples: `ODE.volterraPredictor_const_drift_eq`,
  `ODE.not_unique_volterraPredictor_sqrt`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContinuousMap RealInnerProductSpace

namespace ODE

/-! ### 1. Transport PDE and Adaptive Actuator Shift Profiles -/

section TransportActuator

/-- Constant-delay transport PDE profile `u(x, t) = U(t + D * (x - 1))` on `x ∈ [0, 1]`. -/
def transportActuator {F : Type*} (D : ℝ) (U : ℝ → F) (x t : ℝ) : F :=
  U (t + D * (x - 1))

theorem transportActuator_def {F : Type*} (D : ℝ) (U : ℝ → F) (x t : ℝ) :
    transportActuator D U x t = U (t + D * (x - 1)) := rfl

@[simp, grind =]
theorem transportActuator_one {F : Type*} (D : ℝ) (U : ℝ → F) (t : ℝ) :
    transportActuator D U 1 t = U t := by
  simp [transportActuator]

@[simp, grind =]
theorem transportActuator_zero {F : Type*} (D : ℝ) (U : ℝ → F) (t : ℝ) :
    transportActuator D U 0 t = U (t - D) := by
  rw [transportActuator_def]
  congr 1
  ring

/-- Spatial derivative `∂_x u(x, t) = D • U'(t + D * (x - 1))` of `ODE.transportActuator`. -/
theorem hasDerivAt_transportActuator_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D x t : ℝ} {U : ℝ → F} {U' : F} (hU : HasDerivAt U U' (t + D * (x - 1))) :
    HasDerivAt (fun ξ ↦ transportActuator D U ξ t) (D • U') x := by
  have hinner : HasDerivAt (fun ξ : ℝ ↦ t + D * (ξ - 1)) D x := by
    simpa using (((hasDerivAt_id x).sub_const 1).const_mul D).const_add t
  exact hU.scomp x hinner

/-- Temporal derivative `∂_t u(x, t) = U'(t + D * (x - 1))` of `ODE.transportActuator`. -/
theorem hasDerivAt_transportActuator_t {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D x t : ℝ} {U : ℝ → F} {U' : F} (hU : HasDerivAt U U' (t + D * (x - 1))) :
    HasDerivAt (fun τ ↦ transportActuator D U x τ) U' t := by
  have hinner : HasDerivAt (fun τ : ℝ ↦ τ + D * (x - 1)) 1 t := by
    simpa using (hasDerivAt_id t).add_const (D * (x - 1))
  exact (hU.scomp t hinner).congr_deriv (one_smul ℝ U')

/-- Transport PDE identity `D • ∂_t u(x, t) = ∂_x u(x, t)` for `ODE.transportActuator`. -/
theorem transportActuator_pde_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D x t : ℝ} {U : ℝ → F} {U' : F} (hU : HasDerivAt U U' (t + D * (x - 1))) :
    D • deriv (fun τ ↦ transportActuator D U x τ) t =
      deriv (fun ξ ↦ transportActuator D U ξ t) x := by
  rw [(hasDerivAt_transportActuator_t hU).deriv, (hasDerivAt_transportActuator_x hU).deriv]

/-- Change-of-variables identity `∫ s in (t - D)..t, g s = D • ∫ x in 0..1, g (t + D * (x - 1))`
for any `D ≠ 0`. -/
theorem integral_delay_eq_transportActuator {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : ℝ} (hD : D ≠ 0) (g : ℝ → G) (t : ℝ) :
    ∫ s in (t - D)..t, g s = D • ∫ x in (0 : ℝ)..1, g (t + D * (x - 1)) := by
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) g hD (t - D)
  have h0 : D * 0 + (t - D) = t - D := by ring
  have h1 : D * 1 + (t - D) = t := by ring
  rw [h0, h1] at hcomp
  have hcongr : (∫ x in (0 : ℝ)..1, g (t + D * (x - 1))) =
      ∫ x in (0 : ℝ)..1, g (D * x + (t - D)) :=
    intervalIntegral.integral_congr fun x _ ↦ by congr 1; ring
  rw [hcongr, hcomp, smul_smul, mul_inv_cancel₀ hD, one_smul]

/-- Delay-window `L²` norm identity `∫ s in (t - D)..t, U s ^ 2 = D * ∫ x in 0..1, u(x, t) ^ 2`
for `D ≠ 0`. -/
theorem integral_sq_delay_eq_transportActuator {D : ℝ} (hD : D ≠ 0) (U : ℝ → ℝ) (t : ℝ) :
    ∫ s in (t - D)..t, (U s) ^ 2 = D * ∫ x in (0 : ℝ)..1, (transportActuator D U x t) ^ 2 := by
  simpa [transportActuator, smul_eq_mul] using
    integral_delay_eq_transportActuator hD (fun s ↦ (U s) ^ 2) t

/-- Delay-window `L¹` norm identity `∫ s in (t - D)..t, ‖U s‖ = D * ∫ x in 0..1, ‖u(x, t)‖`
for `D ≠ 0`. -/
theorem integral_norm_delay_eq_transportActuator {F : Type*} [NormedAddCommGroup F]
    {D : ℝ} (hD : D ≠ 0) (U : ℝ → F) (t : ℝ) :
    ∫ s in (t - D)..t, ‖U s‖ = D * ∫ x in (0 : ℝ)..1, ‖transportActuator D U x t‖ := by
  simpa [transportActuator, smul_eq_mul] using
    integral_delay_eq_transportActuator hD (fun s ↦ ‖U s‖) t

/-- Time-varying adaptive actuator estimate `û(x, t) = U(t + D_hat(t) * (x - 1))`. -/
def adaptiveTransportActuator {F : Type*} (D_hat : ℝ → ℝ) (U : ℝ → F) (x t : ℝ) : F :=
  U (t + D_hat t * (x - 1))

theorem adaptiveTransportActuator_def {F : Type*} (D_hat : ℝ → ℝ) (U : ℝ → F) (x t : ℝ) :
    adaptiveTransportActuator D_hat U x t = U (t + D_hat t * (x - 1)) := rfl

@[simp, grind =]
theorem adaptiveTransportActuator_one {F : Type*} (D_hat : ℝ → ℝ) (U : ℝ → F) (t : ℝ) :
    adaptiveTransportActuator D_hat U 1 t = U t := by
  simp [adaptiveTransportActuator]

@[simp, grind =]
theorem adaptiveTransportActuator_zero {F : Type*} (D_hat : ℝ → ℝ) (U : ℝ → F) (t : ℝ) :
    adaptiveTransportActuator D_hat U 0 t = U (t - D_hat t) := by
  rw [adaptiveTransportActuator_def]
  congr 1
  ring

/-- Adaptive transport PDE identity
`D_hat(t) • ∂_t û(x, t) = (1 + D_hat'(t) * (x - 1)) • ∂_x û(x, t)`. -/
theorem adaptiveTransportActuator_pde_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D_hat : ℝ → ℝ} {D_hat' x t : ℝ} {U : ℝ → F} {U' : F}
    (hD : HasDerivAt D_hat D_hat' t) (hU : HasDerivAt U U' (t + D_hat t * (x - 1))) :
    D_hat t • deriv (fun τ ↦ adaptiveTransportActuator D_hat U x τ) t =
      (1 + D_hat' * (x - 1)) • deriv (fun ξ ↦ adaptiveTransportActuator D_hat U ξ t) x := by
  have hx : HasDerivAt (fun ξ ↦ adaptiveTransportActuator D_hat U ξ t) (D_hat t • U') x := by
    have hin : HasDerivAt (fun ξ : ℝ ↦ t + D_hat t * (ξ - 1)) (D_hat t) x := by
      simpa using (((hasDerivAt_id x).sub_const 1).const_mul (D_hat t)).const_add t
    exact hU.scomp x hin
  have ht : HasDerivAt (fun τ ↦ adaptiveTransportActuator D_hat U x τ)
      ((1 + D_hat' * (x - 1)) • U') t := by
    have hin : HasDerivAt (fun τ : ℝ ↦ τ + D_hat τ * (x - 1)) (1 + D_hat' * (x - 1)) t :=
      (hasDerivAt_id t).add (hD.mul_const (x - 1))
    exact hU.scomp t hin
  rw [ht.deriv, hx.deriv, smul_smul, smul_smul, mul_comm (D_hat t)]

end TransportActuator

/-! ### 2. Nonlinear Volterra Predictor Operator and Compact-Tube Lipschitz Continuity -/

section VolterraPredictor

/-- A curve `P : ℝ → E` solves the **Volterra predictor integral equation** on `[0, 1]` for drift
`f : E → F → E`, state `X : E`, actuator profile `U : ℝ → F`, and delay parameter `φ : ℝ` if `P` is
continuous on `[0, 1]` and `P s - X - φ • ∫ θ in 0..s, f (P θ) (U θ) = 0` for all `s ∈ [0, 1]`. -/
def IsVolterraPredictorOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → F → E) (X : E) (U : ℝ → F) (φ : ℝ) (P : ℝ → E) : Prop :=
  ContinuousOn P (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, P s - X - φ • ∫ θ in (0 : ℝ)..s, f (P θ) (U θ) = 0

theorem isVolterraPredictorOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → F → E) (X : E) (U : ℝ → F) (φ : ℝ) (P : ℝ → E) :
    IsVolterraPredictorOn f X U φ P =
      (ContinuousOn P (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, P s - X - φ • ∫ θ in (0 : ℝ)..s, f (P θ) (U θ) = 0) := rfl

@[simp, grind =]
theorem isVolterraPredictorOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → F → E} {X : E} {U : ℝ → F} {φ : ℝ} {P : ℝ → E} :
    IsVolterraPredictorOn f X U φ P ↔
      ContinuousOn P (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, P s - X - φ • ∫ θ in (0 : ℝ)..s, f (P θ) (U θ) = 0 := Iff.rfl

/-- Canonical **Volterra predictor operator** `P̆(X, U, φ)` on `[0, 1]` defined via
`ODE.nonautFlow (fun θ p ↦ φ • f p (U θ)) 0 1 0 X`. -/
noncomputable def volterraPredictor {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → F → E) (X : E) (U : ℝ → F) (φ : ℝ) : ℝ → E :=
  nonautFlow (fun θ p ↦ φ • f p (U θ)) 0 1 0 X

theorem volterraPredictor_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → F → E) (X : E) (U : ℝ → F) (φ : ℝ) :
    volterraPredictor f X U φ = nonautFlow (fun θ p ↦ φ • f p (U θ)) 0 1 0 X := rfl

@[simp, grind =]
theorem volterraPredictor_zero_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → F → E) (X : E) (U : ℝ → F) (φ : ℝ) :
    volterraPredictor f X U φ 0 = X :=
  nonautFlow_init _ ⟨le_rfl, zero_le_one⟩ X

/-- At zero delay `φ = 0`, the Volterra predictor is identically `X` on `[0, 1]`. -/
theorem volterraPredictor_zero_delay {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → F → E) (X : E) (U : ℝ → F) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    volterraPredictor f X U 0 s = X := by
  have hEq := eq_nonautFlow_of_hasDerivAt (F := fun (_ : ℝ) (_ : E) ↦ (0 : E)) (K := 0)
    ⟨le_rfl, zero_le_one⟩ continuousOn_const (fun _ _ _ _ ↦ by simp)
    (γ := fun _ ↦ X) continuousOn_const rfl (fun t _ ↦ hasDerivAt_const t X) hs
  simpa [volterraPredictor] using hEq.symm

/-- Uniform Grönwall predictor radius `exp (D_bar * C_f) * (X_bar + C_f * D_bar * U_bar)`. -/
noncomputable def predictorUniformBound (D_bar C_f X_bar U_bar : ℝ) : ℝ :=
  Real.exp (D_bar * C_f) * (X_bar + C_f * D_bar * U_bar)

theorem predictorUniformBound_def (D_bar C_f X_bar U_bar : ℝ) :
    predictorUniformBound D_bar C_f X_bar U_bar =
      Real.exp (D_bar * C_f) * (X_bar + C_f * D_bar * U_bar) := rfl

/-- Auxiliary drift bound `Ξ = C_f * (U_bar + predictorUniformBound D_bar C_f X_bar U_bar)`. -/
noncomputable def predictorXi (D_bar C_f X_bar U_bar : ℝ) : ℝ :=
  C_f * (U_bar + predictorUniformBound D_bar C_f X_bar U_bar)

theorem predictorXi_def (D_bar C_f X_bar U_bar : ℝ) :
    predictorXi D_bar C_f X_bar U_bar =
      C_f * (U_bar + predictorUniformBound D_bar C_f X_bar U_bar) := rfl

/-- Explicit joint Lipschitz constant
`C_P̆ = exp (D_bar * C_f) * max 1 (max (predictorXi D_bar C_f X_bar U_bar) (D_bar * C_f))`
of the Volterra predictor operator. -/
noncomputable def predictorLipschitzConst (D_bar C_f X_bar U_bar : ℝ) : ℝ :=
  Real.exp (D_bar * C_f) * max 1 (max (predictorXi D_bar C_f X_bar U_bar) (D_bar * C_f))

theorem predictorLipschitzConst_def (D_bar C_f X_bar U_bar : ℝ) :
    predictorLipschitzConst D_bar C_f X_bar U_bar =
      Real.exp (D_bar * C_f) * max 1 (max (predictorXi D_bar C_f X_bar U_bar) (D_bar * C_f)) :=
  rfl

private noncomputable def radialClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma radialClamp_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialClamp R x = x := by
  dsimp [radialClamp]; split_ifs; rfl

private lemma norm_radialClamp_le_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialClamp R x‖ ≤ R := by
  dsimp [radialClamp]
  split_ifs with hx
  · exact hx
  · push Not at hx
    have hpos : 0 < ‖x‖ := hR.trans_lt hx
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']

private lemma norm_radialClamp_le_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialClamp R x‖ ≤ ‖x‖ := by
  dsimp [radialClamp]
  split_ifs with hx
  · exact le_rfl
  · push Not at hx
    have hpos : 0 < ‖x‖ := hR.trans_lt hx
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']
    exact hx.le

private lemma norm_radialClamp_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x y : E) :
    ‖radialClamp R x - radialClamp R y‖ ≤ ‖x - y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  dsimp [radialClamp]
  split_ifs with hx hy hy
  · exact le_rfl
  · push Not at hy
    have hb_pos : 0 < ‖y‖ := hR.trans hy
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have h1 : ‖x - (R / ‖y‖) • y‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * (R / ‖y‖ * ⟪x, y⟫) + R ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR.le hb_pos.le), div_mul_cancel₀ R hb_pos.ne']
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [h1, h2]
    have hdiff : (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) -
        (‖x‖ ^ 2 - 2 * (R / ‖y‖ * ⟪x, y⟫) + R ^ 2) =
        (‖y‖ - R) ^ 2 + 2 * (‖y‖ - R) / ‖y‖ * (R * ‖y‖ - ⟪x, y⟫) := by
      field_simp [hb_pos.ne']
      ring
    have hR_cs : ⟪x, y⟫ ≤ R * ‖y‖ := hcs.trans (mul_le_mul_of_nonneg_right hx hb_pos.le)
    have hnonneg : 0 ≤ (‖y‖ - R) ^ 2 + 2 * (‖y‖ - R) / ‖y‖ * (R * ‖y‖ - ⟪x, y⟫) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (by linarith) hb_pos.le) (by linarith))
    linarith
  · push Not at hx
    have ha_pos : 0 < ‖x‖ := hR.trans hx
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have h1 : ‖(R / ‖x‖) • x - y‖ ^ 2 =
        R ^ 2 - 2 * (R / ‖x‖ * ⟪x, y⟫) + ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_left, starRingEnd_apply, star_trivial, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR.le ha_pos.le), div_mul_cancel₀ R ha_pos.ne']
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [h1, h2]
    have hdiff : (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) -
        (R ^ 2 - 2 * (R / ‖x‖ * ⟪x, y⟫) + ‖y‖ ^ 2) =
        (‖x‖ - R) ^ 2 + 2 * (‖x‖ - R) / ‖x‖ * (‖x‖ * R - ⟪x, y⟫) := by
      field_simp [ha_pos.ne']
      ring
    have hR_cs : ⟪x, y⟫ ≤ ‖x‖ * R := hcs.trans (mul_le_mul_of_nonneg_left hy ha_pos.le)
    have hnonneg : 0 ≤ (‖x‖ - R) ^ 2 + 2 * (‖x‖ - R) / ‖x‖ * (‖x‖ * R - ⟪x, y⟫) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (by linarith) ha_pos.le) (by linarith))
    linarith
  · push Not at hx hy
    have ha_pos : 0 < ‖x‖ := hR.trans hx
    have hb_pos : 0 < ‖y‖ := hR.trans hy
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have h1 : ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ^ 2 =
        2 * R ^ 2 - 2 * (R ^ 2 / (‖x‖ * ‖y‖) * ⟪x, y⟫) := by
      rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le ha_pos.le),
        Real.norm_of_nonneg (div_nonneg hR.le hb_pos.le), div_mul_cancel₀ R ha_pos.ne',
        div_mul_cancel₀ R hb_pos.ne']
      ring
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [h1, h2]
    have hab_gt : R ^ 2 < ‖x‖ * ‖y‖ := by nlinarith
    have hdiff : (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) -
        (2 * R ^ 2 - 2 * (R ^ 2 / (‖x‖ * ‖y‖) * ⟪x, y⟫)) =
        (‖x‖ - ‖y‖) ^ 2 +
          2 * (‖x‖ * ‖y‖ - R ^ 2) / (‖x‖ * ‖y‖) * (‖x‖ * ‖y‖ - ⟪x, y⟫) := by
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    have hnonneg : 0 ≤ (‖x‖ - ‖y‖) ^ 2 +
        2 * (‖x‖ * ‖y‖ - R ^ 2) / (‖x‖ * ‖y‖) * (‖x‖ * ‖y‖ - ⟪x, y⟫) :=
      add_nonneg (sq_nonneg _)
        (mul_nonneg (div_nonneg (by linarith) (by positivity)) (by linarith))
    linarith

private lemma gronwallBound_le_mul_exp_unit {δ K ε s : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    gronwallBound δ K ε s ≤ (δ + ε) * Real.exp (K * s) := by
  unfold gronwallBound
  split_ifs with h
  · simp only [h, zero_mul, Real.exp_zero, mul_one]
    nlinarith [hs.1, hs.2]
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
    have h1 : 1 - K * s ≤ Real.exp (-(K * s)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(K * s))
    have hexp_pos : 0 < Real.exp (K * s) := Real.exp_pos (K * s)
    have h2 : (1 - K * s) * Real.exp (K * s) ≤ 1 := by
      calc (1 - K * s) * Real.exp (K * s)
        _ ≤ Real.exp (-(K * s)) * Real.exp (K * s) :=
          mul_le_mul_of_nonneg_right h1 hexp_pos.le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by linarith
    have h4 : ε / K * (Real.exp (K * s) - 1) ≤ ε * s * Real.exp (K * s) := by
      have hm := mul_le_mul_of_nonneg_left h3 (div_nonneg hε hK_pos.le)
      have hrhs : ε / K * (K * s * Real.exp (K * s)) = ε * s * Real.exp (K * s) := by
        field_simp [hK_pos.ne']
      rwa [hrhs] at hm
    have h5 : ε * s * Real.exp (K * s) ≤ ε * Real.exp (K * s) := by
      have hεs : ε * s ≤ ε := by nlinarith [hs.2]
      exact mul_le_mul_of_nonneg_right hεs hexp_pos.le
    linarith

private lemma hasDerivAt_of_volterra_on_subinterval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    {f : E → F → E} {C_f R U_bar φ s_end : ℝ} {X : E} {U : ℝ → F} {P : ℝ → E}
    (hCf : 0 < C_f) (hs_end : s_end ∈ Icc (0 : ℝ) 1)
    (hlip : ∀ x₁ ∈ closedBall (0 : E) R, ∀ x₂ ∈ closedBall (0 : E) R,
      ∀ u₁ ∈ closedBall (0 : F) U_bar, ∀ u₂ ∈ closedBall (0 : F) U_bar,
        ‖f x₁ u₁ - f x₂ u₂‖ ≤ C_f * (‖x₁ - x₂‖ + ‖u₁ - u₂‖))
    (hU_cont : ContinuousOn U (Icc 0 1)) (hU_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ‖U s‖ ≤ U_bar)
    (hsol : IsVolterraPredictorOn f X U φ P) (hP_R : ∀ θ ∈ Icc (0 : ℝ) s_end, ‖P θ‖ ≤ R) :
    ∀ θ ∈ Ioo (0 : ℝ) s_end, HasDerivAt P (φ • f (P θ) (U θ)) θ := by
  have hf_cont : ContinuousOn (fun θ ↦ φ • f (P θ) (U θ)) (Icc 0 s_end) := by
    intro θ hθ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hθ1 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.trans hs_end.2⟩
    by_cases hφ0 : φ = 0
    · refine ⟨1, zero_lt_one, fun τ _ _ ↦ ?_⟩; simp [hφ0, hε]
    · have hφ_pos : 0 < |φ| := abs_pos.mpr hφ0
      obtain ⟨δ₁, hδ₁, hPδ⟩ := Metric.continuousWithinAt_iff.mp
        ((hsol.1.mono (Icc_subset_Icc_right hs_end.2)) θ hθ)
        (ε / (2 * (|φ| * C_f))) (by positivity)
      obtain ⟨δ₂, hδ₂, hUδ⟩ := Metric.continuousWithinAt_iff.mp
        ((hU_cont.mono (Icc_subset_Icc_right hs_end.2)) θ hθ)
        (ε / (2 * (|φ| * C_f))) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hd ↦ ?_⟩
      have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hs_end.2⟩
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hfl := hlip (P τ) (by simpa using hP_R τ hτ) (P θ) (by simpa using hP_R θ hθ)
        (U τ) (by simpa using hU_bdd τ hτ1) (U θ) (by simpa using hU_bdd θ hθ1)
      have hdP : ‖P τ - P θ‖ < ε / (2 * (|φ| * C_f)) := by
        simpa [dist_eq_norm] using hPδ hτ (hd.trans_le (min_le_left _ _))
      have hdU : ‖U τ - U θ‖ < ε / (2 * (|φ| * C_f)) := by
        simpa [dist_eq_norm] using hUδ hτ (hd.trans_le (min_le_right _ _))
      calc |φ| * ‖f (P τ) (U τ) - f (P θ) (U θ)‖
        _ ≤ |φ| * (C_f * (‖P τ - P θ‖ + ‖U τ - U θ‖)) :=
          mul_le_mul_of_nonneg_left hfl hφ_pos.le
        _ < |φ| * (C_f * (ε / (2 * (|φ| * C_f)) + ε / (2 * (|φ| * C_f)))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (add_lt_add hdP hdU) hCf) hφ_pos
        _ = ε := by field_simp [hφ_pos.ne', hCf.ne']; ring
  intro θ hθ
  let g : ℝ → E := fun r ↦ φ • f (P (projIcc 0 s_end hs_end.1 r))
    (U (projIcc 0 s_end hs_end.1 r))
  have hg_cont : Continuous g :=
    hf_cont.comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hs_end.1)))
      fun r ↦ (projIcc 0 s_end hs_end.1 r).2
  have hprim : HasDerivAt (fun r ↦ X + ∫ τ in (0 : ℝ)..r, g τ) (φ • f (P θ) (U θ)) θ := by
    simpa only [g, projIcc_of_mem hs_end.1 (Ioo_subset_Icc_self hθ)] using
      (hg_cont.integral_hasStrictDerivAt 0 θ).hasDerivAt.const_add X
  have hEq : ∀ r ∈ Icc 0 s_end, P r = X + ∫ τ in (0 : ℝ)..r, g τ := fun r hr ↦ by
    have hsol_r := sub_eq_zero.mp (hsol.2 r ⟨hr.1, hr.2.trans hs_end.2⟩)
    rw [← intervalIntegral.integral_smul] at hsol_r
    rw [eq_add_of_sub_eq' hsol_r]
    refine congrArg (X + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    have hτ_mem : τ ∈ Icc 0 s_end := uIcc_subset_Icc ⟨le_rfl, hs_end.1⟩ hr hτ
    simp only [g, projIcc_of_mem hs_end.1 hτ_mem]
  exact (hprim.hasDerivWithinAt.congr hEq (hEq θ (Ioo_subset_Icc_self hθ))).hasDerivAt
    (Icc_mem_nhds hθ.1 hθ.2)

private lemma a_priori_predictor_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F]
    {f : E → F → E} {D_bar C_f X_bar U_bar R φ : ℝ} {X : E} {U : ℝ → F} {P : ℝ → E}
    (hf0 : f 0 0 = 0) (hD_bar : 0 ≤ D_bar) (hCf : 0 < C_f) (hX_bar : 0 ≤ X_bar)
    (hU_bar : 0 ≤ U_bar)
    (hR : predictorUniformBound D_bar C_f X_bar U_bar < R)
    (hlip : ∀ x₁ ∈ closedBall (0 : E) R, ∀ x₂ ∈ closedBall (0 : E) R,
      ∀ u₁ ∈ closedBall (0 : F) U_bar, ∀ u₂ ∈ closedBall (0 : F) U_bar,
        ‖f x₁ u₁ - f x₂ u₂‖ ≤ C_f * (‖x₁ - x₂‖ + ‖u₁ - u₂‖))
    (hX : ‖X‖ ≤ X_bar) (hU_cont : ContinuousOn U (Icc 0 1))
    (hU_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ‖U s‖ ≤ U_bar) (hφ : φ ∈ Icc 0 D_bar)
    (hsol : IsVolterraPredictorOn f X U φ P) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖P s‖ ≤ predictorUniformBound D_bar C_f X_bar U_bar := by
  have hub_nn : 0 ≤ predictorUniformBound D_bar C_f X_bar U_bar := by
    dsimp [predictorUniformBound]; positivity
  have hR_pos : 0 < R := hub_nn.trans_lt hR
  have h0_mem_R : (0 : E) ∈ closedBall (0 : E) R := by simp [hR_pos.le]
  have h0_mem_U : (0 : F) ∈ closedBall (0 : F) U_bar := by simp [hU_bar]
  have hP0_eq : P 0 = X := by
    have h0 := hsol.2 0 ⟨le_rfl, zero_le_one⟩
    simp only [intervalIntegral.integral_same, smul_zero, sub_zero] at h0
    exact sub_eq_zero.mp h0
  have hstay_R : ∀ s ∈ Icc (0 : ℝ) 1, ‖P s‖ < R := by
    by_contra hexit
    push Not at hexit
    obtain ⟨s₁, hs₁, hPs₁⟩ := hexit
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | R ≤ ‖P s‖}
    have hS_closed : IsClosed S :=
      hsol.1.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let s₀ := sInf S
    have hmem : s₀ ∈ S := hS_closed.csInf_mem ⟨s₁, hs₁, hPs₁⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hP0_lt : ‖P 0‖ < R := by
      rw [hP0_eq]
      have hle_ub : X_bar ≤ predictorUniformBound D_bar C_f X_bar U_bar := by
        dsimp [predictorUniformBound]
        have h1 : 1 ≤ Real.exp (D_bar * C_f) := Real.one_le_exp (by positivity)
        nlinarith [mul_nonneg (mul_nonneg hCf.le hD_bar) hU_bar]
      exact (hX.trans hle_ub).trans_lt hR
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hmem.1.1 (fun heq ↦ by linarith [heq ▸ hmem.2])
    have hle_R_Ico : ∀ θ ∈ Ico (0 : ℝ) s₀, ‖P θ‖ ≤ R := fun θ hθ ↦ by
      by_contra hgt
      push Not at hgt
      exact (not_le_of_gt hθ.2)
        (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩
          ⟨⟨hθ.1, hθ.2.le.trans hmem.1.2⟩, hgt.le⟩)
    have hPs₀_le : ‖P s₀‖ ≤ R := by
      have hcw : ContinuousWithinAt (fun θ ↦ ‖P θ‖) (Ico 0 s₀) s₀ :=
        (hsol.1.norm s₀ hmem.1).mono (fun θ hθ ↦ ⟨hθ.1, hθ.2.le.trans hmem.1.2⟩)
      have hne : (𝓝[Ico 0 s₀] s₀).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hs₀_pos]; infer_instance
      exact le_of_tendsto hcw (eventually_nhdsWithin_of_forall hle_R_Ico)
    have hle_R_all : ∀ θ ∈ Icc (0 : ℝ) s₀, ‖P θ‖ ≤ R := fun θ hθ ↦
      hθ.2.eq_or_lt.elim (fun h ↦ h ▸ hPs₀_le) (fun hlt ↦ hle_R_Ico θ ⟨hθ.1, hlt⟩)
    have hP_deriv := hasDerivAt_of_volterra_on_subinterval hCf hmem.1 hlip hU_cont hU_bdd hsol
      hle_R_all
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0)
      (δ := X_bar) (K := D_bar * C_f) (ε := D_bar * C_f * U_bar)
      ⟨le_rfl, hs₀_pos.le⟩ (hsol.1.mono (Icc_subset_Icc_right hmem.1.2)) hP_deriv
      (hP0_eq ▸ hX) (fun θ hθ ↦ by
        have hθ1 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le.trans hmem.1.2⟩
        have hfl := hlip (P θ) (by simpa using hle_R_all θ (Ioo_subset_Icc_self hθ))
          0 h0_mem_R (U θ) (by simpa using hU_bdd θ hθ1) 0 h0_mem_U
        simp only [hf0, sub_zero] at hfl
        rw [norm_smul, Real.norm_of_nonneg hφ.1]
        have h1 : φ * ‖f (P θ) (U θ)‖ ≤ D_bar * (C_f * (‖P θ‖ + U_bar)) := by
          calc φ * ‖f (P θ) (U θ)‖
            _ ≤ D_bar * ‖f (P θ) (U θ)‖ := mul_le_mul_of_nonneg_right hφ.2 (norm_nonneg _)
            _ ≤ D_bar * (C_f * (‖P θ‖ + ‖U θ‖)) := mul_le_mul_of_nonneg_left hfl hD_bar
            _ ≤ D_bar * (C_f * (‖P θ‖ + U_bar)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (add_le_add_right (hU_bdd θ hθ1) _) hCf.le) hD_bar
        linarith) s₀ ⟨hs₀_pos.le, le_rfl⟩
    rw [sub_zero, abs_of_nonneg hs₀_pos.le] at hgr
    have hub_s₀ : gronwallBound X_bar (D_bar * C_f) (D_bar * C_f * U_bar) s₀ ≤
        predictorUniformBound D_bar C_f X_bar U_bar := by
      refine (gronwallBound_le_mul_exp_unit (by positivity) (by positivity)
        ⟨hs₀_pos.le, hmem.1.2⟩).trans ?_
      dsimp [predictorUniformBound]
      have hexp : Real.exp (D_bar * C_f * s₀) ≤ Real.exp (D_bar * C_f) :=
        Real.exp_le_exp.mpr (by nlinarith [hmem.1.2, mul_nonneg hD_bar hCf.le])
      have hfac : (X_bar + D_bar * C_f * U_bar) * Real.exp (D_bar * C_f) =
          Real.exp (D_bar * C_f) * (X_bar + C_f * D_bar * U_bar) := by ring
      rw [← hfac]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    linarith [hmem.2, hgr.trans hub_s₀]
  have hP_deriv1 := hasDerivAt_of_volterra_on_subinterval hCf ⟨zero_le_one, le_rfl⟩ hlip hU_cont
    hU_bdd hsol (fun θ hθ ↦ (hstay_R θ hθ).le)
  intro s hs
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0)
    (δ := X_bar) (K := D_bar * C_f) (ε := D_bar * C_f * U_bar)
    ⟨le_rfl, zero_le_one⟩ hsol.1 hP_deriv1 (hP0_eq ▸ hX) (fun θ hθ ↦ by
      have hθ1 : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
      have hfl := hlip (P θ) (by simpa using (hstay_R θ hθ1).le)
        0 h0_mem_R (U θ) (by simpa using hU_bdd θ hθ1) 0 h0_mem_U
      simp only [hf0, sub_zero] at hfl
      rw [norm_smul, Real.norm_of_nonneg hφ.1]
      have h1 : φ * ‖f (P θ) (U θ)‖ ≤ D_bar * (C_f * (‖P θ‖ + U_bar)) := by
        calc φ * ‖f (P θ) (U θ)‖
          _ ≤ D_bar * ‖f (P θ) (U θ)‖ := mul_le_mul_of_nonneg_right hφ.2 (norm_nonneg _)
          _ ≤ D_bar * (C_f * (‖P θ‖ + ‖U θ‖)) := mul_le_mul_of_nonneg_left hfl hD_bar
          _ ≤ D_bar * (C_f * (‖P θ‖ + U_bar)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add_right (hU_bdd θ hθ1) _) hCf.le) hD_bar
      linarith) s hs
  rw [sub_zero, abs_of_nonneg hs.1] at hgr
  refine hgr.trans ((gronwallBound_le_mul_exp_unit (by positivity) (by positivity) hs).trans ?_)
  dsimp [predictorUniformBound]
  have hexp : Real.exp (D_bar * C_f * s) ≤ Real.exp (D_bar * C_f) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.2, mul_nonneg hD_bar hCf.le])
  have hfac : (X_bar + D_bar * C_f * U_bar) * Real.exp (D_bar * C_f) =
      Real.exp (D_bar * C_f) * (X_bar + C_f * D_bar * U_bar) := by ring
  rw [← hfac]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Existence of the Volterra Predictor under Compact-Tube Lipschitz Bounds**:
on a real Hilbert space `E`, if `f 0 0 = 0` and `f` is `C_f`-Lipschitz on
`closedBall 0 R ×ˢ closedBall 0 U_bar` for `predictorUniformBound D_bar C_f X_bar U_bar < R`,
then `ODE.volterraPredictor f X U φ` solves `ODE.IsVolterraPredictorOn f X U φ`. -/
theorem isVolterraPredictorOn_volterraPredictor {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    {f : E → F → E} {D_bar C_f X_bar U_bar R φ : ℝ} {X : E} {U : ℝ → F}
    (hf0 : f 0 0 = 0) (hD_bar : 0 ≤ D_bar) (hCf : 0 < C_f) (hX_bar : 0 ≤ X_bar)
    (hU_bar : 0 ≤ U_bar)
    (hR : predictorUniformBound D_bar C_f X_bar U_bar < R)
    (hlip : ∀ x₁ ∈ closedBall (0 : E) R, ∀ x₂ ∈ closedBall (0 : E) R,
      ∀ u₁ ∈ closedBall (0 : F) U_bar, ∀ u₂ ∈ closedBall (0 : F) U_bar,
        ‖f x₁ u₁ - f x₂ u₂‖ ≤ C_f * (‖x₁ - x₂‖ + ‖u₁ - u₂‖))
    (hX : ‖X‖ ≤ X_bar) (hU_cont : ContinuousOn U (Icc 0 1))
    (hU_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ‖U s‖ ≤ U_bar) (hφ : φ ∈ Icc 0 D_bar) :
    IsVolterraPredictorOn f X U φ (volterraPredictor f X U φ) := by
  have hub_nn : 0 ≤ predictorUniformBound D_bar C_f X_bar U_bar := by
    dsimp [predictorUniformBound]; positivity
  have hR_pos : 0 < R := hub_nn.trans_lt hR
  let FR : ℝ → E → E := fun θ p ↦ φ • f (radialClamp R p) (U θ)
  have hFR_lip : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x y, ‖FR θ x - FR θ y‖ ≤ (D_bar * C_f) * ‖x - y‖ :=
    fun θ hθ x y ↦ by
      dsimp [FR]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hφ.1]
      have hfl := hlip (radialClamp R x) (by simpa using norm_radialClamp_le_radius hR_pos.le x)
        (radialClamp R y) (by simpa using norm_radialClamp_le_radius hR_pos.le y)
        (U θ) (by simpa using hU_bdd θ hθ) (U θ) (by simpa using hU_bdd θ hθ)
      simp only [sub_self, norm_zero, add_zero] at hfl
      have hcl := norm_radialClamp_sub_le hR_pos x y
      calc φ * ‖f (radialClamp R x) (U θ) - f (radialClamp R y) (U θ)‖
        _ ≤ D_bar * ‖f (radialClamp R x) (U θ) - f (radialClamp R y) (U θ)‖ :=
          mul_le_mul_of_nonneg_right hφ.2 (norm_nonneg _)
        _ ≤ D_bar * (C_f * ‖radialClamp R x - radialClamp R y‖) :=
          mul_le_mul_of_nonneg_left hfl hD_bar
        _ ≤ D_bar * (C_f * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcl hCf.le) hD_bar
        _ = (D_bar * C_f) * ‖x - y‖ := by ring
  have hFR_cont : ContinuousOn (uncurry FR) (Icc 0 1 ×ˢ univ) := by
    rintro ⟨θ, x⟩ ⟨hθ, _⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases hφ0 : φ = 0
    · refine ⟨1, zero_lt_one, fun q _ _ ↦ ?_⟩; simpa [uncurry, FR, hφ0] using hε
    · have hφ_pos : 0 < |φ| := abs_pos.mpr hφ0
      obtain ⟨δU, hδU, hUδ⟩ := Metric.continuousWithinAt_iff.mp (hU_cont θ hθ)
        (ε / (2 * (|φ| * C_f))) (by positivity)
      let δx : ℝ := ε / (2 * (|φ| * C_f))
      refine ⟨min δU δx, lt_min hδU (by positivity), fun q hq hd ↦ ?_⟩
      rw [Prod.dist_eq] at hd
      have hd1 : dist q.1 θ < δU := (le_max_left _ _).trans_lt (hd.trans_le (min_le_left _ _))
      have hd2 : dist q.2 x < δx := (le_max_right _ _).trans_lt (hd.trans_le (min_le_right _ _))
      dsimp [uncurry, FR]
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hfl := hlip (radialClamp R q.2) (by simpa using norm_radialClamp_le_radius hR_pos.le q.2)
        (radialClamp R x) (by simpa using norm_radialClamp_le_radius hR_pos.le x)
        (U q.1) (by simpa using hU_bdd q.1 hq.1) (U θ) (by simpa using hU_bdd θ hθ)
      have hcl := (norm_radialClamp_sub_le hR_pos q.2 x).trans_lt
        (by simpa [dist_eq_norm] using hd2)
      have hu := hUδ hq.1 hd1
      rw [dist_eq_norm] at hu
      calc |φ| * ‖f (radialClamp R q.2) (U q.1) - f (radialClamp R x) (U θ)‖
        _ ≤ |φ| * (C_f * (‖radialClamp R q.2 - radialClamp R x‖ + ‖U q.1 - U θ‖)) :=
          mul_le_mul_of_nonneg_left hfl hφ_pos.le
        _ < |φ| * (C_f * (δx + ε / (2 * (|φ| * C_f)))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (add_lt_add hcl hu) hCf) hφ_pos
        _ = ε := by dsimp [δx]; field_simp [hφ_pos.ne', hCf.ne']; ring
  let PR : ℝ → E := nonautFlow FR 0 1 0 X
  have hPR_cont : ContinuousOn PR (Icc 0 1) :=
    continuousOn_nonautFlow ⟨le_rfl, zero_le_one⟩ hFR_cont hFR_lip X
  have hPR_deriv : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt PR (FR θ (PR θ)) θ :=
    fun θ hθ ↦ hasDerivAt_nonautFlow ⟨le_rfl, zero_le_one⟩ hFR_cont hFR_lip X hθ
  have hPR_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖PR s‖ ≤ predictorUniformBound D_bar C_f X_bar U_bar :=
    fun s hs ↦ by
      have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0)
        (δ := X_bar) (K := D_bar * C_f) (ε := D_bar * C_f * U_bar)
        ⟨le_rfl, zero_le_one⟩ hPR_cont hPR_deriv
        (by simpa [PR, nonautFlow_init FR ⟨le_rfl, zero_le_one⟩] using hX)
        (fun θ hθ ↦ by
          have hθ1 : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
          dsimp [FR]
          rw [norm_smul, Real.norm_of_nonneg hφ.1]
          have hfl := hlip (radialClamp R (PR θ))
            (by simpa using norm_radialClamp_le_radius hR_pos.le (PR θ))
            0 (by simp [hR_pos.le]) (U θ) (by simpa using hU_bdd θ hθ1) 0 (by simp [hU_bar])
          simp only [hf0, sub_zero] at hfl
          have hcl := norm_radialClamp_le_self hR_pos.le (PR θ)
          have h1 : φ * ‖f (radialClamp R (PR θ)) (U θ)‖ ≤ D_bar * (C_f * (‖PR θ‖ + U_bar)) := by
            calc φ * ‖f (radialClamp R (PR θ)) (U θ)‖
              _ ≤ D_bar * ‖f (radialClamp R (PR θ)) (U θ)‖ :=
                mul_le_mul_of_nonneg_right hφ.2 (norm_nonneg _)
              _ ≤ D_bar * (C_f * (‖radialClamp R (PR θ)‖ + ‖U θ‖)) :=
                mul_le_mul_of_nonneg_left hfl hD_bar
              _ ≤ D_bar * (C_f * (‖PR θ‖ + U_bar)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (add_le_add hcl (hU_bdd θ hθ1)) hCf.le) hD_bar
          linarith) s hs
      rw [sub_zero, abs_of_nonneg hs.1] at hgr
      refine hgr.trans ((gronwallBound_le_mul_exp_unit (by positivity) (by positivity) hs).trans ?_)
      dsimp [predictorUniformBound]
      have hexp : Real.exp (D_bar * C_f * s) ≤ Real.exp (D_bar * C_f) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2, mul_nonneg hD_bar hCf.le])
      have hfac : (X_bar + D_bar * C_f * U_bar) * Real.exp (D_bar * C_f) =
          Real.exp (D_bar * C_f) * (X_bar + C_f * D_bar * U_bar) := by ring
      rw [← hfac]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hex : ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, γ s = X + ∫ θ in (0 : ℝ)..s, φ • f (γ θ) (U θ) := by
    refine ⟨PR, hPR_cont, fun s hs ↦ ?_⟩
    dsimp only [PR]
    rw [nonautFlow_eq_integral ⟨le_rfl, zero_le_one⟩ hFR_cont hFR_lip X hs]
    refine congrArg (X + ·) (intervalIntegral.integral_congr fun θ hθ ↦ ?_)
    have hθ1 : θ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hs hθ
    dsimp [FR]
    rw [radialClamp_of_le ((hPR_bound θ hθ1).trans hR.le)]
  rw [volterraPredictor_def, nonautFlow_def, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  refine ⟨hspec.1, fun s hs ↦ ?_⟩
  rw [hspec.2 s hs, intervalIntegral.integral_smul]
  abel

/-- **Uniqueness of the Volterra Predictor on `[0, 1]`**: any continuous solution `P` of
`ODE.IsVolterraPredictorOn f X U φ P` coincides with `ODE.volterraPredictor f X U φ` on `[0, 1]`. -/
theorem eqOn_volterraPredictor_of_isVolterraPredictorOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    {f : E → F → E} {D_bar C_f X_bar U_bar R φ : ℝ} {X : E} {U : ℝ → F} {P : ℝ → E}
    (hf0 : f 0 0 = 0) (hD_bar : 0 ≤ D_bar) (hCf : 0 < C_f) (hX_bar : 0 ≤ X_bar)
    (hU_bar : 0 ≤ U_bar)
    (hR : predictorUniformBound D_bar C_f X_bar U_bar < R)
    (hlip : ∀ x₁ ∈ closedBall (0 : E) R, ∀ x₂ ∈ closedBall (0 : E) R,
      ∀ u₁ ∈ closedBall (0 : F) U_bar, ∀ u₂ ∈ closedBall (0 : F) U_bar,
        ‖f x₁ u₁ - f x₂ u₂‖ ≤ C_f * (‖x₁ - x₂‖ + ‖u₁ - u₂‖))
    (hX : ‖X‖ ≤ X_bar) (hU_cont : ContinuousOn U (Icc 0 1))
    (hU_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ‖U s‖ ≤ U_bar) (hφ : φ ∈ Icc 0 D_bar)
    (hP : IsVolterraPredictorOn f X U φ P) :
    EqOn P (volterraPredictor f X U φ) (Icc 0 1) := by
  let Q := volterraPredictor f X U φ
  have hQ : IsVolterraPredictorOn f X U φ Q :=
    isVolterraPredictorOn_volterraPredictor hf0 hD_bar hCf hX_bar hU_bar hR hlip hX hU_cont
      hU_bdd hφ
  have hP_bdd := a_priori_predictor_bound hf0 hD_bar hCf hX_bar hU_bar hR hlip hX hU_cont hU_bdd
    hφ hP
  have hQ_bdd := a_priori_predictor_bound hf0 hD_bar hCf hX_bar hU_bar hR hlip hX hU_cont hU_bdd
    hφ hQ
  have hP_deriv := hasDerivAt_of_volterra_on_subinterval hCf ⟨zero_le_one, le_rfl⟩ hlip hU_cont
    hU_bdd hP (fun r hr ↦ (hP_bdd r hr).trans hR.le)
  have hQ_deriv := hasDerivAt_of_volterra_on_subinterval hCf ⟨zero_le_one, le_rfl⟩ hlip hU_cont
    hU_bdd hQ (fun r hr ↦ (hQ_bdd r hr).trans hR.le)
  have hP0 : P 0 = X := by
    have h0 := hP.2 0 ⟨le_rfl, zero_le_one⟩
    simp only [intervalIntegral.integral_same, smul_zero, sub_zero] at h0
    exact sub_eq_zero.mp h0
  have hQ0 : Q 0 = X := volterraPredictor_zero_left f X U φ
  intro s hs
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0)
    (f := fun τ ↦ P τ - Q τ)
    (f' := fun τ ↦ φ • f (P τ) (U τ) - φ • f (Q τ) (U τ))
    (δ := 0) (K := D_bar * C_f) (ε := 0) ⟨le_rfl, zero_le_one⟩
    (hP.1.sub hQ.1)
    (fun θ hθ ↦ (hP_deriv θ hθ).sub (hQ_deriv θ hθ))
    (by simp [hP0, hQ0])
    (fun θ hθ ↦ by
      have hθ1 : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hφ.1, add_zero]
      have hfl := hlip (P θ) (by simpa using (hP_bdd θ hθ1).trans hR.le)
        (Q θ) (by simpa using (hQ_bdd θ hθ1).trans hR.le)
        (U θ) (by simpa using hU_bdd θ hθ1) (U θ) (by simpa using hU_bdd θ hθ1)
      simp only [sub_self, norm_zero, add_zero] at hfl
      calc φ * ‖f (P θ) (U θ) - f (Q θ) (U θ)‖
        _ ≤ D_bar * ‖f (P θ) (U θ) - f (Q θ) (U θ)‖ :=
          mul_le_mul_of_nonneg_right hφ.2 (norm_nonneg _)
        _ ≤ D_bar * (C_f * ‖P θ - Q θ‖) := mul_le_mul_of_nonneg_left hfl hD_bar
        _ = (D_bar * C_f) * ‖P θ - Q θ‖ := by ring) s hs
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Uniform Grönwall Bound for `ODE.volterraPredictor` on `[0, 1]`**:
`‖volterraPredictor f X U φ s‖ ≤ predictorUniformBound D_bar C_f X_bar U_bar`. -/
theorem norm_volterraPredictor_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    {f : E → F → E} {D_bar C_f X_bar U_bar R φ : ℝ} {X : E} {U : ℝ → F}
    (hf0 : f 0 0 = 0) (hD_bar : 0 ≤ D_bar) (hCf : 0 < C_f) (hX_bar : 0 ≤ X_bar)
    (hU_bar : 0 ≤ U_bar)
    (hR : predictorUniformBound D_bar C_f X_bar U_bar < R)
    (hlip : ∀ x₁ ∈ closedBall (0 : E) R, ∀ x₂ ∈ closedBall (0 : E) R,
      ∀ u₁ ∈ closedBall (0 : F) U_bar, ∀ u₂ ∈ closedBall (0 : F) U_bar,
        ‖f x₁ u₁ - f x₂ u₂‖ ≤ C_f * (‖x₁ - x₂‖ + ‖u₁ - u₂‖))
    (hX : ‖X‖ ≤ X_bar) (hU_cont : ContinuousOn U (Icc 0 1))
    (hU_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ‖U s‖ ≤ U_bar) (hφ : φ ∈ Icc 0 D_bar)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖volterraPredictor f X U φ s‖ ≤ predictorUniformBound D_bar C_f X_bar U_bar :=
  a_priori_predictor_bound hf0 hD_bar hCf hX_bar hU_bar hR hlip hX hU_cont hU_bdd hφ
    (isVolterraPredictorOn_volterraPredictor hf0 hD_bar hCf hX_bar hU_bar hR hlip hX hU_cont
      hU_bdd hφ) s hs

/-- **Joint Lipschitz Continuity of the Volterra Predictor Operator**:
for any two input triples `(X₁, U₁, φ₁)` and `(X₂, U₂, φ₂)` in the bounded domain and any uniform
input-difference bound `‖U₁ θ - U₂ θ‖ ≤ δU` on `[0, 1]`,
`‖volterraPredictor f X₁ U₁ φ₁ s - volterraPredictor f X₂ U₂ φ₂ s‖ ≤
  predictorLipschitzConst D_bar C_f X_bar U_bar * (‖X₁ - X₂‖ + δU + |φ₁ - φ₂|)`. -/
theorem norm_volterraPredictor_sub_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    {f : E → F → E} {D_bar C_f X_bar U_bar R φ₁ φ₂ δU : ℝ} {X₁ X₂ : E} {U₁ U₂ : ℝ → F}
    (hf0 : f 0 0 = 0) (hD_bar : 0 ≤ D_bar) (hCf : 0 < C_f) (hX_bar : 0 ≤ X_bar)
    (hU_bar : 0 ≤ U_bar)
    (hR : predictorUniformBound D_bar C_f X_bar U_bar < R)
    (hlip : ∀ x₁ ∈ closedBall (0 : E) R, ∀ x₂ ∈ closedBall (0 : E) R,
      ∀ u₁ ∈ closedBall (0 : F) U_bar, ∀ u₂ ∈ closedBall (0 : F) U_bar,
        ‖f x₁ u₁ - f x₂ u₂‖ ≤ C_f * (‖x₁ - x₂‖ + ‖u₁ - u₂‖))
    (hX₁ : ‖X₁‖ ≤ X_bar) (hX₂ : ‖X₂‖ ≤ X_bar)
    (hU₁_cont : ContinuousOn U₁ (Icc 0 1)) (hU₂_cont : ContinuousOn U₂ (Icc 0 1))
    (hU₁_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ‖U₁ s‖ ≤ U_bar)
    (hU₂_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ‖U₂ s‖ ≤ U_bar)
    (hδU_nn : 0 ≤ δU) (hU_diff : ∀ s ∈ Icc (0 : ℝ) 1, ‖U₁ s - U₂ s‖ ≤ δU)
    (hφ₁ : φ₁ ∈ Icc 0 D_bar) (hφ₂ : φ₂ ∈ Icc 0 D_bar)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖volterraPredictor f X₁ U₁ φ₁ s - volterraPredictor f X₂ U₂ φ₂ s‖ ≤
      predictorLipschitzConst D_bar C_f X_bar U_bar * (‖X₁ - X₂‖ + δU + |φ₁ - φ₂|) := by
  let P₁ := volterraPredictor f X₁ U₁ φ₁
  let P₂ := volterraPredictor f X₂ U₂ φ₂
  have hsol₁ := isVolterraPredictorOn_volterraPredictor hf0 hD_bar hCf hX_bar hU_bar hR hlip hX₁
    hU₁_cont hU₁_bdd hφ₁
  have hsol₂ := isVolterraPredictorOn_volterraPredictor hf0 hD_bar hCf hX_bar hU_bar hR hlip hX₂
    hU₂_cont hU₂_bdd hφ₂
  have hbdd₁ : ∀ r ∈ Icc (0 : ℝ) 1, ‖P₁ r‖ ≤ predictorUniformBound D_bar C_f X_bar U_bar :=
    fun r hr ↦ norm_volterraPredictor_le hf0 hD_bar hCf hX_bar hU_bar hR hlip hX₁ hU₁_cont
      hU₁_bdd hφ₁ hr
  have hbdd₂ : ∀ r ∈ Icc (0 : ℝ) 1, ‖P₂ r‖ ≤ predictorUniformBound D_bar C_f X_bar U_bar :=
    fun r hr ↦ norm_volterraPredictor_le hf0 hD_bar hCf hX_bar hU_bar hR hlip hX₂ hU₂_cont
      hU₂_bdd hφ₂ hr
  have hub_nn : 0 ≤ predictorUniformBound D_bar C_f X_bar U_bar := by
    dsimp [predictorUniformBound]; positivity
  have hR_pos : 0 < R := hub_nn.trans_lt hR
  have hderiv₁ := hasDerivAt_of_volterra_on_subinterval hCf ⟨zero_le_one, le_rfl⟩ hlip hU₁_cont
    hU₁_bdd hsol₁ (fun r hr ↦ (hbdd₁ r hr).trans hR.le)
  have hderiv₂ := hasDerivAt_of_volterra_on_subinterval hCf ⟨zero_le_one, le_rfl⟩ hlip hU₂_cont
    hU₂_bdd hsol₂ (fun r hr ↦ (hbdd₂ r hr).trans hR.le)
  let Ξ := predictorXi D_bar C_f X_bar U_bar
  have hΞ_nn : 0 ≤ Ξ := by dsimp [Ξ, predictorXi]; positivity
  let ε_pert : ℝ := Ξ * |φ₁ - φ₂| + D_bar * C_f * δU
  have hε_nn : 0 ≤ ε_pert := by dsimp [ε_pert]; positivity
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0)
    (f := fun τ ↦ P₁ τ - P₂ τ)
    (f' := fun τ ↦ φ₁ • f (P₁ τ) (U₁ τ) - φ₂ • f (P₂ τ) (U₂ τ))
    (δ := ‖X₁ - X₂‖) (K := D_bar * C_f) (ε := ε_pert) ⟨le_rfl, zero_le_one⟩
    (hsol₁.1.sub hsol₂.1)
    (fun θ hθ ↦ (hderiv₁ θ hθ).sub (hderiv₂ θ hθ))
    (by simp [P₁, P₂, volterraPredictor_zero_left])
    (fun θ hθ ↦ by
      have hθ1 : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
      have hsplit' : φ₁ • f (P₁ θ) (U₁ θ) - φ₂ • f (P₂ θ) (U₂ θ) =
          (φ₁ - φ₂) • f (P₁ θ) (U₁ θ) + φ₂ • (f (P₁ θ) (U₁ θ) - f (P₂ θ) (U₂ θ)) := by
        rw [sub_smul, smul_sub]
        abel
      rw [hsplit']
      have hf1_le : ‖f (P₁ θ) (U₁ θ)‖ ≤ Ξ := by
        have hfl0 := hlip (P₁ θ) (by simpa using (hbdd₁ θ hθ1).trans hR.le)
          0 (by simp [hR_pos.le]) (U₁ θ) (by simpa using hU₁_bdd θ hθ1) 0 (by simp [hU_bar])
        simp only [hf0, sub_zero] at hfl0
        dsimp [Ξ, predictorXi]
        have hsum : ‖P₁ θ‖ + ‖U₁ θ‖ ≤ U_bar + predictorUniformBound D_bar C_f X_bar U_bar := by
          linarith [hbdd₁ θ hθ1, hU₁_bdd θ hθ1]
        exact hfl0.trans (mul_le_mul_of_nonneg_left hsum hCf.le)
      have hf12_le : ‖f (P₁ θ) (U₁ θ) - f (P₂ θ) (U₂ θ)‖ ≤
          C_f * (‖P₁ θ - P₂ θ‖ + δU) := by
        have hfl := hlip (P₁ θ) (by simpa using (hbdd₁ θ hθ1).trans hR.le)
          (P₂ θ) (by simpa using (hbdd₂ θ hθ1).trans hR.le)
          (U₁ θ) (by simpa using hU₁_bdd θ hθ1) (U₂ θ) (by simpa using hU₂_bdd θ hθ1)
        exact hfl.trans (mul_le_mul_of_nonneg_left (by linarith [hU_diff θ hθ1]) hCf.le)
      have hnorm_sum := norm_add_le ((φ₁ - φ₂) • f (P₁ θ) (U₁ θ))
        (φ₂ • (f (P₁ θ) (U₁ θ) - f (P₂ θ) (U₂ θ)))
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hφ₂.1] at hnorm_sum
      have ht1 : |φ₁ - φ₂| * ‖f (P₁ θ) (U₁ θ)‖ ≤ Ξ * |φ₁ - φ₂| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hf1_le (abs_nonneg _)
      have ht2 : φ₂ * ‖f (P₁ θ) (U₁ θ) - f (P₂ θ) (U₂ θ)‖ ≤
          D_bar * (C_f * (‖P₁ θ - P₂ θ‖ + δU)) := by
        calc φ₂ * ‖f (P₁ θ) (U₁ θ) - f (P₂ θ) (U₂ θ)‖
          _ ≤ D_bar * ‖f (P₁ θ) (U₁ θ) - f (P₂ θ) (U₂ θ)‖ :=
            mul_le_mul_of_nonneg_right hφ₂.2 (norm_nonneg _)
          _ ≤ D_bar * (C_f * (‖P₁ θ - P₂ θ‖ + δU)) :=
            mul_le_mul_of_nonneg_left hf12_le hD_bar
      dsimp [ε_pert]
      linarith) s hs
  rw [sub_zero, abs_of_nonneg hs.1] at hgr
  refine hgr.trans ((gronwallBound_le_mul_exp_unit (by positivity) hε_nn hs).trans ?_)
  dsimp [predictorLipschitzConst, ε_pert]
  let M : ℝ := max 1 (max Ξ (D_bar * C_f))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMΞ : Ξ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMD : D_bar * C_f ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsum_le : ‖X₁ - X₂‖ + (Ξ * |φ₁ - φ₂| + D_bar * C_f * δU) ≤
      M * (‖X₁ - X₂‖ + δU + |φ₁ - φ₂|) := by
    nlinarith [norm_nonneg (X₁ - X₂), abs_nonneg (φ₁ - φ₂), hδU_nn]
  have hexp_le : Real.exp (D_bar * C_f * s) ≤ Real.exp (D_bar * C_f) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.2, mul_nonneg hD_bar hCf.le])
  calc (‖X₁ - X₂‖ + (Ξ * |φ₁ - φ₂| + D_bar * C_f * δU)) * Real.exp (D_bar * C_f * s)
    _ ≤ (M * (‖X₁ - X₂‖ + δU + |φ₁ - φ₂|)) * Real.exp (D_bar * C_f) :=
      mul_le_mul hsum_le hexp_le (Real.exp_pos _).le
        (mul_nonneg (by positivity) (by positivity))
    _ = Real.exp (D_bar * C_f) * M * (‖X₁ - X₂‖ + δU + |φ₁ - φ₂|) := by ring

end VolterraPredictor

/-! ### 3. Linearized Spatial State Transition Operator and Variation of Constants -/

section SpatialTransition

/-- **Linearized Spatial State Transition Operator** `Φ(x, y) v` on `[0, 1]` solving
`∂_x (Φ(x, y) v) = A(x) (Φ(x, y) v)` with `Φ(y, y) v = v`. -/
noncomputable def spatialTransition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (x y : ℝ) (v : E) : E :=
  nonautFlow (fun s r ↦ A s r) 0 1 y v x

theorem spatialTransition_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (x y : ℝ) (v : E) :
    spatialTransition A x y v = nonautFlow (fun s r ↦ A s r) 0 1 y v x := rfl

@[simp, grind =]
theorem spatialTransition_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : E) :
    spatialTransition A x x v = v :=
  nonautFlow_init _ hx v

private lemma uncurry_clm_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Icc 0 1)) :
    ContinuousOn (uncurry fun s (r : E) ↦ A s r) (Icc 0 1 ×ˢ univ) := by
  have heval : Continuous fun p : (E →L[ℝ] E) × E ↦ p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  exact heval.comp_continuousOn
    ((hA.comp (continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set E)))
      fun p hp ↦ hp.1).prodMk continuousOn_snd)

private lemma clm_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y : E, ‖A s x - A s y‖ ≤ M * ‖x - y‖ := fun s hs x y ↦ by
  rw [← map_sub]
  exact ((A s).le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))

/-- Within-interval spatial derivative `∂_x (Φ(x, y) v) = A x (Φ(x, y) v)` on `[0, 1]`. -/
theorem hasDerivWithinAt_spatialTransition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {M x y : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (v : E) :
    HasDerivWithinAt (fun ξ ↦ spatialTransition A ξ y v)
      (A x (spatialTransition A x y v)) (Icc 0 1) x :=
  hasDerivWithinAt_nonautFlow hy (uncurry_clm_continuousOn hA) (clm_lipschitz hM) v hx

private lemma spatialTransition_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {M x y : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    spatialTransition A x y 0 = 0 := by
  have hEq := eq_nonautFlow_of_hasDerivAt hy (uncurry_clm_continuousOn hA) (clm_lipschitz hM)
    (γ := fun _ ↦ (0 : E)) continuousOn_const rfl
    (fun s _ ↦ by simpa using hasDerivAt_const s (0 : E)) hx
  exact hEq.symm

/-- Exponential norm bound `‖spatialTransition A x y v‖ ≤ exp (M * |x - y|) * ‖v‖` on `[0, 1]`. -/
theorem norm_spatialTransition_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {M x y : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (v : E) :
    ‖spatialTransition A x y v‖ ≤ Real.exp (M * |x - y|) * ‖v‖ := by
  have hd := dist_nonautFlow_self_le hy hx (uncurry_clm_continuousOn hA) (clm_lipschitz hM) v 0
  have hz : nonautFlow (fun s r ↦ A s r) 0 1 y 0 x = 0 :=
    spatialTransition_zero hA hM hx hy
  rw [dist_eq_norm, hz, sub_zero, dist_zero_right, mul_comm] at hd
  exact hd

private noncomputable def spatialTransitionCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {M x y : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := spatialTransition A x y
      map_add' := fun v w ↦ by
        have hEq := eq_nonautFlow_of_hasDerivWithinAt (x₀ := v + w) hy
          (uncurry_clm_continuousOn hA) (clm_lipschitz hM)
          (γ := fun ξ ↦ spatialTransition A ξ y v + spatialTransition A ξ y w)
          ((continuousOn_nonautFlow hy (uncurry_clm_continuousOn hA) (clm_lipschitz hM) v).add
            (continuousOn_nonautFlow hy (uncurry_clm_continuousOn hA) (clm_lipschitz hM) w))
          (by simp [spatialTransition_diag A hy])
          (fun ξ hξ ↦ by
            have hd := (hasDerivWithinAt_spatialTransition hA hM hξ hy v).add
              (hasDerivWithinAt_spatialTransition hA hM hξ hy w)
            rw [← map_add] at hd
            exact hd.congr (fun _ _ ↦ rfl) rfl) hx
        exact hEq.symm
      map_smul' := fun c v ↦ by
        have hEq := eq_nonautFlow_of_hasDerivWithinAt (x₀ := c • v) hy
          (uncurry_clm_continuousOn hA) (clm_lipschitz hM)
          (γ := fun ξ ↦ c • spatialTransition A ξ y v)
          ((continuousOn_nonautFlow hy (uncurry_clm_continuousOn hA)
            (clm_lipschitz hM) v).const_smul c)
          (by simp [spatialTransition_diag A hy])
          (fun ξ hξ ↦ by
            have hd := (hasDerivWithinAt_spatialTransition hA hM hξ hy v).const_smul c
            rw [← map_smul] at hd
            exact hd.congr (fun _ _ ↦ rfl) rfl) hx
        simp only [RingHom.id_apply]
        exact hEq.symm }
    (Real.exp (M * |x - y|))
    (fun v ↦ norm_spatialTransition_le hA hM hx hy v)

private lemma spatialTransitionCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {M x y : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (v : E) :
    spatialTransitionCLM hA hM hx hy v = spatialTransition A x y v := rfl

private lemma continuousOn_spatialTransition_vec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {v : ℝ → E} {M x : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M)
    (hv : ContinuousOn v (Icc 0 1)) (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun y ↦ spatialTransition A x y (v y)) (Icc 0 1) := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let M' : ℝ := max M 0
  have hM' : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M' := fun s hs ↦ (hM s hs).trans (le_max_left M 0)
  let L0y : E →L[ℝ] E := spatialTransitionCLM hA hM' hx hy
  have hL0y_fderiv : fderiv ℝ (fun z ↦ nonautFlow (fun s r ↦ A s r) 0 1 y z x) (v y) = L0y :=
    (L0y.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).fderiv
  have hinit_deriv : HasDerivWithinAt (fun z ↦ spatialTransition A x z (v y))
      (L0y (-A y (v y))) (Icc 0 1) y := by
    have hd := hasDerivWithinAt_nonautFlow_initTime (x := v y) hy hx (uncurry_clm_continuousOn hA)
      (clm_lipschitz hM') (L0y.differentiableAt (x := v y))
    rw [hL0y_fderiv] at hd
    exact hd
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp hinit_deriv.continuousWithinAt
    (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hv y hy)
    (ε / (2 * Real.exp M')) (div_pos hε (by positivity : 0 < 2 * Real.exp M'))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hd ↦ ?_⟩
  let Lxz : E →L[ℝ] E := spatialTransitionCLM hA hM' hx hz
  have hsplit : spatialTransition A x z (v z) - spatialTransition A x y (v y) =
      Lxz (v z - v y) + (spatialTransition A x z (v y) - spatialTransition A x y (v y)) := by
    dsimp [Lxz]
    rw [map_sub, spatialTransitionCLM_apply, spatialTransitionCLM_apply]
    abel
  rw [dist_eq_norm, hsplit]
  have hnorm1 : ‖Lxz (v z - v y)‖ < ε / 2 := by
    have hbd := norm_spatialTransition_le hA hM' hx hz (v z - v y)
    have habs : |x - z| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
    have hexp : Real.exp (M' * |x - z|) ≤ Real.exp M' :=
      Real.exp_le_exp.mpr (by nlinarith [le_max_right M 0])
    have hvz : ‖v z - v y‖ < ε / (2 * Real.exp M') := by
      simpa [dist_eq_norm] using h2 hz (hd.trans_le (min_le_right _ _))
    calc ‖Lxz (v z - v y)‖
      _ ≤ Real.exp (M' * |x - z|) * ‖v z - v y‖ := hbd
      _ ≤ Real.exp M' * ‖v z - v y‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ < Real.exp M' * (ε / (2 * Real.exp M')) := mul_lt_mul_of_pos_left hvz (Real.exp_pos M')
      _ = ε / 2 := by field_simp [(Real.exp_pos M').ne']
  have hnorm2 : ‖spatialTransition A x z (v y) - spatialTransition A x y (v y)‖ < ε / 2 := by
    simpa [dist_eq_norm] using h1 hz (hd.trans_le (min_le_left _ _))
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Inhomogeneous Variation-of-Constants Formula** for `r'(y) = A(y) (r y) + b y` on `[0, 1]`:
for every `x ∈ [0, 1]`,
`r x = spatialTransition A x 0 (r 0) + ∫ y in 0..x, spatialTransition A x y (b y)`. -/
theorem variation_of_constants_spatialTransition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {b r : ℝ → E} {M : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M)
    (hb : ContinuousOn b (Icc 0 1)) (hr_cont : ContinuousOn r (Icc 0 1))
    (hr_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt r (A y (r y) + b y) y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    r x = spatialTransition A x 0 (r 0) + ∫ y in (0 : ℝ)..x, spatialTransition A x y (b y) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  let g : ℝ → E := fun y ↦ spatialTransition A x y (r y)
  have hg_cont : ContinuousOn g (Icc 0 x) :=
    (continuousOn_spatialTransition_vec hA hM hr_cont hx).mono (Icc_subset_Icc_right hx.2)
  have hgb_cont : ContinuousOn (fun y ↦ spatialTransition A x y (b y)) (Icc 0 x) :=
    (continuousOn_spatialTransition_vec hA hM hb hx).mono (Icc_subset_Icc_right hx.2)
  have hg_deriv : ∀ y ∈ Ioo (0 : ℝ) x, HasDerivAt g (spatialTransition A x y (b y)) y :=
    fun y hy ↦ by
      have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
      have hy_cc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy1
      let M' : ℝ := max M 0
      have hM' : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ M' := fun s hs ↦ (hM s hs).trans (le_max_left M 0)
      let Φxy : E →L[ℝ] E := spatialTransitionCLM hA hM' hx hy_cc
      have heq_near : g =ᶠ[𝓝 y] fun z ↦ Φxy (spatialTransition A y z (r z)) := by
        filter_upwards [Icc_mem_nhds hy1.1 hy1.2] with z hz
        dsimp [g, Φxy]
        rw [spatialTransitionCLM_apply, spatialTransition_def, spatialTransition_def]
        exact (nonautFlow_comp hz hy_cc hx (uncurry_clm_continuousOn hA)
          (clm_lipschitz hM') (r z)).symm
      have hr_at := hr_deriv y hy1
      have hinit_at : HasDerivAt (fun z ↦ spatialTransition A y z (r y)) (-A y (r y)) y := by
        have hid_fd : HasFDerivAt (fun z ↦ nonautFlow (fun s r ↦ A s r) 0 1 y z y)
            (ContinuousLinearMap.id ℝ E) (r y) :=
          (hasFDerivAt_id (r y)).congr_of_eventuallyEq
            (Eventually.of_forall fun z ↦ nonautFlow_init (fun s r ↦ A s r) hy_cc z)
        have hd := (hasDerivWithinAt_nonautFlow_initTime (x := r y) hy_cc hy_cc
          (uncurry_clm_continuousOn hA) (clm_lipschitz hM') hid_fd.differentiableAt).hasDerivAt
          (Icc_mem_nhds hy1.1 hy1.2)
        rw [hid_fd.fderiv] at hd
        exact hd
      have hsum_deriv : HasDerivAt
          (fun z ↦ (r z - r y) + spatialTransition A y z (r y)) (b y) y := by
        refine (((hr_at.sub_const (r y)).add hinit_at).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        abel
      let rem : ℝ → E := fun z ↦ spatialTransition A y z (r z - r y) - (r z - r y)
      have hrem_deriv : HasDerivAt rem 0 y := by
        rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
        intro c hc
        have hr_tend : Tendsto (fun z ↦ ‖r z - r y‖) (𝓝 y) (𝓝 0) := by
          simpa [sub_self] using
            ((hr_at.continuousAt.sub (continuousAt_const (y := r y))).norm).tendsto
        have hpos_den : 0 < M' * Real.exp M' + 1 := by positivity
        filter_upwards [Icc_mem_nhds hy1.1 hy1.2,
          hr_tend.eventually (Iio_mem_nhds (div_pos hc hpos_den))] with z hz hrz
        have hrem_y : rem y = 0 := by simp [rem, spatialTransition_diag A hy_cc]
        rw [hrem_y, sub_zero, smul_zero, sub_zero]
        have heq_int : rem z = ∫ s in z..y, A s (spatialTransition A s z (r z - r y)) := by
          dsimp [rem]
          rw [spatialTransition_def,
            nonautFlow_eq_integral hz (uncurry_clm_continuousOn hA) (clm_lipschitz hM')
              (r z - r y) hy_cc,
            add_sub_cancel_left]
          rfl
        rw [heq_int]
        have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := y)
          (C := M' * Real.exp M' * ‖r z - r y‖) fun s hs ↦ by
            have hs_cc : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hz hy_cc (uIoc_subset_uIcc hs)
            have h1 := (A s).le_opNorm (spatialTransition A s z (r z - r y))
            have h2 := norm_spatialTransition_le hA hM' hs_cc hz (r z - r y)
            have habs : |s - z| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [hs_cc.1, hs_cc.2, hz.1, hz.2]
            have hexp : Real.exp (M' * |s - z|) ≤ Real.exp M' :=
              Real.exp_le_exp.mpr (by nlinarith [le_max_right M 0])
            calc ‖A s (spatialTransition A s z (r z - r y))‖
              _ ≤ ‖A s‖ * ‖spatialTransition A s z (r z - r y)‖ := h1
              _ ≤ M' * (Real.exp M' * ‖r z - r y‖) :=
                mul_le_mul (hM' s hs_cc)
                  (h2.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)))
                  (norm_nonneg _) (le_max_right M 0)
              _ = M' * Real.exp M' * ‖r z - r y‖ := by ring
        have hsmall : M' * Real.exp M' * ‖r z - r y‖ ≤ c := by
          have hlt : ‖r z - r y‖ < c / (M' * Real.exp M' + 1) := hrz
          have hle1 : M' * Real.exp M' ≤ M' * Real.exp M' + 1 := by linarith
          calc M' * Real.exp M' * ‖r z - r y‖
            _ ≤ (M' * Real.exp M' + 1) * (c / (M' * Real.exp M' + 1)) :=
              mul_le_mul hle1 hlt.le (norm_nonneg _) hpos_den.le
            _ = c := mul_div_cancel₀ c hpos_den.ne'
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hnorm_int.trans (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _))
      have hinner_eq : ∀ᶠ z in 𝓝 y,
          spatialTransition A y z (r z) =
            ((r z - r y) + spatialTransition A y z (r y)) + rem z := by
        filter_upwards [Icc_mem_nhds hy1.1 hy1.2] with z hz
        dsimp [rem]
        let Lyz : E →L[ℝ] E := spatialTransitionCLM hA hM' hy_cc hz
        have hlin : spatialTransition A y z (r z - r y) =
            spatialTransition A y z (r z) - spatialTransition A y z (r y) := by
          simpa [Lyz, spatialTransitionCLM_apply] using map_sub Lyz (r z) (r y)
        rw [hlin]
        abel
      have hinner : HasDerivAt (fun z ↦ spatialTransition A y z (r z)) (b y) y := by
        simpa only [add_zero] using (hsum_deriv.add hrem_deriv).congr_of_eventuallyEq hinner_eq
      have hcomp := Φxy.hasFDerivAt.comp_hasDerivAt y hinner
      simpa [Φxy, spatialTransitionCLM_apply] using hcomp.congr_of_eventuallyEq heq_near
  have hint : ∫ y in (0 : ℝ)..x, spatialTransition A x y (b y) = g x - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_pos.le hg_cont hg_deriv
      (hgb_cont.mono (uIcc_of_le hx_pos.le ▸ Subset.rfl)).intervalIntegrable
  have hgx : g x = r x := by dsimp [g]; exact spatialTransition_diag A hx (r x)
  rw [hint, hgx]
  dsimp [g]
  abel

end SpatialTransition

/-! ### 4. Constant-Drift Base Case and Non-Lipschitz Sharpness -/

section Examples

/-- **Constant-Drift Exact Formula**: for a constant vector field `f x u = v₀`,
`ODE.volterraPredictor (fun _ _ ↦ v₀) X U φ s = X + (φ * s) • v₀` for all `s ∈ [0, 1]`. -/
theorem volterraPredictor_const_drift_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v₀ X : E) (U : ℝ → F) (φ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    volterraPredictor (fun _ _ ↦ v₀) X U φ s = X + (φ * s) • v₀ := by
  have hEq := eq_nonautFlow_of_hasDerivAt (F := fun (_ : ℝ) (_ : E) ↦ φ • v₀) (K := 0)
    ⟨le_rfl, zero_le_one⟩ continuousOn_const (fun _ _ _ _ ↦ by simp)
    (γ := fun r ↦ X + (φ * r) • v₀)
    (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).smul continuousOn_const))
    (by simp : X + (φ * 0) • v₀ = X)
    (fun t _ ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ φ * r) φ t := by
        simpa using (hasDerivAt_id t).const_mul φ
      simpa using (hd.smul_const v₀).const_add X) hs
  simpa [volterraPredictor] using hEq.symm

/-- **Non-Lipschitz Non-Uniqueness Sharpness**: for the continuous non-Lipschitz scalar drift
`f(x, u) = 2 * √|x|` at `X = 0`, `U = 0`, and `φ = 1`, both `P₀(s) = 0` and `P₁(s) = s ^ 2` solve
`ODE.IsVolterraPredictorOn` on `[0, 1]` with `P₀ 1 ≠ P₁ 1`. -/
theorem not_unique_volterraPredictor_sqrt :
    ∃ (f : ℝ → ℝ → ℝ) (P₀ P₁ : ℝ → ℝ),
      Continuous (uncurry f) ∧ f 0 0 = 0 ∧
      IsVolterraPredictorOn f 0 (fun _ ↦ 0) 1 P₀ ∧
      IsVolterraPredictorOn f 0 (fun _ ↦ 0) 1 P₁ ∧
      P₀ 1 ≠ P₁ 1 := by
  refine ⟨fun x _ ↦ 2 * Real.sqrt |x|, fun _ ↦ 0, fun s ↦ s ^ 2, ?_, by simp, ?_, ?_, ?_⟩
  · exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp continuous_fst))
  · refine ⟨continuousOn_const, fun s _ ↦ ?_⟩
    simp
  · refine ⟨continuousOn_id.pow 2, fun s hs ↦ ?_⟩
    have hint : ∫ θ in (0 : ℝ)..s, 2 * Real.sqrt |θ ^ 2| = s ^ 2 := by
      have hcongr : (∫ θ in (0 : ℝ)..s, 2 * Real.sqrt |θ ^ 2|) = ∫ θ in (0 : ℝ)..s, 2 * θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        have hθ_nn : 0 ≤ θ := (uIcc_of_le hs.1 ▸ hθ).1
        rw [abs_of_nonneg (sq_nonneg θ), Real.sqrt_sq hθ_nn]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
        (f := fun θ : ℝ ↦ θ ^ 2) (f' := fun θ : ℝ ↦ 2 * θ)
        (fun θ _ ↦ by simpa using hasDerivAt_pow 2 θ)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
      linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
    simp only [sub_zero, one_smul]
    rw [hint, sub_self]
  · norm_num

end Examples

end ODE
