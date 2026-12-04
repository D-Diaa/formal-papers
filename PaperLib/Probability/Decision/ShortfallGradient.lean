/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First-Order Envelope Gradients of Expected Shortfall

This module establishes the first-order envelope differentiability of Expected Shortfall
($\mathrm{CVaR}$) via the Rockafellar–Uryasev auxiliary function, $L^\infty$-stability of
Value-at-Risk ($\mathrm{VaR}$), and uniform norm and threshold Lipschitz bounds for the associated
gradient field on Hilbert spaces.

All declarations are proved using only standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.ruAuxFun`: parametric Rockafellar–Uryasev auxiliary function on a
  probability space.
* `PaperLib.ProbabilityTheory.ruGradField`: threshold-truncated Bochner expectation gradient field
  associated with `PaperLib.ProbabilityTheory.ruAuxFun`.

## Main results

* `PaperLib.ProbabilityTheory.ruAuxFun_eq_rockafellarUryasevObj`: bridge between
  `PaperLib.ProbabilityTheory.ruAuxFun` and `ProbabilityTheory.rockafellarUryasevObj`.
* `PaperLib.ProbabilityTheory.abs_valueAtRisk_map_sub_le`: $1$-Lipschitz $L^\infty$-perturbation
  stability of `ProbabilityTheory.valueAtRisk` under `P`-almost-everywhere bounds.
* `PaperLib.ProbabilityTheory.hasGradientAt_ruAuxFun`: Fréchet gradient of
  `PaperLib.ProbabilityTheory.ruAuxFun` at non-atomic threshold values.
* `PaperLib.ProbabilityTheory.hasGradientAt_expectedShortfall_eq_ruGradField`,
  `PaperLib.ProbabilityTheory.hasGradientAt_expectedShortfall_zero`: first-order envelope gradient
  of `x ↦ expectedShortfall (P.map (J x)) (1 - α)` for `α ∈ Set.Ioo 0 1` and at the risk-neutral
  endpoint `α = 1` (`1 - α = 0`).
* `PaperLib.ProbabilityTheory.norm_ruGradField_le`,
  `PaperLib.ProbabilityTheory.norm_ruGradField_sub_le`: uniform norm bound `G / α` and
  `(G * L_g / α)`-Lipschitz regularity in the threshold `v` under Lipschitz CDFs.

## References

* R. T. Rockafellar and S. Uryasev, *Optimization of conditional value-at-risk*, Journal of Risk
  2(3) (2000), 21–41, doi:10.21314/JOR.2000.038.
* R. T. Rockafellar and S. Uryasev, *Conditional value-at-risk for general loss distributions*,
  Journal of Banking & Finance 26(7) (2002), 1443–1471, doi:10.1016/S0378-4266(02)00271-6.
* L. J. Hong and G. Liu, *Simulating sensitivities of conditional value at risk*, Management
  Science 55(2) (2009), 281–293, doi:10.1287/mnsc.1080.0943.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming: Modeling and
  Theory*, SIAM, 2009, doi:10.1137/1.9780898718751.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### First-Order Envelope Gradients of Expected Shortfall -/

section RockafellarUryasevAux

/-- Rockafellar–Uryasev auxiliary function
`ruAuxFun P α J x v = v + α⁻¹ * ∫ ω, max (J x ω - v) 0 ∂P`. -/
def ruAuxFun {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (J : E → Ω → ℝ) (x : E) (v : ℝ) : ℝ :=
  v + α⁻¹ * ∫ ω, max (J x ω - v) 0 ∂P

/-- Definitional equality for `PaperLib.ProbabilityTheory.ruAuxFun`. -/
lemma ruAuxFun_def {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (J : E → Ω → ℝ) :
    ruAuxFun P α J = fun x v ↦ v + α⁻¹ * ∫ ω, max (J x ω - v) 0 ∂P := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.ruAuxFun`. -/
@[simp, grind =] lemma ruAuxFun_apply {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (J : E → Ω → ℝ) (x : E) (v : ℝ) :
    ruAuxFun P α J x v = v + α⁻¹ * ∫ ω, max (J x ω - v) 0 ∂P := by rfl

/-- Bridge expressing `PaperLib.ProbabilityTheory.ruAuxFun` via
`ProbabilityTheory.rockafellarUryasevObj`. -/
theorem ruAuxFun_eq_rockafellarUryasevObj {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {J : E → Ω → ℝ} {x : E} (hJ : AEMeasurable (J x) P) (v : ℝ) :
    ruAuxFun P α J x v = rockafellarUryasevObj (P.map (J x)) (1 - α) v := by
  rw [ruAuxFun_apply, rockafellarUryasevObj_apply, sub_sub_cancel,
    integral_map hJ (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Rockafellar–Uryasev gradient field
`ruGradField P α J gradJ x v = α⁻¹ • ∫ ω, (if v ≤ J x ω then gradJ x ω else 0) ∂P`. -/
def ruGradField {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (J : E → Ω → ℝ) (gradJ : E → Ω → E) (x : E) (v : ℝ) : E :=
  α⁻¹ • ∫ ω, (if v ≤ J x ω then gradJ x ω else 0) ∂P

/-- Definitional equality for `PaperLib.ProbabilityTheory.ruGradField`. -/
lemma ruGradField_def {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (J : E → Ω → ℝ) (gradJ : E → Ω → E) :
    ruGradField P α J gradJ =
      fun x v ↦ α⁻¹ • ∫ ω, (if v ≤ J x ω then gradJ x ω else 0) ∂P := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.ruGradField`. -/
@[simp, grind =] lemma ruGradField_apply {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (J : E → Ω → ℝ) (gradJ : E → Ω → E)
    (x : E) (v : ℝ) :
    ruGradField P α J gradJ x v = α⁻¹ • ∫ ω, (if v ≤ J x ω then gradJ x ω else 0) ∂P := by rfl

end RockafellarUryasevAux

section ValueAtRiskStability

private lemma cdf_map_sub_le_cdf_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {C : ℝ}
    (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω + C) (t : ℝ) :
    cdf (P.map Y) (t - C) ≤ cdf (P.map X) t := by
  rw [Measure.cdf_map P Y hY, Measure.cdf_map P X hX, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hXY] with ω hω hYω
  simp only [Set.mem_preimage, Set.mem_Iic] at hYω ⊢
  linarith

private lemma valueAtRisk_map_le_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {C : ℝ}
    (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω + C) :
    valueAtRisk (P.map X) β ≤ valueAtRisk (P.map Y) β + C := by
  rw [valueAtRisk_apply, valueAtRisk_apply, Measure.quantile_le_iff _ hβ.1 hβ.2]
  have h1 : β ≤ cdf (P.map Y) ((P.map Y).quantile β) := Measure.le_cdf_quantile (P.map Y) hβ.2
  have h2 := cdf_map_sub_le_cdf_map P hX hY hXY ((P.map Y).quantile β + C)
  rw [add_sub_cancel_right] at h2
  exact h1.trans h2

/-- **`L^∞`-stability of `valueAtRisk`**: if `X` and `Y` are `AEMeasurable` with
`|X ω - Y ω| ≤ C` for `P`-almost every `ω` on a probability space and `β ∈ Set.Ioo 0 1`, then
`|valueAtRisk (P.map X) β - valueAtRisk (P.map Y) β| ≤ C`. -/
theorem abs_valueAtRisk_map_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {C : ℝ}
    (hXY : ∀ᵐ ω ∂P, |X ω - Y ω| ≤ C) :
    |valueAtRisk (P.map X) β - valueAtRisk (P.map Y) β| ≤ C := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := valueAtRisk_map_le_add P hβ hX hY (by
      filter_upwards [hXY] with ω hω
      linarith [(abs_sub_le_iff.mp hω).1])
    linarith
  · have h2 := valueAtRisk_map_le_add P hβ hY hX (by
      filter_upwards [hXY] with ω hω
      linarith [(abs_sub_le_iff.mp hω).2])
    linarith

end ValueAtRiskStability

section CVaRGradientTheorems

private lemma abs_sub_le_of_ball_hasGradientAt {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J : E → Ω → ℝ} {gradJ : E → Ω → E} {x₀ : E} {r G : ℝ} {ω : Ω}
    (hJ_grad : ∀ x ∈ Metric.ball x₀ r, HasGradientAt (fun y ↦ J y ω) (gradJ x ω) x)
    (hJ_bdd : ∀ x ∈ Metric.ball x₀ r, ‖gradJ x ω‖ ≤ G)
    {x y : E} (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    |J y ω - J x ω| ≤ G * ‖y - x‖ := by
  simpa only [Real.norm_eq_abs] using
    (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hJ_grad z hz).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ by
        rw [(InnerProductSpace.toDual ℝ E).norm_map]
        exact hJ_bdd z hz)
      hx hy

private lemma integrable_of_ball_hasGradientAt {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {J : E → Ω → ℝ} {gradJ : E → Ω → E} {x₀ : E} {r G : ℝ}
    (hr : 0 < r)
    (hJ_grad : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, HasGradientAt (fun y ↦ J y ω) (gradJ x ω) x)
    (hJ_bdd : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, ‖gradJ x ω‖ ≤ G)
    (hJ_meas : ∀ x ∈ Metric.ball x₀ r, Measurable (J x))
    (hJ_int : Integrable (J x₀) P)
    {x : E} (hx : x ∈ Metric.ball x₀ r) : Integrable (J x) P := by
  refine (hJ_int.norm.add (integrable_const (G * ‖x - x₀‖))).mono'
    (hJ_meas x hx).aestronglyMeasurable ?_
  filter_upwards [hJ_grad, hJ_bdd] with ω hgrad hbdd
  have hdiff := abs_sub_le_of_ball_hasGradientAt hgrad hbdd (mem_ball_self hr) hx
  rw [Real.norm_eq_abs]
  calc |J x ω| = |(J x ω - J x₀ ω) + J x₀ ω| := by ring_nf
    _ ≤ |J x ω - J x₀ ω| + |J x₀ ω| := abs_add_le _ _
    _ ≤ ‖J x₀ ω‖ + G * ‖x - x₀‖ := by rw [Real.norm_eq_abs]; linarith

private lemma integrable_excessLoss_of_ball {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {J : E → Ω → ℝ} {gradJ : E → Ω → E} {x₀ : E} {r G : ℝ}
    (hr : 0 < r)
    (hJ_grad : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, HasGradientAt (fun y ↦ J y ω) (gradJ x ω) x)
    (hJ_bdd : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, ‖gradJ x ω‖ ≤ G)
    (hJ_meas : ∀ x ∈ Metric.ball x₀ r, Measurable (J x))
    (hJ_int : Integrable (J x₀) P)
    {x : E} (hx : x ∈ Metric.ball x₀ r) (w : ℝ) :
    Integrable (fun ω ↦ max (J x ω - w) 0) P := by
  have hJx := integrable_of_ball_hasGradientAt hr hJ_grad hJ_bdd hJ_meas hJ_int hx
  refine (hJx.norm.add (integrable_const |w|)).mono'
    (((hJ_meas x hx).sub measurable_const).max measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  exact max_le (by linarith [le_abs_self (J x ω), neg_abs_le w])
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma integrable_gradIndicator {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {J : E → Ω → ℝ} {gradJ : E → Ω → E} {x : E} {G : ℝ}
    (hG : 0 ≤ G) (hJ_bdd : ∀ᵐ ω ∂P, ‖gradJ x ω‖ ≤ G) (hJ_meas : Measurable (J x))
    (hgradJ_meas : AEStronglyMeasurable (gradJ x) P) (v : ℝ) :
    Integrable (fun ω ↦ if v ≤ J x ω then gradJ x ω else 0) P := by
  have heq : (fun ω ↦ if v ≤ J x ω then gradJ x ω else 0) =
      (J x ⁻¹' Set.Ici v).indicator (gradJ x) := by
    ext ω; by_cases hω : v ≤ J x ω <;> simp [hω]
  rw [heq]
  refine Integrable.of_bound (hgradJ_meas.indicator (measurableSet_Ici.preimage hJ_meas)) G ?_
  filter_upwards [hJ_bdd] with ω hω
  by_cases hm : ω ∈ J x ⁻¹' Set.Ici v
  · rw [Set.indicator_of_mem hm]; exact hω
  · rw [Set.indicator_of_notMem hm, norm_zero]; exact hG

private lemma ruAuxFun_sub_linear_eq_integral {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α : ℝ} {J : E → Ω → ℝ} {gradJ : E → Ω → E}
    {x₀ : E} {r G : ℝ} (hr : 0 < r) (hG : 0 ≤ G)
    (hJ_grad : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, HasGradientAt (fun y ↦ J y ω) (gradJ x ω) x)
    (hJ_bdd : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, ‖gradJ x ω‖ ≤ G)
    (hJ_meas : ∀ x ∈ Metric.ball x₀ r, Measurable (J x))
    (hJ_int : Integrable (J x₀) P) (hgradJ_meas : AEStronglyMeasurable (gradJ x₀) P)
    {v : ℝ} (w : ℝ) {h : E} (hh : h ∈ Metric.ball (0 : E) r) :
    ruAuxFun P α J (x₀ + h) w - ruAuxFun P α J x₀ w -
        ⟪ruGradField P α J gradJ x₀ v, h⟫ =
      α⁻¹ * ∫ ω, (max (J (x₀ + h) ω - w) 0 - max (J x₀ ω - w) 0 -
        ⟪if v ≤ J x₀ ω then gradJ x₀ ω else 0, h⟫) ∂P := by
  have hx₀ : x₀ ∈ Metric.ball x₀ r := mem_ball_self hr
  have hxh : x₀ + h ∈ Metric.ball x₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hI1 := integrable_excessLoss_of_ball hr hJ_grad hJ_bdd hJ_meas hJ_int hxh w
  have hI2 := integrable_excessLoss_of_ball hr hJ_grad hJ_bdd hJ_meas hJ_int hx₀ w
  have hx₀_bdd : ∀ᵐ ω ∂P, ‖gradJ x₀ ω‖ ≤ G := by
    filter_upwards [hJ_bdd] with ω hω; exact hω x₀ hx₀
  have hD := integrable_gradIndicator hG hx₀_bdd (hJ_meas x₀ hx₀) hgradJ_meas v
  have hI3 : Integrable (fun ω ↦ ⟪if v ≤ J x₀ ω then gradJ x₀ ω else 0, h⟫) P :=
    hD.inner_const (𝕜 := ℝ) h
  have hinn : ⟪∫ ω, (if v ≤ J x₀ ω then gradJ x₀ ω else 0) ∂P, h⟫ =
      ∫ ω, ⟪if v ≤ J x₀ ω then gradJ x₀ ω else 0, h⟫ ∂P := by
    rw [real_inner_comm, ← integral_inner hD h]
    congr 1; ext ω; exact real_inner_comm _ _
  have hsub12 : (∫ ω, max (J (x₀ + h) ω - w) 0 ∂P) - ∫ ω, max (J x₀ ω - w) 0 ∂P =
      ∫ ω, (max (J (x₀ + h) ω - w) 0 - max (J x₀ ω - w) 0) ∂P :=
    (integral_sub hI1 hI2).symm
  have hsub123 : (∫ ω, (max (J (x₀ + h) ω - w) 0 - max (J x₀ ω - w) 0) ∂P) -
        ∫ ω, ⟪if v ≤ J x₀ ω then gradJ x₀ ω else 0, h⟫ ∂P =
      ∫ ω, (max (J (x₀ + h) ω - w) 0 - max (J x₀ ω - w) 0 -
        ⟪if v ≤ J x₀ ω then gradJ x₀ ω else 0, h⟫) ∂P :=
    (integral_sub (hI1.sub hI2) hI3).symm
  rw [ruAuxFun_apply, ruAuxFun_apply, ruGradField_apply, real_inner_smul_left, hinn,
    ← hsub123, ← hsub12]
  ring

private lemma tendsto_excessLoss_remainder_integral {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {J : E → Ω → ℝ} {gradJ : E → Ω → E}
    {x₀ : E} {r G v : ℝ} (hr : 0 < r) (hG : 0 ≤ G)
    (hJ_grad : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, HasGradientAt (fun y ↦ J y ω) (gradJ x ω) x)
    (hJ_bdd : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, ‖gradJ x ω‖ ≤ G)
    (hJ_meas : ∀ x ∈ Metric.ball x₀ r, Measurable (J x))
    (hgradJ_meas : AEStronglyMeasurable (gradJ x₀) P)
    (h_noAtom : P {ω | J x₀ ω = v} = 0)
    {v_fn : E → ℝ} (hv : Tendsto v_fn (𝓝 (0 : E)) (𝓝 v)) :
    Tendsto (fun h : E ↦ ‖h‖⁻¹ *
        |∫ ω, (max (J (x₀ + h) ω - v_fn h) 0 - max (J x₀ ω - v_fn h) 0 -
          ⟪if v ≤ J x₀ ω then gradJ x₀ ω else 0, h⟫) ∂P|) (𝓝 0) (𝓝 0) := by
  have hx₀ : x₀ ∈ Metric.ball x₀ r := mem_ball_self hr
  let D : Ω → E := fun ω ↦ if v ≤ J x₀ ω then gradJ x₀ ω else 0
  have hx₀_bdd : ∀ᵐ ω ∂P, ‖gradJ x₀ ω‖ ≤ G := by
    filter_upwards [hJ_bdd] with ω hω; exact hω x₀ hx₀
  have hD_int : Integrable D P :=
    integrable_gradIndicator hG hx₀_bdd (hJ_meas x₀ hx₀) hgradJ_meas v
  let R : E → Ω → ℝ := fun h ω ↦
    ‖h‖⁻¹ * (max (J (x₀ + h) ω - v_fn h) 0 - max (J x₀ ω - v_fn h) 0 - ⟪D ω, h⟫)
  have h_ball : Metric.ball (0 : E) r ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds 0 hr
  have h_meas : ∀ᶠ h in 𝓝 (0 : E), AEStronglyMeasurable (fun ω ↦ ‖R h ω‖) P := by
    filter_upwards [h_ball] with h hh
    have hxh : x₀ + h ∈ Metric.ball x₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have h1 : Measurable fun ω ↦ max (J (x₀ + h) ω - v_fn h) 0 :=
      ((hJ_meas (x₀ + h) hxh).sub measurable_const).max measurable_const
    have h2 : Measurable fun ω ↦ max (J x₀ ω - v_fn h) 0 :=
      ((hJ_meas x₀ hx₀).sub measurable_const).max measurable_const
    have h3 := (hD_int.inner_const (𝕜 := ℝ) h).aestronglyMeasurable
    exact (((h1.aestronglyMeasurable.sub h2.aestronglyMeasurable).sub h3).const_mul
      ‖h‖⁻¹).norm
  have h_bound : ∀ᶠ h in 𝓝 (0 : E), ∀ᵐ ω ∂P, ‖‖R h ω‖‖ ≤ 2 * G := by
    filter_upwards [h_ball] with h hh
    filter_upwards [hJ_grad, hJ_bdd] with ω hgrad hbdd
    rw [norm_norm, Real.norm_eq_abs]
    by_cases h0 : h = 0
    · subst h0; simp [R]; linarith
    have hxh : x₀ + h ∈ Metric.ball x₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have h_max : |max (J (x₀ + h) ω - v_fn h) 0 - max (J x₀ ω - v_fn h) 0| ≤ G * ‖h‖ := by
      have hm := abs_max_sub_max_le_abs (J (x₀ + h) ω - v_fn h) (J x₀ ω - v_fn h) 0
      rw [show (J (x₀ + h) ω - v_fn h) - (J x₀ ω - v_fn h) = J (x₀ + h) ω - J x₀ ω by ring] at hm
      exact hm.trans (by
        simpa [add_sub_cancel_left] using
          abs_sub_le_of_ball_hasGradientAt hgrad hbdd hx₀ hxh)
    have h_inn : |⟪D ω, h⟫| ≤ G * ‖h‖ := by
      refine (abs_real_inner_le_norm (D ω) h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      by_cases hω : v ≤ J x₀ ω
      · simp [D, hω, hbdd x₀ hx₀]
      · simp [D, hω, hG]
    have h_diff : |max (J (x₀ + h) ω - v_fn h) 0 - max (J x₀ ω - v_fn h) 0 - ⟪D ω, h⟫| ≤
        2 * G * ‖h‖ := (abs_sub _ _).trans (by linarith)
    dsimp only [R]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg h))]
    calc ‖h‖⁻¹ * |max (J (x₀ + h) ω - v_fn h) 0 - max (J x₀ ω - v_fn h) 0 - ⟪D ω, h⟫|
        ≤ ‖h‖⁻¹ * (2 * G * ‖h‖) :=
          mul_le_mul_of_nonneg_left h_diff (inv_nonneg.mpr (norm_nonneg h))
      _ = 2 * G := by
          have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr h0
          field_simp [hnorm]
  have h_lim : ∀ᵐ ω ∂P, Tendsto (fun h : E ↦ ‖R h ω‖) (𝓝 0) (𝓝 0) := by
    have hae : ∀ᵐ ω ∂P, J x₀ ω ≠ v := ae_iff.mpr (by simpa using h_noAtom)
    filter_upwards [hae, hJ_grad] with ω hω hgrad
    have hgradω := hgrad x₀ hx₀
    have hcontω : Tendsto (fun h : E ↦ J (x₀ + h) ω) (𝓝 0) (𝓝 (J x₀ ω)) := by
      have hc := hgradω.continuousAt.tendsto
      have hadd : Tendsto (fun h : E ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
        simpa using ((continuous_const_add x₀).continuousAt (x := (0 : E))).tendsto
      exact hc.comp hadd
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · have hD0 : D ω = 0 := by simp [D, hlt.not_ge]
      have hev1 : ∀ᶠ h in 𝓝 (0 : E), J (x₀ + h) ω - v_fn h < 0 :=
        (hcontω.sub hv).eventually (gt_mem_nhds (sub_neg.mpr hlt))
      have hev2 : ∀ᶠ h in 𝓝 (0 : E), J x₀ ω - v_fn h < 0 :=
        (tendsto_const_nhds.sub hv).eventually (gt_mem_nhds (sub_neg.mpr hlt))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev1, hev2] with h h1 h2
      simp [R, hD0, max_eq_right h1.le, max_eq_right h2.le]
    · have hDv : D ω = gradJ x₀ ω := by simp [D, hgt.le]
      have hev1 : ∀ᶠ h in 𝓝 (0 : E), 0 < J (x₀ + h) ω - v_fn h :=
        (hcontω.sub hv).eventually (lt_mem_nhds (sub_pos.mpr hgt))
      have hev2 : ∀ᶠ h in 𝓝 (0 : E), 0 < J x₀ ω - v_fn h :=
        (tendsto_const_nhds.sub hv).eventually (lt_mem_nhds (sub_pos.mpr hgt))
      have hdiffω : Tendsto (fun h : E ↦ ‖h‖⁻¹ * |J (x₀ + h) ω - J x₀ ω - ⟪gradJ x₀ ω, h⟫|)
          (𝓝 0) (𝓝 0) := by
        have ht := hasGradientAt_iff_tendsto.mp hgradω
        have hadd : Tendsto (fun h : E ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
          simpa using ((continuous_const_add x₀).continuousAt (x := (0 : E))).tendsto
        simpa only [Function.comp_def, add_sub_cancel_left, Real.norm_eq_abs] using ht.comp hadd
      refine hdiffω.congr' ?_
      filter_upwards [hev1, hev2] with h h1 h2
      dsimp only [R]
      rw [hDv, max_eq_left h1.le, max_eq_left h2.le, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg h))]
      congr 2; ring
  have hdct : Tendsto (fun h : E ↦ ∫ ω, ‖R h ω‖ ∂P) (𝓝 0) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ 2 * G)
        h_meas h_bound (integrable_const (2 * G)) h_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdct ?_ ?_
  · exact Eventually.of_forall fun h ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) (abs_nonneg _)
  · filter_upwards [h_ball] with h _
    calc ‖h‖⁻¹ * |∫ ω, (max (J (x₀ + h) ω - v_fn h) 0 - max (J x₀ ω - v_fn h) 0 -
            ⟪D ω, h⟫) ∂P|
        = |∫ ω, R h ω ∂P| := by
          rw [← abs_of_nonneg (inv_nonneg.mpr (norm_nonneg h)), ← abs_mul, ← integral_const_mul]
      _ ≤ ∫ ω, ‖R h ω‖ ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (R h)

/-- **First-order differentiability of the Rockafellar–Uryasev auxiliary function**:
if for `P`-almost every `ω`, `J (·) ω` is differentiable on `ball x₀ r` with gradient `gradJ x ω`
bounded by `G`, `J x` is measurable on `ball x₀ r`, `J x₀` is integrable, `gradJ x₀` is
`AEStronglyMeasurable`, and `J x₀` has no atom at `v`, then `x ↦ ruAuxFun P α J x v` has
gradient `ruGradField P α J gradJ x₀ v` at `x₀`. -/
theorem hasGradientAt_ruAuxFun {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (α : ℝ) {r G : ℝ} (hr : 0 < r) (hG : 0 ≤ G)
    {J : E → Ω → ℝ} {gradJ : E → Ω → E} (x₀ : E) (v : ℝ)
    (hJ_grad : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, HasGradientAt (fun y ↦ J y ω) (gradJ x ω) x)
    (hJ_bdd : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, ‖gradJ x ω‖ ≤ G)
    (hJ_meas : ∀ x ∈ Metric.ball x₀ r, Measurable (J x))
    (hJ_int : Integrable (J x₀) P)
    (hgradJ_meas : AEStronglyMeasurable (gradJ x₀) P)
    (h_noAtom : P {ω | J x₀ ω = v} = 0) :
    HasGradientAt (fun x ↦ ruAuxFun P α J x v) (ruGradField P α J gradJ x₀ v) x₀ := by
  rw [hasGradientAt_iff_tendsto]
  have h_ball : Metric.ball (0 : E) r ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds 0 hr
  have ht_rem := tendsto_excessLoss_remainder_integral hr hG hJ_grad hJ_bdd hJ_meas
    hgradJ_meas h_noAtom (v_fn := fun _ : E ↦ v) tendsto_const_nhds
  have ht_zero : Tendsto (fun h : E ↦ ‖h‖⁻¹ *
      ‖ruAuxFun P α J (x₀ + h) v - ruAuxFun P α J x₀ v -
        ⟪ruGradField P α J gradJ x₀ v, h⟫‖) (𝓝 0) (𝓝 0) := by
    have hmul : Tendsto (fun h : E ↦ |α⁻¹| * (‖h‖⁻¹ *
        |∫ ω, (max (J (x₀ + h) ω - v) 0 - max (J x₀ ω - v) 0 -
          ⟪if v ≤ J x₀ ω then gradJ x₀ ω else 0, h⟫) ∂P|)) (𝓝 0) (𝓝 (|α⁻¹| * 0)) :=
      tendsto_const_nhds.mul ht_rem
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [h_ball] with h hh
    rw [ruAuxFun_sub_linear_eq_integral hr hG hJ_grad hJ_bdd hJ_meas hJ_int hgradJ_meas v hh,
      Real.norm_eq_abs, abs_mul]
    ring
  have hsub : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    have h0 : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 (x₀ - x₀)) :=
      (tendsto_id (x := 𝓝 x₀)).sub (tendsto_const_nhds (x := x₀))
    rwa [sub_self] at h0
  simpa only [Function.comp_def, add_sub_cancel, Real.norm_eq_abs] using ht_zero.comp hsub

/-- **Hong–Liu envelope differentiability of Expected Shortfall**:
for `α ∈ Set.Ioo 0 1`, under `P`-almost-everywhere differentiability and uniform gradient bound `G`
on `ball x₀ r`, measurability on `ball x₀ r`, integrability of `J x₀`,
`AEStronglyMeasurable (gradJ x₀) P`, and zero probability mass at
`v₀ = valueAtRisk (P.map (J x₀)) (1 - α)`, `x ↦ expectedShortfall (P.map (J x)) (1 - α)` has
gradient `ruGradField P α J gradJ x₀ (valueAtRisk (P.map (J x₀)) (1 - α))` at `x₀`. -/
theorem hasGradientAt_expectedShortfall_eq_ruGradField {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {r G : ℝ} (hr : 0 < r) (hG : 0 ≤ G)
    {J : E → Ω → ℝ} {gradJ : E → Ω → E} (x₀ : E)
    (hJ_grad : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, HasGradientAt (fun y ↦ J y ω) (gradJ x ω) x)
    (hJ_bdd : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, ‖gradJ x ω‖ ≤ G)
    (hJ_meas : ∀ x ∈ Metric.ball x₀ r, Measurable (J x))
    (hJ_int : Integrable (J x₀) P)
    (hgradJ_meas : AEStronglyMeasurable (gradJ x₀) P)
    (h_noAtom : P {ω | J x₀ ω = valueAtRisk (P.map (J x₀)) (1 - α)} = 0) :
    HasGradientAt (fun x ↦ expectedShortfall (P.map (J x)) (1 - α))
      (ruGradField P α J gradJ x₀ (valueAtRisk (P.map (J x₀)) (1 - α))) x₀ := by
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hx₀ : x₀ ∈ Metric.ball x₀ r := mem_ball_self hr
  let ν : E → ℝ := fun x ↦ valueAtRisk (P.map (J x)) (1 - α)
  let C : E → ℝ := fun x ↦ expectedShortfall (P.map (J x)) (1 - α)
  let v₀ : ℝ := ν x₀
  let g : E := ruGradField P α J gradJ x₀ v₀
  have hC_eq : ∀ x ∈ Metric.ball x₀ r, C x = ruAuxFun P α J x (ν x) := fun x hx ↦ by
    have hJx := integrable_of_ball_hasGradientAt hr hJ_grad hJ_bdd hJ_meas hJ_int hx
    let _ : IsProbabilityMeasure (P.map (J x)) :=
      (Measure.isProbabilityMeasure_map_iff (hJ_meas x hx).aemeasurable).mpr ‹_›
    have hid : Integrable id (P.map (J x)) :=
      (integrable_map_measure aestronglyMeasurable_id (hJ_meas x hx).aemeasurable).mpr hJx
    rw [ruAuxFun_eq_rockafellarUryasevObj (hJ_meas x hx).aemeasurable]
    exact (rockafellarUryasevObj_valueAtRisk hid h1α).symm
  have hC_le : ∀ x ∈ Metric.ball x₀ r, ∀ v : ℝ, C x ≤ ruAuxFun P α J x v := fun x hx v ↦ by
    have hJx := integrable_of_ball_hasGradientAt hr hJ_grad hJ_bdd hJ_meas hJ_int hx
    let _ : IsProbabilityMeasure (P.map (J x)) :=
      (Measure.isProbabilityMeasure_map_iff (hJ_meas x hx).aemeasurable).mpr ‹_›
    have hid : Integrable id (P.map (J x)) :=
      (integrable_map_measure aestronglyMeasurable_id (hJ_meas x hx).aemeasurable).mpr hJx
    rw [ruAuxFun_eq_rockafellarUryasevObj (hJ_meas x hx).aemeasurable]
    exact expectedShortfall_le_rockafellarUryasevObj hid h1α v
  have h_ball : Metric.ball (0 : E) r ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds 0 hr
  have hv_tend : Tendsto (fun h : E ↦ ν (x₀ + h)) (𝓝 0) (𝓝 v₀) := by
    have hlip : ∀ᶠ h in 𝓝 (0 : E), |ν (x₀ + h) - v₀| ≤ G * ‖h‖ := by
      filter_upwards [h_ball] with h hh
      have hxh : x₀ + h ∈ Metric.ball x₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hh
      refine abs_valueAtRisk_map_sub_le h1α (hJ_meas (x₀ + h) hxh).aemeasurable
        (hJ_meas x₀ hx₀).aemeasurable ?_
      filter_upwards [hJ_grad, hJ_bdd] with ω hgrad hbdd
      simpa [add_sub_cancel_left] using
        abs_sub_le_of_ball_hasGradientAt hgrad hbdd hx₀ hxh
    have h0 : Tendsto (fun h : E ↦ G * ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := G)).mul
        (continuous_norm.continuousAt (x := (0 : E))).tendsto
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (by simpa [Real.norm_eq_abs] using hlip)
  have hU_tend : Tendsto (fun h : E ↦ ‖h‖⁻¹ *
      |ruAuxFun P α J (x₀ + h) v₀ - ruAuxFun P α J x₀ v₀ - ⟪g, h⟫|) (𝓝 0) (𝓝 0) := by
    have hgr := hasGradientAt_ruAuxFun α hr hG x₀ v₀ hJ_grad hJ_bdd hJ_meas hJ_int hgradJ_meas
      h_noAtom
    have ht := hasGradientAt_iff_tendsto.mp hgr
    have hadd : Tendsto (fun h : E ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
      simpa using ((continuous_const_add x₀).continuousAt (x := (0 : E))).tendsto
    simpa only [Function.comp_def, add_sub_cancel_left, Real.norm_eq_abs] using ht.comp hadd
  have hL_tend : Tendsto (fun h : E ↦ ‖h‖⁻¹ *
      |ruAuxFun P α J (x₀ + h) (ν (x₀ + h)) - ruAuxFun P α J x₀ (ν (x₀ + h)) - ⟪g, h⟫|)
      (𝓝 0) (𝓝 0) := by
    have ht_rem := tendsto_excessLoss_remainder_integral hr hG hJ_grad hJ_bdd hJ_meas
      hgradJ_meas h_noAtom hv_tend
    have hmul : Tendsto (fun h : E ↦ |α⁻¹| * (‖h‖⁻¹ *
        |∫ ω, (max (J (x₀ + h) ω - ν (x₀ + h)) 0 - max (J x₀ ω - ν (x₀ + h)) 0 -
          ⟪if v₀ ≤ J x₀ ω then gradJ x₀ ω else 0, h⟫) ∂P|)) (𝓝 0) (𝓝 (|α⁻¹| * 0)) :=
      tendsto_const_nhds.mul ht_rem
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [h_ball] with h hh
    rw [ruAuxFun_sub_linear_eq_integral hr hG hJ_grad hJ_bdd hJ_meas hJ_int hgradJ_meas
      (ν (x₀ + h)) hh, abs_mul]
    ring
  have hC_tend : Tendsto (fun h : E ↦ ‖h‖⁻¹ * |C (x₀ + h) - C x₀ - ⟪g, h⟫|) (𝓝 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hL_tend.add hU_tend)
      (Eventually.of_forall fun h ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) (abs_nonneg _)) ?_
    filter_upwards [h_ball] with h hh
    have hxh : x₀ + h ∈ Metric.ball x₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hlow : ruAuxFun P α J (x₀ + h) (ν (x₀ + h)) - ruAuxFun P α J x₀ (ν (x₀ + h)) ≤
        C (x₀ + h) - C x₀ := by linarith [hC_eq (x₀ + h) hxh, hC_le x₀ hx₀ (ν (x₀ + h))]
    have hupp : C (x₀ + h) - C x₀ ≤ ruAuxFun P α J (x₀ + h) v₀ - ruAuxFun P α J x₀ v₀ := by
      linarith [hC_eq x₀ hx₀, hC_le (x₀ + h) hxh v₀]
    have habs : |C (x₀ + h) - C x₀ - ⟪g, h⟫| ≤
        |ruAuxFun P α J (x₀ + h) (ν (x₀ + h)) - ruAuxFun P α J x₀ (ν (x₀ + h)) - ⟪g, h⟫| +
          |ruAuxFun P α J (x₀ + h) v₀ - ruAuxFun P α J x₀ v₀ - ⟪g, h⟫| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [hlow,
          neg_abs_le (ruAuxFun P α J (x₀ + h) (ν (x₀ + h)) -
            ruAuxFun P α J x₀ (ν (x₀ + h)) - ⟪g, h⟫),
          abs_nonneg (ruAuxFun P α J (x₀ + h) v₀ - ruAuxFun P α J x₀ v₀ - ⟪g, h⟫)]
      · linarith [hupp,
          le_abs_self (ruAuxFun P α J (x₀ + h) v₀ - ruAuxFun P α J x₀ v₀ - ⟪g, h⟫),
          abs_nonneg (ruAuxFun P α J (x₀ + h) (ν (x₀ + h)) -
            ruAuxFun P α J x₀ (ν (x₀ + h)) - ⟪g, h⟫)]
    calc ‖h‖⁻¹ * |C (x₀ + h) - C x₀ - ⟪g, h⟫|
        ≤ ‖h‖⁻¹ * (|ruAuxFun P α J (x₀ + h) (ν (x₀ + h)) -
            ruAuxFun P α J x₀ (ν (x₀ + h)) - ⟪g, h⟫| +
            |ruAuxFun P α J (x₀ + h) v₀ - ruAuxFun P α J x₀ v₀ - ⟪g, h⟫|) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (norm_nonneg h))
      _ = _ := mul_add _ _ _
  rw [hasGradientAt_iff_tendsto]
  have hsub : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    have h0 : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 (x₀ - x₀)) :=
      (tendsto_id (x := 𝓝 x₀)).sub (tendsto_const_nhds (x := x₀))
    rwa [sub_self] at h0
  simpa only [C, Function.comp_def, add_sub_cancel, Real.norm_eq_abs] using hC_tend.comp hsub

/-- **Mean-risk gradient (`α = 1`, `1 - α = 0` case)**: at confidence level `0`,
`x ↦ expectedShortfall (P.map (J x)) 0 = ∫ ω, J x ω ∂P` has gradient `∫ ω, gradJ x₀ ω ∂P` at
`x₀` under `P`-almost-everywhere differentiability and uniform gradient bound `G` on `ball x₀ r`. -/
theorem hasGradientAt_expectedShortfall_zero {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r G : ℝ} (hr : 0 < r)
    {J : E → Ω → ℝ} {gradJ : E → Ω → E} (x₀ : E)
    (hJ_grad : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, HasGradientAt (fun y ↦ J y ω) (gradJ x ω) x)
    (hJ_bdd : ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball x₀ r, ‖gradJ x ω‖ ≤ G)
    (hJ_meas : ∀ x ∈ Metric.ball x₀ r, Measurable (J x))
    (hJ_int : Integrable (J x₀) P)
    (hgradJ_meas : AEStronglyMeasurable (gradJ x₀) P) :
    HasGradientAt (fun x ↦ expectedShortfall (P.map (J x)) 0) (∫ ω, gradJ x₀ ω ∂P) x₀ := by
  have h_ball : Metric.ball x₀ r ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hr
  have hf_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (J x) P := by
    filter_upwards [h_ball] with x hx
    exact (hJ_meas x hx).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ InnerProductSpace.toDual ℝ E (gradJ x₀ ω)) P :=
    (InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable hgradJ_meas
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P) (F := J)
    (F' := fun x ω ↦ InnerProductSpace.toDual ℝ E (gradJ x ω)) (s := Metric.ball x₀ r)
    (bound := fun _ ↦ G) h_ball hf_meas hJ_int hF'_meas
    (by
      filter_upwards [hJ_bdd] with ω hbdd x hx
      rw [(InnerProductSpace.toDual ℝ E).norm_map]
      exact hbdd x hx)
    (integrable_const G)
    (by
      filter_upwards [hJ_grad] with ω hgrad x hx
      exact (hgrad x hx).hasFDerivAt)
  have hx₀_bdd : ∀ᵐ ω ∂P, ‖gradJ x₀ ω‖ ≤ G := by
    filter_upwards [hJ_bdd] with ω hbdd; exact hbdd x₀ (mem_ball_self hr)
  have hgradJ_int : Integrable (gradJ x₀) P :=
    Integrable.of_bound hgradJ_meas G hx₀_bdd
  have hint_comm : ∫ ω, InnerProductSpace.toDual ℝ E (gradJ x₀ ω) ∂P =
      InnerProductSpace.toDual ℝ E (∫ ω, gradJ x₀ ω ∂P) := by
    ext y
    have hF'_int : Integrable (fun ω ↦ InnerProductSpace.toDual ℝ E (gradJ x₀ ω)) P := by
      refine Integrable.of_bound hF'_meas G ?_
      filter_upwards [hx₀_bdd] with ω hbdd
      rw [(InnerProductSpace.toDual ℝ E).norm_map]
      exact hbdd
    calc (∫ ω, InnerProductSpace.toDual ℝ E (gradJ x₀ ω) ∂P) y
        = ∫ ω, InnerProductSpace.toDual ℝ E (gradJ x₀ ω) y ∂P :=
          ContinuousLinearMap.integral_apply hF'_int y
      _ = ∫ ω, ⟪y, gradJ x₀ ω⟫ ∂P := by
          congr 1; ext ω; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      _ = ⟪y, ∫ ω, gradJ x₀ ω ∂P⟫ := integral_inner (𝕜 := ℝ) hgradJ_int y
      _ = InnerProductSpace.toDual ℝ E (∫ ω, gradJ x₀ ω ∂P) y := by
          rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hgrad_int : HasGradientAt (fun x ↦ ∫ ω, J x ω ∂P) (∫ ω, gradJ x₀ ω ∂P) x₀ := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hint_comm]
    exact hfd
  refine hgrad_int.congr_of_eventuallyEq ?_
  filter_upwards [h_ball] with x hx
  let _ : IsProbabilityMeasure (P.map (J x)) :=
    (Measure.isProbabilityMeasure_map_iff (hJ_meas x hx).aemeasurable).mpr ‹_›
  exact (expectedShortfall_zero (P.map (J x))).trans
    (integral_map (hJ_meas x hx).aemeasurable aestronglyMeasurable_id)

/-- Uniform norm bound on the Rockafellar–Uryasev gradient field:
if `0 < α`, `0 ≤ G`, and `‖gradJ x ω‖ ≤ G` for `P`-almost every `ω`, then
`‖ruGradField P α J gradJ x v‖ ≤ G / α`. -/
theorem norm_ruGradField_le {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α G : ℝ} (hα : 0 < α) (hG : 0 ≤ G)
    {J : E → Ω → ℝ} {gradJ : E → Ω → E} (x : E) (v : ℝ)
    (hgradJ_bdd : ∀ᵐ ω ∂P, ‖gradJ x ω‖ ≤ G) :
    ‖ruGradField P α J gradJ x v‖ ≤ G / α := by
  rw [ruGradField_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hα).le
  have hle : ‖∫ ω, (if v ≤ J x ω then gradJ x ω else 0) ∂P‖ ≤ ∫ _ : Ω, G ∂P := by
    refine norm_integral_le_of_norm_le (integrable_const G) ?_
    filter_upwards [hgradJ_bdd] with ω hω
    by_cases hv : v ≤ J x ω
    · simp [hv, hω]
    · simp [hv, hG]
  simpa using hle

private lemma norm_ruGradField_sub_le_of_le {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α G L_g : ℝ} (hα : 0 < α) (hG : 0 ≤ G)
    {J : E → Ω → ℝ} {gradJ : E → Ω → E} {x : E}
    (hJ_meas : Measurable (J x)) (hgradJ_meas : AEStronglyMeasurable (gradJ x) P)
    (hgradJ_bdd : ∀ᵐ ω ∂P, ‖gradJ x ω‖ ≤ G)
    (hcdf_lip : ∀ a b, |cdf (P.map (J x)) a - cdf (P.map (J x)) b| ≤ L_g * |a - b|)
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    ‖ruGradField P α J gradJ x v₁ - ruGradField P α J gradJ x v₂‖ ≤ (G * L_g / α) * |v₁ - v₂| := by
  have hf1 := integrable_gradIndicator hG hgradJ_bdd hJ_meas hgradJ_meas v₁
  have hf2 := integrable_gradIndicator hG hgradJ_bdd hJ_meas hgradJ_meas v₂
  rw [ruGradField_apply, ruGradField_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hα), ← integral_sub hf1 hf2]
  let s : Set Ω := J x ⁻¹' Set.Ico v₁ v₂
  have hs_meas : MeasurableSet s := measurableSet_Ico.preimage hJ_meas
  have hpt : ∀ᵐ ω ∂P, ‖(if v₁ ≤ J x ω then gradJ x ω else 0) -
      (if v₂ ≤ J x ω then gradJ x ω else 0)‖ ≤ s.indicator (fun _ ↦ G) ω := by
    filter_upwards [hgradJ_bdd] with ω hω
    by_cases h1 : v₁ ≤ J x ω <;> by_cases h2 : v₂ ≤ J x ω
    · simp [s, h1, h2, not_lt.mpr h2, Set.indicator_of_notMem]
    · have hmem : ω ∈ s := ⟨h1, not_le.mp h2⟩
      simp [s, h1, h2, Set.indicator_of_mem hmem, hω]
    · exfalso; exact h1 (hv.trans h2)
    · simp [s, h1, h2]
  have hint_le : ‖∫ ω, ((if v₁ ≤ J x ω then gradJ x ω else 0) -
      (if v₂ ≤ J x ω then gradJ x ω else 0)) ∂P‖ ≤ G * P.real s := by
    calc ‖∫ ω, ((if v₁ ≤ J x ω then gradJ x ω else 0) -
            (if v₂ ≤ J x ω then gradJ x ω else 0)) ∂P‖
        ≤ ∫ ω, s.indicator (fun _ ↦ G) ω ∂P :=
          norm_integral_le_of_norm_le ((integrable_const G).indicator hs_meas) hpt
      _ = P.real s • G := integral_indicator_const G hs_meas
      _ = G * P.real s := by rw [smul_eq_mul, mul_comm]
  let _ : IsProbabilityMeasure (P.map (J x)) :=
    (Measure.isProbabilityMeasure_map_iff hJ_meas.aemeasurable).mpr ‹_›
  have hLg : 0 ≤ L_g := by
    have h10 := hcdf_lip 1 0
    rw [sub_zero, abs_one, mul_one] at h10
    exact (abs_nonneg _).trans h10
  have hcdf_lipwith : LipschitzWith ⟨L_g, hLg⟩ (cdf (P.map (J x))) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq]
      exact hcdf_lip a b
  have hcdf : Continuous (cdf (P.map (J x))) := hcdf_lipwith.continuous
  have h_noAtom : (P.map (J x)) {v₁} = 0 :=
    (Measure.continuousAt_cdf_iff (P.map (J x)) v₁).mp hcdf.continuousAt
  have h_real_s : P.real s ≤ L_g * |v₁ - v₂| := by
    have hsub1 : P.real s ≤ (P.map (J x)).real (Set.Icc v₁ v₂) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply hJ_meas measurableSet_Icc]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun ω hω ↦ ⟨hω.1, hω.2.le⟩)
    have hsub2 : (P.map (J x)).real (Set.Icc v₁ v₂) ≤
        (P.map (J x)).real ({v₁} : Set ℝ) + (P.map (J x)).real (Set.Ioc v₁ v₂) := by
      have hcov : Set.Icc v₁ v₂ ⊆ ({v₁} : Set ℝ) ∪ Set.Ioc v₁ v₂ := fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hy.2⟩
      exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
    have h0 : (P.map (J x)).real ({v₁} : Set ℝ) = 0 := by simp [Measure.real, h_noAtom]
    have h_eq : (P.map (J x)).real (Set.Icc v₁ v₂) ≤
        cdf (P.map (J x)) v₂ - cdf (P.map (J x)) v₁ := by
      rw [h0, zero_add, Measure.measureReal_Ioc_eq_cdf_sub (P.map (J x)) hv] at hsub2
      exact hsub2
    calc P.real s ≤ (P.map (J x)).real (Set.Icc v₁ v₂) := hsub1
      _ ≤ cdf (P.map (J x)) v₂ - cdf (P.map (J x)) v₁ := h_eq
      _ ≤ |cdf (P.map (J x)) v₂ - cdf (P.map (J x)) v₁| := le_abs_self _
      _ ≤ L_g * |v₂ - v₁| := hcdf_lip v₂ v₁
      _ = L_g * |v₁ - v₂| := by rw [abs_sub_comm]
  calc α⁻¹ * ‖∫ ω, ((if v₁ ≤ J x ω then gradJ x ω else 0) -
          (if v₂ ≤ J x ω then gradJ x ω else 0)) ∂P‖
      ≤ α⁻¹ * (G * P.real s) := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hα).le
    _ ≤ α⁻¹ * (G * (L_g * |v₁ - v₂|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_real_s hG) (inv_pos.mpr hα).le
    _ = (G * L_g / α) * |v₁ - v₂| := by ring

/-- **Threshold Lipschitz regularity of the Rockafellar–Uryasev gradient field**:
if `cdf (P.map (J x))` is `L_g`-Lipschitz and `‖gradJ x ω‖ ≤ G` for `P`-almost every `ω`, then
`v ↦ ruGradField P α J gradJ x v` is `(G * L_g / α)`-Lipschitz on `ℝ`. -/
theorem norm_ruGradField_sub_le {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α G L_g : ℝ} (hα : 0 < α) (hG : 0 ≤ G)
    {J : E → Ω → ℝ} {gradJ : E → Ω → E} (x : E)
    (hJ_meas : Measurable (J x)) (hgradJ_meas : AEStronglyMeasurable (gradJ x) P)
    (hgradJ_bdd : ∀ᵐ ω ∂P, ‖gradJ x ω‖ ≤ G)
    (hcdf_lip : ∀ a b, |cdf (P.map (J x)) a - cdf (P.map (J x)) b| ≤ L_g * |a - b|)
    (v₁ v₂ : ℝ) :
    ‖ruGradField P α J gradJ x v₁ - ruGradField P α J gradJ x v₂‖ ≤ (G * L_g / α) * |v₁ - v₂| := by
  rcases le_total v₁ v₂ with hv | hv
  · exact norm_ruGradField_sub_le_of_le hα hG hJ_meas hgradJ_meas hgradJ_bdd hcdf_lip hv
  · rw [norm_sub_rev, abs_sub_comm]
    exact norm_ruGradField_sub_le_of_le hα hG hJ_meas hgradJ_meas hgradJ_bdd hcdf_lip hv

end CVaRGradientTheorems

end PaperLib.ProbabilityTheory
