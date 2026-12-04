module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.MongeAmpereMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strict Fréchet Derivative of the Cheng–Yau Monge–Ampère Operator

This file proves that at every admissible weight `v₀ : WeightedC2Alpha D r₀`, the nonlinear
Cheng–Yau Monge–Ampère map `mongeAmpereMap D hr₀ : WeightedC2Alpha D r₀ → WeightedC0Alpha D r₀`
has strict Fréchet derivative equal to `linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1))`.

## Main declarations

- `TauCeti.hasStrictFDerivAt_mongeAmpereMap`: strict Fréchet differentiability of
  `mongeAmpereMap D hr₀` at every admissible weight `v₀`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

section StrictFrechetDerivative

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma norm_fderiv_fderiv_le_iteratedFDeriv_two {g : E → ℝ} {y : E} :
    ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ ‖iteratedFDeriv ℝ 2 g y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₁ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₂ ↦ ?_
  have hev : fderiv ℝ (fderiv ℝ g) y v₁ v₂ = iteratedFDeriv ℝ 2 g y ![v₁, v₂] := by
    simp [iteratedFDeriv_two_apply]
  rw [hev]
  calc ‖iteratedFDeriv ℝ 2 g y ![v₁, v₂]‖
      ≤ ‖iteratedFDeriv ℝ 2 g y‖ * ∏ i : Fin 2, ‖![v₁, v₂] i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 g y‖ * ‖v₁‖ * ‖v₂‖ := by simp [Fin.prod_univ_two, mul_assoc]

/-- Uniform admissibility constants on a ball around an admissible weight `v₀`. -/
private lemma exists_ball_uniform_admissible {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {v₀ : WeightedC2Alpha D r₀}
    (hv₀ : IsAdmissibleWeight D r₀ v₀) :
    ∃ (δ lam_g Lam_g : ℝ), 0 < δ ∧ 0 < lam_g ∧ lam_g ≤ Lam_g ∧
      ∀ v ∈ ball v₀ δ, ∀ x ∈ D.domain, ∀ w : E,
        lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
          ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ∧
        ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ≤
          Lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ := by
  obtain ⟨lam₀, Lam₀, hlam₀, hLam₀, heq₀⟩ := hv₀.equiv
  set M₀ : ℝ := ‖v₀‖
  have hM₀ : 0 ≤ M₀ := norm_nonneg v₀
  set δ : ℝ := min 1 (lam₀ / (2 * (2 * Real.sqrt 2 + 2 * M₀ + 2)))
  have hden : 0 < 2 * (2 * Real.sqrt 2 + 2 * M₀ + 2) := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hlam₀ hden)
  refine ⟨δ, lam₀ / 2, Lam₀ + lam₀ / 2, hδ, half_pos hlam₀, by linarith, fun v hv x hx w ↦ ?_⟩
  have hv_dist : ‖v - v₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hv
  have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx)
    (D.posDef_blaschkeMetric hx)
  have hSU : IsUnit (D.chartInvSqrt x) :=
    isUnit_of_forall_inner_pos (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx)
      (D.posDef_blaschkeMetric hx))
  set z := Ring.inverse (D.chartInvSqrt x) w
  have hw_eq : D.chartInvSqrt x z = w :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (D.chartInvSqrt x) hSU) w
  have hg₀_eq : ⟪D.blaschkeMetric x w, w⟫_ℝ = ‖z‖ ^ 2 := by
    rw [← hw_eq]
    exact inner_self_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx) (D.posDef_blaschkeMetric hx) z
  have hgu_eq : ∀ u : WeightedC2Alpha D r₀,
      ⟪blaschkeMetricOf (weightedPotential D u) x w, w⟫_ℝ =
        ⟪pulledBackMetricOf D u x 0 z, z⟫_ℝ := fun u ↦ by
    rw [← hw_eq]
    have hs := hS (blaschkeMetricOf (weightedPotential D u) x (D.chartInvSqrt x z)) z
    change ⟪D.chartInvSqrt x (blaschkeMetricOf (weightedPotential D u) x (D.chartInvSqrt x z)),
        z⟫_ℝ =
      ⟪blaschkeMetricOf (weightedPotential D u) x (D.chartInvSqrt x z),
        D.chartInvSqrt x z⟫_ℝ at hs
    rw [← hs]
    change ⟪D.chartInvSqrt x (blaschkeMetricOf (weightedPotential D u) x (D.chartInvSqrt x z)),
        z⟫_ℝ =
      ⟪D.chartInvSqrt x (blaschkeMetricOf (weightedPotential D u) (D.chartMap x 0)
        (D.chartInvSqrt x z)), z⟫_ℝ
    rw [D.chartMap_zero]
  have h0m2 : (0 : E) ∈ closedBall (0 : E) (2 * r₀.val) :=
    mem_closedBall_self (by linarith [r₀.pos])
  have h0m1 : (0 : E) ∈ closedBall (0 : E) r₀.val := mem_closedBall_self r₀.pos.le
  have hdiff : |⟪pulledBackMetricOf D v x 0 z, z⟫_ℝ - ⟪pulledBackMetricOf D v₀ x 0 z, z⟫_ℝ| ≤
      (lam₀ / 2) * ‖z‖ ^ 2 := by
    rw [pulledBackMetricOf_apply D v hx h0m2 z, pulledBackMetricOf_apply D v₀ hx h0m2 z]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    set H := chartLogGrad₀ D x 0
    set g1 := ∇ (v ∘ D.chartMap x) 0
    set g0 := ∇ (v₀ ∘ D.chartMap x) 0
    set D2 := fderiv ℝ (∇ (v ∘ D.chartMap x)) 0
    set D20 := fderiv ℝ (∇ (v₀ ∘ D.chartMap x)) 0
    have hH : ‖H‖ ≤ Real.sqrt 2 := norm_chartLogGrad₀_le D hr₀ hx h0m2
    have hg0 : ‖g0‖ ≤ M₀ := by
      simpa [g0, gradient, LinearIsometryEquiv.norm_map] using
        (v₀.chart_bounds_le_norm hx).2.1 0 h0m1
    have hdg : ‖g1 - g0‖ ≤ ‖v - v₀‖ := by
      have hsub_eq : g1 - g0 = ∇ ((v - v₀) ∘ D.chartMap x) 0 := by
        have h1 := (v.contDiffAt_chart hx h0m2).differentiableAt (by norm_num)
        have h2 := (v₀.contDiffAt_chart hx h0m2).differentiableAt (by norm_num)
        exact (gradient_sub_apply h1 h2).symm
      rw [hsub_eq]
      simpa [gradient, LinearIsometryEquiv.norm_map] using
        ((v - v₀).chart_bounds_le_norm hx).2.1 0 h0m1
    have hdD2 : ‖D2 - D20‖ ≤ ‖v - v₀‖ := by
      have h1 : ContDiffAt ℝ 2 (v ∘ D.chartMap x) 0 := v.contDiffAt_chart hx h0m2
      have h2 : ContDiffAt ℝ 2 (v₀ ∘ D.chartMap x) 0 := v₀.contDiffAt_chart hx h0m2
      have hev : ∇ ((v - v₀) ∘ D.chartMap x) =ᶠ[𝓝 0]
          fun y ↦ ∇ (v ∘ D.chartMap x) y - ∇ (v₀ ∘ D.chartMap x) y := by
        filter_upwards [h1.eventually (by decide), h2.eventually (by decide)] with y hy1 hy2
        exact gradient_sub_apply (hy1.differentiableAt (by norm_num))
          (hy2.differentiableAt (by norm_num))
      have hdg1 : DifferentiableAt ℝ (∇ (v ∘ D.chartMap x)) 0 :=
        ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
          (h1.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
      have hdg2 : DifferentiableAt ℝ (∇ (v₀ ∘ D.chartMap x)) 0 :=
        ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
          (h2.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
      have hsub_eq : D2 - D20 = fderiv ℝ (∇ ((v - v₀) ∘ D.chartMap x)) 0 := by
        rw [hev.fderiv_eq]
        exact (hdg1.hasFDerivAt.sub hdg2.hasFDerivAt).fderiv.symm
      rw [hsub_eq, ← norm_fderiv_fderiv_eq_norm_fderiv_gradient ((v - v₀).contDiffAt_chart hx h0m2)]
      exact norm_fderiv_fderiv_le_iteratedFDeriv_two.trans
        (((v - v₀).chart_bounds_le_norm hx).2.2.1 0 h0m1)
    have hg1_sum : ‖g1 + g0‖ ≤ 2 * M₀ + 1 := by
      have h1 : g1 + g0 = (g1 - g0) + (2 : ℝ) • g0 := by
        rw [two_smul]; abel
      rw [h1]
      have hδ1 : ‖v - v₀‖ ≤ 1 := hv_dist.le.trans (min_le_left _ _)
      calc ‖(g1 - g0) + (2 : ℝ) • g0‖
          ≤ ‖g1 - g0‖ + ‖(2 : ℝ) • g0‖ := norm_add_le _ _
        _ = ‖g1 - g0‖ + 2 * ‖g0‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ 1 + 2 * M₀ := by linarith
        _ = 2 * M₀ + 1 := by ring
    have hrew : (⟪D.pulledBackMetric x 0 z, z⟫_ℝ - ⟪H, z⟫_ℝ * ⟪g1, z⟫_ℝ - ⟪g1, z⟫_ℝ * ⟪H, z⟫_ℝ -
          ⟪g1, z⟫_ℝ * ⟪g1, z⟫_ℝ - ⟪D2 z, z⟫_ℝ) -
        (⟪D.pulledBackMetric x 0 z, z⟫_ℝ - ⟪H, z⟫_ℝ * ⟪g0, z⟫_ℝ - ⟪g0, z⟫_ℝ * ⟪H, z⟫_ℝ -
          ⟪g0, z⟫_ℝ * ⟪g0, z⟫_ℝ - ⟪D20 z, z⟫_ℝ) =
        -(2 * ⟪H, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ + ⟪g1 + g0, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ +
          ⟪(D2 - D20) z, z⟫_ℝ) := by
      simp only [inner_sub_left, inner_add_left, sub_apply]
      ring
    rw [hrew, abs_neg]
    have ht1 : |2 * ⟪H, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ| ≤ 2 * Real.sqrt 2 * ‖v - v₀‖ * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |⟪H, z⟫_ℝ| * |⟪g1 - g0, z⟫_ℝ|
          ≤ 2 * (‖H‖ * ‖z‖) * (‖g1 - g0‖ * ‖z‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ ≤ 2 * (Real.sqrt 2 * ‖z‖) * (‖v - v₀‖ * ‖z‖) := by gcongr
        _ = 2 * Real.sqrt 2 * ‖v - v₀‖ * ‖z‖ ^ 2 := by ring
    have ht2 : |⟪g1 + g0, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ| ≤ (2 * M₀ + 1) * ‖v - v₀‖ * ‖z‖ ^ 2 := by
      rw [abs_mul]
      calc |⟪g1 + g0, z⟫_ℝ| * |⟪g1 - g0, z⟫_ℝ|
          ≤ (‖g1 + g0‖ * ‖z‖) * (‖g1 - g0‖ * ‖z‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ ≤ ((2 * M₀ + 1) * ‖z‖) * (‖v - v₀‖ * ‖z‖) := by gcongr
        _ = (2 * M₀ + 1) * ‖v - v₀‖ * ‖z‖ ^ 2 := by ring
    have ht3 : |⟪(D2 - D20) z, z⟫_ℝ| ≤ ‖v - v₀‖ * ‖z‖ ^ 2 := by
      calc |⟪(D2 - D20) z, z⟫_ℝ|
          ≤ ‖(D2 - D20) z‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖D2 - D20‖ * ‖z‖) * ‖z‖ := by gcongr; exact (D2 - D20).le_opNorm z
        _ ≤ (‖v - v₀‖ * ‖z‖) * ‖z‖ := by gcongr
        _ = ‖v - v₀‖ * ‖z‖ ^ 2 := by ring
    have htri : |2 * ⟪H, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ + ⟪g1 + g0, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ +
        ⟪(D2 - D20) z, z⟫_ℝ| ≤ (2 * Real.sqrt 2 + 2 * M₀ + 2) * ‖v - v₀‖ * ‖z‖ ^ 2 := by
      have habs := abs_add_le (2 * ⟪H, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ) (⟪g1 + g0, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ)
      calc _ ≤ |2 * ⟪H, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ + ⟪g1 + g0, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ| +
            |⟪(D2 - D20) z, z⟫_ℝ| := abs_add_le _ _
        _ ≤ |2 * ⟪H, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ| + |⟪g1 + g0, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ| +
            |⟪(D2 - D20) z, z⟫_ℝ| := by linarith
        _ ≤ _ := by linarith
    have hδ_le : (2 * Real.sqrt 2 + 2 * M₀ + 2) * ‖v - v₀‖ ≤ lam₀ / 2 := by
      have h1 : ‖v - v₀‖ ≤ lam₀ / (2 * (2 * Real.sqrt 2 + 2 * M₀ + 2)) :=
        hv_dist.le.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.sqrt 2 + 2 * M₀ + 2)
      have h3 : (2 * Real.sqrt 2 + 2 * M₀ + 2) *
          (lam₀ / (2 * (2 * Real.sqrt 2 + 2 * M₀ + 2))) = lam₀ / 2 := by
        field_simp [(by positivity : 2 * Real.sqrt 2 + 2 * M₀ + 2 ≠ 0)]
      linarith
    exact htri.trans (mul_le_mul_of_nonneg_right hδ_le (sq_nonneg ‖z‖))
  have h0 := heq₀ x hx w
  rw [hgu_eq v₀, hg₀_eq] at h0
  rw [hgu_eq v, hg₀_eq]
  rw [abs_le] at hdiff
  constructor <;> linarith

/-- Difference and Hölder bounds on `pulledBackMetricOf D v₁ x₀ - pulledBackMetricOf D v₂ x₀`
and on the quadratic remainder `ΔG + A_{v₀}(v₁ - v₂)`. -/
private lemma chart_metric_diff_bounds {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v₀ v₁ v₂ : WeightedC2Alpha D r₀} {B : ℝ} (hB : 0 ≤ B)
    (_hv₀B : ‖v₀‖ ≤ B) (hv₁B : ‖v₁‖ ≤ B) (hv₂B : ‖v₂‖ ≤ B)
    {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    let d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
    let C_G : ℝ := 2 * Real.sqrt 2 + 2 * B + 1
    let K_G : ℝ := 2 * (4 * d_r + Real.sqrt 2 * d_r) + 4 * B * d_r + 1
    let C_Q : ℝ := 2 * (‖v₂ - v₀‖ + ‖v₁ - v₂‖)
    let K_Q : ℝ := 4 * d_r * (‖v₂ - v₀‖ + ‖v₁ - v₂‖)
    let R1 : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.smulRightL ℝ E E).comp
        (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
    let ΔG : E → E →L[ℝ] E := fun y ↦
      pulledBackMetricOf D v₁ x₀ y - pulledBackMetricOf D v₂ x₀ y
    let A0 : E → E →L[ℝ] E := fun y ↦
      fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y +
        R1 (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
        R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y)
    (∀ y ∈ closedBall (0 : E) r₀.val, ‖ΔG y‖ ≤ C_G * ‖v₁ - v₂‖) ∧
    HolderOnWith (K_G * ‖v₁ - v₂‖).toNNReal weightedAlpha ΔG (closedBall (0 : E) r₀.val) ∧
    (∀ y ∈ closedBall (0 : E) r₀.val, ‖ΔG y + A0 y‖ ≤ C_Q * ‖v₁ - v₂‖) ∧
    HolderOnWith (K_Q * ‖v₁ - v₂‖).toNNReal weightedAlpha (fun y ↦ ΔG y + A0 y)
      (closedBall (0 : E) r₀.val) := by
  intro d_r C_G K_G C_Q K_Q R1 ΔG A0
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hdr : 0 ≤ d_r := Real.rpow_nonneg (by linarith [r₀.pos]) _
  have hR1_norm : ‖R1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    change ‖⟪u, z⟫_ℝ • w‖ ≤ 1 * ‖u‖ * ‖w‖ * ‖z‖
    rw [norm_smul, Real.norm_eq_abs, one_mul]
    calc |⟪u, z⟫_ℝ| * ‖w‖ ≤ (‖u‖ * ‖z‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u z) (norm_nonneg w)
      _ = ‖u‖ * ‖w‖ * ‖z‖ := by ring
  have hR1_apply : ∀ a b : E, ‖R1 a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
    calc ‖R1 a b‖ ≤ ‖R1 a‖ * ‖b‖ := (R1 a).le_opNorm b
      _ ≤ (‖R1‖ * ‖a‖) * ‖b‖ := by gcongr; exact R1.le_opNorm a
      _ ≤ (1 * ‖a‖) * ‖b‖ := by gcongr
      _ = ‖a‖ * ‖b‖ := by ring
  -- Gradient & Hessian bounds for any `w : WeightedC2Alpha D r₀`.
  have hgrad_M : ∀ w : WeightedC2Alpha D r₀, ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖∇ (w ∘ D.chartMap x₀) y‖ ≤ ‖w‖ := fun w y hy ↦ by
    simpa [gradient, LinearIsometryEquiv.norm_map] using (w.chart_bounds_le_norm hx₀).2.1 y hy
  have hgrad_H : ∀ w : WeightedC2Alpha D r₀,
      HolderOnWith (‖w‖ * d_r).toNNReal weightedAlpha (∇ (w ∘ D.chartMap x₀))
        (closedBall (0 : E) r₀.val) := fun w ↦
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
      (fun y hy ↦ ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
        ((w.contDiffAt_chart hx₀ (hsub hy)).fderiv_right (m := 1) (by norm_num))).differentiableAt
          (by norm_num))
      (norm_nonneg w)
      (fun y hy ↦ by
        change ‖fderiv ℝ (∇ (w ∘ D.chartMap x₀)) y‖ ≤ ‖w‖
        rw [← norm_fderiv_fderiv_eq_norm_fderiv_gradient (w.contDiffAt_chart hx₀ (hsub hy))]
        exact norm_fderiv_fderiv_le_iteratedFDeriv_two.trans
          ((w.chart_bounds_le_norm hx₀).2.2.1 y hy))
  have hD2_M : ∀ w : WeightedC2Alpha D r₀, ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖fderiv ℝ (∇ (w ∘ D.chartMap x₀)) y‖ ≤ ‖w‖ := fun w y hy ↦ by
    rw [← norm_fderiv_fderiv_eq_norm_fderiv_gradient (w.contDiffAt_chart hx₀ (hsub hy))]
    exact norm_fderiv_fderiv_le_iteratedFDeriv_two.trans
      ((w.chart_bounds_le_norm hx₀).2.2.1 y hy)
  have hD2_H : ∀ w : WeightedC2Alpha D r₀,
      HolderOnWith ‖w‖.toNNReal weightedAlpha (fderiv ℝ (∇ (w ∘ D.chartMap x₀)))
        (closedBall (0 : E) r₀.val) := fun w ↦ by
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ (norm_nonneg w), dist_eq_norm]
    have hc : ∀ y ∈ closedBall (0 : E) r₀.val, fderiv ℝ (∇ (w ∘ D.chartMap x₀)) y =
        (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y) := fun y hy ↦
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp y
        (((w.contDiffAt_chart hx₀ (hsub hy)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have h1 : ‖fderiv ℝ (∇ (w ∘ D.chartMap x₀)) y₁ - fderiv ℝ (∇ (w ∘ D.chartMap x₀)) y₂‖ ≤
        ‖fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₁ -
          fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₂‖ := by
      rw [hc y₁ hy₁, hc y₂ hy₂, ← ContinuousLinearMap.comp_sub]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      rw [ContinuousLinearMap.comp_apply]
      change ‖(InnerProductSpace.toDual ℝ E).symm _‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.le_opNorm _ z
    have h2 : ‖fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₁ -
        fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₂‖ ≤
        ‖iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
          iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₂ ↦ ?_
      have hev : (fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₁ -
          fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₂) z₁ z₂ =
          (iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
            iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂) ![z₁, z₂] := by
        simp [iteratedFDeriv_two_apply]
      rw [hev]
      calc ‖(iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
              iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂) ![z₁, z₂]‖
          ≤ ‖iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
              iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂‖ * ∏ i : Fin 2, ‖![z₁, z₂] i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
              iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂‖ * ‖z₁‖ * ‖z₂‖ := by
            simp [Fin.prod_univ_two, mul_assoc]
    have h3 := (w.chart_bounds_le_norm hx₀).2.2.2.dist_le hy₁ hy₂
    rw [Real.coe_toNNReal _ (norm_nonneg w), dist_eq_norm] at h3
    exact (h1.trans h2).trans h3
  have hH0_M : ∀ y ∈ closedBall (0 : E) r₀.val, ‖chartLogGrad₀ D x₀ y‖ ≤ Real.sqrt 2 :=
    fun y hy ↦ norm_chartLogGrad₀_le D hr₀ hx₀ (hsub hy)
  have hH0_H : HolderOnWith (4 * d_r).toNNReal weightedAlpha (chartLogGrad₀ D x₀)
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
      (fun y hy ↦ by
        have hyU : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
        have hlog : ContDiffAt ℝ 2 (fun z ↦ Real.log (-D.u₀ (D.chartMap x₀ z))) y := by
          have hu : ContDiffAt ℝ 2 (fun z ↦ -D.u₀ (D.chartMap x₀ z)) y :=
            (((D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hyU)).of_le (by simp)).comp y
              ((D.contDiff_chartMap x₀).contDiffAt.of_le (by simp))).neg
          exact hu.log (D.neg_u₀_pos_of_mem hyU).ne'
        exact ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
          (hlog.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num))
      (by norm_num)
      (fun y hy ↦ norm_fderiv_chartLogGrad₀_le D hr₀ hx₀ (hsub hy))
  -- Algebraic identities for `ΔG` and `ΔG + A0`.
  have hR1_ev : ∀ a b w : E, (R1 a b) w = ⟪a, w⟫_ℝ • b := fun _ _ _ ↦ rfl
  have hgrad_sub : ∀ (a b : WeightedC2Alpha D r₀), ∀ y ∈ closedBall (0 : E) r₀.val,
      ∇ (a ∘ D.chartMap x₀) y - ∇ (b ∘ D.chartMap x₀) y =
        ∇ ((a - b) ∘ D.chartMap x₀) y := fun a b y hy ↦
    (gradient_sub_apply ((a.contDiffAt_chart hx₀ (hsub hy)).differentiableAt (by norm_num))
      ((b.contDiffAt_chart hx₀ (hsub hy)).differentiableAt (by norm_num))).symm
  have hD2_sub : ∀ y ∈ closedBall (0 : E) r₀.val,
      fderiv ℝ (∇ (v₁ ∘ D.chartMap x₀)) y - fderiv ℝ (∇ (v₂ ∘ D.chartMap x₀)) y =
        fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y := fun y hy ↦ by
    have h1 := v₁.contDiffAt_chart hx₀ (hsub hy)
    have h2 := v₂.contDiffAt_chart hx₀ (hsub hy)
    have hev : ∇ ((v₁ - v₂) ∘ D.chartMap x₀) =ᶠ[𝓝 y]
        fun z ↦ ∇ (v₁ ∘ D.chartMap x₀) z - ∇ (v₂ ∘ D.chartMap x₀) z := by
      filter_upwards [h1.eventually (by decide), h2.eventually (by decide)] with z hz1 hz2
      exact gradient_sub_apply (hz1.differentiableAt (by norm_num))
        (hz2.differentiableAt (by norm_num))
    have hd1 : DifferentiableAt ℝ (∇ (v₁ ∘ D.chartMap x₀)) y :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
        (h1.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (∇ (v₂ ∘ D.chartMap x₀)) y :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
        (h2.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
    rw [hev.fderiv_eq]
    exact (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv.symm
  have hΔG_eq : ∀ y ∈ closedBall (0 : E) r₀.val,
      ΔG y =
        -(R1 (chartLogGrad₀ D x₀ y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
          R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y) +
          R1 (∇ (v₁ ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
          R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (∇ (v₂ ∘ D.chartMap x₀) y) +
          fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y) := fun y hy ↦ by
    apply ContinuousLinearMap.ext; intro w
    simp only [ΔG, sub_apply, neg_apply, add_apply, hR1_ev,
      pulledBackMetricOf_apply D v₁ hx₀ (hsub hy) w,
      pulledBackMetricOf_apply D v₂ hx₀ (hsub hy) w]
    have hD2 : fderiv ℝ (∇ (v₁ ∘ D.chartMap x₀)) y w - fderiv ℝ (∇ (v₂ ∘ D.chartMap x₀)) y w =
        fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y w := by
      simpa [sub_apply] using DFunLike.congr_fun (hD2_sub y hy) w
    have hgw : ∇ (v₁ ∘ D.chartMap x₀) y = ∇ (v₂ ∘ D.chartMap x₀) y +
        ∇ ((v₁ - v₂) ∘ D.chartMap x₀) y := by rw [← hgrad_sub v₁ v₂ y hy]; abel
    rw [hgw, ← hD2]
    simp only [inner_add_left, add_smul, smul_add]
    abel
  have hQ_eq : ∀ y ∈ closedBall (0 : E) r₀.val,
      ΔG y + A0 y =
        -(R1 (∇ ((v₂ - v₀) ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
          R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (∇ ((v₂ - v₀) ∘ D.chartMap x₀) y) +
          R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)) := fun y hy ↦ by
    rw [hΔG_eq y hy]
    apply ContinuousLinearMap.ext; intro w
    simp only [A0, add_apply, neg_apply, hR1_ev]
    have hg1 : ∇ (v₁ ∘ D.chartMap x₀) y = ∇ (v₂ ∘ D.chartMap x₀) y +
        ∇ ((v₁ - v₂) ∘ D.chartMap x₀) y := by rw [← hgrad_sub v₁ v₂ y hy]; abel
    have hg2 : ∇ (v₂ ∘ D.chartMap x₀) y = ∇ (v₀ ∘ D.chartMap x₀) y +
        ∇ ((v₂ - v₀) ∘ D.chartMap x₀) y := by rw [← hgrad_sub v₂ v₀ y hy]; abel
    rw [hg1, hg2]
    simp only [inner_add_left, add_smul, smul_add]
    abel
  -- 1. Pointwise bound on `ΔG`.
  have hΔG_pt : ∀ y ∈ closedBall (0 : E) r₀.val, ‖ΔG y‖ ≤ C_G * ‖v₁ - v₂‖ := fun y hy ↦ by
    rw [hΔG_eq y hy, norm_neg]
    have ht1 : ‖R1 (chartLogGrad₀ D x₀ y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)‖ ≤
        Real.sqrt 2 * ‖v₁ - v₂‖ :=
      (hR1_apply _ _).trans (mul_le_mul (hH0_M y hy) (hgrad_M _ y hy) (norm_nonneg _)
        (Real.sqrt_nonneg 2))
    have ht2 : ‖R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y)‖ ≤
        Real.sqrt 2 * ‖v₁ - v₂‖ := by
      have h := (hR1_apply (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y)).trans
        (mul_le_mul (hgrad_M _ y hy) (hH0_M y hy) (norm_nonneg _) (norm_nonneg _))
      linarith
    have ht3 : ‖R1 (∇ (v₁ ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)‖ ≤
        B * ‖v₁ - v₂‖ :=
      (hR1_apply _ _).trans (mul_le_mul ((hgrad_M v₁ y hy).trans hv₁B) (hgrad_M _ y hy)
        (norm_nonneg _) hB)
    have ht4 : ‖R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (∇ (v₂ ∘ D.chartMap x₀) y)‖ ≤
        B * ‖v₁ - v₂‖ := by
      have h := (hR1_apply (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (∇ (v₂ ∘ D.chartMap x₀) y)).trans
        (mul_le_mul (hgrad_M _ y hy) ((hgrad_M v₂ y hy).trans hv₂B) (norm_nonneg _) (norm_nonneg _))
      linarith
    have ht5 : ‖fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y‖ ≤ ‖v₁ - v₂‖ := hD2_M _ y hy
    have htri : ∀ a b c d e : E →L[ℝ] E, ‖a + b + c + d + e‖ ≤
        ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := fun a b c d e ↦ by
      linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
        norm_add_le (a + b) c, norm_add_le a b]
    exact (htri _ _ _ _ _).trans (by dsimp only [C_G]; linarith)
  -- 2. Hölder bound on `ΔG`.
  have hΔG_H : HolderOnWith (K_G * ‖v₁ - v₂‖).toNNReal weightedAlpha ΔG
      (closedBall (0 : E) r₀.val) := by
    have hη_n : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
    have hB1 := holderOnWith_bilinear_apply R1 (Real.sqrt_nonneg 2) hη_n (by positivity)
      (by positivity) hH0_M (hgrad_M (v₁ - v₂)) hH0_H (hgrad_H (v₁ - v₂))
    have hB2 := holderOnWith_bilinear_apply R1 hη_n (Real.sqrt_nonneg 2) (by positivity)
      (by positivity) (hgrad_M (v₁ - v₂)) hH0_M (hgrad_H (v₁ - v₂)) hH0_H
    have hv1_M : ∀ y ∈ closedBall (0 : E) r₀.val, ‖∇ (v₁ ∘ D.chartMap x₀) y‖ ≤ B :=
      fun y hy ↦ (hgrad_M v₁ y hy).trans hv₁B
    have hv2_M : ∀ y ∈ closedBall (0 : E) r₀.val, ‖∇ (v₂ ∘ D.chartMap x₀) y‖ ≤ B :=
      fun y hy ↦ (hgrad_M v₂ y hy).trans hv₂B
    have hv1_H : HolderOnWith (B * d_r).toNNReal weightedAlpha (∇ (v₁ ∘ D.chartMap x₀))
        (closedBall (0 : E) r₀.val) :=
      holderOnWith_mono_const' (hgrad_H v₁) (Real.toNNReal_le_toNNReal (by gcongr))
    have hv2_H : HolderOnWith (B * d_r).toNNReal weightedAlpha (∇ (v₂ ∘ D.chartMap x₀))
        (closedBall (0 : E) r₀.val) :=
      holderOnWith_mono_const' (hgrad_H v₂) (Real.toNNReal_le_toNNReal (by gcongr))
    have hB3 := holderOnWith_bilinear_apply R1 hB hη_n (by positivity) (by positivity)
      hv1_M (hgrad_M (v₁ - v₂)) hv1_H (hgrad_H (v₁ - v₂))
    have hB4 := holderOnWith_bilinear_apply R1 hη_n hB (by positivity) (by positivity)
      (hgrad_M (v₁ - v₂)) hv2_M (hgrad_H (v₁ - v₂)) hv2_H
    have hB5 := hD2_H (v₁ - v₂)
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, hΔG_eq y₁ hy₁, hΔG_eq y₂ hy₂,
      neg_sub_neg, norm_sub_rev]
    have d1 := hB1.dist_le hy₁ hy₂
    have d2 := hB2.dist_le hy₁ hy₂
    have d3 := hB3.dist_le hy₁ hy₂
    have d4 := hB4.dist_le hy₁ hy₂
    have d5 := hB5.dist_le hy₁ hy₂
    have hm1 : 0 ≤ 4 * d_r * ‖v₁ - v₂‖ + Real.sqrt 2 * (‖v₁ - v₂‖ * d_r) := by positivity
    have hm2 : 0 ≤ ‖v₁ - v₂‖ * d_r * Real.sqrt 2 + ‖v₁ - v₂‖ * (4 * d_r) := by positivity
    have hm3 : 0 ≤ B * d_r * ‖v₁ - v₂‖ + B * (‖v₁ - v₂‖ * d_r) := by positivity
    have hm4 : 0 ≤ ‖v₁ - v₂‖ * d_r * B + ‖v₁ - v₂‖ * (B * d_r) := by positivity
    rw [Real.coe_toNNReal _ (mul_nonneg (norm_nonneg R1) hm1), dist_eq_norm] at d1
    rw [Real.coe_toNNReal _ (mul_nonneg (norm_nonneg R1) hm2), dist_eq_norm] at d2
    rw [Real.coe_toNNReal _ (mul_nonneg (norm_nonneg R1) hm3), dist_eq_norm] at d3
    rw [Real.coe_toNNReal _ (mul_nonneg (norm_nonneg R1) hm4), dist_eq_norm] at d4
    rw [Real.coe_toNNReal _ hη_n, dist_eq_norm] at d5
    have htri5 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : E →L[ℝ] E,
        ‖(a₁ + b₁ + c₁ + d₁ + e₁) - (a₂ + b₂ + c₂ + d₂ + e₂)‖ ≤
          ‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖ + ‖d₁ - d₂‖ + ‖e₁ - e₂‖ :=
      fun a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ ↦ by
        have heq' : (a₁ + b₁ + c₁ + d₁ + e₁) - (a₂ + b₂ + c₂ + d₂ + e₂) =
            (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) + (d₁ - d₂) + (e₁ - e₂) := by abel
        rw [heq']
        linarith [norm_add_le ((a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) + (d₁ - d₂)) (e₁ - e₂),
          norm_add_le ((a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂)) (d₁ - d₂),
          norm_add_le ((a₁ - a₂) + (b₁ - b₂)) (c₁ - c₂),
          norm_add_le (a₁ - a₂) (b₁ - b₂)]
    have hsum := (htri5 _ _ _ _ _ _ _ _ _ _).trans
      (add_le_add (add_le_add (add_le_add (add_le_add d1 d2) d3) d4) d5)
    have hR1_le : ∀ x : ℝ, 0 ≤ x → ‖R1‖ * x ≤ x := fun x hx ↦ by
      simpa using mul_le_mul_of_nonneg_right hR1_norm hx
    have h1' := hR1_le _ hm1
    have h2' := hR1_le _ hm2
    have h3' := hR1_le _ hm3
    have h4' := hR1_le _ hm4
    have hcoef : ‖R1‖ * (4 * d_r * ‖v₁ - v₂‖ + Real.sqrt 2 * (‖v₁ - v₂‖ * d_r)) +
        ‖R1‖ * (‖v₁ - v₂‖ * d_r * Real.sqrt 2 + ‖v₁ - v₂‖ * (4 * d_r)) +
        ‖R1‖ * (B * d_r * ‖v₁ - v₂‖ + B * (‖v₁ - v₂‖ * d_r)) +
        ‖R1‖ * (‖v₁ - v₂‖ * d_r * B + ‖v₁ - v₂‖ * (B * d_r)) + ‖v₁ - v₂‖ ≤
        K_G * ‖v₁ - v₂‖ := by
      dsimp only [K_G]; linarith
    have hrp : 0 ≤ dist y₁ y₂ ^ (weightedAlpha : ℝ) := Real.rpow_nonneg dist_nonneg _
    calc _ ≤ (‖R1‖ * (4 * d_r * ‖v₁ - v₂‖ + Real.sqrt 2 * (‖v₁ - v₂‖ * d_r)) +
            ‖R1‖ * (‖v₁ - v₂‖ * d_r * Real.sqrt 2 + ‖v₁ - v₂‖ * (4 * d_r)) +
            ‖R1‖ * (B * d_r * ‖v₁ - v₂‖ + B * (‖v₁ - v₂‖ * d_r)) +
            ‖R1‖ * (‖v₁ - v₂‖ * d_r * B + ‖v₁ - v₂‖ * (B * d_r)) + ‖v₁ - v₂‖) *
            dist y₁ y₂ ^ (weightedAlpha : ℝ) := hsum.trans_eq (by ring)
      _ ≤ (K_G * ‖v₁ - v₂‖) * dist y₁ y₂ ^ (weightedAlpha : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hrp
  -- 3. Pointwise bound on `ΔG + A0`.
  have hQ_pt : ∀ y ∈ closedBall (0 : E) r₀.val, ‖ΔG y + A0 y‖ ≤ C_Q * ‖v₁ - v₂‖ := fun y hy ↦ by
    rw [hQ_eq y hy, norm_neg]
    have ht1 : ‖R1 (∇ ((v₂ - v₀) ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)‖ ≤
        ‖v₂ - v₀‖ * ‖v₁ - v₂‖ :=
      (hR1_apply _ _).trans (mul_le_mul (hgrad_M _ y hy) (hgrad_M _ y hy)
        (norm_nonneg _) (norm_nonneg _))
    have ht2 : ‖R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (∇ ((v₂ - v₀) ∘ D.chartMap x₀) y)‖ ≤
        ‖v₂ - v₀‖ * ‖v₁ - v₂‖ := by
      have h := (hR1_apply (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)
        (∇ ((v₂ - v₀) ∘ D.chartMap x₀) y)).trans
        (mul_le_mul (hgrad_M _ y hy) (hgrad_M _ y hy) (norm_nonneg _) (norm_nonneg _))
      linarith
    have ht3 : ‖R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)‖ ≤
        ‖v₁ - v₂‖ * ‖v₁ - v₂‖ :=
      (hR1_apply _ _).trans (mul_le_mul (hgrad_M _ y hy) (hgrad_M _ y hy)
        (norm_nonneg _) (norm_nonneg _))
    have htri3 : ∀ a b c : E →L[ℝ] E, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c ↦ by
      linarith [norm_add_le (a + b) c, norm_add_le a b]
    have hnn : 0 ≤ ‖v₁ - v₂‖ * ‖v₁ - v₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hcq : C_Q * ‖v₁ - v₂‖ =
        2 * (‖v₂ - v₀‖ * ‖v₁ - v₂‖) + 2 * (‖v₁ - v₂‖ * ‖v₁ - v₂‖) := by
      dsimp only [C_Q]; ring
    exact (htri3 _ _ _).trans (by linarith)
  -- 4. Hölder bound on `ΔG + A0`.
  have hQ_H : HolderOnWith (K_Q * ‖v₁ - v₂‖).toNNReal weightedAlpha (fun y ↦ ΔG y + A0 y)
      (closedBall (0 : E) r₀.val) := by
    have hη_n : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
    have hd_n : 0 ≤ ‖v₂ - v₀‖ := norm_nonneg _
    have hKQ_nn : 0 ≤ K_Q := by dsimp only [K_Q]; positivity
    have hB1 := holderOnWith_bilinear_apply R1 hd_n hη_n (mul_nonneg hd_n hdr) (mul_nonneg hη_n hdr)
      (hgrad_M (v₂ - v₀)) (hgrad_M (v₁ - v₂)) (hgrad_H (v₂ - v₀)) (hgrad_H (v₁ - v₂))
    have hB2 := holderOnWith_bilinear_apply R1 hη_n hd_n (mul_nonneg hη_n hdr) (mul_nonneg hd_n hdr)
      (hgrad_M (v₁ - v₂)) (hgrad_M (v₂ - v₀)) (hgrad_H (v₁ - v₂)) (hgrad_H (v₂ - v₀))
    have hB3 := holderOnWith_bilinear_apply R1 hη_n hη_n (mul_nonneg hη_n hdr) (mul_nonneg hη_n hdr)
      (hgrad_M (v₁ - v₂)) (hgrad_M (v₁ - v₂)) (hgrad_H (v₁ - v₂)) (hgrad_H (v₁ - v₂))
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ (mul_nonneg hKQ_nn hη_n), dist_eq_norm, hQ_eq y₁ hy₁, hQ_eq y₂ hy₂,
      neg_sub_neg, norm_sub_rev]
    have d1 := hB1.dist_le hy₁ hy₂
    have d2 := hB2.dist_le hy₁ hy₂
    have d3 := hB3.dist_le hy₁ hy₂
    have hm1 : 0 ≤ ‖v₂ - v₀‖ * d_r * ‖v₁ - v₂‖ + ‖v₂ - v₀‖ * (‖v₁ - v₂‖ * d_r) :=
      add_nonneg (mul_nonneg (mul_nonneg hd_n hdr) hη_n) (mul_nonneg hd_n (mul_nonneg hη_n hdr))
    have hm2 : 0 ≤ ‖v₁ - v₂‖ * d_r * ‖v₂ - v₀‖ + ‖v₁ - v₂‖ * (‖v₂ - v₀‖ * d_r) :=
      add_nonneg (mul_nonneg (mul_nonneg hη_n hdr) hd_n) (mul_nonneg hη_n (mul_nonneg hd_n hdr))
    have hm3 : 0 ≤ ‖v₁ - v₂‖ * d_r * ‖v₁ - v₂‖ + ‖v₁ - v₂‖ * (‖v₁ - v₂‖ * d_r) :=
      add_nonneg (mul_nonneg (mul_nonneg hη_n hdr) hη_n) (mul_nonneg hη_n (mul_nonneg hη_n hdr))
    rw [Real.coe_toNNReal _ (mul_nonneg (norm_nonneg R1) hm1), dist_eq_norm] at d1
    rw [Real.coe_toNNReal _ (mul_nonneg (norm_nonneg R1) hm2), dist_eq_norm] at d2
    rw [Real.coe_toNNReal _ (mul_nonneg (norm_nonneg R1) hm3), dist_eq_norm] at d3
    have htri3 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : E →L[ℝ] E,
        ‖(a₁ + b₁ + c₁) - (a₂ + b₂ + c₂)‖ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖ :=
      fun a₁ a₂ b₁ b₂ c₁ c₂ ↦ by
        have heq' : (a₁ + b₁ + c₁) - (a₂ + b₂ + c₂) =
            (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) := by abel
        rw [heq']
        linarith [norm_add_le ((a₁ - a₂) + (b₁ - b₂)) (c₁ - c₂), norm_add_le (a₁ - a₂) (b₁ - b₂)]
    have hsum := (htri3 _ _ _ _ _ _).trans (add_le_add (add_le_add d1 d2) d3)
    have hR1_le : ∀ x : ℝ, 0 ≤ x → ‖R1‖ * x ≤ x := fun x hx ↦ by
      simpa using mul_le_mul_of_nonneg_right hR1_norm hx
    have h1' := hR1_le _ hm1
    have h2' := hR1_le _ hm2
    have h3' := hR1_le _ hm3
    have hcoef : ‖R1‖ * (‖v₂ - v₀‖ * d_r * ‖v₁ - v₂‖ + ‖v₂ - v₀‖ * (‖v₁ - v₂‖ * d_r)) +
        ‖R1‖ * (‖v₁ - v₂‖ * d_r * ‖v₂ - v₀‖ + ‖v₁ - v₂‖ * (‖v₂ - v₀‖ * d_r)) +
        ‖R1‖ * (‖v₁ - v₂‖ * d_r * ‖v₁ - v₂‖ + ‖v₁ - v₂‖ * (‖v₁ - v₂‖ * d_r)) ≤
        K_Q * ‖v₁ - v₂‖ := by
      have hnn : 0 ≤ d_r * ‖v₁ - v₂‖ * ‖v₁ - v₂‖ := mul_nonneg (mul_nonneg hdr hη_n) hη_n
      have hsum3 :
          (‖v₂ - v₀‖ * d_r * ‖v₁ - v₂‖ + ‖v₂ - v₀‖ * (‖v₁ - v₂‖ * d_r)) +
          (‖v₁ - v₂‖ * d_r * ‖v₂ - v₀‖ + ‖v₁ - v₂‖ * (‖v₂ - v₀‖ * d_r)) +
          (‖v₁ - v₂‖ * d_r * ‖v₁ - v₂‖ + ‖v₁ - v₂‖ * (‖v₁ - v₂‖ * d_r)) +
          2 * (d_r * ‖v₁ - v₂‖ * ‖v₁ - v₂‖) = K_Q * ‖v₁ - v₂‖ := by
        dsimp only [K_Q]; ring
      linarith
    have hrp : 0 ≤ dist y₁ y₂ ^ (weightedAlpha : ℝ) := Real.rpow_nonneg dist_nonneg _
    calc _ ≤ (‖R1‖ * (‖v₂ - v₀‖ * d_r * ‖v₁ - v₂‖ + ‖v₂ - v₀‖ * (‖v₁ - v₂‖ * d_r)) +
            ‖R1‖ * (‖v₁ - v₂‖ * d_r * ‖v₂ - v₀‖ + ‖v₁ - v₂‖ * (‖v₂ - v₀‖ * d_r)) +
            ‖R1‖ * (‖v₁ - v₂‖ * d_r * ‖v₁ - v₂‖ + ‖v₁ - v₂‖ * (‖v₁ - v₂‖ * d_r))) *
            dist y₁ y₂ ^ (weightedAlpha : ℝ) := hsum.trans_eq (by ring)
      _ ≤ (K_Q * ‖v₁ - v₂‖) * dist y₁ y₂ ^ (weightedAlpha : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hrp
  exact ⟨hΔG_pt, hΔG_H, hQ_pt, hQ_H⟩

/-- Uniform invertibility, operator norm, and `C^{0,α}` Hölder bounds for the inverse pulled-back
metric `y ↦ (pulledBackMetricOf D v x₀ y)⁻¹` on `closedBall 0 r₀.val`. -/
private lemma pulledBackMetricOf_inv_bounds {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {lam_g Lam_g M_G B : ℝ}
    (hlam_g : 0 < lam_g) (hLam_g : lam_g ≤ Lam_g) (hMG_nn : 0 ≤ M_G)
    (hMG : ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
      ‖fderiv ℝ (D.pulledBackMetric x₀) y‖ ≤ M_G)
    (hB : 0 ≤ B) {v : WeightedC2Alpha D r₀} (hvB : ‖v‖ ≤ B)
    (hv_eq : ∀ x ∈ D.domain, ∀ w : E,
      lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
        ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ∧
      ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ≤
        Lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ)
    {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    let d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
    let M_A : ℝ := 2 / lam_g
    let K_Gm : ℝ := M_G * d_r + 2 * (4 * d_r * B + Real.sqrt 2 * (B * d_r)) +
      4 * B * (B * d_r) + B
    let K_A : ℝ := M_A ^ 2 * K_Gm
    (∀ y ∈ closedBall (0 : E) r₀.val,
      IsUnit (pulledBackMetricOf D v x₀ y) ∧
      ‖Ring.inverse (pulledBackMetricOf D v x₀ y)‖ ≤ M_A) ∧
    HolderOnWith K_A.toNNReal weightedAlpha
      (fun y ↦ Ring.inverse (pulledBackMetricOf D v x₀ y))
      (closedBall (0 : E) r₀.val) := by
  intro d_r M_A K_Gm K_A
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hdr : 0 ≤ d_r := Real.rpow_nonneg (by linarith [r₀.pos]) _
  have hMA : 0 ≤ M_A := div_nonneg zero_le_two hlam_g.le
  have hKGm : 0 ≤ K_Gm := by
    have h1 : 0 ≤ M_G * d_r := mul_nonneg hMG_nn hdr
    have h2 : 0 ≤ 4 * d_r * B := mul_nonneg (mul_nonneg (by norm_num) hdr) hB
    have h3 : 0 ≤ Real.sqrt 2 * (B * d_r) :=
      mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hB hdr)
    have h4 : 0 ≤ 4 * B * (B * d_r) := mul_nonneg (mul_nonneg (by norm_num) hB) (mul_nonneg hB hdr)
    dsimp only [K_Gm]; linarith
  have hKA : 0 ≤ K_A := mul_nonneg (sq_nonneg M_A) hKGm
  have hU_and_norm : ∀ y ∈ closedBall (0 : E) r₀.val,
      IsUnit (pulledBackMetricOf D v x₀ y) ∧
      ‖Ring.inverse (pulledBackMetricOf D v x₀ y)‖ ≤ M_A := fun y hy ↦ by
    have hell := pulledBackMetricOf_elliptic D hr₀ hlam_g hLam_g hv_eq hx₀ (hsub hy)
    refine ⟨isUnit_of_forall_inner_pos fun w hw ↦
      lt_of_lt_of_le (mul_pos (half_pos hlam_g) (sq_pos_of_pos (norm_pos_iff.mpr hw)))
        (hell.1 w).1, hell.2.2⟩
  have hdiff0 := chart_metric_diff_bounds D hr₀ hB (v₀ := 0) (v₁ := v) (v₂ := 0)
    (by simpa using hB) hvB (by simpa using hB) hx₀
  have hG0_H : HolderOnWith (M_G * d_r).toNNReal weightedAlpha (D.pulledBackMetric x₀)
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
      (fun y hy ↦ by
        have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
        have hu : ContDiffAt ℝ 3 D.u₀ (D.chartMap x₀ y) :=
          (D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hx)).of_le (by simp)
        have hinv : DifferentiableAt ℝ (fun z ↦ (-D.u₀ z)⁻¹) (D.chartMap x₀ y) :=
          ((hasDerivAt_inv (D.neg_u₀_pos_of_mem hx).ne').comp_hasFDerivAt (D.chartMap x₀ y)
            (hu.differentiableAt (by norm_num)).hasFDerivAt.neg).differentiableAt
        have hgrad : ContDiffAt ℝ 2 (∇ D.u₀) (D.chartMap x₀ y) :=
          (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
            (hu.fderiv_right (m := 2) (by norm_num))
        have hhess : DifferentiableAt ℝ (fderiv ℝ (∇ D.u₀)) (D.chartMap x₀ y) :=
          (hgrad.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hg : DifferentiableAt ℝ D.blaschkeMetric (D.chartMap x₀ y) := hinv.smul hhess
        let hS := D.chartInvSqrt x₀
        have hconj : DifferentiableAt ℝ (fun z ↦ hS ∘L D.blaschkeMetric z ∘L hS)
            (D.chartMap x₀ y) :=
          ((ContinuousLinearMap.compL ℝ E E E hS).hasFDerivAt.comp _
            (((ContinuousLinearMap.compL ℝ E E E).flip hS).hasFDerivAt.comp _
              hg.hasFDerivAt)).differentiableAt
        exact hconj.comp y ((D.contDiff_chartMap x₀).contDiffAt.differentiableAt (by simp)))
      hMG_nn (fun y hy ↦ hMG x₀ hx₀ y (hsub hy))
  have hG0_eq : ∀ y, pulledBackMetricOf D (0 : WeightedC2Alpha D r₀) x₀ y =
      D.pulledBackMetric x₀ y := fun y ↦ by
    have heq0 : weightedPotential D (0 : WeightedC2Alpha D r₀) = D.u₀ :=
      funext (weightedPotential_zero D)
    change D.chartInvSqrt x₀ ∘L blaschkeMetricOf (weightedPotential D 0) (D.chartMap x₀ y) ∘L
        D.chartInvSqrt x₀ =
      D.chartInvSqrt x₀ ∘L D.blaschkeMetric (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀
    rw [heq0, blaschkeMetricOf_u₀]
  have hKdiff_nn : 0 ≤ (2 * (4 * d_r + Real.sqrt 2 * d_r) + 4 * B * d_r + 1) := by
    have h1 : 0 ≤ 4 * d_r := mul_nonneg (by norm_num) hdr
    have h2 : 0 ≤ Real.sqrt 2 * d_r := mul_nonneg (Real.sqrt_nonneg 2) hdr
    have h3 : 0 ≤ 4 * B * d_r := mul_nonneg (mul_nonneg (by norm_num) hB) hdr
    linarith
  have hGv_H : HolderOnWith K_Gm.toNNReal weightedAlpha (pulledBackMetricOf D v x₀)
      (closedBall (0 : E) r₀.val) := by
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ hKGm, dist_eq_norm]
    have h1 := hG0_H.dist_le hy₁ hy₂
    have h2 := hdiff0.2.1.dist_le hy₁ hy₂
    rw [Real.coe_toNNReal _ (mul_nonneg hMG_nn hdr), dist_eq_norm] at h1
    rw [Real.coe_toNNReal _ (mul_nonneg hKdiff_nn (norm_nonneg _)), dist_eq_norm] at h2
    simp only [sub_zero, hG0_eq] at h2
    have hsplit : pulledBackMetricOf D v x₀ y₁ - pulledBackMetricOf D v x₀ y₂ =
        (D.pulledBackMetric x₀ y₁ - D.pulledBackMetric x₀ y₂) +
        ((pulledBackMetricOf D v x₀ y₁ - D.pulledBackMetric x₀ y₁) -
          (pulledBackMetricOf D v x₀ y₂ - D.pulledBackMetric x₀ y₂)) := by abel
    rw [hsplit]
    have hcoef : M_G * d_r +
        (2 * (4 * d_r + Real.sqrt 2 * d_r) + 4 * B * d_r + 1) * ‖v‖ ≤ K_Gm := by
      have h1' : (2 * (4 * d_r + Real.sqrt 2 * d_r) + 4 * B * d_r + 1) * ‖v‖ ≤
          (2 * (4 * d_r + Real.sqrt 2 * d_r) + 4 * B * d_r + 1) * B :=
        mul_le_mul_of_nonneg_left hvB hKdiff_nn
      have h2' : (2 * (4 * d_r + Real.sqrt 2 * d_r) + 4 * B * d_r + 1) * B =
          2 * (4 * d_r * B + Real.sqrt 2 * (B * d_r)) + 4 * B * (B * d_r) + B := by ring
      dsimp only [K_Gm]; linarith
    have hrp : 0 ≤ dist y₁ y₂ ^ (weightedAlpha : ℝ) := Real.rpow_nonneg dist_nonneg _
    calc ‖(D.pulledBackMetric x₀ y₁ - D.pulledBackMetric x₀ y₂) +
          ((pulledBackMetricOf D v x₀ y₁ - D.pulledBackMetric x₀ y₁) -
            (pulledBackMetricOf D v x₀ y₂ - D.pulledBackMetric x₀ y₂))‖
        ≤ ‖D.pulledBackMetric x₀ y₁ - D.pulledBackMetric x₀ y₂‖ +
          ‖(pulledBackMetricOf D v x₀ y₁ - D.pulledBackMetric x₀ y₁) -
            (pulledBackMetricOf D v x₀ y₂ - D.pulledBackMetric x₀ y₂)‖ := norm_add_le _ _
      _ ≤ (M_G * d_r + (2 * (4 * d_r + Real.sqrt 2 * d_r) + 4 * B * d_r + 1) * ‖v‖) *
            dist y₁ y₂ ^ (weightedAlpha : ℝ) := by linarith
      _ ≤ K_Gm * dist y₁ y₂ ^ (weightedAlpha : ℝ) := mul_le_mul_of_nonneg_right hcoef hrp
  refine ⟨hU_and_norm, ?_⟩
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ hKA, dist_eq_norm,
    ringInverse_sub_ringInverse (hU_and_norm y₁ hy₁).1 (hU_and_norm y₂ hy₂).1]
  have hGd := hGv_H.dist_le hy₂ hy₁
  rw [Real.coe_toNNReal _ hKGm, dist_eq_norm, dist_comm] at hGd
  have hA1 := (hU_and_norm y₁ hy₁).2
  have hA2 := (hU_and_norm y₂ hy₂).2
  calc ‖Ring.inverse (pulledBackMetricOf D v x₀ y₁) ∘L
          (pulledBackMetricOf D v x₀ y₂ - pulledBackMetricOf D v x₀ y₁) ∘L
          Ring.inverse (pulledBackMetricOf D v x₀ y₂)‖
      ≤ ‖Ring.inverse (pulledBackMetricOf D v x₀ y₁)‖ *
          (‖pulledBackMetricOf D v x₀ y₂ - pulledBackMetricOf D v x₀ y₁‖ *
            ‖Ring.inverse (pulledBackMetricOf D v x₀ y₂)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ M_A * ((K_Gm * dist y₁ y₂ ^ (weightedAlpha : ℝ)) * M_A) := by gcongr
    _ = K_A * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by dsimp only [K_A]; ring

/-- Pointwise algebraic decomposition of the strict-derivative remainder
`mongeAmpereMap v₁ - mongeAmpereMap v₂ - L_{v₀}(v₁ - v₂)` into three quadratic terms in a chart. -/
private lemma mongeAmpere_rem_decomp {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {v₀ v₁ v₂ : WeightedC2Alpha D r₀}
    (hv₀ : IsAdmissibleWeight D r₀ v₀) (hv₁ : IsAdmissibleWeight D r₀ v₁)
    (hv₂ : IsAdmissibleWeight D r₀ v₂) {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) r₀.val)
    (hG0_u : IsUnit (pulledBackMetricOf D v₀ x₀ y))
    (hG2_u : IsUnit (pulledBackMetricOf D v₂ x₀ y)) :
    let R1 : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.smulRightL ℝ E E).comp
        (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
    let ΔG : E →L[ℝ] E := pulledBackMetricOf D v₁ x₀ y - pulledBackMetricOf D v₂ x₀ y
    let A0 : E →L[ℝ] E :=
      fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y +
        R1 (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
        R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y)
    (mongeAmpereMap D hr₀ v₁ - mongeAmpereMap D hr₀ v₂ -
      linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1)) (v₁ - v₂)) (D.chartMap x₀ y) =
      -logDetSubTrace (Ring.inverse (pulledBackMetricOf D v₂ x₀ y) ∘L ΔG) +
      -LinearMap.trace ℝ E
        ((Ring.inverse (pulledBackMetricOf D v₂ x₀ y) -
          Ring.inverse (pulledBackMetricOf D v₀ x₀ y)) ∘L ΔG).toLinearMap +
      -LinearMap.trace ℝ E
        (Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L (ΔG + A0)).toLinearMap := by
  intro R1 ΔG A0
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
  have h1 : (mongeAmpereMap D hr₀ v₁) (D.chartMap x₀ y) =
      -Real.log (D.F₀ (D.chartMap x₀ y)) - (2 * (n : ℝ) + 2) * v₁ (D.chartMap x₀ y) -
        Real.log (pulledBackMetricOf D v₁ x₀ y).det + Real.log (D.pulledBackMetric x₀ y).det := by
    rw [mongeAmpereMap_apply D hr₀ hv₁ hx,
      neg_log_mongeAmpere_chartMap_eq D hv₁ hx₀ (hsub hy)]
  have h2 : (mongeAmpereMap D hr₀ v₂) (D.chartMap x₀ y) =
      -Real.log (D.F₀ (D.chartMap x₀ y)) - (2 * (n : ℝ) + 2) * v₂ (D.chartMap x₀ y) -
        Real.log (pulledBackMetricOf D v₂ x₀ y).det + Real.log (D.pulledBackMetric x₀ y).det := by
    rw [mongeAmpereMap_apply D hr₀ hv₂ hx,
      neg_log_mongeAmpere_chartMap_eq D hv₂ hx₀ (hsub hy)]
  have hR1_eq : ∀ a b : E, R1 a b = (InnerProductSpace.toDual ℝ E a).smulRight b := fun _ _ ↦ rfl
  have hL : (linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1)) (v₁ - v₂)) (D.chartMap x₀ y) =
      LinearMap.trace ℝ E (Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L A0).toLinearMap -
        (2 * (n : ℝ) + 2) * (v₁ - v₂) (D.chartMap x₀ y) := by
    rw [linearOpCLM_apply D hr₀ v₀ hv₀ _ _ _ hx,
      linearOp_chartMap_eq D hv₀ hx₀ (hsub hy)
        ((v₁ - v₂).contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))]
    have hG0_sym := isSymmetric_ringInverse (isSymmetric_pulledBackMetricOf D v₀ hx₀ (hsub hy))
      hG0_u
    have htrA : LinearMap.trace ℝ E
        (Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L A0).toLinearMap =
        LinearMap.trace ℝ E ((Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L
          fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y).toLinearMap) +
        2 * ⟪Ring.inverse (pulledBackMetricOf D v₀ x₀ y)
          (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y),
          ∇ ((v₁ - v₂) ∘ D.chartMap x₀) y⟫_ℝ := by
      have hA0_rw : A0 =
          fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y +
          (InnerProductSpace.toDual ℝ E (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y)).smulRight
            (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
          (InnerProductSpace.toDual ℝ E (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)).smulRight
            (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y) := by
        dsimp only [A0]; rw [hR1_eq, hR1_eq]
      rw [hA0_rw, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_add,
        map_add, map_add, trace_comp_smulRight, trace_comp_smulRight]
      have hsym_eq : ⟪chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y,
          Ring.inverse (pulledBackMetricOf D v₀ x₀ y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)⟫_ℝ =
          ⟪Ring.inverse (pulledBackMetricOf D v₀ x₀ y)
            (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y),
            ∇ ((v₁ - v₂) ∘ D.chartMap x₀) y⟫_ℝ :=
        (hG0_sym _ _).symm
      rw [hsym_eq, real_inner_comm (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y)]
      ring
    rw [htrA]
    simp only [Function.comp_apply]
    ring
  let M : E →L[ℝ] E := Ring.inverse (pulledBackMetricOf D v₂ x₀ y) ∘L ΔG
  have hfac : pulledBackMetricOf D v₁ x₀ y =
      pulledBackMetricOf D v₂ x₀ y ∘L (ContinuousLinearMap.id ℝ E + M) := by
    have hinv : pulledBackMetricOf D v₂ x₀ y ∘L Ring.inverse (pulledBackMetricOf D v₂ x₀ y) =
        ContinuousLinearMap.id ℝ E := Ring.mul_inverse_cancel _ hG2_u
    simp only [M, ΔG, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id,
      ← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp, add_sub_cancel]
  have hdet_mul : (pulledBackMetricOf D v₁ x₀ y).det =
      (pulledBackMetricOf D v₂ x₀ y).det * (ContinuousLinearMap.id ℝ E + M).det := by
    rw [hfac]
    exact LinearMap.det_comp _ _
  have hdet1_pos := det_pulledBackMetricOf_pos D hv₁ hx₀ (hsub hy)
  have hdet2_pos := det_pulledBackMetricOf_pos D hv₂ hx₀ (hsub hy)
  have hdetM_pos : 0 < (ContinuousLinearMap.id ℝ E + M).det := by
    have hpos : 0 < (pulledBackMetricOf D v₂ x₀ y).det *
        (ContinuousLinearMap.id ℝ E + M).det := by rwa [← hdet_mul]
    exact pos_of_mul_pos_right hpos hdet2_pos.le
  have hlog_sub : Real.log (pulledBackMetricOf D v₁ x₀ y).det -
      Real.log (pulledBackMetricOf D v₂ x₀ y).det =
      logDetSubTrace M + LinearMap.trace ℝ E M.toLinearMap := by
    rw [hdet_mul, Real.log_mul hdet2_pos.ne' hdetM_pos.ne', logDetSubTrace_def]
    ring
  have htr_split : LinearMap.trace ℝ E M.toLinearMap +
      LinearMap.trace ℝ E (Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L A0).toLinearMap =
      LinearMap.trace ℝ E ((Ring.inverse (pulledBackMetricOf D v₂ x₀ y) -
        Ring.inverse (pulledBackMetricOf D v₀ x₀ y)) ∘L ΔG).toLinearMap +
      LinearMap.trace ℝ E
        (Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L (ΔG + A0)).toLinearMap := by
    simp only [M, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
      map_sub, map_add]
    ring
  have hrem_val :
      (mongeAmpereMap D hr₀ v₁ - mongeAmpereMap D hr₀ v₂ -
        linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1)) (v₁ - v₂)) (D.chartMap x₀ y) =
      (mongeAmpereMap D hr₀ v₁) (D.chartMap x₀ y) -
      (mongeAmpereMap D hr₀ v₂) (D.chartMap x₀ y) -
      (linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1)) (v₁ - v₂)) (D.chartMap x₀ y) := rfl
  have hvsub : (v₁ - v₂) (D.chartMap x₀ y) = v₁ (D.chartMap x₀ y) - v₂ (D.chartMap x₀ y) := rfl
  rw [hrem_val, h1, h2, hL, hvsub]
  linarith

private lemma abs_trace_le_finrank_mul_norm (A : E →L[ℝ] E) :
    |LinearMap.trace ℝ E A.toLinearMap| ≤ (n : ℝ) * ‖A‖ := by
  rw [trace_toLinearMap_eq_coordMatrix_trace, Matrix.trace]
  simp only [Matrix.diag_apply]
  calc |∑ i : Fin n, coordMatrix A i i|
      ≤ ∑ i : Fin n, |coordMatrix A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖A‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [coordMatrix_apply]
        set ei : E := EuclideanSpace.single i (1 : ℝ)
        have h1 : ‖ei‖ = 1 := by
          have hsq : ‖ei‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]; simp [ei]
          nlinarith [norm_nonneg ei]
        calc |⟪A ei, ei⟫_ℝ| ≤ ‖A ei‖ * ‖ei‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖ei‖) * ‖ei‖ := by gcongr; exact A.le_opNorm ei
          _ = ‖A‖ := by rw [h1, mul_one, mul_one]
    _ = (n : ℝ) * ‖A‖ := by simp

/-- Per-chart `C^{0,α}` quadratic remainder estimate for `mongeAmpereMap`, parameterized by plain
real constants to avoid nested `let`-expansion overhead. -/
private lemma chart_mongeAmpere_rem_bound {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {v₀ v₁ v₂ : WeightedC2Alpha D r₀}
    (hv₀ : IsAdmissibleWeight D r₀ v₀) (hv₁ : IsAdmissibleWeight D r₀ v₁)
    (hv₂ : IsAdmissibleWeight D r₀ v₂) {x₀ : E} (hx₀ : x₀ ∈ D.domain)
    {M_A K_A C_G K_G K_φ d_r ρ : ℝ}
    (hMA : 0 ≤ M_A) (hKA : 0 ≤ K_A) (hCG : 0 ≤ C_G) (hKG : 0 ≤ K_G)
    (hKφ : 0 ≤ K_φ) (hdr : 0 ≤ d_r) (hρ : 0 ≤ ρ)
    (hη_le_ρ : ‖v₁ - v₂‖ ≤ ρ) (h2_le_ρ : ‖v₂ - v₀‖ ≤ ρ)
    (hρ_small : (M_A * C_G) * ρ ≤ 1 / 2)
    (hφ_bnd : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 / 2 →
      ∀ A B : E →L[ℝ] E, ‖A‖ ≤ r → ‖B‖ ≤ r →
        |logDetSubTrace A| ≤ K_φ * ‖A‖ ^ 2 ∧
        |logDetSubTrace A - logDetSubTrace B| ≤ K_φ * r * ‖A - B‖)
    (hG2_inv : ∀ y ∈ closedBall (0 : E) r₀.val,
      IsUnit (pulledBackMetricOf D v₂ x₀ y) ∧ ‖Ring.inverse (pulledBackMetricOf D v₂ x₀ y)‖ ≤ M_A)
    (hG2_inv_H : HolderOnWith K_A.toNNReal weightedAlpha
      (fun y ↦ Ring.inverse (pulledBackMetricOf D v₂ x₀ y)) (closedBall (0 : E) r₀.val))
    (hG0_inv : ∀ y ∈ closedBall (0 : E) r₀.val,
      IsUnit (pulledBackMetricOf D v₀ x₀ y) ∧ ‖Ring.inverse (pulledBackMetricOf D v₀ x₀ y)‖ ≤ M_A)
    (hG0_inv_H : HolderOnWith K_A.toNNReal weightedAlpha
      (fun y ↦ Ring.inverse (pulledBackMetricOf D v₀ x₀ y)) (closedBall (0 : E) r₀.val))
    (hΔG_pt : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖pulledBackMetricOf D v₁ x₀ y - pulledBackMetricOf D v₂ x₀ y‖ ≤ C_G * ‖v₁ - v₂‖)
    (hΔG_H : HolderOnWith (K_G * ‖v₁ - v₂‖).toNNReal weightedAlpha
      (fun y ↦ pulledBackMetricOf D v₁ x₀ y - pulledBackMetricOf D v₂ x₀ y)
      (closedBall (0 : E) r₀.val))
    (hG02_pt : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y‖ ≤ C_G * ‖v₀ - v₂‖)
    (hG02_H : HolderOnWith (K_G * ‖v₀ - v₂‖).toNNReal weightedAlpha
      (fun y ↦ pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y)
      (closedBall (0 : E) r₀.val))
    (hQ_pt : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖pulledBackMetricOf D v₁ x₀ y - pulledBackMetricOf D v₂ x₀ y +
        (fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y +
          ((ContinuousLinearMap.smulRightL ℝ E E).comp
            (InnerProductSpace.toDual ℝ E).toContinuousLinearMap)
            (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
          ((ContinuousLinearMap.smulRightL ℝ E E).comp
            (InnerProductSpace.toDual ℝ E).toContinuousLinearMap)
            (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y))‖ ≤
        2 * (‖v₂ - v₀‖ + ‖v₁ - v₂‖) * ‖v₁ - v₂‖)
    (hQ_H : HolderOnWith (4 * d_r * (‖v₂ - v₀‖ + ‖v₁ - v₂‖) * ‖v₁ - v₂‖).toNNReal weightedAlpha
      (fun y ↦ pulledBackMetricOf D v₁ x₀ y - pulledBackMetricOf D v₂ x₀ y +
        (fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y +
          ((ContinuousLinearMap.smulRightL ℝ E E).comp
            (InnerProductSpace.toDual ℝ E).toContinuousLinearMap)
            (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
          ((ContinuousLinearMap.smulRightL ℝ E E).comp
            (InnerProductSpace.toDual ℝ E).toContinuousLinearMap)
            (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y)))
      (closedBall (0 : E) r₀.val)) :
    let C_Mpt : ℝ := M_A * C_G
    let C_Mho : ℝ := K_A * C_G + M_A * K_G
    let C_1 : ℝ := K_φ * C_Mpt * (C_Mpt + C_Mho)
    let C_invpt : ℝ := M_A ^ 2 * C_G
    let C_invho : ℝ := (K_A * M_A + M_A * K_A) * C_G + M_A ^ 2 * K_G
    let C_2 : ℝ := (n : ℝ) * (C_invpt * C_G + C_invho * C_G + C_invpt * K_G)
    let C_3 : ℝ := (n : ℝ) * (M_A * 4 + K_A * 4 + M_A * (8 * d_r))
    chartC0AlphaNorm D r₀
      (mongeAmpereMap D hr₀ v₁ - mongeAmpereMap D hr₀ v₂ -
        linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1)) (v₁ - v₂)) x₀ ≤
      (C_1 + C_2 + C_3) * ρ * ‖v₁ - v₂‖ := by
  intro C_Mpt C_Mho C_1 C_invpt C_invho C_2 C_3
  have hη_nn : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
  have hCMpt : 0 ≤ C_Mpt := mul_nonneg hMA hCG
  have hCMho : 0 ≤ C_Mho := add_nonneg (mul_nonneg hKA hCG) (mul_nonneg hMA hKG)
  have hCinvpt : 0 ≤ C_invpt := mul_nonneg (sq_nonneg M_A) hCG
  have hCinvho : 0 ≤ C_invho :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hKA hMA) (mul_nonneg hMA hKA)) hCG)
      (mul_nonneg (sq_nonneg M_A) hKG)
  let compBilin : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E E E
  have hcomp_norm : ‖compBilin‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B' ↦ ?_
    simpa [compBilin] using ContinuousLinearMap.opNorm_comp_le A B'
  let R1 : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp
      (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  let ΔG : E → E →L[ℝ] E := fun y ↦ pulledBackMetricOf D v₁ x₀ y - pulledBackMetricOf D v₂ x₀ y
  let A0 : E → E →L[ℝ] E := fun y ↦
    fderiv ℝ (∇ ((v₁ - v₂) ∘ D.chartMap x₀)) y +
      R1 (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y) (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) +
      R1 (∇ ((v₁ - v₂) ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y + ∇ (v₀ ∘ D.chartMap x₀) y)
  let M : E → E →L[ℝ] E := fun y ↦ Ring.inverse (pulledBackMetricOf D v₂ x₀ y) ∘L ΔG y
  let Dinv : E → E →L[ℝ] E := fun y ↦
    Ring.inverse (pulledBackMetricOf D v₂ x₀ y) - Ring.inverse (pulledBackMetricOf D v₀ x₀ y)
  let rem : E → ℝ := fun y ↦
    (mongeAmpereMap D hr₀ v₁ - mongeAmpereMap D hr₀ v₂ -
      linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1)) (v₁ - v₂)) (D.chartMap x₀ y)
  let T1 : E → ℝ := fun y ↦ -logDetSubTrace (M y)
  let T2 : E → ℝ := fun y ↦ -LinearMap.trace ℝ E (Dinv y ∘L ΔG y).toLinearMap
  let T3 : E → ℝ := fun y ↦
    -LinearMap.trace ℝ E (Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L (ΔG y +
      A0 y)).toLinearMap
  have hrem_eq : ∀ y ∈ closedBall (0 : E) r₀.val, rem y = T1 y + T2 y + T3 y := fun y hy ↦
    mongeAmpere_rem_decomp D hr₀ hv₀ hv₁ hv₂ hx₀ hy (hG0_inv y hy).1 (hG2_inv y hy).1
  -- Bounds on `M = G₂⁻¹ ∘ ΔG`.
  have hM_pt : ∀ y ∈ closedBall (0 : E) r₀.val, ‖M y‖ ≤ C_Mpt * ‖v₁ - v₂‖ := fun y hy ↦
    calc ‖M y‖ ≤ ‖Ring.inverse (pulledBackMetricOf D v₂ x₀ y)‖ * ‖ΔG y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_A * (C_G * ‖v₁ - v₂‖) :=
          mul_le_mul (hG2_inv y hy).2 (hΔG_pt y hy) (norm_nonneg _) hMA
      _ = C_Mpt * ‖v₁ - v₂‖ := by dsimp only [C_Mpt]; ring
  have hM_le_r : ∀ y ∈ closedBall (0 : E) r₀.val, ‖M y‖ ≤ C_Mpt * ρ := fun y hy ↦
    (hM_pt y hy).trans (mul_le_mul_of_nonneg_left hη_le_ρ hCMpt)
  have hM_H : HolderOnWith (C_Mho * ‖v₁ - v₂‖).toNNReal weightedAlpha M
      (closedBall (0 : E) r₀.val) := by
    have hB' := holderOnWith_bilinear_apply compBilin hMA (mul_nonneg hCG hη_nn)
      hKA (mul_nonneg hKG hη_nn) (fun y hy ↦ (hG2_inv y hy).2) hΔG_pt hG2_inv_H hΔG_H
    refine holderOnWith_mono_const' hB' (Real.toNNReal_le_toNNReal ?_)
    have hnn : 0 ≤ K_A * (C_G * ‖v₁ - v₂‖) + M_A * (K_G * ‖v₁ - v₂‖) :=
      add_nonneg (mul_nonneg hKA (mul_nonneg hCG hη_nn))
        (mul_nonneg hMA (mul_nonneg hKG hη_nn))
    calc _ ≤ 1 * (K_A * (C_G * ‖v₁ - v₂‖) + M_A * (K_G * ‖v₁ - v₂‖)) :=
          mul_le_mul_of_nonneg_right hcomp_norm hnn
      _ = C_Mho * ‖v₁ - v₂‖ := by dsimp only [C_Mho]; ring
  -- Term 1 bounds (`T1 = -logDetSubTrace ∘ M`).
  have hT1_pt : ∀ y ∈ closedBall (0 : E) r₀.val,
      |T1 y| ≤ K_φ * C_Mpt * C_Mpt * ρ * ‖v₁ - v₂‖ := fun y hy ↦ by
    simp only [T1, abs_neg]
    have h1 := (hφ_bnd (mul_nonneg hCMpt hρ) hρ_small (M y) (M y)
      (hM_le_r y hy) (hM_le_r y hy)).1
    calc |logDetSubTrace (M y)| ≤ K_φ * ‖M y‖ ^ 2 := h1
      _ = K_φ * (‖M y‖ * ‖M y‖) := by rw [sq]
      _ ≤ K_φ * ((C_Mpt * ρ) * (C_Mpt * ‖v₁ - v₂‖)) := by
          gcongr
          · exact hM_le_r y hy
          · exact hM_pt y hy
      _ = _ := by ring
  have hT1_H : HolderOnWith (K_φ * C_Mpt * C_Mho * ρ * ‖v₁ - v₂‖).toNNReal weightedAlpha T1
      (closedBall (0 : E) r₀.val) := by
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    have hK1_nn : 0 ≤ K_φ * C_Mpt * C_Mho * ρ * ‖v₁ - v₂‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKφ hCMpt) hCMho) hρ) hη_nn
    rw [Real.coe_toNNReal _ hK1_nn, Real.dist_eq]
    simp only [T1, neg_sub_neg]
    rw [abs_sub_comm]
    have h1 := (hφ_bnd (mul_nonneg hCMpt hρ) hρ_small (M y₁) (M y₂)
      (hM_le_r y₁ hy₁) (hM_le_r y₂ hy₂)).2
    have h2 := hM_H.dist_le hy₁ hy₂
    rw [dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hCMho hη_nn)] at h2
    calc |logDetSubTrace (M y₁) - logDetSubTrace (M y₂)|
        ≤ K_φ * (C_Mpt * ρ) * ‖M y₁ - M y₂‖ := h1
      _ ≤ K_φ * (C_Mpt * ρ) * (C_Mho * ‖v₁ - v₂‖ * dist y₁ y₂ ^ (weightedAlpha : ℝ)) := by gcongr
      _ = _ := by ring
  -- Bounds on `Dinv = G₂⁻¹ - G₀⁻¹ = G₂⁻¹ ∘ (G₀ - G₂) ∘ G₀⁻¹`.
  have hDinv_eq : ∀ y ∈ closedBall (0 : E) r₀.val,
      Dinv y = Ring.inverse (pulledBackMetricOf D v₂ x₀ y) ∘L
        (pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y) ∘L
        Ring.inverse (pulledBackMetricOf D v₀ x₀ y) := fun y hy ↦
    ringInverse_sub_ringInverse (hG2_inv y hy).1 (hG0_inv y hy).1
  have h02_le_ρ : ‖v₀ - v₂‖ ≤ ρ := by rw [norm_sub_rev]; exact h2_le_ρ
  have hDinv_pt : ∀ y ∈ closedBall (0 : E) r₀.val, ‖Dinv y‖ ≤ C_invpt * ρ := fun y hy ↦ by
    rw [hDinv_eq y hy]
    have hG02 := (hG02_pt y hy).trans (mul_le_mul_of_nonneg_left h02_le_ρ hCG)
    calc ‖Ring.inverse (pulledBackMetricOf D v₂ x₀ y) ∘L
            (pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y) ∘L
            Ring.inverse (pulledBackMetricOf D v₀ x₀ y)‖
        ≤ ‖Ring.inverse (pulledBackMetricOf D v₂ x₀ y)‖ *
            (‖pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y‖ *
              ‖Ring.inverse (pulledBackMetricOf D v₀ x₀ y)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ M_A * ((C_G * ρ) * M_A) := by
          gcongr
          · exact (hG2_inv y hy).2
          · exact (hG0_inv y hy).2
      _ = C_invpt * ρ := by dsimp only [C_invpt]; ring
  have hDinv_H : HolderOnWith (C_invho * ρ).toNNReal weightedAlpha Dinv
      (closedBall (0 : E) r₀.val) := by
    have hG02_pt' : ∀ y ∈ closedBall (0 : E) r₀.val,
        ‖pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y‖ ≤ C_G * ρ := fun y hy ↦
      (hG02_pt y hy).trans (mul_le_mul_of_nonneg_left h02_le_ρ hCG)
    have hG02_H' : HolderOnWith (K_G * ρ).toNNReal weightedAlpha
        (fun y ↦ pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y)
        (closedBall (0 : E) r₀.val) :=
      holderOnWith_mono_const' hG02_H (Real.toNNReal_le_toNNReal
        (mul_le_mul_of_nonneg_left h02_le_ρ hKG))
    have hmid_pt : ∀ y ∈ closedBall (0 : E) r₀.val,
        ‖(pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y) ∘L
          Ring.inverse (pulledBackMetricOf D v₀ x₀ y)‖ ≤ C_G * ρ * M_A := fun y hy ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hG02_pt' y hy) (hG0_inv y hy).2 (norm_nonneg _) (mul_nonneg hCG hρ))
    have hmid_H := holderOnWith_bilinear_apply compBilin (mul_nonneg hCG hρ) hMA
      (mul_nonneg hKG hρ) hKA hG02_pt' (fun y hy ↦ (hG0_inv y hy).2) hG02_H' hG0_inv_H
    have hmid_c_nn : 0 ≤ (K_G * M_A + C_G * K_A) * ρ :=
      mul_nonneg (add_nonneg (mul_nonneg hKG hMA) (mul_nonneg hCG hKA)) hρ
    have hmid_H' : HolderOnWith ((K_G * M_A + C_G * K_A) * ρ).toNNReal weightedAlpha
        (fun y ↦ (pulledBackMetricOf D v₀ x₀ y - pulledBackMetricOf D v₂ x₀ y) ∘L
          Ring.inverse (pulledBackMetricOf D v₀ x₀ y))
        (closedBall (0 : E) r₀.val) :=
      holderOnWith_mono_const' hmid_H (Real.toNNReal_le_toNNReal (by
        have hnn : 0 ≤ K_G * ρ * M_A + C_G * ρ * K_A :=
          add_nonneg (mul_nonneg (mul_nonneg hKG hρ) hMA) (mul_nonneg (mul_nonneg hCG hρ) hKA)
        have h1 := mul_le_mul_of_nonneg_right hcomp_norm hnn
        have h2 : 1 * (K_G * ρ * M_A + C_G * ρ * K_A) = (K_G * M_A + C_G * K_A) * ρ := by ring
        linarith))
    have hout_H := holderOnWith_bilinear_apply compBilin hMA
      (mul_nonneg (mul_nonneg hCG hρ) hMA) hKA hmid_c_nn
      (fun y hy ↦ (hG2_inv y hy).2) hmid_pt hG2_inv_H hmid_H'
    intro y₁ hy₁ y₂ hy₂
    have h1 := hout_H y₁ hy₁ y₂ hy₂
    dsimp only [compBilin, ContinuousLinearMap.compL_apply] at h1
    rw [← hDinv_eq y₁ hy₁, ← hDinv_eq y₂ hy₂] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr
      (Real.toNNReal_le_toNNReal ?_)) (by positivity))
    have hnn : 0 ≤ K_A * (C_G * ρ * M_A) + M_A * ((K_G * M_A + C_G * K_A) * ρ) :=
      add_nonneg (mul_nonneg hKA (mul_nonneg (mul_nonneg hCG hρ) hMA))
        (mul_nonneg hMA hmid_c_nn)
    have h2 := mul_le_mul_of_nonneg_right hcomp_norm hnn
    have h3 : 1 * (K_A * (C_G * ρ * M_A) + M_A * ((K_G * M_A + C_G * K_A) * ρ)) =
        C_invho * ρ := by dsimp only [C_invho]; ring
    linarith
  -- Term 2 bounds (`T2 = -trace (Dinv ∘ ΔG)`).
  have hT2_pt : ∀ y ∈ closedBall (0 : E) r₀.val,
      |T2 y| ≤ (n : ℝ) * (C_invpt * C_G) * ρ * ‖v₁ - v₂‖ := fun y hy ↦ by
    simp only [T2, abs_neg]
    calc |LinearMap.trace ℝ E (Dinv y ∘L ΔG y).toLinearMap|
        ≤ (n : ℝ) * ‖Dinv y ∘L ΔG y‖ := abs_trace_le_finrank_mul_norm _
      _ ≤ (n : ℝ) * (‖Dinv y‖ * ‖ΔG y‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (n : ℝ) * ((C_invpt * ρ) * (C_G * ‖v₁ - v₂‖)) := by
          gcongr
          · exact hDinv_pt y hy
          · exact hΔG_pt y hy
      _ = _ := by ring
  have hT2_H : HolderOnWith ((n : ℝ) * (C_invho * C_G + C_invpt * K_G) * ρ * ‖v₁ - v₂‖).toNNReal
      weightedAlpha T2 (closedBall (0 : E) r₀.val) := by
    have hprod := holderOnWith_bilinear_apply compBilin (mul_nonneg hCinvpt hρ)
      (mul_nonneg hCG hη_nn) (mul_nonneg hCinvho hρ) (mul_nonneg hKG hη_nn)
      hDinv_pt hΔG_pt hDinv_H hΔG_H
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    have hK2_nn : 0 ≤ (n : ℝ) * (C_invho * C_G + C_invpt * K_G) * ρ * ‖v₁ - v₂‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (add_nonneg (mul_nonneg hCinvho hCG) (mul_nonneg hCinvpt hKG))) hρ) hη_nn
    rw [Real.coe_toNNReal _ hK2_nn, Real.dist_eq]
    simp only [T2, neg_sub_neg]
    rw [← map_sub, ← ContinuousLinearMap.toLinearMap_sub]
    have h1 := hprod.dist_le hy₂ hy₁
    dsimp only [compBilin, ContinuousLinearMap.compL_apply] at h1
    have hnn : 0 ≤ C_invho * ρ * (C_G * ‖v₁ - v₂‖) + C_invpt * ρ * (K_G * ‖v₁ - v₂‖) :=
      add_nonneg (mul_nonneg (mul_nonneg hCinvho hρ) (mul_nonneg hCG hη_nn))
        (mul_nonneg (mul_nonneg hCinvpt hρ) (mul_nonneg hKG hη_nn))
    rw [dist_eq_norm, dist_comm, Real.coe_toNNReal _ (mul_nonneg (norm_nonneg _) hnn)] at h1
    have h2 := mul_le_mul_of_nonneg_right hcomp_norm hnn
    have h3 : ‖compBilin‖ * (C_invho * ρ * (C_G * ‖v₁ - v₂‖) +
        C_invpt * ρ * (K_G * ‖v₁ - v₂‖)) ≤
        (C_invho * C_G + C_invpt * K_G) * ρ * ‖v₁ - v₂‖ := by
      have h4 : 1 * (C_invho * ρ * (C_G * ‖v₁ - v₂‖) + C_invpt * ρ * (K_G * ‖v₁ - v₂‖)) =
          (C_invho * C_G + C_invpt * K_G) * ρ * ‖v₁ - v₂‖ := by ring
      linarith
    calc |LinearMap.trace ℝ E (Dinv y₂ ∘L ΔG y₂ - Dinv y₁ ∘L ΔG y₁).toLinearMap|
        ≤ (n : ℝ) * ‖Dinv y₂ ∘L ΔG y₂ - Dinv y₁ ∘L ΔG y₁‖ := abs_trace_le_finrank_mul_norm _
      _ ≤ (n : ℝ) * (‖compBilin‖ * (C_invho * ρ * (C_G * ‖v₁ - v₂‖) +
            C_invpt * ρ * (K_G * ‖v₁ - v₂‖)) * dist y₁ y₂ ^ (weightedAlpha : ℝ)) := by gcongr
      _ ≤ (n : ℝ) * ((C_invho * C_G + C_invpt * K_G) * ρ * ‖v₁ - v₂‖ *
            dist y₁ y₂ ^ (weightedAlpha : ℝ)) := by gcongr
      _ = _ := by ring
  -- Term 3 bounds (`T3 = -trace (G₀⁻¹ ∘ (ΔG + A0))`).
  have hsum_le_2ρ : ‖v₂ - v₀‖ + ‖v₁ - v₂‖ ≤ 2 * ρ := by linarith
  have hQ_pt' : ∀ y ∈ closedBall (0 : E) r₀.val, ‖ΔG y + A0 y‖ ≤ 4 * ρ * ‖v₁ - v₂‖ := fun y hy ↦
    (hQ_pt y hy).trans (by
      have h1 := mul_le_mul_of_nonneg_right (show 2 * (‖v₂ - v₀‖ + ‖v₁ - v₂‖) ≤ 4 * ρ by linarith)
        hη_nn
      linarith)
  have hQ_H' : HolderOnWith (8 * d_r * ρ * ‖v₁ - v₂‖).toNNReal weightedAlpha
      (fun y ↦ ΔG y + A0 y) (closedBall (0 : E) r₀.val) :=
    holderOnWith_mono_const' hQ_H (Real.toNNReal_le_toNNReal (by
      have h1 : 4 * d_r * (‖v₂ - v₀‖ + ‖v₁ - v₂‖) ≤ 4 * d_r * (2 * ρ) :=
        mul_le_mul_of_nonneg_left hsum_le_2ρ (mul_nonneg (by norm_num) hdr)
      have h2 := mul_le_mul_of_nonneg_right h1 hη_nn
      linarith))
  have hT3_pt : ∀ y ∈ closedBall (0 : E) r₀.val,
      |T3 y| ≤ (n : ℝ) * (M_A * 4) * ρ * ‖v₁ - v₂‖ := fun y hy ↦ by
    simp only [T3, abs_neg]
    calc |LinearMap.trace ℝ E
            (Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L (ΔG y + A0 y)).toLinearMap|
        ≤ (n : ℝ) * ‖Ring.inverse (pulledBackMetricOf D v₀ x₀ y) ∘L (ΔG y + A0 y)‖ :=
          abs_trace_le_finrank_mul_norm _
      _ ≤ (n : ℝ) * (‖Ring.inverse (pulledBackMetricOf D v₀ x₀ y)‖ * ‖ΔG y + A0 y‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (n : ℝ) * (M_A * (4 * ρ * ‖v₁ - v₂‖)) := by
          gcongr
          · exact (hG0_inv y hy).2
          · exact hQ_pt' y hy
      _ = _ := by ring
  have hT3_H : HolderOnWith ((n : ℝ) * (K_A * 4 + M_A * (8 * d_r)) * ρ * ‖v₁ - v₂‖).toNNReal
      weightedAlpha T3 (closedBall (0 : E) r₀.val) := by
    have hQpt_nn : 0 ≤ 4 * ρ * ‖v₁ - v₂‖ := mul_nonneg (mul_nonneg (by norm_num) hρ) hη_nn
    have hQH_nn : 0 ≤ 8 * d_r * ρ * ‖v₁ - v₂‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdr) hρ) hη_nn
    have hprod := holderOnWith_bilinear_apply compBilin hMA hQpt_nn hKA hQH_nn
      (fun y hy ↦ (hG0_inv y hy).2) hQ_pt' hG0_inv_H hQ_H'
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    have hK3_nn : 0 ≤ (n : ℝ) * (K_A * 4 + M_A * (8 * d_r)) * ρ * ‖v₁ - v₂‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (add_nonneg (mul_nonneg hKA (by norm_num))
          (mul_nonneg hMA (mul_nonneg (by norm_num) hdr)))) hρ) hη_nn
    rw [Real.coe_toNNReal _ hK3_nn, Real.dist_eq]
    simp only [T3, neg_sub_neg]
    rw [← map_sub, ← ContinuousLinearMap.toLinearMap_sub]
    have h1 := hprod.dist_le hy₂ hy₁
    dsimp only [compBilin, ContinuousLinearMap.compL_apply] at h1
    have hnn : 0 ≤ K_A * (4 * ρ * ‖v₁ - v₂‖) + M_A * (8 * d_r * ρ * ‖v₁ - v₂‖) :=
      add_nonneg (mul_nonneg hKA hQpt_nn) (mul_nonneg hMA hQH_nn)
    rw [dist_eq_norm, dist_comm, Real.coe_toNNReal _ (mul_nonneg (norm_nonneg _) hnn)] at h1
    have h2 := mul_le_mul_of_nonneg_right hcomp_norm hnn
    have h3 : ‖compBilin‖ * (K_A * (4 * ρ * ‖v₁ - v₂‖) + M_A * (8 * d_r * ρ * ‖v₁ - v₂‖)) ≤
        (K_A * 4 + M_A * (8 * d_r)) * ρ * ‖v₁ - v₂‖ := by
      have h4 : 1 * (K_A * (4 * ρ * ‖v₁ - v₂‖) + M_A * (8 * d_r * ρ * ‖v₁ - v₂‖)) =
          (K_A * 4 + M_A * (8 * d_r)) * ρ * ‖v₁ - v₂‖ := by ring
      linarith
    calc _ ≤ (n : ℝ) * ‖Ring.inverse (pulledBackMetricOf D v₀ x₀ y₂) ∘L (ΔG y₂ + A0 y₂) -
            Ring.inverse (pulledBackMetricOf D v₀ x₀ y₁) ∘L (ΔG y₁ + A0 y₁)‖ :=
          abs_trace_le_finrank_mul_norm _
      _ ≤ (n : ℝ) * (‖compBilin‖ * (K_A * (4 * ρ * ‖v₁ - v₂‖) +
            M_A * (8 * d_r * ρ * ‖v₁ - v₂‖)) * dist y₁ y₂ ^ (weightedAlpha : ℝ)) := by gcongr
      _ ≤ (n : ℝ) * ((K_A * 4 + M_A * (8 * d_r)) * ρ * ‖v₁ - v₂‖ *
            dist y₁ y₂ ^ (weightedAlpha : ℝ)) := by gcongr
      _ = _ := by ring
  -- Combine pointwise and Hölder bounds into `chartC0AlphaNorm`.
  have hne : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  have hsup : (⨆ y : closedBall (0 : E) r₀.val, |rem y|) ≤
      (K_φ * C_Mpt * C_Mpt + (n : ℝ) * (C_invpt * C_G) + (n : ℝ) * (M_A * 4)) * ρ *
        ‖v₁ - v₂‖ := by
    refine ciSup_le fun y ↦ ?_
    rw [hrem_eq y.1 y.2]
    have htri : |T1 y.1 + T2 y.1 + T3 y.1| ≤ |T1 y.1| + |T2 y.1| + |T3 y.1| := by
      linarith [abs_add_le (T1 y.1 + T2 y.1) (T3 y.1), abs_add_le (T1 y.1) (T2 y.1)]
    have a1 := hT1_pt y.1 y.2
    have a2 := hT2_pt y.1 y.2
    have a3 := hT3_pt y.1 y.2
    have hsum_eq : K_φ * C_Mpt * C_Mpt * ρ * ‖v₁ - v₂‖ +
        (n : ℝ) * (C_invpt * C_G) * ρ * ‖v₁ - v₂‖ +
        (n : ℝ) * (M_A * 4) * ρ * ‖v₁ - v₂‖ =
        (K_φ * C_Mpt * C_Mpt + (n : ℝ) * (C_invpt * C_G) + (n : ℝ) * (M_A * 4)) * ρ *
          ‖v₁ - v₂‖ := by ring
    linarith
  have hhol : (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict rem) : ℝ) ≤
      (K_φ * C_Mpt * C_Mho + (n : ℝ) * (C_invho * C_G + C_invpt * K_G) +
        (n : ℝ) * (K_A * 4 + M_A * (8 * d_r))) * ρ * ‖v₁ - v₂‖ := by
    set K_rem : ℝ := (K_φ * C_Mpt * C_Mho + (n : ℝ) * (C_invho * C_G + C_invpt * K_G) +
        (n : ℝ) * (K_A * 4 + M_A * (8 * d_r))) * ρ * ‖v₁ - v₂‖
    have hK1_nn : 0 ≤ K_φ * C_Mpt * C_Mho * ρ * ‖v₁ - v₂‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKφ hCMpt) hCMho) hρ) hη_nn
    have hK2_nn : 0 ≤ (n : ℝ) * (C_invho * C_G + C_invpt * K_G) * ρ * ‖v₁ - v₂‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (add_nonneg (mul_nonneg hCinvho hCG) (mul_nonneg hCinvpt hKG))) hρ) hη_nn
    have hK3_nn : 0 ≤ (n : ℝ) * (K_A * 4 + M_A * (8 * d_r)) * ρ * ‖v₁ - v₂‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (add_nonneg (mul_nonneg hKA (by norm_num))
          (mul_nonneg hMA (mul_nonneg (by norm_num) hdr)))) hρ) hη_nn
    have hKrem_nn : 0 ≤ K_rem := by
      have hsum_eq : K_rem = K_φ * C_Mpt * C_Mho * ρ * ‖v₁ - v₂‖ +
          (n : ℝ) * (C_invho * C_G + C_invpt * K_G) * ρ * ‖v₁ - v₂‖ +
          (n : ℝ) * (K_A * 4 + M_A * (8 * d_r)) * ρ * ‖v₁ - v₂‖ := by dsimp only [K_rem]; ring
      linarith
    have hH : HolderOnWith K_rem.toNNReal weightedAlpha rem (closedBall (0 : E) r₀.val) := by
      rw [holderOnWith_iff_dist_le]
      intro y₁ hy₁ y₂ hy₂
      rw [Real.coe_toNNReal _ hKrem_nn, Real.dist_eq, hrem_eq y₁ hy₁, hrem_eq y₂ hy₂]
      have d1 := hT1_H.dist_le hy₁ hy₂
      have d2 := hT2_H.dist_le hy₁ hy₂
      have d3 := hT3_H.dist_le hy₁ hy₂
      rw [Real.dist_eq, Real.coe_toNNReal _ hK1_nn] at d1
      rw [Real.dist_eq, Real.coe_toNNReal _ hK2_nn] at d2
      rw [Real.dist_eq, Real.coe_toNNReal _ hK3_nn] at d3
      have htri3 : |(T1 y₁ + T2 y₁ + T3 y₁) - (T1 y₂ + T2 y₂ + T3 y₂)| ≤
          |T1 y₁ - T1 y₂| + |T2 y₁ - T2 y₂| + |T3 y₁ - T3 y₂| := by
        have heq' : (T1 y₁ + T2 y₁ + T3 y₁) - (T1 y₂ + T2 y₂ + T3 y₂) =
            (T1 y₁ - T1 y₂) + (T2 y₁ - T2 y₂) + (T3 y₁ - T3 y₂) := by ring
        rw [heq']
        linarith [abs_add_le ((T1 y₁ - T1 y₂) + (T2 y₁ - T2 y₂)) (T3 y₁ - T3 y₂),
          abs_add_le (T1 y₁ - T1 y₂) (T2 y₁ - T2 y₂)]
      have hsum_eq : K_φ * C_Mpt * C_Mho * ρ * ‖v₁ - v₂‖ * dist y₁ y₂ ^ (weightedAlpha : ℝ) +
          (n : ℝ) * (C_invho * C_G + C_invpt * K_G) * ρ * ‖v₁ - v₂‖ *
            dist y₁ y₂ ^ (weightedAlpha : ℝ) +
          (n : ℝ) * (K_A * 4 + M_A * (8 * d_r)) * ρ * ‖v₁ - v₂‖ *
            dist y₁ y₂ ^ (weightedAlpha : ℝ) =
          K_rem * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by dsimp only [K_rem]; ring
      linarith
    exact (NNReal.coe_le_coe.mpr hH.holderWith.nnholderNorm_le).trans_eq
      (Real.coe_toNNReal _ hKrem_nn)
  change (⨆ y : closedBall (0 : E) r₀.val, |rem y|) +
    (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict rem) : ℝ) ≤
    (C_1 + C_2 + C_3) * ρ * ‖v₁ - v₂‖
  have htot_eq :
      (K_φ * C_Mpt * C_Mpt + (n : ℝ) * (C_invpt * C_G) + (n : ℝ) * (M_A * 4)) * ρ * ‖v₁ - v₂‖ +
      (K_φ * C_Mpt * C_Mho + (n : ℝ) * (C_invho * C_G + C_invpt * K_G) +
        (n : ℝ) * (K_A * 4 + M_A * (8 * d_r))) * ρ * ‖v₁ - v₂‖ =
      (C_1 + C_2 + C_3) * ρ * ‖v₁ - v₂‖ := by
    dsimp only [C_1, C_2, C_3]; ring
  linarith

/-- **Strict Fréchet differentiability of the Cheng–Yau Monge–Ampère operator**:
at every admissible weight `v₀ : WeightedC2Alpha D r₀`, `mongeAmpereMap D hr₀` has strict Fréchet
derivative equal to the linearized operator `linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1))`. -/
theorem hasStrictFDerivAt_mongeAmpereMap {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v₀ : WeightedC2Alpha D r₀} (hv₀ : IsAdmissibleWeight D r₀ v₀) :
    HasStrictFDerivAt (mongeAmpereMap D hr₀)
      (linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1))) v₀ := by
  obtain ⟨δ₀, lam_g, Lam_g, hδ₀, hlam_g, hLam_g, heq_ball⟩ :=
    exists_ball_uniform_admissible D hr₀ hv₀
  obtain ⟨K_φ, hKφ, hφ_bnd⟩ := exists_logDetSubTrace_quad_bound n
  obtain ⟨M_G0, hM_G0⟩ := hr₀.metric_C2
  set M_G := max M_G0 0
  have hMG_nn : 0 ≤ M_G := le_max_right _ _
  have hMG_bd : ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
      ‖fderiv ℝ (D.pulledBackMetric x₀) y‖ ≤ M_G :=
    fun x₀ hx₀ y hy ↦ (hM_G0 x₀ hx₀ y hy).2.1.trans (le_max_left _ _)
  set B : ℝ := ‖v₀‖ + δ₀
  have hB : 0 ≤ B := add_nonneg (norm_nonneg v₀) hδ₀.le
  set d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
  have hdr : 0 ≤ d_r := Real.rpow_nonneg (by linarith [r₀.pos]) _
  set M_A : ℝ := 2 / lam_g
  have hMA : 0 < M_A := div_pos zero_lt_two hlam_g
  set C_G : ℝ := 2 * Real.sqrt 2 + 2 * B + 1
  have hCG : 0 ≤ C_G := by
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    dsimp only [C_G]; linarith
  set K_G : ℝ := 2 * (4 * d_r + Real.sqrt 2 * d_r) + 4 * B * d_r + 1
  have hKG : 0 ≤ K_G := by
    have h1 : 0 ≤ Real.sqrt 2 * d_r := mul_nonneg (Real.sqrt_nonneg 2) hdr
    have h2 : 0 ≤ 4 * B * d_r := mul_nonneg (mul_nonneg (by norm_num) hB) hdr
    dsimp only [K_G]; linarith
  set K_Gm : ℝ := M_G * d_r + 2 * (4 * d_r * B + Real.sqrt 2 * (B * d_r)) + 4 * B * (B * d_r) + B
  have hKGm : 0 ≤ K_Gm := by
    have h1 : 0 ≤ M_G * d_r := mul_nonneg hMG_nn hdr
    have h2 : 0 ≤ 4 * d_r * B := mul_nonneg (mul_nonneg (by norm_num) hdr) hB
    have h3 : 0 ≤ Real.sqrt 2 * (B * d_r) := mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hB hdr)
    have h4 : 0 ≤ 4 * B * (B * d_r) := mul_nonneg (mul_nonneg (by norm_num) hB) (mul_nonneg hB hdr)
    dsimp only [K_Gm]; linarith
  set K_A : ℝ := M_A ^ 2 * K_Gm
  have hKA : 0 ≤ K_A := mul_nonneg (sq_nonneg M_A) hKGm
  set δ₁ : ℝ := min δ₀ (1 / (4 * M_A * C_G + 1))
  have hden_pos : (0 : ℝ) < 4 * M_A * C_G + 1 := by
    have : 0 ≤ 4 * M_A * C_G := mul_nonneg (mul_nonneg (by norm_num) hMA.le) hCG
    linarith
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (div_pos zero_lt_one hden_pos)
  set C_Mpt : ℝ := M_A * C_G
  have hCMpt : 0 ≤ C_Mpt := mul_nonneg hMA.le hCG
  set C_Mho : ℝ := K_A * C_G + M_A * K_G
  have hCMho : 0 ≤ C_Mho := add_nonneg (mul_nonneg hKA hCG) (mul_nonneg hMA.le hKG)
  set C_1 : ℝ := K_φ * C_Mpt * (C_Mpt + C_Mho)
  have hC1 : 0 ≤ C_1 := mul_nonneg (mul_nonneg hKφ hCMpt) (add_nonneg hCMpt hCMho)
  set C_invpt : ℝ := M_A ^ 2 * C_G
  have hCinvpt : 0 ≤ C_invpt := mul_nonneg (sq_nonneg M_A) hCG
  set C_invho : ℝ := (K_A * M_A + M_A * K_A) * C_G + M_A ^ 2 * K_G
  have hCinvho : 0 ≤ C_invho :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hKA hMA.le) (mul_nonneg hMA.le hKA)) hCG)
      (mul_nonneg (sq_nonneg M_A) hKG)
  set C_2 : ℝ := (n : ℝ) * (C_invpt * C_G + C_invho * C_G + C_invpt * K_G)
  have hC2 : 0 ≤ C_2 := mul_nonneg (Nat.cast_nonneg n)
    (add_nonneg (add_nonneg (mul_nonneg hCinvpt hCG) (mul_nonneg hCinvho hCG))
      (mul_nonneg hCinvpt hKG))
  set C_3 : ℝ := (n : ℝ) * (M_A * 4 + K_A * 4 + M_A * (8 * d_r))
  have hC3 : 0 ≤ C_3 := mul_nonneg (Nat.cast_nonneg n)
    (add_nonneg (add_nonneg (mul_nonneg hMA.le (by norm_num)) (mul_nonneg hKA (by norm_num)))
      (mul_nonneg hMA.le (mul_nonneg (by norm_num) hdr)))
  set C_tot : ℝ := C_1 + C_2 + C_3
  have hCtot : 0 ≤ C_tot := add_nonneg (add_nonneg hC1 hC2) hC3
  -- Main quadratic estimate on `ball v₀ δ₁`.
  have hquad : ∀ v₁ ∈ ball v₀ δ₁, ∀ v₂ ∈ ball v₀ δ₁,
      ‖mongeAmpereMap D hr₀ v₁ - mongeAmpereMap D hr₀ v₂ -
          linearOpCLM D hr₀ v₀ hv₀ 2 (2 * ((n : ℝ) + 1)) (v₁ - v₂)‖ ≤
        C_tot * (‖v₁ - v₀‖ + ‖v₂ - v₀‖) * ‖v₁ - v₂‖ := by
    intro v₁ hv₁ v₂ hv₂
    have hv₁0 : v₁ ∈ ball v₀ δ₀ := Metric.ball_subset_ball (min_le_left _ _) hv₁
    have hv₂0 : v₂ ∈ ball v₀ δ₀ := Metric.ball_subset_ball (min_le_left _ _) hv₂
    have hv₀0 : v₀ ∈ ball v₀ δ₀ := Metric.mem_ball_self hδ₀
    have hv₁_adm : IsAdmissibleWeight D r₀ v₁ :=
      ⟨lam_g, Lam_g, hlam_g, hLam_g, heq_ball v₁ hv₁0⟩
    have hv₂_adm : IsAdmissibleWeight D r₀ v₂ :=
      ⟨lam_g, Lam_g, hlam_g, hLam_g, heq_ball v₂ hv₂0⟩
    have hv₀B : ‖v₀‖ ≤ B := by dsimp only [B]; linarith
    have hv₁B : ‖v₁‖ ≤ B := by
      have h1 : ‖v₁ - v₀‖ < δ₀ := by rwa [Metric.mem_ball, dist_eq_norm] at hv₁0
      have h2 : ‖v₁‖ ≤ ‖v₁ - v₀‖ + ‖v₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (v₁ - v₀) v₀
      dsimp only [B]; linarith
    have hv₂B : ‖v₂‖ ≤ B := by
      have h1 : ‖v₂ - v₀‖ < δ₀ := by rwa [Metric.mem_ball, dist_eq_norm] at hv₂0
      have h2 : ‖v₂‖ ≤ ‖v₂ - v₀‖ + ‖v₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (v₂ - v₀) v₀
      dsimp only [B]; linarith
    set ρ : ℝ := ‖v₁ - v₀‖ + ‖v₂ - v₀‖
    have hρ : 0 ≤ ρ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hη_le_ρ : ‖v₁ - v₂‖ ≤ ρ := by
      have h1 : v₁ - v₂ = (v₁ - v₀) - (v₂ - v₀) := by abel
      rw [h1]
      exact norm_sub_le (v₁ - v₀) (v₂ - v₀)
    have h2_le_ρ : ‖v₂ - v₀‖ ≤ ρ := le_add_of_nonneg_left (norm_nonneg _)
    have hρ_small : (M_A * C_G) * ρ ≤ 1 / 2 := by
      have h1 : ‖v₁ - v₀‖ < 1 / (4 * M_A * C_G + 1) :=
        lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_eq_norm] at hv₁) (min_le_right _ _)
      have h2 : ‖v₂ - v₀‖ < 1 / (4 * M_A * C_G + 1) :=
        lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_eq_norm] at hv₂) (min_le_right _ _)
      have hsum : ρ ≤ 2 / (4 * M_A * C_G + 1) := by
        calc ρ = ‖v₁ - v₀‖ + ‖v₂ - v₀‖ := rfl
          _ ≤ 1 / (4 * M_A * C_G + 1) + 1 / (4 * M_A * C_G + 1) := by linarith
          _ = 2 / (4 * M_A * C_G + 1) := by ring
      calc (M_A * C_G) * ρ ≤ (M_A * C_G) * (2 / (4 * M_A * C_G + 1)) :=
            mul_le_mul_of_nonneg_left hsum hCMpt
        _ = (M_A * C_G * 2) / (4 * M_A * C_G + 1) := by rw [← mul_div_assoc]
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hden_pos zero_lt_two]; linarith
    refine WeightedC0Alpha.norm_le_of_forall_chartC0AlphaNorm_le _ fun x₀ hx₀ ↦ ?_
    obtain ⟨hG2_inv, hG2_inv_H⟩ := pulledBackMetricOf_inv_bounds D hr₀ hlam_g hLam_g hMG_nn hMG_bd
      hB hv₂B (heq_ball v₂ hv₂0) hx₀
    obtain ⟨hG0_inv, hG0_inv_H⟩ := pulledBackMetricOf_inv_bounds D hr₀ hlam_g hLam_g hMG_nn hMG_bd
      hB hv₀B (heq_ball v₀ hv₀0) hx₀
    obtain ⟨hΔG_pt, hΔG_H, hQ_pt, hQ_H⟩ :=
      chart_metric_diff_bounds D hr₀ hB hv₀B hv₁B hv₂B hx₀
    obtain ⟨hG02_pt, hG02_H, -, -⟩ :=
      chart_metric_diff_bounds D hr₀ hB hv₀B hv₀B hv₂B hx₀
    exact chart_mongeAmpere_rem_bound D hr₀ hv₀ hv₁_adm hv₂_adm hx₀
      hMA.le hKA hCG hKG hKφ hdr hρ hη_le_ρ h2_le_ρ hρ_small hφ_bnd
      hG2_inv hG2_inv_H hG0_inv hG0_inv_H hΔG_pt hΔG_H hG02_pt hG02_H hQ_pt hQ_H
  -- Deduce `HasStrictFDerivAt` from the quadratic remainder bound `hquad`.
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := min δ₁ (c / (2 * (C_tot + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hc (by linarith))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  have hp1 : p.1 ∈ ball v₀ δ₁ := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (le_max_left _ _) (hp.trans_le (min_le_left _ _))
  have hp2 : p.2 ∈ ball v₀ δ₁ := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (le_max_right _ _) (hp.trans_le (min_le_left _ _))
  have h1 : ‖p.1 - v₀‖ < c / (2 * (C_tot + 1)) := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (le_max_left _ _) (hp.trans_le (min_le_right _ _))
  have h2 : ‖p.2 - v₀‖ < c / (2 * (C_tot + 1)) := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (le_max_right _ _) (hp.trans_le (min_le_right _ _))
  have hcoeff : C_tot * (‖p.1 - v₀‖ + ‖p.2 - v₀‖) ≤ c := by
    have hsum : ‖p.1 - v₀‖ + ‖p.2 - v₀‖ ≤ c / (C_tot + 1) := by
      have hhalf : ∀ a b : ℝ, a / (2 * b) + a / (2 * b) = a / b := fun a b ↦ by ring
      linarith [hhalf c (C_tot + 1)]
    calc C_tot * (‖p.1 - v₀‖ + ‖p.2 - v₀‖)
        ≤ C_tot * (c / (C_tot + 1)) := mul_le_mul_of_nonneg_left hsum hCtot
      _ ≤ (C_tot + 1) * (c / (C_tot + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by linarith))
      _ = c := mul_div_cancel₀ c (by linarith)
  exact (hquad p.1 hp1 p.2 hp2).trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

end StrictFrechetDerivative

end TauCeti
