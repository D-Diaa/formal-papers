/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.DifferentialGeometry.BakryEmery

import Mathlib.Analysis.Matrix.Normed
import PaperLib.Geometry.Riemannian.HessianComparison
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Weighted Bishop–Gromov Volume Comparison

Develops the weighted Riemannian measure $d\mu_h = e^{-h}\,dV_g$, real-dimension $N$-model ball
volumes and their sharp hyperbolic ratio bound, and Qian's (1997) weighted radial area and
Bishop–Gromov volume comparison theorems under synthetic $N$-Bakry–Émery Ricci curvature lower
bounds $\mathrm{Ric}_h^{N-n} \ge -\kappa g$ ($\kappa \ge 0$, real $N \ge n = \dim M \ge 2$).

## Main declarations

- `TauCeti.Manifold.weightedVolumeMeasure`, `TauCeti.Manifold.weightedVolumeMeasure_def`,
  `TauCeti.Manifold.weightedVolumeMeasure_zero`, `TauCeti.Manifold.weightedVolumeMeasure_const`,
  `TauCeti.Manifold.weightedVolumeMeasure_apply`,
  `TauCeti.Manifold.integral_weightedVolumeMeasure_eq`,
  `TauCeti.Manifold.integral_weightedVolumeMeasure_real_eq`,
  `TauCeti.Manifold.weightedVolumeMeasure_ball_pos`,
  `TauCeti.Manifold.weightedVolumeMeasure_ball_lt_top`,
  `TauCeti.Manifold.weightedVolumeMeasure_ball_eq_lintegral`:
  weighted Riemannian volume measure $e^{-h}\,dV_g$ and its integration, positivity, finiteness on
  balls, and polar-coordinate representation.
- `TauCeti.Manifold.modelBallVolumeReal`, `TauCeti.Manifold.modelBallVolumeReal_def`,
  `TauCeti.Manifold.modelBallVolumeReal_pos`, `TauCeti.Manifold.modelBallVolumeReal_zero_right`,
  `TauCeti.Manifold.modelBallVolumeReal_ratio_le`:
  real-dimension $N$-model ball volume integral $\int_0^{\rho_K(R)} s_K(r)^{N-1}\,dr$ and the
  sharp hyperbolic ratio bound for $K = -\kappa / (N - 1) \le 0$.
- `TauCeti.Manifold.antitoneOn_weightedRadialAreaDensity_div_modelSine_rpow`,
  `TauCeti.Manifold.weightedVolumeMeasure_ball_div_modelBallVolumeReal_antitoneOn`,
  `TauCeti.Manifold.weightedVolumeMeasure_ball_ratio_le`,
  `TauCeti.Manifold.weightedVolumeMeasure_ball_doubling_exp`:
  Qian's weighted radial area comparison, weighted Bishop–Gromov volume ratio monotonicity, sharp
  general ratio bound, and exponential volume doubling.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

namespace TauCeti.Manifold

/-! ### 1. Weighted Riemannian volume measure -/

section WeightedVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The **weighted Riemannian volume measure** `e^{-h} dV_g` on a Riemannian manifold `(M, g)`
with potential `h : M → ℝ`. -/
def weightedVolumeMeasure (h : M → ℝ) : Measure M :=
  (TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-h x)))

/-- Definitional unfolding of `TauCeti.Manifold.weightedVolumeMeasure`. -/
theorem weightedVolumeMeasure_def (h : M → ℝ) :
    weightedVolumeMeasure I M h =
      (TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-h x))) :=
  rfl

@[simp]
theorem weightedVolumeMeasure_zero :
    weightedVolumeMeasure I M (0 : M → ℝ) = TauCeti.riemannianVolume I M := by
  simp [weightedVolumeMeasure_def]

@[simp]
theorem weightedVolumeMeasure_const (c : ℝ) :
    weightedVolumeMeasure I M (fun _ : M ↦ c) =
      ENNReal.ofReal (Real.exp (-c)) • TauCeti.riemannianVolume I M := by
  rw [weightedVolumeMeasure_def, withDensity_const]

@[simp]
theorem weightedVolumeMeasure_apply (h : M → ℝ) {s : Set M} (hs : MeasurableSet s) :
    weightedVolumeMeasure I M h s =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (-h x)) ∂TauCeti.riemannianVolume I M := by
  rw [weightedVolumeMeasure_def, withDensity_apply _ hs]

/-- Set Bochner integration against the weighted volume equals integration against `e^{-h} dV_g`. -/
theorem integral_weightedVolumeMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : M → ℝ} (hh : Measurable h) {s : Set M} (hs : MeasurableSet s) (f : M → F) :
    ∫ x in s, f x ∂weightedVolumeMeasure I M h =
      ∫ x in s, Real.exp (-h x) • f x ∂TauCeti.riemannianVolume I M := by
  rw [weightedVolumeMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (f := fun x ↦ ENNReal.ofReal (Real.exp (-h x)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hh.neg))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f hs]
  exact setIntegral_congr_fun hs fun x _ ↦ by rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Real-valued set integration against the weighted volume equals
`∫ x in s, f x * e^{-h x} dV_g`. -/
theorem integral_weightedVolumeMeasure_real_eq {h : M → ℝ} (hh : Measurable h) {s : Set M}
    (hs : MeasurableSet s) (f : M → ℝ) :
    ∫ x in s, f x ∂weightedVolumeMeasure I M h =
      ∫ x in s, f x * Real.exp (-h x) ∂TauCeti.riemannianVolume I M := by
  rw [integral_weightedVolumeMeasure_eq hh hs f]
  exact setIntegral_congr_fun hs fun x _ ↦ by rw [smul_eq_mul, mul_comm]

end WeightedVolume

section WeightedVolumeMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every open metric ball of positive radius has strictly positive weighted volume when the
potential is measurable. -/
theorem weightedVolumeMeasure_ball_pos {h : M → ℝ}
    (hh : Measurable h) (p : M) {R : ℝ} (hR : 0 < R) :
    0 < weightedVolumeMeasure I M h (Metric.ball p R) := by
  rw [weightedVolumeMeasure_apply h Metric.isOpen_ball.measurableSet]
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-h x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hh.neg)
  have hsupp : Function.support (fun x ↦ ENNReal.ofReal (Real.exp (-h x))) = univ :=
    eq_univ_of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [lintegral_pos_iff_support hmeas, hsupp, Measure.restrict_apply_univ]
  exact Metric.isOpen_ball.measure_pos _ ⟨p, Metric.mem_ball_self hR⟩

end WeightedVolumeMetric

section WeightedVolumeBallLtTop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [ProperSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every metric ball in a proper Riemannian manifold has finite weighted volume for a continuous
potential. -/
theorem weightedVolumeMeasure_ball_lt_top {h : M → ℝ} (hh : Continuous h)
    (p : M) (R : ℝ) :
    weightedVolumeMeasure I M h (Metric.ball p R) < ⊤ := by
  rw [weightedVolumeMeasure_apply h Metric.isOpen_ball.measurableSet]
  obtain ⟨C, hC⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hh.neg).continuousOn
  have hle : ∫⁻ x in Metric.ball p R, ENNReal.ofReal (Real.exp (-h x))
        ∂TauCeti.riemannianVolume I M ≤
      ENNReal.ofReal C * TauCeti.riemannianVolume I M (Metric.closedBall p R) := by
    refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using hC x (Metric.ball_subset_closedBall hx)))).trans ?_
    rw [setLIntegral_const]; gcongr; exact Metric.ball_subset_closedBall
  exact hle.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall p R).measure_lt_top)

end WeightedVolumeBallLtTop

section WeightedVolumePolar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instContRiem_wvp :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- **Geodesic polar formula for the weighted volume of a metric ball** (dimension `n ≥ 1`). -/
theorem weightedVolumeMeasure_ball_eq_lintegral (hdim : 1 ≤ Module.finrank ℝ E)
    {h : M → ℝ} (hh : Measurable h) (p : M) (R : ℝ) :
    weightedVolumeMeasure I M h (Metric.ball p R) =
      ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
        ∫⁻ r in Ioo (0 : ℝ) R,
          (if ENNReal.ofReal r < cutTime I M p (tangentEquivEuclidean (I := I) p v.1)
           then ENNReal.ofReal
             (Real.exp (-h (riemannianExp I M p (r • tangentEquivEuclidean (I := I) p v.1))) *
               radialAreaDensity I M p (tangentEquivEuclidean (I := I) p v.1) r)
           else 0)
        ∂volume ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere := by
  rw [weightedVolumeMeasure_apply h Metric.isOpen_ball.measurableSet]
  have h1 := lintegral_riemannianVolume_eq_polar (I := I) hdim p
    (φ := (Metric.ball p R).indicator (fun x ↦ ENNReal.ofReal (Real.exp (-h x))))
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hh.neg)).indicator
      Metric.isOpen_ball.measurableSet)
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet] at h1
  rw [h1]
  refine lintegral_congr fun v ↦ ?_
  set u := tangentEquivEuclidean (I := I) p v.1
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr0 : 0 < r
  · have hv1 : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    have hmem : ∀ hcut : ENNReal.ofReal r < cutTime I M p u,
        riemannianExp I M p (r • u) ∈ Metric.ball p R ↔ r < R := fun hcut ↦ by
      rw [mem_ball, dist_comm, dist_riemannianExp_eq_of_le_cutTime hv1 hr0.le hcut.le]
    by_cases hrR : r < R
    · simp only [indicator_of_mem (mem_Ioi.mpr hr0),
        indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrR⟩)]
      split_ifs with hcut
      · rw [indicator_of_mem ((hmem hcut).mpr hrR), mul_comm,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      · rfl
    · simp only [indicator_of_mem (mem_Ioi.mpr hr0),
        indicator_of_notMem (fun h' : r ∈ Ioo 0 R ↦ hrR h'.2)]
      split_ifs with hcut
      · rw [indicator_of_notMem (mt (hmem hcut).mp hrR), mul_zero]
      · rfl
  · simp [indicator_of_notMem (fun h' : r ∈ Ioi 0 ↦ hr0 h'),
      indicator_of_notMem (fun h' : r ∈ Ioo 0 R ↦ hr0 h'.1)]

end WeightedVolumePolar

/-! ### 2. Real-dimension model ball volume and hyperbolic ratio bound -/

section ModelBallVolumeReal

/-- Real-dimension `N` model ball volume integral `∫₀^{ρ_K(R)} s_K(r)^{N - 1} dr` (normalized
without the surface-area factor `ω_{N-1}` so ratios cancel cleanly for any real `N > 1`). -/
def modelBallVolumeReal (N K R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..(modelBallRadius K R), (modelSine K r) ^ (N - 1)

/-- Definitional unfolding of `TauCeti.Manifold.modelBallVolumeReal`. -/
theorem modelBallVolumeReal_def (N K R : ℝ) :
    modelBallVolumeReal N K R =
      ∫ r in (0 : ℝ)..(modelBallRadius K R), (modelSine K r) ^ (N - 1) :=
  rfl

@[simp]
theorem modelBallVolumeReal_zero_right (N K : ℝ) :
    modelBallVolumeReal N K 0 = 0 := by
  have hrad : modelBallRadius K 0 = 0 := by
    rw [modelBallRadius_def]; split_ifs with hK
    · simp [min_eq_left (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg K))]
    · exact max_self 0
  simp [modelBallVolumeReal_def, hrad]

/-- For real dimension `N > 1` and radius `R > 0`, `modelBallVolumeReal N K R` is strictly
positive. -/
theorem modelBallVolumeReal_pos {N : ℝ} (hN : 1 < N) {K R : ℝ} (hR : 0 < R) :
    0 < modelBallVolumeReal N K R := by
  have hrad := modelBallRadius_pos (K := K) hR
  have hN1 : 0 ≤ N - 1 := by linarith
  have hcont : Continuous fun r ↦ (modelSine K r) ^ (N - 1) :=
    (continuous_modelSine K).rpow_const fun _ ↦ Or.inr hN1
  refine intervalIntegral.integral_pos hrad hcont.continuousOn
    (fun r hr ↦ Real.rpow_nonneg (modelSine_nonneg_of_le_modelBallRadius hr.1.le hr.2) _)
    ⟨modelBallRadius K R / 2, ⟨(half_pos hrad).le, (half_lt_self hrad).le⟩,
      Real.rpow_pos_of_pos (modelSine_pos (half_pos hrad) fun hK ↦
        lt_of_lt_of_le (half_lt_self hrad)
          (by rw [modelBallRadius_def, ite_eq_left hK]; exact min_le_right _ _)) _⟩

private theorem sinh_mul_le_mul_exp_sinh {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    Real.sinh (c * x) ≤ c * Real.exp ((c - 1) * x) * Real.sinh x := by
  let φ : ℝ → ℝ := fun t ↦ c * (1 - Real.exp (-2 * t)) - (1 - Real.exp (-2 * c * t))
  have hφd : ∀ t : ℝ, HasDerivAt φ (2 * c * (Real.exp (-2 * t) - Real.exp (-2 * c * t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ c * (1 - Real.exp (-2 * s)))
        (c * (0 - Real.exp (-2 * t) * (-2))) t :=
      ((hasDerivAt_const t 1).sub ((Real.hasDerivAt_exp (-2 * t)).comp t
        (((hasDerivAt_id t).const_mul (-2)).congr_deriv (by simp)))).const_mul c
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * c * s))
        (0 - Real.exp (-2 * c * t) * (-2 * c)) t :=
      (hasDerivAt_const t 1).sub ((Real.hasDerivAt_exp (-2 * c * t)).comp t
        (((hasDerivAt_id t).const_mul (-2 * c)).congr_deriv (by simp)))
    exact (h1.sub h2).congr_deriv (by ring)
  have hφ0 : 0 ≤ φ x := by
    simpa [φ] using monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hφd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφd t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hφd t).deriv]; have ht0 : 0 ≤ t := interior_subset ht
        exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))))
      (mem_Ici.mpr le_rfl) hx hx
  have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hφ0)
    (by positivity : 0 ≤ Real.exp (c * x) / 2)
  have hL : Real.exp (c * x) / 2 * (1 - Real.exp (-2 * c * x)) = Real.sinh (c * x) := by
    have hexp : Real.exp (c * x) * Real.exp (-2 * c * x) = Real.exp (-(c * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.sinh_eq]; linarith [show Real.exp (c * x) / 2 * (1 - Real.exp (-2 * c * x)) =
      (Real.exp (c * x) - Real.exp (c * x) * Real.exp (-2 * c * x)) / 2 by ring]
  have hR : Real.exp (c * x) / 2 * (c * (1 - Real.exp (-2 * x))) =
      c * Real.exp ((c - 1) * x) * Real.sinh x := by
    have h1 : Real.exp (c * x) = Real.exp ((c - 1) * x) * Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.sinh_eq, h1, show Real.exp ((c - 1) * x) * Real.exp x / 2 *
        (c * (1 - Real.exp (-2 * x))) = c * Real.exp ((c - 1) * x) *
        ((Real.exp x - Real.exp x * Real.exp (-2 * x)) / 2) by ring, h2]
  linarith

/-- **Sharp hyperbolic ratio bound** for the real-dimension `N` model ball volume: for `N > 1`,
`κ ≥ 0`, `K = -κ / (N - 1)`, and `0 < r ≤ R`,
`modelBallVolumeReal N K R / modelBallVolumeReal N K r ≤
  (R / r) ^ N * exp (√((N - 1) κ) * (R - r))`. -/
theorem modelBallVolumeReal_ratio_le {N κ r R : ℝ} (hN : 1 < N) (hκ : 0 ≤ κ)
    (hr : 0 < r) (hrR : r ≤ R) :
    modelBallVolumeReal N (-κ / (N - 1)) R / modelBallVolumeReal N (-κ / (N - 1)) r ≤
      (R / r) ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * (R - r)) := by
  set K : ℝ := -κ / (N - 1); have hN1 : 0 < N - 1 := by linarith
  have hK : K ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hN1.le
  have hR : 0 < R := hr.trans_le hrR
  rw [div_le_iff₀ (modelBallVolumeReal_pos hN hr)]
  set c : ℝ := R / r; have hc_pos : 0 < c := div_pos hR hr
  have hc_ge : 1 ≤ c := (one_le_div hr).mpr hrR
  have hVR_eq : modelBallVolumeReal N K R =
      c * ∫ u in (0 : ℝ)..r, (modelSine K (c * u)) ^ (N - 1) := by
    rw [modelBallVolumeReal_def, modelBallRadius_of_nonpos hK hR.le]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t ↦ (modelSine K t) ^ (N - 1)) (a := (0 : ℝ)) (b := r) hc_pos.ne'
    rw [mul_zero, show c * r = R from div_mul_cancel₀ R hr.ne', smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hpt : ∀ u ∈ Icc (0 : ℝ) r, (modelSine K (c * u)) ^ (N - 1) ≤
      c ^ (N - 1) * Real.exp (Real.sqrt ((N - 1) * κ) * (R - r)) * (modelSine K u) ^ (N - 1) :=
    fun u hu ↦ by
      have hs_le : modelSine K (c * u) ≤
          c * Real.exp (Real.sqrt (κ / (N - 1)) * (R - r)) * modelSine K u := by
        rcases hκ.eq_or_lt with rfl | hκpos
        · simp [K, modelSine_zero_left]
        · have hKneg : K < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hκpos) hN1
          set a : ℝ := Real.sqrt (κ / (N - 1))
          have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hκpos hN1)
          rw [modelSine_of_neg hKneg, modelSine_of_neg hKneg,
            show -K = κ / (N - 1) by simp [K, neg_div]]
          change Real.sinh (a * (c * u)) / a ≤ c * Real.exp (a * (R - r)) * (Real.sinh (a * u) / a)
          rw [show a * (c * u) = c * (a * u) by ring]
          have hexp_le : Real.exp ((c - 1) * (a * u)) ≤ Real.exp (a * (R - r)) :=
            Real.exp_le_exp.mpr ((show (c - 1) * (a * u) = a * (R - r) * (u / r) by
              simp only [c]; field_simp [hr.ne']) ▸ mul_le_of_le_one_right
              (mul_nonneg ha_pos.le (sub_nonneg.mpr hrR)) ((div_le_one hr).mpr hu.2))
          have hle1 : Real.sinh (c * (a * u)) ≤ c * Real.exp (a * (R - r)) * Real.sinh (a * u) :=
            (sinh_mul_le_mul_exp_sinh hc_ge (mul_nonneg ha_pos.le hu.1)).trans
              (by gcongr; exact Real.sinh_nonneg_iff.mpr (mul_nonneg ha_pos.le hu.1))
          simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hle1 ha_pos.le
      have hpow := Real.rpow_le_rpow
        (modelSine_nonneg_of_le_modelBallRadius (mul_nonneg hc_pos.le hu.1)
          (by rw [modelBallRadius_of_nonpos hK hR.le]
              exact (mul_le_mul_of_nonneg_left hu.2 hc_pos.le).trans_eq
                (div_mul_cancel₀ R hr.ne')))
        hs_le hN1.le
      rw [Real.mul_rpow (by positivity) (modelSine_nonneg_of_le_modelBallRadius hu.1
          (by rw [modelBallRadius_of_nonpos hK hr.le]; exact hu.2)),
        Real.mul_rpow hc_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at hpow
      have h1 : Real.sqrt (κ / (N - 1)) * (N - 1) = Real.sqrt ((N - 1) * κ) := by
        calc Real.sqrt (κ / (N - 1)) * (N - 1)
            = Real.sqrt (κ / (N - 1)) * Real.sqrt ((N - 1) ^ 2) := by rw [Real.sqrt_sq hN1.le]
          _ = Real.sqrt (κ / (N - 1) * (N - 1) ^ 2) :=
                (Real.sqrt_mul (div_nonneg hκ hN1.le) ((N - 1) ^ 2)).symm
          _ = Real.sqrt ((N - 1) * κ) := by congr 1; field_simp [hN1.ne']
      rwa [show Real.sqrt (κ / (N - 1)) * (R - r) * (N - 1) =
        (Real.sqrt (κ / (N - 1)) * (N - 1)) * (R - r) by ring, h1] at hpow
  have hint_le := intervalIntegral.integral_mono_on hr.le
    ((((continuous_modelSine K).comp (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr hN1.le).intervalIntegrable (μ := volume) 0 r)
    ((((continuous_modelSine K).rpow_const
      fun _ ↦ Or.inr hN1.le).intervalIntegrable (μ := volume) 0 r).const_mul _)
    hpt
  rw [intervalIntegral.integral_const_mul] at hint_le
  rw [hVR_eq, modelBallVolumeReal_def, modelBallRadius_of_nonpos hK hr.le]
  have hcN : c * c ^ (N - 1) = c ^ N := by
    calc c * c ^ (N - 1) = c ^ (1 : ℝ) * c ^ (N - 1) := by rw [Real.rpow_one]
      _ = c ^ (1 + (N - 1)) := (Real.rpow_add hc_pos _ _).symm
      _ = c ^ N := by ring_nf
  calc c * ∫ u in (0 : ℝ)..r, (modelSine K (c * u)) ^ (N - 1)
      ≤ c * (c ^ (N - 1) * Real.exp (Real.sqrt ((N - 1) * κ) * (R - r)) *
          ∫ u in (0 : ℝ)..r, (modelSine K u) ^ (N - 1)) :=
        mul_le_mul_of_nonneg_left hint_le hc_pos.le
    _ = c ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * (R - r)) *
          ∫ u in (0 : ℝ)..r, (modelSine K u) ^ (N - 1) := by rw [← hcN]; ring

end ModelBallVolumeReal

/-! ### 3. Qian's weighted Bishop–Gromov comparison -/

section WeightedComparison

open scoped Matrix.Norms.Operator

private def matTraceCLM {m : ℕ} : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin m) ℝ ℝ).toContinuousLinearMap

private def matTransposeCLM {m : ℕ} :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
     map_smul' := fun c M ↦ Matrix.transpose_smul c M } :
    Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ).toContinuousLinearMap

private theorem matrix_eq_sum_single {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.single, Matrix.sum_apply, ite_and]

private theorem hasDerivWithinAt_matrix {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : Set ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (B t i j) s t) :
    HasDerivWithinAt A (B t) s t := by
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single _, matrix_eq_sum_single (B t)]
  exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ (h i j).smul_const _

private theorem hasDerivAt_matrix {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun r ↦ A r i j) (B t i j) t) : HasDerivAt A (B t) t := by
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single _, matrix_eq_sum_single (B t)]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

private theorem continuousOn_matrix {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun r ↦ A r i j) s) : ContinuousOn A s :=
  (LinearMap.continuous_of_finiteDimensional (f := ({
    toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (Fin m → Fin m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ))).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j)

private theorem matrix_inv_eq_ringInverse {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M⁻¹ = Ring.inverse M := by
  by_cases h : IsUnit M.det
  · obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr h
    rw [Ring.inverse_unit]; exact Matrix.inv_eq_right_inv (by exact_mod_cast u.mul_inv)
  · rw [Ring.inverse_non_unit _ (mt (Matrix.isUnit_iff_isUnit_det M).mp h)]
    exact Matrix.nonsing_inv_apply_not_isUnit M h

private theorem trace_sq_ge_sq_trace_div {m : ℕ} (hm : 1 ≤ m) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ = U) : (U.trace) ^ 2 / (m : ℝ) ≤ (U * U).trace := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htr : (U * U).trace = ∑ i : Fin m, ∑ j : Fin m, (U i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : U j i = U i j := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun hU i) j
    rw [hji, sq]
  have hdiag : ∑ i : Fin m, (U i i) ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, (U i j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ (U i j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hcs : (∑ i : Fin m, U i i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (U i i) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin m)))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ U i i)
  rw [htr, div_le_iff₀ hm_pos, mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag hm_pos.le)

/-- **Weighted matrix Riccati comparison**: for `d ≥ 1`, `m > 0`, `K ≤ 0`, a matrix Jacobi
solution `A'' + R A = 0` (`A(0) = 0`, `A'(0) = I`, symmetric Wronskian, `det A ≠ 0`), and a `C²`
potential `f` satisfying `(R t).trace + f''(t) - f'(t)² / m ≥ (d + m) K` on `(0, T]`, we have
`det A > 0` and `exp(-f(t)) det A(t) / s_K(t)^{d + m}` is nonincreasing on `(0, T]`. -/
private theorem antitoneOn_weighted_det_div_modelSine_rpow_of_matrix_jacobi {d : ℕ} (hd : 1 ≤ d)
    {m K T : ℝ} (hm : 0 < m) (hK : K ≤ 0) (hT : 0 < T)
    {A B R : ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℝ → ℝ}
    (hAd : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (B t) (Icc 0 T) t)
    (hAd_o : ∀ t ∈ Ioc 0 T, HasDerivAt A (B t) t) (hBc : ContinuousOn B (Icc 0 T))
    (hBd : ∀ t ∈ Ioc 0 T, HasDerivAt B (-(R t * A t)) t)
    (hW : ∀ t ∈ Ioc 0 T, (A t)ᵀ * B t = (B t)ᵀ * A t)
    (hfd : ∀ t ∈ Icc 0 T, HasDerivAt f (deriv f t) t) (hf'c : ContinuousOn (deriv f) (Icc 0 T))
    (hfd2 : ∀ t ∈ Ioc 0 T, HasDerivAt (deriv f) (deriv (deriv f) t) t)
    (hRicBE : ∀ t ∈ Ioc 0 T,
      ((d : ℝ) + m) * K ≤ (R t).trace + deriv (deriv f) t - (deriv f t) ^ 2 / m)
    (hA0 : A 0 = 0) (hB0 : B 0 = 1) (hdet : ∀ t ∈ Ioc 0 T, (A t).det ≠ 0) :
    AntitoneOn (fun t ↦ Real.exp (-f t) * (A t).det / (modelSine K t) ^ ((d : ℝ) + m)) (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T, 0 < (A t).det := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hP_pos : (0 : ℝ) < (d : ℝ) + m := by positivity
  have hAc : ContinuousOn A (Icc 0 T) := fun t ht ↦ (hAd t ht).continuousWithinAt
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • A t) (𝓝[>] 0) (𝓝 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp (hAd 0 (left_mem_Icc.mpr hT.le))).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun x hx ↦
        ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩))
    rw [hB0] at h1; exact h1.congr fun t ↦ by simp [slope_def_module, hA0]
  have hdet_pos : ∀ t ∈ Ioc 0 T, 0 < (A t).det := by
    have h1 : Tendsto (fun t : ℝ ↦ (t⁻¹ • A t).det) (𝓝[>] 0) (𝓝 1) := by
      rw [← Matrix.det_one (n := Fin d) (R := ℝ)]
      exact (Matrix.differentiable_det.continuous.tendsto 1).comp hslope
    obtain ⟨ε, hεpos, hεI⟩ := ((h1.eventually (Ioi_mem_nhds zero_lt_one)).and
      (Ioc_mem_nhdsGT hT)).exists
    have hAε : 0 < (A ε).det := by
      change 0 < (ε⁻¹ • A ε).det at hεpos; rw [Matrix.det_smul, Fintype.card_fin] at hεpos
      exact pos_of_mul_pos_right hεpos (pow_nonneg (inv_nonneg.mpr hεI.1.le) d)
    intro t ht; by_contra hle; push Not at hle
    have hu : uIcc t ε ⊆ Ioc 0 T := fun x hx ↦
      ⟨(lt_min ht.1 hεI.1).trans_le hx.1, hx.2.trans (max_le ht.2 hεI.2)⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc
      (Matrix.differentiable_det.continuous.comp_continuousOn
        (hAc.mono (hu.trans Ioc_subset_Icc_self)))
      (Icc_subset_uIcc ⟨(lt_of_le_of_ne hle (hdet t ht)).le, hAε.le⟩)
    exact hdet c (hu hc) hc0
  let U : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ B t * (A t)⁻¹
  have hUsymm : ∀ t ∈ Ioc 0 T, (U t)ᵀ = U t := fun t ht ↦ by
    have hinv : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht))
    have h1 := congrArg (fun M ↦ ((A t)⁻¹)ᵀ * M * (A t)⁻¹) (hW t ht)
    rw [← Matrix.mul_assoc ((A t)⁻¹)ᵀ,
      show ((A t)⁻¹)ᵀ * (A t)ᵀ = 1 by rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one],
      Matrix.one_mul, Matrix.mul_assoc ((A t)⁻¹)ᵀ, Matrix.mul_assoc (B t)ᵀ, hinv,
      Matrix.mul_one] at h1
    rw [Matrix.transpose_mul]; exact h1.symm
  have hUd : ∀ t ∈ Ioc 0 T, HasDerivAt U (-R t - U t * U t) t := fun t ht ↦ by
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (A t)).mpr (isUnit_iff_ne_zero.mpr (hdet t ht))
    have hinv_d : HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * B t * (A t)⁻¹) t := by
      simp_rw [matrix_inv_eq_ringInverse]
      refine ((hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt t
        (hAd_o t ht)).congr_deriv ?_
      change -((↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ) * B t * (↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ)) =
        -(Ring.inverse (A t)) * B t * Ring.inverse (A t)
      rw [← hu, Ring.inverse_unit, neg_mul, neg_mul]
    refine ((hBd t ht).mul hinv_d).congr_deriv ?_
    simp only [U, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht)), Matrix.mul_one]; abel
  let η : ℝ → ℝ := fun t ↦ ((U t).trace - deriv f t) / ((d : ℝ) + m)
  have hη_d : ∀ r ∈ Ioc 0 T,
      HasDerivAt η (((-R r - U r * U r).trace - deriv (deriv f) r) / ((d : ℝ) + m)) r :=
    fun r hr ↦ (((matTraceCLM.hasFDerivAt.comp_hasDerivAt r (hUd r hr)).sub
      (hfd2 r hr))).div_const ((d : ℝ) + m)
  have hle_cot : ∀ t ∈ Ioc 0 T, η t ≤ modelCotangent K t := fun t ht ↦
    le_modelCotangent_of_riccati_le (fun h ↦ absurd h (not_lt.mpr hK))
      (fun r hr ↦ by rw [(hη_d r hr).deriv]; exact hη_d r hr)
      (fun r hr ↦ by
        rw [(hη_d r hr).deriv]
        have htr : (-R r - U r * U r).trace = -(R r).trace - (U r * U r).trace := by
          simp [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        have h1 := hRicBE r hr; have h2 := trace_sq_ge_sq_trace_div hd (hUsymm r hr)
        change ((-R r - U r * U r).trace - deriv (deriv f) r) / ((d : ℝ) + m) ≤
          -(((U r).trace - deriv f r) / ((d : ℝ) + m)) ^ 2 - K
        rw [htr, div_pow, div_le_iff₀ hP_pos]
        have hcs : ((U r).trace - deriv f r) ^ 2 / ((d : ℝ) + m) ≤
            (U r).trace ^ 2 / (d : ℝ) + (deriv f r) ^ 2 / m := by
          rw [div_le_iff₀ hP_pos]
          have hsq : 0 ≤ (m * (U r).trace + (d : ℝ) * deriv f r) ^ 2 / ((d : ℝ) * m) :=
            div_nonneg (sq_nonneg _) (mul_pos hd_pos hm).le
          have halg : (U r).trace ^ 2 / (d : ℝ) + (deriv f r) ^ 2 / m =
              (((U r).trace - deriv f r) ^ 2 +
                (m * (U r).trace + (d : ℝ) * deriv f r) ^ 2 / ((d : ℝ) * m)) / ((d : ℝ) + m) := by
            field_simp [hd_pos.ne', hm.ne', hP_pos.ne']; ring
          rw [halg, div_mul_cancel₀ _ hP_pos.ne']; linarith
        have hmul_eq : (-(((U r).trace - deriv f r) ^ 2 / ((d : ℝ) + m) ^ 2) - K) *
            ((d : ℝ) + m) = -(((U r).trace - deriv f r) ^ 2 / ((d : ℝ) + m)) -
              ((d : ℝ) + m) * K := by field_simp [hP_pos.ne']
        rw [hmul_eq]; linarith)
      (by
        have htU : Tendsto (fun r : ℝ ↦ r • U r) (𝓝[>] 0) (𝓝 1) := by
          have hB_t : Tendsto B (𝓝[>] 0) (𝓝 1) := by
            simpa [hB0] using (hBc 0 (left_mem_Icc.mpr hT.le)).tendsto.mono_left
              (nhdsWithin_le_iff.mpr
                (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self))
          have hinv1 : ContinuousAt (Inv.inv : Matrix (Fin d) (Fin d) ℝ → _) 1 := by
            simp_rw [show (Inv.inv : Matrix (Fin d) (Fin d) ℝ → _) = Ring.inverse from
              funext matrix_inv_eq_ringInverse]
            exact NormedRing.inverse_continuousAt (1 : (Matrix (Fin d) (Fin d) ℝ)ˣ)
          refine (by simpa [Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin d) (Fin d) ℝ))]
            using hB_t.mul (hinv1.tendsto.comp hslope) :
            Tendsto (fun r : ℝ ↦ B r * (r⁻¹ • A r)⁻¹) (𝓝[>] 0) (𝓝 1)).congr' ?_
          filter_upwards [Ioc_mem_nhdsGT hT] with r hr
          simp [U, Matrix.inv_eq_right_inv (show (r⁻¹ • A r) * (r • (A r)⁻¹) = 1 by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet r hr))])]
        have httr : Tendsto (fun r : ℝ ↦ r * (U r).trace) (𝓝[>] 0) (𝓝 (d : ℝ)) := by
          have htr := (matTraceCLM.continuous.tendsto 1).comp htU
          rw [show matTraceCLM (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) by
            simp [matTraceCLM, Matrix.trace, Matrix.diag]] at htr
          exact htr.congr fun r ↦ by simp [matTraceCLM, Matrix.trace, Matrix.diag]
        have hf'_tend : Tendsto (fun r : ℝ ↦ r * deriv f r) (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul
            ((hf'c 0 (left_mem_Icc.mpr hT.le)).tendsto.mono_left (nhdsWithin_le_iff.mpr
              (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self)))
        have hth : Tendsto (fun r : ℝ ↦ r * η r) (𝓝[>] 0) (𝓝 ((d : ℝ) / ((d : ℝ) + m))) := by
          have hsub := (httr.sub hf'_tend).div_const ((d : ℝ) + m); rw [sub_zero] at hsub
          exact hsub.congr fun r ↦ by simp only [η]; ring
        have hlim0 := ((((tendsto_modelSine_div_zero K).mono_left
            (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).pow 2).mul
          (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)).mul
          (hth.sub ((tendsto_mul_modelCotangent_zero K).mono_left
            (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)))
        refine (by simpa only [id_eq, one_pow, mul_zero, zero_mul] using hlim0 :
          Tendsto (fun x : ℝ ↦ (modelSine K x / x) ^ 2 * x * (x * η x - x * modelCotangent K x))
            (𝓝[>] 0) (𝓝 0)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        field_simp [hr.ne']) t ht
  have hs_pos : ∀ t ∈ Ioc 0 T, 0 < modelSine K t := fun t ht ↦
    modelSine_pos ht.1 fun hK' ↦ absurd hK' (not_lt.mpr hK)
  let P : ℝ := (d : ℝ) + m
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-f t) * (A t).det / (modelSine K t) ^ P
  have hψ_d : ∀ t ∈ Ioc 0 T, HasDerivAt ψ
      ((Real.exp (-f t) * (A t).det * (P * η t) * (modelSine K t) ^ P -
        Real.exp (-f t) * (A t).det * (P * (modelSine K t) ^ (P - 1) * modelCosine K t)) /
        ((modelSine K t) ^ P) ^ 2) t := fun t ht ↦ by
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-f s)) (Real.exp (-f t) * (-deriv f t)) t :=
      ((hfd t (Ioc_subset_Icc_self ht)).neg.exp).congr_deriv (by dsimp only [Pi.neg_apply])
    have hdet_d : HasDerivAt (fun s ↦ (A s).det) ((A t).det * (U t).trace) t :=
      ((Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr (hdet t ht))).comp_hasDerivAt t
        (hAd_o t ht)).congr_deriv (by
          change (A t).det * ((A t)⁻¹ * B t).trace = _; rw [Matrix.trace_mul_comm (A t)⁻¹ (B t)])
    have hnum_d : HasDerivAt (fun s ↦ Real.exp (-f s) * (A s).det)
        (Real.exp (-f t) * (A t).det * (P * η t)) t :=
      (hexp_d.mul hdet_d).congr_deriv (by dsimp only [η, P]; field_simp [hP_pos.ne']; ring)
    have hden_d : HasDerivAt (fun s ↦ (modelSine K s) ^ P)
        (P * (modelSine K t) ^ (P - 1) * modelCosine K t) t :=
      ((hasDerivAt_modelSine K t).rpow_const (p := P) (Or.inl (hs_pos t ht).ne')).congr_deriv
        (by ring)
    exact hnum_d.div hden_d (Real.rpow_pos_of_pos (hs_pos t ht) P).ne'
  refine ⟨antitoneOn_of_deriv_nonpos (convex_Ioc 0 T)
    (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_, hdet_pos⟩
  have htI : t ∈ Ioc 0 T := interior_subset ht
  rw [(hψ_d t htI).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hsm : (modelSine K t) ^ P = (modelSine K t) ^ (P - 1) * modelSine K t := by
    calc (modelSine K t) ^ P = (modelSine K t) ^ ((P - 1) + 1) := by ring_nf
      _ = (modelSine K t) ^ (P - 1) * (modelSine K t) ^ (1 : ℝ) :=
            Real.rpow_add (hs_pos t htI) (P - 1) 1
      _ = (modelSine K t) ^ (P - 1) * modelSine K t := by rw [Real.rpow_one]
  have hsub : η t * modelSine K t - modelCosine K t ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ (hs_pos t htI)).mp (hle_cot t htI))
  rw [show Real.exp (-f t) * (A t).det * (P * η t) * (modelSine K t) ^ P -
      Real.exp (-f t) * (A t).det * (P * (modelSine K t) ^ (P - 1) * modelCosine K t) =
      Real.exp (-f t) * (A t).det * P * (modelSine K t) ^ (P - 1) *
        (η t * modelSine K t - modelCosine K t) by rw [hsm]; ring]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hdet_pos t htI).le) hP_pos.le)
      (Real.rpow_nonneg (hs_pos t htI).le _)) hsub

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private def expDerivLin (p : M) (w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p w) :=
  (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap

private def tangentCastEquiv {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem tangentCastEquiv_eq {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tangentCastEquiv (I := I) hq u = u := by subst hq; rfl

private theorem radialAreaDensity_eq_abs_det_frame {m : ℕ} (hm : m = Module.finrank ℝ E - 1)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r' r : ℝ} (hr0 : 0 < r) (hrr' : r ≤ r')
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bp : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I p)) (hbp_none : bp none = v)
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • bp (some j)))
    (hJ_orth : ∀ j, (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp none = 0) :
    radialAreaDensity I M p v r =
      |(Matrix.of fun i j : Fin m ↦
        (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp (some i)).det| := by
  subst hγ_def; have hr'_nn : 0 ≤ r' := hr0.le.trans hrr'; have hrI : r ∈ Icc 0 r' := ⟨hr0.le, hrr'⟩
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    expDerivLin (I := I) p (r • v)
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    (frameCoord hγ hr'_nn bFull (J j) r).ofLp (some i)
  have hTJ : ∀ l : Fin m, T (bp (some l)) = r⁻¹ • J l r := fun l ↦ by
    rw [hJ_def l r]; change T (bp (some l)) = r⁻¹ • T (r • bp (some l))
    rw [map_smul, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  have hrv : ⟪T (bp none), T (bp none)⟫_ℝ = 1 := by
    rw [hbp_none]; exact inner_mfderiv_riemannianExp_unit_radial (by rw [hexp_univ]; trivial) hv
  have hgauss : ∀ j : Fin m, ⟪T (bp none), T (bp (some j))⟫_ℝ = 0 := fun j ↦ by
    rw [hbp_none, hTJ j, real_inner_smul_right, hJ_def j r]
    have h0 : ⟪v, bp (some j)⟫_ℝ = 0 := hbp_none ▸ bp.orthonormal.2 (Option.some_ne_none j).symm
    have ha : ⟪T v, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
        (r • bp (some j))⟫_ℝ = 0 :=
      inner_mfderiv_riemannianExp_radial_angular (by rw [hexp_univ]; trivial) h0
    rw [ha, mul_zero]
  let G : Matrix (Option (Fin m)) (Option (Fin m)) ℝ := Matrix.of fun k l ↦ match k, l with
    | none, none => 1 | none, some _ => 0 | some _, none => 0
    | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j
  have hG : Matrix.gram ℝ (fun k ↦ T (bp k)) = G := by
    ext k l; simp only [Matrix.gram_apply, G, Matrix.of_apply]
    cases k with
    | none => cases l with | none => exact hrv | some j => exact hgauss j
    | some i => cases l with
      | none => rw [real_inner_comm]; exact hgauss i
      | some j =>
        rw [hTJ i, hTJ j, real_inner_smul_left, real_inner_smul_right,
          ← inner_frameCoord hγ hr'_nn bFull (J i) (J j) hrI,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
        simp only [hJ_orth i, hJ_orth j, star_trivial, mul_zero, zero_add, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hblock_det : G.det = (r⁻¹ ^ 2) ^ m * A.det ^ 2 := by
    rw [← Matrix.det_reindex_self (finSuccEquiv m).symm G, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, finSuccEquiv_zero,
      finSuccEquiv_succ, Fin.val_zero, pow_zero, one_mul, G, Matrix.of_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
    have hsub : ((Matrix.of fun k l ↦ match k, l with
        | none, none => (1 : ℝ) | none, some _ => 0 | some _, none => 0
        | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j).submatrix
        (finSuccEquiv m) (finSuccEquiv m)).submatrix Fin.succ Fin.succ = (r⁻¹ ^ 2) • (Aᵀ * A) := by
      ext i j; simp [sq, mul_assoc]
    rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsq_T : T.normDet ^ 2 = (Matrix.gram ℝ fun k ↦ T (bp k)).det := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using LinearMap.normDet_sq_eq_det_gram T bp
  refine (sq_eq_sq₀ (radialAreaDensity_nonneg p v hr0.le) (abs_nonneg _)).mp ?_
  rw [radialAreaDensity_def, ← hm, mul_pow]
  change (r ^ m) ^ 2 * T.normDet ^ 2 = |A.det| ^ 2
  rw [hsq_T, hG, hblock_det, sq_abs, ← mul_assoc, ← pow_mul, mul_comm m 2, pow_mul, ← mul_pow,
    inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr0.ne'), one_pow, one_mul]

private theorem curveVelocityWithin_riemannianExp_ray (p : M) (v : TangentSpace I p)
    {r' : ℝ} (hr' : 0 < r') {r : ℝ} (hr : r ∈ Icc 0 r') :
    curveVelocityWithin I (fun x : ℝ ↦ riemannianExp I M p (x • v)) (Icc 0 r') r =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun x : ℝ ↦ x • v) r
      (ContinuousLinearMap.toSpanSingleton ℝ v) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasDerivAt_id r).smul_const v).congr_deriv (one_smul ℝ v)).hasFDerivAt
  have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) :=
    ((contMDiffOn_riemannianExp p).contMDiffAt
      (by rw [hexp_univ]; exact univ_mem)).mdifferentiableAt (by simp)
  rw [curveVelocityWithin_apply]
  change (mfderivWithin 𝓘(ℝ, ℝ) I (riemannianExp I M p ∘ fun x : ℝ ↦ x • v) (Icc 0 r') r)
    (1 : TangentSpace 𝓘(ℝ, ℝ) r) = _
  rw [(hexp_d.hasMFDerivAt.comp r hray).hasMFDerivWithinAt.mfderivWithin
    (uniqueDiffOn_Icc hr' r hr).uniqueMDiffWithinAt]
  change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
    ((1 : ℝ) • (v : TangentSpace I p)) = _; rw [one_smul]

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem ricci_eq_frameCurvMat_trace {m : ℕ} {r' r : ℝ} (hr' : 0 < r') (hr : r ∈ Icc 0 r')
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (hb_none : bFull none = curveVelocityWithin I γ (Icc 0 r') 0) :
    (Matrix.of fun i j : Fin m ↦ frameCurvMat hγ hr'.le bFull r (some i) (some j)).trace =
      (leviCivitaConnection I M).ricciTensor (γ r) (curveVelocityWithin I γ (Icc 0 r') r)
        (curveVelocityWithin I γ (Icc 0 r') r) ∧
      ‖curveVelocityWithin I γ (Icc 0 r') r‖ = 1 := by
  let b_r := bFull.map (geodesicParallelEquiv hγ hr'.le hr)
  have hbr_none : b_r none = curveVelocityWithin I γ (Icc 0 r') r := by
    simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hb_none]
    exact geodesicParallelSection_curveVelocityWithin hγ hr'.le hr
  refine ⟨?_, hbr_none ▸ b_r.orthonormal.1 none⟩
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ r) b_r _ _, Fintype.sum_option,
    hbr_none, (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply,
    inner_zero_right, zero_add, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, Matrix.of_apply, frameCurvMat_apply, b_r, OrthonormalBasis.map_apply,
    geodesicParallelEquiv_apply]; exact real_inner_comm _ _

private theorem frame_jacobi_det_ne_zero {m : ℕ} {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r' r : ℝ} (hr0 : 0 < r) (hrr' : r < r') (hmin : dist p (riemannianExp I M p (r' • v)) = r')
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (w : Fin m → TangentSpace I p) (hw_linind : LinearIndependent ℝ w)
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w j))
    (hJ_orth : ∀ j, (frameCoord hγ (hr0.trans hrr').le bFull (J j) r).ofLp none = 0) :
    (Matrix.of fun i j : Fin m ↦
      (frameCoord hγ (hr0.trans hrr').le bFull (J j) r).ofLp (some i)).det ≠ 0 := by
  subst hγ_def; have hr'_pos : 0 < r' := hr0.trans hrr'; intro hdet0
  obtain ⟨c, hc_ne, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hsumJ : ∑ j : Fin m, c j • J j r = 0 := by
    have hcoord0 : ∀ k : Option (Fin m), (frameCoord hγ hr'_pos.le bFull
        (fun s ↦ ∑ j : Fin m, c j • J j s) r).ofLp k = 0 := fun k ↦ by
      simp only [frameCoord_apply, inner_sum, real_inner_smul_right]
      cases k with
      | none =>
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 := hJ_orth j; simp only [frameCoord_apply] at h0; rw [h0, mul_zero]
      | some i =>
        simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, frameCoord_apply, mul_comm] using
          congrFun hAc i
    rw [← sum_frameCoord hγ hr'_pos.le bFull (fun s ↦ ∑ j : Fin m, c j • J j s) ⟨hr0.le, hrr'.le⟩]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hcoord0 k, zero_smul]
  let w' : Fin m → TangentSpace 𝓘(ℝ, TangentSpace I p) (r • v) := w
  have hlin : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
      (∑ j : Fin m, (c j * r) • w' j) = 0 := by
    rw [map_sum]; convert hsumJ using 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hJ_def j r, mul_smul, map_smul]; rfl
  have hker := (injective_iff_map_eq_zero _).mp
    (injective_mfderiv_riemannianExp_of_lt_minimizing hv hr0 hrr' hmin) _ hlin
  exact hc_ne (funext fun j ↦ (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hw_linind
    (fun j ↦ c j * r) hker j)).resolve_right hr0.ne')

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem hasDerivAt_comp_curveVelocity {h : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hh : MDifferentiableAt I 𝓘(ℝ) h (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    HasDerivAt (h ∘ γ) (mvfderiv I h (γ t) (curveVelocity I γ t)) t := by
  have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hh.hasMFDerivAt.comp t hγ.hasMFDerivAt)
  refine hasDerivAt_iff_hasFDerivAt.mpr
    (hm.congr_fderiv (ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_))
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ t) (x : TangentSpace 𝓘(ℝ, ℝ) t) = x • curveVelocity I γ t := by
    calc (mfderiv 𝓘(ℝ, ℝ) I γ t) (x : TangentSpace 𝓘(ℝ, ℝ) t)
        = (mfderiv 𝓘(ℝ, ℝ) I γ t) (x • (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
          congrArg (mfderiv 𝓘(ℝ, ℝ) I γ t) (mul_one x).symm
      _ = x • curveVelocity I γ t := by rw [map_smul, curveVelocity_apply]; rfl
  change (mfderiv I 𝓘(ℝ) h (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ t) (x : TangentSpace 𝓘(ℝ, ℝ) t)) =
    x • mvfderiv I h (γ t) (curveVelocity I γ t)
  rw [h1, map_smul]; rfl

/-- **Qian's (1997) weighted radial area comparison**: on a complete boundaryless smooth
Riemannian manifold `(M, g)` of dimension `n ≥ 2` with `C²` weight `h : M → ℝ`, real parameter
`N ≥ n` (with `∇h ≡ 0` when `N = n`), and `κ ≥ 0` satisfying
`Ric_h^{N - n} ≥ -κ g`, for `K = -κ / (N - 1)` and every unit vector `v ∈ T_p M`,
`r ↦ exp(-h(exp_p(rv))) 𝒜_p(v, r) / s_K(r)^{N - 1}` is nonincreasing on `(0, c(p, v))`. -/
theorem antitoneOn_weightedRadialAreaDensity_div_modelSine_rpow
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0)
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w)
    (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    AntitoneOn (fun r ↦
        Real.exp (-h (riemannianExp I M p (r • v))) * radialAreaDensity I M p v r /
          (modelSine (-κ / (N - 1)) r) ^ (N - 1))
      {r : ℝ | 0 < r ∧ ENNReal.ofReal r < cutTime I M p v} := by
  set K : ℝ := -κ / (N - 1)
  have hdim_real : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hN1 : 0 < N - 1 := by linarith
  have hK : K ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hN1.le
  rcases hN.eq_or_lt with hEq | hLt
  · have hgrad0 : ∀ x, mgradient I h x = 0 := hN_eq hEq
    have hgrad_fun : mgradient I h = 0 := funext hgrad0
    have hRic_unw : ∀ (x : M) (w : TangentSpace I x),
        ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
          (leviCivitaConnection I M).ricciTensor x w w := fun x w ↦ by
      have h0 := hRic x w; have hmn0 : N - (Module.finrank ℝ E : ℝ) = 0 := by linarith
      have hhess0 : hessian I h x w w = 0 := by
        rw [hessian_def, hgrad_fun,
          (leviCivitaConnection I M).isCovariantDerivativeOn.zero (mem_univ x), zero_apply,
          inner_zero_left]
      rw [bakryEmeryRicciDim_apply, bakryEmeryRicci_apply, hmn0, inv_zero, zero_mul, sub_zero,
        hhess0, add_zero] at h0
      rwa [show ((Module.finrank ℝ E : ℝ) - 1) * K = -κ by simp only [K, hEq]; field_simp [hN1.ne']]
    have hanti := antitoneOn_radialAreaDensity_div_modelSine_pow hdim hRic_unw p hv
    have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
    let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • v)
    have hγ_c2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ :=
      (contMDiffOn_univ.mp (by rw [← hexp_univ]; exact contMDiffOn_riemannianExp p)).of_le
        (by simp) |>.comp (contMDiff_id.smul contMDiff_const)
    have hf_const : ∀ r : ℝ, h (γ r) = h (γ 0) := fun r ↦
      is_const_of_deriv_eq_zero ((hh.comp hγ_c2).mdifferentiable two_ne_zero |>.differentiable)
        (fun t ↦ by
          rw [(hasDerivAt_comp_curveVelocity (hh.mdifferentiable two_ne_zero (γ t))
            (hγ_c2.mdifferentiable two_ne_zero t)).deriv, ← inner_mgradient, hgrad0 (γ t),
            inner_zero_left]) r 0
    intro s hs t ht hst; dsimp only
    have hpow : ∀ r : ℝ, 0 < r →
        (modelSine K r) ^ (N - 1) = (modelSine K r) ^ (Module.finrank ℝ E - 1) := fun r _ ↦ by
      rw [← hEq, show (Module.finrank ℝ E : ℝ) - 1 = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one], Real.rpow_natCast]
    rw [hpow s hs.1, hpow t ht.1, show h (riemannianExp I M p (s • v)) = h (γ s) from rfl,
      show h (riemannianExp I M p (t • v)) = h (γ t) from rfl, hf_const s, hf_const t,
      mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hanti hs ht hst) (Real.exp_pos _).le
  · intro s hs t ht hst
    obtain ⟨r', htr', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime ht.1.le ht.2
    have hr'_pos : 0 < r' := ht.1.trans htr'
    have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
    have hgeo_univ : geodesicInterval I M p v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
    let d : ℕ := Module.finrank ℝ E - 1; have hd : 1 ≤ d := by omega
    let m : ℝ := N - (Module.finrank ℝ E : ℝ); have hm : 0 < m := sub_pos.mpr hLt
    have hdm_eq : (d : ℝ) + m = N - 1 := by
      dsimp only [d, m]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • v)
    have hγ_univ : IsGeodesicCurveOn I γ univ :=
      ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
        (fun r _ ↦ riemannianExp_smul p v r)).mono uniqueDiffOn_univ (by rw [hgeo_univ])
    have hγ : IsGeodesicCurveOn I γ (Icc 0 r') :=
      hγ_univ.mono (uniqueDiffOn_Icc hr'_pos) (subset_univ _)
    have hγ0 : γ 0 = p := by simp [γ]
    let e0 : TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I p := tangentCastEquiv hγ0
    let v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Icc 0 r') 0
    have hv₀_eq : e0 v₀ = v := by
      have hv0' : v₀ = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) v :=
        curveVelocityWithin_riemannianExp_ray p v hr'_pos (left_mem_Icc.mpr hr'_pos.le)
      rw [tangentCastEquiv_eq hγ0 v₀, hv0', zero_smul]
      exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
    have hv₀_norm : ‖v₀‖ = 1 := by rw [← e0.norm_map, hv₀_eq, hv]
    have hfin_orth : Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = d := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 :=
        finrank_span_singleton (fun h' ↦ by rw [h', norm_zero] at hv₀_norm; norm_num at hv₀_norm)
      have h3 := TauCeti.finrank_tangentSpace (I := I) (γ 0); omega
    let bOrth : OrthonormalBasis (Fin d) ℝ (Submodule.span ℝ {v₀})ᗮ :=
      (stdOrthonormalBasis ℝ (Submodule.span ℝ {v₀})ᗮ).reindex (finCongr hfin_orth)
    let e_vec : Option (Fin d) → TangentSpace I (γ 0) := Option.elim' v₀ (fun i ↦ (bOrth i).1)
    have horth_e : Orthonormal ℝ e_vec := ⟨fun k ↦ by
      cases k with | none => exact hv₀_norm | some i => exact bOrth.orthonormal.1 i,
      fun k l hkl ↦ by
        cases k with
        | none => cases l with
          | none => exact absurd rfl hkl
          | some j => exact (bOrth j).2 v₀ (Submodule.mem_span_singleton_self v₀)
        | some i => cases l with
          | none =>
            rw [real_inner_comm]
            exact (bOrth i).2 v₀ (Submodule.mem_span_singleton_self v₀)
          | some j => exact bOrth.orthonormal.2 (fun h' ↦ hkl (congrArg some h'))⟩
    let bFull_raw := basisOfLinearIndependentOfCardEqFinrank horth_e.linearIndependent (by
      rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ 0)]
      omega)
    let bFull : OrthonormalBasis (Option (Fin d)) ℝ (TangentSpace I (γ 0)) :=
      bFull_raw.toOrthonormalBasis
        (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth_e)
    have hbFull_eq : ∀ k, bFull k = e_vec k := fun k ↦ by
      rw [show bFull k = bFull_raw k from congrFun (Basis.coe_toOrthonormalBasis _ _) k]
      simp [bFull_raw]
    let w : Fin d → TangentSpace I p := fun j ↦ e0 (bOrth j).1
    have hvw : ∀ j, ⟪v, w j⟫_ℝ = 0 := fun j ↦ by
      rw [← hv₀_eq, e0.inner_map_map]; exact (bOrth j).2 v₀ (Submodule.mem_span_singleton_self v₀)
    let J : Fin d → ∀ r, TangentSpace I (γ r) := fun j r ↦
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w j)
    have hJ_univ : ∀ j, IsJacobiFieldOn I γ (J j) univ := fun j ↦ by
      have h' := isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar (I := I) p v (w j)
      rwa [hgeo_univ] at h'
    have hJ : ∀ j, IsJacobiFieldOn I γ (J j) (Icc 0 r') := fun j ↦
      (hJ_univ j).mono (uniqueDiffOn_Icc hr'_pos) (subset_univ _)
    have hJ_inf : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun r ↦ TotalSpace.mk' E (γ r) (J j r)) (Icc 0 r') := fun j ↦
      (((by rw [← contMDiffOn_univ, ← hexp_univ]; exact contMDiffOn_riemannianExp p :
        ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)).contMDiff_tangentMap
        (m := ∞) (by simp)).comp (contMDiff_mk_smul_normed v (w j))).contMDiffOn
    have hJ_orth : ∀ j, ∀ r ∈ Icc 0 r', (frameCoord hγ hr'_pos.le bFull (J j) r).ofLp none = 0 :=
      fun j r hr ↦ by
        simp only [frameCoord_apply, hbFull_eq none, e_vec, Option.elim'_none]
        rw [geodesicParallelSection_curveVelocityWithin hγ hr'_pos.le hr,
          curveVelocityWithin_riemannianExp_ray p v hr'_pos hr]
        exact inner_mfderiv_riemannianExp_radial_angular (by rw [hexp_univ]; trivial) (hvw j)
    let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦
      Matrix.of fun i j ↦ (frameCoord hγ hr'_pos.le bFull (J j) r).ofLp (some i)
    let B : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ Matrix.of fun i j ↦
      (frameCoord hγ hr'_pos.le bFull
        (alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r')) r).ofLp (some i)
    let R : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦
      Matrix.of fun i j ↦ frameCurvMat hγ hr'_pos.le bFull r (some i) (some j)
    have hA0 : A 0 = 0 := by
      ext i j; simp only [A, Matrix.of_apply, frameCoord_apply]
      have hJ0 : J j 0 = 0 := (map_smul (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        ((0 : ℝ) • v)) (0 : ℝ) (w j : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
        (zero_smul ℝ _)
      simp [hJ0]
    have hB0 : B 0 = 1 := by
      ext i j; simp only [B, Matrix.of_apply, frameCoord_apply, geodesicParallelSection_apply_left]
      have hDJ0 : alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r') 0 = (bOrth j).1 :=
        ((hJ_univ j).alongCurveWithin_subset
          (uniqueDiffOn_Icc hr'_pos 0 (left_mem_Icc.mpr hr'_pos.le)) (subset_univ _)
          (left_mem_Icc.mpr hr'_pos.le) |>.trans
          (hgeo_univ ▸
            alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar p v (w j))).trans
          (tangentCastEquiv_eq hγ0 (bOrth j).1)
      rw [hDJ0, hbFull_eq (some i)]; simp only [e_vec, Option.elim'_some]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq,
          show ‖(bOrth i : TangentSpace I (γ 0))‖ = 1 from bOrth.orthonormal.1 i, one_pow]
      · rw [Matrix.one_apply_ne hij]; exact bOrth.orthonormal.2 hij
    have hAd_all : ∀ r ∈ Icc 0 r', HasDerivWithinAt A (B r) (Icc 0 r') r := fun r hr ↦
      hasDerivWithinAt_matrix (A := A) (B := B) fun i j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivWithinAt r
          (hasDerivWithinAt_frameCoord hr'_pos hγ bFull ((hJ_inf j).of_le (by simp)) hr)
    have hBd_all : ∀ r ∈ Ioo 0 r', HasDerivAt B (-(R r * A r)) r := fun r hr ↦
      hasDerivAt_matrix (A := B) (B := fun s ↦ -(R s * A s)) fun i j ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivAt r
          (hasDerivAt_frameCoord_jacobi hr'_pos (hJ j) bFull hr)).congr_deriv (by
            change -(euclideanMatCLM (frameCurvMat hγ hr'_pos.le bFull r)
              (frameCoord hγ hr'_pos.le bFull (J j) r)).ofLp (some i) = _
            rw [euclideanMatCLM_apply, Fintype.sum_option, hJ_orth j r (Ioo_subset_Icc_self hr),
              mul_zero, zero_add]
            simp only [Matrix.neg_apply, Matrix.mul_apply, R, A, Matrix.of_apply])
    have hW : ∀ r ∈ Ioc 0 t, (A r)ᵀ * B r = (B r)ᵀ * A r := fun r hr ↦ by
      let W : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ (A s)ᵀ * B s - (B s)ᵀ * A s
      have hdiff : ∀ x ∈ Ioo 0 r', HasDerivAt W 0 x := fun x hx ↦ by
        have hAx := (hAd_all x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
        have hBx := hBd_all x hx
        refine (((matTransposeCLM.hasFDerivAt.comp_hasDerivAt x hAx).mul hBx).sub
          ((matTransposeCLM.hasFDerivAt.comp_hasDerivAt x hBx).mul hAx)).congr_deriv ?_
        have hRT : (R x)ᵀ = R x := Matrix.ext fun i j ↦
          congrFun (congrFun (frameCurvMat_transpose hγ hr'_pos.le bFull (t := x)) i) j
        change (B x)ᵀ * B x + (A x)ᵀ * (-(R x * A x)) -
          ((-(R x * A x))ᵀ * A x + (B x)ᵀ * B x) = 0
        rw [Matrix.transpose_neg, Matrix.transpose_mul, hRT, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.mul_assoc]; abel
      have hcont : ContinuousOn W (Icc 0 r') := by
        have hAc : ContinuousOn A (Icc 0 r') := fun x hx ↦ (hAd_all x hx).continuousWithinAt
        have hBc : ContinuousOn B (Icc 0 r') := continuousOn_matrix fun i j ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (some i)).continuous.comp_continuousOn
            (continuousOn_frameCoord hγ hr'_pos.le bFull (hJ j).contMDiffOn_alongCurveWithin)
        exact ((matTransposeCLM.continuous.comp_continuousOn hAc).mul hBc).sub
          ((matTransposeCLM.continuous.comp_continuousOn hBc).mul hAc)
      have hWeq : ∀ ε ∈ Ioo 0 r, W r = W ε := fun ε hε ↦
        constant_of_has_deriv_right_zero (hcont.mono (Icc_subset_Icc hε.1.le (hr.2.trans htr'.le)))
          (fun x hx ↦ (hdiff x
            ⟨hε.1.trans_le hx.1, lt_trans hx.2 (hr.2.trans_lt htr')⟩).hasDerivWithinAt)
          r (right_mem_Icc.mpr hε.2.le)
      have htend0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
        simpa [W, hA0] using (hcont 0 (left_mem_Icc.mpr hr'_pos.le)).tendsto.mono_left
          (nhdsWithin_le_iff.mpr
            (Filter.mem_of_superset (Ioo_mem_nhdsGT hr'_pos) Ioo_subset_Icc_self))
      exact sub_eq_zero.mp (tendsto_nhds_unique ((tendsto_const_nhds (x := W r)).congr' <|
        Filter.mem_of_superset (Ioo_mem_nhdsGT hr.1) hWeq) htend0)
    have hBc_t : ContinuousOn B (Icc 0 t) := continuousOn_matrix fun i j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (some i)).continuous.comp_continuousOn
        ((continuousOn_frameCoord hγ hr'_pos.le bFull (hJ j).contMDiffOn_alongCurveWithin).mono
          (Icc_subset_Icc le_rfl htr'.le))
    have hdet_ne : ∀ r ∈ Ioc 0 t, (A r).det ≠ 0 := fun r hr ↦
      frame_jacobi_det_ne_zero hv hr.1 (hr.2.trans_lt htr') hmin rfl hγ bFull w
        ((horth_e.linearIndependent.comp some (Option.some_injective (Fin d))).map' e0.toLinearMap
          (LinearMap.ker_eq_bot.mpr e0.injective)) J (fun _ _ ↦ rfl)
        (fun j ↦ hJ_orth j r ⟨hr.1.le, hr.2.trans htr'.le⟩)
    let f : ℝ → ℝ := fun r ↦ h (γ r)
    have hγ_cinf : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
      (contMDiffOn_univ.mp (by rw [← hexp_univ]; exact contMDiffOn_riemannianExp p)).comp
        (contMDiff_id.smul contMDiff_const)
    have hf_c2 : ContDiff ℝ 2 f := contMDiff_iff_contDiff.mp (hh.comp (hγ_cinf.of_le (by simp)))
    have hf_d : ∀ r ∈ Icc 0 t, HasDerivAt f (deriv f r) r := fun r _ ↦
      (hf_c2.differentiable (by simp)).differentiableAt.hasDerivAt
    have hf'_c : ContinuousOn (deriv f) (Icc 0 t) := (hf_c2.continuous_deriv (by simp)).continuousOn
    have hf_d2 : ∀ r ∈ Ioc 0 t, HasDerivAt (deriv f) (deriv (deriv f) r) r := fun r _ ↦
      ((contDiff_succ_iff_deriv.mp hf_c2).2.2.differentiable
        one_ne_zero).differentiableAt.hasDerivAt
    have hvel_eq : ∀ r ∈ Icc 0 r',
        curveVelocityWithin I γ (Icc 0 r') r = curveVelocity I γ r := fun r hr ↦ by
      rw [curveVelocity_apply, curveVelocityWithin_apply]
      exact (hγ_cinf.mdifferentiable (by simp) r).hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin
        (uniqueDiffOn_Icc hr'_pos r hr).uniqueMDiffWithinAt ▸ rfl
    have hRicBE : ∀ r ∈ Ioc 0 t,
        ((d : ℝ) + m) * K ≤ (R r).trace + deriv (deriv f) r - (deriv f r) ^ 2 / m :=
      fun r hr ↦ by
        have hr_I : r ∈ Icc 0 r' := ⟨hr.1.le, hr.2.trans htr'.le⟩
        obtain ⟨hRtr_eq, hvel_norm⟩ :=
          ricci_eq_frameCurvMat_trace hr'_pos hr_I hγ bFull (hbFull_eq none)
        rw [hvel_eq r hr_I] at hRtr_eq hvel_norm
        have hf'_eq : deriv f r = mvfderiv I h (γ r) (curveVelocity I γ r) :=
          (hasDerivAt_comp_curveVelocity (hh.mdifferentiable two_ne_zero (γ r))
            (hγ_cinf.mdifferentiable (by simp) r)).deriv
        have hf''_eq : deriv (deriv f) r =
            hessian I h (γ r) (curveVelocity I γ r) (curveVelocity I γ r) := by
          let η : ℝ → M := γ ∘ fun s ↦ 1 * s + r
          have hη_geo : IsGeodesicCurveOn I η univ :=
            hγ_univ.comp_affine 1 r uniqueDiffOn_univ (mapsTo_univ _ _)
          have hη0 : η 0 = γ r := by simp [η]
          have hη_vel : (hη0 ▸ curveVelocity I η 0 : TangentSpace I (γ r)) =
              curveVelocity I γ r := by
            have hr0 : 1 * (0 : ℝ) + r = r := by ring
            have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ 1 * s + r) 0
                (ContinuousLinearMap.id ℝ ℝ) := hasMFDerivAt_iff_hasFDerivAt.mpr <|
              ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).add_const r).congr_of_eventuallyEq
                (Eventually.of_forall fun s ↦ by simp)
            have hcomp := (hγ_cinf.mdifferentiable (by simp) (1 * (0 : ℝ) + r)).hasMFDerivAt.comp 0
              hlin
            have hcv : curveVelocity I η 0 = curveVelocity I γ (1 * (0 : ℝ) + r) := by
              rw [curveVelocity_apply, curveVelocity_apply, hcomp.mfderiv]; rfl
            have hcast : ∀ (t₁ t₂ : ℝ) (ht : t₁ = t₂),
                (congrArg γ ht ▸ curveVelocity I γ t₁ : TangentSpace I (γ t₂)) =
                  curveVelocity I γ t₂ := fun t₁ t₂ ht ↦ by subst ht; rfl
            rw [Subsingleton.elim hη0 (congrArg γ hr0), hcv]; exact hcast _ _ hr0
          have h2 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hh.contMDiffAt univ_mem hη_geo hη0
          rw [hη_vel] at h2
          have hshift : deriv (h ∘ η) = fun s : ℝ ↦ deriv f (s + r) := funext fun s ↦ by
            change deriv (f ∘ fun u : ℝ ↦ 1 * u + r) s = deriv f (s + r)
            have hf_at : HasDerivAt f (deriv f (s + r)) (1 * s + r) := by
              simpa [one_mul] using
                ((hf_c2.differentiable (by simp)).differentiableAt (x := s + r)).hasDerivAt
            have hu_at : HasDerivAt (fun u : ℝ ↦ 1 * u + r) 1 s := by
              simpa using (((hasDerivAt_id s).const_mul (1 : ℝ)).congr_deriv (by simp)).add_const r
            simpa [one_mul] using (hf_at.comp s hu_at).deriv
          have h2' : HasDerivAt (fun s : ℝ ↦ deriv f (s + r))
              (hessian I h (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) 0 := by
            simpa only [hshift] using h2
          exact (((hf_d2 r hr).comp_of_eq 0 ((hasDerivAt_id 0).add_const r)
            (zero_add r).symm).congr_deriv (by ring)).unique h2'
        have hric_r := hRic (γ r) (curveVelocity I γ r)
        rw [hvel_norm, one_pow, mul_one, bakryEmeryRicciDim_apply, bakryEmeryRicci_apply,
          ← hRtr_eq, ← hf''_eq, ← hf'_eq] at hric_r
        rw [show ((d : ℝ) + m) * K = -κ by rw [hdm_eq]; simp only [K]; field_simp [hN1.ne']]
        dsimp only [m] at hric_r ⊢
        linarith [show (deriv f r * deriv f r) * (N - (Module.finrank ℝ E : ℝ))⁻¹ =
          deriv f r ^ 2 / (N - (Module.finrank ℝ E : ℝ)) by rw [div_eq_mul_inv, sq]]
    obtain ⟨hanti, hdet_pos⟩ :=
      antitoneOn_weighted_det_div_modelSine_rpow_of_matrix_jacobi hd hm hK ht.1
        (fun r hr ↦ (hAd_all r ⟨hr.1, hr.2.trans htr'.le⟩).mono (Icc_subset_Icc le_rfl htr'.le))
        (fun r hr ↦ (hAd_all r ⟨hr.1.le, hr.2.trans htr'.le⟩).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_lt htr')))
        hBc_t (fun r hr ↦ hBd_all r ⟨hr.1, hr.2.trans_lt htr'⟩) hW hf_d hf'_c hf_d2
        hRicBE hA0 hB0 hdet_ne
    have harea : ∀ r ∈ Ioc 0 t, radialAreaDensity I M p v r = |(A r).det| := fun r hr ↦
      radialAreaDensity_eq_abs_det_frame rfl hv hr.1 (hr.2.trans htr'.le) rfl hγ (bFull.map e0)
        (by simp [hbFull_eq none, e_vec, hv₀_eq]) bFull J
        (fun j s ↦ by simp [J, w, hbFull_eq (some j), e_vec])
        (fun j ↦ hJ_orth j r ⟨hr.1.le, hr.2.trans htr'.le⟩)
    have hst_t : s ∈ Ioc 0 t := ⟨hs.1, hst⟩; have htt_t : t ∈ Ioc 0 t := ⟨ht.1, le_rfl⟩
    dsimp only
    rw [harea s hst_t, harea t htt_t, abs_of_pos (hdet_pos s hst_t), abs_of_pos (hdet_pos t htt_t)]
    simpa only [f, γ, hdm_eq] using hanti hst_t htt_t hst

end WeightedComparison

section WeightedBishopGromovMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem integrableOn_weightedCutRadialAreaDensity
    {h : M → ℝ} (hh : Continuous h) (p : M)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun r : ℝ ↦
      if ENNReal.ofReal r < cutTime I M p (tangentEquivEuclidean (I := I) p v.1)
      then Real.exp (-h (riemannianExp I M p (r • tangentEquivEuclidean (I := I) p v.1))) *
        radialAreaDensity I M p (tangentEquivEuclidean (I := I) p v.1) r
      else 0) (Ioc 0 R) volume := by
  let e := tangentEquivEuclidean (I := I) p
  have hmeas_c : MeasurableSet {r : ℝ | ENNReal.ofReal r < cutTime I M p (e v.1)} :=
    (isOpen_lt ENNReal.continuous_ofReal continuous_const).measurableSet
  have hcont_exp : Continuous (fun r : ℝ ↦ riemannianExp I M p (r • e v.1)) := by
    have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
    exact (contMDiffOn_univ.mp
      (by rw [← hexp_univ]; exact contMDiffOn_riemannianExp p)).continuous.comp
      (continuous_id.smul continuous_const)
  have hcont_A : Continuous (fun r : ℝ ↦ radialAreaDensity I M p (e v.1) r) := by
    rw [show (fun r : ℝ ↦ radialAreaDensity I M p (e v.1) r) = fun r ↦
      r ^ (Module.finrank ℝ E - 1) * LinearMap.normDet
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e (r • v.1))).toLinearMap from
      funext fun r ↦ by rw [radialAreaDensity_def, map_smul]]
    exact (continuous_pow _).mul ((continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
      (continuous_id.smul continuous_const))
  have hcont_W := (Real.continuous_exp.comp (hh.comp hcont_exp).neg).mul hcont_A
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hcont_W.continuousOn
  refine Integrable.mono' ((intervalIntegrable_const (c := C) (a := 0) (b := R) (μ := volume)).1)
    (hcont_W.aestronglyMeasurable.indicator hmeas_c |>.congr (Eventually.of_forall fun r ↦ by
      simp [Set.indicator, e])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  split_ifs
  · exact hC r ⟨hr.1.le, hr.2⟩
  · simpa only [norm_zero] using (norm_nonneg _).trans (hC 0 ⟨le_rfl, hR⟩)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instContRiem_wbg :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- **Qian's (1997) weighted Bishop–Gromov volume comparison theorem**: on a complete
boundaryless smooth Riemannian manifold `(M, g)` of dimension `n ≥ 2` with `C²` weight
`h : M → ℝ`, real parameter `N ≥ n` (with `∇h ≡ 0` when `N = n`), and `κ ≥ 0` satisfying
`Ric_h^{N - n} ≥ -κ g`, the weighted ball volume ratio
`R ↦ μ_h(B(p, R)) / V_{N, K}(R)` (`K = -κ / (N - 1)`) is nonincreasing on `(0, ∞)`. -/
theorem weightedVolumeMeasure_ball_div_modelBallVolumeReal_antitoneOn
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0) (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w) (p : M) :
    AntitoneOn (fun R ↦ (weightedVolumeMeasure I M h).real (Metric.ball p R) /
        modelBallVolumeReal N (-κ / (N - 1)) R) (Ioi 0) := by
  have : ProperSpace M := properSpace_of_completeSpace I
  intro r hr R hR hrR; set K : ℝ := -κ / (N - 1)
  have hdim_real : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hN_gt1 : 1 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hK : K ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hN1.le
  rw [div_le_div_iff₀ (modelBallVolumeReal_pos hN_gt1 hR) (modelBallVolumeReal_pos hN_gt1 hr)]
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)); set e := tangentEquivEuclidean (I := I) p
  let A_v : sphere (0 : F) 1 → ℝ → ℝ := fun v x ↦
    if ENNReal.ofReal x < cutTime I M p (e v.1)
    then Real.exp (-h (riemannianExp I M p (x • e v.1))) * radialAreaDensity I M p (e v.1) x else 0
  let s_pow : ℝ → ℝ := fun x ↦ (modelSine K x) ^ (N - 1)
  have hrad_r : modelBallRadius K r = r := modelBallRadius_of_nonpos hK hr.le
  have hrad_R : modelBallRadius K R = R := modelBallRadius_of_nonpos hK hR.le
  have hA_eq : ∀ (ρ : ℝ) (_ : 0 < ρ) (v : sphere (0 : F) 1),
      ∫⁻ x in Ioo (0 : ℝ) ρ, (if ENNReal.ofReal x < cutTime I M p (e v.1) then ENNReal.ofReal
          (Real.exp (-h (riemannianExp I M p (x • e v.1))) * radialAreaDensity I M p (e v.1) x)
        else 0) ∂volume = ENNReal.ofReal (∫ x in (0 : ℝ)..ρ, A_v v x) := fun ρ hρ v ↦ by
    rw [intervalIntegral.integral_of_le hρ.le, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_weightedCutRadialAreaDensity hh.continuous p v hρ.le)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        dsimp only [A_v]; split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (radialAreaDensity_nonneg p (e v.1) hx.1.le)
        · exact le_rfl),
      ← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x ↦ ?_
    change (Ioo 0 ρ).indicator (fun x ↦ if ENNReal.ofReal x < cutTime I M p (e v.1) then
        ENNReal.ofReal
          (Real.exp (-h (riemannianExp I M p (x • e v.1))) * radialAreaDensity I M p (e v.1) x)
        else 0) x = (Ioo 0 ρ).indicator (fun x ↦ ENNReal.ofReal (A_v v x)) x
    by_cases hx : x ∈ Ioo 0 ρ
    · simp only [indicator_of_mem hx, A_v]; split_ifs <;> simp
    · simp only [indicator_of_notMem hx]
  have hS_nn : ∀ ρ : ℝ, 0 < ρ → 0 ≤ ∫ x in (0 : ℝ)..ρ, s_pow x := fun ρ hρ ↦
    intervalIntegral.integral_nonneg hρ.le fun x hx ↦ Real.rpow_nonneg
      (modelSine_nonneg_of_le_modelBallRadius hx.1
        (by rw [modelBallRadius_of_nonpos hK hρ.le]; exact hx.2)) _
  have hA_nn : ∀ (ρ : ℝ) (_ : 0 < ρ) (v : sphere (0 : F) 1), 0 ≤ ∫ x in (0 : ℝ)..ρ, A_v v x :=
    fun ρ hρ v ↦ intervalIntegral.integral_nonneg hρ.le fun x hx ↦ by
      dsimp only [A_v]; split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (radialAreaDensity_nonneg p (e v.1) hx.1)
      · exact le_rfl
  have henn : weightedVolumeMeasure I M h (Metric.ball p R) *
      ENNReal.ofReal (∫ x in (0 : ℝ)..r, s_pow x) ≤
      weightedVolumeMeasure I M h (Metric.ball p r) *
      ENNReal.ofReal (∫ y in (0 : ℝ)..R, s_pow y) := by
    rw [weightedVolumeMeasure_ball_eq_lintegral (I := I) (by omega) hh.continuous.measurable p R,
      weightedVolumeMeasure_ball_eq_lintegral (I := I) (by omega) hh.continuous.measurable p r]
    change (∫⁻ v, ∫⁻ r in Ioo 0 R, (if ENNReal.ofReal r < cutTime I M p (e v.1) then ENNReal.ofReal
          (Real.exp (-h (riemannianExp I M p (r • e v.1))) * radialAreaDensity I M p (e v.1) r)
        else 0) ∂volume ∂volume.toSphere) * _ ≤
      (∫⁻ v, ∫⁻ x in Ioo 0 r, (if ENNReal.ofReal x < cutTime I M p (e v.1) then ENNReal.ofReal
          (Real.exp (-h (riemannianExp I M p (x • e v.1))) * radialAreaDensity I M p (e v.1) x)
        else 0) ∂volume ∂volume.toSphere) * _
    simp_rw [hA_eq R hR, hA_eq r hr, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v ↦ ?_
    rw [← ENNReal.ofReal_mul (hA_nn R hR v), ← ENNReal.ofReal_mul (hA_nn r hr v)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv : ‖e v.1‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    refine integral_mul_le_of_mul_le hr.le hrR
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le |>.mpr
        (integrableOn_weightedCutRadialAreaDensity hh.continuous p v hR.le))
      ((((continuous_modelSine K).rpow_const fun _ ↦
        Or.inr hN1.le).continuousOn).intervalIntegrable_of_Icc hR.le)
      fun x hx y hy ↦ ?_
    have hxy : x ≤ y := hx.2.trans hy.1.le
    dsimp only [A_v, s_pow]; split_ifs with hyc hxc
    · have hxs : 0 < modelSine K x := modelSine_pos hx.1 fun hK' ↦ absurd hK' (not_lt.mpr hK)
      have hys : 0 < modelSine K y :=
        modelSine_pos (hx.1.trans_le hxy) fun hK' ↦ absurd hK' (not_lt.mpr hK)
      exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hys _) (Real.rpow_pos_of_pos hxs _)).mp
        (antitoneOn_weightedRadialAreaDensity_div_modelSine_rpow hdim hh hN hN_eq hκ hRic p hv
          ⟨hx.1, hxc⟩ ⟨hx.1.trans_le hxy, hyc⟩ hxy)
    · exact absurd ((ENNReal.ofReal_le_ofReal hxy).trans_lt hyc) hxc
    · rw [zero_mul]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (radialAreaDensity_nonneg p (e v.1) hx.1.le))
        (Real.rpow_nonneg (modelSine_nonneg_of_le_modelBallRadius (hx.1.le.trans hxy)
          (by rw [hrad_R]; exact hy.2)) _)
    · simp only [zero_mul, le_refl]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (weightedVolumeMeasure_ball_lt_top hh.continuous p r).ne
      ENNReal.ofReal_ne_top) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hS_nn r hr),
    ENNReal.toReal_ofReal (hS_nn R hR)] at hreal
  dsimp only [Measure.real, modelBallVolumeReal, s_pow] at hreal ⊢
  rwa [hrad_r, hrad_R]

/-- **Sharp weighted Bishop–Gromov volume ratio bound**: for `0 < r ≤ R`,
`μ_h(B(p, R)) ≤ (R / r)^N exp(√((N - 1) κ) (R - r)) μ_h(B(p, r))`. -/
theorem weightedVolumeMeasure_ball_ratio_le
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0) (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (weightedVolumeMeasure I M h).real (Metric.ball p R) ≤
      (R / r) ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * (R - r)) *
        (weightedVolumeMeasure I M h).real (Metric.ball p r) := by
  have hdim_real : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hN_gt1 : 1 < N := by linarith
  have hR : 0 < R := hr.trans_le hrR
  have hanti := (div_le_iff₀ (modelBallVolumeReal_pos hN_gt1 hR)).mp
    (weightedVolumeMeasure_ball_div_modelBallVolumeReal_antitoneOn hdim hh hN hN_eq hκ hRic p
      hr hR hrR)
  calc (weightedVolumeMeasure I M h).real (Metric.ball p R)
      ≤ (modelBallVolumeReal N (-κ / (N - 1)) R / modelBallVolumeReal N (-κ / (N - 1)) r) *
          (weightedVolumeMeasure I M h).real (Metric.ball p r) := hanti.trans_eq (by ring)
    _ ≤ ((R / r) ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * (R - r))) *
          (weightedVolumeMeasure I M h).real (Metric.ball p r) :=
        mul_le_mul_of_nonneg_right (modelBallVolumeReal_ratio_le hN_gt1 hκ hr hrR)
          ENNReal.toReal_nonneg

/-- **Exponential weighted Bishop–Gromov doubling inequality**: for `r > 0`,
`μ_h(B(p, 2 r)) ≤ 2^N exp(√((N - 1) κ) r) μ_h(B(p, r))`. -/
theorem weightedVolumeMeasure_ball_doubling_exp
    (hdim : 2 ≤ Module.finrank ℝ E) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h)
    {N κ : ℝ} (hN : (Module.finrank ℝ E : ℝ) ≤ N)
    (hN_eq : (Module.finrank ℝ E : ℝ) = N → ∀ x, mgradient I h x = 0) (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -κ * ‖w‖ ^ 2 ≤ bakryEmeryRicciDim I h (N - (Module.finrank ℝ E : ℝ)) x w w)
    (p : M) {r : ℝ} (hr : 0 < r) :
    (weightedVolumeMeasure I M h).real (Metric.ball p (2 * r)) ≤
      2 ^ N * Real.exp (Real.sqrt ((N - 1) * κ) * r) *
        (weightedVolumeMeasure I M h).real (Metric.ball p r) := by
  have hratio := weightedVolumeMeasure_ball_ratio_le hdim hh hN hN_eq hκ hRic p hr
    (by linarith : r ≤ 2 * r)
  rwa [show (2 * r) / r = 2 by field_simp [hr.ne'], show 2 * r - r = r by ring] at hratio

end WeightedBishopGromovMain

end TauCeti.Manifold
