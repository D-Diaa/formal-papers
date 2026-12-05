/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Smoothing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.Optimization.FirstOrder.BallSmoothing
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Randomized Bandit Gradient Estimators via Ball and Sphere Smoothing

Exact Fréchet derivative and gradient identities for randomized unit-ball smoothing on
`EuclideanSpace ℝ (Fin d)` and product-space smoothing on `Fin h → EuclideanSpace ℝ (Fin d)`,
using the unit-ball divergence theorem
`PaperLib.Optimization.integral_ball_inner_grad_eq_toSphere`:

- `Optimization.spherePiSmooth`: block-hybrid smoothing (unit ball in block `i`, unit sphere
  in remaining blocks).
- `Optimization.hasFDerivAt_ballSmooth_integral`: differentiating `ballSmooth δ f` under the
  integral sign for `C¹` functions.
- `Optimization.hasFDerivAt_ballSmooth` and `Optimization.gradient_ballSmooth_eq`: the
  Flaxman–Kalai–McMahan / Hazan randomized smoothing gradient identity showing that for any
  `C¹` function `f : EuclideanSpace ℝ (Fin d) → ℝ` (`[NeZero d]`, `0 < δ`),
  `∇ (ballSmooth δ f) x = (d / δ) • ∫ v, f (x + δ • v) • v ∂unitSphereMeasure d`.
- `Optimization.hasFDerivAt_multiBallSmooth_coord` and
  `Optimization.gradient_multiBallSmooth_coord_eq`: exact partial Fréchet derivative and partial
  gradient of `multiBallSmooth δ F` along coordinate block `i : Fin h`.
- `Optimization.hasFDerivAt_spherePiSmooth_coord` and
  `Optimization.gradient_spherePiSmooth_coord_eq`: exact partial Fréchet derivative and partial
  gradient identity for the `unitSpherePiMeasure h d` spherical bandit estimator.
- `Optimization.exists_sphereSmooth_gradient_ne_estimator` and
  `Optimization.exists_multiBallSmooth_gradient_ne_spherePi_estimator`: sharpness witnesses on
  `EuclideanSpace ℝ (Fin 1)` demonstrating why unit-ball smoothing in the differentiated block
  is essential for exact gradient unbiasedness.

## Main declarations

- `Optimization.spherePiSmooth`, `Optimization.spherePiSmooth_def`,
  `Optimization.spherePiSmooth_apply`.
- `Optimization.hasFDerivAt_ballSmooth_integral`, `Optimization.hasFDerivAt_ballSmooth`,
  `Optimization.gradient_ballSmooth_eq`.
- `Optimization.hasFDerivAt_multiBallSmooth_coord`,
  `Optimization.gradient_multiBallSmooth_coord_eq`.
- `Optimization.hasFDerivAt_spherePiSmooth_coord`, `Optimization.gradient_spherePiSmooth_coord_eq`.
- `Optimization.exists_sphereSmooth_gradient_ne_estimator`,
  `Optimization.exists_multiBallSmooth_gradient_ne_spherePi_estimator`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped BigOperators

namespace Optimization

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev S (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private abbrev dual (d : ℕ) := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))

section Definitions

/-- Hybrid multi-block smoothing of `F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ` at radius `δ`
and active block `i : Fin h`, using `unitBallMeasure d` in block `i` and `unitSphereMeasure d`
in all remaining blocks `j ≠ i`. -/
def spherePiSmooth {h d : ℕ} (δ : ℝ)
    (F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin h) (u : Fin h → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ v : Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ∫ z₀ : EuclideanSpace ℝ (Fin d), F (fun j ↦ u j + δ •
      Function.update (fun k ↦ (v k : EuclideanSpace ℝ (Fin d))) i z₀ j)
    ∂unitBallMeasure d ∂unitSpherePiMeasure h d

/-- Definitional unfolding of `Optimization.spherePiSmooth`. -/
theorem spherePiSmooth_def {h d : ℕ} (δ : ℝ)
    (F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ) (i : Fin h) :
    spherePiSmooth δ F i = fun u ↦
      ∫ v : Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫ z₀ : EuclideanSpace ℝ (Fin d), F (fun j ↦ u j + δ •
          Function.update (fun k ↦ (v k : EuclideanSpace ℝ (Fin d))) i z₀ j)
        ∂unitBallMeasure d ∂unitSpherePiMeasure h d := rfl

/-- Pointwise evaluation of `Optimization.spherePiSmooth`. -/
@[simp]
theorem spherePiSmooth_apply {h d : ℕ} (δ : ℝ)
    (F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin h) (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    spherePiSmooth δ F i u =
      ∫ v : Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫ z₀ : EuclideanSpace ℝ (Fin d),
          F (fun j ↦ u j + δ •
            Function.update (fun k ↦ (v k : EuclideanSpace ℝ (Fin d))) i z₀ j)
        ∂unitBallMeasure d
      ∂unitSpherePiMeasure h d := rfl

end Definitions

section UnderIntegral

private lemma integrable_unitBall_of_cont {d : ℕ} {E' : Type*} [NormedAddCommGroup E']
    {g : E d → E'} (hg : Continuous g) : Integrable g (unitBallMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E d) 1).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_norm_le_one_unitBallMeasure d] with z hz
  exact hC z (mem_closedBall_zero_iff.mpr hz)

/-- Differentiating `ballSmooth δ f` under the integral sign for any `C¹` function `f`. -/
theorem hasFDerivAt_ballSmooth_integral {d : ℕ} (δ : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (ballSmooth δ f)
      (∫ z, fderiv ℝ f (x₀ + δ • z) ∂unitBallMeasure d) x₀ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (1 + |δ|)).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  rw [ballSmooth_def]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z ↦ f (x + δ • z)) (F' := fun x z ↦ fderiv ℝ f (x + δ • z))
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_unitBall_of_cont (hf.continuous.comp (by fun_prop)))
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).aestronglyMeasurable
    ?_ (integrable_const C) ?_
  · filter_upwards [ae_norm_le_one_unitBallMeasure d] with z hz x hx
    refine hC (x + δ • z) (mem_closedBall_iff_norm.mpr ?_)
    rw [add_sub_right_comm]
    calc ‖(x - x₀) + δ • z‖ ≤ ‖x - x₀‖ + ‖δ • z‖ := norm_add_le _ _
      _ = dist x x₀ + |δ| * ‖z‖ := by rw [dist_eq_norm, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 + |δ| * 1 := by gcongr; exact (mem_ball.mp hx).le
      _ = 1 + |δ| := by ring
  · exact ae_of_all _ fun z x _ ↦ by
      simpa [Function.comp_def] using (hf.differentiable one_ne_zero (x + δ • z)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (δ • z))
end UnderIntegral

section BallSmoothGradient

private abbrev sphereVolume (d : ℕ) : Measure (S d) := (volume : Measure (E d)).toSphere

private lemma real_volume_ball_pos (d : ℕ) :
    0 < (volume : Measure (E d)).real (Metric.ball 0 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))
    measure_ball_lt_top.ne

private lemma integrable_sphere_smul_toDual {d : ℕ} {φ : S d → ℝ} (hφ : Continuous φ) :
    Integrable (fun v : S d ↦ φ v • dual d (v : E d)) (unitSphereMeasure d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound
    (hφ.smul ((dual d).continuous.comp continuous_subtype_val)).aestronglyMeasurable C
    (ae_of_all _ fun v ↦ ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere v, mul_one]
  exact hC v (mem_univ v)

private lemma norm_integral_sphere_smul_toDual_le {d : ℕ} [NeZero d]
    {φ : S d → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) :
    ‖∫ v : S d, φ v • dual d (v : E d) ∂unitSphereMeasure d‖ ≤ C := by
  calc ‖∫ v, _ ∂unitSphereMeasure d‖
      ≤ ∫ v : S d, ‖φ v • dual d (v : E d)‖ ∂unitSphereMeasure d :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : S d, C ∂unitSphereMeasure d := by
        refine integral_mono_ae (integrable_sphere_smul_toDual hφ).norm (integrable_const C)
          (ae_of_all _ fun v ↦ ?_)
        dsimp only
        rw [norm_smul, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere v, mul_one,
          Real.norm_eq_abs]
        exact hC v
    _ = C := by rw [integral_const, probReal_univ, one_smul]

private lemma gradient_of_hasFDerivAt_sphere {α : Type*} [MeasurableSpace α] {d : ℕ}
    {Φ : E d → ℝ} {u₀ : E d} {c : ℝ} {μ : Measure α}
    {f : α → ℝ} {v : α → S d}
    (hint : Integrable (fun a ↦ f a • (v a : E d)) μ)
    (hfderiv : HasFDerivAt Φ (c • ∫ a, f a • dual d (v a : E d) ∂μ) u₀) :
    gradient Φ u₀ = c • ∫ a, f a • (v a : E d) ∂μ := by
  have hcomm : ∫ a, dual d (f a • (v a : E d)) ∂μ = dual d (∫ a, f a • (v a : E d) ∂μ) :=
    (dual d).toContinuousLinearMap.integral_comp_comm hint
  simp only [map_smul] at hcomm
  rw [hcomm, ← map_smul] at hfderiv
  rw [gradient, hfderiv.fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- **Flaxman–Kalai–McMahan / Hazan Randomized Smoothing Fréchet Derivative Theorem**:
For `d ≠ 0`, `0 < δ`, and `f : EuclideanSpace ℝ (Fin d) → ℝ` with `ContDiff ℝ 1 f`,
`ballSmooth δ f` is Fréchet differentiable at every `x` with derivative
`(d / δ) • ∫ v, f (x + δ • v) • toDual ℝ _ v ∂unitSphereMeasure d`. -/
theorem hasFDerivAt_ballSmooth {d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (ballSmooth δ f)
      ((d / δ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f (x + δ • (v : EuclideanSpace ℝ (Fin d))) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
            (v : EuclideanSpace ℝ (Fin d)) ∂unitSphereMeasure d)
      x := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos d)).symm⟩
  have hbase := hasFDerivAt_ballSmooth_integral δ hf x
  have hL :
      ((m + 1 : ℕ) / δ) • ∫ v : S (m + 1),
        f (x + δ • (v : E (m + 1))) • dual (m + 1) (v : E (m + 1)) ∂unitSphereMeasure (m + 1) =
        ∫ z, fderiv ℝ f (x + δ • z) ∂unitBallMeasure (m + 1) := by
    ext w
    let g : E (m + 1) → ℝ := fun z ↦ f (x + δ • z)
    have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.add (contDiff_id.const_smul δ))
    have hg_grad : ∀ z : E (m + 1), HasFDerivAt g (innerSL ℝ (gradient g z)) z := fun z ↦
      (hg.differentiable one_ne_zero z).hasGradientAt.hasFDerivAt
    have hgrad_cont : Continuous (gradient g) := by
      have heq : gradient g = fun z ↦ (dual (m + 1)).symm (fderiv ℝ g z) := rfl
      rw [heq]
      exact (dual (m + 1)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
    have hg_fderiv : ∀ z, inner ℝ (gradient g z) w = δ * fderiv ℝ f (x + δ • z) w := fun z ↦ by
      have h1 := (hf.differentiable one_ne_zero (x + δ • z)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : E (m + 1) ↦ x + δ • y)
          (δ • ContinuousLinearMap.id ℝ (E (m + 1))) z := by
        simpa using ((hasFDerivAt_id z).const_smul δ).const_add x
      have hcomp : fderiv ℝ g z = fderiv ℝ (f ∘ fun y ↦ x + δ • y) z := rfl
      rw [← innerSL_apply_apply ℝ (gradient g z) w, ← (hg_grad z).fderiv, hcomp,
        (h1.comp z h2).fderiv]
      simp [smul_eq_mul]
    have hint_fderiv : Integrable (fun z : E (m + 1) ↦ fderiv ℝ f (x + δ • z))
        (unitBallMeasure (m + 1)) :=
      integrable_unitBall_of_cont ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop))
    have hlhs1 :
        (∫ z : E (m + 1), fderiv ℝ f (x + δ • z) ∂unitBallMeasure (m + 1)) w =
          ∫ z : E (m + 1), fderiv ℝ f (x + δ • z) w ∂unitBallMeasure (m + 1) :=
      ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hint_fderiv).symm
    let V : ℝ := (volume : Measure (E (m + 1))).real (Metric.ball 0 1)
    have hV : 0 < V := real_volume_ball_pos (m + 1)
    have hlhs2 :
        (∫ z : E (m + 1), fderiv ℝ f (x + δ • z) w ∂unitBallMeasure (m + 1)) =
          (δ * V)⁻¹ * ∫ z in Metric.ball (0 : E (m + 1)) 1, inner ℝ (gradient g z) w := by
      rw [unitBallMeasure_eq_uniformBallMeasure,
        TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond,
        integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
      have hcongr :
          (∫ z in Metric.ball (0 : E (m + 1)) 1, inner ℝ (gradient g z) w) =
            δ * ∫ z in Metric.ball (0 : E (m + 1)) 1, fderiv ℝ f (x + δ • z) w := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ hg_fderiv z
      rw [hcongr]; dsimp only [V]; field_simp [hδ.ne', hV.ne']
    have hint_dual := integrable_sphere_smul_toDual
      (hf.continuous.comp ((continuous_subtype_val.const_smul δ).const_add x))
    have hrhs1 :
        (((m + 1 : ℕ) / δ) • ∫ v : S (m + 1),
            f (x + δ • (v : E (m + 1))) • dual (m + 1) (v : E (m + 1))
            ∂unitSphereMeasure (m + 1)) w =
          ((m + 1 : ℕ) / δ) * ∫ v : S (m + 1),
            f (x + δ • (v : E (m + 1))) * inner ℝ (v : E (m + 1)) w
            ∂unitSphereMeasure (m + 1) := by
      have hcomm_w :
          (∫ v : S (m + 1), f (x + δ • (v : E (m + 1))) * inner ℝ (v : E (m + 1)) w
              ∂unitSphereMeasure (m + 1)) =
            (∫ v : S (m + 1), f (x + δ • (v : E (m + 1))) •
              dual (m + 1) (v : E (m + 1)) ∂unitSphereMeasure (m + 1)) w :=
        (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hint_dual
      rw [smul_apply, smul_eq_mul, ← hcomm_w]
    have hrhs2 :
        ((m + 1 : ℕ) / δ) * ∫ v : S (m + 1),
            f (x + δ • (v : E (m + 1))) * inner ℝ (v : E (m + 1)) w
          ∂unitSphereMeasure (m + 1) =
          (δ * V)⁻¹ * ∫ v : S (m + 1),
            inner ℝ (v : E (m + 1)) w * g (v : E (m + 1)) ∂sphereVolume (m + 1) := by
      rw [unitSphereMeasure_eq_uniformSphereMeasure, TauCeti.Probability.uniformSphereMeasure_def,
        integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
        Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, smul_eq_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcongr_s :
          (∫ v : S (m + 1), f (x + δ • (v : E (m + 1))) * inner ℝ (v : E (m + 1)) w
              ∂sphereVolume (m + 1)) =
            ∫ v : S (m + 1), inner ℝ (v : E (m + 1)) w * g (v : E (m + 1))
              ∂sphereVolume (m + 1) :=
        integral_congr_ae (ae_of_all _ fun v ↦ mul_comm _ _)
      rw [hcongr_s]
      dsimp only [g, V]; field_simp [hδ.ne', hV.ne', hm1]
    have hdiv := PaperLib.Optimization.integral_ball_inner_grad_eq_toSphere hg_grad hgrad_cont w
    rw [hrhs1, hrhs2, ← hdiv, ← hlhs2, ← hlhs1]
  rw [hL]; exact hbase

/-- **Flaxman–Kalai–McMahan / Hazan Randomized Smoothing Gradient Theorem**:
For `d ≠ 0`, `0 < δ`, and `f : EuclideanSpace ℝ (Fin d) → ℝ` with `ContDiff ℝ 1 f`, the Euclidean
gradient of `ballSmooth δ f` at `x` is
`(d / δ) • ∫ v, f (x + δ • v) • v ∂unitSphereMeasure d`. -/
theorem gradient_ballSmooth_eq {d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (ballSmooth δ f) x =
      (d / δ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f (x + δ • (v : EuclideanSpace ℝ (Fin d))) •
          (v : EuclideanSpace ℝ (Fin d)) ∂unitSphereMeasure d := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall x |δ|).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hint : Integrable (fun v : S d ↦ f (x + δ • (v : E d)) • (v : E d))
      (unitSphereMeasure d) := by
    refine Integrable.of_bound
      ((hf.continuous.comp ((continuous_subtype_val.const_smul δ).const_add x)).smul
        continuous_subtype_val).aestronglyMeasurable C (ae_of_all _ fun v ↦ ?_)
    have hv : ‖(v : E d)‖ = 1 := norm_eq_of_mem_sphere v
    rw [norm_smul, hv, mul_one]
    exact hC _ (by rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_eq_abs])
  exact gradient_of_hasFDerivAt_sphere hint (hasFDerivAt_ballSmooth hδ hf x)

end BallSmoothGradient

section MultiBlockGradient

private abbrev sliceEval {m d : ℕ} (δ : ℝ) (F : (Fin (m + 1) → E d) → ℝ)
    (u : Fin (m + 1) → E d) (i : Fin (m + 1)) (w' : Fin m → E d) (y : E d) : ℝ :=
  F (Fin.insertNth i y fun k ↦ u (i.succAbove k) + δ • w' k)

private lemma continuous_sliceEval_uncurry {m d : ℕ} (δ : ℝ)
    {F : (Fin (m + 1) → E d) → ℝ} (hF : Continuous F)
    (u : Fin (m + 1) → E d) (i : Fin (m + 1)) :
    Continuous (fun p : (Fin m → E d) × E d ↦ sliceEval δ F u i p.1 p.2) := by
  refine hF.comp (continuous_pi_iff.mpr fun j ↦ ?_)
  by_cases hij : j = i
  · rcases hij.symm with rfl; simpa using continuous_snd
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp only [Fin.insertNth_apply_succAbove]
    have hpk : Continuous (fun p : (Fin m → E d) × E d ↦ p.1 k) :=
      (continuous_apply k).comp continuous_fst
    exact (hpk.const_smul δ).const_add (u (i.succAbove k))

private lemma contDiff_sliceEval {m d : ℕ} (δ : ℝ)
    {F : (Fin (m + 1) → E d) → ℝ} (hF : ContDiff ℝ 1 F)
    (u : Fin (m + 1) → E d) (i : Fin (m + 1)) (w' : Fin m → E d) :
    ContDiff ℝ 1 (sliceEval δ F u i w') := by
  refine hF.comp (contDiff_pi.mpr fun j ↦ ?_)
  by_cases hij : j = i
  · rcases hij.symm with rfl; simp only [Fin.insertNth_apply_same]; exact contDiff_id
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp only [Fin.insertNth_apply_succAbove]; exact contDiff_const

private lemma integral_unitBallPi_insertNth {m d : ℕ} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (i : Fin (m + 1))
    {Φ : (Fin (m + 1) → E d) → E'} (hΦ : Continuous Φ) :
    ∫ z : Fin (m + 1) → E d, Φ z ∂unitBallPiMeasure (m + 1) d =
      ∫ z' : Fin m → E d, ∫ z₀ : E d, Φ (Fin.insertNth i z₀ z')
        ∂unitBallMeasure d ∂unitBallPiMeasure m d := by
  let ePi := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E d) i).symm
  let mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ unitBallMeasure d) i).symm
  rw [unitBallPiMeasure_def, unitBallPiMeasure_def, ← mp.integral_comp']
  have hcont : Continuous (fun p : E d × (Fin m → E d) ↦ Φ (ePi p)) := by
    refine hΦ.comp (continuous_pi_iff.mpr fun j ↦ ?_)
    simp only [ePi, MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hij : j = i
    · rcases hij.symm with rfl; simpa using continuous_fst
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      have hpk : Continuous (fun p : E d × (Fin m → E d) ↦ p.2 k) :=
        (continuous_apply k).comp continuous_snd
      simpa using hpk
  obtain ⟨C, hC⟩ := ((isCompact_closedBall 0 1).prod
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hint : Integrable (fun p ↦ Φ (ePi p))
      ((unitBallMeasure d).prod (Measure.pi fun _ : Fin m ↦ unitBallMeasure d)) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    have hfst : ∀ᵐ p : E d × (Fin m → E d) ∂((unitBallMeasure d).prod
        (Measure.pi fun _ : Fin m ↦ unitBallMeasure d)), ‖p.1‖ ≤ 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_norm_le_one_unitBallMeasure d)
    have hsnd : ∀ᵐ p : E d × (Fin m → E d) ∂((unitBallMeasure d).prod
        (Measure.pi fun _ : Fin m ↦ unitBallMeasure d)), ∀ k, ‖p.2 k‖ ≤ 1 := by
      rw [← unitBallPiMeasure_def]
      exact Measure.quasiMeasurePreserving_snd.ae (ae_norm_coord_le_one_unitBallPiMeasure m d)
    filter_upwards [hfst, hsnd] with p hp1 hp2
    exact hC p ⟨mem_closedBall_zero_iff.mpr hp1, fun k _ ↦ mem_closedBall_zero_iff.mpr (hp2 k)⟩
  rw [integral_prod_symm _ hint]; rfl

private lemma integral_unitSpherePi_insertNth {m d : ℕ} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (i : Fin (m + 1))
    {Ψ : (Fin (m + 1) → S d) → E'} (hΨ : Continuous Ψ) :
    ∫ v : Fin (m + 1) → S d, Ψ v ∂unitSpherePiMeasure (m + 1) d =
      ∫ v' : Fin m → S d, ∫ v₀ : S d, Ψ (Fin.insertNth i v₀ v')
        ∂unitSphereMeasure d ∂unitSpherePiMeasure m d := by
  let ePi := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ S d) i).symm
  let mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ unitSphereMeasure d) i).symm
  rw [unitSpherePiMeasure_def, unitSpherePiMeasure_def, ← mp.integral_comp']
  have hcont : Continuous (fun p : S d × (Fin m → S d) ↦ Ψ (ePi p)) := by
    refine hΨ.comp (continuous_pi_iff.mpr fun j ↦ ?_)
    simp only [ePi, MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hij : j = i
    · rcases hij.symm with rfl; simpa using continuous_fst
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      have hpk : Continuous (fun p : S d × (Fin m → S d) ↦ p.2 k) :=
        (continuous_apply k).comp continuous_snd
      simpa using hpk
  obtain ⟨C, hC⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    hcont.continuousOn
  have hint : Integrable (fun p ↦ Ψ (ePi p))
      ((unitSphereMeasure d).prod (Measure.pi fun _ : Fin m ↦ unitSphereMeasure d)) :=
    Integrable.of_bound hcont.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hC p ⟨mem_univ p.1, mem_univ p.2⟩)
  rw [integral_prod_symm _ hint]; rfl

private lemma hasFDerivAt_piCoordSmooth {α : Type*} [MeasurableSpace α] {m d : ℕ} [NeZero d]
    {δ : ℝ} (hδ : 0 < δ) {F : (Fin (m + 1) → E d) → ℝ} (hF : ContDiff ℝ 1 F)
    (u : Fin (m + 1) → E d) (i : Fin (m + 1))
    (μ : Measure α) [IsProbabilityMeasure μ]
    (w : α → Fin m → E d) (hw_meas : Measurable w)
    (hw_bound : ∀ᵐ a ∂μ, ∀ k : Fin m, ‖w a k‖ ≤ 1) (u₀ : E d) :
    HasFDerivAt
      (fun ui ↦ ∫ a : α, ballSmooth δ (sliceEval δ F u i (w a)) ui ∂μ)
      ((d / δ) • ∫ a : α, ∫ v : S d,
        sliceEval δ F u i (w a) (u₀ + δ • (v : E d)) • dual d (v : E d)
        ∂unitSphereMeasure d ∂μ) u₀ := by
  have hcont_se := continuous_sliceEval_uncurry δ hF.continuous u i
  have hK : IsCompact (Set.pi Set.univ fun j : Fin (m + 1) ↦
      if j = i then Metric.closedBall u₀ (1 + |δ|) else Metric.closedBall (u j) (1 + |δ|)) :=
    isCompact_univ_pi fun j ↦ by split_ifs <;> exact isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hmem_box : ∀ (ui : E d) (w' : Fin m → E d) (z : E d),
      ui ∈ Metric.ball u₀ 1 → (∀ k, ‖w' k‖ ≤ 1) → ‖z‖ ≤ 1 →
      (Fin.insertNth i (ui + δ • z) fun k ↦ u (i.succAbove k) + δ • w' k) ∈
        Set.pi Set.univ fun j ↦
          if j = i then Metric.closedBall u₀ (1 + |δ|) else Metric.closedBall (u j) (1 + |δ|) := by
    intro ui w' z hui hw' hz j _
    by_cases hij : j = i
    · rcases hij.symm with rfl
      simp only [Fin.insertNth_apply_same, ↓reduceIte, mem_closedBall_iff_norm, add_sub_right_comm]
      calc ‖(ui - u₀) + δ • z‖ ≤ ‖ui - u₀‖ + ‖δ • z‖ := norm_add_le _ _
        _ = dist ui u₀ + |δ| * ‖z‖ := by rw [dist_eq_norm, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 + |δ| * 1 := by gcongr; exact (mem_ball.mp hui).le
        _ = 1 + |δ| := by ring
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp only [Fin.insertNth_apply_succAbove, Fin.succAbove_ne i k, ↓reduceIte,
        mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |δ| * ‖w' k‖ ≤ |δ| * 1 := by gcongr; exact hw' k
        _ ≤ 1 + |δ| := by linarith
  have hint_prod_ball : ∀ ui ∈ Metric.ball u₀ 1, Integrable
      (fun p : α × E d ↦ sliceEval δ F u i (w p.1) (ui + δ • p.2))
      (μ.prod (unitBallMeasure d)) := by
    intro ui hui
    refine Integrable.of_bound
      (hcont_se.measurable.comp ((hw_meas.comp measurable_fst).prodMk
        ((measurable_snd.const_smul δ).const_add ui))).aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw_bound,
      Measure.quasiMeasurePreserving_snd.ae (ae_norm_le_one_unitBallMeasure d)] with p hp1 hp2
    exact hC _ (hmem_box ui (w p.1) p.2 hui hp1 hp2)
  have hint_prod_sph : Integrable
      (fun p : α × S d ↦
        (d / δ) • (sliceEval δ F u i (w p.1) (u₀ + δ • (p.2 : E d)) • dual d (p.2 : E d)))
      (μ.prod (unitSphereMeasure d)) := by
    have hm : Measurable (fun p : α × S d ↦
        (d / δ) • (sliceEval δ F u i (w p.1) (u₀ + δ • (p.2 : E d)) • dual d (p.2 : E d))) :=
      ((hcont_se.measurable.comp ((hw_meas.comp measurable_fst).prodMk
        (((measurable_subtype_coe.comp measurable_snd).const_smul δ).const_add u₀))).smul
        ((dual d).continuous.measurable.comp
          (measurable_subtype_coe.comp measurable_snd))).const_smul (d / δ)
    refine Integrable.of_bound hm.aestronglyMeasurable ((d / δ) * C) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw_bound] with p hp1
    have hv : ‖(p.2 : E d)‖ = 1 := norm_eq_of_mem_sphere p.2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      LinearIsometryEquiv.norm_map, hv, mul_one]
    exact mul_le_mul_of_nonneg_left (hC _ (hmem_box u₀ (w p.1) (p.2 : E d)
      (Metric.mem_ball_self zero_lt_one) hp1 hv.le)) (by positivity)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun ui a ↦ ballSmooth δ (sliceEval δ F u i (w a)) ui)
    (F' := fun ui a ↦ (d / δ) • ∫ v : S d,
      sliceEval δ F u i (w a) (ui + δ • (v : E d)) • dual d (v : E d) ∂unitSphereMeasure d)
    (bound := fun _ ↦ (d / δ) * C) (Metric.ball_mem_nhds u₀ zero_lt_one)
    (Eventually.mono (Metric.ball_mem_nhds u₀ zero_lt_one) fun ui hui ↦ by
      simpa only [ballSmooth_apply] using
        (hint_prod_ball ui hui).aestronglyMeasurable.integral_prod_right')
    (by
      simpa only [ballSmooth_apply] using
        (hint_prod_ball u₀ (Metric.mem_ball_self zero_lt_one)).integral_prod_left)
    (by
      have heq :
          (fun a ↦ (d / δ) • ∫ v : S d,
            sliceEval δ F u i (w a) (u₀ + δ • (v : E d)) • dual d (v : E d)
            ∂unitSphereMeasure d) =
          fun a ↦ ∫ v : S d,
            (d / δ) • (sliceEval δ F u i (w a) (u₀ + δ • (v : E d)) • dual d (v : E d))
            ∂unitSphereMeasure d := funext fun a ↦ (integral_smul _ _).symm
      rw [heq]; exact hint_prod_sph.aestronglyMeasurable.integral_prod_right')
    ?_ (integrable_const _)
    (ae_of_all _ fun a ui _ ↦ hasFDerivAt_ballSmooth hδ (contDiff_sliceEval δ hF u i (w a)) ui)
  · simpa only [integral_smul] using hderiv
  · filter_upwards [hw_bound] with a ha ui hui
    have hmap : Continuous (fun v : S d ↦ (w a, ui + δ • (v : E d))) :=
      continuous_const.prodMk ((continuous_subtype_val.const_smul δ).const_add ui)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_sphere_smul_toDual_le (hcont_se.comp hmap)
      fun v ↦ hC _ (hmem_box ui (w a) (v : E d) hui ha
        (norm_eq_of_mem_sphere v).le)) (by positivity)

private lemma integral_toDual_prod {α : Type*} [MeasurableSpace α] {d : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] {G : α → S d → E d}
    (hG : Integrable (Function.uncurry G) (μ.prod (unitSphereMeasure d))) :
    dual d (∫ a, ∫ v, G a v ∂unitSphereMeasure d ∂μ) =
      ∫ a, ∫ v, dual d (G a v) ∂unitSphereMeasure d ∂μ := by
  have hcomm_out :
      (∫ a, dual d (∫ v, G a v ∂unitSphereMeasure d) ∂μ) =
        dual d (∫ a, ∫ v, G a v ∂unitSphereMeasure d ∂μ) :=
    (dual d).toContinuousLinearMap.integral_comp_comm hG.integral_prod_left
  rw [← hcomm_out]
  refine integral_congr_ae (hG.prod_right_ae.mono fun a ha ↦ ?_)
  exact ((dual d).toContinuousLinearMap.integral_comp_comm ha).symm

/-- Exact partial Fréchet derivative of `multiBallSmooth δ F` along coordinate block `i : Fin h`. -/
theorem hasFDerivAt_multiBallSmooth_coord {h d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : ContDiff ℝ 1 F)
    (u : Fin h → EuclideanSpace ℝ (Fin d)) (i : Fin h) :
    HasFDerivAt (fun ui ↦ multiBallSmooth δ F (Function.update u i ui))
      ((d / δ) •
        ∫ z : Fin h → EuclideanSpace ℝ (Fin d),
          ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            F (fun j ↦ u j +
              δ • Function.update z i (v : EuclideanSpace ℝ (Fin d)) j) •
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
                (v : EuclideanSpace ℝ (Fin d))
          ∂unitSphereMeasure d
        ∂unitBallPiMeasure h d)
      (u i) := by
  rcases h with _ | m
  · exact Fin.elim0 i
  · have hFc : Continuous F := hF.continuous
    have hcoord_e : ∀ (j : Fin (m + 1)),
        Continuous (fun z : Fin (m + 1) → E d ↦ z j) := fun j ↦ continuous_apply j
    have hfun_eq :
        (fun ui ↦ multiBallSmooth δ F (Function.update u i ui)) =
          fun ui ↦ ∫ z' : Fin m → E d,
            ballSmooth δ (sliceEval δ F u i z') ui ∂unitBallPiMeasure m d := by
      ext ui; rw [multiBallSmooth_apply]
      have hcont : Continuous (fun z : Fin (m + 1) → E d ↦ F (Function.update u i ui + δ • z)) :=
        hFc.comp (continuous_pi_iff.mpr fun j ↦
          ((hcoord_e j).const_smul δ).const_add (Function.update u i ui j))
      rw [integral_unitBallPi_insertNth i hcont]
      refine integral_congr_ae (ae_of_all _ fun z' ↦ ?_)
      simp_rw [ballSmooth_apply]
      refine integral_congr_ae (ae_of_all _ fun z₀ ↦ congrArg F (funext fun j ↦ ?_))
      by_cases hij : j = i
      · rcases hij.symm with rfl; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp
    have hbase := hasFDerivAt_piCoordSmooth hδ hF u i (unitBallPiMeasure m d)
      id measurable_id (ae_norm_coord_le_one_unitBallPiMeasure m d) (u i)
    dsimp only [id_eq] at hbase; rw [← hfun_eq] at hbase
    have hcont_inner : Continuous (fun p : (Fin (m + 1) → E d) × S d ↦
        F (fun j ↦ u j + δ • Function.update p.1 i (p.2 : E d) j) • dual d (p.2 : E d)) := by
      refine Continuous.smul (M := ℝ) ?_
        ((dual d).continuous.comp (continuous_subtype_val.comp continuous_snd))
      refine hFc.comp (continuous_pi_iff.mpr fun j ↦ ?_)
      by_cases hij : j = i
      · rcases hij.symm with rfl
        have hsnd : Continuous (fun p : (Fin (m + 1) → E d) × S d ↦ (p.2 : E d)) :=
          continuous_subtype_val.comp continuous_snd
        simpa using (hsnd.const_smul δ).const_add (u i)
      · simp only [Function.update_of_ne hij]
        exact (((hcoord_e j).comp continuous_fst).const_smul δ).const_add (u j)
    have hcont_outer : Continuous (fun z : Fin (m + 1) → E d ↦
        ∫ v : S d, F (fun j ↦ u j + δ • Function.update z i (v : E d) j) •
          dual d (v : E d) ∂unitSphereMeasure d) := by
      rw [continuous_iff_continuousAt]; intro z₀
      obtain ⟨Cz, hCz⟩ :=
        ((isCompact_closedBall z₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
          hcont_inner.continuousOn
      refine continuousAt_of_dominated (bound := fun _ ↦ Cz)
        (Eventually.of_forall fun z ↦
          (hcont_inner.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Eventually.mono (Metric.closedBall_mem_nhds z₀ zero_lt_one) fun z hz ↦
          ae_of_all _ fun v ↦ hCz (z, v) ⟨hz, mem_univ v⟩)
        (integrable_const Cz) (ae_of_all _ fun v ↦
          (hcont_inner.comp (continuous_id.prodMk continuous_const)).continuousAt)
    have hderiv_eq :
        ((d / δ) • ∫ z : Fin (m + 1) → E d, ∫ v : S d,
            F (fun j ↦ u j + δ • Function.update z i (v : E d) j) • dual d (v : E d)
          ∂unitSphereMeasure d ∂unitBallPiMeasure (m + 1) d) =
        ((d / δ) • ∫ z' : Fin m → E d, ∫ v : S d,
            sliceEval δ F u i z' (u i + δ • (v : E d)) • dual d (v : E d)
          ∂unitSphereMeasure d ∂unitBallPiMeasure m d) := by
      congr 1
      rw [integral_unitBallPi_insertNth i hcont_outer]
      refine integral_congr_ae (ae_of_all _ fun z' ↦ ?_)
      have hconst_z0 : ∀ z₀ : E d,
          (∫ v : S d, F (fun j ↦ u j + δ • Function.update
              (Fin.insertNth i z₀ z' : Fin (m + 1) → E d) i (v : E d) j) •
              dual d (v : E d) ∂unitSphereMeasure d) =
          ∫ v : S d, sliceEval δ F u i z' (u i + δ • (v : E d)) •
              dual d (v : E d) ∂unitSphereMeasure d := by
        intro z₀
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        refine congrArg (· • _) (congrArg F (funext fun j ↦ ?_))
        by_cases hij : j = i
        · rcases hij.symm with rfl; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp
      simp_rw [hconst_z0, integral_const, probReal_univ, one_smul]
    rw [hderiv_eq]; exact hbase

/-- Exact partial gradient of `multiBallSmooth δ F` along coordinate block `i : Fin h`. -/
theorem gradient_multiBallSmooth_coord_eq {h d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : ContDiff ℝ 1 F)
    (u : Fin h → EuclideanSpace ℝ (Fin d)) (i : Fin h) :
    gradient (fun ui ↦ multiBallSmooth δ F (Function.update u i ui)) (u i) =
      (d / δ) •
        ∫ z : Fin h → EuclideanSpace ℝ (Fin d),
          ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            F (fun j ↦ u j +
              δ • Function.update z i (v : EuclideanSpace ℝ (Fin d)) j) •
              (v : EuclideanSpace ℝ (Fin d))
          ∂unitSphereMeasure d
        ∂unitBallPiMeasure h d := by
  have hfderiv := hasFDerivAt_multiBallSmooth_coord hδ hF u i
  have hFc : Continuous F := hF.continuous
  have hcoord_e : ∀ j : Fin h, Continuous (fun z : Fin h → E d ↦ z j) :=
    fun j ↦ continuous_apply j
  let G : (Fin h → E d) → S d → E d :=
    fun z v ↦ F (fun j ↦ u j + δ • Function.update z i (v : E d) j) • (v : E d)
  have hcont_G : Continuous (Function.uncurry G) := by
    refine Continuous.smul (M := ℝ) ?_ (continuous_subtype_val.comp continuous_snd)
    refine hFc.comp (continuous_pi_iff.mpr fun j ↦ ?_)
    by_cases hj : j = i
    · rcases hj.symm with rfl
      have hsnd : Continuous (fun p : (Fin h → E d) × S d ↦ (p.2 : E d)) :=
        continuous_subtype_val.comp continuous_snd
      simpa using (hsnd.const_smul δ).const_add (u i)
    · simp only [Function.update_of_ne hj]
      exact (((hcoord_e j).comp continuous_fst).const_smul δ).const_add (u j)
  obtain ⟨C, hC⟩ :=
    ((isCompact_univ_pi fun _ : Fin h ↦ isCompact_closedBall 0 1).prod
      isCompact_univ).exists_bound_of_continuousOn hcont_G.continuousOn
  have hG : Integrable (Function.uncurry G)
      ((unitBallPiMeasure h d).prod (unitSphereMeasure d)) := by
    refine Integrable.of_bound hcont_G.aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_norm_coord_le_one_unitBallPiMeasure h d)] with q hq
    exact hC q ⟨fun k _ ↦ mem_closedBall_zero_iff.mpr (hq k), mem_univ q.2⟩
  have hdual :
      ((d / δ) • ∫ z : Fin h → E d, ∫ v : S d,
          F (fun j ↦ u j + δ • Function.update z i (v : E d) j) • dual d (v : E d)
          ∂unitSphereMeasure d ∂unitBallPiMeasure h d) =
      dual d ((d / δ) • ∫ z : Fin h → E d, ∫ v : S d, G z v
        ∂unitSphereMeasure d ∂unitBallPiMeasure h d) := by
    rw [map_smul, integral_toDual_prod (unitBallPiMeasure h d) hG]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ integral_congr_ae (ae_of_all _ fun v ↦ ?_))
    simp [G]
  rw [hdual] at hfderiv
  rw [gradient, hfderiv.fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- Exact partial Fréchet derivative of `spherePiSmooth δ F i` along block `i : Fin h`. -/
theorem hasFDerivAt_spherePiSmooth_coord {h d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : ContDiff ℝ 1 F)
    (u : Fin h → EuclideanSpace ℝ (Fin d)) (i : Fin h) :
    HasFDerivAt (fun ui ↦ spherePiSmooth δ F i (Function.update u i ui))
      ((d / δ) •
        ∫ v : Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          F (fun j ↦ u j + δ • (v j : EuclideanSpace ℝ (Fin d))) •
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
              (v i : EuclideanSpace ℝ (Fin d))
        ∂unitSpherePiMeasure h d)
      (u i) := by
  rcases h with _ | m
  · exact Fin.elim0 i
  · have hFc : Continuous F := hF.continuous
    let coeVec : (Fin m → S d) → (Fin m → E d) := fun v' k ↦ (v' k : E d)
    have hcoe_meas : Measurable coeVec := by fun_prop
    have hcoord_s : ∀ j : Fin (m + 1),
        Continuous (fun v : Fin (m + 1) → S d ↦ (v j : E d)) :=
      fun j ↦ continuous_subtype_val.comp (continuous_apply j)
    have hcont_inner : ∀ ui : E d, Continuous
        (fun p : (Fin (m + 1) → S d) × E d ↦
          F (fun j ↦ Function.update u i ui j +
            δ • Function.update (fun k ↦ (p.1 k : E d)) i p.2 j)) := by
      intro ui; refine hFc.comp (continuous_pi_iff.mpr fun j ↦ ?_)
      by_cases hij : j = i
      · rcases hij.symm with rfl
        simp only [Function.update_self]
        have hsnd : Continuous (fun p : (Fin (m + 1) → S d) × E d ↦ p.2) := continuous_snd
        exact (hsnd.const_smul δ).const_add ui
      · simp only [Function.update_of_ne hij]
        exact (((hcoord_s j).comp continuous_fst).const_smul δ).const_add (u j)
    have hcont_outer : ∀ ui : E d, Continuous
        (fun v : Fin (m + 1) → S d ↦
          ∫ z₀ : E d, F (fun j ↦ Function.update u i ui j +
            δ • Function.update (fun k ↦ (v k : E d)) i z₀ j) ∂unitBallMeasure d) := by
      intro ui
      obtain ⟨C, hC⟩ :=
        (isCompact_univ.prod (isCompact_closedBall 0 1)).exists_bound_of_continuousOn
          (hcont_inner ui).continuousOn
      rw [continuous_iff_continuousAt]; intro v₀
      refine continuousAt_of_dominated (bound := fun _ ↦ C)
        (Eventually.of_forall fun v ↦
          ((hcont_inner ui).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ Eventually.mono (ae_norm_le_one_unitBallMeasure d)
          fun z₀ hz₀ ↦ hC (v, z₀) ⟨mem_univ v, mem_closedBall_zero_iff.mpr hz₀⟩)
        (integrable_const C) (ae_of_all _ fun z₀ ↦
          ((hcont_inner ui).comp (continuous_id.prodMk continuous_const)).continuousAt)
    have hfun_eq :
        (fun ui ↦ spherePiSmooth δ F i (Function.update u i ui)) =
          fun ui ↦ ∫ v' : Fin m → S d,
            ballSmooth δ (sliceEval δ F u i (coeVec v')) ui ∂unitSpherePiMeasure m d := by
      ext ui; rw [spherePiSmooth_apply, integral_unitSpherePi_insertNth i (hcont_outer ui)]
      refine integral_congr_ae (ae_of_all _ fun v' ↦ ?_)
      have heq_z : ∀ v₀ : S d,
          (∫ z₀ : E d, F (fun j ↦ Function.update u i ui j +
              δ • Function.update (fun k ↦ ((Fin.insertNth i v₀ v' : Fin (m + 1) → S d) k : E d))
                i z₀ j) ∂unitBallMeasure d) =
          ballSmooth δ (sliceEval δ F u i (coeVec v')) ui := by
        intro v₀; rw [ballSmooth_apply]
        refine integral_congr_ae (ae_of_all _ fun z₀ ↦ ?_)
        refine congrArg F (funext fun j ↦ ?_)
        by_cases hij : j = i
        · rcases hij.symm with rfl; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp [coeVec]
      simp_rw [heq_z, integral_const, probReal_univ, one_smul]
    have hbase := hasFDerivAt_piCoordSmooth hδ hF u i (unitSpherePiMeasure m d)
      coeVec hcoe_meas (ae_of_all _ fun v' k ↦ (norm_eq_of_mem_sphere (v' k)).le) (u i)
    rw [← hfun_eq] at hbase
    have hcont_deriv : Continuous
        (fun v : Fin (m + 1) → S d ↦
          F (fun j ↦ u j + δ • (v j : E d)) • dual d (v i : E d)) := by
      refine Continuous.smul (M := ℝ) ?_ ((dual d).continuous.comp (hcoord_s i))
      refine hFc.comp (continuous_pi_iff.mpr fun j ↦ ?_)
      exact ((hcoord_s j).const_smul δ).const_add (u j)
    have hderiv_eq :
        ((d / δ) • ∫ v : Fin (m + 1) → S d,
          F (fun j ↦ u j + δ • (v j : E d)) • dual d (v i : E d) ∂unitSpherePiMeasure (m + 1) d) =
        ((d / δ) • ∫ v' : Fin m → S d, ∫ v : S d,
          sliceEval δ F u i (coeVec v') (u i + δ • (v : E d)) • dual d (v : E d)
          ∂unitSphereMeasure d ∂unitSpherePiMeasure m d) := by
      congr 1; rw [integral_unitSpherePi_insertNth i hcont_deriv]
      refine integral_congr_ae (ae_of_all _ fun v' ↦ integral_congr_ae (ae_of_all _ fun v₀ ↦ ?_))
      simp only [Fin.insertNth_apply_same]
      refine congrArg (· • _) (congrArg F (funext fun j ↦ ?_))
      by_cases hij : j = i
      · rcases hij.symm with rfl; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp [coeVec]
    rw [hderiv_eq]; exact hbase

/-- Exact partial gradient of `spherePiSmooth δ F i` along coordinate block `i : Fin h`. -/
theorem gradient_spherePiSmooth_coord_eq {h d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : ContDiff ℝ 1 F)
    (u : Fin h → EuclideanSpace ℝ (Fin d)) (i : Fin h) :
    gradient (fun ui ↦ spherePiSmooth δ F i (Function.update u i ui)) (u i) =
      (d / δ) •
        ∫ v : Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          F (fun j ↦ u j + δ • (v j : EuclideanSpace ℝ (Fin d))) •
            (v i : EuclideanSpace ℝ (Fin d))
        ∂unitSpherePiMeasure h d := by
  have hcoord_s : ∀ j : Fin h, Continuous (fun v : Fin h → S d ↦ (v j : E d)) :=
    fun j ↦ continuous_subtype_val.comp (continuous_apply j)
  have hcG : Continuous (fun v : Fin h → S d ↦
      F (fun j ↦ u j + δ • (v j : E d)) • (v i : E d)) := by
    refine Continuous.smul (M := ℝ) ?_ (hcoord_s i)
    refine hF.continuous.comp (continuous_pi_iff.mpr fun j ↦ ?_)
    exact ((hcoord_s j).const_smul δ).const_add (u j)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcG.continuousOn
  have hG : Integrable (fun v : Fin h → S d ↦
      F (fun j ↦ u j + δ • (v j : E d)) • (v i : E d)) (unitSpherePiMeasure h d) :=
    Integrable.of_bound hcG.aestronglyMeasurable C (ae_of_all _ fun v ↦ hC v (mem_univ v))
  exact gradient_of_hasFDerivAt_sphere hG (hasFDerivAt_spherePiSmooth_coord hδ hF u i)

end MultiBlockGradient

section SharpnessWitnesses

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 1)`: for `f x = (x 0) ^ 3`, `δ = 1`, and `x = 0`,
averaging over `unitSphereMeasure 1` yields gradient `3 • e₀` whereas the spherical estimator
integral yields `1 • e₀` (`3 ≠ 1`), showing that unit-ball smoothing is essential for exact
gradient unbiasedness. -/
theorem exists_sphereSmooth_gradient_ne_estimator :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 f ∧ 0 < δ ∧
      gradient (sphereSmooth δ f) x = (3 : ℝ) • EuclideanSpace.single 0 1 ∧
      ((1 : ℕ) / δ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        f (x + δ • (v : EuclideanSpace ℝ (Fin 1))) •
          (v : EuclideanSpace ℝ (Fin 1)) ∂unitSphereMeasure 1 =
        EuclideanSpace.single 0 1 ∧
      gradient (sphereSmooth δ f) x ≠
        ((1 : ℕ) / δ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          f (x + δ • (v : EuclideanSpace ℝ (Fin 1))) •
            (v : EuclideanSpace ℝ (Fin 1)) ∂unitSphereMeasure 1 := by
  let f : E 1 → ℝ := fun z ↦ (z 0) ^ 3
  have hgrad : gradient (sphereSmooth 1 f) 0 = (3 : ℝ) • EuclideanSpace.single 0 1 := by
    have hs2 : ∀ v : S 1, ((v : E 1) 0) ^ 2 = 1 := fun v ↦ by
      have hsq := EuclideanSpace.real_norm_sq_eq (v : E 1)
      rw [norm_eq_of_mem_sphere v, one_pow, Fin.sum_univ_one] at hsq
      exact hsq.symm
    have hint_coe : Integrable (fun v : S 1 ↦ (v : E 1)) (unitSphereMeasure 1) :=
      Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
        (ae_of_all _ fun v ↦ (norm_eq_of_mem_sphere v).le)
    have hint_s0 : (∫ v : S 1, (v : E 1) 0 ∂unitSphereMeasure 1) = 0 := by
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint_coe
      rw [integral_coe_unitSphereMeasure, map_zero] at hcomm
      exact hcomm
    have hsphere_eq : sphereSmooth 1 f = fun y : E 1 ↦ (y 0) ^ 3 + 3 * (y 0) := by
      ext y; rw [sphereSmooth_apply]
      have hcongr :
          (∫ v : S 1, f (y + (1 : ℝ) • (v : E 1)) ∂unitSphereMeasure 1) =
          ∫ v : S 1, (((y 0) ^ 3 + 3 * (y 0)) + (3 * (y 0) ^ 2 + 1) * (v : E 1) 0)
            ∂unitSphereMeasure 1 := by
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        have hv2 := hs2 v
        simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
        linear_combination (3 * y 0 + (v : E 1) 0) * hv2
      have hint2 : Integrable (fun v : S 1 ↦ (3 * (y 0) ^ 2 + 1) * (v : E 1) 0)
          (unitSphereMeasure 1) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hint_coe).const_mul _
      rw [hcongr, integral_add (integrable_const _) hint2, integral_const, probReal_univ, one_smul,
        integral_const_mul, hint_s0, mul_zero, add_zero]
    let φ : E 1 ≃L[ℝ] ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    let p₀ : E 1 →L[ℝ] ℝ := φ
    have hp₀_dual :
        (3 : ℝ) • p₀ = dual 1 ((3 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      ext y; simp [p₀, φ, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hcube : HasFDerivAt (𝕜 := ℝ) (fun y : E 1 ↦ (φ y) ^ 3) 0 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x ^ 3) 0 (φ 0) := by
        rw [map_zero]; simpa using hasDerivAt_pow 3 (0 : ℝ)
      have hcomp := h0.hasFDerivAt.comp (0 : E 1) φ.hasFDerivAt
      have hz : (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) ∘SL (φ : E 1 →L[ℝ] ℝ)) = 0 := by
        ext y; simp
      rw [hz] at hcomp; exact hcomp
    have hsphere_eq' : sphereSmooth 1 f = fun y : E 1 ↦ (φ y) ^ 3 + 3 * (φ y) := hsphere_eq
    have hderiv : HasFDerivAt (sphereSmooth 1 f)
        (dual 1 ((3 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 := by
      rw [hsphere_eq', ← hp₀_dual]
      have h1 := hcube.add (p₀.hasFDerivAt.const_mul (3 : ℝ))
      rw [zero_add] at h1; exact h1
    rw [gradient, hderiv.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hest :
      ((1 : ℕ) / (1 : ℝ)) • ∫ v : S 1, f (0 + (1 : ℝ) • (v : E 1)) • (v : E 1)
        ∂unitSphereMeasure 1 = EuclideanSpace.single 0 1 := by
    have hint_const :
        (∫ v : S 1, f (0 + (1 : ℝ) • (v : E 1)) • (v : E 1) ∂unitSphereMeasure 1) =
        ∫ _ : S 1, EuclideanSpace.single 0 (1 : ℝ) ∂unitSphereMeasure 1 := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      have hsq := EuclideanSpace.real_norm_sq_eq (v : E 1)
      rw [norm_eq_of_mem_sphere v, one_pow, Fin.sum_univ_one] at hsq
      ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [f, PiLp.smul_apply, smul_eq_mul, zero_add, one_mul, PiLp.single_apply, ↓reduceIte]
      linear_combination -(((v : E 1) 0) ^ 2 + 1) * hsq
    rw [hint_const, integral_const, probReal_univ, one_smul]; simp
  refine ⟨f, 1, 0, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 3, zero_lt_one,
    hgrad, hest, ?_⟩
  rw [hgrad, hest]; intro h
  have h0 := congrArg (fun z : E 1 ↦ z 0) h
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte] at h0; norm_num at h0

/-- Sharpness witness on `Fin 2 → EuclideanSpace ℝ (Fin 1)`: for `F u = (u 0 0) * (u 1 0) ^ 2`,
`δ = 1`, `u = 0`, and `i = 0`, full-ball smoothing `multiBallSmooth 1 F` has partial gradient
`(1 / 3) • e₀` whereas the spherical estimator integral yields `1 • e₀` (`1 / 3 ≠ 1`), showing
that unit-ball smoothing in the differentiated block is required even when other blocks are
ball-smoothed. -/
theorem exists_multiBallSmooth_gradient_ne_spherePi_estimator :
    ∃ (F : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ) (δ : ℝ)
      (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) (i : Fin 2),
      ContDiff ℝ 1 F ∧ 0 < δ ∧
      gradient (fun ui ↦ multiBallSmooth δ F (Function.update u i ui)) (u i) =
        (1 / 3 : ℝ) • EuclideanSpace.single 0 1 ∧
      ((1 : ℕ) / δ) • ∫ v : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        F (fun j ↦ u j + δ • (v j : EuclideanSpace ℝ (Fin 1))) •
          (v i : EuclideanSpace ℝ (Fin 1)) ∂unitSpherePiMeasure 2 1 =
        EuclideanSpace.single 0 1 ∧
      gradient (fun ui ↦ multiBallSmooth δ F (Function.update u i ui)) (u i) ≠
        ((1 : ℕ) / δ) • ∫ v : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          F (fun j ↦ u j + δ • (v j : EuclideanSpace ℝ (Fin 1))) •
            (v i : EuclideanSpace ℝ (Fin 1)) ∂unitSpherePiMeasure 2 1 := by
  let F : (Fin 2 → E 1) → ℝ := fun u ↦ (u 0 0) * (u 1 0) ^ 2
  have hF : ContDiff ℝ 1 F :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ E 1) 0)).contDiff.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ E 1) 1)).contDiff.pow 2)
  have hgrad :
      gradient (fun ui ↦ multiBallSmooth 1 F (Function.update (0 : Fin 2 → E 1) 0 ui))
        ((0 : Fin 2 → E 1) 0) = (1 / 3 : ℝ) • EuclideanSpace.single 0 1 := by
    have hint_sq : ∫ z₁ : E 1, (z₁ 0) ^ 2 ∂unitBallMeasure 1 = 1 / 3 := by
      have h := TauCeti.Probability.integral_norm_sub_sq_uniformBallMeasure (0 : E 1) zero_le_one
      simp only [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, one_pow, mul_one,
        finrank_euclideanSpace_fin, Nat.cast_one] at h
      rw [unitBallMeasure_eq_uniformBallMeasure, h]
      norm_num
    have hint_sq_pi : ∫ z' : Fin 1 → E 1, (z' 0 0) ^ 2 ∂unitBallPiMeasure 1 1 = 1 / 3 := by
      have hcont : Continuous (fun z' : Fin 1 → E 1 ↦ (z' 0 0) ^ 2) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_apply 0)).pow 2
      rw [integral_unitBallPi_insertNth (m := 0) (0 : Fin 1) hcont, integral_unique,
        probReal_univ, one_smul]; exact hint_sq
    have hmb_eq :
        (fun ui : E 1 ↦ multiBallSmooth 1 F (Function.update (0 : Fin 2 → E 1) 0 ui)) =
          fun ui ↦ (1 / 3 : ℝ) * (ui 0) := by
      ext ui; rw [multiBallSmooth_apply]
      have hcont : Continuous (fun z : Fin 2 → E 1 ↦
          F (Function.update (0 : Fin 2 → E 1) 0 ui + (1 : ℝ) • z)) :=
        hF.continuous.comp (continuous_pi_iff.mpr fun j ↦
          ((continuous_apply j : Continuous fun z : Fin 2 → E 1 ↦ z j).const_smul
            (1 : ℝ)).const_add (Function.update (0 : Fin 2 → E 1) 0 ui j))
      rw [integral_unitBallPi_insertNth (0 : Fin 2) hcont]
      have hinner : ∀ z' : Fin 1 → E 1,
          (∫ z₀ : E 1, F (Function.update (0 : Fin 2 → E 1) 0 ui +
            (1 : ℝ) • (Fin.insertNth 0 z₀ z' : Fin 2 → E 1)) ∂unitBallMeasure 1) =
          (ui 0) * (z' 0 0) ^ 2 := by
        intro z'
        have hcongr :
            (∫ z₀ : E 1, F (Function.update (0 : Fin 2 → E 1) 0 ui +
              (1 : ℝ) • (Fin.insertNth 0 z₀ z' : Fin 2 → E 1)) ∂unitBallMeasure 1) =
            ∫ z₀ : E 1, (ui 0 * (z' 0 0) ^ 2 + (z' 0 0) ^ 2 * (z₀ 0)) ∂unitBallMeasure 1 := by
          refine integral_congr_ae (ae_of_all _ fun z₀ ↦ ?_)
          let z : Fin 2 → E 1 := Fin.insertNth 0 z₀ z'
          have h0 : (Function.update (0 : Fin 2 → E 1) 0 ui + (1 : ℝ) • z) 0 0 = ui 0 + z₀ 0 := by
            simp [z]
          have h1 : (Function.update (0 : Fin 2 → E 1) 0 ui + (1 : ℝ) • z) 1 0 = z' 0 0 := by
            simp [z]
          change (Function.update (0 : Fin 2 → E 1) 0 ui + (1 : ℝ) • z) 0 0 *
            ((Function.update (0 : Fin 2 → E 1) 0 ui + (1 : ℝ) • z) 1 0) ^ 2 = _
          rw [h0, h1]; ring
        have hint_coe : Integrable (fun z₀ : E 1 ↦ z₀) (unitBallMeasure 1) :=
          integrable_unitBall_of_cont continuous_id
        have hint_z0 : ∫ z₀ : E 1, z₀ 0 ∂unitBallMeasure 1 = 0 := by
          have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint_coe
          rw [integral_id_unitBallMeasure, map_zero] at hcomm; exact hcomm
        have hint2 : Integrable (fun z₀ : E 1 ↦ (z' 0 0) ^ 2 * z₀ 0) (unitBallMeasure 1) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hint_coe).const_mul _
        rw [hcongr, integral_add (integrable_const _) hint2, integral_const, probReal_univ,
          one_smul, integral_const_mul, hint_z0, mul_zero, add_zero]
      simp_rw [hinner, integral_const_mul, hint_sq_pi]; ring
    let p₀ : E 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hp₀_dual : (1 / 3 : ℝ) • p₀ = dual 1 ((1 / 3 : ℝ) • EuclideanSpace.single 0 1) := by
      ext y; simp [p₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hderiv : HasFDerivAt
        (fun ui : E 1 ↦ multiBallSmooth 1 F (Function.update (0 : Fin 2 → E 1) 0 ui))
        (dual 1 ((1 / 3 : ℝ) • EuclideanSpace.single 0 1)) 0 := by
      rw [hmb_eq, ← hp₀_dual]; exact ((1 / 3 : ℝ) • p₀).hasFDerivAt
    simp only [Pi.zero_apply]; rw [gradient, hderiv.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hest :
      ((1 : ℕ) / (1 : ℝ)) • ∫ v : Fin 2 → S 1,
        F (fun j ↦ (0 : Fin 2 → E 1) j + (1 : ℝ) • (v j : E 1)) • (v 0 : E 1)
        ∂unitSpherePiMeasure 2 1 = EuclideanSpace.single 0 1 := by
    have hint_const :
        (∫ v : Fin 2 → S 1, F (fun j ↦ (0 : Fin 2 → E 1) j + (1 : ℝ) • (v j : E 1)) •
          (v 0 : E 1) ∂unitSpherePiMeasure 2 1) =
        ∫ _ : Fin 2 → S 1, EuclideanSpace.single 0 (1 : ℝ) ∂unitSpherePiMeasure 2 1 := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      have hsq1 : ∀ w : S 1, ((w : E 1) 0) ^ 2 = 1 := fun w ↦ by
        have hsq := EuclideanSpace.real_norm_sq_eq (w : E 1)
        rw [norm_eq_of_mem_sphere w, one_pow, Fin.sum_univ_one] at hsq; exact hsq.symm
      ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [F, Pi.zero_apply, PiLp.smul_apply, smul_eq_mul, zero_add, one_mul,
        PiLp.single_apply, ↓reduceIte]
      linear_combination (((v 1 : E 1) 0) ^ 2) * hsq1 (v 0) + hsq1 (v 1)
    rw [hint_const, integral_const, probReal_univ, one_smul]; simp
  refine ⟨F, 1, 0, 0, hF, zero_lt_one, hgrad, hest, ?_⟩
  rw [hgrad, hest]; intro h
  have h0 := congrArg (fun z : E 1 ↦ z 0) h
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte] at h0; norm_num at h0
end SharpnessWitnesses

end Optimization
