/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Measure
public import PaperLib.Optimization.FirstOrder.BallSmoothing
public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Randomized Ball and Sphere Smoothing and Multi-Coordinate Approximation Bounds

Reusable smoothing operators and analytic bounds for zeroth-order and bandit
optimization on `EuclideanSpace ℝ (Fin d)` and `Fin h → EuclideanSpace ℝ (Fin d)`,
built on the canonical single-block smoothing operators `PaperLib.Optimization.ballSmooth` and
`NonsmoothOptimization.sphereSmoothedFun`:

- `Optimization.ballSmooth` and `Optimization.sphereSmooth`: single-block randomized smoothing
  over `Optimization.unitBallMeasure d` and `Optimization.unitSphereMeasure d`, defined via
  `PaperLib.Optimization.ballSmooth` and `NonsmoothOptimization.sphereSmoothedFun`.
- `Optimization.multiBallSmooth`: randomized smoothing over the `h`-fold product-ball measure
  `Optimization.unitBallPiMeasure h d`.
- Convexity preservation (`Optimization.convexOn_ballSmooth`,
  `Optimization.convexOn_multiBallSmooth`) and Lipschitz preservation
  (`Optimization.lipschitzWith_ballSmooth`).
- First-order uniform approximation bounds (`Optimization.abs_ballSmooth_sub_le`,
  `Optimization.abs_multiBallSmooth_sub_le`).
- Second-order quadratic Taylor and gradient-Lipschitz approximation bounds
  (`Optimization.abs_sub_fderiv_le_of_l2_grad_lipschitz`,
  `Optimization.abs_sub_fderiv_le_of_grad_lipschitz`,
  `Optimization.abs_multiBallSmooth_sub_le_of_quadratic`,
  `Optimization.abs_multiBallSmooth_sub_le_of_l2_grad_lipschitz`,
  `Optimization.abs_multiBallSmooth_sub_le_of_grad_lipschitz`,
  `Optimization.abs_multiBallSmooth_sub_le_of_lipschitzWith_fderiv`).

## Main declarations

- `Optimization.ballSmooth`, `Optimization.ballSmooth_def`, `Optimization.ballSmooth_apply`,
  `Optimization.ballSmooth_eq_tauCeti`.
- `Optimization.sphereSmooth`, `Optimization.sphereSmooth_def`, `Optimization.sphereSmooth_apply`,
  `Optimization.sphereSmooth_eq_sphereSmoothedFun`.
- `Optimization.multiBallSmooth`, `Optimization.multiBallSmooth_def`,
  `Optimization.multiBallSmooth_apply`.
- `Optimization.convexOn_ballSmooth`, `Optimization.convexOn_multiBallSmooth`,
  `Optimization.lipschitzWith_ballSmooth`.
- `Optimization.abs_ballSmooth_sub_le`, `Optimization.abs_sub_le_sum_of_coord_lipschitz`,
  `Optimization.continuous_of_coord_lipschitz`,
  `Optimization.abs_multiBallSmooth_sub_le_of_nonneg`, `Optimization.abs_multiBallSmooth_sub_le`.
- `Optimization.integral_clm_unitBallPiMeasure`,
  `Optimization.abs_sub_fderiv_le_of_l2_grad_lipschitz`,
  `Optimization.abs_sub_fderiv_le_of_grad_lipschitz`,
  `Optimization.abs_multiBallSmooth_sub_le_of_quadratic_of_nonneg`,
  `Optimization.abs_multiBallSmooth_sub_le_of_quadratic`,
  `Optimization.abs_multiBallSmooth_sub_le_of_l2_grad_lipschitz`,
  `Optimization.abs_multiBallSmooth_sub_le_of_grad_lipschitz`,
  `Optimization.abs_multiBallSmooth_sub_le_of_lipschitzWith_fderiv`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators NNReal

namespace Optimization

section Definitions

/-- Randomized unit-ball smoothing of `f : EuclideanSpace ℝ (Fin d) → ℝ` at radius `δ`,
defined via `PaperLib.Optimization.ballSmooth`. -/
def ballSmooth {d : ℕ} (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  PaperLib.Optimization.ballSmooth δ f x

/-- Definitional unfolding of `Optimization.ballSmooth`. -/
theorem ballSmooth_def {d : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ballSmooth δ f = fun x ↦ ∫ z, f (x + δ • z) ∂unitBallMeasure d := by
  ext x
  rw [ballSmooth, PaperLib.Optimization.ballSmooth_def, unitBallMeasure_eq_uniformBallMeasure]

/-- Pointwise evaluation of `Optimization.ballSmooth`. -/
@[simp]
theorem ballSmooth_apply {d : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballSmooth δ f x = ∫ z, f (x + δ • z) ∂unitBallMeasure d := by
  rw [ballSmooth, PaperLib.Optimization.ballSmooth_def, unitBallMeasure_eq_uniformBallMeasure]

/-- `Optimization.ballSmooth` coincides with `PaperLib.Optimization.ballSmooth`. -/
theorem ballSmooth_eq_tauCeti {d : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ballSmooth δ f = PaperLib.Optimization.ballSmooth δ f :=
  rfl

/-- Randomized unit-sphere smoothing of `f : EuclideanSpace ℝ (Fin d) → ℝ` at radius `δ`,
defined via `NonsmoothOptimization.sphereSmoothedFun`. -/
def sphereSmooth {d : ℕ} (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  NonsmoothOptimization.sphereSmoothedFun δ f x

/-- Definitional unfolding of `Optimization.sphereSmooth`. -/
theorem sphereSmooth_def {d : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sphereSmooth δ f = fun x ↦ ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      f (x + δ • (v : EuclideanSpace ℝ (Fin d))) ∂unitSphereMeasure d := by
  ext x
  exact NonsmoothOptimization.sphereSmoothedFun_def δ f x

/-- Pointwise evaluation of `Optimization.sphereSmooth`. -/
@[simp]
theorem sphereSmooth_apply {d : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sphereSmooth δ f x = ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      f (x + δ • (v : EuclideanSpace ℝ (Fin d))) ∂unitSphereMeasure d :=
  NonsmoothOptimization.sphereSmoothedFun_def δ f x

/-- `Optimization.sphereSmooth` coincides with `NonsmoothOptimization.sphereSmoothedFun`. -/
theorem sphereSmooth_eq_sphereSmoothedFun {d : ℕ} (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sphereSmooth δ f = NonsmoothOptimization.sphereSmoothedFun δ f :=
  rfl

/-- Product-ball randomized smoothing of `F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ` at
radius `δ`: `u ↦ ∫ z, F (u + δ • z) ∂unitBallPiMeasure h d`. -/
def multiBallSmooth {h d : ℕ} (δ : ℝ)
    (F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ)
    (u : Fin h → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, F (u + δ • z) ∂unitBallPiMeasure h d

/-- Definitional unfolding of `Optimization.multiBallSmooth`. -/
theorem multiBallSmooth_def {h d : ℕ} (δ : ℝ)
    (F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ) :
    multiBallSmooth δ F = fun u ↦ ∫ z, F (u + δ • z) ∂unitBallPiMeasure h d :=
  rfl

/-- Pointwise evaluation of `Optimization.multiBallSmooth`. -/
@[simp]
theorem multiBallSmooth_apply {h d : ℕ} (δ : ℝ)
    (F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ)
    (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    multiBallSmooth δ F u = ∫ z, F (u + δ • z) ∂unitBallPiMeasure h d :=
  rfl

end Definitions

section IntegrabilityHelpers

private lemma integrable_unitBallPiMeasure_of_continuous {h d : ℕ} {E' : Type*}
    [NormedAddCommGroup E'] {G : (Fin h → EuclideanSpace ℝ (Fin d)) → E'} (hG : Continuous G) :
    Integrable G (unitBallPiMeasure h d) := by
  let K : Set (Fin h → EuclideanSpace ℝ (Fin d)) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine Integrable.of_bound hG.aestronglyMeasurable C ?_
  filter_upwards [ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
  exact hC z fun i _ ↦ mem_closedBall_zero_iff.mpr (hz i)

private lemma integrable_multiBallSmooth_shift {h d : ℕ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Continuous F) (δ : ℝ)
    (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ F (u + δ • z)) (unitBallPiMeasure h d) :=
  integrable_unitBallPiMeasure_of_continuous (hF.comp (by fun_prop))

end IntegrabilityHelpers

section ConvexityAndLipschitz

/-- Unit-ball smoothing preserves global convexity on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_ballSmooth {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (δ : ℝ) :
    ConvexOn ℝ Set.univ (ballSmooth δ f) :=
  PaperLib.Optimization.convexOn_ballSmooth δ hf hf.locallyLipschitz.continuous

/-- Product-ball smoothing preserves global convexity on `Fin h → EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_multiBallSmooth {h d : ℕ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ConvexOn ℝ Set.univ F) (δ : ℝ) :
    ConvexOn ℝ Set.univ (multiBallSmooth δ F) := by
  have hcont : Continuous F := hf.locallyLipschitz.continuous
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [multiBallSmooth_apply, smul_eq_mul]
  have hint :
      Integrable (fun z ↦ a * F (u + δ • z) + b * F (v + δ • z)) (unitBallPiMeasure h d) :=
    ((integrable_multiBallSmooth_shift hcont δ u).const_mul a).add
      ((integrable_multiBallSmooth_shift hcont δ v).const_mul b)
  have hmono :
      ∫ z, F ((a • u + b • v) + δ • z) ∂unitBallPiMeasure h d ≤
        ∫ z, (a * F (u + δ • z) + b * F (v + δ • z)) ∂unitBallPiMeasure h d := by
    refine integral_mono (integrable_multiBallSmooth_shift hcont δ (a • u + b • v)) hint
      fun z ↦ ?_
    have hvec : (a • u + b • v) + δ • z = a • (u + δ • z) + b • (v + δ • z) := by
      calc (a • u + b • v) + δ • z
          = (a • u + b • v) + (a + b) • (δ • z) := by rw [hab, one_smul]
        _ = a • (u + δ • z) + b • (v + δ • z) := by
            simp only [smul_add, add_smul]
            abel
    rw [hvec]
    exact hf.2 (mem_univ _) (mem_univ _) ha hb hab
  rw [integral_add ((integrable_multiBallSmooth_shift hcont δ u).const_mul a)
    ((integrable_multiBallSmooth_shift hcont δ v).const_mul b),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

private lemma ballSmooth_eq_ballSmoothedFun {d : ℕ} (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ballSmooth δ f = NonsmoothOptimization.ballSmoothedFun δ f := by
  ext x
  rw [ballSmooth_apply, unitBallMeasure_eq_uniformBallMeasure,
    NonsmoothOptimization.ballSmoothedFun_def]

/-- Unit-ball smoothing preserves global `LipschitzWith` constants. -/
theorem lipschitzWith_ballSmooth {d : ℕ} {G : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith G f) (δ : ℝ) :
    LipschitzWith G (ballSmooth δ f) := by
  rw [ballSmooth_eq_ballSmoothedFun]
  exact NonsmoothOptimization.lipschitzWith_ballSmoothedFun hf δ

/-- Uniform approximation bound for `ballSmooth`: `|ballSmooth δ f x - f x| ≤ |δ| * G`. -/
theorem abs_ballSmooth_sub_le {d : ℕ} {G : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith G f)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |ballSmooth δ f x - f x| ≤ |δ| * (G : ℝ) := by
  rcases le_total 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ, ballSmooth_eq_ballSmoothedFun]
    exact NonsmoothOptimization.abs_ballSmoothedFun_sub_le hf hδ x
  · have hneg : ballSmooth δ f x = ballSmooth (-δ) f x := by
      have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)))
          (unitBallMeasure d) (unitBallMeasure d) :=
        measurePreserving_neg_unitBallMeasure d
      simp only [ballSmooth_apply]
      rw [← hmp.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [neg_smul, smul_neg]
    rw [hneg, abs_of_nonpos hδ, ballSmooth_eq_ballSmoothedFun]
    exact NonsmoothOptimization.abs_ballSmoothedFun_sub_le hf (neg_nonneg.mpr hδ) x

end ConvexityAndLipschitz

section MultiCoordinateLipschitz

/-- Coordinatewise `G`-Lipschitz continuity implies the sum-norm bound
`|F x - F y| ≤ G * ∑ i, ‖x i - y i‖` by telescoping across coordinates `0..h`. -/
theorem abs_sub_le_sum_of_coord_lipschitz {h d : ℕ} {G : ℝ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : ∀ i : Fin h, ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      (∀ j ≠ i, u j = v j) → |F u - F v| ≤ G * ‖u i - v i‖)
    (x y : Fin h → EuclideanSpace ℝ (Fin d)) :
    |F x - F y| ≤ G * ∑ i : Fin h, ‖x i - y i‖ := by
  let w : ℕ → Fin h → EuclideanSpace ℝ (Fin d) := fun k j ↦ if (j : ℕ) < k then x j else y j
  have hw0 : w 0 = y := by
    ext j
    simp [w]
  have hwh : w h = x := by
    ext j
    simp [w, j.isLt]
  have htele : F x - F y = ∑ k ∈ Finset.range h, (F (w (k + 1)) - F (w k)) := by
    rw [Finset.sum_range_sub (fun k ↦ F (w k)) h, hwh, hw0]
  rw [htele]
  calc |∑ k ∈ Finset.range h, (F (w (k + 1)) - F (w k))|
      ≤ ∑ k ∈ Finset.range h, |F (w (k + 1)) - F (w k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range h, (if hk : k < h then G * ‖x ⟨k, hk⟩ - y ⟨k, hk⟩‖ else 0) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [dite_eq_left hk]
        let i : Fin h := ⟨k, hk⟩
        have hdiff : ∀ j ≠ i, w (k + 1) j = w k j := by
          intro j hj
          have hne : (j : ℕ) ≠ k := fun hjk ↦ hj (Fin.ext hjk)
          simp only [w, Nat.lt_succ_iff_lt_or_eq, hne, or_false]
        have hstep := hF i (w (k + 1)) (w k) hdiff
        have hwi1 : w (k + 1) i = x i := by simp [w, i]
        have hwi0 : w k i = y i := by simp [w, i]
        simpa [i, hwi1, hwi0] using hstep
    _ = G * ∑ i : Fin h, ‖x i - y i‖ := by
        rw [← Fin.sum_univ_eq_sum_range
            (fun k : ℕ ↦ if hk : k < h then G * ‖x ⟨k, hk⟩ - y ⟨k, hk⟩‖ else 0) h,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]

/-- Coordinatewise `G`-Lipschitz functions on `Fin h → EuclideanSpace ℝ (Fin d)` are
continuous. -/
theorem continuous_of_coord_lipschitz {h d : ℕ} {G : ℝ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : ∀ i : Fin h, ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      (∀ j ≠ i, u j = v j) → |F u - F v| ≤ G * ‖u i - v i‖) :
    Continuous F := by
  let L : ℝ≥0 := ⟨|G| * (h : ℝ), by positivity⟩
  have hL : (L : ℝ) = |G| * (h : ℝ) := rfl
  have hlip : LipschitzWith L F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, hL]
    calc |F x - F y|
        ≤ G * ∑ i : Fin h, ‖x i - y i‖ := abs_sub_le_sum_of_coord_lipschitz hF x y
      _ = ∑ i : Fin h, G * ‖x i - y i‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Fin h, |G| * ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc G * ‖x i - y i‖
              ≤ |G| * ‖x i - y i‖ := mul_le_mul_of_nonneg_right (le_abs_self G) (norm_nonneg _)
            _ ≤ |G| * ‖x - y‖ :=
                mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (abs_nonneg G)
      _ = |G| * (h : ℝ) * ‖x - y‖ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  exact hlip.continuous

/-- Uniform approximation bound for `multiBallSmooth` under coordinatewise `G`-Lipschitz
continuity when `0 ≤ G`. -/
theorem abs_multiBallSmooth_sub_le_of_nonneg {h d : ℕ} {G : ℝ} (hG : 0 ≤ G)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : ∀ i : Fin h, ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      (∀ j ≠ i, u j = v j) → |F u - F v| ≤ G * ‖u i - v i‖)
    (δ : ℝ) (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    |multiBallSmooth δ F u - F u| ≤ |δ| * (h : ℝ) * G := by
  have hcont : Continuous F := continuous_of_coord_lipschitz hF
  have hsub : multiBallSmooth δ F u - F u =
      ∫ z, (F (u + δ • z) - F u) ∂unitBallPiMeasure h d := by
    rw [multiBallSmooth_apply,
      integral_sub (integrable_multiBallSmooth_shift hcont δ u) (integrable_const (F u)),
      integral_const, probReal_univ, one_smul]
  rw [hsub]
  calc |∫ z, (F (u + δ • z) - F u) ∂unitBallPiMeasure h d|
      ≤ ∫ z, |F (u + δ • z) - F u| ∂unitBallPiMeasure h d :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Fin h → EuclideanSpace ℝ (Fin d), |δ| * (h : ℝ) * G ∂unitBallPiMeasure h d := by
        refine integral_mono_ae
          ((integrable_multiBallSmooth_shift hcont δ u).sub (integrable_const (F u)) |>.abs)
          (integrable_const _) ?_
        filter_upwards [ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
        calc |F (u + δ • z) - F u|
            ≤ G * ∑ i : Fin h, ‖(u + δ • z) i - u i‖ :=
              abs_sub_le_sum_of_coord_lipschitz hF (u + δ • z) u
          _ = G * ∑ i : Fin h, |δ| * ‖z i‖ := by
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ G * ∑ _ : Fin h, |δ| * 1 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hG
              exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg δ)
          _ = |δ| * (h : ℝ) * G := by
              simp only [mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              ring
    _ = |δ| * (h : ℝ) * G := by
        rw [integral_const, probReal_univ, one_smul]

/-- Uniform approximation bound for `multiBallSmooth` under coordinatewise `G`-Lipschitz
continuity in positive ambient dimension `[NeZero d]`:
`|multiBallSmooth δ F u - F u| ≤ |δ| * h * G`. -/
theorem abs_multiBallSmooth_sub_le {h d : ℕ} [NeZero d] {G : ℝ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : ∀ i : Fin h, ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      (∀ j ≠ i, u j = v j) → |F u - F v| ≤ G * ‖u i - v i‖)
    (δ : ℝ) (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    |multiBallSmooth δ F u - F u| ≤ |δ| * (h : ℝ) * G := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hconst : (fun z : Fin 0 → EuclideanSpace ℝ (Fin d) ↦ F (u + δ • z)) = fun _ ↦ F u := by
      ext z
      congr 1
      ext i
      exact Fin.elim0 i
    rw [multiBallSmooth_apply, hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    simp
  · have hG : 0 ≤ G := by
      let i0 : Fin h := ⟨0, hh⟩
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
      have he : ‖e‖ = 1 := by simp [e]
      let v : Fin h → EuclideanSpace ℝ (Fin d) := Function.update u i0 (u i0 + e)
      have hdiff : ∀ j ≠ i0, u j = v j := fun j hj ↦ (Function.update_of_ne hj _ u).symm
      have hstep := hF i0 u v hdiff
      have huv : ‖u i0 - v i0‖ = 1 := by
        simp [v, Function.update_self, norm_neg, he]
      rw [huv, mul_one] at hstep
      exact (abs_nonneg _).trans hstep
    exact abs_multiBallSmooth_sub_le_of_nonneg hG hF δ u

end MultiCoordinateLipschitz

section SecondOrderSmoothness

/-- Every continuous linear functional on `Fin h → EuclideanSpace ℝ (Fin d)` has zero expectation
under `unitBallPiMeasure h d`. -/
theorem integral_clm_unitBallPiMeasure (h d : ℕ)
    (T : (Fin h → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :
    ∫ z, T z ∂unitBallPiMeasure h d = 0 := by
  let Ti : Fin h → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun i ↦ T.comp (ContinuousLinearMap.single ℝ (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin d)) i)
  have hdecomp :
      (fun z : Fin h → EuclideanSpace ℝ (Fin d) ↦ T z) =
        fun z ↦ ∑ i : Fin h, Ti i (z i) := by
    ext z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    rfl
  have hint : ∀ i : Fin h,
      Integrable (fun z : Fin h → EuclideanSpace ℝ (Fin d) ↦ z i) (unitBallPiMeasure h d) :=
    fun i ↦ integrable_unitBallPiMeasure_of_continuous (continuous_apply i)
  rw [hdecomp, integral_finsetSum Finset.univ fun i _ ↦ (Ti i).integrable_comp (hint i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(Ti i).integral_comp_comm (hint i), integral_coord_unitBallPiMeasure, map_zero]

private lemma pi_norm_le_sqrt_sum_sq {h d : ℕ} (w : Fin h → EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ≤ √(∑ i : Fin h, ‖w i‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hw : w = 0 := Subsingleton.elim w 0
    simp [hw]
  · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hh⟩, Finset.mem_univ _⟩
      (fun i : Fin h ↦ ‖w i‖₊)
    have hnorm : ‖w‖ = ‖w i0‖ := by
      rw [Pi.norm_def, hi0]
      rfl
    calc ‖w‖ ^ 2
        = ‖w i0‖ ^ 2 := by rw [hnorm]
      _ ≤ ∑ i : Fin h, ‖w i‖ ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) (Finset.mem_univ i0)

/-- Quadratic Taylor remainder bound from `ℓ²`-bilinear gradient Lipschitz continuity via the
one-dimensional fundamental theorem of calculus. -/
theorem abs_sub_fderiv_le_of_l2_grad_lipschitz {h d : ℕ} {L : ℝ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Differentiable ℝ F)
    (hLip : ∀ u v w : Fin h → EuclideanSpace ℝ (Fin d),
      |(fderiv ℝ F u - fderiv ℝ F v) w| ≤
        L * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) * √(∑ i : Fin h, ‖w i‖ ^ 2))
    (u v : Fin h → EuclideanSpace ℝ (Fin d)) :
    |F v - F u - fderiv ℝ F u (v - u)| ≤ (L / 2) * ∑ i : Fin h, ‖v i - u i‖ ^ 2 := by
  let w : Fin h → EuclideanSpace ℝ (Fin d) := v - u
  let S : ℝ := ∑ i : Fin h, ‖w i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ F (u + t • w) w - fderiv ℝ F u w
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F (u + s • w) - s * fderiv ℝ F u w) (g t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • w) w t := by
      simpa using (HasDerivAt.smul_const (hasDerivAt_id t) w).const_add u
    have hF' : HasDerivAt (fun s : ℝ ↦ F (u + s • w)) (fderiv ℝ F (u + t • w) w) t :=
      (hF (u + t • w)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ F u w) (fderiv ℝ F u w) t :=
      hasDerivAt_mul_const (fderiv ℝ F u w)
    exact hF'.sub hlin
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := |L| * S + 1
    have hM : 0 < M := by positivity
    refine ⟨ε / M, div_pos hε hM, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hdiff : g t - g t₀ = (fderiv ℝ F (u + t • w) - fderiv ℝ F (u + t₀ • w)) w := by
      simp [g]
    have hsum : ∑ i : Fin h, ‖(u + t • w) i - (u + t₀ • w) i‖ ^ 2 = (t - t₀) ^ 2 * S := by
      have hsub : ∀ i : Fin h, (u + t • w) i - (u + t₀ • w) i = (t - t₀) • w i := fun i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      simp_rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
      rfl
    have h1 := hLip (u + t • w) (u + t₀ • w) w
    rw [hsum, Real.sqrt_mul (sq_nonneg (t - t₀)), Real.sqrt_sq_eq_abs] at h1
    calc |g t - g t₀|
        = |(fderiv ℝ F (u + t • w) - fderiv ℝ F (u + t₀ • w)) w| := by rw [hdiff]
      _ ≤ L * (|t - t₀| * √S) * √S := h1
      _ ≤ |L| * (|t - t₀| * √S) * √S := by
          gcongr
          exact le_abs_self L
      _ = |L| * S * |t - t₀| := by
          rw [show |L| * (|t - t₀| * √S) * √S = |L| * (√S * √S) * |t - t₀| by ring,
            Real.mul_self_sqrt hS]
      _ ≤ M * |t - t₀| := by
          gcongr
          linarith
      _ < M * (ε / M) := mul_lt_mul_of_pos_left ht hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hftc :
      ∫ t in (0 : ℝ)..1, g t = F v - F u - fderiv ℝ F u w := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 1)
    rw [h]
    simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    have huv : u + w = v := add_sub_cancel u v
    rw [huv]
    ring
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ L * S * t := by
    intro t ht
    have h1 := hLip (u + t • w) u w
    have hsum : ∑ i : Fin h, ‖(u + t • w) i - u i‖ ^ 2 = t ^ 2 * S := by
      simp only [S, Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, ← Finset.mul_sum]
    rw [sub_apply] at h1
    rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht.1] at h1
    calc |g t|
        ≤ L * (t * √S) * √S := h1
      _ = L * (√S * √S) * t := by ring
      _ = L * S * t := by rw [Real.mul_self_sqrt hS]
  rw [← hftc]
  calc |∫ t in (0 : ℝ)..1, g t|
      ≤ ∫ t in (0 : ℝ)..1, |g t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (L * S) * t := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hg_cont.abs.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht ↦ ?_
        simpa [mul_assoc] using hg_nonneg t ht
    _ = (L / 2) * S := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring

/-- Quadratic Taylor remainder bound from operator-norm gradient Lipschitz continuity via the
one-dimensional fundamental theorem of calculus. -/
theorem abs_sub_fderiv_le_of_grad_lipschitz {h d : ℕ} {L : ℝ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Differentiable ℝ F)
    (hLip : ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * √(∑ i : Fin h, ‖u i - v i‖ ^ 2))
    (u v : Fin h → EuclideanSpace ℝ (Fin d)) :
    |F v - F u - fderiv ℝ F u (v - u)| ≤ (L / 2) * ∑ i : Fin h, ‖v i - u i‖ ^ 2 := by
  refine abs_sub_fderiv_le_of_l2_grad_lipschitz hF (fun x y w ↦ ?_) u v
  have hxy := hLip x y
  have hnonneg : 0 ≤ L * √(∑ i : Fin h, ‖x i - y i‖ ^ 2) :=
    (norm_nonneg _).trans hxy
  have hop : |(fderiv ℝ F x - fderiv ℝ F y) w| ≤ ‖fderiv ℝ F x - fderiv ℝ F y‖ * ‖w‖ := by
    simpa only [Real.norm_eq_abs] using (fderiv ℝ F x - fderiv ℝ F y).le_opNorm w
  calc |(fderiv ℝ F x - fderiv ℝ F y) w|
      ≤ ‖fderiv ℝ F x - fderiv ℝ F y‖ * ‖w‖ := hop
    _ ≤ (L * √(∑ i : Fin h, ‖x i - y i‖ ^ 2)) * √(∑ i : Fin h, ‖w i‖ ^ 2) :=
        mul_le_mul hxy (pi_norm_le_sqrt_sum_sq w) (norm_nonneg w) hnonneg

private lemma continuous_of_quadratic_fderiv {h d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hquad : ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      |F v - F u - fderiv ℝ F u (v - u)| ≤ (L / 2) * ∑ i : Fin h, ‖v i - u i‖ ^ 2) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := (L / 2) * (h : ℝ) + ‖fderiv ℝ F x‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  rw [Real.dist_eq]
  have hy1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyM : ‖y - x‖ < ε / M := lt_of_lt_of_le hy (min_le_right _ _)
  have hq := hquad x y
  have hsum : ∑ i : Fin h, ‖y i - x i‖ ^ 2 ≤ (h : ℝ) * ‖y - x‖ ^ 2 := by
    calc ∑ i : Fin h, ‖y i - x i‖ ^ 2
        ≤ ∑ _ : Fin h, ‖y - x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : ‖y i - x i‖ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) i
          exact sq_le_sq' (by linarith [norm_nonneg (y i - x i)]) hi
      _ = (h : ℝ) * ‖y - x‖ ^ 2 := by simp
  have hsq : ‖y - x‖ ^ 2 ≤ ‖y - x‖ := by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hy1.le
  calc |F y - F x|
      = |(F y - F x - fderiv ℝ F x (y - x)) + fderiv ℝ F x (y - x)| := by
        rw [sub_add_cancel]
    _ ≤ |F y - F x - fderiv ℝ F x (y - x)| + |fderiv ℝ F x (y - x)| :=
        abs_add_le _ _
    _ ≤ (L / 2) * ∑ i : Fin h, ‖y i - x i‖ ^ 2 + ‖fderiv ℝ F x‖ * ‖y - x‖ := by
        gcongr
        simpa only [Real.norm_eq_abs] using (fderiv ℝ F x).le_opNorm (y - x)
    _ ≤ (L / 2) * ((h : ℝ) * ‖y - x‖) + ‖fderiv ℝ F x‖ * ‖y - x‖ := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg h))
    _ = ((L / 2) * (h : ℝ) + ‖fderiv ℝ F x‖) * ‖y - x‖ := by ring
    _ ≤ M * ‖y - x‖ := by
        gcongr
        dsimp [M]
        linarith
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hyM hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Second-order smoothing bound from a quadratic Taylor bound when `0 ≤ L`. -/
theorem abs_multiBallSmooth_sub_le_of_quadratic_of_nonneg {h d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hquad : ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      |F v - F u - fderiv ℝ F u (v - u)| ≤ (L / 2) * ∑ i : Fin h, ‖v i - u i‖ ^ 2)
    (δ : ℝ) (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    |multiBallSmooth δ F u - F u| ≤ (L / 2) * δ ^ 2 * (h : ℝ) := by
  have hcont : Continuous F := continuous_of_quadratic_fderiv hL hquad
  have hintF : Integrable (fun z ↦ F (u + δ • z)) (unitBallPiMeasure h d) :=
    integrable_multiBallSmooth_shift hcont δ u
  have hintSub : Integrable (fun z ↦ F (u + δ • z) - F u) (unitBallPiMeasure h d) :=
    hintF.sub (integrable_const (F u))
  have hlin : (fun z : Fin h → EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ F u (δ • z)) =
      fun z ↦ (δ • fderiv ℝ F u) z := by
    ext z
    rw [map_smul, smul_apply, smul_eq_mul]
  have hintL : Integrable (fun z ↦ fderiv ℝ F u (δ • z)) (unitBallPiMeasure h d) := by
    rw [hlin]
    exact integrable_unitBallPiMeasure_of_continuous (δ • fderiv ℝ F u).continuous
  have hlin0 : ∫ z, fderiv ℝ F u (δ • z) ∂unitBallPiMeasure h d = 0 := by
    rw [hlin]
    exact integral_clm_unitBallPiMeasure h d (δ • fderiv ℝ F u)
  have hsub1 : multiBallSmooth δ F u - F u =
      ∫ z, (F (u + δ • z) - F u) ∂unitBallPiMeasure h d := by
    rw [multiBallSmooth_apply,
      integral_sub hintF (integrable_const (F u)),
      integral_const, probReal_univ, one_smul]
  have hsub2 : ∫ z, (F (u + δ • z) - F u) ∂unitBallPiMeasure h d =
      ∫ z, (F (u + δ • z) - F u - fderiv ℝ F u (δ • z)) ∂unitBallPiMeasure h d := by
    rw [integral_sub hintSub hintL, hlin0, sub_zero]
  have hintDiff :
      Integrable (fun z ↦ |F (u + δ • z) - F u - fderiv ℝ F u (δ • z)|)
        (unitBallPiMeasure h d) :=
    (hintSub.sub hintL).abs
  rw [hsub1, hsub2]
  calc |∫ z, (F (u + δ • z) - F u - fderiv ℝ F u (δ • z)) ∂unitBallPiMeasure h d|
      ≤ ∫ z, |F (u + δ • z) - F u - fderiv ℝ F u (δ • z)| ∂unitBallPiMeasure h d :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Fin h → EuclideanSpace ℝ (Fin d),
          (L / 2) * δ ^ 2 * (h : ℝ) ∂unitBallPiMeasure h d := by
        refine integral_mono_ae hintDiff (integrable_const _) ?_
        filter_upwards [ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
        have hq := hquad u (u + δ • z)
        rw [add_sub_cancel_left u (δ • z)] at hq
        simp_rw [Pi.add_apply, add_sub_cancel_left] at hq
        have hsum : ∑ i : Fin h, ‖(δ • z) i‖ ^ 2 ≤ δ ^ 2 * (h : ℝ) := by
          calc ∑ i : Fin h, ‖(δ • z) i‖ ^ 2
              = ∑ i : Fin h, δ ^ 2 * ‖z i‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            _ ≤ ∑ _ : Fin h, δ ^ 2 * 1 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
                calc ‖z i‖ ^ 2 = ‖z i‖ * ‖z i‖ := sq _
                  _ ≤ 1 * 1 := mul_le_mul (hz i) (hz i) (norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
            _ = δ ^ 2 * (h : ℝ) := by
                simp only [mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
        calc |F (u + δ • z) - F u - fderiv ℝ F u (δ • z)|
            ≤ (L / 2) * ∑ i : Fin h, ‖(δ • z) i‖ ^ 2 := hq
          _ ≤ (L / 2) * (δ ^ 2 * (h : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum (div_nonneg hL zero_le_two)
          _ = (L / 2) * δ ^ 2 * (h : ℝ) := by ring
    _ = (L / 2) * δ ^ 2 * (h : ℝ) := by
        rw [integral_const, probReal_univ, one_smul]

/-- Second-order smoothing bound from a quadratic Taylor bound in positive ambient dimension
`[NeZero d]`: `|multiBallSmooth δ F u - F u| ≤ (L / 2) * δ ^ 2 * h`. -/
theorem abs_multiBallSmooth_sub_le_of_quadratic {h d : ℕ} [NeZero d] {L : ℝ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hquad : ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      |F v - F u - fderiv ℝ F u (v - u)| ≤ (L / 2) * ∑ i : Fin h, ‖v i - u i‖ ^ 2)
    (δ : ℝ) (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    |multiBallSmooth δ F u - F u| ≤ (L / 2) * δ ^ 2 * (h : ℝ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hconst : (fun z : Fin 0 → EuclideanSpace ℝ (Fin d) ↦ F (u + δ • z)) = fun _ ↦ F u := by
      ext z
      congr 1
      ext i
      exact Fin.elim0 i
    rw [multiBallSmooth_apply, hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    simp
  · have hL : 0 ≤ L := by
      let i0 : Fin h := ⟨0, hh⟩
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
      have he : ‖e‖ = 1 := by simp [e]
      let v : Fin h → EuclideanSpace ℝ (Fin d) := Function.update u i0 (u i0 + e)
      have hq := hquad u v
      have hsum : ∑ i : Fin h, ‖v i - u i‖ ^ 2 = 1 := by
        have hterm : ∀ i : Fin h, ‖v i - u i‖ ^ 2 = if i = i0 then 1 else 0 := by
          intro i
          dsimp [v]
          by_cases hi : i = i0
          · subst hi
            simp [Function.update_self, he]
          · rw [ite_eq_right hi, Function.update_of_ne hi, sub_self, norm_zero,
              zero_pow two_ne_zero]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum, mul_one] at hq
      have habs : 0 ≤ L / 2 := (abs_nonneg _).trans hq
      linarith
    exact abs_multiBallSmooth_sub_le_of_quadratic_of_nonneg hL hquad δ u

/-- Second-order smoothing bound under `ℓ²`-bilinear gradient Lipschitz continuity:
`|multiBallSmooth δ F u - F u| ≤ (L / 2) * δ ^ 2 * h`. -/
theorem abs_multiBallSmooth_sub_le_of_l2_grad_lipschitz {h d : ℕ} [NeZero d] {L : ℝ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Differentiable ℝ F)
    (hLip : ∀ u v w : Fin h → EuclideanSpace ℝ (Fin d),
      |(fderiv ℝ F u - fderiv ℝ F v) w| ≤
        L * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) * √(∑ i : Fin h, ‖w i‖ ^ 2))
    (δ : ℝ) (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    |multiBallSmooth δ F u - F u| ≤ (L / 2) * δ ^ 2 * (h : ℝ) :=
  abs_multiBallSmooth_sub_le_of_quadratic
    (abs_sub_fderiv_le_of_l2_grad_lipschitz hF hLip) δ u

/-- Second-order smoothing bound under operator-norm gradient Lipschitz continuity:
`|multiBallSmooth δ F u - F u| ≤ (L / 2) * δ ^ 2 * h`. -/
theorem abs_multiBallSmooth_sub_le_of_grad_lipschitz {h d : ℕ} [NeZero d] {L : ℝ}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Differentiable ℝ F)
    (hLip : ∀ u v : Fin h → EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * √(∑ i : Fin h, ‖u i - v i‖ ^ 2))
    (δ : ℝ) (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    |multiBallSmooth δ F u - F u| ≤ (L / 2) * δ ^ 2 * (h : ℝ) :=
  abs_multiBallSmooth_sub_le_of_quadratic
    (abs_sub_fderiv_le_of_grad_lipschitz hF hLip) δ u

/-- Second-order smoothing bound under sup-norm `LipschitzWith L (fun u ↦ fderiv ℝ F u)`:
`|multiBallSmooth δ F u - F u| ≤ (L / 2) * δ ^ 2 * h`. -/
theorem abs_multiBallSmooth_sub_le_of_lipschitzWith_fderiv {h d : ℕ} {L : ℝ≥0}
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Differentiable ℝ F)
    (hLip : LipschitzWith L (fun u ↦ fderiv ℝ F u))
    (δ : ℝ) (u : Fin h → EuclideanSpace ℝ (Fin d)) :
    |multiBallSmooth δ F u - F u| ≤ ((L : ℝ) / 2) * δ ^ 2 * (h : ℝ) := by
  refine abs_multiBallSmooth_sub_le_of_quadratic_of_nonneg L.coe_nonneg
    (abs_sub_fderiv_le_of_grad_lipschitz hF fun x y ↦ ?_) δ u
  calc ‖fderiv ℝ F x - fderiv ℝ F y‖
      ≤ (L : ℝ) * ‖x - y‖ := by
        simpa [dist_eq_norm] using hLip.dist_le_mul x y
    _ ≤ (L : ℝ) * √(∑ i : Fin h, ‖x i - y i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (pi_norm_le_sqrt_sum_sq (x - y)) L.coe_nonneg

end SecondOrderSmoothness

end Optimization
