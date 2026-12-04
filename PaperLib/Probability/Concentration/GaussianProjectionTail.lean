/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Uniform.Ball.Coordinate

/-!
# Uniform Ball Concentration, Ball-Shift KL Divergence, and Grønlund Projection Tails

Sub-Gaussian 1D projection tails and shifted KL divergence for
`TauCeti.Probability.uniformBallMeasure`, plus Grønlund–Kamma–Larsen upper norm and full-range
(`0 ≤ t ≤ 1`) inner-product tail bounds for `gaussianProjectionLinearMap` under
`jlGaussianMatrixMeasure`.

## Main declarations
* `uniformBallMeasure_mgf_inner_le`, `uniformBallMeasure_measureReal_abs_inner_ge_le`,
  `klDiv_uniformBallMeasure_eq`, `klDiv_uniformBallMeasure_map_add_right`,
  `measureReal_norm_sq_gaussianProjectionLinearMap_ge_le`,
  `measureReal_norm_gaussianProjectionLinearMap_ge_le`,
  `measureReal_norm_gaussianProjectionLinearMap_gt_le`,
  `measureReal_inner_gaussianProjectionLinearMap_sub_ge_le`,
  `exists_uniformBallMeasure_nonvacuous_witness`,
  `exists_gaussianProjection_inner_nonvacuous_witness`
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Sub-Gaussian Concentration and Shifted KL Divergence for Uniform Balls -/
section UniformBallConcentration

private lemma integrable_exp_inner_uniformBallMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr : 0 ≤ r) (u : E) (t : ℝ) :
    Integrable (fun x : E ↦ Real.exp (t * @inner ℝ _ _ x u)) (uniformBallMeasure (0 : E) r) := by
  let _ := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) hr
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (Real.exp (|t| * r * ‖u‖)) ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) r] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hxnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  calc t * @inner ℝ _ _ x u ≤ |t| * |@inner ℝ _ _ x u| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |t| * (‖x‖ * ‖u‖) := by gcongr; exact abs_real_inner_le_norm x u
    _ ≤ |t| * r * ‖u‖ := by rw [mul_assoc]; gcongr


private lemma ibp_ball_weight_deriv_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in (-1 : ℝ)..1, x * Real.exp (s * x) * (√(1 - x ^ 2)) ^ n ≤
      (s / ((n : ℝ) + 2)) * ∫ x in (-1 : ℝ)..1, Real.exp (s * x) * (√(1 - x ^ 2)) ^ n := by
  let F : ℝ → ℝ := fun x ↦ Real.exp (s * x) * (√(1 - x ^ 2)) ^ (n + 2)
  let f' : ℝ → ℝ := fun x ↦ s * Real.exp (s * x) * (1 - x ^ 2) * (√(1 - x ^ 2)) ^ n -
    ((n : ℝ) + 2) * (x * Real.exp (s * x) * (√(1 - x ^ 2)) ^ n)
  have hderiv_F : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (f' x) x := fun x hx ↦ by
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hspos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : HasDerivAt (fun t ↦ √(1 - t ^ 2)) (-x / √(1 - x ^ 2)) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).pow 2) using 1; norm_num
      refine (hp.sqrt hpos.ne').congr_deriv ?_; field_simp [hspos.ne']
    have hpow : HasDerivAt (fun t ↦ (√(1 - t ^ 2)) ^ (n + 2))
        (((n : ℝ) + 2) * (√(1 - x ^ 2)) ^ (n + 1) * (-x / √(1 - x ^ 2))) x := by
      convert hsq.fun_pow (n + 2) using 1; push_cast; ring
    have hexp : HasDerivAt (fun t ↦ Real.exp (s * t)) (s * Real.exp (s * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul s).exp
    refine (hexp.mul hpow).congr_deriv ?_
    rw [show (√(1 - x ^ 2)) ^ (n + 2) = (√(1 - x ^ 2)) ^ 2 * (√(1 - x ^ 2)) ^ n by ring,
      Real.sq_sqrt hpos.le, pow_succ (√(1 - x ^ 2)) n]; dsimp only [f']
    field_simp [hspos.ne']; ring
  have hi {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume (-1) 1 :=
    hg.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (by fun_prop : ContinuousOn F (Icc (-1 : ℝ) 1)) hderiv_F (hi (by fun_prop))
  rw [show F 1 - F (-1) = 0 by simp [F], intervalIntegral.integral_sub (hi (by fun_prop))
    (hi (by fun_prop)), sub_eq_zero, intervalIntegral.integral_const_mul] at hftc
  have hmono : ∫ x in (-1 : ℝ)..1, s * Real.exp (s * x) * (1 - x ^ 2) * (√(1 - x ^ 2)) ^ n ≤
      s * ∫ x in (-1 : ℝ)..1, Real.exp (s * x) * (√(1 - x ^ 2)) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hi (by fun_prop)) (hi (by fun_prop))
      fun x _ ↦ ?_
    nlinarith [sq_nonneg x, show 0 ≤ s * Real.exp (s * x) * (√(1 - x ^ 2)) ^ n by positivity]
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  linarith [hftc.symm ▸ hmono]

private lemma ball_mgf_scalar_le (n : ℕ) (s : ℝ) :
    (∫ x in (-1 : ℝ)..1, Real.exp (s * x) * (√(1 - x ^ 2)) ^ n) /
      (∫ x in (-1 : ℝ)..1, (√(1 - x ^ 2)) ^ n) ≤ Real.exp (s ^ 2 / (2 * ((n : ℝ) + 2))) := by
  let w : ℝ → ℝ := fun x ↦ (√(1 - x ^ 2)) ^ n
  let g : ℝ → ℝ := fun t ↦ ∫ x in (-1 : ℝ)..1, Real.exp (t * x) * w x
  have hi {φ : ℝ → ℝ} (hφ : Continuous φ) : IntervalIntegrable φ volume (-1) 1 :=
    hφ.intervalIntegrable _ _
  have hg_pos (t : ℝ) : 0 < g t := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.sqrt_nonneg _) n)) (hi (by fun_prop))]
    exact ⟨by norm_num, (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by norm_num))).trans_le
      (measure_mono fun x hx ↦ ⟨ne_of_gt (mul_pos (Real.exp_pos _)
        (pow_pos (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])) n)), Ioo_subset_Ioc_self hx⟩)⟩
  have hg_deriv (t₀ : ℝ) : HasDerivAt g (∫ x in (-1 : ℝ)..1, x * Real.exp (t₀ * x) * w x) t₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := -1)
      (b := 1) (F := fun t x ↦ Real.exp (t * x) * w x) (F' := fun t x ↦ x * Real.exp (t * x) * w x)
      (x₀ := t₀) (bound := fun x ↦ Real.exp (|t₀| + 1) * w x) (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (hi (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x hx t ht ↦ by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have htx : t * x ≤ |t₀| + 1 := (le_abs_self _).trans <| by
          have ht_abs : |t| ≤ |t₀| + 1 := by
            linarith [abs_sub_abs_le_abs_sub t t₀, Real.dist_eq t t₀ ▸ Metric.mem_ball.mp ht]
          rw [abs_mul]; simpa using mul_le_mul ht_abs (abs_le.2 ⟨hx.1.le, hx.2⟩) (abs_nonneg _)
            (by positivity)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) n)]
        calc |x| * Real.exp (t * x) * w x ≤ 1 * Real.exp (|t₀| + 1) * w x := by
              gcongr; exact abs_le.2 ⟨hx.1.le, hx.2⟩
          _ = Real.exp (|t₀| + 1) * w x := by rw [one_mul])
      (hi (by fun_prop)) (Eventually.of_forall fun x _ t _ ↦ by
        simpa [mul_assoc] using (by simpa [mul_comm] using
          ((hasDerivAt_id' t).mul_const x).exp : HasDerivAt (fun u ↦ Real.exp (u * x))
          (x * Real.exp (t * x)) t).mul_const (w x))).2
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : g t / g 0 ≤ Real.exp (t ^ 2 / (2 * ((n : ℝ) + 2))) := by
    let h : ℝ → ℝ := fun u ↦ Real.log (g u) - u ^ 2 / (2 * ((n : ℝ) + 2))
    have hderiv_h : ∀ u ∈ Ici (0 : ℝ), HasDerivAt h
        ((∫ x in (-1 : ℝ)..1, x * Real.exp (u * x) * w x) / g u - u / ((n : ℝ) + 2)) u :=
      fun u _ ↦ ((hg_deriv u).log (hg_pos u).ne').sub (by
        convert ((hasDerivAt_id' u).pow 2).div_const (2 * ((n : ℝ) + 2)) using 1
        have hne : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring)
    have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u hu ↦ (hderiv_h u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv_h u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ sub_nonpos.mpr
        ((div_le_iff₀ (hg_pos u)).mpr (ibp_ball_weight_deriv_le n (interior_subset hu))))
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero] at hle
    rw [← Real.exp_le_exp, Real.exp_sub, Real.exp_log (hg_pos t), Real.exp_log (hg_pos 0)] at hle
    rw [div_le_iff₀ (hg_pos 0), mul_comm (Real.exp _)]
    exact (div_le_iff₀ (Real.exp_pos _)).mp hle
  by_cases hs : 0 ≤ s; · simpa [g, w] using hnonneg s hs
  have heven : g s = g (-s) := by
    have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun x ↦ Real.exp ((-s) * x) * w x)
    simp only [neg_neg] at hneg
    dsimp only [g]; rw [← hneg]; exact intervalIntegral.integral_congr fun _ _ ↦ by simp [w]
  simpa [g, w, heven, show s ^ 2 / (2 * ((n : ℝ) + 2)) =
    (-s) ^ 2 / (2 * ((n : ℝ) + 2)) by ring] using hnonneg (-s) (by linarith)

/-- **Sub-Gaussian MGF bound for the uniform ball distribution**. -/
theorem uniformBallMeasure_mgf_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr : 0 ≤ r) (u : E) (t : ℝ) :
    ∫ x : E, Real.exp (t * @inner ℝ _ _ x u) ∂uniformBallMeasure (0 : E) r ≤
      Real.exp (t ^ 2 * r ^ 2 * ‖u‖ ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) + 1))) := by
  let _ := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) hr
  rcases hr.eq_or_lt with rfl | _
  · simp [uniformBallMeasure_zero_right]
  by_cases hm0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hm0
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    simp [MeasureTheory.integral_const, probReal_univ]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have ha_pos : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
  let _ := isProbabilityMeasureBeta ha_pos ha_pos
  have ha_eq : ((Module.finrank ℝ E : ℝ) + 1) / 2 = ((n : ℝ) + 2) / 2 := by
    rw [hn]; push_cast; ring
  let s := t * r * ‖u‖
  have hproj : ∫ x : E, Real.exp (t * @inner ℝ _ _ x u) ∂uniformBallMeasure (0 : E) r =
      ∫ y : ℝ, Real.exp (s * (-1 + 2 * y))
        ∂betaMeasure (((n : ℝ) + 2) / 2) (((n : ℝ) + 2) / 2) := by
    have hcomm : (fun x : E ↦ Real.exp (t * @inner ℝ _ _ x u)) =
        fun x : E ↦ Real.exp (t * @inner ℝ _ _ u x) := funext fun x ↦ by rw [real_inner_comm]
    rw [hcomm, ← integral_map (f := fun z : ℝ ↦ Real.exp (t * z)) (by fun_prop) (by fun_prop),
      map_inner_uniformBallMeasure (0 : E) hr u, ha_eq, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [inner_zero_right, zero_add]; congr 1; dsimp only [s]; ring
  let K : ℝ := (1 / beta (((n : ℝ) + 2) / 2) (((n : ℝ) + 2) / 2)) * (2 : ℝ)⁻¹ *
    (4 : ℝ) ^ (-((n : ℝ) / 2))
  have hint_beta (f : ℝ → ℝ) (hf : Continuous f) :
      ∫ y : ℝ, f (-1 + 2 * y) ∂betaMeasure (((n : ℝ) + 2) / 2) (((n : ℝ) + 2) / 2) =
        K * ∫ x in (-1 : ℝ)..1, f x * (√(1 - x ^ 2)) ^ n := by
    rw [integral_betaMeasure_eq_one_div_beta_smul ha_pos ha_pos, smul_eq_mul]
    simp_rw [smul_eq_mul]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun y : ℝ ↦ (y ^ ((((n : ℝ) + 2) / 2) - 1) * (1 - y) ^ ((((n : ℝ) + 2) / 2) - 1)) *
        f (-1 + 2 * y))
      (a := (-1 : ℝ)) (b := 1) (by norm_num : (2 : ℝ)⁻¹ ≠ 0) (2 : ℝ)⁻¹
    rw [show (2 : ℝ)⁻¹ * (-1 : ℝ) + (2 : ℝ)⁻¹ = 0 by norm_num,
      show (2 : ℝ)⁻¹ * (1 : ℝ) + (2 : ℝ)⁻¹ = 1 by norm_num] at hcomp
    have hy_eq : ∫ y in (0 : ℝ)..1,
          (y ^ ((((n : ℝ) + 2) / 2) - 1) * (1 - y) ^ ((((n : ℝ) + 2) / 2) - 1)) * f (-1 + 2 * y) =
        (2 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1,
          ((((2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹) ^ ((((n : ℝ) + 2) / 2) - 1) *
            (1 - ((2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹)) ^ ((((n : ℝ) + 2) / 2) - 1)) *
            f (-1 + 2 * ((2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹))) := by
      rw [hcomp, smul_eq_mul, inv_inv, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
    have hcongr : ∫ x in (-1 : ℝ)..1,
          ((((2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹) ^ ((((n : ℝ) + 2) / 2) - 1) *
            (1 - ((2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹)) ^ ((((n : ℝ) + 2) / 2) - 1)) *
            f (-1 + 2 * ((2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹))) =
        ∫ x in (-1 : ℝ)..1, (4 : ℝ) ^ (-((n : ℝ) / 2)) * (f x * (√(1 - x ^ 2)) ^ n) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have h1 : 0 ≤ (1 + x) / 2 := by linarith [hx.1]
      have h2 : 0 ≤ (1 - x) / 2 := by linarith [hx.2]
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [show (2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹ = (1 + x) / 2 by ring,
        show 1 - (1 + x) / 2 = (1 - x) / 2 by ring,
        show -1 + 2 * ((1 + x) / 2) = x by ring,
        show (((n : ℝ) + 2) / 2) - 1 = (n : ℝ) / 2 by ring,
        ← Real.mul_rpow h1 h2,
        show ((1 + x) / 2) * ((1 - x) / 2) = (√(1 - x ^ 2)) ^ (2 : ℝ) / 4 by
          rw [Real.rpow_two, Real.sq_sqrt h1x]; ring,
        Real.div_rpow (by positivity) (by norm_num),
        ← Real.rpow_mul (Real.sqrt_nonneg _),
        show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast,
        Real.rpow_neg (by norm_num), div_eq_mul_inv]
      ring
    rw [hy_eq, hcongr, intervalIntegral.integral_const_mul]; dsimp only [K]; ring
  let I₁ := ∫ x in (-1 : ℝ)..1, Real.exp (s * x) * (√(1 - x ^ 2)) ^ n
  let I₀ := ∫ x in (-1 : ℝ)..1, (√(1 - x ^ 2)) ^ n
  have hnum : ∫ x : E, Real.exp (t * @inner ℝ _ _ x u) ∂uniformBallMeasure (0 : E) r = K * I₁ :=
    hproj.trans (hint_beta (fun x ↦ Real.exp (s * x)) (by fun_prop))
  have hden : (1 : ℝ) = K * I₀ := by
    simpa [integral_const, probReal_univ] using hint_beta (fun _ ↦ 1) continuous_const
  have hK : K = I₀⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
  rw [hnum, hK, inv_mul_eq_div]
  refine (ball_mgf_scalar_le n s).trans (le_of_eq ?_)
  congr 1; dsimp only [s]; rw [hn]; push_cast; ring

/-- **Two-sided tail bound for 1D projections of a uniform ball distribution**. -/
theorem uniformBallMeasure_measureReal_abs_inner_ge_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr : 0 < r) {u : E} (hu : u ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    (uniformBallMeasure (0 : E) r).real {x : E | α ≤ |@inner ℝ _ _ x u|} ≤
      2 * Real.exp (-(((Module.finrank ℝ E : ℝ) + 1) * α ^ 2) / (2 * r ^ 2 * ‖u‖ ^ 2)) := by
  let _ := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) hr.le
  have hden_pos : 0 < r ^ 2 * ‖u‖ ^ 2 :=
    mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos (norm_pos_iff.mpr hu))
  let t := (((Module.finrank ℝ E : ℝ) + 1) * α) / (r ^ 2 * ‖u‖ ^ 2)
  have hone (v : E) (hv : ‖v‖ = ‖u‖) :
      (uniformBallMeasure (0 : E) r).real {x | α ≤ @inner ℝ _ _ x v} ≤
        Real.exp (-(((Module.finrank ℝ E : ℝ) + 1) * α ^ 2) / (2 * r ^ 2 * ‖u‖ ^ 2)) := by
    refine (measure_ge_le_exp_mul_mgf (μ := uniformBallMeasure (0 : E) r)
      (X := fun x ↦ @inner ℝ _ _ x v) α (by positivity)
      (integrable_exp_inner_uniformBallMeasure hr.le v t)).trans ?_
    rw [ProbabilityTheory.mgf]
    refine (mul_le_mul_of_nonneg_left (uniformBallMeasure_mgf_inner_le hr.le v t)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, hv]; congr 1; dsimp only [t]; field_simp [hden_pos.ne']; ring
  exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add (hone u rfl)
    (by simpa [inner_neg_right] using hone (-u) (norm_neg u))).trans (le_of_eq (by ring)))

/-- **Exact KL divergence between nested uniform ball distributions**. -/
theorem klDiv_uniformBallMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) {c₁ c₂ : E} (hc : ‖c₂ - c₁‖ ≤ r₁) :
    InformationTheory.klDiv (uniformBallMeasure c₂ r₂)
        (uniformBallMeasure c₁ (r₁ + r₂)) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * Real.log ((r₁ + r₂) / r₂)) := by
  have hr12 : 0 < r₁ + r₂ := by linarith
  let _ := isProbabilityMeasure_uniformBallMeasure (c := c₂) hr₂.le
  let _ := isProbabilityMeasure_uniformBallMeasure (c := c₁) hr12.le
  by_cases hsub : Subsingleton E
  · have hc12 : c₂ = c₁ := Subsingleton.elim c₂ c₁
    have hm0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hball1 : Metric.ball c₂ r₂ = Set.univ := by
      ext x; simp [Metric.mem_ball, Subsingleton.elim x c₂, hr₂]
    have hball2 : Metric.ball c₁ (r₁ + r₂) = Set.univ := by
      ext x; simp [Metric.mem_ball, Subsingleton.elim x c₁, hr12]
    have heq : uniformBallMeasure c₂ r₂ = uniformBallMeasure c₁ (r₁ + r₂) := by
      rw [uniformBallMeasure_of_ne_zero hr₂.ne', uniformBallMeasure_of_ne_zero hr12.ne',
        hball1, hball2]
    rw [heq, InformationTheory.klDiv_self, hm0]; simp
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  let m := Module.finrank ℝ E
  let μ : Measure E := uniformBallMeasure c₂ r₂
  let ν : Measure E := uniformBallMeasure c₁ (r₁ + r₂)
  let c : ℝ := ((r₁ + r₂) / r₂) ^ m
  let S : Set E := Metric.ball c₂ r₂
  let B12 : Set E := Metric.ball c₁ (r₁ + r₂)
  have hc_ge_one : 1 ≤ c := one_le_pow₀ ((le_div_iff₀ hr₂).mpr (by linarith))
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge_one
  have hS_sub : S ⊆ B12 := fun x hx ↦ by
    simp only [S, B12, Metric.mem_ball, dist_eq_norm] at hx ⊢
    have htr := norm_add_le (x - c₂) (c₂ - c₁)
    rw [sub_add_sub_cancel] at htr; linarith
  have hc_vol : volume B12 = ENNReal.ofReal c * volume S := by
    dsimp only [B12, S, c, m]
    conv_lhs =>
      rw [← Measure.addHaar_closedBall_eq_addHaar_ball,
        show r₁ + r₂ = ((r₁ + r₂) / r₂) * r₂ by field_simp [hr₂.ne'],
        Measure.addHaar_closedBall_mul volume c₁ (by positivity) hr₂.le,
        Measure.addHaar_closedBall_eq_addHaar_ball]
    rw [Measure.addHaar_ball_center volume c₂]
  have hS_pos : volume S ≠ 0 := (Metric.measure_ball_pos volume c₂ hr₂).ne'
  have hS_top : volume S ≠ ∞ := measure_ball_lt_top.ne
  have hvol_ratio : (volume S)⁻¹ = ENNReal.ofReal c * (volume B12)⁻¹ := by
    rw [hc_vol, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hν_eq (T : Set E) (hT : T ⊆ B12) : ν T = (volume B12)⁻¹ * volume T := by
    rw [show ν T = uniformBallMeasure c₁ (r₁ + r₂) T from rfl,
      uniformBallMeasure_apply hr12.ne', ENNReal.div_eq_inv_mul,
      show Metric.ball c₁ (r₁ + r₂) = B12 from rfl, Set.inter_eq_right.mpr hT]
  have hμ_eq : μ = ν.withDensity (S.indicator fun _ ↦ ENNReal.ofReal c) := by
    ext A hA
    rw [withDensity_apply _ hA, setLIntegral_indicator measurableSet_ball, setLIntegral_const,
      show μ A = uniformBallMeasure c₂ r₂ A from rfl, uniformBallMeasure_apply hr₂.ne',
      ENNReal.div_eq_inv_mul, show Metric.ball c₂ r₂ = S from rfl, hvol_ratio, mul_assoc,
      hν_eq (S ∩ A) (Set.inter_subset_left.trans hS_sub), Set.inter_comm S A]
  have hνS : ν S = ENNReal.ofReal c⁻¹ := by
    rw [hν_eq S hS_sub, hc_vol, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_assoc, ENNReal.inv_mul_cancel hS_pos hS_top, mul_one,
      ← ENNReal.ofReal_inv_of_pos hc_pos]
  have hνSc : ν Sᶜ = ENNReal.ofReal (1 - c⁻¹) := by
    rw [measure_compl measurableSet_ball (measure_ne_top ν S), measure_univ, hνS,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (inv_nonneg.mpr hc_pos.le)]
  have hμ_ac : μ ≪ ν := hμ_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn_kl : (fun x ↦ ENNReal.ofReal (InformationTheory.klFun (μ.rnDeriv ν x).toReal)) =ᵐ[ν]
      (S.indicator (fun _ ↦ ENNReal.ofReal (InformationTheory.klFun c)) +
        Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
    filter_upwards [hμ_eq ▸ Measure.rnDeriv_withDensity ν (measurable_const.indicator
      measurableSet_ball)] with x hx
    by_cases hxs : x ∈ S
    · simp [S, hx, hxs, ENNReal.toReal_ofReal hc_pos.le]
    · simp [S, hx, hxs, InformationTheory.klFun_zero]
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hμ_ac, lintegral_congr_ae hrn_kl]
  simp_rw [Pi.add_apply]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_ball),
    lintegral_indicator measurableSet_ball, setLIntegral_const,
    lintegral_indicator measurableSet_ball.compl, setLIntegral_const, one_mul, hνS, hνSc,
    ← ENNReal.ofReal_mul (InformationTheory.klFun_nonneg hc_pos.le),
    ← ENNReal.ofReal_add (mul_nonneg (InformationTheory.klFun_nonneg hc_pos.le)
      (inv_nonneg.mpr hc_pos.le)) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc_ge_one)),
    InformationTheory.klFun_apply, show (c * Real.log c + 1 - c) * c⁻¹ + (1 - c⁻¹) = Real.log c
      by field_simp [hc_pos.ne']; ring,
    show Real.log c = (m : ℝ) * Real.log ((r₁ + r₂) / r₂) by dsimp only [c]; rw [Real.log_pow]]

/-- **KL divergence of a shifted uniform ball distribution** `(uniformBallMeasure 0 r₂).map (· + y)`
against `uniformBallMeasure 0 (r₁ + r₂)`. -/
theorem klDiv_uniformBallMeasure_map_add_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) {y : E} (hy : ‖y‖ ≤ r₁) :
    InformationTheory.klDiv ((uniformBallMeasure (0 : E) r₂).map (· + y))
        (uniformBallMeasure (0 : E) (r₁ + r₂)) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * Real.log ((r₁ + r₂) / r₂)) := by
  rw [show (· + y : E → E) = (y + ·) from funext fun _ ↦ add_comm _ _,
    map_const_add_uniformBallMeasure, add_zero]
  exact klDiv_uniformBallMeasure_eq hr₁ hr₂ (by simpa using hy)

end UniformBallConcentration

/-! ### 2. Grønlund–Kamma–Larsen Gaussian Projection Tail Bounds -/
section GronlundGaussianProjection

private lemma measureReal_preimage_eq_of_hasLaw {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {Y : α → β} (hY : HasLaw Y ν μ)
    {s : Set β} (hs : MeasurableSet s) : μ.real (Y ⁻¹' s) = ν.real s := by
  rw [measureReal_def, measureReal_def, ← hY.map_eq,
    Measure.map_apply_of_aemeasurable hY.aemeasurable hs]

private lemma chiSquaredMeasure_ge_mul_le_exp {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 ≤ η) :
    (TauCeti.Probability.chiSquaredMeasure m).real (Ici ((1 + η) * (m : ℝ))) ≤
      Real.exp ((m : ℝ) * (Real.log (1 + η) - η) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let s := η / (2 * (1 + η))
  have hs_half : s < 2⁻¹ := by dsimp [s]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hint : Integrable (fun x : ℝ ↦ Real.exp (s * x))
      (TauCeti.Probability.chiSquaredMeasure m) := by
    have hmem : s ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure m) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hm_pos, mem_Iio]; linarith
    simpa [integrableExpSet] using hmem
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm_pos.le
  refine (measure_ge_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure m) (X := id)
    ((1 + η) * (m : ℝ)) (by dsimp [s]; positivity) hint).trans (le_of_eq ?_)
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hm_pos.le hs_half,
    show 1 - 2 * s = (1 + η)⁻¹ by dsimp [s]; field_simp; ring, Real.inv_rpow (by linarith),
    Real.rpow_neg (by linarith), inv_inv, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
  congr 1; dsimp only [s]; field_simp; ring

private lemma log_one_add_ge_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u ^ 2 / (1 + u)) u := fun u hu ↦ by
    have hu1 : (0 : ℝ) < 1 + u := by linarith [show 0 ≤ u from hu]
    convert (((hasDerivAt_id' u).const_add 1).log hu1.ne').sub
      ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)) using 1; field_simp; ring
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu ↦ by have hu' : 0 ≤ u := interior_subset hu; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [g, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at hle; linarith

private lemma neg_sub_log_one_add_div_two_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -(t - Real.log (1 + t)) / 2 ≤ -(t ^ 2) / 7 := by
  let g : ℝ → ℝ := fun u ↦ u - Real.log (1 + u) - 2 * u ^ 2 / 7
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u * (3 - 4 * u) / (7 * (1 + u))) u :=
    fun u hu ↦ by
      have hu1 : (0 : ℝ) < 1 + u := by linarith [show 0 ≤ u from hu]
      convert ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).const_add 1).log hu1.ne')).sub
        ((((hasDerivAt_id' u).pow 2).const_mul 2).div_const 7) using 1; field_simp; ring
  have hpos_g : 0 ≤ g t := by
    by_cases ht34 : t ≤ 3 / 4
    · have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (3 / 4))
        (fun u hu ↦ (hderiv u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hderiv u (interior_subset hu).1).hasDerivWithinAt)
        (fun u hu ↦ div_nonneg (mul_nonneg (interior_subset hu).1
          (by linarith [(interior_subset hu).2])) (by linarith [(interior_subset hu).1]))
        ⟨le_rfl, by norm_num⟩ ⟨ht0, ht34⟩ ht0
      linarith [show g 0 = 0 by simp [g]]
    · have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (3 / 4 : ℝ) 1)
        (fun u hu ↦ (hderiv u (le_trans (by norm_num) hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hderiv u (le_trans (by norm_num) (interior_subset hu).1)).hasDerivWithinAt)
        (fun u hu ↦ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (by linarith [(interior_subset hu).1]) (by linarith [(interior_subset hu).1]))
          (by linarith [(interior_subset hu).1]))
        ⟨le_of_not_ge ht34, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
      linarith [show 0 ≤ g 1 by dsimp only [g]; linarith [Real.log_two_lt_d9]]
  dsimp only [g] at hpos_g; linarith

private lemma gronlund_exponent_le {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    -(t / (2 * (1 + t))) * (t + 2 * p - 1) -
        (1 / 2 : ℝ) * Real.log (1 - 2 * (t / (2 * (1 + t))) * p) -
        (1 / 2 : ℝ) * Real.log (1 + 2 * (t / (2 * (1 + t))) * (1 - p)) ≤ -(t ^ 2) / 7 := by
  let s := t / (2 * (1 + t))
  change -s * (t + 2 * p - 1) - (1 / 2 : ℝ) * Real.log (1 - 2 * s * p) -
      (1 / 2 : ℝ) * Real.log (1 + 2 * s * (1 - p)) ≤ -(t ^ 2) / 7
  have hs0 : 0 ≤ s := div_nonneg ht0 (by positivity)
  have h2s : 2 * s ≤ 1 / 2 := by
    dsimp [s]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  let f : ℝ → ℝ := fun q ↦ -s * (t + 2 * q - 1) - (1 / 2 : ℝ) * Real.log (1 - 2 * s * q) -
    (1 / 2 : ℝ) * Real.log (1 + 2 * s * (1 - q))
  let f' : ℝ → ℝ := fun q ↦ -2 * s + s / (1 - 2 * s * q) + s / (1 + 2 * s * (1 - q))
  have hpos1 : ∀ q ∈ Icc (0 : ℝ) 1, 0 < 1 - 2 * s * q := fun q hq ↦ by nlinarith [hq.1, hq.2]
  have hpos2 : ∀ q ∈ Icc (0 : ℝ) 1, 0 < 1 + 2 * s * (1 - q) := fun q hq ↦ by nlinarith [hq.1, hq.2]
  have hderiv : ∀ q ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' q) q := fun q hq ↦ by
    convert (((((hasDerivAt_id' q).const_mul 2).const_add (t - 1)).const_mul (-s)).sub
      (((((hasDerivAt_id' q).const_mul (2 * s)).const_sub 1).log
        (hpos1 q hq).ne').const_mul (1 / 2 : ℝ))).sub
      ((((((hasDerivAt_id' q).const_sub 1).const_mul (2 * s)).const_add 1).log
        (hpos2 q hq).ne').const_mul (1 / 2 : ℝ)) |>.congr_deriv ?_ using 1
    · ext x; simp only [Pi.sub_apply]; dsimp only [f]; ring
    · dsimp only [f']; field_simp [(hpos1 q hq).ne', (hpos2 q hq).ne']; ring
  have hmono : MonotoneOn f' (Icc 0 1) := fun q₁ _ q₂ hq₂ hq ↦ by
    have hp₁ := hpos1 q₂ hq₂; have hp₂ := hpos2 q₂ hq₂; dsimp only [f']
    have : 1 - 2 * s * q₂ ≤ 1 - 2 * s * q₁ := by nlinarith
    have : 1 + 2 * s * (1 - q₂) ≤ 1 + 2 * s * (1 - q₁) := by nlinarith
    gcongr
  have hle_max : f p ≤ max (f 0) (f 1) := by
    by_cases hp0' : p = 0; · subst hp0'; exact le_max_left _ _
    by_cases hp1' : p = 1; · subst hp1'; exact le_max_right _ _
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp0')
    have hp_lt : p < 1 := lt_of_le_of_ne hp1 hp1'
    by_contra hgt; rw [not_le, max_lt_iff] at hgt
    have hmvt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
        ∃ c ∈ Ioo a b, f' c = (f b - f a) / (b - a) := exists_hasDerivAt_eq_slope f f' hab
      (fun x hx ↦ (hderiv x ⟨ha.trans hx.1, hx.2.trans hb⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩)
    obtain ⟨c₁, hc₁, hs₁⟩ := hmvt le_rfl hp_lt.le hp_pos
    obtain ⟨c₂, hc₂, hs₂⟩ := hmvt hp_pos.le le_rfl hp_lt
    linarith [hmono ⟨hc₁.1.le, hc₁.2.le.trans hp_lt.le⟩ ⟨hp_pos.le.trans hc₂.1.le, hc₂.2.le⟩
      (hc₁.2.trans hc₂.1).le, show 0 < f' c₁ from hs₁ ▸ div_pos (sub_pos.mpr hgt.1)
      (sub_pos.mpr hp_pos), show f' c₂ < 0 from hs₂ ▸ div_neg_of_neg_of_pos (sub_neg.mpr hgt.2)
      (sub_pos.mpr hp_lt)]
  have hf0 : f 0 ≤ -(t ^ 2) / 7 := by
    have hlog := log_one_add_ge_sub_sq_div_two (mul_nonneg zero_le_two hs0)
    have hcalc : -s * (t - 1) - (1 / 2 : ℝ) * (2 * s - (2 * s) ^ 2 / 2) =
        -(t ^ 2 * (1 + 2 * t)) / (4 * (1 + t) ^ 2) := by dsimp [s]; field_simp; ring
    have hcmp : -(t ^ 2 * (1 + 2 * t)) / (4 * (1 + t) ^ 2) ≤ -(t ^ 2) / 7 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 ≤ 3 + 6 * t - 4 * t ^ 2 by nlinarith, sq_nonneg t]
    linarith [show f 0 = -s * (t - 1) - (1 / 2 : ℝ) * Real.log (1 + 2 * s) by dsimp [f]; simp]
  have hf1 : f 1 ≤ -(t ^ 2) / 7 := by
    have hfeq : f 1 = -(t - Real.log (1 + t)) / 2 := by
      have h12s : 1 - 2 * s = (1 + t)⁻¹ := by dsimp [s]; field_simp; ring
      have hst : -s * (t + 1) = -t / 2 := by dsimp [s]; field_simp; ring
      dsimp only [f]; rw [mul_one, mul_one, sub_self, mul_zero, add_zero, Real.log_one, mul_zero,
        sub_zero, h12s, Real.log_inv, show t + 2 - 1 = t + 1 by ring, hst]; ring
    exact hfeq ▸ neg_sub_log_one_add_div_two_le ht0 ht1
  exact hle_max.trans (max_le hf0 hf1)

/-- **Grønlund–Kamma–Larsen upper squared-norm tail bound** for `gaussianProjectionLinearMap`. -/
theorem measureReal_norm_sq_gaussianProjectionLinearMap_ge_le {m n : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc : 1 ≤ c) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    (jlGaussianMatrixMeasure m n).real
        {G | c ^ 2 * ‖v‖ ^ 2 ≤ ‖gaussianProjectionLinearMap G v‖ ^ 2} ≤
      2 * Real.exp (-(21 / 100 : ℝ) * (m : ℝ) * (c ^ 2 - 1 - 2 * Real.log c)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v; have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv_pos.ne']
  let Y : (Fin m → Fin n → ℝ) → ℝ := fun G ↦ ∑ i : Fin m, (∑ j : Fin n, G i j * u j) ^ 2
  have hscale (G : Fin m → Fin n → ℝ) :
      ‖gaussianProjectionLinearMap G v‖ ^ 2 = ‖v‖ ^ 2 * (Y G / (m : ℝ)) := by
    conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, hv_pos.ne']]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le, mul_pow,
      norm_sq_gaussianProjectionLinearMap G u]
  have hset : {G | c ^ 2 * ‖v‖ ^ 2 ≤ ‖gaussianProjectionLinearMap G v‖ ^ 2} =
      Y ⁻¹' Ici ((1 + (c ^ 2 - 1)) * (m : ℝ)) := by
    ext G; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ici, hscale G, add_sub_cancel]
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    exact ⟨fun h ↦ (le_div_iff₀ hm_pos).mp (by nlinarith), fun h ↦ by
      have h' := (le_div_iff₀ hm_pos).mpr h; nlinarith⟩
  rw [hset, measureReal_preimage_eq_of_hasLaw (hasLaw_sum_sq_gaussianMatrixMeasure hu)
    measurableSet_Ici]
  refine (chiSquaredMeasure_ge_mul_le_exp hm (by nlinarith : 0 ≤ c ^ 2 - 1)).trans ?_
  have hlog2 : Real.log (c ^ 2) = 2 * Real.log c := by rw [Real.log_pow]; norm_num
  have hD : 0 ≤ (m : ℝ) * (c ^ 2 - 1 - 2 * Real.log c) := mul_nonneg hm_pos.le (by
    linarith [Real.log_le_sub_one_of_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hc)), hlog2])
  rw [show Real.log (1 + (c ^ 2 - 1)) = 2 * Real.log c by rw [add_sub_cancel, hlog2]]
  exact (Real.exp_le_exp.mpr (by linarith)).trans (le_mul_of_one_le_left (Real.exp_pos _).le
    one_le_two)

/-- **Grønlund–Kamma–Larsen upper norm tail bound** for `gaussianProjectionLinearMap`. -/
theorem measureReal_norm_gaussianProjectionLinearMap_ge_le {m n : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc : 1 ≤ c) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    (jlGaussianMatrixMeasure m n).real {G | c * ‖v‖ ≤ ‖gaussianProjectionLinearMap G v‖} ≤
      2 * Real.exp (-(21 / 100 : ℝ) * (m : ℝ) * (c ^ 2 - 1 - 2 * Real.log c)) :=
  (measureReal_mono fun _ hG ↦ by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ c * ‖v‖) hG 2).trans
    (measureReal_norm_sq_gaussianProjectionLinearMap_ge_le hm hc hv)

/-- **Grønlund–Kamma–Larsen strict upper norm tail bound** for all vectors `v`. -/
theorem measureReal_norm_gaussianProjectionLinearMap_gt_le {m n : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc : 1 ≤ c) (v : EuclideanSpace ℝ (Fin n)) :
    (jlGaussianMatrixMeasure m n).real {G | c * ‖v‖ < ‖gaussianProjectionLinearMap G v‖} ≤
      2 * Real.exp (-(21 / 100 : ℝ) * (m : ℝ) * (c ^ 2 - 1 - 2 * Real.log c)) := by
  by_cases hv : v = 0
  · subst hv; rw [show {G : Fin m → Fin n → ℝ | c * ‖(0 : EuclideanSpace ℝ (Fin n))‖ <
      ‖gaussianProjectionLinearMap G 0‖} = ∅ by ext G; simp, measureReal_empty]; positivity
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
      (measureReal_norm_gaussianProjectionLinearMap_ge_le hm hc hv)

private lemma hasLaw_gaussian_inner_pair {m n : ℕ} {e₀ e₁ : EuclideanSpace ℝ (Fin n)}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : @inner ℝ _ _ e₀ e₁ = 0) :
    HasLaw (fun (G : Fin m → Fin n → ℝ) (q : Fin m × Fin 2) ↦
        ∑ j : Fin n, G q.1 j * (if q.2 = 0 then e₀ j else e₁ j))
      (Measure.pi fun _ : Fin m × Fin 2 ↦ gaussianReal (0 : ℝ) 1)
      (jlGaussianMatrixMeasure m n) := by
  let ψ : (Fin n → ℝ) → (Fin 2 → ℝ) :=
    fun g k ↦ ∑ j : Fin n, g j * (if k = 0 then e₀ j else e₁ j)
  have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ (measurable_pi_apply _).mul measurable_const
  have hrow : (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1).map ψ =
      Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1 := by
    let L : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j ↦ if k = 0 then e₀ j else e₁ j
    have hsq (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) : ∑ j : Fin n, v j * v j = 1 := by
      have h := real_inner_self_eq_norm_sq v; rw [PiLp.inner_apply, hv, one_pow] at h
      simpa [sq] using h
    have hLL : L * (1 : Matrix (Fin n) (Fin n) ℝ) * L.transpose = 1 := by
      ext k l; simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, L, Matrix.of_apply]
      fin_cases k <;> fin_cases l <;> simp [hsq e₀ he₀, hsq e₁ he₁,
        show ∑ j, e₀ j * e₁ j = 0 from by simpa [PiLp.inner_apply, mul_comm] using horth,
        show ∑ j, e₁ j * e₀ j = 0 from by simpa [PiLp.inner_apply] using horth]
    have hofLp := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ))
      (TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one L 0)
    simp only [map_zero, add_zero, hLL, TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
      at hofLp
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at hofLp
    have hleft : ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ∘
        (fun x ↦ L.toEuclideanLin x)) ∘ WithLp.toLp 2 = ψ := by
      ext g k; simp only [Function.comp_apply, show (L.toEuclideanLin (WithLp.toLp 2 g)).ofLp =
        L.mulVec g by simp [Matrix.toLin'_apply], Matrix.mulVec, dotProduct, L, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simpa [hleft, show ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ∘
      WithLp.toLp 2) = id from rfl] using hofLp
  have hmeas_u : Measurable (Function.uncurry : (Fin m → Fin 2 → ℝ) → Fin m × Fin 2 → ℝ) :=
    (MeasurableEquiv.curry (Fin m) (Fin 2) ℝ).symm.measurable
  have hrows_meas : Measurable (fun (G : Fin m → Fin n → ℝ) i ↦ ψ (G i)) :=
    measurable_pi_iff.mpr fun i ↦ hψ_meas.comp (measurable_pi_apply i)
  refine ⟨(measurable_pi_iff.mpr fun q ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp (measurable_pi_apply q.1)).mul measurable_const).aemeasurable,
    ?_⟩
  rw [show (fun (G : Fin m → Fin n → ℝ) (q : Fin m × Fin 2) ↦ ψ (G q.1) q.2) =
      Function.uncurry ∘ (fun G i ↦ ψ (G i)) from rfl, ← Measure.map_map hmeas_u hrows_meas,
    jlGaussianMatrixMeasure_def, Measure.pi_map_pi (fun _ ↦ hψ_meas.aemeasurable)]
  simp_rw [hrow]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas_u (MeasurableSet.univ_pi hs),
    show Function.uncurry ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin m ↦ Set.univ.pi fun j : Fin 2 ↦ s (i, j) by
      ext f; simp [Set.mem_pi, Prod.forall]]
  simp_rw [Measure.pi_pi, Fintype.prod_prod_type]

private lemma measureReal_inner_gaussianProjection_sub_unit_nondeg_ge_le {m n : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (ha : x + y ≠ 0) (hb : x - y ≠ 0) :
    (jlGaussianMatrixMeasure m n).real {G | t ≤ @inner ℝ _ _ (gaussianProjectionLinearMap G x)
        (gaussianProjectionLinearMap G y) - @inner ℝ _ _ x y} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 7) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let φ (G : Fin m → Fin n → ℝ) := gaussianProjectionLinearMap G
  let a := x + y; let b := x - y; let e₀ := ‖a‖⁻¹ • a; let e₁ := ‖b‖⁻¹ • b
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha; have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, ha_pos.ne']
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, norm_smul, hb_pos.ne']
  have horth : @inner ℝ _ _ e₀ e₁ = 0 := by
    have hab : @inner ℝ _ _ a b = 0 := by
      dsimp only [a, b]; rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y, hx, hy, real_inner_comm y x]
      ring
    simp [e₀, e₁, real_inner_smul_left, real_inner_smul_right, hab]
  let p : ℝ := ‖a‖ ^ 2 / 4
  have h1 := norm_add_sq_real x y; have h2 := norm_sub_sq_real x y; rw [hx, hy] at h1 h2
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by dsimp [p]; linarith [sq_nonneg ‖b‖]
  have hxy_eq : @inner ℝ _ _ x y = 2 * p - 1 := by dsimp only [p, a, b] at h1 h2 ⊢; linarith
  let w : Fin m × Fin 2 → ℝ := fun q ↦ if q.2 = 0 then p else -(1 - p)
  let Φ : (Fin m → Fin n → ℝ) → (Fin m × Fin 2 → ℝ) :=
    fun G q ↦ ∑ j : Fin n, G q.1 j * (if q.2 = 0 then e₀ j else e₁ j)
  let Q : (Fin m × Fin 2 → ℝ) → ℝ := fun c ↦ ∑ q : Fin m × Fin 2, w q * c q ^ 2
  have hinner_id (G : Fin m → Fin n → ℝ) : @inner ℝ _ _ (φ G x) (φ G y) = Q (Φ G) / (m : ℝ) := by
    have hpol_G : 4 * @inner ℝ _ _ (φ G x) (φ G y) = ‖φ G a‖ ^ 2 - ‖φ G b‖ ^ 2 := by
      rw [← (map_add _ x y).symm, ← (map_sub _ x y).symm]
      linarith [norm_add_sq_real (φ G x) (φ G y), norm_sub_sq_real (φ G x) (φ G y)]
    have hproj (v e : EuclideanSpace ℝ (Fin n)) (hv : 0 < ‖v‖) (hve : v = ‖v‖ • e) (k : Fin 2)
        (hk : ∀ i : Fin m, Φ G (i, k) = ∑ j : Fin n, G i j * e j) :
        ‖φ G v‖ ^ 2 = ‖v‖ ^ 2 * ((∑ i : Fin m, (Φ G (i, k)) ^ 2) / (m : ℝ)) := by
      conv_lhs => rw [hve]
      rw [map_smul, norm_smul, Real.norm_of_nonneg hv.le, mul_pow,
        norm_sq_gaussianProjectionLinearMap G e]; simp_rw [hk]
    have hφa := hproj a e₀ ha_pos (by simp [e₀, smul_smul, ha_pos.ne']) 0 (fun _ ↦ by simp [Φ])
    have hφb := hproj b e₁ hb_pos (by simp [e₁, smul_smul, hb_pos.ne']) 1 (fun _ ↦ by simp [Φ])
    have hQ_eq : Q (Φ G) = p * ∑ i : Fin m, (Φ G (i, 0)) ^ 2 -
        (1 - p) * ∑ i : Fin m, (Φ G (i, 1)) ^ 2 := by
      dsimp only [Q]; rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, w, ↓reduceIte,
        one_ne_zero, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    linarith [show 4 * (Q (Φ G) / (m : ℝ)) = ‖φ G a‖ ^ 2 - ‖φ G b‖ ^ 2 by
      rw [hQ_eq, hφa, hφb, show ‖a‖ ^ 2 = 4 * p by dsimp [p]; ring,
        show ‖b‖ ^ 2 = 4 * (1 - p) by dsimp [a, b, p] at h1 h2 ⊢; linarith]; ring]
  have hset : {G : Fin m → Fin n → ℝ | t ≤ @inner ℝ _ _ (φ G x) (φ G y) - @inner ℝ _ _ x y} =
      Φ ⁻¹' {c | (m : ℝ) * (t + 2 * p - 1) ≤ Q c} := by
    ext G; simp only [Set.mem_ofPred_eq, mem_preimage, hinner_id G, hxy_eq,
      le_sub_iff_add_le, le_div_iff₀ hm_pos]; constructor <;> intro h <;> linarith
  let γ := Measure.pi fun _ : Fin m × Fin 2 ↦ gaussianReal (0 : ℝ) 1
  have hQ_meas : MeasurableSet {c : Fin m × Fin 2 → ℝ | (m : ℝ) * (t + 2 * p - 1) ≤ Q c} :=
    measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun q _ ↦
      measurable_const.mul ((measurable_pi_apply q).pow_const 2))
  rw [hset, measureReal_preimage_eq_of_hasLaw (hasLaw_gaussian_inner_pair he₀ he₁ horth) hQ_meas]
  let s := t / (2 * (1 + t))
  have hs0 : 0 ≤ s := div_nonneg ht0 (by positivity)
  have h2s : 2 * s ≤ 1 / 2 := by
    dsimp [s]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hw_lt : ∀ q : Fin m × Fin 2, 2 * s * w q < 1 := fun q ↦ by
    dsimp [w]; split_ifs <;> nlinarith
  have hint : Integrable (fun c : Fin m × Fin 2 → ℝ ↦ Real.exp (s * Q c)) γ := by
    simpa [integrableExpSet, Q] using
      (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w s).mpr hw_lt
  refine (measure_ge_le_exp_mul_mgf (μ := γ) (X := Q) ((m : ℝ) * (t + 2 * p - 1)) hs0
    hint).trans ?_
  have hpos_p : 0 < 1 - 2 * s * p := by nlinarith
  have hpos_q : 0 < 1 + 2 * s * (1 - p) := by nlinarith
  have hprod_eq : ∏ q : Fin m × Fin 2, (1 - 2 * s * w q) ^ (-1 / 2 : ℝ) = Real.exp ((m : ℝ) *
      (-(1 / 2 : ℝ) * Real.log (1 - 2 * s * p) -
        (1 / 2 : ℝ) * Real.log (1 + 2 * s * (1 - p)))) := by
    rw [Fintype.prod_prod_type]; simp only [Fin.prod_univ_two, w, ↓reduceIte, one_ne_zero, mul_neg,
      sub_neg_eq_add, Finset.prod_const, Finset.card_fin]
    rw [mul_pow, Real.rpow_def_of_pos hpos_p, Real.rpow_def_of_pos hpos_q,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hw_lt, hprod_eq, ← Real.exp_add]
  have hexp := mul_le_mul_of_nonneg_left (gronlund_exponent_le ht0 ht1 hp0 hp1) hm_pos.le
  exact Real.exp_le_exp.mpr (by linarith)

private lemma measureReal_inner_gaussianProjection_sub_unit_ge_le {m n : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (jlGaussianMatrixMeasure m n).real {G | t ≤ @inner ℝ _ _ (gaussianProjectionLinearMap G x)
        (gaussianProjectionLinearMap G y) - @inner ℝ _ _ x y} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 7) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Y : (Fin m → Fin n → ℝ) → ℝ := fun G ↦ ∑ i : Fin m, (∑ j : Fin n, G i j * x j) ^ 2
  let φ (G : Fin m → Fin n → ℝ) := gaussianProjectionLinearMap G
  by_cases ha : x + y = 0
  · have hyx : y = -x := eq_neg_of_add_eq_zero_right ha; subst y
    rw [show {G : Fin m → Fin n → ℝ | t ≤ @inner ℝ _ _ (φ G x) (φ G (-x)) - @inner ℝ _ _ x (-x)} =
        Y ⁻¹' Iic ((1 - t) * (m : ℝ)) by
      ext G; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic, map_neg, inner_neg_right,
        real_inner_self_eq_norm_sq, hx, one_pow, φ, norm_sq_gaussianProjectionLinearMap G x]
      dsimp only [Y]; rw [← div_le_iff₀ hm_pos]; constructor <;> intro h <;> linarith,
      measureReal_preimage_eq_of_hasLaw (hasLaw_sum_sq_gaussianMatrixMeasure hx) measurableSet_Iic]
    rcases ht1.eq_or_lt with rfl | ht1'
    · have hzero : TauCeti.Probability.chiSquaredMeasure (m : ℝ) (Iic (0 : ℝ)) = 0 := by
        simpa [Iic_def, not_lt] using
          ae_iff.mp (TauCeti.Probability.ae_pos_chiSquaredMeasure hm_pos)
      rw [sub_self, zero_mul, measureReal_def, hzero, ENNReal.toReal_zero]; positivity
    · exact (chiSquaredMeasure_le_le_exp_sq hm_pos.le ht0 ht1').trans
        (Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ (m : ℝ) * t ^ 2 by positivity]))
  by_cases hb : x - y = 0
  · have hyx : y = x := (sub_eq_zero.mp hb).symm; subst y
    rw [show {G : Fin m → Fin n → ℝ | t ≤ @inner ℝ _ _ (φ G x) (φ G x) - @inner ℝ _ _ x x} =
        Y ⁻¹' Ici ((1 + t) * (m : ℝ)) by
      ext G; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ici, real_inner_self_eq_norm_sq, hx,
        one_pow, φ, norm_sq_gaussianProjectionLinearMap G x]
      dsimp only [Y]; rw [← le_div_iff₀ hm_pos]; constructor <;> intro h <;> linarith,
      measureReal_preimage_eq_of_hasLaw (hasLaw_sum_sq_gaussianMatrixMeasure hx) measurableSet_Ici]
    refine (chiSquaredMeasure_ge_mul_le_exp hm ht0).trans (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left (neg_sub_log_one_add_div_two_le ht0 ht1) hm_pos.le]
  · exact measureReal_inner_gaussianProjection_sub_unit_nondeg_ge_le hm ht0 ht1 hx hy ha hb

/-- **Grønlund–Kamma–Larsen full-range inner-product concentration inequality**. -/
theorem measureReal_inner_gaussianProjectionLinearMap_sub_ge_le {m n : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (jlGaussianMatrixMeasure m n).real {G | t * ‖u‖ * ‖v‖ ≤ |@inner ℝ _ _
        (gaussianProjectionLinearMap G u) (gaussianProjectionLinearMap G v) - @inner ℝ _ _ u v|} ≤
      4 * Real.exp (-(m : ℝ) * t ^ 2 / 7) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x := ‖u‖⁻¹ • u; let y := ‖v‖⁻¹ • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, hu_pos.ne']
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, hv_pos.ne']
  have huv : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hv_pos
  let φ (G : Fin m → Fin n → ℝ) := gaussianProjectionLinearMap G
  have hscale (G : Fin m → Fin n → ℝ) :
      |@inner ℝ _ _ (φ G u) (φ G v) - @inner ℝ _ _ u v| =
        (‖u‖ * ‖v‖) * |@inner ℝ _ _ (φ G x) (φ G y) - @inner ℝ _ _ x y| := by
    rw [show @inner ℝ _ _ (φ G x) (φ G y) = (‖u‖ * ‖v‖)⁻¹ * @inner ℝ _ _ (φ G u) (φ G v) by
        dsimp only [x, y]; rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring,
      show @inner ℝ _ _ x y = (‖u‖ * ‖v‖)⁻¹ * @inner ℝ _ _ u v by
        dsimp only [x, y]; rw [real_inner_smul_left, real_inner_smul_right]; ring,
      ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr huv), ← mul_assoc, mul_inv_cancel₀ huv.ne',
      one_mul]
  rw [show {G : Fin m → Fin n → ℝ | t * ‖u‖ * ‖v‖ ≤ |@inner ℝ _ _ (φ G u) (φ G v) -
      @inner ℝ _ _ u v|} = {G | t ≤ |@inner ℝ _ _ (φ G x) (φ G y) - @inner ℝ _ _ x y|} by
    ext G; simp only [Set.mem_ofPred_eq, hscale G]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by
      nlinarith⟩]
  have h1 := measureReal_inner_gaussianProjection_sub_unit_ge_le hm ht0 ht1 hx hy
  have h2 : (jlGaussianMatrixMeasure m n).real
      {G | t ≤ -(@inner ℝ _ _ (φ G x) (φ G y) - @inner ℝ _ _ x y)} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 7) := by
    rw [show {G | t ≤ -(@inner ℝ _ _ (φ G x) (φ G y) - @inner ℝ _ _ x y)} =
      {G | t ≤ @inner ℝ _ _ (φ G x) (φ G (-y)) - @inner ℝ _ _ x (-y)} by
      ext G; simp only [Set.mem_ofPred_eq, map_neg, inner_neg_right]; ring_nf]
    exact measureReal_inner_gaussianProjection_sub_unit_ge_le hm ht0 ht1 hx (by simpa using hy)
  linarith [TauCeti.measureReal_le_abs_le_add.trans (add_le_add h1 h2),
    Real.exp_pos (-(m : ℝ) * t ^ 2 / 7)]

end GronlundGaussianProjection

/-! ### 3. Non-Vacuity Witnesses -/
section NonVacuousWitnesses

/-- Concrete intended-domain non-vacuity witness for `TauCeti.Probability.uniformBallMeasure`
(`Fin 2`, `r = 1`). -/
theorem exists_uniformBallMeasure_nonvacuous_witness :
    ∃ (r : ℝ) (u y : EuclideanSpace ℝ (Fin 2)),
      0 < r ∧ u ≠ 0 ∧ ‖y‖ ≤ r ∧
        (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) r).real
          {x | r ≤ |@inner ℝ _ _ x u|} < 1 ∧
        0 < InformationTheory.klDiv ((uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) r).map
          (· + y)) (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) (r + r)) ∧
        InformationTheory.klDiv ((uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) r).map
          (· + y)) (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) (r + r)) < ⊤ := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congrFun (congrArg WithLp.ofLp h) 0
  have hun : ‖u‖ = 1 := by simp [u]
  refine ⟨1, u, u, zero_lt_one, hu, hun.le, ?_, ?_, ?_⟩
  · refine (uniformBallMeasure_measureReal_abs_inner_ge_le zero_lt_one hu zero_le_one).trans_lt ?_
    rw [hun, finrank_euclideanSpace_fin,
      show -(((↑(2 : ℕ) : ℝ) + 1) * 1 ^ 2) / (2 * 1 ^ 2 * 1 ^ 2) = -(3 / 2 : ℝ) by norm_num,
      Real.exp_neg, ← div_eq_mul_inv]
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    exact (div_lt_one (Real.exp_pos _)).mpr (hexp.trans_le (Real.exp_le_exp.mpr (by norm_num)))
  all_goals rw [klDiv_uniformBallMeasure_map_add_right zero_le_one zero_lt_one hun.le,
    finrank_euclideanSpace_fin]
  · exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  · exact ENNReal.ofReal_lt_top

/-- Concrete intended-domain non-vacuity witness for Grønlund's inner-product tail bound
(`Fin 3`, projecting `e₀` and `e₀ + e₁`, `t = 1 / 2`). -/
theorem exists_gaussianProjection_inner_nonvacuous_witness :
    ∃ (m : ℕ) (u v : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      1 ≤ m ∧ 0 ≤ t ∧ t ≤ 1 ∧ u ≠ 0 ∧ v ≠ 0 ∧
        (jlGaussianMatrixMeasure m 3).real {G | t * ‖u‖ * ‖v‖ ≤ |@inner ℝ _ _
          (gaussianProjectionLinearMap G u) (gaussianProjectionLinearMap G v) - @inner ℝ _ _ u v|}
          < 1 ∧ ∃ G : Fin m → Fin 3 → ℝ, |@inner ℝ _ _ (gaussianProjectionLinearMap G u)
            (gaussianProjectionLinearMap G v) - @inner ℝ _ _ u v| < t * ‖u‖ * ‖v‖ := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congrFun (congrArg WithLp.ofLp h) 0
  have hv : v ≠ 0 := fun h ↦ by have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [v] at h0
  let φ (G : Fin 60 → Fin 3 → ℝ) := gaussianProjectionLinearMap G
  have hlt1 : (jlGaussianMatrixMeasure 60 3).real {G | (1 / 2 : ℝ) * ‖u‖ * ‖v‖ ≤
      |@inner ℝ _ _ (φ G u) (φ G v) - @inner ℝ _ _ u v|} < 1 := by
    refine (measureReal_inner_gaussianProjectionLinearMap_sub_ge_le (m := 60) (by decide)
      (by norm_num) (by norm_num) hu hv).trans_lt ?_
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = ↑(2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]; nlinarith
    rw [show -(↑(60 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 / 7 = -((60 : ℝ) * (1 / 2 : ℝ) ^ 2 / 7) by
      norm_num, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr (hexp2.trans_le (Real.exp_le_exp.mpr (by norm_num)))
  refine ⟨60, u, v, 1 / 2, by decide, by norm_num, by norm_num, hu, hv, hlt1, ?_⟩
  by_contra h; push Not at h
  rw [show {G : Fin 60 → Fin 3 → ℝ | (1 / 2 : ℝ) * ‖u‖ * ‖v‖ ≤
      |@inner ℝ _ _ (φ G u) (φ G v) - @inner ℝ _ _ u v|} =
      Set.univ from Set.eq_univ_of_forall h, probReal_univ] at hlt1
  exact lt_irrefl 1 hlt1

end NonVacuousWitnesses

end ProbabilityTheory
