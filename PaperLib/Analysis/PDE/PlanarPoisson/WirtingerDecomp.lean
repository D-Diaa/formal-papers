/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PlanarPoisson.GreenDisk
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Pompeiu.Newtonian
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Interior Poisson Regularity and Complex Wirtinger Green Decomposition

This module proves interior `C²` regularity and Poisson's equation `-Δ v = f` on `ball 0 1 \ {0}`
for `PaperLib.PDE.PlanarPoisson.greenPotentialUnitDisk`, establishes the unit-disk Green–Poisson
representation, and derives the complex Wirtinger Green decomposition with an isolated logarithmic
pole at the origin and explicit `C^m` Cauchy derivative bounds on the holomorphic remainder.

## Main declarations

* `PaperLib.PDE.PlanarPoisson.contDiffAt_greenPotentialUnitDisk`,
  `PaperLib.PDE.PlanarPoisson.laplacian_greenPotentialUnitDisk`: interior `C²` regularity and
  `-Δ v = f` on `ball 0 1 \ {0}` for `f ∈ L^p(B_1)` (`1 < p`) with `f ∈ C¹(B_1 \ {0})`.
* `PaperLib.PDE.PlanarPoisson.eq_greenPotentialUnitDisk_add_planarPoissonIntegral`: Green–Poisson
  representation on the unit disk for solutions in `C⁰(closedBall 0 1) ∩ C²(ball 0 1 \ {0})`.
* `PaperLib.PDE.PlanarPoisson.greenWirtingerRemainderConst`,
  `PaperLib.PDE.PlanarPoisson.exists_holomorphic_wirtingerDeriv_unitDisk`: complex Wirtinger
  decomposition of `U z = U_reg z + 2 * γ * Real.log ‖z‖` with explicit `C^m` Cauchy bounds
  depending only on `m` and `r`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate Convolution ENNReal Real Topology

namespace PaperLib.PDE.PlanarPoisson

/-! ### Holomorphic lifts, interior `C²` Poisson regularity, and Wirtinger Green decomposition -/

private lemma norm_clog_le_of_bounds {w : ℂ} {a : ℝ} (ha : 0 < a) (hlo : a ≤ ‖w‖)
    (hhi : ‖w‖ ≤ 2) : ‖Complex.log w‖ ≤ |Real.log a| + Real.log 2 + Real.pi := by
  have hre : |Real.log ‖w‖| ≤ |Real.log a| + Real.log 2 := abs_le.mpr
    ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), neg_abs_le (Real.log a),
       Real.log_le_log ha hlo],
     (Real.log_le_log (lt_of_lt_of_le ha hlo) hhi).trans (by linarith [abs_nonneg (Real.log a)])⟩
  calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ |Real.log a| + Real.log 2 + Real.pi := by
        rw [Complex.log_re, Complex.log_im]; linarith [Complex.abs_arg_le_pi w]

private lemma aesm_ite_mul {g : ℂ → ℝ} {T : Set ℂ} {φ : ℂ → ℂ} (hT : MeasurableSet T)
    (hφ : ContinuousOn φ T) (hg : IntegrableOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable (fun w ↦ (by classical exact if w ∈ T then φ w else 0) * (g w : ℂ))
      (volume.restrict (ball (0 : ℂ) 1)) := by
  classical
  have hm1 : AEStronglyMeasurable (T.indicator φ) (volume.restrict (ball (0 : ℂ) 1)) :=
    ((aestronglyMeasurable_indicator_iff (μ := volume) hT).mpr
      (hφ.aestronglyMeasurable hT)).mono_measure Measure.restrict_le_self
  refine (hm1.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
    hg.aestronglyMeasurable)).congr (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ T <;> simp [Set.indicator, hw]

private lemma wirtingerDeriv_re_of_differentiableAt {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) :
    wirtingerDeriv (fun w ↦ ((F w).re : ℂ)) z 1 = (2 : ℂ)⁻¹ * deriv F z := by
  have hF_real : DifferentiableAt ℝ F z := hF.restrictScalars ℝ
  have hconj_F : DifferentiableAt ℝ (fun w ↦ conj (F w)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp z hF_real
  have hconj_w : wirtingerDeriv (fun w ↦ conj (F w)) z 1 = 0 := by
    have hanti : conjWirtingerDeriv F z 1 = 0 := by simp [hF.conjWirtingerDeriv_eq_zero]
    rw [wirtingerDeriv_apply, conjWirtingerDeriv_apply] at *
    have hfd : ∀ v : ℂ, fderiv ℝ (fun w ↦ conj (F w)) z v = conj (fderiv ℝ F z v) := fun v ↦
      DFunLike.congr_fun
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hF_real.hasFDerivAt).fderiv v
    rw [hfd 1, hfd (I • 1)]
    have h0 : fderiv ℝ F z 1 + I • fderiv ℝ F z (I • 1) = 0 := by simpa using hanti
    have h0re := congrArg Complex.re h0; have h0im := congrArg Complex.im h0
    apply Complex.ext <;> (simp at h0re h0im ⊢; linarith)
  have heq : (fun w ↦ ((F w).re : ℂ)) = (2 : ℝ)⁻¹ • (F + fun w ↦ conj (F w)) := by
    ext w; apply Complex.ext <;> simp; ring
  have hfe : ∀ v : ℂ, fderiv ℝ ((2 : ℝ)⁻¹ • (F + fun w ↦ conj (F w))) z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ F z v + fderiv ℝ (fun w ↦ conj (F w)) z v) := fun v ↦ by
    rw [((hF_real.hasFDerivAt.add hconj_F.hasFDerivAt).const_smul (2 : ℝ)⁻¹).fderiv]
    simp [Complex.real_smul, mul_add]
  rw [heq, wirtingerDeriv_apply, hfe 1, hfe (I • 1)]
  have hlin : (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ * (fderiv ℝ F z 1 + fderiv ℝ (fun w ↦ conj (F w)) z 1) -
      I • ((2 : ℂ)⁻¹ * (fderiv ℝ F z (I • 1) + fderiv ℝ (fun w ↦ conj (F w)) z (I • 1)))) =
      (2 : ℂ)⁻¹ * (wirtingerDeriv F z 1 + wirtingerDeriv (fun w ↦ conj (F w)) z 1) := by
    rw [wirtingerDeriv_apply, wirtingerDeriv_apply]; simp only [smul_eq_mul]; ring
  rw [hlin, hconj_w, add_zero, hF.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

private lemma integrableOn_clog_reflected {f : ℂ → ℝ} (hf1 : IntegrableOn f (ball (0 : ℂ) 1))
    {z : ℂ} {ρ : ℝ} (h1ρ : 0 < 1 - ρ) (hz : ‖z‖ ≤ ρ) :
    IntegrableOn (fun w : ℂ ↦ Complex.log (1 - conj w * z) * (f w : ℂ)) (ball (0 : ℂ) 1) ∧
    (∀ w ∈ ball (0 : ℂ) 1, 1 - conj w * z ∈ Complex.slitPlane ∧ 1 - ρ ≤ ‖1 - conj w * z‖) := by
  have hsub : ∀ w ∈ ball (0 : ℂ) 1, 1 - conj w * z ∈ Complex.slitPlane ∧
      1 - ρ ≤ ‖1 - conj w * z‖ ∧ ‖1 - conj w * z‖ ≤ 2 := fun w hw ↦ by
    have hprod : ‖conj w * z‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hw).le).trans hz
    have hslit : 1 - conj w * z ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -(conj w * z))
        (by rw [norm_neg]; linarith)
    exact ⟨hslit, by have := norm_sub_norm_le 1 (conj w * z); rw [norm_one] at this; linarith,
      (norm_sub_le 1 _).trans (by rw [norm_one]; linarith)⟩
  refine ⟨((hf1.abs).const_mul (|Real.log (1 - ρ)| + Real.log 2 + Real.pi)).mono'
    (((ContinuousOn.clog (by fun_prop) fun w hw ↦ (hsub w hw).1).aestronglyMeasurable
      measurableSet_ball).mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        hf1.aestronglyMeasurable)) ?_, fun w hw ↦ ⟨(hsub w hw).1, (hsub w hw).2.1⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  obtain ⟨_, hlo, hhi⟩ := hsub w hw; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_clog_le_of_bounds h1ρ hlo hhi) (abs_nonneg _)

private lemma hasDerivAt_reflectedHolomorphic {f : ℂ → ℝ} (hf1 : IntegrableOn f (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun z : ℂ ↦ -(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
        Complex.log (1 - conj w * z) * (f w : ℂ))
      (-(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
        -(conj w / (1 - conj w * z₀)) * (f w : ℂ)) z₀ := by
  let ρ : ℝ := (1 + ‖z₀‖) / 2
  have hz₀_ρ : z₀ ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]; dsimp [ρ]; linarith [mem_ball_zero_iff.mp hz₀]
  have h1ρ : 0 < 1 - ρ := by dsimp [ρ]; linarith [mem_ball_zero_iff.mp hz₀]
  have hI := fun z (hz : z ∈ ball (0 : ℂ) ρ) ↦
    integrableOn_clog_reflected hf1 h1ρ (mem_ball_zero_iff.mp hz).le
  have hmeasF' : AEStronglyMeasurable (fun w : ℂ ↦ -(conj w / (1 - conj w * z₀)) * (f w : ℂ))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦
      Complex.slitPlane_ne_zero ((hI z₀ hz₀_ρ).2 w hw).1)).aestronglyMeasurable
      measurableSet_ball).mul
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf1.aestronglyMeasurable)
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs := isOpen_ball.mem_nhds hz₀_ρ)
    (F := fun z w ↦ Complex.log (1 - conj w * z) * (f w : ℂ))
    (F' := fun z w ↦ -(conj w / (1 - conj w * z)) * (f w : ℂ))
    (bound := fun w ↦ (1 - ρ)⁻¹ * |f w|)
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_ρ) fun z hz ↦ (hI z
      hz).1.aestronglyMeasurable)
    (hI z₀ hz₀_ρ).1 hmeasF' (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw z hz
      rw [norm_mul, norm_neg, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((div_le_div₀ zero_le_one (mem_ball_zero_iff.mp hw).le h1ρ
        ((hI z hz).2 w hw).2).trans_eq (one_div _)) (abs_nonneg _))
    ((hf1.abs).const_mul (1 - ρ)⁻¹) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw z hz
      have hlin : HasDerivAt (fun z' : ℂ ↦ 1 - conj w * z') (-conj w) z := by
        simpa using ((hasDerivAt_id z).const_mul (conj w)).const_sub (1 : ℂ)
      simpa [neg_div] using (hlin.clog ((hI z hz).2 w hw).1).mul_const (f w : ℂ))).2).const_mul _

private lemma farQuot_bounds {z₀ z w : ℂ} {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : ρ < r₀ / 2)
    (hz : ‖z - z₀‖ ≤ ρ) (hw : r₀ ≤ ‖z₀ - w‖) :
    1 + (z - z₀) / (z₀ - w) ∈ Complex.slitPlane ∧ 1 - ρ / r₀ ≤ ‖1 + (z - z₀) / (z₀ - w)‖ ∧
      ‖1 + (z - z₀) / (z₀ - w)‖ ≤ 2 ∧ r₀ - ρ ≤ ‖z - w‖ := by
  have hq_le : ‖(z - z₀) / (z₀ - w)‖ ≤ ρ / r₀ := by
    rw [norm_div]; exact div_le_div₀ (by linarith [norm_nonneg (z - z₀)]) hz hr₀ hw
  have hlo : 1 - ρ / r₀ ≤ ‖1 + (z - z₀) / (z₀ - w)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-((z - z₀) / (z₀ - w)))
    rw [norm_one, sub_neg_eq_add, norm_neg] at this; linarith
  have hzw : r₀ - ρ ≤ ‖z - w‖ := by
    have htri := norm_sub_norm_le (z₀ - w) (z₀ - z)
    rw [show (z₀ - w) - (z₀ - z) = z - w by ring, norm_sub_rev z₀ z] at htri; linarith
  have hρr : ρ / r₀ < 1 / 2 := by rw [div_lt_iff₀ hr₀]; linarith
  exact ⟨Complex.mem_slitPlane_of_norm_lt_one (hq_le.trans_lt (by linarith)), hlo,
    (norm_add_le 1 _).trans (by rw [norm_one]; linarith), hzw⟩

private lemma integrableOn_clog_farQuot {g : ℂ → ℝ} (hg : IntegrableOn g (ball (0 : ℂ) 1))
    {z₀ z : ℂ} {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : ρ < r₀ / 2) (h1ρr : 0 < 1 - ρ / r₀)
    (hz : ‖z - z₀‖ ≤ ρ) :
    IntegrableOn (fun w : ℂ ↦ (if r₀ ≤ ‖z₀ - w‖ then
      Complex.log (1 + (z - z₀) / (z₀ - w)) else 0) * (g w : ℂ)) (ball (0 : ℂ) 1) := by
  classical
  let T : Set ℂ := {w : ℂ | r₀ ≤ ‖z₀ - w‖}
  have hT : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable
  have hcont : ContinuousOn (fun w : ℂ ↦ Complex.log (1 + (z - z₀) / (z₀ - w))) T :=
    ContinuousOn.clog (continuousOn_const.add (ContinuousOn.div continuousOn_const (by fun_prop)
      fun w hw ↦ norm_pos_iff.mp (lt_of_lt_of_le hr₀ hw)))
      fun w hw ↦ (farQuot_bounds hr₀ hρ hz hw).1
  refine ((hg.abs).const_mul (|Real.log (1 - ρ / r₀)| + Real.log 2 + Real.pi)).mono'
    (aesm_ite_mul hT hcont hg) ?_
  filter_upwards with w
  by_cases hwT : r₀ ≤ ‖z₀ - w‖
  · obtain ⟨_, hlo, hhi, _⟩ := farQuot_bounds hr₀ hρ hz hwT
    simp only [hwT, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_clog_le_of_bounds h1ρr hlo hhi) (abs_nonneg _)
  · simp only [hwT, ↓reduceIte, zero_mul, norm_zero]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    exact mul_nonneg (by linarith [abs_nonneg (Real.log (1 - ρ / r₀)), hlog2, Real.pi_pos])
      (abs_nonneg _)

private lemma hasDerivAt_farNewtonianHolomorphic {g : ℂ → ℝ} (hg : IntegrableOn g (ball (0 : ℂ) 1))
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hsupp : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ 0 → r₀ ≤ ‖z₀ - w‖)
    {z₁ : ℂ} (hz₁ : z₁ ∈ ball z₀ (r₀ / 2)) :
    HasDerivAt (fun z : ℂ ↦ -(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
        (if r₀ ≤ ‖z₀ - w‖ then Complex.log (1 + (z - z₀) / (z₀ - w)) else 0) * (g w : ℂ))
      (-(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, (g w : ℂ) / (z₁ - w)) z₁ := by
  classical
  have hz₁_lt : ‖z₁ - z₀‖ < r₀ / 2 := by simpa [mem_ball, dist_eq_norm] using hz₁
  let ρ : ℝ := (r₀ / 2 + ‖z₁ - z₀‖) / 2
  have hρ_lt : ρ < r₀ / 2 := by dsimp [ρ]; linarith
  have hz₁_ρ : z₁ ∈ ball z₀ ρ := by rw [mem_ball, dist_eq_norm]; dsimp [ρ]; linarith
  have h1ρr : 0 < 1 - ρ / r₀ := by rw [sub_pos, div_lt_one hr₀]; linarith
  have hrρ : 0 < r₀ - ρ := by linarith
  let T : Set ℂ := {w : ℂ | r₀ ≤ ‖z₀ - w‖}
  have hT_m : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable
  have hquot : ∀ z ∈ ball z₀ ρ, ∀ w ∈ T,
      1 + (z - z₀) / (z₀ - w) ∈ Complex.slitPlane ∧ 1 - ρ / r₀ ≤ ‖1 + (z - z₀) / (z₀ - w)‖ ∧
        ‖1 + (z - z₀) / (z₀ - w)‖ ≤ 2 ∧ r₀ - ρ ≤ ‖z - w‖ := fun z hz w hw ↦
    farQuot_bounds hr₀ hρ_lt ((by simpa [mem_ball, dist_eq_norm] using hz : ‖z - z₀‖ < ρ).le) hw
  let K : ℂ → ℂ → ℂ := fun z w ↦
    (if w ∈ T then Complex.log (1 + (z - z₀) / (z₀ - w)) else 0) * (g w : ℂ)
  let K' : ℂ → ℂ → ℂ := fun z w ↦ (if w ∈ T then (z - w)⁻¹ else 0) * (g w : ℂ)
  have hintK := integrableOn_clog_farQuot hg hr₀ hρ_lt h1ρr
    ((by simpa [mem_ball, dist_eq_norm] using hz₁_ρ : ‖z₁ - z₀‖ < ρ).le)
  have hmeasK' : AEStronglyMeasurable (K' z₁) (volume.restrict (ball (0 : ℂ) 1)) :=
    aesm_ite_mul hT_m (ContinuousOn.inv₀ (by fun_prop) fun w hw ↦
      norm_pos_iff.mp (lt_of_lt_of_le hrρ (hquot z₁ hz₁_ρ w hw).2.2.2)) hg
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs := isOpen_ball.mem_nhds hz₁_ρ)
    (F := K) (F' := K') (bound := fun w ↦ (r₀ - ρ)⁻¹ * |g w|)
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₁_ρ) fun z hz ↦
      (integrableOn_clog_farQuot hg hr₀ hρ_lt h1ρr
        ((by simpa [mem_ball, dist_eq_norm] using hz : ‖z - z₀‖ < ρ).le)).aestronglyMeasurable)
    hintK hmeasK' (by
      filter_upwards with w z hz; dsimp [K']; split_ifs with hwT
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hrρ (hquot z hz w hwT).2.2.2) (abs_nonneg _)
      · rw [zero_mul, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hrρ.le) (abs_nonneg _))
    ((hg.abs).const_mul (r₀ - ρ)⁻¹) (by
      filter_upwards with w z hz; dsimp [K, K']; split_ifs with hwT
      · obtain ⟨hslit, _, _, hzw⟩ := hquot z hz w hwT
        have hw_ne : z₀ - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₀ hwT)
        have hzw_ne : z - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrρ hzw)
        have hlin : HasDerivAt (fun z' : ℂ ↦ 1 + (z' - z₀) / (z₀ - w)) ((z₀ - w)⁻¹) z := by
          simpa [div_eq_mul_inv] using
            (((hasDerivAt_id z).sub_const z₀).div_const (z₀ - w)).const_add (1 : ℂ)
        refine ((hlin.clog hslit).mul_const (g w : ℂ)).congr_deriv ?_
        rw [show 1 + (z - z₀) / (z₀ - w) = (z - w) / (z₀ - w) by field_simp [hw_ne]; ring]
        field_simp [hw_ne, hzw_ne]
      · simpa only [zero_mul] using hasDerivAt_const z (0 : ℂ))).2
  have h2 : ∫ w in ball (0 : ℂ) 1, K' z₁ w = ∫ w in ball (0 : ℂ) 1, (g w : ℂ) / (z₁ - w) :=
    setIntegral_congr_fun measurableSet_ball fun w hw ↦ by
      dsimp [K', T]; split_ifs with hwT
      · ring
      · have hg0 : g w = 0 := by_contra fun hne ↦ hwT (hsupp w hw hne); simp [hg0]
  rw [← h2]; exact hmain.const_mul (-(2 * Real.pi : ℂ)⁻¹)

private lemma re_neg_two_pi_inv : (-(2 * Real.pi : ℂ)⁻¹).re = -(2 * Real.pi)⁻¹ := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_neg, Complex.ofReal_re]

private lemma im_neg_two_pi_inv : (-(2 * Real.pi : ℂ)⁻¹).im = 0 := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_neg, Complex.ofReal_im]

private lemma re_reflectedHolomorphic_eq {f : ℂ → ℝ} (hf1 : IntegrableOn f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (-(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
      Complex.log (1 - conj w * z) * (f w : ℂ)).re =
      ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w := by
  have hz_lt := mem_ball_zero_iff.mp hz
  have hint : IntegrableOn (fun w : ℂ ↦ -(2 * Real.pi : ℂ)⁻¹ *
      (Complex.log (1 - conj w * z) * (f w : ℂ))) (ball (0 : ℂ) 1) :=
    (integrableOn_clog_reflected hf1 (ρ := (1 + ‖z‖) / 2)
      (by linarith) (by linarith [norm_nonneg z])).1.const_mul _
  rw [← integral_const_mul]
  have hre := (Complex.reCLM.integral_comp_comm hint).symm
  simp only [Complex.reCLM_apply] at hre
  rw [hre]
  refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
  simp only [Complex.mul_re, re_neg_two_pi_inv, im_neg_two_pi_inv, zero_mul, sub_zero,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.log_re, planarNewtonianKernel_def,
    Complex.norm_one_sub_conj_mul_comm z w]; ring

private lemma re_farNewtonianHolomorphic_add_const_eq {g : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hg_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hsupp : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ 0 → r₀ ≤ ‖z₀ - w‖)
    {z : ℂ} (hz : z ∈ ball z₀ (r₀ / 2)) :
    (-(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
      (if r₀ ≤ ‖z₀ - w‖ then Complex.log (1 + (z - z₀) / (z₀ - w)) else 0) * (g w : ℂ)).re +
      (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (z₀ - w) * g w) =
      ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (z - w) * g w := by
  classical
  have hg := integrableOn_of_memLp_ball hp hg_lp
  have hz_lt : ‖z - z₀‖ < r₀ / 2 := by simpa [mem_ball, dist_eq_norm] using hz
  let ρ : ℝ := (r₀ / 2 + ‖z - z₀‖) / 2
  have hρ_lt : ρ < r₀ / 2 := by dsimp [ρ]; linarith
  have hz_ρ : ‖z - z₀‖ ≤ ρ := by dsimp [ρ]; linarith
  have h1ρr : 0 < 1 - ρ / r₀ := by rw [sub_pos, div_lt_one hr₀]; linarith
  have hint_hol : IntegrableOn (fun w : ℂ ↦ -(2 * Real.pi : ℂ)⁻¹ *
      ((if r₀ ≤ ‖z₀ - w‖ then Complex.log (1 + (z - z₀) / (z₀ - w)) else 0) * (g w : ℂ)))
      (ball (0 : ℂ) 1) :=
    (integrableOn_clog_farQuot hg hr₀ hρ_lt h1ρr hz_ρ).const_mul (-(2 * Real.pi : ℂ)⁻¹)
  have hint_z0 : IntegrableOn (fun w : ℂ ↦ planarNewtonianKernel (z₀ - w) * g w) (ball (0 : ℂ) 1) :=
    (integrableOn_planarNewtonianKernel_sub_mul hp hg_lp z₀).congr_fun
      (fun w _ ↦ by rw [planarNewtonianKernel_sub_comm]) measurableSet_ball
  rw [← integral_const_mul]
  have hre := (Complex.reCLM.integral_comp_comm hint_hol).symm
  simp only [Complex.reCLM_apply] at hre
  have hint_re : IntegrableOn (fun w : ℂ ↦ (-(2 * Real.pi : ℂ)⁻¹ *
      ((if r₀ ≤ ‖z₀ - w‖ then Complex.log (1 + (z - z₀) / (z₀ - w)) else 0) * (g w : ℂ))).re)
      (ball (0 : ℂ) 1) := Complex.reCLM.integrable_comp hint_hol
  rw [hre, ← integral_add hint_re hint_z0]
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  by_cases hwT : r₀ ≤ ‖z₀ - w‖
  · have hw_ne : z₀ - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₀ hwT)
    have hfac : (z₀ - w) * (1 + (z - z₀) / (z₀ - w)) = z - w := by field_simp [hw_ne]; ring
    have hq_pos : 0 < ‖1 + (z - z₀) / (z₀ - w)‖ :=
      (farQuot_bounds hr₀ hρ_lt hz_ρ hwT).2.1.trans_lt' h1ρr
    have hlog_sum : Real.log ‖1 + (z - z₀) / (z₀ - w)‖ + Real.log ‖z₀ - w‖ = Real.log ‖z - w‖ := by
      rw [add_comm, ← Real.log_mul (norm_ne_zero_iff.mpr hw_ne) hq_pos.ne', ← norm_mul, hfac]
    simp only [hwT, ↓reduceIte, Complex.mul_re, re_neg_two_pi_inv, im_neg_two_pi_inv, zero_mul,
      sub_zero, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.log_re,
      planarNewtonianKernel_def]
    linarith [congrArg (fun t ↦ -(2 * Real.pi)⁻¹ * t * g w) hlog_sum]
  · have hg0 : g w = 0 := by_contra fun hne ↦ hwT (hsupp w hw hne); simp [hwT, hg0]

private lemma harmonicOnNhd_reflected_setIntegral {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1))) :
    HarmonicOnNhd (fun z ↦ ∫ w in ball (0 : ℂ) 1,
      planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w) (ball (0 : ℂ) 1) := by
  have hf1 := integrableOn_of_memLp_ball hp hf
  have hF : AnalyticOnNhd ℂ (fun z ↦ -(2 * Real.pi : ℂ)⁻¹ *
      ∫ w in ball (0 : ℂ) 1, Complex.log (1 - conj w * z) * (f w : ℂ)) (ball (0 : ℂ) 1) :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (hasDerivAt_reflectedHolomorphic hf1 hz).differentiableAt.differentiableWithinAt) isOpen_ball
  intro z hz
  refine (harmonicAt_congr_nhds ?_).2 (hF z hz).harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (re_reflectedHolomorphic_eq hf1 hw).symm

private lemma harmonicOnNhd_far_newtonian_setIntegral {g : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hg_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hsupp : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ 0 → r₀ ≤ ‖z₀ - w‖) :
    HarmonicOnNhd (fun z ↦ ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (z - w) * g w)
      (ball z₀ (r₀ / 2)) := by
  have hg := integrableOn_of_memLp_ball hp hg_lp
  let F : ℂ → ℂ := fun z ↦ -(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
    (if r₀ ≤ ‖z₀ - w‖ then Complex.log (1 + (z - z₀) / (z₀ - w)) else 0) * (g w : ℂ)
  let c₀ : ℝ := ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (z₀ - w) * g w
  have hF : AnalyticOnNhd ℂ F (ball z₀ (r₀ / 2)) := DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (hasDerivAt_farNewtonianHolomorphic hg hr₀ hsupp hz).differentiableAt
      |>.differentiableWithinAt) isOpen_ball
  intro z hz
  refine (harmonicAt_congr_nhds ?_).2 ((hF z hz).harmonicAt_re.add (harmonicAt_const c₀))
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact (re_farNewtonianHolomorphic_add_const_eq hp hg_lp hr₀ hsupp hw).symm

private lemma memLp_one_sub_bump_mul {f : ℂ → ℝ} {p : ℝ} {z₀ : ℂ} (b : ContDiffBump z₀)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1))) :
    MemLp (fun w ↦ (1 - b w) * f w) (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)) := by
  refine hf.mono ((continuous_const.sub b.continuous).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
  have habs : ‖(1 : ℝ) - b w‖ ≤ 1 :=
    abs_le.mpr ⟨by linarith [b.le_one (x := w)], by linarith [b.nonneg (x := w)]⟩
  simpa [norm_mul] using mul_le_of_le_one_left (norm_nonneg (f w)) habs

private lemma greenPotentialUnitDisk_decomp_near {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_cd : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1 \ {0})) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1 \ {0}) :
    ∃ r > 0, ∃ b : ContDiffBump z₀,
      ball z₀ r ⊆ ball (0 : ℂ) 1 \ {0} ∧ tsupport (b : ℂ → ℝ) ⊆ ball (0 : ℂ) 1 \ {0} ∧
      ContDiff ℝ 1 (fun w ↦ b w * f w) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (1 - b w) * f w ≠ 0 → b.rIn ≤ ‖z₀ - w‖) ∧
      (∀ z ∈ ball z₀ b.rIn, greenPotentialUnitDisk f z =
        (planarNewtonianKernel ⋆ (fun w ↦ b w * f w)) z +
          (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (z - w) * ((1 - b w) * f w)) -
          (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w)) ∧
      ContDiff ℝ 2 (planarNewtonianKernel ⋆ (fun w ↦ b w * f w)) ∧
      (∀ z ∈ ball z₀ b.rIn, Δ (planarNewtonianKernel ⋆ (fun w ↦ b w * f w)) z = -f z) ∧
      HarmonicOnNhd (fun z ↦ ∫ w in ball (0 : ℂ) 1,
        planarNewtonianKernel (z - w) * ((1 - b w) * f w)) (ball z₀ (b.rIn / 2)) ∧
      HarmonicOnNhd (fun z ↦ ∫ w in ball (0 : ℂ) 1,
        planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w) (ball (0 : ℂ) 1) := by
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz₀)
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hb_tsupp : tsupport (b : ℂ → ℝ) ⊆ ball (0 : ℂ) 1 \ {0} := by
    rw [b.tsupport_eq]; exact (closedBall_subset_ball (by dsimp [b]; linarith)).trans hball
  let g₁ : ℂ → ℝ := fun w ↦ b w * f w
  have hg₁_cd : ContDiff ℝ 1 g₁ :=
    hf_cd.contDiff_smul_of_tsupport_subset hopen b.contDiff.contDiffOn hb_tsupp
  have hg₁_supp : HasCompactSupport g₁ := b.hasCompactSupport.mul_right
  have hv₁_cd : ContDiff ℝ 2 (planarNewtonianKernel ⋆ g₁) :=
    contDiff_succ_planarNewtonianKernel_convolution hg₁_cd hg₁_supp
  have hconv_eq : ∀ z : ℂ, (planarNewtonianKernel ⋆ g₁) z =
      ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (z - w) * g₁ w := fun z ↦ by
    rw [convolution_eq_swap]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦
      by simp [g₁, image_eq_zero_of_notMem_tsupport fun hm ↦ hw (hb_tsupp hm).1]).symm
  have hf1 := integrableOn_of_memLp_ball hp hf; have hg₂_lp := memLp_one_sub_bump_mul b hf
  have hsupp₂ : ∀ w ∈ ball (0 : ℂ) 1, (1 - b w) * f w ≠ 0 → b.rIn ≤ ‖z₀ - w‖ := fun w _ hw ↦ by
    by_contra hlt; rw [not_le] at hlt
    simp [b.one_of_mem_closedBall (mem_closedBall.mpr
      (by rw [dist_comm, dist_eq_norm]; exact hlt.le))] at hw
  have hv₁_lap : ∀ z ∈ ball z₀ b.rIn, Δ (planarNewtonianKernel ⋆ g₁) z = -f z := by
    have heq_lap : Set.EqOn (Δ (planarNewtonianKernel ⋆ g₁)) (-g₁)
        (⟨ball z₀ b.rIn, isOpen_ball⟩ : TopologicalSpace.Opens ℂ) := by
      refine ContDiffOn.eqOn_laplacian_of_forall_integral_laplacian_smul_eq (μ := volume)
        hv₁_cd.contDiffOn hg₁_cd.continuous.neg.continuousOn fun φ ↦ ?_
      have hI := integral_laplacian_mul_planarNewtonianKernel_convolution hg₁_cd.continuous
        hg₁_supp (φ.contDiff.of_le (by norm_num)) φ.hasCompactSupport
      simp only [smul_eq_mul, Pi.neg_apply, mul_neg, integral_neg, hI]
    intro z hz; simpa [g₁, b.one_of_mem_closedBall (ball_subset_closedBall hz)] using heq_lap hz
  refine ⟨r, hr, b, hball, hb_tsupp, hg₁_cd, hsupp₂, fun z hz ↦ ?_, hv₁_cd, hv₁_lap,
    harmonicOnNhd_far_newtonian_setIntegral hp hg₂_lp b.rIn_pos hsupp₂,
    harmonicOnNhd_reflected_setIntegral hp hf⟩
  have hz_ball : z ∈ ball (0 : ℂ) 1 := (hball (ball_subset_ball (by dsimp [b]; linarith) hz)).1
  have h1 := integrableOn_planarNewtonianKernel_sub_mul hp hf z
  have h2 := integrableOn_reflected_planarNewtonianKernel_mul hp hf (ball_subset_closedBall hz_ball)
  have h1a : IntegrableOn (fun w : ℂ ↦ planarNewtonianKernel (z - w) * g₁ w) (ball (0 : ℂ) 1) := by
    have hm : Measurable fun w : ℂ ↦ planarNewtonianKernel (z - w) := by
      simpa only [planarNewtonianKernel_def] using
        (by fun_prop : Measurable fun w : ℂ ↦ -(2 * Real.pi)⁻¹ * Real.log ‖z - w‖)
    refine h1.abs.mono' (hm.aestronglyMeasurable.mul (b.continuous.aestronglyMeasurable.mul
      hf1.aestronglyMeasurable)) (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, planarNewtonianKernel_sub_comm z w, abs_mul, abs_mul, abs_mul]
    calc |planarNewtonianKernel (w - z)| * (|b w| * |f w|)
        ≤ |planarNewtonianKernel (w - z)| * (1 * |f w|) := by
          gcongr; rw [abs_of_nonneg b.nonneg]; exact b.le_one
      _ = |planarNewtonianKernel (w - z)| * |f w| := by rw [one_mul]
  have h1b : IntegrableOn (fun w : ℂ ↦ planarNewtonianKernel (z - w) * ((1 - b w) * f w))
      (ball (0 : ℂ) 1) :=
    ((h1.congr_fun (fun w _ ↦ by rw [planarNewtonianKernel_sub_comm]) measurableSet_ball).sub
      h1a).congr_fun (fun w _ ↦ by dsimp [g₁]; ring) measurableSet_ball
  have h1ab : IntegrableOn (fun w : ℂ ↦ planarNewtonianKernel (z - w) * g₁ w +
      planarNewtonianKernel (z - w) * ((1 - b w) * f w)) (ball (0 : ℂ) 1) := h1a.add h1b
  rw [greenPotentialUnitDisk_def, hconv_eq z, ← integral_add h1a h1b, ← integral_sub h1ab h2]
  exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by
    simp only [planarGreenKernel_def, planarNewtonianKernel_sub_comm z w, g₁]; ring

/-- For `f ∈ L^p(B_1)` (`1 < p`) with `f ∈ C¹(B_1 \ {0})`, the unit-disk Green potential
`greenPotentialUnitDisk f` is `C²` on `ball 0 1 \ {0}`. -/
theorem contDiffAt_greenPotentialUnitDisk {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_cd : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1 \ {0})) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    ContDiffAt ℝ 2 (greenPotentialUnitDisk f) z := by
  obtain ⟨_, _, b, _, _, _, _, heq, hv₁_cd, _, hv₂_harm, hv₃_harm⟩ :=
    greenPotentialUnitDisk_decomp_near hp hf hf_cd hz
  refine ((hv₁_cd.contDiffAt.add (hv₂_harm z (mem_ball_self (half_pos b.rIn_pos))).1).sub
    (hv₃_harm z hz.1).1).congr_of_eventuallyEq
    (by filter_upwards [ball_mem_nhds z b.rIn_pos] with z' hz' using heq z' hz')

/-- For `f ∈ L^p(B_1)` (`1 < p`) with `f ∈ C¹(B_1 \ {0})`, the unit-disk Green potential
`v = greenPotentialUnitDisk f` solves `-Δ v = f` on `ball 0 1 \ {0}`. -/
theorem laplacian_greenPotentialUnitDisk {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_cd : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1 \ {0})) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    Δ (greenPotentialUnitDisk f) z = -f z := by
  obtain ⟨_, _, b, _, _, _, _, heq, hv₁_cd, hv₁_lap, hv₂_harm, hv₃_harm⟩ :=
    greenPotentialUnitDisk_decomp_near hp hf hf_cd hz
  have hz_b : z ∈ ball z (b.rIn / 2) := mem_ball_self (half_pos b.rIn_pos)
  let v₁ : ℂ → ℝ := planarNewtonianKernel ⋆ fun w ↦ b w * f w
  let v₂ : ℂ → ℝ := fun z' ↦ ∫ w in ball (0 : ℂ) 1,
    planarNewtonianKernel (z' - w) * ((1 - b w) * f w)
  let v₃ : ℂ → ℝ := fun z' ↦ ∫ w in ball (0 : ℂ) 1,
    planarNewtonianKernel (1 - starRingEnd ℂ z' * w) * f w
  have hv₁_at : ContDiffAt ℝ 2 v₁ z := hv₁_cd.contDiffAt
  have hv₂_at : ContDiffAt ℝ 2 v₂ z := (hv₂_harm z hz_b).1
  have hv₃_at : ContDiffAt ℝ 2 v₃ z := (hv₃_harm z hz.1).1
  have heq_nhds : greenPotentialUnitDisk f =ᶠ[𝓝 z] (v₁ + v₂) - v₃ := by
    filter_upwards [ball_mem_nhds z b.rIn_pos] with z' hz'
    simpa only [Pi.add_apply, Pi.sub_apply, v₁, v₂, v₃] using heq z' hz'
  rw [(laplacian_congr_nhds heq_nhds).eq_of_nhds]
  change Δ ((fun x ↦ v₁ x + v₂ x) - v₃) z = -f z; rw [(hv₁_at.add hv₂_at).laplacian_sub hv₃_at]
  change Δ (v₁ + v₂) z - Δ v₃ z = -f z; rw [hv₁_at.laplacian_add hv₂_at]
  change Δ v₁ z + Δ v₂ z - Δ v₃ z = -f z
  rw [hv₁_lap z (mem_ball_self b.rIn_pos), (hv₂_harm z hz_b).2.self_of_nhds,
    (hv₃_harm z hz.1).2.self_of_nhds]; simp

/-- **Unit-disk Green–Poisson representation**: if `U_reg` is continuous on `closedBall 0 1`, `C²`
on `ball 0 1 \ {0}`, and solves `-Δ U_reg = f` on `ball 0 1 \ {0}` with `f ∈ L^p(B_1)` (`1 < p`)
and `f ∈ C¹(B_1 \ {0})`, then for every `z ∈ ball 0 1`,
`U_reg z = greenPotentialUnitDisk f z + planarPoissonIntegral U_reg 0 1 z`. -/
theorem eq_greenPotentialUnitDisk_add_planarPoissonIntegral {U_reg f : ℂ → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_cd : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1 \ {0}))
    (hU_cont : ContinuousOn U_reg (closedBall (0 : ℂ) 1))
    (hU_cd : ContDiffOn ℝ 2 U_reg (ball (0 : ℂ) 1 \ {0}))
    (hU_lap : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, Δ U_reg z = -f z) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    U_reg z = greenPotentialUnitDisk f z + planarPoissonIntegral U_reg 0 1 z := by
  classical
  let P : ℂ → ℝ := fun w ↦ if w ∈ ball (0 : ℂ) 1 then planarPoissonIntegral U_reg 0 1 w else U_reg w
  let h : ℂ → ℝ := (U_reg - greenPotentialUnitDisk f) - P
  have hU_circ : CircleIntegrable U_reg 0 1 :=
    (hU_cont.mono (by simpa using sphere_subset_closedBall)).circleIntegrable (by norm_num)
  have hP_harm : HarmonicOnNhd P (ball (0 : ℂ) 1) := fun w hw ↦ by
    have hPI := harmonicOnNhd_planarPoissonIntegral hU_circ w
      (by simpa [mem_sphere, dist_zero_right] using (mem_ball_zero_iff.mp hw).ne)
    refine (harmonicAt_congr_nhds ?_).mp hPI
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy; simp only [P, hy, ↓reduceIte]
  have hP_cont : ContinuousOn P (closedBall (0 : ℂ) 1) := fun w hw ↦ by
    by_cases hw_in : w ∈ ball (0 : ℂ) 1
    · exact ((hP_harm w hw_in).1.continuousAt).continuousWithinAt
    · have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere, dist_zero_right]
        linarith [mem_closedBall_zero_iff.mp hw, show ¬ ‖w‖ < 1 by
          simpa [mem_ball_zero_iff] using hw_in]
      rw [ContinuousWithinAt, show P w = U_reg w by simp only [P, hw_in, ↓reduceIte],
        ball_union_sphere.symm, nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · have hU_sph : ContinuousOn U_reg (sphere (0 : ℂ) |(1 : ℝ)|) :=
          hU_cont.mono (by simpa only [abs_one] using sphere_subset_closedBall)
        have ht := tendsto_planarPoissonIntegral hU_sph (by simpa only [abs_one] using hw_sph)
        rw [abs_one] at ht
        exact ht.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy; simp only [P, hy, ↓reduceIte])
      · refine ((hU_cont w hw).mono sphere_subset_closedBall).tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy_not : y ∉ ball (0 : ℂ) 1 := fun hball ↦ by
          rw [mem_sphere, dist_zero_right] at hy; rw [mem_ball_zero_iff] at hball; linarith
        simp only [P, hy_not, ↓reduceIte]
  have hh_harm : HarmonicOnNhd h (ball (0 : ℂ) 1 \ {0}) := fun w hw ↦ by
    have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    refine HarmonicAt.sub ⟨(hU_cd.contDiffAt (hopen.mem_nhds hw)).sub
        (contDiffAt_greenPotentialUnitDisk hp hf hf_cd hw), ?_⟩ (hP_harm w hw.1)
    filter_upwards [hopen.mem_nhds hw] with y hy
    rw [Pi.zero_apply, (hU_cd.contDiffAt (hopen.mem_nhds hy)).laplacian_sub
      (contDiffAt_greenPotentialUnitDisk hp hf hf_cd hy), hU_lap y hy,
      laplacian_greenPotentialUnitDisk hp hf hf_cd hy]; ring
  have hh0 := eq_zero_of_harmonicOnNhd_punctured_unitBall
    ((hU_cont.sub (continuousOn_closedBall_greenPotentialUnitDisk hp hf)).sub hP_cont) hh_harm
    (fun w hw ↦ by
      have hw_n : ‖w‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hw
      have hw_not : w ∉ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
      change (U_reg w - greenPotentialUnitDisk f w) - P w = 0
      simp only [P, hw_not, ↓reduceIte, greenPotentialUnitDisk_eq_zero_of_norm_eq_one hw_n,
        sub_zero, sub_self]) z (ball_subset_closedBall hz)
  have hPz : P z = planarPoissonIntegral U_reg 0 1 z := by simp only [P, hz, ↓reduceIte]
  change (U_reg z - greenPotentialUnitDisk f z) - P z = 0 at hh0; rw [hPz] at hh0; linarith

/-- Explicit constant `C(m, r)` in the Cauchy derivative bound for the holomorphic remainder of
the unit-disk Wirtinger Green decomposition, depending only on `m : ℕ` and `r : ℝ`. -/
def greenWirtingerRemainderConst (m : ℕ) (r : ℝ) : ℝ :=
  m.factorial * ((1 - r) / 2)⁻¹ ^ m * max ((4 * Real.pi * ((1 - r) / 2))⁻¹) (((1 - r) / 2)⁻¹ ^ 2)

/-- Defining formula for `PaperLib.PDE.PlanarPoisson.greenWirtingerRemainderConst`. -/
theorem greenWirtingerRemainderConst_def (m : ℕ) (r : ℝ) :
    greenWirtingerRemainderConst m r =
      m.factorial * ((1 - r) / 2)⁻¹ ^ m *
        max ((4 * Real.pi * ((1 - r) / 2))⁻¹) (((1 - r) / 2)⁻¹ ^ 2) := by
  rw [greenWirtingerRemainderConst]

theorem greenWirtingerRemainderConst_nonneg (m : ℕ) {r : ℝ} (hr1 : r < 1) :
    0 ≤ greenWirtingerRemainderConst m r := by
  rw [greenWirtingerRemainderConst_def]; have hd : 0 ≤ (1 - r) / 2 := by linarith
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr hd) _))
    (le_max_of_le_right (sq_nonneg _))

private lemma wirtingerDeriv_two_mul_log_norm {γ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    wirtingerDeriv (fun w : ℂ ↦ ((2 * γ * Real.log ‖w‖ : ℝ) : ℂ)) z 1 = (γ : ℂ) / z := by
  have hlog : (fun w : ℂ ↦ ((2 * γ * Real.log ‖w‖ : ℝ) : ℂ)) =
      fun w : ℂ ↦ (((-4 * Real.pi * γ) * planarNewtonianKernel w : ℝ) : ℂ) := by
    ext w; simp only [planarNewtonianKernel_def]; congr 1; field_simp [Real.pi_ne_zero]; ring
  rw [hlog, wirtingerDeriv_apply]
  have hfd : ∀ v : ℂ,
      fderiv ℝ (fun w : ℂ ↦ (((-4 * Real.pi * γ) * planarNewtonianKernel w : ℝ) : ℂ)) z v =
        (((-4 * Real.pi * γ) * fderiv ℝ planarNewtonianKernel z v : ℝ) : ℂ) := fun v ↦ by
    rw [fderiv_ofReal_comp_apply, ((hasFDerivAt_planarNewtonianKernel hz).const_mul _).fderiv,
      fderiv_planarNewtonianKernel]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [hfd 1, hfd (I • 1), show (I : ℂ) • (1 : ℂ) = I by simp]
  have hlin : (fderiv ℝ planarNewtonianKernel z 1 : ℂ) -
      I * (fderiv ℝ planarNewtonianKernel z I : ℂ) = -(2 : ℂ)⁻¹ * ((Real.pi : ℂ)⁻¹ * z⁻¹) := by
    linear_combination -(2 : ℂ)⁻¹ * (pi_inv_mul_inv_eq_fderiv_planarNewtonianKernel z).symm
  calc (2 : ℂ)⁻¹ • ((((-4 * Real.pi * γ) * fderiv ℝ planarNewtonianKernel z 1 : ℝ) : ℂ) -
        I • ((((-4 * Real.pi * γ) * fderiv ℝ planarNewtonianKernel z I : ℝ) : ℂ)))
      = (2 : ℂ)⁻¹ * ((-4 * Real.pi * γ : ℂ) * ((fderiv ℝ planarNewtonianKernel z 1 : ℂ) -
          I * (fderiv ℝ planarNewtonianKernel z I : ℂ))) := by
        simp only [smul_eq_mul]; push_cast; ring
    _ = (2 : ℂ)⁻¹ * ((-4 * Real.pi * γ : ℂ) * (-(2 : ℂ)⁻¹ * ((Real.pi : ℂ)⁻¹ * z⁻¹))) := by
        rw [hlin]
    _ = (γ : ℂ) / z := by rw [div_eq_mul_inv]; field_simp [Real.pi_ne_zero, hz]; norm_num

private lemma neg_half_deriv_reflectedHolomorphic_eq {f : ℂ → ℝ}
    (hf1 : IntegrableOn f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    -(2 : ℂ)⁻¹ * deriv (fun z' : ℂ ↦ -(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
      Complex.log (1 - conj w * z') * (f w : ℂ)) z =
      -(4 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, conj w / (1 - conj w * z) * (f w : ℂ) := by
  rw [(hasDerivAt_reflectedHolomorphic hf1 hz).deriv]
  have hneg_int : (∫ w in ball (0 : ℂ) 1, -(conj w / (1 - conj w * z)) * (f w : ℂ)) =
      -∫ w in ball (0 : ℂ) 1, conj w / (1 - conj w * z) * (f w : ℂ) := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by ring
  rw [hneg_int, show (4 * Real.pi : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹ by rw [mul_inv]; ring]
  ring

private lemma wirtingerDeriv_greenPotentialUnitDisk {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_cd : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1 \ {0})) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1 \ {0}) :
    wirtingerDeriv (fun w ↦ (greenPotentialUnitDisk f w : ℂ)) z₀ 1 =
      -(4 * Real.pi : ℂ)⁻¹ * (∫ w in ball (0 : ℂ) 1, (f w : ℂ) / (z₀ - w)) -
        (4 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, conj w / (1 - conj w * z₀) * (f w : ℂ) := by
  classical
  obtain ⟨r, _, b, _, hb_tsupp, hg₁_cd, hsupp₂, heq, hv₁_cd, _, hv₂_harm, hv₃_harm⟩ :=
    greenPotentialUnitDisk_decomp_near hp hf hf_cd hz₀
  have hf1 := integrableOn_of_memLp_ball hp hf
  let g₁ : ℂ → ℝ := fun w ↦ b w * f w; let g₂ : ℂ → ℝ := fun w ↦ (1 - b w) * f w
  let v₁ : ℂ → ℝ := planarNewtonianKernel ⋆ g₁
  let v₂ : ℂ → ℝ := fun z ↦ ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (z - w) * g₂ w
  let v₃ : ℂ → ℝ := fun z ↦ ∫ w in ball (0 : ℂ) 1,
    planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w
  have hz_b : z₀ ∈ ball z₀ (b.rIn / 2) := mem_ball_self (half_pos b.rIn_pos)
  have heq_nhds : (fun w ↦ (greenPotentialUnitDisk f w : ℂ)) =ᶠ[𝓝 z₀]
      ((fun w ↦ (v₁ w : ℂ)) + (fun w ↦ (v₂ w : ℂ))) - (fun w ↦ (v₃ w : ℂ)) := by
    filter_upwards [ball_mem_nhds z₀ b.rIn_pos] with w hw; simp [heq w hw, v₁, v₂, v₃, g₁, g₂]
  have hv₁_d : DifferentiableAt ℝ (fun w ↦ (v₁ w : ℂ)) z₀ :=
    (hv₁_cd.contDiffAt.differentiableAt (by norm_num)).ofReal_comp
  have hv₂_d : DifferentiableAt ℝ (fun w ↦ (v₂ w : ℂ)) z₀ :=
    ((hv₂_harm z₀ hz_b).1.differentiableAt (by norm_num)).ofReal_comp
  have hv₃_d : DifferentiableAt ℝ (fun w ↦ (v₃ w : ℂ)) z₀ :=
    ((hv₃_harm z₀ hz₀.1).1.differentiableAt (by norm_num)).ofReal_comp
  rw [heq_nhds.wirtingerDeriv_eq, wirtingerDeriv_sub (hv₁_d.add hv₂_d) hv₃_d, sub_apply,
    wirtingerDeriv_add hv₁_d hv₂_d, add_apply]
  have hg₁_supp : HasCompactSupport g₁ := b.hasCompactSupport.mul_right
  have hw₁ : wirtingerDeriv (fun w ↦ (v₁ w : ℂ)) z₀ 1 =
      -(4 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, (g₁ w : ℂ) / (z₀ - w) := by
    have hN :=
      hg₁_supp.pi_inv_smul_integral_sub_inv_smul_eq_fderiv_planarNewtonianKernel_convolution
        hg₁_cd z₀
    have hset : (∫ w, (z₀ - w)⁻¹ • (g₁ w : ℂ)) = ∫ w in ball (0 : ℂ) 1, (g₁ w : ℂ) / (z₀ - w) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [div_eq_inv_mul])
      · intro w hw; simp [g₁, image_eq_zero_of_notMem_tsupport fun hm ↦ hw (hb_tsupp hm).1]
    rw [hset, smul_eq_mul] at hN
    rw [wirtingerDeriv_apply, fderiv_ofReal_comp_apply, fderiv_ofReal_comp_apply,
      show (I : ℂ) • (1 : ℂ) = I by simp]
    calc (2 : ℂ)⁻¹ • ((fderiv ℝ v₁ z₀ 1 : ℂ) - I • (fderiv ℝ v₁ z₀ I : ℂ))
        = -(4 : ℂ)⁻¹ * (-2 * ((fderiv ℝ v₁ z₀ 1 : ℂ) - I * (fderiv ℝ v₁ z₀ I : ℂ))) := by
          simp only [smul_eq_mul]; ring
      _ = -(4 : ℂ)⁻¹ * ((Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, (g₁ w : ℂ) / (z₀ - w)) := by
          rw [← hN]
      _ = -(4 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, (g₁ w : ℂ) / (z₀ - w) := by
          rw [← mul_assoc]; congr 1; rw [mul_inv]; ring
  have hg₂_lp := memLp_one_sub_bump_mul b hf; have hg₂_int := integrableOn_of_memLp_ball hp hg₂_lp
  have hw₂ : wirtingerDeriv (fun w ↦ (v₂ w : ℂ)) z₀ 1 =
      -(4 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, (g₂ w : ℂ) / (z₀ - w) := by
    let F₂ : ℂ → ℂ := fun z ↦ -(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
      (if b.rIn ≤ ‖z₀ - w‖ then Complex.log (1 + (z - z₀) / (z₀ - w)) else 0) * (g₂ w : ℂ)
    let c₂ : ℝ := ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (z₀ - w) * g₂ w
    have hF₂_hd := hasDerivAt_farNewtonianHolomorphic hg₂_int b.rIn_pos hsupp₂ hz_b
    have hv₂_eq : (fun w ↦ (v₂ w : ℂ)) =ᶠ[𝓝 z₀] (fun w ↦ ((F₂ w).re : ℂ)) + fun _ ↦ (c₂ : ℂ) := by
      filter_upwards [ball_mem_nhds z₀ (half_pos b.rIn_pos)] with w hw
      simpa only [Pi.add_apply, ← Complex.ofReal_add] using congrArg ((↑) : ℝ → ℂ)
        (re_farNewtonianHolomorphic_add_const_eq hp hg₂_lp b.rIn_pos hsupp₂ hw).symm
    have hF₂_re_d : DifferentiableAt ℝ (fun w ↦ ((F₂ w).re : ℂ)) z₀ :=
      (Complex.reCLM.differentiableAt.comp z₀ (hF₂_hd.differentiableAt.restrictScalars
        ℝ)).ofReal_comp
    rw [hv₂_eq.wirtingerDeriv_eq, wirtingerDeriv_add hF₂_re_d (differentiableAt_const _), add_apply,
      show wirtingerDeriv (fun _ : ℂ ↦ (c₂ : ℂ)) z₀ 1 = 0 by simp, add_zero,
      wirtingerDeriv_re_of_differentiableAt hF₂_hd.differentiableAt, hF₂_hd.deriv, ← mul_assoc]
    congr 1; rw [mul_inv, mul_inv]; ring
  have hw₃ : wirtingerDeriv (fun w ↦ (v₃ w : ℂ)) z₀ 1 =
      (4 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, conj w / (1 - conj w * z₀) * (f w : ℂ) := by
    let F₃ : ℂ → ℂ := fun z ↦ -(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
      Complex.log (1 - conj w * z) * (f w : ℂ)
    have hF₃_hd := hasDerivAt_reflectedHolomorphic hf1 hz₀.1
    have hv₃_eq : (fun w ↦ (v₃ w : ℂ)) =ᶠ[𝓝 z₀] fun w ↦ ((F₃ w).re : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz₀.1] with w hw using
        (re_reflectedHolomorphic_eq hf1 hw).symm ▸ rfl
    rw [hv₃_eq.wirtingerDeriv_eq, wirtingerDeriv_re_of_differentiableAt hF₃_hd.differentiableAt]
    linear_combination -(neg_half_deriv_reflectedHolomorphic_eq hf1 hz₀.1)
  rw [hw₁, hw₂, hw₃]
  have hint_g1 : IntegrableOn (fun w : ℂ ↦ (g₁ w : ℂ) / (z₀ - w)) (ball (0 : ℂ) 1) :=
    ((Complex.locallyIntegrable_sub_inv z₀).integrable_smul_right_of_hasCompactSupport
      (Complex.ofRealCLM.continuous.comp hg₁_cd.continuous)
      (hg₁_supp.comp_left Complex.ofReal_zero)).integrableOn.congr_fun
      (fun w _ ↦ by simp [g₁, div_eq_inv_mul]) measurableSet_ball
  have hint_g2 : IntegrableOn (fun w : ℂ ↦ (g₂ w : ℂ) / (z₀ - w)) (ball (0 : ℂ) 1) := by
    let T : Set ℂ := {w : ℂ | b.rIn ≤ ‖z₀ - w‖}
    have hT : MeasurableSet T :=
      measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable
    have hcont : ContinuousOn (fun w : ℂ ↦ (z₀ - w)⁻¹) T :=
      ContinuousOn.inv₀ (by fun_prop) fun w hw ↦ norm_pos_iff.mp (lt_of_lt_of_le b.rIn_pos hw)
    refine ((hg₂_int.abs).const_mul b.rIn⁻¹).mono' ((aesm_ite_mul hT hcont hg₂_int).congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      by_cases hwT : w ∈ T
      · simp only [hwT, ↓reduceIte, div_eq_mul_inv]; ring
      · have hg0 : g₂ w = 0 := by_contra fun hne ↦ hwT (hsupp₂ w hw hne)
        simp only [hwT, ↓reduceIte, zero_mul, hg0, Complex.ofReal_zero, zero_div]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      by_cases hwT : b.rIn ≤ ‖z₀ - w‖
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact (div_le_div₀ (abs_nonneg _) le_rfl b.rIn_pos hwT).trans_eq (div_eq_mul_inv _ _)
      · have hg0 : g₂ w = 0 := by_contra fun hne ↦ hwT (hsupp₂ w hw hne)
        simp only [hg0, Complex.ofReal_zero, zero_div, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr b.rIn_pos.le) (abs_nonneg _)
  have hsum_int : (∫ w in ball (0 : ℂ) 1, (g₁ w : ℂ) / (z₀ - w)) +
      (∫ w in ball (0 : ℂ) 1, (g₂ w : ℂ) / (z₀ - w)) =
        ∫ w in ball (0 : ℂ) 1, (f w : ℂ) / (z₀ - w) := by
    rw [← integral_add hint_g1 hint_g2]
    exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by dsimp [g₁, g₂]; push_cast; ring
  linear_combination -(4 * Real.pi : ℂ)⁻¹ * hsum_int

/-- **Complex Wirtinger Green decomposition on the unit disk** with an isolated logarithmic pole
at the origin and explicit Cauchy derivative bounds on the holomorphic remainder depending only
on `m` and `r`. -/
theorem exists_holomorphic_wirtingerDeriv_unitDisk {U_reg f : ℂ → ℝ} {p : ℝ}
    (hp : 1 < p) (γ : ℝ) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_cd : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1 \ {0}))
    (hU_cont : ContinuousOn U_reg (closedBall (0 : ℂ) 1))
    (hU_cd : ContDiffOn ℝ 2 U_reg (ball (0 : ℂ) 1 \ {0}))
    (hU_lap : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, Δ U_reg z = -f z) :
    let U : ℂ → ℝ := fun z ↦ U_reg z + 2 * γ * Real.log ‖z‖
    ∃ g_hol : ℂ → ℂ, DifferentiableOn ℂ g_hol (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ {0},
        wirtingerDeriv (fun w ↦ (U w : ℂ)) z 1 =
          (γ : ℂ) / z - (1 / (4 * Real.pi) : ℂ) *
            (∫ w in ball (0 : ℂ) 1, (f w : ℂ) / (z - w)) + g_hol z) ∧
      (∀ r : ℝ, 0 < r → r < 1 → ∀ m : ℕ, ∀ z ∈ closedBall (0 : ℂ) r,
        ‖iteratedDeriv m g_hol z‖ ≤
          greenWirtingerRemainderConst m r *
            ((∫ w in ball (0 : ℂ) 1, |f w|) +
              PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1))) ∧
      PaperLib.Real.oscOn U (sphere (0 : ℂ) 1) =
        PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1) := by
  intro U; have hf1 := integrableOn_of_memLp_ball hp hf; let c₀ : ℝ := U_reg 1
  have hU_sph_c : ContinuousOn (fun ζ : ℂ ↦ ((U_reg ζ - c₀ : ℝ) : ℂ)) (sphere (0 : ℂ) |1|) :=
    Complex.continuous_ofReal.continuousOn.comp ((hU_cont.mono (by simpa only [abs_one] using
      sphere_subset_closedBall)).sub continuousOn_const) (mapsTo_univ _ _)
  have hU_circ_c : CircleIntegrable (fun ζ : ℂ ↦ ((U_reg ζ - c₀ : ℝ) : ℂ)) 0 1 :=
    hU_sph_c.circleIntegrable'
  have hU_circ_r : CircleIntegrable (fun ζ : ℂ ↦ U_reg ζ - c₀) 0 1 :=
    ((hU_cont.mono (by simpa using sphere_subset_closedBall)).sub
      continuousOn_const).circleIntegrable (by norm_num)
  have hU_circ0 : CircleIntegrable U_reg 0 1 :=
    (hU_cont.mono (by simpa using sphere_subset_closedBall)).circleIntegrable (by norm_num)
  let F_P : ℂ → ℂ := fun z ↦
    Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • ((U_reg ζ - c₀ : ℝ) : ℂ)) 0 1
  have hFP_ana : AnalyticOnNhd ℂ F_P (sphere (0 : ℂ) |1|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hU_circ_c
  let g₁_hol : ℂ → ℂ := fun z ↦
    -(4 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, conj w / (1 - conj w * z) * (f w : ℂ)
  let g₂_hol : ℂ → ℂ := fun z ↦ (2 : ℂ)⁻¹ * deriv F_P z
  let g_hol : ℂ → ℂ := fun z ↦ g₁_hol z + g₂_hol z
  have hg₁_diff : DifferentiableOn ℂ g₁_hol (ball (0 : ℂ) 1) := by
    let F₃ : ℂ → ℂ := fun z ↦ -(2 * Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1,
      Complex.log (1 - conj w * z) * (f w : ℂ)
    have hF₃_ana : AnalyticOnNhd ℂ F₃ (ball (0 : ℂ) 1) := DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hasDerivAt_reflectedHolomorphic hf1 hz).differentiableAt.differentiableWithinAt)
      isOpen_ball
    have hd_ana : AnalyticOnNhd ℂ (deriv F₃) (ball (0 : ℂ) 1) := fun z hz ↦ (hF₃_ana z hz).deriv
    exact (hd_ana.differentiableOn.const_mul (-(2 : ℂ)⁻¹)).congr fun z hz ↦
      (neg_half_deriv_reflectedHolomorphic_eq hf1 hz).symm
  have hg₂_diff : DifferentiableOn ℂ g₂_hol (ball (0 : ℂ) 1) := by
    have hsub : ball (0 : ℂ) 1 ⊆ (sphere (0 : ℂ) |1|)ᶜ := fun z hz hzs ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hzs; exact (mem_ball_zero_iff.mp hz).ne hzs
    have hd_ana : AnalyticOnNhd ℂ (deriv F_P) (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hFP_ana z (hsub hz)).deriv
    exact hd_ana.differentiableOn.const_mul _
  refine ⟨g_hol, hg₁_diff.add hg₂_diff, ?_, ?_,
    PaperLib.Real.oscOn_add_mul_log_norm_sphere (2 * γ)⟩
  · intro z hz
    have hz_not_sph : z ∉ sphere (0 : ℂ) |1| := by
      rw [abs_one, mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp hz.1).ne
    have hU_eq : (fun w ↦ (U w : ℂ)) =ᶠ[𝓝 z] (fun w ↦ (greenPotentialUnitDisk f w : ℂ)) +
        (((fun w ↦ ((F_P w).re : ℂ)) + fun _ ↦ (c₀ : ℂ)) +
          fun w ↦ ((2 * γ * Real.log ‖w‖ : ℝ) : ℂ)) := by
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz] with w hw
      have hw_not_sph : w ∉ sphere (0 : ℂ) |1| := by
        rw [abs_one, mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp hw.1).ne
      have hrep := eq_greenPotentialUnitDisk_add_planarPoissonIntegral hp hf hf_cd hU_cont hU_cd
        hU_lap hw.1
      have hPI : planarPoissonIntegral U_reg 0 1 w = (F_P w).re + c₀ := by
        have hsub := planarPoissonIntegral_sub_const hU_circ0 (by simpa only [abs_one] using hw.1)
          c₀
        have hre := re_circleAverage_herglotzRieszKernel_smul hU_circ_r hw_not_sph
        rw [← poissonKernel_eq_re_herglotzRieszKernel] at hre
        have hre' : (F_P w).re = Real.circleAverage
            (fun ζ ↦ poissonKernel 0 w ζ * (U_reg ζ - c₀)) 0 1 := by
          simpa only [F_P, smul_eq_mul, Pi.mul_def] using hre
        linarith
      simp only [U, Pi.add_apply, hrep, hPI]; push_cast; ring
    have hv_d : DifferentiableAt ℝ (fun w ↦ (greenPotentialUnitDisk f w : ℂ)) z :=
      ((contDiffAt_greenPotentialUnitDisk hp hf hf_cd hz).differentiableAt (by
        norm_num)).ofReal_comp
    have hFP_at : DifferentiableAt ℂ F_P z := (hFP_ana z hz_not_sph).differentiableAt
    have hFP_re_d : DifferentiableAt ℝ (fun w ↦ ((F_P w).re : ℂ)) z :=
      (Complex.reCLM.differentiableAt.comp z (hFP_at.restrictScalars ℝ)).ofReal_comp
    have hlog_d : DifferentiableAt ℝ (fun w : ℂ ↦ ((2 * γ * Real.log ‖w‖ : ℝ) : ℂ)) z :=
      (((contDiffAt_planarNewtonianKernel (n := 1) hz.2).differentiableAt one_ne_zero).const_mul
        (-4 * Real.pi * γ)).ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
          simp only [planarNewtonianKernel_def]; congr 1; field_simp [Real.pi_ne_zero]; ring)
    rw [hU_eq.wirtingerDeriv_eq, wirtingerDeriv_add hv_d
      ((hFP_re_d.add (differentiableAt_const _)).add hlog_d), add_apply,
      wirtingerDeriv_add (hFP_re_d.add (differentiableAt_const _)) hlog_d, add_apply,
      wirtingerDeriv_add hFP_re_d (differentiableAt_const _), add_apply,
      show wirtingerDeriv (fun _ : ℂ ↦ (c₀ : ℂ)) z 1 = 0 by simp, add_zero,
      wirtingerDeriv_greenPotentialUnitDisk hp hf hf_cd hz,
      wirtingerDeriv_re_of_differentiableAt hFP_at, wirtingerDeriv_two_mul_log_norm hz.2]
    dsimp [g_hol, g₁_hol, g₂_hol]; ring
  · intro r _ hr1 m z hz
    let ρ : ℝ := (1 + r) / 2; let d : ℝ := (1 - r) / 2
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
    have hbdd_sph : BddAbove (U_reg '' sphere (0 : ℂ) 1) :=
      ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
        (hU_cont.mono sphere_subset_closedBall)).bddAbove
    have hblw_sph : BddBelow (U_reg '' sphere (0 : ℂ) 1) :=
      ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
        (hU_cont.mono sphere_subset_closedBall)).bddBelow
    have hosc_nn : 0 ≤ PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1) :=
      PaperLib.Real.oscOn_nonneg hbdd_sph hblw_sph
    have hF1_nn : 0 ≤ ∫ w in ball (0 : ℂ) 1, |f w| := integral_nonneg fun _ ↦ abs_nonneg _
    let K₀ : ℝ := max ((4 * Real.pi * d)⁻¹) (d⁻¹ ^ 2)
    let M_ρ : ℝ :=
      K₀ * ((∫ w in ball (0 : ℂ) 1, |f w|) + PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1))
    have hbound_ρ : ∀ ζ ∈ closedBall (0 : ℂ) ρ, ‖g_hol ζ‖ ≤ M_ρ := fun ζ hζ ↦ by
      have hζ_norm := mem_closedBall_zero_iff.mp hζ
      have hζ_not_sph : ζ ∉ sphere (0 : ℂ) |1| := by
        rw [abs_one, mem_sphere_zero_iff_norm]; linarith
      have hg₁_le : ‖g₁_hol ζ‖ ≤ (4 * Real.pi * d)⁻¹ * ∫ w in ball (0 : ℂ) 1, |f w| := by
        dsimp [g₁_hol]; rw [norm_mul, norm_neg, norm_inv, Complex.norm_mul,
          show ‖(4 : ℂ)‖ = 4 by simp, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hint_norm : ‖∫ w in ball (0 : ℂ) 1, conj w / (1 - conj w * ζ) * (f w : ℂ)‖ ≤
            d⁻¹ * ∫ w in ball (0 : ℂ) 1, |f w| := by
          refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ((hf1.abs).const_mul d⁻¹) ?_).trans_eq
            (integral_const_mul _ _))
          filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
          have hw1 := (mem_ball_zero_iff.mp hw).le
          have hprod : ‖conj w * ζ‖ ≤ ρ := by
            rw [norm_mul, Complex.norm_conj]
            exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans hζ_norm
          have hden : d ≤ ‖1 - conj w * ζ‖ := by
            have := norm_sub_norm_le 1 (conj w * ζ); rw [norm_one] at this
            dsimp [d, ρ] at hprod ⊢; linarith
          rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            ((div_le_div₀ zero_le_one hw1 hd_pos hden).trans_eq (one_div d)) (abs_nonneg _)
        calc (4 * Real.pi)⁻¹ * ‖∫ w in ball (0 : ℂ) 1, conj w / (1 - conj w * ζ) * (f w : ℂ)‖
            ≤ (4 * Real.pi)⁻¹ * (d⁻¹ * ∫ w in ball (0 : ℂ) 1, |f w|) := by gcongr
          _ = (4 * Real.pi * d)⁻¹ * ∫ w in ball (0 : ℂ) 1, |f w| := by
            field_simp [Real.pi_ne_zero, hd_pos.ne']
      have hg₂_le : ‖g₂_hol ζ‖ ≤ d⁻¹ ^ 2 * PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1) := by
        dsimp [g₂_hol]
        rw [show deriv F_P ζ = Real.circleAverage (fun ξ ↦ (2 * ξ / (ξ - ζ) ^ 2) •
            ((U_reg ξ - c₀ : ℝ) : ℂ)) 0 1 from (hasDerivAt_circleAverage_herglotzRieszKernel_smul
              hU_circ_c hζ_not_sph).deriv, norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by simp]
        have hker_cont : ContinuousOn (fun ξ : ℂ ↦ 2 * ξ / (ξ - ζ) ^ 2) (sphere (0 : ℂ) |1|) :=
          ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ ↦ pow_ne_zero 2 (by
            rw [abs_one, mem_sphere_zero_iff_norm] at hξ
            exact sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hξ])
        have hca_le : ‖Real.circleAverage (fun ξ ↦ (2 * ξ / (ξ - ζ) ^ 2) •
            ((U_reg ξ - c₀ : ℝ) : ℂ)) 0 1‖ ≤
            2 * d⁻¹ ^ 2 * PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1) := by
          refine Real.norm_circleAverage_le_circleAverage_norm.trans
            (Real.circleAverage_mono_on_of_le_circle (hker_cont.smul
              hU_sph_c).norm.circleIntegrable' fun ξ hξ ↦ ?_)
          rw [abs_one] at hξ; have hξ_norm := mem_sphere_zero_iff_norm.mp hξ
          have hden : d ≤ ‖ξ - ζ‖ := by
            have := norm_sub_norm_le ξ ζ; rw [hξ_norm] at this; dsimp [d, ρ] at hζ_norm ⊢; linarith
          rw [norm_smul, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, hξ_norm, mul_one,
            norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (by rw [div_eq_mul_inv, ← inv_pow]; gcongr)
            (PaperLib.Real.abs_sub_le_oscOn hbdd_sph hblw_sph hξ (by simp))
            (abs_nonneg _) (by positivity)
        calc 2⁻¹ * ‖Real.circleAverage _ 0 1‖
            ≤ 2⁻¹ * (2 * d⁻¹ ^ 2 * PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1)) := by gcongr
          _ = d⁻¹ ^ 2 * PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1) := by ring
      calc ‖g_hol ζ‖ ≤ ‖g₁_hol ζ‖ + ‖g₂_hol ζ‖ := norm_add_le _ _
        _ ≤ K₀ * (∫ w in ball (0 : ℂ) 1, |f w|) +
              K₀ * PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1) :=
            (add_le_add hg₁_le hg₂_le).trans (add_le_add (mul_le_mul_of_nonneg_right
              (le_max_left _ _) hF1_nn) (mul_le_mul_of_nonneg_right (le_max_right _ _) hosc_nn))
        _ = M_ρ := by dsimp [M_ρ]; ring
    have hcb_sub_ρ : closedBall z d ⊆ closedBall (0 : ℂ) ρ := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff]
      have hζz : ‖ζ - z‖ ≤ d := by simpa [mem_closedBall, dist_eq_norm] using hζ
      calc ‖ζ‖ = ‖(ζ - z) + z‖ := by ring_nf
        _ ≤ ‖ζ - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ρ := by dsimp [d, ρ] at hζz ⊢; linarith [mem_closedBall_zero_iff.mp hz]
    have h_diff_cl : DiffContOnCl ℂ g_hol (ball z d) :=
      (((hg₁_diff.add hg₂_diff).mono (hcb_sub_ρ.trans (closedBall_subset_ball hρ_lt))).mono
        closure_ball_subset_closedBall).diffContOnCl
    calc ‖iteratedDeriv m g_hol z‖ ≤ m.factorial * M_ρ / d ^ m :=
          Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hd_pos h_diff_cl
            fun ζ hζ ↦ hbound_ρ ζ (hcb_sub_ρ (sphere_subset_closedBall hζ))
      _ = greenWirtingerRemainderConst m r *
            ((∫ w in ball (0 : ℂ) 1, |f w|) + PaperLib.Real.oscOn U_reg (sphere (0 : ℂ) 1)) := by
          rw [greenWirtingerRemainderConst_def]; dsimp [M_ρ, K₀, d]
          rw [div_eq_mul_inv, ← inv_pow]; ring

end PaperLib.PDE.PlanarPoisson


/-! ### Non-vacuity and sharpness witnesses -/

namespace PaperLib.PDE.PlanarPoisson

/-- Active `[Nontrivial]` witness for the unit-disk Green–Poisson representation: `U_reg z = ‖z‖^2`
with constant source `f = -4` satisfies all hypotheses of
`eq_greenPotentialUnitDisk_add_planarPoissonIntegral` and yields
`greenPotentialUnitDisk (-4) 0 = -1`. -/
theorem greenPotentialUnitDisk_const_neg_four_zero :
    greenPotentialUnitDisk (fun _ ↦ (-4 : ℝ)) 0 = -1 := by
  let U_reg : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) := ⟨by simpa using measure_ball_lt_top⟩
  have hf_lp : MemLp (fun _ : ℂ ↦ (-4 : ℝ)) (ENNReal.ofReal 2)
      (volume.restrict (ball (0 : ℂ) 1)) := memLp_const (-4)
  have hU_cd : ContDiff ℝ 2 U_reg := by
    have heq : U_reg = fun z : ℂ ↦ z.re * z.re + z.im * z.im := by
      ext z; simp [U_reg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hU_lap : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, Δ U_reg z = -(-4 : ℝ) := fun z _ ↦ by
    dsimp [U_reg]; rw [laplacian_norm_sq, Complex.finrank_real_complex]; norm_num
  have hrep := eq_greenPotentialUnitDisk_add_planarPoissonIntegral one_lt_two hf_lp
    contDiffOn_const hU_cd.continuous.continuousOn hU_cd.contDiffOn hU_lap (mem_ball_self one_pos)
  have hPI : planarPoissonIntegral U_reg 0 1 0 = 1 := by
    have hcongr : planarPoissonIntegral U_reg 0 1 0 =
        planarPoissonIntegral (fun _ ↦ (1 : ℝ)) 0 1 0 :=
      planarPoissonIntegral_congr_sphere fun z hz ↦ by
        rw [abs_one, mem_sphere_zero_iff_norm] at hz; simp [U_reg, hz]
    rw [hcongr, planarPoissonIntegral_const (by simp)]
  have hU0 : U_reg 0 = 0 := by simp [U_reg]
  linarith

end PaperLib.PDE.PlanarPoisson
