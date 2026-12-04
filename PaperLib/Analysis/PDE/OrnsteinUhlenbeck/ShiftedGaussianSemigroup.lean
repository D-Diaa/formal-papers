/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.ParabolicComparison
public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.ShiftedGaussianNorm

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Shifted-Gaussian Semigroup Contraction, Smoothing, and Hypercontractivity

Shifted-Gaussian $L^2$ and $L^4$ contractions, pointwise $L^\infty \leftarrow L^{2, r}_\rho$
smoothing, shift-radius creation, and $L^{4, 2r}_\rho \leftarrow L^{2, r}_\rho$
hypercontractivity bounds for the Ornstein–Uhlenbeck drift semigroup $\mathcal{S}_0(\Delta)$,
proved under standard Lean axioms.

## Main results

* `PaperLib.OrnsteinUhlenbeck.ouDriftSemigroup_shiftedGaussianNorm_two_le`: shifted $L^{2, r}_\rho$
  contraction of $\mathcal{S}_0(\Delta)$ with radius expansion $r \mapsto e^{\Delta / 2} r$.
* `PaperLib.OrnsteinUhlenbeck.ouDriftSemigroup_shiftedGaussianNorm_four_le`: shifted
  $L^{4, r}_\rho$ contraction of $\mathcal{S}_0(\Delta)$.
* `PaperLib.OrnsteinUhlenbeck.ouDriftSemigroup_one_pointwise_le`: pointwise
  $L^\infty \leftarrow L^{2, e^{-1/2}|y|}_\rho$ smoothing bound for $\mathcal{S}_0(1)$.
* `PaperLib.OrnsteinUhlenbeck.ouDriftSemigroup_one_shiftedGaussianNorm_le`: shift-radius creation
  bound $\|\mathcal{S}_0(1) f\|_{L^{2, K_0}_\rho} \le C(n, K_0) \|f\|_{L^{2, 0}_\rho}$.
* `PaperLib.OrnsteinUhlenbeck.ouDriftSemigroup_log4_shiftedGaussianNorm_four_le`: hypercontractive
  bound $\|\mathcal{S}_0(\log 4) f\|_{L^{4, 2r}_\rho} \le C(n) \|f\|_{L^{2, r}_\rho}$.

## References

* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*,
  Comm. Partial Differential Equations 17 (1992), no. 9–10, 1567–1596,
  doi:10.1080/03605309208820896.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626,
  doi:10.3934/dcds.2015.35.3585.

## Tags

Ornstein-Uhlenbeck, shifted Gaussian norm, hypercontractivity, parabolic smoothing
-/

public section

namespace PaperLib.OrnsteinUhlenbeck

open _root_.MeasureTheory Real Set Filter PaperLib.MeasureTheory
open scoped Topology Convolution RealInnerProductSpace NNReal


/-! ### Part 1: Semigroup Integrability, Pointwise Jensen, and Gaussian Expectation Identity -/

private theorem integrable_heatKernel_mul_bdd {n : ℕ} {t M : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ z, |f z| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ f z * TauCeti.heatKernel t (z - x)) := by
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) ↦ f z * TauCeti.heatKernel t (z - x)) volume :=
    hf_meas.mul ((TauCeti.contDiff_heatKernel (k := 0) t).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  refine (((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht).comp_sub_right
    x).const_mul M).mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos ht _).le]
  exact mul_le_mul_of_nonneg_right (hf_bdd z) (TauCeti.heatKernel_pos ht _).le

private theorem integrable_heatKernel_one_mul_comp {n : ℕ} {M : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ z, |f z| ≤ M) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.heatKernel 1 w * f (x - c • w)) := by
  have hmeas : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.heatKernel 1 w * f (x - c • w)) volume := by
    refine (TauCeti.contDiff_heatKernel (k := 0) 1).continuous.aestronglyMeasurable.mul ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_smul, sub_zero]; exact aestronglyMeasurable_const
    · exact hf_meas.comp_quasiMeasurePreserving
        ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_smul volume hc))
  refine ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) one_pos).mul_const
    M).mono' hmeas (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos w).le]
  exact mul_le_mul_of_nonneg_left (hf_bdd _) (TauCeti.heatKernel_pos one_pos w).le

private theorem ouDriftSemigroup_abs_le {n : ℕ} {Δ M : ℝ} (_hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ z, |f z| ≤ M) (y : EuclideanSpace ℝ (Fin n)) :
    |ouDriftSemigroup Δ f y| ≤ M := by
  rw [ouDriftSemigroup_def]
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel 1 w * M) :=
    (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) one_pos).mul_const M
  calc |∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel 1 w *
          f (Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w)|
      = ‖∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel 1 w *
          f (Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ w : EuclideanSpace ℝ (Fin n), ‖TauCeti.heatKernel 1 w *
          f (Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel 1 w * M :=
        integral_mono (integrable_heatKernel_one_mul_comp hf_meas hf_bdd _ _).norm hdom fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos w).le]
          exact mul_le_mul_of_nonneg_left (hf_bdd _) (TauCeti.heatKernel_pos one_pos w).le
    _ = M := by rw [integral_mul_const, TauCeti.integral_heatKernel one_pos, one_mul]

private theorem ouDriftSemigroup_aestronglyMeasurable {n : ℕ} {Δ M : ℝ} (hΔ : 0 ≤ Δ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ z, |f z| ≤ M) :
    AEStronglyMeasurable (ouDriftSemigroup Δ f) volume := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · simpa using hf_meas
  · have hv : 0 < 1 - Real.exp (-Δ) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hΔ_pos))
    have hEq : ouDriftSemigroup Δ f =
        (TauCeti.heatKernel (1 - Real.exp (-Δ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ∘
          fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-Δ / 2) • y := by
      funext y
      rw [Function.comp_apply, ouDriftSemigroup_eq_integral hΔ_pos, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          TauCeti.heatKernel (1 - Real.exp (-Δ)) z * f (Real.exp (-Δ / 2) • y - z))
        volume (Real.exp (-Δ / 2) • y)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      have heven : TauCeti.heatKernel (1 - Real.exp (-Δ)) (Real.exp (-Δ / 2) • y - z) =
          TauCeti.heatKernel (1 - Real.exp (-Δ)) (z - Real.exp (-Δ / 2) • y) := by
        simpa [neg_sub] using
          TauCeti.heatKernel_neg (1 - Real.exp (-Δ)) (z - Real.exp (-Δ / 2) • y)
      dsimp only; rw [sub_sub_cancel, heven, mul_comm]
    rw [hEq]
    have hM_ae : ∀ᵐ z : EuclideanSpace ℝ (Fin n), ‖f z‖ ≤ M :=
      Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hf_bdd z
    have hconv_cont : Continuous
        (TauCeti.heatKernel (1 - Real.exp (-Δ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
      (TauCeti.contDiff_heatKernel_convolution hv hM_ae).continuous
    have hsmul : Continuous
        (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-Δ / 2) • y) := by fun_prop
    exact (hconv_cont.comp hsmul).aestronglyMeasurable

private theorem ouDriftSemigroup_sq_le {n : ℕ} {Δ M : ℝ} (_hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ z, |f z| ≤ M) (y : EuclideanSpace ℝ (Fin n)) :
    (ouDriftSemigroup Δ f y) ^ 2 ≤ ouDriftSemigroup Δ (fun z ↦ (f z) ^ 2) y := by
  set A := ouDriftSemigroup Δ f y
  set x := Real.exp (-Δ / 2) • y
  set c := Real.sqrt (1 - Real.exp (-Δ))
  have hf2_meas : AEStronglyMeasurable (fun z ↦ (f z) ^ 2) volume := hf_meas.pow 2
  have hf2_bdd : ∀ z, |(f z) ^ 2| ≤ M ^ 2 := fun z ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd z) 2
  have h1 := integrable_heatKernel_one_mul_comp hf2_meas hf2_bdd x c
  have h2 := (integrable_heatKernel_one_mul_comp hf_meas hf_bdd x c).const_mul (2 * A)
  have h3 : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel 1 w * A ^ 2) :=
    (TauCeti.integrable_heatKernel one_pos).mul_const (A ^ 2)
  have hnn : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin n),
      TauCeti.heatKernel 1 w * (f (x - c • w) - A) ^ 2 :=
    integral_nonneg fun w ↦ mul_nonneg (TauCeti.heatKernel_pos one_pos w).le (sq_nonneg _)
  have hexp : (fun w : EuclideanSpace ℝ (Fin n) ↦
        TauCeti.heatKernel 1 w * (f (x - c • w) - A) ^ 2) =
      fun w ↦ (TauCeti.heatKernel 1 w * (f (x - c • w)) ^ 2 -
        2 * A * (TauCeti.heatKernel 1 w * f (x - c • w))) +
        TauCeti.heatKernel 1 w * A ^ 2 := by funext w; ring
  have h12 : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.heatKernel 1 w * (f (x - c • w)) ^ 2 -
        2 * A * (TauCeti.heatKernel 1 w * f (x - c • w))) := h1.sub h2
  rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_mul_const,
    TauCeti.integral_heatKernel one_pos, one_mul] at hnn
  have hA : ∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel 1 w * f (x - c • w) = A :=
    (ouDriftSemigroup_def Δ f y).symm
  have hA2 : ∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel 1 w * (f (x - c • w)) ^ 2 =
      ouDriftSemigroup Δ (fun z ↦ (f z) ^ 2) y :=
    (ouDriftSemigroup_def Δ (fun z ↦ (f z) ^ 2) y).symm
  rw [hA, hA2] at hnn; nlinarith

private theorem ouDriftSemigroup_pow_four_le {n : ℕ} {Δ M : ℝ} (hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ z, |f z| ≤ M) (y : EuclideanSpace ℝ (Fin n)) :
    (ouDriftSemigroup Δ f y) ^ 4 ≤ ouDriftSemigroup Δ (fun z ↦ (f z) ^ 4) y := by
  have h1 := ouDriftSemigroup_sq_le (Δ := Δ) hM hf_meas hf_bdd y
  have hf2_meas : AEStronglyMeasurable (fun z ↦ (f z) ^ 2) volume := hf_meas.pow 2
  have h2 := ouDriftSemigroup_sq_le (Δ := Δ) (M := M ^ 2) (sq_nonneg M) hf2_meas
    (fun z ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd z) 2) y
  have hsq : ((ouDriftSemigroup Δ f y) ^ 2) ^ 2 ≤
      (ouDriftSemigroup Δ (fun z ↦ (f z) ^ 2) y) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h4 : (fun z ↦ ((f z) ^ 2) ^ 2) = fun z ↦ (f z) ^ 4 := by funext z; ring
  rw [h4] at h2
  calc (ouDriftSemigroup Δ f y) ^ 4 = ((ouDriftSemigroup Δ f y) ^ 2) ^ 2 := by ring
    _ ≤ (ouDriftSemigroup Δ (fun z ↦ (f z) ^ 2) y) ^ 2 := hsq
    _ ≤ ouDriftSemigroup Δ (fun z ↦ (f z) ^ 4) y := h2

private theorem integral_heatKernel_ou_conv {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (z ξ : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        TauCeti.heatKernel (1 - Real.exp (-Δ)) (z - Real.exp (-Δ / 2) • y) *
          TauCeti.heatKernel 1 (y - ξ) =
      TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ) := by
  let E := EuclideanSpace ℝ (Fin n)
  set v : ℝ := 1 - Real.exp (-Δ)
  set ω : ℝ := Real.exp (-Δ / 2)
  have hv : 0 < v := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hΔ))
  have hω : 0 < ω := Real.exp_pos _
  have hω2 : ω ^ 2 = Real.exp (-Δ) := by
    dsimp only [ω]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hsum : v + ω ^ 2 = 1 := by rw [hω2]; dsimp only [v]; ring
  have hscale : ∀ u : E,
      (ω ^ Module.finrank ℝ E)⁻¹ * TauCeti.heatKernel 1 (ω⁻¹ • u - ξ) =
        TauCeti.heatKernel (ω ^ 2) (u - ω • ξ) := fun u ↦ by
    have h1 := TauCeti.heatKernel_eq_mul_heatKernel_one_smul (E := E) (t := ω ^ 2)
      (sq_nonneg ω) (u - ω • ξ)
    have hsqrt : Real.sqrt (ω ^ 2) = ω := Real.sqrt_sq hω.le
    rw [hsqrt, smul_sub, inv_smul_smul₀ hω.ne', inv_pow] at h1
    exact h1.symm
  have hsub : ∫ y : E, TauCeti.heatKernel v (z - ω • y) * TauCeti.heatKernel 1 (y - ξ) =
      ∫ u : E, TauCeti.heatKernel v (z - u) * TauCeti.heatKernel (ω ^ 2) (u - ω • ξ) := by
    have hrew : (fun y : E ↦
          TauCeti.heatKernel v (z - ω • y) * TauCeti.heatKernel 1 (y - ξ)) =
        fun y : E ↦ (fun u : E ↦ TauCeti.heatKernel v (z - u) *
          TauCeti.heatKernel 1 (ω⁻¹ • u - ξ)) (ω • y) := by
      funext y; simp [inv_smul_smul₀ hω.ne']
    rw [hrew, Measure.integral_comp_smul_of_nonneg volume
      (fun u : E ↦ TauCeti.heatKernel v (z - u) * TauCeti.heatKernel 1 (ω⁻¹ • u - ξ)) ω
      (hR := hω.le), smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [← hscale u]; ring
  rw [hsub]
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := E) hv (sq_pos_of_pos hω))
    (z - ω • ξ)
  rw [hsum] at hconv
  rw [← hconv, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun w : E ↦ TauCeti.heatKernel v w * TauCeti.heatKernel (ω ^ 2) (z - ω • ξ - w))
    volume z]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [show z - ω • ξ - (z - u) = u - ω • ξ by abel]

private theorem integral_ouDriftSemigroup_mul_heatKernel {n : ℕ} {Δ M : ℝ}
    (hΔ : 0 < Δ) (_hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ z, |f z| ≤ M)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), ouDriftSemigroup Δ f y * TauCeti.heatKernel 1 (y - ξ) =
      ∫ z : EuclideanSpace ℝ (Fin n), f z *
        TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ) := by
  let E := EuclideanSpace ℝ (Fin n)
  set v : ℝ := 1 - Real.exp (-Δ)
  set ω : ℝ := Real.exp (-Δ / 2)
  have hv : 0 < v := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hΔ))
  have hprod_int : Integrable (Function.uncurry fun y z : E ↦
      f z * TauCeti.heatKernel v (z - ω • y) * TauCeti.heatKernel 1 (y - ξ))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun y z : E ↦
        f z * TauCeti.heatKernel v (z - ω • y) * TauCeti.heatKernel 1 (y - ξ))
        (volume.prod volume) := by
      have hc1 : Continuous (fun p : E × E ↦ TauCeti.heatKernel v (p.2 - ω • p.1)) :=
        (TauCeti.contDiff_heatKernel (k := 0) v).continuous.comp (by fun_prop)
      have hc2 : Continuous (fun p : E × E ↦ TauCeti.heatKernel 1 (p.1 - ξ)) :=
        (TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_fst.sub continuous_const)
      exact (hf_meas.comp_snd.mul hc1.aestronglyMeasurable).mul hc2.aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
    · dsimp only [Function.uncurry]
      exact (integrable_heatKernel_mul_bdd hv hf_meas hf_bdd (ω • y)).mul_const _
    · refine ((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ |>.const_mul
        M).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
      · exact hmeas.norm.integral_prod_right'
      · have hnorm_le : ∫ z : E, ‖f z * TauCeti.heatKernel v (z - ω • y) *
            TauCeti.heatKernel 1 (y - ξ)‖ ≤ M * TauCeti.heatKernel 1 (y - ξ) := by
          calc ∫ z : E, ‖f z * TauCeti.heatKernel v (z - ω • y) *
                TauCeti.heatKernel 1 (y - ξ)‖
              ≤ ∫ z : E,
                  M * TauCeti.heatKernel v (z - ω • y) * TauCeti.heatKernel 1 (y - ξ) :=
                integral_mono
                  ((integrable_heatKernel_mul_bdd hv hf_meas hf_bdd (ω • y)).mul_const _).norm
                  ((((TauCeti.integrable_heatKernel (E := E) hv).comp_sub_right _).const_mul
                    M).mul_const _) fun z ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul,
                    abs_of_nonneg (TauCeti.heatKernel_pos hv _).le,
                    abs_of_nonneg (TauCeti.heatKernel_pos one_pos _).le]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf_bdd z)
                    (TauCeti.heatKernel_pos hv _).le) (TauCeti.heatKernel_pos one_pos _).le
            _ = M * TauCeti.heatKernel 1 (y - ξ) := by
                rw [integral_mul_const, integral_const_mul,
                  integral_sub_right_eq_self (TauCeti.heatKernel (E := E) v),
                  TauCeti.integral_heatKernel hv, mul_one]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hnorm_le
  have hlhs : ∫ y : E, ouDriftSemigroup Δ f y * TauCeti.heatKernel 1 (y - ξ) =
      ∫ y : E, ∫ z : E,
        f z * TauCeti.heatKernel v (z - ω • y) * TauCeti.heatKernel 1 (y - ξ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [ouDriftSemigroup_eq_integral hΔ, ← integral_mul_const]
  rw [hlhs, integral_integral_swap hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hfac : (fun y : E ↦
        f z * TauCeti.heatKernel v (z - ω • y) * TauCeti.heatKernel 1 (y - ξ)) =
      fun y : E ↦
        f z * (TauCeti.heatKernel v (z - ω • y) * TauCeti.heatKernel 1 (y - ξ)) := by
    funext y; ring
  rw [hfac, integral_const_mul, integral_heatKernel_ou_conv hΔ z ξ]

/-- **Shifted-Gaussian $L^2$ contraction for the Ornstein–Uhlenbeck drift semigroup**:
`‖S₀(Δ) f‖_{L^{2, e^{Δ/2} r}_ρ} ≤ ‖f‖_{L^{2, r}_ρ}` for all `Δ ≥ 0`, `r ≥ 0`, and bounded
measurable `f`. -/
theorem ouDriftSemigroup_shiftedGaussianNorm_two_le {n : ℕ} {Δ r M : ℝ}
    (hΔ : 0 ≤ Δ) (hr : 0 ≤ r) (hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M) :
    shiftedGaussianNorm 2 (Real.exp (Δ / 2) * r) (ouDriftSemigroup Δ f) ≤
      shiftedGaussianNorm 2 r f := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · simp
  · rw [shiftedGaussianNorm_def]
    have hr' : 0 ≤ Real.exp (Δ / 2) * r := by positivity
    refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr'⟩) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξ' : Real.exp (-Δ / 2) • ξ ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hξ ⊢
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-Δ / 2) * ‖ξ‖ ≤ Real.exp (-Δ / 2) * (Real.exp (Δ / 2) * r) :=
            mul_le_mul_of_nonneg_left hξ (Real.exp_pos _).le
        _ = (Real.exp (-Δ / 2) * Real.exp (Δ / 2)) * r := by ring
        _ = r := by rw [← Real.exp_add, show -Δ / 2 + Δ / 2 = 0 by ring, Real.exp_zero, one_mul]
    have hf2_meas : AEStronglyMeasurable (fun z ↦ (f z) ^ 2) volume := hf_meas.pow 2
    have hf2_bdd : ∀ z, |(f z) ^ 2| ≤ M ^ 2 := fun z ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd z) 2
    have hint_le : ∫ y, |ouDriftSemigroup Δ f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
        ∫ z, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ) := by
      calc ∫ y, |ouDriftSemigroup Δ f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
          ≤ ∫ y, ouDriftSemigroup Δ (fun z ↦ (f z) ^ 2) y *
              TauCeti.heatKernel 1 (y - ξ) := by
            refine integral_mono
              (integrable_heatKernel_mul_bdd one_pos (M := M ^ 2)
                (((ouDriftSemigroup_aestronglyMeasurable hΔ hf_meas hf_bdd).norm).pow 2 |>.congr
                  (Filter.Eventually.of_forall fun y ↦ by
                    dsimp only [Pi.pow_apply]; rw [Real.rpow_two, Real.norm_eq_abs]))
                (fun y ↦ by
                  rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _)]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (ouDriftSemigroup_abs_le hM hf_meas hf_bdd y) 2) ξ)
              (integrable_heatKernel_mul_bdd one_pos (M := M ^ 2)
                (ouDriftSemigroup_aestronglyMeasurable hΔ hf2_meas hf2_bdd)
                (fun y ↦ ouDriftSemigroup_abs_le (sq_nonneg M) hf2_meas hf2_bdd y) ξ)
              fun y ↦ ?_
            rw [Real.rpow_two, sq_abs]
            exact mul_le_mul_of_nonneg_right (ouDriftSemigroup_sq_le hM hf_meas hf_bdd y)
              (TauCeti.heatKernel_pos one_pos _).le
        _ = ∫ z, (f z) ^ 2 * TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ) :=
            integral_ouDriftSemigroup_mul_heatKernel hΔ_pos (sq_nonneg M) hf2_meas hf2_bdd ξ
        _ = ∫ z, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
              dsimp only; rw [Real.rpow_two, sq_abs])
    have hrpow : (∫ y, |ouDriftSemigroup Δ f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^
          (1 / 2 : ℝ) ≤
        (∫ z, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ)) ^
          (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (TauCeti.heatKernel_pos one_pos _).le) hint_le (by positivity)
    exact hrpow.trans (le_csSup (bddAbove_shiftedGaussianNorm_of_bdd two_pos hM hf_meas hf_bdd)
      ⟨Real.exp (-Δ / 2) • ξ, hξ', rfl⟩)

/-- **Shifted-Gaussian $L^4$ contraction for the Ornstein–Uhlenbeck drift semigroup**:
`‖S₀(Δ) f‖_{L^{4, e^{Δ/2} r}_ρ} ≤ ‖f‖_{L^{4, r}_ρ}` for all `Δ ≥ 0`, `r ≥ 0`, and bounded
measurable `f`. -/
theorem ouDriftSemigroup_shiftedGaussianNorm_four_le {n : ℕ} {Δ r M : ℝ}
    (hΔ : 0 ≤ Δ) (hr : 0 ≤ r) (hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M) :
    shiftedGaussianNorm 4 (Real.exp (Δ / 2) * r) (ouDriftSemigroup Δ f) ≤
      shiftedGaussianNorm 4 r f := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · simp
  · rw [shiftedGaussianNorm_def]
    have hr' : 0 ≤ Real.exp (Δ / 2) * r := by positivity
    refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr'⟩) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξ' : Real.exp (-Δ / 2) • ξ ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hξ ⊢
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-Δ / 2) * ‖ξ‖ ≤ Real.exp (-Δ / 2) * (Real.exp (Δ / 2) * r) :=
            mul_le_mul_of_nonneg_left hξ (Real.exp_pos _).le
        _ = (Real.exp (-Δ / 2) * Real.exp (Δ / 2)) * r := by ring
        _ = r := by rw [← Real.exp_add, show -Δ / 2 + Δ / 2 = 0 by ring, Real.exp_zero, one_mul]
    have hf4_meas : AEStronglyMeasurable (fun z ↦ (f z) ^ 4) volume := hf_meas.pow 4
    have hf4_bdd : ∀ z, |(f z) ^ 4| ≤ M ^ 4 := fun z ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd z) 4
    have hr4 : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
    have hint_le : ∫ y, |ouDriftSemigroup Δ f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
        ∫ z, |f z| ^ (4 : ℝ) * TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ) := by
      calc ∫ y, |ouDriftSemigroup Δ f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
          ≤ ∫ y, ouDriftSemigroup Δ (fun z ↦ (f z) ^ 4) y *
              TauCeti.heatKernel 1 (y - ξ) := by
            refine integral_mono
              (integrable_heatKernel_mul_bdd one_pos (M := M ^ 4)
                (((ouDriftSemigroup_aestronglyMeasurable hΔ hf_meas hf_bdd).pow 4).congr
                  (Filter.Eventually.of_forall fun y ↦ (hr4 _).symm))
                (fun y ↦ by
                  rw [hr4, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ 4),
                    show (ouDriftSemigroup Δ f y) ^ 4 = |ouDriftSemigroup Δ f y| ^ 4 by
                      rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ 4)]]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (ouDriftSemigroup_abs_le hM hf_meas hf_bdd y) 4) ξ)
              (integrable_heatKernel_mul_bdd one_pos (M := M ^ 4)
                (ouDriftSemigroup_aestronglyMeasurable hΔ hf4_meas hf4_bdd)
                (fun y ↦ ouDriftSemigroup_abs_le (by positivity) hf4_meas hf4_bdd y) ξ)
              fun y ↦ ?_
            rw [hr4]
            exact mul_le_mul_of_nonneg_right (ouDriftSemigroup_pow_four_le hM hf_meas hf_bdd y)
              (TauCeti.heatKernel_pos one_pos _).le
        _ = ∫ z, (f z) ^ 4 * TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ) :=
            integral_ouDriftSemigroup_mul_heatKernel hΔ_pos (by positivity) hf4_meas hf4_bdd ξ
        _ = ∫ z, |f z| ^ (4 : ℝ) * TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [hr4])
    have hrpow : (∫ y, |ouDriftSemigroup Δ f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^
          (1 / 4 : ℝ) ≤
        (∫ z, |f z| ^ (4 : ℝ) * TauCeti.heatKernel 1 (z - Real.exp (-Δ / 2) • ξ)) ^
          (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (TauCeti.heatKernel_pos one_pos _).le) hint_le (by positivity)
    exact hrpow.trans (le_csSup (bddAbove_shiftedGaussianNorm_of_bdd (by norm_num) hM hf_meas
      hf_bdd) ⟨Real.exp (-Δ / 2) • ξ, hξ', rfl⟩)

/-! ### Part 2: Weighted Gaussian Cauchy–Schwarz, Smoothing, and Hypercontractivity -/

/-- **Pointwise $L^\infty \leftarrow L^{2, e^{-1/2} |y|}_\rho$ smoothing for `S₀(1)`**. -/
theorem ouDriftSemigroup_one_pointwise_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M)
    (y : EuclideanSpace ℝ (Fin n)) :
    |ouDriftSemigroup 1 f y| ≤
      (1 - Real.exp (-1)) ^ (-(n : ℝ) / 2) *
        shiftedGaussianNorm 2 (Real.exp (-(1 : ℝ) / 2) * ‖y‖) f := by
  let E := EuclideanSpace ℝ (Fin n)
  set v : ℝ := 1 - Real.exp (-1)
  have hv_pos : 0 < v := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hv_le : v ≤ 1 := by dsimp only [v]; linarith [Real.exp_pos (-1 : ℝ)]
  set ξ : E := Real.exp (-(1 : ℝ) / 2) • y
  have hξ_mem : ξ ∈ Metric.closedBall (0 : E) (Real.exp (-(1 : ℝ) / 2) * ‖y‖) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hf2_meas : AEStronglyMeasurable (fun z ↦ (f z) ^ 2) volume := hf_meas.pow 2
  have hf2_bdd : ∀ z, |(f z) ^ 2| ≤ M ^ 2 := fun z ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd z) 2
  have hsq : (ouDriftSemigroup 1 f y) ^ 2 ≤
      v ^ (-(n : ℝ) / 2) * ∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - ξ) := by
    calc (ouDriftSemigroup 1 f y) ^ 2
        ≤ ouDriftSemigroup 1 (fun z ↦ (f z) ^ 2) y :=
          ouDriftSemigroup_sq_le hM hf_meas hf_bdd y
      _ = ∫ z : E, (f z) ^ 2 * TauCeti.heatKernel v (z - ξ) :=
          ouDriftSemigroup_eq_integral one_pos _ y
      _ ≤ ∫ z : E,
            v ^ (-(n : ℝ) / 2) * (|f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - ξ)) := by
          refine integral_mono (integrable_heatKernel_mul_bdd hv_pos hf2_meas hf2_bdd ξ)
            ((integrable_heatKernel_mul_bdd one_pos
              (hf2_meas.congr (Filter.Eventually.of_forall fun z ↦ by rw [Real.rpow_two, sq_abs]))
              (fun z ↦ by rw [Real.rpow_two, sq_abs]; exact hf2_bdd z) ξ).const_mul _)
            fun z ↦ ?_
          have hk := TauCeti.heatKernel_le_mul_heatKernel (E := E) hv_pos hv_le (z - ξ)
          rw [finrank_euclideanSpace_fin, one_div, Real.inv_rpow hv_pos.le,
            ← Real.rpow_neg hv_pos.le, ← neg_div] at hk
          rw [Real.rpow_two, sq_abs, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)
      _ = v ^ (-(n : ℝ) / 2) * ∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - ξ) :=
          integral_const_mul _ _
  have hnorm_ge : (∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - ξ)) ^ (1 / 2 : ℝ) ≤
      shiftedGaussianNorm 2 (Real.exp (-(1 : ℝ) / 2) * ‖y‖) f :=
    le_csSup (bddAbove_shiftedGaussianNorm_of_bdd two_pos hM hf_meas hf_bdd) ⟨ξ, hξ_mem, rfl⟩
  have hI_nn : 0 ≤ ∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - ξ) :=
    integral_nonneg fun z ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le
  have hsqrt_le : |ouDriftSemigroup 1 f y| ≤
      v ^ (-(n : ℝ) / 4) *
        (∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - ξ)) ^ (1 / 2 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Real.rpow_nonneg hv_pos.le _), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hv_pos.le,
      show -(n : ℝ) / 2 * (1 / 2) = -(n : ℝ) / 4 by ring] at h1
    exact h1
  have hpow_le : v ^ (-(n : ℝ) / 4) ≤ v ^ (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hv_pos hv_le (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  calc |ouDriftSemigroup 1 f y|
      ≤ v ^ (-(n : ℝ) / 4) *
          (∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 (z - ξ)) ^ (1 / 2 : ℝ) := hsqrt_le
    _ ≤ v ^ (-(n : ℝ) / 2) * shiftedGaussianNorm 2 (Real.exp (-(1 : ℝ) / 2) * ‖y‖) f :=
        mul_le_mul hpow_le hnorm_ge (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg hv_pos.le _)

private theorem heatKernel_sq_div_heatKernel_one {n : ℕ} {v ω : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hω2 : ω ^ 2 = 1 - v) (y z : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.heatKernel v (z - ω • y)) ^ 2 / TauCeti.heatKernel 1 z =
      (v * (2 - v)) ^ (-(n : ℝ) / 2) * Real.exp ((1 - v) / (2 * (2 - v)) * ‖y‖ ^ 2) *
        TauCeti.heatKernel (v / (2 - v)) (z - (2 * ω / (2 - v)) • y) := by
  have h2v : 0 < 2 - v := by linarith
  have ht : 0 < v / (2 - v) := div_pos hv0 h2v
  have hpi : 0 < 4 * Real.pi := by positivity
  simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, mul_one]
  have hnorm1 : ‖z - ω • y‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * ω * ⟪z, y⟫ + ω ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hnorm2 : ‖z - (2 * ω / (2 - v)) • y‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * (2 * ω / (2 - v)) * ⟪z, y⟫ + (2 * ω / (2 - v)) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hexp_eq : 2 * (-‖z - ω • y‖ ^ 2 / (4 * v)) - -‖z‖ ^ 2 / 4 =
      (1 - v) / (2 * (2 - v)) * ‖y‖ ^ 2 +
        -‖z - (2 * ω / (2 - v)) • y‖ ^ 2 / (4 * (v / (2 - v))) := by
    rw [hnorm1, hnorm2]; field_simp; rw [hω2]; ring
  have hcoeff : ((4 * Real.pi * v) ^ (-(n : ℝ) / 2)) ^ 2 / (4 * Real.pi) ^ (-(n : ℝ) / 2) =
      (v * (2 - v)) ^ (-(n : ℝ) / 2) * (4 * Real.pi * (v / (2 - v))) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((4 * Real.pi * v) ^ _), ← Real.rpow_mul (by positivity),
      show -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
      Real.mul_rpow hpi.le hv0.le,
      show 4 * Real.pi * (v / (2 - v)) = (4 * Real.pi) * (v / (2 - v)) by ring,
      Real.mul_rpow hpi.le ht.le, Real.div_rpow hv0.le h2v.le,
      Real.mul_rpow hv0.le h2v.le]
    have h4pi : (4 * Real.pi) ^ (-(n : ℝ)) / (4 * Real.pi) ^ (-(n : ℝ) / 2) =
        (4 * Real.pi) ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_sub hpi]; congr 1; ring
    have hv_pow : v ^ (-(n : ℝ)) = v ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_add hv0]; congr 1; ring
    have h2v_ne : (2 - v) ^ (-(n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2v _).ne'
    calc (4 * Real.pi) ^ (-(n : ℝ)) * v ^ (-(n : ℝ)) / (4 * Real.pi) ^ (-(n : ℝ) / 2)
        = ((4 * Real.pi) ^ (-(n : ℝ)) / (4 * Real.pi) ^ (-(n : ℝ) / 2)) *
            v ^ (-(n : ℝ)) := by ring
      _ = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (v ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2)) := by
          rw [h4pi, hv_pow]
      _ = v ^ (-(n : ℝ) / 2) * (2 - v) ^ (-(n : ℝ) / 2) *
            ((4 * Real.pi) ^ (-(n : ℝ) / 2) *
              (v ^ (-(n : ℝ) / 2) / (2 - v) ^ (-(n : ℝ) / 2))) := by
          field_simp
  have hexp_mul : (Real.exp (-‖z - ω • y‖ ^ 2 / (4 * v))) ^ 2 / Real.exp (-‖z‖ ^ 2 / 4) =
      Real.exp ((1 - v) / (2 * (2 - v)) * ‖y‖ ^ 2) *
        Real.exp (-‖z - (2 * ω / (2 - v)) • y‖ ^ 2 / (4 * (v / (2 - v)))) := by
    rw [sq, ← Real.exp_add, ← two_mul, ← Real.exp_sub, hexp_eq, Real.exp_add]
  rw [mul_pow, mul_div_mul_comm, hcoeff, hexp_mul]; ring

private theorem ouDriftSemigroup_sq_le_weighted_gaussian {n : ℕ} {Δ M : ℝ}
    (hΔ : 0 < Δ) (_hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ z, |f z| ≤ M)
    (y : EuclideanSpace ℝ (Fin n)) :
    (ouDriftSemigroup Δ f y) ^ 2 ≤
      ((1 - Real.exp (-Δ)) * (1 + Real.exp (-Δ))) ^ (-(n : ℝ) / 2) *
        Real.exp (Real.exp (-Δ) / (2 * (1 + Real.exp (-Δ))) * ‖y‖ ^ 2) *
        (∫ z : EuclideanSpace ℝ (Fin n), |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z) := by
  let E := EuclideanSpace ℝ (Fin n)
  set v : ℝ := 1 - Real.exp (-Δ)
  set ω : ℝ := Real.exp (-Δ / 2)
  have hv0 : 0 < v := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hΔ))
  have hv1 : v < 1 := by dsimp only [v]; linarith [Real.exp_pos (-Δ)]
  have h2v_eq : 2 - v = 1 + Real.exp (-Δ) := by dsimp only [v]; ring
  have h1v_eq : 1 - v = Real.exp (-Δ) := by dsimp only [v]; ring
  have hω2 : ω ^ 2 = 1 - v := by
    rw [h1v_eq]; dsimp only [ω]; rw [sq, ← Real.exp_add]; congr 1; ring
  set C_y : ℝ :=
    (v * (2 - v)) ^ (-(n : ℝ) / 2) * Real.exp ((1 - v) / (2 * (2 - v)) * ‖y‖ ^ 2)
  have hCy_pos : 0 < C_y := by
    have : 0 < 2 - v := by linarith
    positivity
  set A : ℝ := ouDriftSemigroup Δ f y
  set lam : ℝ := A / C_y
  have hint1 : Integrable (fun z : E ↦ |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z) := by
    have hf2_meas : AEStronglyMeasurable (fun z : E ↦ (f z) ^ 2) volume := hf_meas.pow 2
    have := integrable_heatKernel_mul_bdd one_pos (M := M ^ 2) hf2_meas
      (fun z ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd z) 2) 0
    exact this.congr (Filter.Eventually.of_forall fun z ↦ by simp [sq_abs])
  have hint2 : Integrable (fun z : E ↦ 2 * lam * (f z * TauCeti.heatKernel v (z - ω • y))) :=
    (integrable_heatKernel_mul_bdd hv0 hf_meas hf_bdd (ω • y)).const_mul (2 * lam)
  have hint3 : Integrable (fun z : E ↦
      lam ^ 2 * ((TauCeti.heatKernel v (z - ω • y)) ^ 2 / TauCeti.heatKernel 1 z)) := by
    have ht : 0 < v / (2 - v) := div_pos hv0 (by linarith)
    refine (((TauCeti.integrable_heatKernel (E := E) ht).comp_sub_right
      ((2 * ω / (2 - v)) • y)).const_mul (lam ^ 2 * C_y)).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [heatKernel_sq_div_heatKernel_one hv0 hv1 hω2 y z]; ring
  have hJ :
      ∫ z : E, (TauCeti.heatKernel v (z - ω • y)) ^ 2 / TauCeti.heatKernel 1 z = C_y := by
    have ht : 0 < v / (2 - v) := div_pos hv0 (by linarith)
    have hcongr :
        (fun z : E ↦ (TauCeti.heatKernel v (z - ω • y)) ^ 2 / TauCeti.heatKernel 1 z) =
        fun z : E ↦ C_y * TauCeti.heatKernel (v / (2 - v)) (z - (2 * ω / (2 - v)) • y) := by
      funext z; exact heatKernel_sq_div_heatKernel_one hv0 hv1 hω2 y z
    rw [hcongr, integral_const_mul,
      integral_sub_right_eq_self (TauCeti.heatKernel (E := E) (v / (2 - v))),
      TauCeti.integral_heatKernel ht, mul_one]
  have hnn : 0 ≤ ∫ z : E, (f z * Real.sqrt (TauCeti.heatKernel 1 z) -
      lam * TauCeti.heatKernel v (z - ω • y) / Real.sqrt (TauCeti.heatKernel 1 z)) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun z : E ↦ (f z * Real.sqrt (TauCeti.heatKernel 1 z) -
        lam * TauCeti.heatKernel v (z - ω • y) / Real.sqrt (TauCeti.heatKernel 1 z)) ^ 2) =
      fun z : E ↦ (|f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z -
        2 * lam * (f z * TauCeti.heatKernel v (z - ω • y))) +
        lam ^ 2 * ((TauCeti.heatKernel v (z - ω • y)) ^ 2 / TauCeti.heatKernel 1 z) := by
    funext z
    have hk : 0 < TauCeti.heatKernel 1 z := TauCeti.heatKernel_pos one_pos z
    have hsq : Real.sqrt (TauCeti.heatKernel 1 z) ^ 2 = TauCeti.heatKernel 1 z :=
      Real.sq_sqrt hk.le
    have hne : Real.sqrt (TauCeti.heatKernel 1 z) ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    rw [Real.rpow_two, sq_abs]
    field_simp
    rw [hsq]; ring
  have h12 : Integrable (fun z : E ↦ |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z -
      2 * lam * (f z * TauCeti.heatKernel v (z - ω • y))) := hint1.sub hint2
  rw [hexp, integral_add h12 hint3, integral_sub hint1 hint2, integral_const_mul,
    integral_const_mul, ← ouDriftSemigroup_eq_integral hΔ, hJ] at hnn
  have hquad : A ^ 2 / C_y = 2 * lam * A - lam ^ 2 * C_y := by
    dsimp only [lam]; field_simp; ring
  have hle : A ^ 2 / C_y ≤ ∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z := by linarith
  have hmul := (div_le_iff₀ hCy_pos).1 hle
  dsimp only [C_y] at hmul
  rw [h2v_eq, h1v_eq] at hmul
  calc A ^ 2 ≤ (∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z) *
        ((v * (1 + Real.exp (-Δ))) ^ (-(n : ℝ) / 2) *
          Real.exp (Real.exp (-Δ) / (2 * (1 + Real.exp (-Δ))) * ‖y‖ ^ 2)) := hmul
    _ = _ := by ring

/-- **Shift-radius creation bound for `S₀(1)`**:
for every `K₀ > 0`, there exists `C = C(n, K₀) > 0` such that
`‖S₀(1) f‖_{L^{2, K₀}_ρ} ≤ C ‖f‖_{L^{2, 0}_ρ}` for all bounded measurable `f`. -/
theorem ouDriftSemigroup_one_shiftedGaussianNorm_le {n : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ C > 0, ∀ {M : ℝ} (_ : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ},
      AEStronglyMeasurable f volume → (∀ y, |f y| ≤ M) →
      shiftedGaussianNorm 2 K₀ (ouDriftSemigroup 1 f) ≤ C * shiftedGaussianNorm 2 0 f := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  set c₁ : ℝ := ((1 - Real.exp (-1)) * (1 + Real.exp (-1))) ^ (-(n : ℝ) / 2)
  have hc₁_pos : 0 < c₁ := by
    have : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
    positivity
  set C : ℝ := Real.sqrt (c₁ * (3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (K₀ ^ 2 / 2))
  refine ⟨C, Real.sqrt_pos.2 (by positivity), fun {M} hM {f} hf_meas hf_bdd ↦ ?_⟩
  have hexp_lt : Real.exp (-1 : ℝ) / (2 * (1 + Real.exp (-1))) ≤ 1 / 6 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hinv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by nlinarith [Real.exp_pos (-1 : ℝ)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hgauss : ∀ (y ξ : E), Real.exp (‖y‖ ^ 2 / 6) * TauCeti.heatKernel 1 (y - ξ) =
      (3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / 2) *
        TauCeti.heatKernel 3 (y - (3 : ℝ) • ξ) := by
    intro y ξ
    simp only [TauCeti.heatKernel_apply, hdim, mul_one]
    have hpi : 0 < 4 * Real.pi := by positivity
    have hnorm1 : ‖y - ξ‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, ξ⟫ + ‖ξ‖ ^ 2 :=
      norm_sub_sq_real y ξ
    have hnorm3 : ‖y - (3 : ℝ) • ξ‖ ^ 2 =
        ‖y‖ ^ 2 - 6 * ⟪y, ξ⟫ + 9 * ‖ξ‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    have hexp : ‖y‖ ^ 2 / 6 + -‖y - ξ‖ ^ 2 / 4 =
        ‖ξ‖ ^ 2 / 2 + -‖y - (3 : ℝ) • ξ‖ ^ 2 / (4 * 3) := by
      rw [hnorm1, hnorm3]; ring
    have hcoef : (4 * Real.pi) ^ (-(n : ℝ) / 2) =
        (3 : ℝ) ^ ((n : ℝ) / 2) * (4 * Real.pi * 3) ^ (-(n : ℝ) / 2) := by
      rw [Real.mul_rpow hpi.le (by norm_num : (0 : ℝ) ≤ 3), ← mul_assoc,
        mul_comm ((3 : ℝ) ^ _), mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
    rw [mul_left_comm, ← Real.exp_add, hexp, Real.exp_add, hcoef]; ring
  rw [shiftedGaussianNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hK₀.le⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  set I₀ : ℝ := ∫ z : E, |f z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le
  have hint_le : ∫ y : E, |ouDriftSemigroup 1 f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
      c₁ * (3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (K₀ ^ 2 / 2) * I₀ := by
    have hdom_int : Integrable (fun y : E ↦
        (c₁ * I₀ * ((3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / 2))) *
          TauCeti.heatKernel 3 (y - (3 : ℝ) • ξ)) :=
      ((TauCeti.integrable_heatKernel (E := E) (by norm_num)).comp_sub_right _).const_mul _
    calc ∫ y : E, |ouDriftSemigroup 1 f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
        ≤ ∫ y : E, (c₁ * I₀ * ((3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / 2))) *
            TauCeti.heatKernel 3 (y - (3 : ℝ) • ξ) := by
          refine integral_mono
            (integrable_heatKernel_mul_bdd one_pos (M := M ^ 2)
              (((ouDriftSemigroup_aestronglyMeasurable zero_le_one hf_meas hf_bdd).norm).pow 2
                |>.congr (Filter.Eventually.of_forall fun y ↦ by
                  dsimp only [Pi.pow_apply]; rw [Real.rpow_two, Real.norm_eq_abs]))
              (fun y ↦ by
                rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (ouDriftSemigroup_abs_le hM hf_meas hf_bdd y) 2) ξ)
            hdom_int fun y ↦ ?_
          have h1 := ouDriftSemigroup_sq_le_weighted_gaussian one_pos hM hf_meas hf_bdd y
          have h2 : Real.exp (Real.exp (-1) / (2 * (1 + Real.exp (-1))) * ‖y‖ ^ 2) ≤
              Real.exp (‖y‖ ^ 2 / 6) :=
            Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖y‖])
          have h3 : |ouDriftSemigroup 1 f y| ^ (2 : ℝ) ≤
              c₁ * Real.exp (‖y‖ ^ 2 / 6) * I₀ := by
            rw [Real.rpow_two, sq_abs]
            exact h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 hc₁_pos.le) hI₀_nn)
          calc |ouDriftSemigroup 1 f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
              ≤ (c₁ * Real.exp (‖y‖ ^ 2 / 6) * I₀) * TauCeti.heatKernel 1 (y - ξ) :=
                mul_le_mul_of_nonneg_right h3 (TauCeti.heatKernel_pos one_pos _).le
            _ = c₁ * I₀ *
                  (Real.exp (‖y‖ ^ 2 / 6) * TauCeti.heatKernel 1 (y - ξ)) := by ring
            _ = (c₁ * I₀ * ((3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / 2))) *
                  TauCeti.heatKernel 3 (y - (3 : ℝ) • ξ) := by rw [hgauss y ξ]; ring
      _ = c₁ * (3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (‖ξ‖ ^ 2 / 2) * I₀ := by
          rw [integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 3),
            TauCeti.integral_heatKernel (by norm_num), mul_one]; ring
      _ ≤ c₁ * (3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (K₀ ^ 2 / 2) * I₀ := by
          have hξsq : ‖ξ‖ ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
          gcongr
  dsimp only
  rw [shiftedGaussianNorm_zero_radius_heatKernel, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc Real.sqrt (∫ y : E, |ouDriftSemigroup 1 f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ))
      ≤ Real.sqrt (c₁ * (3 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (K₀ ^ 2 / 2) * I₀) :=
        Real.sqrt_le_sqrt hint_le
    _ = C * Real.sqrt I₀ := Real.sqrt_mul (by positivity) I₀

/-- **Hypercontractive $L^{4, 2r}_\rho \leftarrow L^{2, r}_\rho$ bound for `S₀(log 4)`**:
there exists `C = C(n) > 0` such that
`‖S₀(log 4) f‖_{L^{4, 2 r}_ρ} ≤ C ‖f‖_{L^{2, r}_ρ}` for every `r ≥ 0` and every bounded
measurable `f`. -/
theorem ouDriftSemigroup_log4_shiftedGaussianNorm_four_le {n : ℕ} :
    ∃ C > 0, ∀ {r M : ℝ} (_ : 0 ≤ r) (_ : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ},
      AEStronglyMeasurable f volume → (∀ y, |f y| ≤ M) →
      shiftedGaussianNorm 4 (2 * r) (ouDriftSemigroup (Real.log 4) f) ≤
        C * shiftedGaussianNorm 2 r f := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hexp_neg : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hexp_half : Real.exp (-Real.log 4 / 2) = 1 / 2 := by
    rw [show -Real.log 4 / 2 = Real.log (1 / 2) by
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
      Real.exp_log (by norm_num)]
  set c₂ : ℝ := ((1 - Real.exp (-Real.log 4)) * (1 + Real.exp (-Real.log 4))) ^ (-(n : ℝ) / 2)
  have hc₂_pos : 0 < c₂ := by
    dsimp only [c₂]; rw [hexp_neg]; positivity
  set C : ℝ := (c₂ ^ 2 * (5 : ℝ) ^ ((n : ℝ) / 2)) ^ (1 / 4 : ℝ)
  refine ⟨C, Real.rpow_pos_of_pos (by positivity) _, fun {r M} hr hM {f} hf_meas hf_bdd ↦ ?_⟩
  have hr4 : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
  have hbase : ∀ {g : E → ℝ}, AEStronglyMeasurable g volume → (∀ z, |g z| ≤ M) →
      ∫ y : E, |ouDriftSemigroup (Real.log 4) g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 y ≤
        c₂ ^ 2 * (5 : ℝ) ^ ((n : ℝ) / 2) *
          (∫ z : E, |g z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z) ^ 2 := by
    intro g hg_meas hg_bdd
    set Ig : ℝ := ∫ z : E, |g z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z
    have hIg_nn : 0 ≤ Ig := integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le
    have h5 : ∀ y : E, Real.exp (‖y‖ ^ 2 / 5) * TauCeti.heatKernel 1 y =
        (5 : ℝ) ^ ((n : ℝ) / 2) * TauCeti.heatKernel 5 y := fun y ↦ by
      simp only [TauCeti.heatKernel_apply, hdim, mul_one]
      have hpi : 0 < 4 * Real.pi := by positivity
      have hexp : ‖y‖ ^ 2 / 5 + -‖y‖ ^ 2 / 4 = -‖y‖ ^ 2 / (4 * 5) := by ring
      have hcoef : (4 * Real.pi) ^ (-(n : ℝ) / 2) =
          (5 : ℝ) ^ ((n : ℝ) / 2) * (4 * Real.pi * 5) ^ (-(n : ℝ) / 2) := by
        rw [Real.mul_rpow hpi.le (by norm_num : (0 : ℝ) ≤ 5), ← mul_assoc,
          mul_comm ((5 : ℝ) ^ _), mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 5),
          show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
      rw [mul_left_comm, ← Real.exp_add, hexp, hcoef]; ring
    calc ∫ y : E, |ouDriftSemigroup (Real.log 4) g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 y
        ≤ ∫ y : E,
            (c₂ ^ 2 * Ig ^ 2 * (5 : ℝ) ^ ((n : ℝ) / 2)) * TauCeti.heatKernel 5 y := by
          refine integral_mono
            (integrable_heatKernel_mul_bdd one_pos (M := M ^ 4)
              (((ouDriftSemigroup_aestronglyMeasurable hlog4.le hg_meas hg_bdd).pow 4).congr
                (Filter.Eventually.of_forall fun y ↦ (hr4 _).symm))
              (fun y ↦ by
                rw [hr4, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ 4),
                  show (ouDriftSemigroup (Real.log 4) g y) ^ 4 =
                      |ouDriftSemigroup (Real.log 4) g y| ^ 4 by
                    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ 4)]]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (ouDriftSemigroup_abs_le hM hg_meas hg_bdd y) 4)
              0 |>.congr (Filter.Eventually.of_forall fun y ↦ by simp))
            ((TauCeti.integrable_heatKernel (E := E) (by norm_num)).const_mul _) fun y ↦ ?_
          have h1 := ouDriftSemigroup_sq_le_weighted_gaussian hlog4 hM hg_meas hg_bdd y
          have h1' : (ouDriftSemigroup (Real.log 4) g y) ^ 2 ≤
              c₂ * Real.exp (‖y‖ ^ 2 / 10) * Ig := by
            have hcoef_eq :
                Real.exp (-Real.log 4) / (2 * (1 + Real.exp (-Real.log 4))) * ‖y‖ ^ 2 =
                  ‖y‖ ^ 2 / 10 := by rw [hexp_neg]; ring
            simpa only [hcoef_eq] using h1
          have hpow : |ouDriftSemigroup (Real.log 4) g y| ^ (4 : ℝ) ≤
              c₂ ^ 2 * Real.exp (‖y‖ ^ 2 / 5) * Ig ^ 2 := by
            rw [hr4, show (ouDriftSemigroup (Real.log 4) g y) ^ 4 =
              ((ouDriftSemigroup (Real.log 4) g y) ^ 2) ^ 2 by ring]
            refine (pow_le_pow_left₀ (sq_nonneg _) h1' 2).trans_eq ?_
            rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
              show ‖y‖ ^ 2 / 10 + ‖y‖ ^ 2 / 10 = ‖y‖ ^ 2 / 5 by ring]
          calc |ouDriftSemigroup (Real.log 4) g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 y
              ≤ (c₂ ^ 2 * Real.exp (‖y‖ ^ 2 / 5) * Ig ^ 2) * TauCeti.heatKernel 1 y :=
                mul_le_mul_of_nonneg_right hpow (TauCeti.heatKernel_pos one_pos y).le
            _ = c₂ ^ 2 * Ig ^ 2 * (Real.exp (‖y‖ ^ 2 / 5) * TauCeti.heatKernel 1 y) := by ring
            _ = (c₂ ^ 2 * Ig ^ 2 * (5 : ℝ) ^ ((n : ℝ) / 2)) * TauCeti.heatKernel 5 y := by
                rw [h5 y]; ring
      _ = c₂ ^ 2 * (5 : ℝ) ^ ((n : ℝ) / 2) * Ig ^ 2 := by
          rw [integral_const_mul, TauCeti.integral_heatKernel (by norm_num), mul_one]; ring
  rw [shiftedGaussianNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self (by positivity)⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  set g : E → ℝ := fun z ↦ f (z + (1 / 2 : ℝ) • ξ)
  have hg_meas : AEStronglyMeasurable g volume :=
    hf_meas.comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume _)
  have hg_bdd : ∀ z, |g z| ≤ M := fun z ↦ hf_bdd _
  have hshift : ∀ y : E, ouDriftSemigroup (Real.log 4) f (y + ξ) =
      ouDriftSemigroup (Real.log 4) g y := fun y ↦ by
    rw [ouDriftSemigroup_eq_integral hlog4, ouDriftSemigroup_eq_integral hlog4, hexp_half]
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun z : E ↦ f z * TauCeti.heatKernel (1 - Real.exp (-Real.log 4))
        (z - (1 / 2 : ℝ) • (y + ξ))) ((1 / 2 : ℝ) • ξ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    rw [smul_add, show z + (1 / 2 : ℝ) • ξ - ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ξ) =
      z - (1 / 2 : ℝ) • y by abel]
  have hI4 : ∫ y : E, |ouDriftSemigroup (Real.log 4) f y| ^ (4 : ℝ) *
        TauCeti.heatKernel 1 (y - ξ) =
      ∫ y : E, |ouDriftSemigroup (Real.log 4) g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 y := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun y : E ↦ |ouDriftSemigroup (Real.log 4) f y| ^ (4 : ℝ) *
        TauCeti.heatKernel 1 (y - ξ)) ξ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [add_sub_cancel_right, hshift y]
  have hI2 : ∫ z : E, |g z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z =
      ∫ w : E, |f w| ^ (2 : ℝ) * TauCeti.heatKernel 1 (w - (1 / 2 : ℝ) • ξ) := by
    rw [← MeasureTheory.integral_sub_right_eq_self
      (fun z : E ↦ |g z| ^ (2 : ℝ) * TauCeti.heatKernel 1 z) ((1 / 2 : ℝ) • ξ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [g, sub_add_cancel]
  have hhalf_mem : (1 / 2 : ℝ) • ξ ∈ Metric.closedBall (0 : E) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hI2_le : (∫ w : E, |f w| ^ (2 : ℝ) * TauCeti.heatKernel 1 (w - (1 / 2 : ℝ) • ξ)) ^
        (1 / 2 : ℝ) ≤ shiftedGaussianNorm 2 r f :=
    le_csSup (bddAbove_shiftedGaussianNorm_of_bdd two_pos hM hf_meas hf_bdd)
      ⟨(1 / 2 : ℝ) • ξ, hhalf_mem, rfl⟩
  have hI2_nn :
      0 ≤ ∫ w : E, |f w| ^ (2 : ℝ) * TauCeti.heatKernel 1 (w - (1 / 2 : ℝ) • ξ) :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le
  have h4_le := hbase hg_meas hg_bdd
  rw [← hI4, hI2] at h4_le
  calc (∫ y : E, |ouDriftSemigroup (Real.log 4) f y| ^ (4 : ℝ) *
          TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)
      ≤ (c₂ ^ 2 * (5 : ℝ) ^ ((n : ℝ) / 2) *
          (∫ w : E, |f w| ^ (2 : ℝ) * TauCeti.heatKernel 1 (w - (1 / 2 : ℝ) • ξ)) ^ 2) ^
          (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le) h4_le (by positivity)
    _ = C * ((∫ w : E, |f w| ^ (2 : ℝ) * TauCeti.heatKernel 1 (w - (1 / 2 : ℝ) • ξ)) ^ 2) ^
          (1 / 4 : ℝ) := Real.mul_rpow (by positivity) (sq_nonneg _)
    _ = C * (∫ w : E, |f w| ^ (2 : ℝ) * TauCeti.heatKernel 1 (w - (1 / 2 : ℝ) • ξ)) ^
          (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hI2_nn]; norm_num
    _ ≤ C * shiftedGaussianNorm 2 r f :=
        mul_le_mul_of_nonneg_left hI2_le (Real.rpow_nonneg (by positivity) _)

end PaperLib.OrnsteinUhlenbeck
