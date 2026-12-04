/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.ShiftedGaussianSemigroup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Shifted-Gaussian Norm Calculus

Minkowski and integral Minkowski inequalities, quadratic moment bounds, and Duhamel norm
projections in the shifted Gaussian $L^{q, r}_\rho$ norms.

## Main results

* `PaperLib.OrnsteinUhlenbeck.shiftedGaussianNorm_two_le_of_duhamel_bound`: shifted $L^{2, r}_\rho$
  projection of a Duhamel-plus-quadratic pointwise comparison bound.
* `PaperLib.OrnsteinUhlenbeck.shiftedGaussianNorm_four_le_of_duhamel_bound`: shifted
  $L^{4, r}_\rho$ projection of a Duhamel-plus-quadratic pointwise comparison bound.

## References

* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*,
  Comm. Partial Differential Equations 17 (1992), no. 9–10, 1567–1596,
  doi:10.1080/03605309208820896.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626,
  doi:10.3934/dcds.2015.35.3585.

## Tags

Ornstein-Uhlenbeck, shifted Gaussian norm, Minkowski inequality, Gaussian tails
-/

public section

namespace PaperLib.OrnsteinUhlenbeck

open _root_.MeasureTheory Real Set Filter PaperLib.MeasureTheory
open scoped Topology Convolution RealInnerProductSpace NNReal

/-! ### Part 1: Norm Calculus, Minkowski Inequalities, and Quadratic Moments -/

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

/-- Integrability of `heatKernel 1 w * f (x - c • w)` for bounded measurable `f`. -/
theorem integrable_heatKernel_one_mul_comp {n : ℕ} {M : ℝ}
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

/-- Pointwise monotonicity of `shiftedGaussianNorm q r` under `|f| ≤ |g|`. -/
theorem shiftedGaussianNorm_mono_pointwise {n : ℕ} {q r : ℝ}
    (hq : 0 < q) (hr : 0 ≤ r) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : ∀ ξ, Integrable (fun y ↦ |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)))
    (hg_int : ∀ ξ, Integrable (fun y ↦ |g y| ^ q * TauCeti.heatKernel 1 (y - ξ)))
    (hg_bdd : BddAbove ((fun ξ ↦ (∫ y, |g y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) ''
      Metric.closedBall 0 r))
    (hfg : ∀ y, |f y| ≤ g y) :
    shiftedGaussianNorm q r f ≤ shiftedGaussianNorm q r g := by
  rw [shiftedGaussianNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have hle : ∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ) ≤
      ∫ y, |g y| ^ q * TauCeti.heatKernel 1 (y - ξ) :=
    integral_mono (hf_int ξ) (hg_int ξ) fun y ↦
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) ((hfg y).trans (le_abs_self _)) hq.le)
        (TauCeti.heatKernel_pos one_pos _).le
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (TauCeti.heatKernel_pos one_pos _).le) hle (by positivity)).trans (le_csSup hg_bdd ⟨ξ, hξ, rfl⟩)

/-- Integrability of `|f y| ^ q * heatKernel 1 (y - ξ)` for bounded measurable `f`. -/
theorem integrable_rpow_heatKernel_of_bdd {n : ℕ} {q M : ℝ} (hq : 0 ≤ q)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ y, |f y| ≤ M) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) :=
  integrable_heatKernel_mul_bdd one_pos (M := M ^ q)
    (f := fun y ↦ |f y| ^ q)
    (((Real.continuous_rpow_const hq).comp_aestronglyMeasurable hf_meas.norm).congr
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs]))
    (fun y ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hf_bdd y) hq) ξ

/-- Squaring relation `‖f²‖_{L^{2, r}_ρ} = ‖f‖_{L^{4, r}_ρ}^2` for bounded measurable `f`. -/
theorem shiftedGaussianNorm_two_sq_eq {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedGaussianNorm 2 r (fun y ↦ (f y) ^ 2) = (shiftedGaussianNorm 4 r f) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpt : ∀ ξ : E, (∫ y, |(f y) ^ 2| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ) =
      ((∫ y, |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)) ^ 2 := fun ξ ↦ by
    have hnn : 0 ≤ ∫ y, |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (TauCeti.heatKernel_pos one_pos _).le
    have heq : (fun y : E ↦ |(f y) ^ 2| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) =
        fun y : E ↦ |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) := by
      funext y
      rw [abs_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _),
        show ((2 : ℕ) : ℝ) * (2 : ℝ) = 4 by norm_num]
    rw [heq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
  rw [shiftedGaussianNorm_def, shiftedGaussianNorm_def]
  set S : Set ℝ := (fun ξ : E ↦
    (∫ y, |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)) '' Metric.closedBall 0 r
  have himg : ((fun ξ : E ↦ (∫ y, |(f y) ^ 2| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^
        (1 / 2 : ℝ)) '' Metric.closedBall 0 r) = (fun x ↦ x ^ 2) '' S := by
    ext z; simp only [Set.mem_image, S]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩; exact ⟨_, ⟨ξ, hξ, rfl⟩, (hpt ξ).symm⟩
    · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; exact ⟨ξ, hξ, hpt ξ⟩
  rw [himg]
  have hS_ne : S.Nonempty := Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩
  have hS_nn : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨ξ, -, rfl⟩
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦ mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le) _
  by_cases hbdd : BddAbove S
  · have hbdd2 : BddAbove ((fun x ↦ x ^ 2) '' S) := by
      rcases hbdd with ⟨M, hM⟩
      refine ⟨M ^ 2, ?_⟩; rintro _ ⟨x, hx, rfl⟩
      exact pow_le_pow_left₀ (hS_nn x hx) (hM hx) 2
    have hsSup_nn : 0 ≤ sSup S := by
      rcases hS_ne with ⟨x, hx⟩; exact (hS_nn x hx).trans (le_csSup hbdd hx)
    have hsSup2_nn : 0 ≤ sSup ((fun x ↦ x ^ 2) '' S) := by
      rcases hS_ne with ⟨x, hx⟩; exact (sq_nonneg x).trans (le_csSup hbdd2 ⟨x, hx, rfl⟩)
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
      exact pow_le_pow_left₀ (hS_nn x hx) (le_csSup hbdd hx) 2
    · rw [← Real.sqrt_le_sqrt_iff hsSup2_nn, Real.sqrt_sq hsSup_nn]
      refine csSup_le hS_ne fun x hx ↦ ?_
      rw [← Real.sqrt_sq (hS_nn x hx)]
      exact Real.sqrt_le_sqrt (le_csSup hbdd2 ⟨x, hx, rfl⟩)
  · have hnb : ¬ BddAbove ((fun x ↦ x ^ 2) '' S) := fun ⟨M, hM⟩ ↦
      hbdd ⟨Real.sqrt (max 0 M), fun x hx ↦ by
        rw [← Real.sqrt_sq (hS_nn x hx)]
        exact Real.sqrt_le_sqrt ((hM ⟨x, hx, rfl⟩).trans (le_max_right 0 M))⟩
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnb]; ring

private theorem cauchy_schwarz_gaussian {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hf_int : Integrable (fun y ↦ |f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)))
    (hg_int : Integrable (fun y ↦ |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ))) :
    ∫ y, |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ) ≤
      (∫ y, |f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ) *
        (∫ y, |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin n)
  set I := ∫ y : E, |f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
  set J := ∫ y : E, |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le
  have hfg_int : Integrable (fun y : E ↦ |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ)) := by
    have hmeas : AEStronglyMeasurable
        (fun y : E ↦ |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ)) volume :=
      (hf_meas.norm.mul hg_meas.norm).mul
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
    refine ((hf_int.add hg_int).const_mul (1 / 2 : ℝ)).mono' hmeas
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (TauCeti.heatKernel_pos one_pos _).le)]
    dsimp only [Pi.add_apply]; rw [Real.rpow_two, Real.rpow_two]
    nlinarith [sq_nonneg (|f y| - |g y|), TauCeti.heatKernel_pos one_pos (y - ξ)]
  have hquad : ∀ t : ℝ, 0 < t →
      2 * (∫ y : E, |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ)) ≤ t * I + t⁻¹ * J := by
    intro t ht
    have hnn : 0 ≤ ∫ y : E, (Real.sqrt t * |f y| - Real.sqrt t⁻¹ * |g y|) ^ 2 *
        TauCeti.heatKernel 1 (y - ξ) :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (TauCeti.heatKernel_pos one_pos _).le
    have hrew : (fun y : E ↦ (Real.sqrt t * |f y| - Real.sqrt t⁻¹ * |g y|) ^ 2 *
          TauCeti.heatKernel 1 (y - ξ)) =
        fun y : E ↦ (t * (|f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) -
          2 * (|f y| * |g y| * TauCeti.heatKernel 1 (y - ξ))) +
          t⁻¹ * (|g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
      funext y
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hsti : Real.sqrt t⁻¹ ^ 2 = t⁻¹ := Real.sq_sqrt (inv_nonneg.2 ht.le)
      have hprod : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
        rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
      rw [Real.rpow_two, Real.rpow_two]
      calc (Real.sqrt t * |f y| - Real.sqrt t⁻¹ * |g y|) ^ 2 * TauCeti.heatKernel 1 (y - ξ)
          = (Real.sqrt t ^ 2 * |f y| ^ 2 - 2 * (Real.sqrt t * Real.sqrt t⁻¹) *
              (|f y| * |g y|) + Real.sqrt t⁻¹ ^ 2 * |g y| ^ 2) *
              TauCeti.heatKernel 1 (y - ξ) := by ring
        _ = _ := by rw [hst, hsti, hprod]; ring
    have h12 : Integrable (fun y : E ↦
        t * (|f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) -
          2 * (|f y| * |g y| * TauCeti.heatKernel 1 (y - ξ))) :=
      (hf_int.const_mul t).sub (hfg_int.const_mul 2)
    rw [hrew, integral_add h12 (hg_int.const_mul t⁻¹), integral_sub (hf_int.const_mul t)
      (hfg_int.const_mul 2), integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    linarith
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
  · by_contra hgt; push Not at hgt
    rw [← hI0, Real.sqrt_zero, zero_mul] at hgt
    set M_int := ∫ y : E, |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ)
    have hq := hquad ((J + 1) / M_int) (by positivity)
    rw [← hI0, mul_zero, zero_add, inv_div] at hq
    have : M_int / (J + 1) * J < M_int := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < J + 1)]; nlinarith
    linarith
  · rcases eq_or_lt_of_le hJ_nn with hJ0 | hJpos
    · by_contra hgt; push Not at hgt
      rw [← hJ0, Real.sqrt_zero, mul_zero] at hgt
      set M_int := ∫ y : E, |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ)
      have hq := hquad (M_int / (I + 1)) (by positivity)
      rw [← hJ0, mul_zero, add_zero] at hq
      have : M_int / (I + 1) * I < M_int := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < I + 1)]; nlinarith
      linarith
    · have hq := hquad (Real.sqrt J / Real.sqrt I)
        (div_pos (Real.sqrt_pos.2 hJpos) (Real.sqrt_pos.2 hIpos))
      have h1 : Real.sqrt J / Real.sqrt I * I = Real.sqrt I * Real.sqrt J := by
        have := Real.mul_self_sqrt hI_nn
        have hne : Real.sqrt I ≠ 0 := (Real.sqrt_pos.2 hIpos).ne'
        field_simp; nlinarith
      have h2 : (Real.sqrt J / Real.sqrt I)⁻¹ * J = Real.sqrt I * Real.sqrt J := by
        rw [inv_div]
        have := Real.mul_self_sqrt hJ_nn
        have hne : Real.sqrt J ≠ 0 := (Real.sqrt_pos.2 hJpos).ne'
        field_simp; nlinarith
      linarith

/-- Triangle inequality for `shiftedGaussianNorm 2 r`. -/
theorem shiftedGaussianNorm_two_add_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_int : ∀ ξ, Integrable (fun y ↦ |f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)))
    (hg_int : ∀ ξ, Integrable (fun y ↦ |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)))
    (hf_bdd : BddAbove ((fun ξ ↦ (∫ y, |f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^
      (1 / 2 : ℝ)) '' Metric.closedBall 0 r))
    (hg_bdd : BddAbove ((fun ξ ↦ (∫ y, |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^
      (1 / 2 : ℝ)) '' Metric.closedBall 0 r)) :
    shiftedGaussianNorm 2 r (fun y ↦ f y + g y) ≤
      shiftedGaussianNorm 2 r f + shiftedGaussianNorm 2 r g := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [shiftedGaussianNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have hfg_int : Integrable (fun y : E ↦ |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ)) := by
    have hmeas : AEStronglyMeasurable
        (fun y : E ↦ |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ)) volume :=
      (hf_meas.norm.mul hg_meas.norm).mul
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
    refine (((hf_int ξ).add (hg_int ξ)).const_mul (1 / 2 : ℝ)).mono' hmeas
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (TauCeti.heatKernel_pos one_pos _).le)]
    dsimp only [Pi.add_apply]; rw [Real.rpow_two, Real.rpow_two]
    nlinarith [sq_nonneg (|f y| - |g y|), TauCeti.heatKernel_pos one_pos (y - ξ)]
  have hsum_int : Integrable (fun y : E ↦
      |f y + g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
    have hmeas : AEStronglyMeasurable
        (fun y : E ↦ |f y + g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) volume :=
      ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
        (hf_meas.add hg_meas).norm).mul
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
    refine (((hf_int ξ).add (hg_int ξ)).const_mul 2).mono' hmeas
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le)]
    dsimp only [Pi.add_apply]; rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
    have htri : |f y + g y| ^ 2 ≤ 2 * (|f y| ^ 2 + |g y| ^ 2) := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (f y) (g y)) 2
      nlinarith [sq_nonneg (|f y| - |g y|)]
    nlinarith [TauCeti.heatKernel_pos one_pos (y - ξ)]
  set A := (∫ y : E, |f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)
  set B := (∫ y : E, |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le) _
  have hA2 : A ^ 2 = ∫ y : E, |f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) := by
    rw [show A = Real.sqrt _ by rw [Real.sqrt_eq_rpow], Real.sq_sqrt (integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le)]
  have hB2 : B ^ 2 = ∫ y : E, |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) := by
    rw [show B = Real.sqrt _ by rw [Real.sqrt_eq_rpow], Real.sq_sqrt (integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le)]
  have h12 : Integrable (fun y : E ↦
      |f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) +
        2 * (|f y| * |g y| * TauCeti.heatKernel 1 (y - ξ))) :=
    (hf_int ξ).add (hfg_int.const_mul 2)
  have hdom : Integrable (fun y : E ↦
      (|f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) +
        2 * (|f y| * |g y| * TauCeti.heatKernel 1 (y - ξ))) +
        |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) :=
    h12.add (hg_int ξ)
  have hint_le : ∫ y : E, |f y + g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤ (A + B) ^ 2 := by
    have h1 := integral_mono hsum_int hdom fun y ↦ by
      rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
      have htri : |f y + g y| ^ 2 ≤ (|f y| + |g y|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (f y) (g y)) 2
      nlinarith [TauCeti.heatKernel_pos one_pos (y - ξ)]
    have h2 : ∫ y : E, ((|f y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) +
        2 * (|f y| * |g y| * TauCeti.heatKernel 1 (y - ξ))) +
        |g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) =
        A ^ 2 + 2 * (∫ y : E, |f y| * |g y| * TauCeti.heatKernel 1 (y - ξ)) + B ^ 2 := by
      rw [integral_add h12 (hg_int ξ), integral_add (hf_int ξ) (hfg_int.const_mul 2),
        integral_const_mul, hA2, hB2]
    have hcs := cauchy_schwarz_gaussian hf_meas hg_meas ξ (hf_int ξ) (hg_int ξ)
    nlinarith [h1, h2, hcs]
  dsimp only
  rw [← Real.sqrt_eq_rpow]
  calc Real.sqrt (∫ y : E, |f y + g y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ))
      ≤ Real.sqrt ((A + B) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = A + B := Real.sqrt_sq (add_nonneg hA_nn hB_nn)
    _ ≤ shiftedGaussianNorm 2 r f + shiftedGaussianNorm 2 r g :=
        add_le_add (le_csSup hf_bdd ⟨ξ, hξ, rfl⟩) (le_csSup hg_bdd ⟨ξ, hξ, rfl⟩)

private theorem shiftedGaussianNorm_four_add_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_int : ∀ ξ, Integrable (fun y ↦ |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)))
    (hg_int : ∀ ξ, Integrable (fun y ↦ |g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)))
    (hf_bdd : BddAbove ((fun ξ ↦ (∫ y, |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^
      (1 / 4 : ℝ)) '' Metric.closedBall 0 r))
    (hg_bdd : BddAbove ((fun ξ ↦ (∫ y, |g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^
      (1 / 4 : ℝ)) '' Metric.closedBall 0 r)) :
    shiftedGaussianNorm 4 r (fun y ↦ f y + g y) ≤
      2 * (shiftedGaussianNorm 4 r f + shiftedGaussianNorm 4 r g) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hr4 : ∀ x : ℝ, |x| ^ (4 : ℝ) = |x| ^ 4 := fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [shiftedGaussianNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have h8 : ∀ a b : ℝ, |a + b| ^ 4 ≤ 8 * (|a| ^ 4 + |b| ^ 4) := fun a b ↦ by
    have h1 : |a + b| ^ 4 ≤ (|a| + |b|) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) 4
    have h2 : 0 ≤ (|a| - |b|) ^ 2 * (7 * |a| ^ 2 + 10 * |a| * |b| + 7 * |b| ^ 2) := by
      have := abs_nonneg a; have := abs_nonneg b; positivity
    linarith
  have hsum_int : Integrable (fun y : E ↦
      |f y + g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
    have hmeas : AEStronglyMeasurable
        (fun y : E ↦ |f y + g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) volume :=
      ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
        (hf_meas.add hg_meas).norm).mul
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
    refine (((hf_int ξ).add (hg_int ξ)).const_mul 8).mono' hmeas
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le)]
    dsimp only [Pi.add_apply]; rw [hr4, hr4, hr4]
    nlinarith [h8 (f y) (g y), TauCeti.heatKernel_pos one_pos (y - ξ)]
  set A := (∫ y : E, |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)
  set B := (∫ y : E, |g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)
  have hI_nn : 0 ≤ ∫ y : E, |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le
  have hJ_nn : 0 ≤ ∫ y : E, |g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hI_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hJ_nn _
  have hA4 : A ^ 4 = ∫ y : E, |f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) := by
    rw [← Real.rpow_natCast A 4, ← Real.rpow_mul hI_nn]; norm_num
  have hB4 : B ^ 4 = ∫ y : E, |g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) := by
    rw [← Real.rpow_natCast B 4, ← Real.rpow_mul hJ_nn]; norm_num
  have hint_le : ∫ y : E, |f y + g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
      (2 * (A + B)) ^ 4 := by
    have hdom : Integrable (fun y : E ↦
        8 * (|f y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) +
          |g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ))) :=
      ((hf_int ξ).add (hg_int ξ)).const_mul 8
    have h1 := integral_mono hsum_int hdom fun y ↦ by
      rw [hr4, hr4, hr4]
      nlinarith [h8 (f y) (g y), TauCeti.heatKernel_pos one_pos (y - ξ)]
    rw [integral_const_mul, integral_add (hf_int ξ) (hg_int ξ), ← hA4, ← hB4] at h1
    have hAB : 8 * (A ^ 4 + B ^ 4) ≤ (2 * (A + B)) ^ 4 := by
      have : (2 * (A + B)) ^ 4 - 8 * (A ^ 4 + B ^ 4) =
          8 * A ^ 4 + 64 * A ^ 3 * B + 96 * A ^ 2 * B ^ 2 + 64 * A * B ^ 3 + 8 * B ^ 4 := by ring
      have : 0 ≤ 8 * A ^ 4 + 64 * A ^ 3 * B + 96 * A ^ 2 * B ^ 2 +
          64 * A * B ^ 3 + 8 * B ^ 4 := by positivity
      linarith
    exact h1.trans hAB
  calc (∫ y : E, |f y + g y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)
      ≤ ((2 * (A + B)) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le) hint_le (by positivity)
    _ = 2 * (A + B) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ 2 * (shiftedGaussianNorm 4 r f + shiftedGaussianNorm 4 r g) := by
        gcongr
        · exact le_csSup hf_bdd ⟨ξ, hξ, rfl⟩
        · exact le_csSup hg_bdd ⟨ξ, hξ, rfl⟩

/-- Continuity of a spatial function given by an interval integral of a continuous kernel. -/
theorem continuous_intervalIntegral_of_continuousOn {n : ℕ} {a b M : ℝ}
    (hab : a ≤ b) {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc a b ×ˢ Set.univ))
    (hG_bdd : ∀ t ∈ Set.Icc a b, ∀ y, |G t y| ≤ M) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ∫ t in a..b, G t y) := by
  rw [continuous_iff_continuousAt]; intro y₀
  simp_rw [intervalIntegral.integral_of_le hab]
  refine continuousAt_of_dominated (bound := fun _ ↦ M)
    (Filter.Eventually.of_forall fun y ↦
      ((hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht ↦ hG_bdd t ⟨ht.1.le, ht.2⟩ y)
    (integrableOn_const (by simp)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun t ht ↦
    (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨⟨ht.1.le, ht.2⟩, trivial⟩).continuousAt

private theorem integrable_prod_Ioc_heatKernel {n : ℕ} {a b M : ℝ} (hab : a ≤ b)
    {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H) (Set.Icc a b ×ˢ Set.univ))
    (hH_bdd : ∀ t ∈ Set.Icc a b, ∀ y, |H t y| ≤ M) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
        H t y * TauCeti.heatKernel 1 (y - ξ))
      (volume.prod (volume.restrict (Set.Ioc a b))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (y : E) (t : ℝ) ↦
      H t y * TauCeti.heatKernel 1 (y - ξ)) (volume.prod (volume.restrict (Set.Ioc a b))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
    exact ((hH_cont.comp (continuousOn_snd.prodMk continuousOn_fst)
      (fun (p : E × ℝ) (hp : p ∈ Set.univ ×ˢ Set.Ioc a b) ↦
        ⟨Set.Ioc_subset_Icc_self hp.2, trivial⟩)).mul
      (((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
        (continuous_fst.sub continuous_const)).continuousOn)).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)
  have hslice : ∀ y : E, IntegrableOn
      (fun t ↦ H t y * TauCeti.heatKernel 1 (y - ξ)) (Set.Ioc a b) volume := fun y ↦
    (integrableOn_const (C := M * TauCeti.heatKernel 1 (y - ξ)) (by simp)).mono'
      ((((hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
        ⟨ht, trivial⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc).mul_const _)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos _).le]
        exact mul_le_mul_of_nonneg_right (hH_bdd t ⟨ht.1.le, ht.2⟩ y)
          (TauCeti.heatKernel_pos one_pos _).le)
  rw [integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
  refine (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul
    (M * (b - a))).mono' hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h1 : ∫ t in Set.Ioc a b, ‖H t y * TauCeti.heatKernel 1 (y - ξ)‖ ≤
      ∫ _ in Set.Ioc a b, M * TauCeti.heatKernel 1 (y - ξ) := by
    refine integral_mono_ae (hslice y).norm (integrableOn_const (by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos _).le]
    exact mul_le_mul_of_nonneg_right (hH_bdd t ⟨ht.1.le, ht.2⟩ y)
      (TauCeti.heatKernel_pos one_pos _).le
  refine h1.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab)]; ring

/-- Integral Minkowski inequality in `shiftedGaussianNorm 2 r`. -/
theorem shiftedGaussianNorm_two_integral_le {n : ℕ} {a b r M : ℝ}
    (hab : a ≤ b) (hr : 0 ≤ r) (hM : 0 ≤ M)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc a b ×ˢ Set.univ))
    (hG_nn : ∀ t ∈ Set.Icc a b, ∀ y, 0 ≤ G t y)
    (hG_bdd : ∀ t ∈ Set.Icc a b, ∀ y, G t y ≤ M)
    {g_bd : ℝ → ℝ} (hg_int : IntervalIntegrable g_bd volume a b)
    (hg_ge : ∀ t ∈ Set.Icc a b, shiftedGaussianNorm 2 r (G t) ≤ g_bd t) :
    shiftedGaussianNorm 2 r (fun y ↦ ∫ t in a..b, G t y) ≤ ∫ t in a..b, g_bd t := by
  let E := EuclideanSpace ℝ (Fin n)
  set I_fn : E → ℝ := fun y ↦ ∫ t in a..b, G t y
  have hG_abs : ∀ t ∈ Set.Icc a b, ∀ y, |G t y| ≤ M := fun t ht y ↦ by
    rw [abs_of_nonneg (hG_nn t ht y)]; exact hG_bdd t ht y
  have hI_nn : ∀ y, 0 ≤ I_fn y := fun y ↦
    intervalIntegral.integral_nonneg hab fun t ht ↦ hG_nn t ht y
  have hI_bdd : ∀ y, |I_fn y| ≤ (b - a) * M := fun y ↦ by
    rw [abs_of_nonneg (hI_nn y)]
    have hcy : ContinuousOn (fun t ↦ G t y) (Set.Icc a b) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
    calc ∫ t in a..b, G t y ≤ ∫ _ in a..b, M :=
          intervalIntegral.integral_mono_on hab (hcy.intervalIntegrable_of_Icc hab)
            intervalIntegrable_const fun t ht ↦ hG_bdd t ht y
      _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hI_cont : Continuous I_fn := continuous_intervalIntegral_of_continuousOn hab hG_cont hG_abs
  have hg_int_nn : 0 ≤ ∫ t in a..b, g_bd t :=
    intervalIntegral.integral_nonneg hab fun t ht ↦
      (shiftedGaussianNorm_nonneg hr (G t)).trans (hg_ge t ht)
  rw [shiftedGaussianNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  dsimp only
  set L : ℝ := (∫ y : E, |I_fn y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)
  have hL_nn : 0 ≤ L := Real.rpow_nonneg (integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le) _
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0]; exact hg_int_nn
  · have hL2 : L ^ 2 = ∫ y : E, |I_fn y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) := by
      rw [show L = Real.sqrt _ by rw [Real.sqrt_eq_rpow], Real.sq_sqrt (integral_nonneg fun _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le)]
    have hprod_int := integrable_prod_Ioc_heatKernel (H := fun t y ↦ I_fn y * G t y) hab
      ((hI_cont.comp continuous_snd).continuousOn.mul hG_cont)
      (fun t ht y ↦ by
        rw [abs_mul]; exact mul_le_mul (hI_bdd y) (hG_abs t ht y) (abs_nonneg _) (by positivity)) ξ
    have hswap : L ^ 2 = ∫ t in a..b, ∫ y : E, I_fn y * G t y * TauCeti.heatKernel 1 (y - ξ) := by
      rw [hL2, intervalIntegral.integral_of_le hab, ← integral_integral_swap hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.rpow_two, sq_abs, sq, ← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    have hslice_le : ∀ t ∈ Set.Icc a b,
        ∫ y : E, I_fn y * G t y * TauCeti.heatKernel 1 (y - ξ) ≤ L * g_bd t := fun t ht ↦ by
      have hGt_c : Continuous (G t) :=
        hG_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
      have hI_int := integrable_rpow_heatKernel_of_bdd (by norm_num : (0 : ℝ) ≤ 2)
        hI_cont.aestronglyMeasurable hI_bdd ξ
      have hGt_int := integrable_rpow_heatKernel_of_bdd (by norm_num : (0 : ℝ) ≤ 2)
        hGt_c.aestronglyMeasurable (hG_abs t ht) ξ
      have heq : ∫ y : E, I_fn y * G t y * TauCeti.heatKernel 1 (y - ξ) =
          ∫ y : E, |I_fn y| * |G t y| * TauCeti.heatKernel 1 (y - ξ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          dsimp only; rw [abs_of_nonneg (hI_nn y), abs_of_nonneg (hG_nn t ht y)])
      rw [heq]
      refine (cauchy_schwarz_gaussian hI_cont.aestronglyMeasurable hGt_c.aestronglyMeasurable
        ξ hI_int hGt_int).trans ?_
      have hnorm_le : (∫ y : E, |G t y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ) ≤
          g_bd t :=
        (le_csSup (bddAbove_shiftedGaussianNorm_of_bdd two_pos hM hGt_c.aestronglyMeasurable
          (hG_abs t ht)) ⟨ξ, hξ, rfl⟩).trans (hg_ge t ht)
      exact mul_le_mul_of_nonneg_left hnorm_le hL_nn
    have hL2_le : L ^ 2 ≤ L * ∫ t in a..b, g_bd t := by
      rw [hswap, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab ?_ (hg_int.const_mul L) hslice_le
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hprod_int.swap.integral_prod_left
    nlinarith

/-- Integral Minkowski inequality in `shiftedGaussianNorm 4 r`. -/
theorem shiftedGaussianNorm_four_integral_le {n : ℕ} {a b r M B : ℝ}
    (hab : a ≤ b) (hr : 0 ≤ r) (hM : 0 ≤ M) (hB : 0 ≤ B)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc a b ×ˢ Set.univ))
    (hG_nn : ∀ t ∈ Set.Icc a b, ∀ y, 0 ≤ G t y)
    (hG_bdd : ∀ t ∈ Set.Icc a b, ∀ y, G t y ≤ M)
    (hG_norm : ∀ t ∈ Set.Icc a b, shiftedGaussianNorm 4 r (G t) ≤ B) :
    shiftedGaussianNorm 4 r (fun y ↦ ∫ t in a..b, G t y) ≤ (b - a) * B := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [shiftedGaussianNorm_const (by norm_num : (0 : ℝ) < 4) hr 0]
  have hG_abs : ∀ t ∈ Set.Icc a b, ∀ y, |G t y| ≤ M := fun t ht y ↦ by
    rw [abs_of_nonneg (hG_nn t ht y)]; exact hG_bdd t ht y
  have hr4 : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
  have hjensen : ∀ {h : ℝ → ℝ}, ContinuousOn h (Set.Icc a b) →
      (∫ t in a..b, h t) ^ 4 ≤ (b - a) ^ 3 * ∫ t in a..b, (h t) ^ 4 := by
    intro h hh_c
    have hsq : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc a b) →
        (∫ t in a..b, φ t) ^ 2 ≤ (b - a) * ∫ t in a..b, (φ t) ^ 2 := fun {φ} hφ ↦ by
      set c := (∫ t in a..b, φ t) / (b - a)
      have hnn : 0 ≤ ∫ t in a..b, (φ t - c) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
      have hi1 : IntervalIntegrable (fun t ↦ (φ t) ^ 2) volume a b :=
        (hφ.pow 2).intervalIntegrable_of_Icc hab
      have hi2 : IntervalIntegrable (fun t ↦ 2 * c * φ t) volume a b :=
        (hφ.intervalIntegrable_of_Icc hab).const_mul (2 * c)
      have hrew : (fun t ↦ (φ t - c) ^ 2) = fun t ↦ ((φ t) ^ 2 - 2 * c * φ t) + c ^ 2 := by
        funext t; ring
      rw [hrew, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at hnn
      have hba : 0 < b - a := sub_pos.2 hab_lt
      have hmul : (∫ t in a..b, φ t) ^ 2 / (b - a) =
          2 * c * (∫ t in a..b, φ t) - (b - a) * c ^ 2 := by
        dsimp only [c]; field_simp; ring
      exact (div_le_iff₀ hba).1 (by linarith) |>.trans_eq (mul_comm _ _)
    have h1 := hsq hh_c
    have hh2 : ContinuousOn (fun t ↦ (h t) ^ 2) (Set.Icc a b) := hh_c.pow 2
    have h2 := hsq hh2
    have h4 : (fun t ↦ ((h t) ^ 2) ^ 2) = fun t ↦ (h t) ^ 4 := by funext t; ring
    rw [h4] at h2
    calc (∫ t in a..b, h t) ^ 4 = ((∫ t in a..b, h t) ^ 2) ^ 2 := by ring
      _ ≤ ((b - a) * ∫ t in a..b, (h t) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = (b - a) ^ 2 * (∫ t in a..b, (h t) ^ 2) ^ 2 := mul_pow _ _ 2
      _ ≤ (b - a) ^ 2 * ((b - a) * ∫ t in a..b, (h t) ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (b - a) ^ 3 * ∫ t in a..b, (h t) ^ 4 := by ring
  rw [shiftedGaussianNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have hG4_cont : ContinuousOn (Function.uncurry fun t y ↦ (G t y) ^ 4) (Set.Icc a b ×ˢ Set.univ) :=
    hG_cont.pow 4
  have hprod_int := integrable_prod_Ioc_heatKernel (H := fun t y ↦ (G t y) ^ 4) hab
    hG4_cont (fun t ht y ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hG_abs t ht y) 4) ξ
  have hI_cont := continuous_intervalIntegral_of_continuousOn hab hG_cont hG_abs
  have hI_int := integrable_rpow_heatKernel_of_bdd (by norm_num : (0 : ℝ) ≤ 4)
    hI_cont.aestronglyMeasurable (fun y ↦ by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab fun t ht ↦ hG_nn t ht y)]
      have hcy : ContinuousOn (fun t ↦ G t y) (Set.Icc a b) :=
        hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
      calc ∫ t in a..b, G t y ≤ ∫ _ in a..b, M :=
            intervalIntegral.integral_mono_on hab (hcy.intervalIntegrable_of_Icc hab)
              intervalIntegrable_const fun t ht ↦ hG_bdd t ht y
        _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]) ξ
  have hint_le : ∫ y : E, |∫ t in a..b, G t y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
      ((b - a) * B) ^ 4 := by
    calc ∫ y : E, |∫ t in a..b, G t y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
        ≤ ∫ y : E, (b - a) ^ 3 *
            (∫ t in Set.Ioc a b, (G t y) ^ 4 * TauCeti.heatKernel 1 (y - ξ)) := by
          refine integral_mono hI_int (hprod_int.integral_prod_left.const_mul _) fun y ↦ ?_
          rw [hr4, ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const]
          have hcy : ContinuousOn (fun t ↦ G t y) (Set.Icc a b) :=
            hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
          nlinarith [hjensen hcy, TauCeti.heatKernel_pos one_pos (y - ξ)]
      _ = (b - a) ^ 3 * ∫ t in a..b, ∫ y : E, (G t y) ^ 4 * TauCeti.heatKernel 1 (y - ξ) := by
          rw [integral_const_mul, integral_integral_swap hprod_int,
            intervalIntegral.integral_of_le hab]
      _ ≤ (b - a) ^ 3 * ∫ _ in a..b, B ^ 4 := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
              hprod_int.swap.integral_prod_left)
            intervalIntegrable_const fun t ht ↦ ?_) (by positivity)
          have hGt_c : Continuous (G t) :=
            hG_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
          have hle1 : (∫ y : E, |G t y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ) ≤
              B :=
            (le_csSup (bddAbove_shiftedGaussianNorm_of_bdd (by norm_num) hM
              hGt_c.aestronglyMeasurable (hG_abs t ht)) ⟨ξ, hξ, rfl⟩).trans (hG_norm t ht)
          have hnn : 0 ≤ ∫ y : E, |G t y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
            integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (TauCeti.heatKernel_pos one_pos _).le
          have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hle1 4
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn,
            show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
          have hrew : (∫ y : E, (G t y) ^ 4 * TauCeti.heatKernel 1 (y - ξ)) =
              ∫ y : E, |G t y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hr4])
          rw [hrew]; exact hpow
      _ = ((b - a) * B) ^ 4 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc (∫ y : E, |∫ t in a..b, G t y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)
      ≤ (((b - a) * B) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le) hint_le (by positivity)
    _ = (b - a) * B := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num

/-- Joint continuity of `(u, y) ↦ exp (c * (τ - u)) * S₀(τ - u) (F u) y` for continuous `F`. -/
theorem continuousOn_ouDriftSemigroup_family {n : ℕ} {a b τ c M : ℝ}
    (_hb : b ≤ τ) {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ Set.Icc a b))
    (hF_bdd : ∀ u ∈ Set.Icc a b, ∀ z, |F z u| ≤ M) :
    ContinuousOn (Function.uncurry fun (u : ℝ) (y : EuclideanSpace ℝ (Fin n)) ↦
        Real.exp (c * (τ - u)) * ouDriftSemigroup (τ - u) (fun z ↦ F z u) y)
      (Set.Icc a b ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin n)
  have h1 : ContinuousOn (fun p : ℝ × E ↦ Real.exp (c * (τ - p.1))) (Set.Icc a b ×ˢ Set.univ) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_fst))).continuousOn
  refine h1.mul ?_
  have hrew : (fun p : ℝ × E ↦ ouDriftSemigroup (τ - p.1) (fun z ↦ F z p.1) p.2) =
      fun p : ℝ × E ↦ ∫ w : E, TauCeti.heatKernel 1 w *
        F (Real.exp (-(τ - p.1) / 2) • p.2 - Real.sqrt (1 - Real.exp (-(τ - p.1))) • w) p.1 := by
    funext p; exact ouDriftSemigroup_def _ _ _
  rw [hrew]
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun w : E ↦ TauCeti.heatKernel 1 w * M) ?_ ?_
    ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const M) ?_
  · intro p hp
    have hF_c : Continuous (fun z : E ↦ F z p.1) :=
      hF_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hp.1⟩
    have haff : Continuous (fun w : E ↦
        Real.exp (-(τ - p.1) / 2) • p.2 - Real.sqrt (1 - Real.exp (-(τ - p.1))) • w) := by
      fun_prop
    exact ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul
      (hF_c.comp haff)).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos w).le]
    exact mul_le_mul_of_nonneg_left (hF_bdd p.1 hp.1 _) (TauCeti.heatKernel_pos one_pos w).le
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    have harg : Continuous (fun p : ℝ × E ↦
        (Real.exp (-(τ - p.1) / 2) • p.2 - Real.sqrt (1 - Real.exp (-(τ - p.1))) • w, p.1)) := by
      have hc1 : Continuous (fun p : ℝ × E ↦ Real.exp (-(τ - p.1) / 2) • p.2) :=
        (Real.continuous_exp.comp ((continuous_const.sub continuous_fst).neg.div_const 2)).smul
          continuous_snd
      have hc2 : Continuous (fun p : ℝ × E ↦ Real.sqrt (1 - Real.exp (-(τ - p.1))) • w) :=
        ((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.sub continuous_fst).neg)).sqrt).smul continuous_const
      exact (hc1.sub hc2).prodMk continuous_fst
    exact continuousOn_const.mul (hF_cont.comp harg.continuousOn fun p hp ↦ ⟨trivial, hp.1⟩)

private theorem integrable_norm_sq_rpow_heatKernel {n : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |(‖y‖ ^ 2 : ℝ)| ^ q * TauCeti.heatKernel 1 (y - ξ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hmeas : AEStronglyMeasurable (fun y : E ↦
      |(‖y‖ ^ 2 : ℝ)| ^ q * TauCeti.heatKernel 1 (y - ξ)) volume :=
    ((Real.continuous_rpow_const hq).comp (continuous_norm.pow 2).abs).aestronglyMeasurable.mul
      ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hdom : Integrable (fun y : E ↦
      (2 : ℝ) ^ (2 * q) * (‖y - ξ‖ ^ (2 * q) * TauCeti.heatKernel 1 (y - ξ)) +
      ((2 : ℝ) ^ (2 * q) * ‖ξ‖ ^ (2 * q)) * TauCeti.heatKernel 1 (y - ξ)) :=
    (((TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) one_pos (by positivity)).comp_sub_right
      ξ).const_mul _).add
      (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (TauCeti.heatKernel_pos one_pos _).le)]
  have hnorm : ‖y‖ ≤ ‖y - ξ‖ + ‖ξ‖ := by
    have := norm_add_le (y - ξ) ξ; rwa [sub_add_cancel] at this
  have hmax : ‖y‖ ≤ 2 * max ‖y - ξ‖ ‖ξ‖ := by
    linarith [le_max_left ‖y - ξ‖ ‖ξ‖, le_max_right ‖y - ξ‖ ‖ξ‖]
  have hrpow : |(‖y‖ ^ 2 : ℝ)| ^ q ≤ (2 : ℝ) ^ (2 * q) * (‖y - ξ‖ ^ (2 * q) + ‖ξ‖ ^ (2 * q)) := by
    rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * q = 2 * q by norm_num]
    calc ‖y‖ ^ (2 * q) ≤ (2 * max ‖y - ξ‖ ‖ξ‖) ^ (2 * q) :=
          Real.rpow_le_rpow (norm_nonneg _) hmax (by positivity)
      _ = (2 : ℝ) ^ (2 * q) * (max ‖y - ξ‖ ‖ξ‖) ^ (2 * q) :=
          Real.mul_rpow two_pos.le (le_trans (norm_nonneg _) (le_max_left _ _))
      _ ≤ (2 : ℝ) ^ (2 * q) * (‖y - ξ‖ ^ (2 * q) + ‖ξ‖ ^ (2 * q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total ‖y - ξ‖ ‖ξ‖ with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (norm_nonneg (y - ξ)) (2 * q)]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * q)]
  have hK := (TauCeti.heatKernel_pos one_pos (y - ξ)).le
  nlinarith

/-- Shifted $L^{2, r}_\rho$ bound for the quadratic function `‖y‖ ^ 2`. -/
theorem shiftedGaussianNorm_two_norm_sq_le {n : ℕ} :
    ∃ C > 0, ∀ r ≥ 0,
      BddAbove ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (∫ y, |(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)) ''
          Metric.closedBall 0 r) ∧
      shiftedGaussianNorm 2 r (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ≤ C * (r ^ 2 + 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  set M4 : ℝ := (TauCeti.heatKernelMoment E 4 : ℝ)
  have hM4_nn : 0 ≤ M4 := (TauCeti.heatKernelMoment E 4).2
  set C : ℝ := Real.sqrt (8 * M4 + 8)
  refine ⟨C, Real.sqrt_pos.2 (by positivity), fun r hr ↦ ?_⟩
  have hpt : ∀ ξ ∈ Metric.closedBall (0 : E) r,
      (∫ y : E, |(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ) ≤
        C * (r ^ 2 + 1) := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    have hint_le : ∫ y : E, |(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
        (8 * M4 + 8) * (r ^ 2 + 1) ^ 2 := by
      have hdom : Integrable (fun y : E ↦
          8 * (‖y - ξ‖ ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) +
            (8 * r ^ 4) * TauCeti.heatKernel 1 (y - ξ)) :=
        (((TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) one_pos
          (by norm_num : (0 : ℝ) ≤ 4)).comp_sub_right ξ).const_mul 8).add
          (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _)
      calc ∫ y : E, |(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
          ≤ ∫ y : E, (8 * (‖y - ξ‖ ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) +
              (8 * r ^ 4) * TauCeti.heatKernel 1 (y - ξ)) := by
            refine integral_mono (integrable_norm_sq_rpow_heatKernel 2 (by norm_num) ξ) hdom
              fun y ↦ ?_
            have hnorm : ‖y‖ ≤ ‖y - ξ‖ + r := by
              have := norm_add_le (y - ξ) ξ; rw [sub_add_cancel] at this; linarith
            have hsq1 : ‖y‖ ^ 2 ≤ 2 * ‖y - ξ‖ ^ 2 + 2 * r ^ 2 := by
              have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
              nlinarith [sq_nonneg (‖y - ξ‖ - r)]
            have hsq2 : (‖y‖ ^ 2) ^ 2 ≤ 8 * ‖y - ξ‖ ^ 4 + 8 * r ^ 4 := by
              have h1 := pow_le_pow_left₀ (sq_nonneg ‖y‖) hsq1 2
              nlinarith [sq_nonneg (‖y - ξ‖ ^ 2 - r ^ 2)]
            rw [abs_of_nonneg (sq_nonneg _), Real.rpow_two,
              show ‖y - ξ‖ ^ (4 : ℝ) = ‖y - ξ‖ ^ 4 by
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
            nlinarith [TauCeti.heatKernel_pos one_pos (y - ξ)]
        _ = 8 * M4 + 8 * r ^ 4 := by
            rw [integral_add
              ((((TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) one_pos
                (by norm_num)).comp_sub_right ξ).const_mul 8))
              (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _),
              integral_const_mul, integral_const_mul,
              integral_sub_right_eq_self (fun u : E ↦ ‖u‖ ^ (4 : ℝ) * TauCeti.heatKernel 1 u),
              integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 1),
              TauCeti.integral_heatKernel one_pos, mul_one]
            simp [M4, TauCeti.coe_heatKernelMoment]
        _ ≤ (8 * M4 + 8) * (r ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg (r ^ 2), sq_nonneg r]
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (∫ y : E, |(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ))
        ≤ Real.sqrt ((8 * M4 + 8) * (r ^ 2 + 1) ^ 2) := Real.sqrt_le_sqrt hint_le
      _ = C * (r ^ 2 + 1) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨⟨C * (r ^ 2 + 1), by rintro _ ⟨ξ, hξ, rfl⟩; exact hpt ξ hξ⟩, ?_⟩
  rw [shiftedGaussianNorm_def]
  exact csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩)
    (by rintro _ ⟨ξ, hξ, rfl⟩; exact hpt ξ hξ)

/-- Shifted $L^{4, r}_\rho$ bound for the quadratic function `‖y‖ ^ 2`. -/
theorem shiftedGaussianNorm_four_norm_sq_le {n : ℕ} :
    ∃ C > 0, ∀ r ≥ 0,
      BddAbove ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (∫ y, |(‖y‖ ^ 2 : ℝ)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)) ''
          Metric.closedBall 0 r) ∧
      shiftedGaussianNorm 4 r (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ≤ C * (r ^ 2 + 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  set M8 : ℝ := (TauCeti.heatKernelMoment E 8 : ℝ)
  have hM8_nn : 0 ≤ M8 := (TauCeti.heatKernelMoment E 8).2
  set C : ℝ := (128 * M8 + 128) ^ (1 / 4 : ℝ)
  refine ⟨C, Real.rpow_pos_of_pos (by positivity) _, fun r hr ↦ ?_⟩
  have hpt : ∀ ξ ∈ Metric.closedBall (0 : E) r,
      (∫ y : E, |(‖y‖ ^ 2 : ℝ)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ) ≤
        C * (r ^ 2 + 1) := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    have hint_le : ∫ y : E, |(‖y‖ ^ 2 : ℝ)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
        (128 * M8 + 128) * (r ^ 2 + 1) ^ 4 := by
      have hdom : Integrable (fun y : E ↦
          128 * (‖y - ξ‖ ^ (8 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) +
            (128 * r ^ 8) * TauCeti.heatKernel 1 (y - ξ)) :=
        (((TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) one_pos
          (by norm_num : (0 : ℝ) ≤ 8)).comp_sub_right ξ).const_mul 128).add
          (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _)
      calc ∫ y : E, |(‖y‖ ^ 2 : ℝ)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
          ≤ ∫ y : E, (128 * (‖y - ξ‖ ^ (8 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) +
              (128 * r ^ 8) * TauCeti.heatKernel 1 (y - ξ)) := by
            refine integral_mono (integrable_norm_sq_rpow_heatKernel 4 (by norm_num) ξ) hdom
              fun y ↦ ?_
            have hnorm : ‖y‖ ≤ ‖y - ξ‖ + r := by
              have := norm_add_le (y - ξ) ξ; rw [sub_add_cancel] at this; linarith
            have hsq1 : ‖y‖ ^ 2 ≤ 2 * ‖y - ξ‖ ^ 2 + 2 * r ^ 2 := by
              have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
              nlinarith [sq_nonneg (‖y - ξ‖ - r)]
            have hsq2 : (‖y‖ ^ 2) ^ 2 ≤ 8 * ‖y - ξ‖ ^ 4 + 8 * r ^ 4 := by
              have h1 := pow_le_pow_left₀ (sq_nonneg ‖y‖) hsq1 2
              nlinarith [sq_nonneg (‖y - ξ‖ ^ 2 - r ^ 2)]
            have hsq4 : (‖y‖ ^ 2) ^ 4 ≤ 128 * ‖y - ξ‖ ^ 8 + 128 * r ^ 8 := by
              have h1 := pow_le_pow_left₀ (sq_nonneg (‖y‖ ^ 2)) hsq2 2
              have h2 : ((‖y‖ ^ 2) ^ 2) ^ 2 = (‖y‖ ^ 2) ^ 4 := by ring
              nlinarith [sq_nonneg (‖y - ξ‖ ^ 4 - r ^ 4)]
            rw [abs_of_nonneg (sq_nonneg _),
              show (‖y‖ ^ 2) ^ (4 : ℝ) = (‖y‖ ^ 2) ^ 4 by
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
              show ‖y - ξ‖ ^ (8 : ℝ) = ‖y - ξ‖ ^ 8 by
                rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
            nlinarith [TauCeti.heatKernel_pos one_pos (y - ξ)]
        _ = 128 * M8 + 128 * r ^ 8 := by
            rw [integral_add
              ((((TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) one_pos
                (by norm_num)).comp_sub_right ξ).const_mul 128))
              (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _),
              integral_const_mul, integral_const_mul,
              integral_sub_right_eq_self (fun u : E ↦ ‖u‖ ^ (8 : ℝ) * TauCeti.heatKernel 1 u),
              integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 1),
              TauCeti.integral_heatKernel one_pos, mul_one]
            simp [M8, TauCeti.coe_heatKernelMoment]
        _ ≤ (128 * M8 + 128) * (r ^ 2 + 1) ^ 4 := by
            have h1 : (r ^ 2 + 1) ^ 4 = r ^ 8 + 4 * r ^ 6 + 6 * r ^ 4 + 4 * r ^ 2 + 1 := by ring
            have : 0 ≤ 4 * r ^ 6 + 6 * r ^ 4 + 4 * r ^ 2 := by positivity
            have : 0 ≤ r ^ 8 := by positivity
            nlinarith
    calc (∫ y : E, |(‖y‖ ^ 2 : ℝ)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)
        ≤ ((128 * M8 + 128) * (r ^ 2 + 1) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (TauCeti.heatKernel_pos one_pos _).le) hint_le (by positivity)
      _ = C * (r ^ 2 + 1) := by
          dsimp only [C]
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (r ^ 2 + 1) 4, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  refine ⟨⟨C * (r ^ 2 + 1), by rintro _ ⟨ξ, hξ, rfl⟩; exact hpt ξ hξ⟩, ?_⟩
  rw [shiftedGaussianNorm_def]
  exact csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩)
    (by rintro _ ⟨ξ, hξ, rfl⟩; exact hpt ξ hξ)

/-- Shifted $L^{2, r}_\rho$ projection of a Duhamel-plus-quadratic pointwise comparison bound. -/
theorem shiftedGaussianNorm_two_le_of_duhamel_bound {n : ℕ} {r M₁ M₂ c3 c4 : ℝ}
    (hr : 0 ≤ r) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    {f a1 a2 : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∃ Mf, ∀ y, |f y| ≤ Mf)
    (ha1_meas : AEStronglyMeasurable a1 volume) (ha1_bdd : ∀ y, |a1 y| ≤ M₁)
    (ha2_meas : AEStronglyMeasurable a2 volume) (ha2_bdd : ∀ y, |a2 y| ≤ M₂)
    (hpt : ∀ y, |f y| ≤ a1 y + a2 y + (c3 * ‖y‖ ^ 2 + c4)) :
    shiftedGaussianNorm 2 r f ≤
      shiftedGaussianNorm 2 r a1 + shiftedGaussianNorm 2 r a2 +
        c3 * shiftedGaussianNorm 2 r (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) + c4 := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases hf_bdd with ⟨Mf, hMf⟩
  obtain ⟨Cq, _, hCq⟩ := shiftedGaussianNorm_two_norm_sq_le (n := n)
  have hq_bdd := (hCq r hr).1
  have h12_m : AEStronglyMeasurable (fun y ↦ a1 y + a2 y) volume := ha1_meas.add ha2_meas
  have h12_b : ∀ y, |a1 y + a2 y| ≤ M₁ + M₂ := fun y ↦
    (abs_add_le _ _).trans (add_le_add (ha1_bdd y) (ha2_bdd y))
  have hc3_m : AEStronglyMeasurable (fun y : E ↦ c3 * ‖y‖ ^ 2) volume :=
    (continuous_const.mul (continuous_norm.pow 2)).aestronglyMeasurable
  have hc3_int : ∀ ξ, Integrable (fun y : E ↦
      |c3 * ‖y‖ ^ 2| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := fun ξ ↦ by
    have := (integrable_norm_sq_rpow_heatKernel (n := n) 2 (by norm_num) ξ).const_mul (c3 ^ 2)
    refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg hc3, Real.mul_rpow hc3 (abs_nonneg _)]
    simp only [Real.rpow_two]; ring
  have hc3_bdd : BddAbove ((fun ξ : E ↦ (∫ y : E, |c3 * ‖y‖ ^ 2| ^ (2 : ℝ) *
      TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)) '' Metric.closedBall 0 r) := by
    rcases hq_bdd with ⟨B, hB⟩
    refine ⟨c3 * B, ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    have hrew : (fun y : E ↦ |c3 * ‖y‖ ^ 2| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) =
        fun y : E ↦ c3 ^ 2 * (|(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
      funext y; rw [abs_mul, abs_of_nonneg hc3, Real.mul_rpow hc3 (abs_nonneg _), Real.rpow_two]
      ring
    rw [hrew, integral_const_mul, Real.mul_rpow (sq_nonneg c3) (integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hc3]
    exact mul_le_mul_of_nonneg_left (hB ⟨ξ, hξ, rfl⟩) hc3
  have hc4_int : ∀ ξ, Integrable (fun y : E ↦
      |(c4 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := fun ξ ↦
    integrable_rpow_heatKernel_of_bdd (by norm_num) aestronglyMeasurable_const
      (fun _ ↦ le_rfl) ξ
  have h34_m : AEStronglyMeasurable (fun y : E ↦ c3 * ‖y‖ ^ 2 + c4) volume :=
    hc3_m.add aestronglyMeasurable_const
  have h34_int : ∀ ξ, Integrable (fun y : E ↦
      |c3 * ‖y‖ ^ 2 + c4| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := fun ξ ↦ by
    refine (((hc3_int ξ).add (hc4_int ξ)).const_mul 2).mono'
      (((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable h34_m.norm).mul
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le)]
    dsimp only [Pi.add_apply]; rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
    have htri := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (c3 * ‖y‖ ^ 2) c4) 2
    nlinarith [sq_nonneg (|c3 * ‖y‖ ^ 2| - |c4|), TauCeti.heatKernel_pos one_pos (y - ξ)]
  have h34_bdd : BddAbove ((fun ξ : E ↦ (∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (2 : ℝ) *
      TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)) '' Metric.closedBall 0 r) := by
    rcases hc3_bdd with ⟨B, hB⟩
    refine ⟨Real.sqrt (2 * (B ^ 2 + c4 ^ 2)), ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only; rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
        2 * ((∫ y : E, |c3 * ‖y‖ ^ 2| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) +
          ∫ y : E, |c4| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
      rw [← integral_add (hc3_int ξ) (hc4_int ξ), ← integral_const_mul]
      refine integral_mono (h34_int ξ) (((hc3_int ξ).add (hc4_int ξ)).const_mul 2) fun y ↦ ?_
      dsimp only [Pi.add_apply]; rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
      have htri := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (c3 * ‖y‖ ^ 2) c4) 2
      nlinarith [sq_nonneg (|c3 * ‖y‖ ^ 2| - |c4|), TauCeti.heatKernel_pos one_pos (y - ξ)]
    have hB_le : ∫ y : E, |c3 * ‖y‖ ^ 2| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤ B ^ 2 := by
      have hnn : 0 ≤ ∫ y : E, |c3 * ‖y‖ ^ 2| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (hB ⟨ξ, hξ, rfl⟩) 2
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    have hc4_eq : ∫ y : E, |c4| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) = c4 ^ 2 := by
      rw [integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 1),
        TauCeti.integral_heatKernel one_pos, mul_one, Real.rpow_two, sq_abs]
    linarith
  have hall_int : ∀ ξ, Integrable (fun y : E ↦
      |a1 y + a2 y + (c3 * ‖y‖ ^ 2 + c4)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := fun ξ ↦ by
    have h12_i := integrable_rpow_heatKernel_of_bdd (by norm_num : (0 : ℝ) ≤ 2) h12_m h12_b ξ
    refine ((h12_i.add (h34_int ξ)).const_mul 2).mono'
      (((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
        (h12_m.add h34_m).norm).mul
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le)]
    dsimp only [Pi.add_apply]; rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
    have htri := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (a1 y + a2 y) (c3 * ‖y‖ ^ 2 + c4)) 2
    nlinarith [sq_nonneg (|a1 y + a2 y| - |c3 * ‖y‖ ^ 2 + c4|),
      TauCeti.heatKernel_pos one_pos (y - ξ)]
  have hall_bdd : BddAbove ((fun ξ : E ↦ (∫ y : E, |a1 y + a2 y + (c3 * ‖y‖ ^ 2 + c4)| ^
      (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)) '' Metric.closedBall 0 r) := by
    rcases h34_bdd with ⟨B, hB⟩
    refine ⟨Real.sqrt (2 * ((M₁ + M₂) ^ 2 + B ^ 2)), ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only; rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_sqrt ?_
    have h12_i := integrable_rpow_heatKernel_of_bdd (by norm_num : (0 : ℝ) ≤ 2) h12_m h12_b ξ
    have h1 : ∫ y : E, |a1 y + a2 y + (c3 * ‖y‖ ^ 2 + c4)| ^ (2 : ℝ) *
          TauCeti.heatKernel 1 (y - ξ) ≤
        2 * ((∫ y : E, |a1 y + a2 y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) +
          ∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
      rw [← integral_add h12_i (h34_int ξ), ← integral_const_mul]
      refine integral_mono (hall_int ξ) ((h12_i.add (h34_int ξ)).const_mul 2) fun y ↦ ?_
      dsimp only [Pi.add_apply]; rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
      have htri := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (a1 y + a2 y) (c3 * ‖y‖ ^ 2 + c4)) 2
      nlinarith [sq_nonneg (|a1 y + a2 y| - |c3 * ‖y‖ ^ 2 + c4|),
        TauCeti.heatKernel_pos one_pos (y - ξ)]
    have hM12 : ∫ y : E, |a1 y + a2 y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
        (M₁ + M₂) ^ 2 := by
      calc ∫ y : E, |a1 y + a2 y| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
          ≤ ∫ y : E, (M₁ + M₂) ^ 2 * TauCeti.heatKernel 1 (y - ξ) :=
            integral_mono h12_i
              (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _)
              fun y ↦ by
                rw [Real.rpow_two]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (abs_nonneg _) (h12_b y) 2)
                  (TauCeti.heatKernel_pos one_pos _).le
        _ = (M₁ + M₂) ^ 2 := by
            rw [integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 1),
              TauCeti.integral_heatKernel one_pos, mul_one]
    have hB_le : ∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤ B ^ 2 := by
      have hnn : 0 ≤ ∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (hB ⟨ξ, hξ, rfl⟩) 2
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    linarith
  calc shiftedGaussianNorm 2 r f
      ≤ shiftedGaussianNorm 2 r (fun y ↦ (a1 y + a2 y) + (c3 * ‖y‖ ^ 2 + c4)) :=
        shiftedGaussianNorm_mono_pointwise two_pos hr
          (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num) hf_meas hMf ξ)
          hall_int hall_bdd hpt
    _ ≤ shiftedGaussianNorm 2 r (fun y ↦ a1 y + a2 y) +
          shiftedGaussianNorm 2 r (fun y ↦ c3 * ‖y‖ ^ 2 + c4) :=
        shiftedGaussianNorm_two_add_le hr h12_m h34_m
          (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num) h12_m h12_b ξ) h34_int
          (bddAbove_shiftedGaussianNorm_of_bdd two_pos (by positivity) h12_m h12_b) h34_bdd
    _ ≤ (shiftedGaussianNorm 2 r a1 + shiftedGaussianNorm 2 r a2) +
          (shiftedGaussianNorm 2 r (fun y ↦ c3 * ‖y‖ ^ 2) +
            shiftedGaussianNorm 2 r (fun _ ↦ c4)) :=
        add_le_add
          (shiftedGaussianNorm_two_add_le hr ha1_meas ha2_meas
            (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num) ha1_meas ha1_bdd ξ)
            (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num) ha2_meas ha2_bdd ξ)
            (bddAbove_shiftedGaussianNorm_of_bdd two_pos hM₁ ha1_meas ha1_bdd)
            (bddAbove_shiftedGaussianNorm_of_bdd two_pos hM₂ ha2_meas ha2_bdd))
          (shiftedGaussianNorm_two_add_le hr hc3_m aestronglyMeasurable_const hc3_int hc4_int
            hc3_bdd (bddAbove_shiftedGaussianNorm_of_bdd two_pos hc4 aestronglyMeasurable_const
              (fun _ ↦ by rw [abs_of_nonneg hc4])))
    _ = shiftedGaussianNorm 2 r a1 + shiftedGaussianNorm 2 r a2 +
          c3 * shiftedGaussianNorm 2 r (fun y ↦ ‖y‖ ^ 2) + c4 := by
        rw [shiftedGaussianNorm_const_mul two_pos hr hc3, shiftedGaussianNorm_const two_pos hr c4,
          abs_of_nonneg hc4]; ring

/-- Shifted $L^{4, r}_\rho$ projection of a Duhamel-plus-quadratic pointwise comparison bound. -/
theorem shiftedGaussianNorm_four_le_of_duhamel_bound {n : ℕ} {r M₁ M₂ c3 c4 : ℝ}
    (hr : 0 ≤ r) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    {f a1 a2 : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∃ Mf, ∀ y, |f y| ≤ Mf)
    (ha1_meas : AEStronglyMeasurable a1 volume) (ha1_bdd : ∀ y, |a1 y| ≤ M₁)
    (ha2_meas : AEStronglyMeasurable a2 volume) (ha2_bdd : ∀ y, |a2 y| ≤ M₂)
    (hpt : ∀ y, |f y| ≤ a1 y + a2 y + (c3 * ‖y‖ ^ 2 + c4)) :
    shiftedGaussianNorm 4 r f ≤
      4 * (shiftedGaussianNorm 4 r a1 + shiftedGaussianNorm 4 r a2 +
        c3 * shiftedGaussianNorm 4 r (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) + c4) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases hf_bdd with ⟨Mf, hMf⟩
  obtain ⟨Cq, _, hCq⟩ := shiftedGaussianNorm_four_norm_sq_le (n := n)
  have hq_bdd := (hCq r hr).1
  have hr4 : ∀ x : ℝ, |x| ^ (4 : ℝ) = |x| ^ 4 := fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h8 : ∀ a b : ℝ, |a + b| ^ 4 ≤ 8 * (|a| ^ 4 + |b| ^ 4) := fun a b ↦ by
    have h1 : |a + b| ^ 4 ≤ (|a| + |b|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) 4
    have h2 : 0 ≤ (|a| - |b|) ^ 2 * (7 * |a| ^ 2 + 10 * |a| * |b| + 7 * |b| ^ 2) := by
      have := abs_nonneg a; have := abs_nonneg b; positivity
    linarith
  have h12_m : AEStronglyMeasurable (fun y ↦ a1 y + a2 y) volume := ha1_meas.add ha2_meas
  have h12_b : ∀ y, |a1 y + a2 y| ≤ M₁ + M₂ := fun y ↦
    (abs_add_le _ _).trans (add_le_add (ha1_bdd y) (ha2_bdd y))
  have hc3_m : AEStronglyMeasurable (fun y : E ↦ c3 * ‖y‖ ^ 2) volume :=
    (continuous_const.mul (continuous_norm.pow 2)).aestronglyMeasurable
  have hc3_int : ∀ ξ, Integrable (fun y : E ↦
      |c3 * ‖y‖ ^ 2| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := fun ξ ↦ by
    have := (integrable_norm_sq_rpow_heatKernel (n := n) 4 (by norm_num) ξ).const_mul (c3 ^ 4)
    refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg hc3, Real.mul_rpow hc3 (abs_nonneg _),
      show c3 ^ (4 : ℝ) = c3 ^ 4 by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    ring
  have hc3_bdd : BddAbove ((fun ξ : E ↦ (∫ y : E, |c3 * ‖y‖ ^ 2| ^ (4 : ℝ) *
      TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)) '' Metric.closedBall 0 r) := by
    rcases hq_bdd with ⟨B, hB⟩
    refine ⟨c3 * B, ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    have hrew : (fun y : E ↦ |c3 * ‖y‖ ^ 2| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) =
        fun y : E ↦ c3 ^ 4 * (|(‖y‖ ^ 2 : ℝ)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
      funext y
      rw [abs_mul, abs_of_nonneg hc3, Real.mul_rpow hc3 (abs_nonneg _),
        show c3 ^ (4 : ℝ) = c3 ^ 4 by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      ring
    rw [hrew, integral_const_mul, Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le),
      ← Real.rpow_natCast c3 4, ← Real.rpow_mul hc3,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (hB ⟨ξ, hξ, rfl⟩) hc3
  have hc4_int : ∀ ξ, Integrable (fun y : E ↦
      |(c4 : ℝ)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := fun ξ ↦
    integrable_rpow_heatKernel_of_bdd (by norm_num) aestronglyMeasurable_const
      (fun _ ↦ le_rfl) ξ
  have h34_m : AEStronglyMeasurable (fun y : E ↦ c3 * ‖y‖ ^ 2 + c4) volume :=
    hc3_m.add aestronglyMeasurable_const
  have h34_int : ∀ ξ, Integrable (fun y : E ↦
      |c3 * ‖y‖ ^ 2 + c4| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := fun ξ ↦ by
    refine (((hc3_int ξ).add (hc4_int ξ)).const_mul 8).mono'
      (((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable h34_m.norm).mul
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le)]
    dsimp only [Pi.add_apply]; rw [hr4, hr4, hr4]
    nlinarith [h8 (c3 * ‖y‖ ^ 2) c4, TauCeti.heatKernel_pos one_pos (y - ξ)]
  have h34_bdd : BddAbove ((fun ξ : E ↦ (∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (4 : ℝ) *
      TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)) '' Metric.closedBall 0 r) := by
    rcases hc3_bdd with ⟨B, hB⟩
    refine ⟨(8 * (B ^ 4 + c4 ^ 4)) ^ (1 / 4 : ℝ), ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
    refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le) ?_ (by positivity)
    have h1 : ∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
        8 * ((∫ y : E, |c3 * ‖y‖ ^ 2| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) +
          ∫ y : E, |c4| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
      rw [← integral_add (hc3_int ξ) (hc4_int ξ), ← integral_const_mul]
      refine integral_mono (h34_int ξ) (((hc3_int ξ).add (hc4_int ξ)).const_mul 8) fun y ↦ ?_
      dsimp only [Pi.add_apply]; rw [hr4, hr4, hr4]
      nlinarith [h8 (c3 * ‖y‖ ^ 2) c4, TauCeti.heatKernel_pos one_pos (y - ξ)]
    have hB_le : ∫ y : E, |c3 * ‖y‖ ^ 2| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤ B ^ 4 := by
      have hnn : 0 ≤ ∫ y : E, |c3 * ‖y‖ ^ 2| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le
      have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (hB ⟨ξ, hξ, rfl⟩) 4
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn,
        show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h4
      exact h4
    have hc4_eq : ∫ y : E, |c4| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) = c4 ^ 4 := by
      rw [integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 1),
        TauCeti.integral_heatKernel one_pos, mul_one, hr4, abs_of_nonneg hc4]
    linarith
  have hall_int : ∀ ξ, Integrable (fun y : E ↦
      |a1 y + a2 y + (c3 * ‖y‖ ^ 2 + c4)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := fun ξ ↦ by
    have h12_i := integrable_rpow_heatKernel_of_bdd (by norm_num : (0 : ℝ) ≤ 4) h12_m h12_b ξ
    refine ((h12_i.add (h34_int ξ)).const_mul 8).mono'
      (((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
        (h12_m.add h34_m).norm).mul
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le)]
    dsimp only [Pi.add_apply]; rw [hr4, hr4, hr4]
    nlinarith [h8 (a1 y + a2 y) (c3 * ‖y‖ ^ 2 + c4), TauCeti.heatKernel_pos one_pos (y - ξ)]
  have hall_bdd : BddAbove ((fun ξ : E ↦ (∫ y : E, |a1 y + a2 y + (c3 * ‖y‖ ^ 2 + c4)| ^
      (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)) '' Metric.closedBall 0 r) := by
    rcases h34_bdd with ⟨B, hB⟩
    refine ⟨(8 * ((M₁ + M₂) ^ 4 + B ^ 4)) ^ (1 / 4 : ℝ), ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
    refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (TauCeti.heatKernel_pos one_pos _).le) ?_ (by positivity)
    have h12_i := integrable_rpow_heatKernel_of_bdd (by norm_num : (0 : ℝ) ≤ 4) h12_m h12_b ξ
    have h1 : ∫ y : E, |a1 y + a2 y + (c3 * ‖y‖ ^ 2 + c4)| ^ (4 : ℝ) *
          TauCeti.heatKernel 1 (y - ξ) ≤
        8 * ((∫ y : E, |a1 y + a2 y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) +
          ∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) := by
      rw [← integral_add h12_i (h34_int ξ), ← integral_const_mul]
      refine integral_mono (hall_int ξ) ((h12_i.add (h34_int ξ)).const_mul 8) fun y ↦ ?_
      dsimp only [Pi.add_apply]; rw [hr4, hr4, hr4]
      nlinarith [h8 (a1 y + a2 y) (c3 * ‖y‖ ^ 2 + c4), TauCeti.heatKernel_pos one_pos (y - ξ)]
    have hM12 : ∫ y : E, |a1 y + a2 y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤
        (M₁ + M₂) ^ 4 := by
      calc ∫ y : E, |a1 y + a2 y| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)
          ≤ ∫ y : E, (M₁ + M₂) ^ 4 * TauCeti.heatKernel 1 (y - ξ) :=
            integral_mono h12_i
              (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _)
              fun y ↦ by
                rw [hr4]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (abs_nonneg _) (h12_b y) 4)
                  (TauCeti.heatKernel_pos one_pos _).le
        _ = (M₁ + M₂) ^ 4 := by
            rw [integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 1),
              TauCeti.integral_heatKernel one_pos, mul_one]
    have hB_le : ∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) ≤ B ^ 4 := by
      have hnn : 0 ≤ ∫ y : E, |c3 * ‖y‖ ^ 2 + c4| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ) :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le
      have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (hB ⟨ξ, hξ, rfl⟩) 4
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn,
        show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h4
      exact h4
    linarith
  calc shiftedGaussianNorm 4 r f
      ≤ shiftedGaussianNorm 4 r (fun y ↦ (a1 y + a2 y) + (c3 * ‖y‖ ^ 2 + c4)) :=
        shiftedGaussianNorm_mono_pointwise (by norm_num) hr
          (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num) hf_meas hMf ξ)
          hall_int hall_bdd hpt
    _ ≤ 2 * (shiftedGaussianNorm 4 r (fun y ↦ a1 y + a2 y) +
          shiftedGaussianNorm 4 r (fun y ↦ c3 * ‖y‖ ^ 2 + c4)) :=
        shiftedGaussianNorm_four_add_le hr h12_m h34_m
          (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num) h12_m h12_b ξ) h34_int
          (bddAbove_shiftedGaussianNorm_of_bdd (by norm_num) (by positivity) h12_m h12_b) h34_bdd
    _ ≤ 2 * (2 * (shiftedGaussianNorm 4 r a1 + shiftedGaussianNorm 4 r a2) +
          2 * (shiftedGaussianNorm 4 r (fun y ↦ c3 * ‖y‖ ^ 2) +
            shiftedGaussianNorm 4 r (fun _ ↦ c4))) := by
        gcongr
        · exact shiftedGaussianNorm_four_add_le hr ha1_meas ha2_meas
            (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num) ha1_meas ha1_bdd ξ)
            (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num) ha2_meas ha2_bdd ξ)
            (bddAbove_shiftedGaussianNorm_of_bdd (by norm_num) hM₁ ha1_meas ha1_bdd)
            (bddAbove_shiftedGaussianNorm_of_bdd (by norm_num) hM₂ ha2_meas ha2_bdd)
        · exact shiftedGaussianNorm_four_add_le hr hc3_m aestronglyMeasurable_const hc3_int hc4_int
            hc3_bdd (bddAbove_shiftedGaussianNorm_of_bdd (by norm_num) hc4
              aestronglyMeasurable_const (fun _ ↦ by rw [abs_of_nonneg hc4]))
    _ = 4 * (shiftedGaussianNorm 4 r a1 + shiftedGaussianNorm 4 r a2 +
          c3 * shiftedGaussianNorm 4 r (fun y ↦ ‖y‖ ^ 2) + c4) := by
        rw [shiftedGaussianNorm_const_mul (by norm_num) hr hc3,
          shiftedGaussianNorm_const (by norm_num) hr c4, abs_of_nonneg hc4]; ring


end PaperLib.OrnsteinUhlenbeck
