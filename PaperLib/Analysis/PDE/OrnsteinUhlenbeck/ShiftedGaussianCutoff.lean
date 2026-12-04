/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.ShiftedGaussianCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Smooth Outer Cutoff and Large-Time Thresholds for Shifted-Gaussian Estimates

Smooth exponential outer cutoff dominating the tail indicator
$\mathbf{1}_{\|y\| \ge 2 K_0 \sqrt{s}}$, together with its shifted-Gaussian $L^{q, r}_\rho$ tail
bounds, Ornstein-Uhlenbeck semigroup pointwise decay estimates, and large-time threshold selection.

## Main results

* `PaperLib.OrnsteinUhlenbeck.outerCutoff`: smooth exponential outer cutoff dominating
  $\mathbf{1}_{\|y\| \ge 2 K_0 \sqrt{s}}$.
* `PaperLib.OrnsteinUhlenbeck.outerCutoff_shiftedGaussianNorm_le`: exponential tail bound in
  shifted Gaussian $L^{q, r}_\rho$ norms.
* `PaperLib.OrnsteinUhlenbeck.ouDriftSemigroup_outerCutoff_pointwise_le`: pointwise exponential
  tail bound after applying the OU drift semigroup.
* `PaperLib.OrnsteinUhlenbeck.exists_large_s1`: large-time threshold ensuring all asymptotic
  inequalities needed for the shifted-Gaussian parabolic estimates.

## References

* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*,
  Comm. Partial Differential Equations 17 (1992), no. 9–10, 1567–1596,
  doi:10.1080/03605309208820896.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626,
  doi:10.3934/dcds.2015.35.3585.

## Tags

Ornstein-Uhlenbeck, shifted Gaussian norm, Gaussian tails, outer cutoff
-/

public section

namespace PaperLib.OrnsteinUhlenbeck

open _root_.MeasureTheory Real Set Filter PaperLib.MeasureTheory
open scoped Topology Convolution RealInnerProductSpace NNReal

/-! ### Part 2: Smooth Outer Cutoff and Exponential Tail Bounds -/

/-- Smooth exponential outer cutoff dominating `1_{‖y‖ ≥ 2 K₀ √s}`. -/
noncomputable def outerCutoff {n : ℕ} (K₀ s : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 / (1 + Real.exp (-K₀ * Real.sqrt s *
    (Real.sqrt (‖y‖ ^ 2 + 1) - 7 / 4 * (K₀ * Real.sqrt s))))

/-- Continuity of `outerCutoff K₀ s`. -/
theorem outerCutoff_continuous {n : ℕ} (K₀ s : ℝ) :
    Continuous (outerCutoff (n := n) K₀ s) :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul ((((continuous_norm.pow 2).add continuous_const).sqrt).sub
      continuous_const)))) fun _ ↦ (add_pos one_pos (Real.exp_pos _)).ne'

/-- Nonnegativity of `outerCutoff K₀ s`. -/
theorem outerCutoff_nonneg {n : ℕ} (K₀ s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ outerCutoff K₀ s y :=
  div_nonneg two_pos.le (add_pos one_pos (Real.exp_pos _)).le

/-- Uniform upper bound `outerCutoff K₀ s y ≤ 2`. -/
theorem outerCutoff_le_two {n : ℕ} (K₀ s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    outerCutoff K₀ s y ≤ 2 := by
  have hexp := Real.exp_pos (-K₀ * Real.sqrt s *
    (Real.sqrt (‖y‖ ^ 2 + 1) - 7 / 4 * (K₀ * Real.sqrt s)))
  rw [outerCutoff, div_le_iff₀ (by linarith)]; linarith

/-- Lower bound `1 ≤ outerCutoff K₀ s y` for `(7 / 4) K₀ √s ≤ ‖y‖`. -/
theorem one_le_outerCutoff_of_ge {n : ℕ} {K₀ s : ℝ} (hK₀ : 0 < K₀) (hs : 0 < s)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 7 / 4 * (K₀ * Real.sqrt s) ≤ ‖y‖) :
    1 ≤ outerCutoff K₀ s y := by
  have hR : 0 ≤ K₀ * Real.sqrt s := by positivity
  have hsqrt : ‖y‖ ≤ Real.sqrt (‖y‖ ^ 2 + 1) :=
    (Real.sqrt_sq (norm_nonneg y)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hexp_le : Real.exp (-K₀ * Real.sqrt s *
      (Real.sqrt (‖y‖ ^ 2 + 1) - 7 / 4 * (K₀ * Real.sqrt s))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  rw [outerCutoff, one_le_div (add_pos one_pos (Real.exp_pos _))]; linarith

private theorem outerCutoff_le_exp_of_le {n : ℕ} {K₀ s : ℝ} (hK₀ : 0 < K₀) (hs : 0 < s)
    (hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ ≤ 3 / 2 * (K₀ * Real.sqrt s)) :
    outerCutoff K₀ s y ≤ 2 * Real.exp (-(K₀ ^ 2 * s / 8)) := by
  set R := K₀ * Real.sqrt s
  have hR2 : R ^ 2 = K₀ ^ 2 * s := by dsimp only [R]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hR : 0 ≤ R := by positivity
  have hsq : ‖y‖ ^ 2 + 1 ≤ (13 / 8 * R) ^ 2 := by
    have hy2 : ‖y‖ ^ 2 ≤ (3 / 2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    nlinarith
  have hrad : Real.sqrt (‖y‖ ^ 2 + 1) ≤ 13 / 8 * R := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 13 / 8 * R)]; exact Real.sqrt_le_sqrt hsq
  have harg : K₀ ^ 2 * s / 8 ≤
      -K₀ * Real.sqrt s * (Real.sqrt (‖y‖ ^ 2 + 1) - 7 / 4 * (K₀ * Real.sqrt s)) := by
    nlinarith
  have hden : Real.exp (K₀ ^ 2 * s / 8) ≤
      1 + Real.exp (-K₀ * Real.sqrt s *
        (Real.sqrt (‖y‖ ^ 2 + 1) - 7 / 4 * (K₀ * Real.sqrt s))) := by
    linarith [Real.exp_le_exp.2 harg]
  rw [outerCutoff, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left two_pos.le (Real.exp_pos _) hden

/-- Shifted $L^{q, r}_\rho$ exponential tail bound for `outerCutoff K₀ s`. -/
theorem outerCutoff_shiftedGaussianNorm_le {n : ℕ} {K₀ s q : ℝ}
    (hK₀ : 0 < K₀) (hs : 0 < s) (hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s))
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    shiftedGaussianNorm q (K₀ * Real.sqrt s) (outerCutoff (n := n) K₀ s) ≤
      2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) * Real.exp (-(K₀ ^ 2 / 128) * s) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hq0 : 0 < q := by linarith
  set R := K₀ * Real.sqrt s
  have hR : 0 ≤ R := by positivity
  have hR2 : R ^ 2 = K₀ ^ 2 * s := by dsimp only [R]; rw [mul_pow, Real.sq_sqrt hs.le]
  set δ₀ := K₀ ^ 2 / 128
  rw [shiftedGaussianNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hR⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  have hint_le : ∫ y : E, |outerCutoff K₀ s y| ^ q * TauCeti.heatKernel 1 (y - ξ) ≤
      (2 * Real.exp (-δ₀ * s)) ^ q * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) := by
    have hdom : Integrable (fun y : E ↦
        (2 * Real.exp (-(K₀ ^ 2 * s / 8))) ^ q * TauCeti.heatKernel 1 (y - ξ) +
        (2 ^ q * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 32))) *
          TauCeti.heatKernel 2 (y - ξ)) :=
      (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _).add
        (((TauCeti.integrable_heatKernel (E := E) two_pos).comp_sub_right ξ).const_mul _)
    calc ∫ y : E, |outerCutoff K₀ s y| ^ q * TauCeti.heatKernel 1 (y - ξ)
        ≤ ∫ y : E, ((2 * Real.exp (-(K₀ ^ 2 * s / 8))) ^ q * TauCeti.heatKernel 1 (y - ξ) +
            (2 ^ q * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 32))) *
              TauCeti.heatKernel 2 (y - ξ)) := by
          refine integral_mono
            (integrable_rpow_heatKernel_of_bdd (M := 2) hq0.le
              (outerCutoff_continuous K₀ s).aestronglyMeasurable
              (fun y ↦ by
                rw [abs_of_nonneg (outerCutoff_nonneg K₀ s y)]; exact outerCutoff_le_two K₀ s y)
              ξ) hdom fun y ↦ ?_
          by_cases hy : ‖y‖ ≤ 3 / 2 * R
          · have h1 := outerCutoff_le_exp_of_le hK₀ hs hlarge hy
            have h2 : |outerCutoff K₀ s y| ^ q ≤ (2 * Real.exp (-(K₀ ^ 2 * s / 8))) ^ q := by
              rw [abs_of_nonneg (outerCutoff_nonneg K₀ s y)]
              exact Real.rpow_le_rpow (outerCutoff_nonneg K₀ s y) h1 hq0.le
            have h3 : 0 ≤ (2 ^ q * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 32))) *
                TauCeti.heatKernel 2 (y - ξ) :=
              mul_nonneg (by positivity) (TauCeti.heatKernel_pos two_pos _).le
            linarith [mul_le_mul_of_nonneg_right h2 (TauCeti.heatKernel_pos one_pos (y - ξ)).le]
          · push Not at hy
            have hdist : R / 2 ≤ ‖y - ξ‖ := by linarith [norm_sub_norm_le y ξ]
            have hsq : K₀ ^ 2 * s / 32 ≤ ‖y - ξ‖ ^ 2 / 8 := by
              have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ R / 2) hdist 2; nlinarith
            have hk := TauCeti.heatKernel_eq_mul_heatKernel_two_mul (E := E) (t := 1) (y - ξ)
            rw [finrank_euclideanSpace_fin, mul_one, mul_one] at hk
            have hk_le : TauCeti.heatKernel 1 (y - ξ) ≤
                (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 32)) *
                  TauCeti.heatKernel 2 (y - ξ) := by
              rw [hk]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 (by linarith)) (by positivity))
                (TauCeti.heatKernel_pos two_pos _).le
            have hchi : |outerCutoff K₀ s y| ^ q ≤ (2 : ℝ) ^ q := by
              rw [abs_of_nonneg (outerCutoff_nonneg K₀ s y)]
              exact Real.rpow_le_rpow (outerCutoff_nonneg K₀ s y)
                (outerCutoff_le_two K₀ s y) hq0.le
            have h1 : |outerCutoff K₀ s y| ^ q * TauCeti.heatKernel 1 (y - ξ) ≤
                (2 ^ q * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 32))) *
                  TauCeti.heatKernel 2 (y - ξ) := by
              calc |outerCutoff K₀ s y| ^ q * TauCeti.heatKernel 1 (y - ξ)
                  ≤ 2 ^ q * ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 32)) *
                      TauCeti.heatKernel 2 (y - ξ)) :=
                    mul_le_mul hchi hk_le (TauCeti.heatKernel_pos one_pos _).le (by positivity)
                _ = _ := by ring
            have h0 : 0 ≤ (2 * Real.exp (-(K₀ ^ 2 * s / 8))) ^ q *
                TauCeti.heatKernel 1 (y - ξ) :=
              mul_nonneg (by positivity) (TauCeti.heatKernel_pos one_pos _).le
            linarith
      _ = (2 * Real.exp (-(K₀ ^ 2 * s / 8))) ^ q +
            2 ^ q * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 32)) := by
          rw [integral_add
            (((TauCeti.integrable_heatKernel (E := E) one_pos).comp_sub_right ξ).const_mul _)
            (((TauCeti.integrable_heatKernel (E := E) two_pos).comp_sub_right ξ).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 1),
            integral_sub_right_eq_self (TauCeti.heatKernel (E := E) 2),
            TauCeti.integral_heatKernel one_pos, TauCeti.integral_heatKernel two_pos,
            mul_one, mul_one]
      _ ≤ (2 * Real.exp (-δ₀ * s)) ^ q * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) := by
          rw [Real.mul_rpow two_pos.le (Real.exp_pos _).le,
            Real.mul_rpow two_pos.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
          have he1 : Real.exp (-(K₀ ^ 2 * s / 8) * q) ≤ Real.exp (-δ₀ * s * q) :=
            Real.exp_le_exp.2 (by dsimp only [δ₀]; nlinarith [sq_pos_of_pos hK₀])
          have he2 : Real.exp (-(K₀ ^ 2 * s / 32)) ≤ Real.exp (-δ₀ * s * q) :=
            Real.exp_le_exp.2 (by dsimp only [δ₀]; nlinarith [sq_pos_of_pos hK₀])
          have ht1 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q)
          have ht2 := mul_le_mul_of_nonneg_left he2
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ ((n : ℝ) / 2))
          linarith
  have hbase_ge : 1 ≤ 1 + (2 : ℝ) ^ ((n : ℝ) / 2) := by
    linarith [Real.rpow_pos_of_pos two_pos ((n : ℝ) / 2)]
  calc (∫ y : E, |outerCutoff K₀ s y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)
      ≤ ((2 * Real.exp (-δ₀ * s)) ^ q * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le) hint_le (by positivity)
    _ = (2 * Real.exp (-δ₀ * s)) * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) ^ (1 / q) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ (2 * Real.exp (-δ₀ * s)) * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le hbase_ge (div_le_one_of_le₀ hq1 hq0.le)).trans_eq
            (Real.rpow_one _)) (by positivity)
    _ = 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) * Real.exp (-δ₀ * s) := by ring

/-- Pointwise exponential tail bound for `S₀(Δ) (outerCutoff K₀ s)`. -/
theorem ouDriftSemigroup_outerCutoff_pointwise_le {n : ℕ} {K₀ s Δ : ℝ}
    (hK₀ : 0 < K₀) (hs : 0 < s) (hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s)) (hΔ : 0 ≤ Δ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ K₀ * Real.sqrt s / 2) :
    ouDriftSemigroup Δ (outerCutoff K₀ s) y ≤
      2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) * Real.exp (-(K₀ ^ 2 / 128) * s) := by
  let E := EuclideanSpace ℝ (Fin n)
  set R := K₀ * Real.sqrt s
  have hR : 0 ≤ R := by positivity
  have hR2 : R ^ 2 = K₀ ^ 2 * s := by dsimp only [R]; rw [mul_pow, Real.sq_sqrt hs.le]
  rw [ouDriftSemigroup_def]
  have hdom : Integrable (fun w : E ↦
      (2 * Real.exp (-(K₀ ^ 2 * s / 8))) * TauCeti.heatKernel 1 w +
      (2 * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 8))) * TauCeti.heatKernel 2 w) :=
    ((TauCeti.integrable_heatKernel (E := E) one_pos).const_mul _).add
      ((TauCeti.integrable_heatKernel (E := E) two_pos).const_mul _)
  calc ∫ w : E, TauCeti.heatKernel 1 w * outerCutoff K₀ s
        (Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w)
      ≤ ∫ w : E, ((2 * Real.exp (-(K₀ ^ 2 * s / 8))) * TauCeti.heatKernel 1 w +
          (2 * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 8))) *
            TauCeti.heatKernel 2 w) := by
        refine integral_mono (integrable_heatKernel_one_mul_comp (M := 2)
          (outerCutoff_continuous K₀ s).aestronglyMeasurable
          (fun z ↦ by
            rw [abs_of_nonneg (outerCutoff_nonneg K₀ s z)]; exact outerCutoff_le_two K₀ s z) _ _)
          hdom fun w ↦ ?_
        by_cases hw : ‖w‖ ≤ R
        · have harg_le : ‖Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w‖ ≤
              3 / 2 * R := by
            have he1 : Real.exp (-Δ / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
            have he2 : Real.sqrt (1 - Real.exp (-Δ)) ≤ 1 :=
              (Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-Δ)])).trans_eq Real.sqrt_one
            calc ‖Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w‖
                ≤ ‖Real.exp (-Δ / 2) • y‖ + ‖Real.sqrt (1 - Real.exp (-Δ)) • w‖ := norm_sub_le _ _
              _ = Real.exp (-Δ / 2) * ‖y‖ + Real.sqrt (1 - Real.exp (-Δ)) * ‖w‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
                    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              _ ≤ 1 * (R / 2) + 1 * R := add_le_add
                  (mul_le_mul he1 hy (norm_nonneg y) zero_le_one)
                  (mul_le_mul he2 hw (norm_nonneg w) zero_le_one)
              _ = 3 / 2 * R := by ring
          have h1 := outerCutoff_le_exp_of_le hK₀ hs hlarge harg_le
          have h2 : 0 ≤ (2 * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 8))) *
              TauCeti.heatKernel 2 w :=
            mul_nonneg (by positivity) (TauCeti.heatKernel_pos two_pos w).le
          nlinarith [TauCeti.heatKernel_pos one_pos w]
        · push Not at hw
          have hsq : K₀ ^ 2 * s / 8 ≤ ‖w‖ ^ 2 / 8 := by
            have := pow_le_pow_left₀ hR hw.le 2; nlinarith
          have hk := TauCeti.heatKernel_eq_mul_heatKernel_two_mul (E := E) (t := 1) w
          rw [finrank_euclideanSpace_fin, mul_one, mul_one] at hk
          have hk_le : TauCeti.heatKernel 1 w ≤
              (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(K₀ ^ 2 * s / 8)) *
                TauCeti.heatKernel 2 w := by
            rw [hk]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
              (TauCeti.heatKernel_pos two_pos w).le
          have hchi := outerCutoff_le_two K₀ s
            (Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w)
          have h0 : 0 ≤ (2 * Real.exp (-(K₀ ^ 2 * s / 8))) * TauCeti.heatKernel 1 w :=
            mul_nonneg (by positivity) (TauCeti.heatKernel_pos one_pos w).le
          have hprod := mul_le_mul hk_le hchi (outerCutoff_nonneg K₀ s _)
            (mul_nonneg (by positivity) (TauCeti.heatKernel_pos two_pos w).le)
          linarith
    _ = 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) * Real.exp (-(K₀ ^ 2 * s / 8)) := by
        rw [integral_add ((TauCeti.integrable_heatKernel (E := E) one_pos).const_mul _)
          ((TauCeti.integrable_heatKernel (E := E) two_pos).const_mul _),
          integral_const_mul, integral_const_mul, TauCeti.integral_heatKernel one_pos,
          TauCeti.integral_heatKernel two_pos, mul_one, mul_one]; ring
    _ ≤ 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)) * Real.exp (-(K₀ ^ 2 / 128) * s) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_pos_of_pos hK₀]

private theorem sub_log_ge_half {s : ℝ} (hs : 0 < s) : s / 2 ≤ s - Real.log s := by
  have h1 : Real.log (s / 2) ≤ s / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← Real.log_exp 1]; exact Real.log_le_log two_pos this
  rw [Real.log_div hs.ne' two_ne_zero] at h1; linarith

/-- Threshold `s₁ ≥ s₀ + 2` ensuring the asymptotic inequalities for Velázquez's estimate. -/
theorem exists_large_s1 {K₀ C₁ a' s₀ : ℝ}
    (hK₀ : 0 < K₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀) :
    ∃ s₁ ≥ s₀ + 2, ∀ s ≥ s₁,
      s₀ + 2 ≤ s - Real.log s ∧
      s / 2 ≤ s - Real.log s ∧
      49 / 64 * s ≤ s - Real.log s - 1 ∧
      1 ≤ 25 / 64 * (K₀ ^ 2 * s) ∧
      C₁ * Real.log s / (s - Real.log s) ^ a' ≤ 1 := by
  set B : ℝ := C₁ * (2 / a') * (2 : ℝ) ^ a'
  have hB_pos : 0 < B := by positivity
  set s₁ : ℝ := max (max (max (2 * (s₀ + 2)) 32) (64 / (25 * K₀ ^ 2)))
    ((max B 1) ^ (2 / a') + 1)
  refine ⟨s₁, ?_, fun s hs ↦ ?_⟩
  · have : 2 * (s₀ + 2) ≤ s₁ :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    linarith
  · have hs_ge1 : 2 * (s₀ + 2) ≤ s :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hs
    have hs_ge32 : 32 ≤ s :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hs
    have hs_pos : 0 < s := by linarith
    have hsbar_half : s / 2 ≤ s - Real.log s := sub_log_ge_half hs_pos
    have hsbar_ge : s₀ + 2 ≤ s - Real.log s := by linarith
    have hsbar_ratio : 49 / 64 * s ≤ s - Real.log s - 1 := by
      have h1 : Real.log (s / 8) ≤ s / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [← Real.log_exp 1]; exact Real.log_le_log two_pos this
      have h8 : Real.log 8 ≤ 3 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
      rw [Real.log_div hs_pos.ne' (by norm_num : (8 : ℝ) ≠ 0)] at h1
      linarith
    have hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s) := by
      have h1 : 64 / (25 * K₀ ^ 2) ≤ s :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 25 * K₀ ^ 2)).1 h1
      linarith
    have hlog_bound : C₁ * Real.log s / (s - Real.log s) ^ a' ≤ 1 := by
      have hlog : Real.log s ≤ (2 / a') * s ^ (a' / 2) := by
        have h1 : Real.log (s ^ (a' / 2)) ≤ s ^ (a' / 2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs_pos _)
        rw [Real.log_rpow hs_pos] at h1
        have h2 : a' / 2 * Real.log s ≤ s ^ (a' / 2) := by linarith
        calc Real.log s = (2 / a') * (a' / 2 * Real.log s) := by field_simp
          _ ≤ (2 / a') * s ^ (a' / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have hden : (s / 2) ^ a' ≤ (s - Real.log s) ^ a' :=
        Real.rpow_le_rpow (by positivity) hsbar_half ha'.le
      have hB_le : B ≤ s ^ (a' / 2) := by
        have h1 : (max B 1) ^ (2 / a') ≤ s := by
          have := le_trans (le_max_right _ _) hs; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ a' / 2)
        rw [← Real.rpow_mul (by positivity),
          show 2 / a' * (a' / 2) = 1 by field_simp, Real.rpow_one] at h2
        exact (le_max_left B 1).trans h2
      have hden_pos : 0 < (s - Real.log s) ^ a' := Real.rpow_pos_of_pos (by linarith) a'
      rw [div_le_one hden_pos]
      calc C₁ * Real.log s ≤ C₁ * ((2 / a') * s ^ (a' / 2)) :=
            mul_le_mul_of_nonneg_left hlog hC₁.le
        _ = (B / (2 : ℝ) ^ a') * s ^ (a' / 2) := by dsimp only [B]; field_simp
        _ ≤ (s ^ (a' / 2) / (2 : ℝ) ^ a') * s ^ (a' / 2) := by gcongr
        _ = s ^ a' / (2 : ℝ) ^ a' := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hs_pos]; congr 2; ring
        _ = (s / 2) ^ a' := (Real.div_rpow hs_pos.le two_pos.le a').symm
        _ ≤ (s - Real.log s) ^ a' := hden
    exact ⟨hsbar_ge, hsbar_half, hsbar_ratio, hlarge, hlog_bound⟩

end PaperLib.OrnsteinUhlenbeck
