module

public import PaperLib.Analysis.BoundaryGreen.DirichletGreenGradient

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Radial Power Integrability and Boundary-Weighted Kelvin Kernel Bounds

This module establishes radial power integrability and exact ball integral formulas for
$\|v\|^\alpha$ ($\alpha > -N$) on Euclidean balls in $\mathbb{R}^N$ ($N \ge 1$), together with
the interpolated boundary-weighted Kelvin bound
$$
G_\Omega(x, y) \le
  C_{\mathrm{ker}}\,\mathrm{dist}(y, \partial\Omega)^{1 - \beta'} \|x - y\|^{\beta' - N}
$$
for the Dirichlet Green kernel on a bounded $C^2$ domain $\Omega \subset \mathbb{R}^N$ and any
$\beta' \in (0, 1)$.

## Main declarations

* `TauCeti.PDE.integrableOn_ball_norm_rpow_of_gt_neg_dim`: integrability of `v ↦ ‖v‖ ^ α` on
  `Metric.ball 0 R` in `ℝ^N` (`1 ≤ N`) for `α > -N`.
* `TauCeti.PDE.setIntegral_ball_norm_rpow_of_gt_neg_dim`: exact spherical-coordinate evaluation of
  `∫ v in Metric.ball 0 R, ‖v‖ ^ α` in `ℝ^N` (`1 ≤ N`) for `α > -N`.
* `TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_kelvin_rpow_bound`: boundary-weighted Kelvin
  bound $G_\Omega(x, y) \le C_{\mathrm{ker}}\,\rho(y)^{1 - \beta'} \|x - y\|^{\beta' - N}$.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace TauCeti.PDE

open PaperLib.PDE

/-- Radial integrability of `‖v‖ ^ α` on `Metric.ball 0 R` in `ℝ^N` (`1 ≤ N`) for `α > -N`. -/
theorem integrableOn_ball_norm_rpow_of_gt_neg_dim {N : ℕ} (hN : 1 ≤ N)
    {α R : ℝ} (hα : -(N : ℝ) < α) (hR : 0 < R) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ α) (Metric.ball 0 R) volume := by
  rw [TauCeti.integrableOn_ball_norm_comp_iff (g := fun r ↦ r ^ α) hN]
  have heq : EqOn (fun r : ℝ ↦ r ^ α * r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (α + (N : ℝ) - 1)) (Ioo 0 R) := fun r hr ↦ by
    dsimp only
    rw [← Real.rpow_natCast r (N - 1), ← Real.rpow_add hr.1, Nat.cast_sub hN, Nat.cast_one]
    congr 1; ring
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioo
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← Set.uIoc_of_le hR.le]
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1

/-- Exact evaluation of `∫ v in Metric.ball 0 R, ‖v‖ ^ α` in `ℝ^N` (`1 ≤ N`) for `α > -N`. -/
theorem setIntegral_ball_norm_rpow_of_gt_neg_dim {N : ℕ} (hN : 1 ≤ N)
    {α R : ℝ} (hα : -(N : ℝ) < α) (hR : 0 < R) :
    ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ‖v‖ ^ α =
      TauCeti.roundSphereVolume (N - 1) * (R ^ (α + (N : ℝ)) / (α + (N : ℝ))) := by
  rw [TauCeti.setIntegral_ball_norm_comp hN (fun r ↦ r ^ α) R]
  congr 1
  have heq : EqOn (fun r : ℝ ↦ r ^ α * r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (α + (N : ℝ) - 1)) (Ioo 0 R) := fun r hr ↦ by
    dsimp only
    rw [← Real.rpow_natCast r (N - 1), ← Real.rpow_add hr.1, Nat.cast_sub hN, Nat.cast_one]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith : -(1 : ℝ) < α + (N : ℝ) - 1)),
    Real.zero_rpow (by linarith : α + (N : ℝ) - 1 + 1 ≠ 0)]
  have hexp : α + (N : ℝ) - 1 + 1 = α + (N : ℝ) := by ring
  rw [hexp, sub_zero]

/-- **Boundary-weighted Kelvin kernel bound**: on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`),
for any `β' ∈ (0, 1)`, there exists `C_ker > 0` depending only on `Ω` and `β'` such that
`boundaryGreenKernel N Ω x y ≤ C_ker * (boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ (N - β'))`
for all distinct `x, y ∈ Ω`. -/
theorem IsC2Domain.exists_boundaryGreenKernel_kelvin_rpow_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {β' : ℝ} (hβ'0 : 0 < β') (hβ'1 : β' < 1) :
    ∃ C_ker : ℝ, 0 < C_ker ∧
      ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        boundaryGreenKernel N Ω x y ≤
          C_ker * (Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')) := by
  obtain ⟨C₀, hC₀_pos, h_kel1, h_kel2, h_kel3⟩ :=
    IsC2Domain.exists_boundaryGreenKernel_kelvin_bound hΩ
  let D : ℝ := max 1 (Metric.diam Ω)
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hdiam_le_D : Metric.diam Ω ≤ D := le_max_right _ _
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with hN1 | hN2 | hN3
  · subst hN1
    refine ⟨C₀ * D, mul_pos hC₀_pos hD_pos, fun {x y} hx hy hxy ↦ ?_⟩
    have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hr_le_D : ‖x - y‖ ≤ D := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hΩ.isBounded hx hy).trans hdiam_le_D
    have hdy_pos : 0 < Metric.boundaryDist Ω y :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hy
    have hdy_le_D : Metric.boundaryDist Ω y ≤ D :=
      (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hy).trans hdiam_le_D
    have h1 : Metric.boundaryDist Ω y ≤ D ^ β' * Metric.boundaryDist Ω y ^ (1 - β') := by
      calc Metric.boundaryDist Ω y
          = Metric.boundaryDist Ω y ^ (β' + (1 - β')) := by ring_nf; rw [Real.rpow_one]
        _ = Metric.boundaryDist Ω y ^ β' * Metric.boundaryDist Ω y ^ (1 - β') :=
            Real.rpow_add hdy_pos _ _
        _ ≤ D ^ β' * Metric.boundaryDist Ω y ^ (1 - β') :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdy_pos.le hdy_le_D hβ'0.le)
              (Real.rpow_pos_of_pos hdy_pos _).le
    have h2 : 1 ≤ D ^ (1 - β') / ‖x - y‖ ^ ((1 : ℝ) - β') := by
      rw [one_le_div (Real.rpow_pos_of_pos hr_pos _)]
      exact Real.rpow_le_rpow hr_pos.le hr_le_D (by linarith)
    calc boundaryGreenKernel 1 Ω x y
        ≤ C₀ * Metric.boundaryDist Ω y := (h_kel1 rfl hx hy hxy).1
      _ ≤ C₀ * (D ^ β' * Metric.boundaryDist Ω y ^ (1 - β')) :=
          mul_le_mul_of_nonneg_left h1 hC₀_pos.le
      _ ≤ C₀ * (D ^ β' * Metric.boundaryDist Ω y ^ (1 - β')) *
            (D ^ (1 - β') / ‖x - y‖ ^ ((1 : ℝ) - β')) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = C₀ * (D ^ β' * D ^ (1 - β')) *
            (Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ (((1 : ℕ) : ℝ) - β')) := by
          rw [Nat.cast_one]; ring
      _ = (C₀ * D) *
            (Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ (((1 : ℕ) : ℝ) - β')) := by
          rw [← Real.rpow_add hD_pos, add_sub_cancel, Real.rpow_one]
  · subst hN2
    refine ⟨6 * C₀ * D, by positivity, fun {x y} hx hy hxy ↦ ?_⟩
    have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hr_le_D : ‖x - y‖ ≤ D := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hΩ.isBounded hx hy).trans hdiam_le_D
    have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
    have h_split : Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ (((2 : ℕ) : ℝ) - β') =
        (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') * ‖x - y‖⁻¹ := by
      rw [Nat.cast_ofNat, Real.div_rpow hdy_nn hr_pos.le,
        show (2 : ℝ) - β' = (1 - β') + 1 by ring, Real.rpow_add hr_pos, Real.rpow_one,
        div_mul_eq_div_div, div_eq_mul_inv]
    rw [h_split]
    rcases le_or_gt (Metric.boundaryDist Ω y) (2 * ‖x - y‖) with hle | hgt
    · have hq_nn : 0 ≤ Metric.boundaryDist Ω y / ‖x - y‖ := div_nonneg hdy_nn hr_pos.le
      have hq_le2 : Metric.boundaryDist Ω y / ‖x - y‖ ≤ 2 := (div_le_iff₀ hr_pos).mpr hle
      have hq_pow : Metric.boundaryDist Ω y / ‖x - y‖ ≤
          2 ^ β' * (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') := by
        calc Metric.boundaryDist Ω y / ‖x - y‖
            = (Metric.boundaryDist Ω y / ‖x - y‖) ^ (β' + (1 - β')) := by
              ring_nf; rw [Real.rpow_one]
          _ = (Metric.boundaryDist Ω y / ‖x - y‖) ^ β' *
                (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') :=
              Real.rpow_add_of_nonneg hq_nn hβ'0.le (by linarith)
          _ ≤ 2 ^ β' * (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq_nn hq_le2 hβ'0.le)
                (Real.rpow_nonneg hq_nn _)
      have h2_le : (2 : ℝ) ^ β' ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two hβ'1.le).trans_eq (Real.rpow_one 2)
      have h1_le_inv : 1 ≤ D * ‖x - y‖⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hr_pos]; exact hr_le_D
      calc boundaryGreenKernel 2 Ω x y
          ≤ 3 * C₀ * (Metric.boundaryDist Ω y / ‖x - y‖) :=
            (h_kel2 rfl hx hy hxy).2 hle
        _ ≤ 3 * C₀ * (2 ^ β' * (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β')) :=
            mul_le_mul_of_nonneg_left hq_pow (by positivity)
        _ ≤ 3 * C₀ * (2 * (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β')) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hq_nn _)) (by positivity)
        _ ≤ 3 * C₀ * (2 * (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β')) * (D * ‖x - y‖⁻¹) :=
            le_mul_of_one_le_right (by positivity) h1_le_inv
        _ = (6 * C₀ * D) * ((Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') * ‖x - y‖⁻¹) := by
            ring
    · have hq_ge1 : 1 ≤ Metric.boundaryDist Ω y / ‖x - y‖ := by
        rw [one_le_div hr_pos]; linarith
      have hq_pow_ge1 : 1 ≤ (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') :=
        Real.one_le_rpow hq_ge1 (by linarith)
      have hlog_le : Real.log (2 + Metric.diam Ω / ‖x - y‖) ≤ 3 * D * ‖x - y‖⁻¹ := by
        have hpos : 0 < 2 + Metric.diam Ω / ‖x - y‖ := by positivity
        calc Real.log (2 + Metric.diam Ω / ‖x - y‖)
            ≤ (2 + Metric.diam Ω / ‖x - y‖) - 1 := Real.log_le_sub_one_of_pos hpos
          _ ≤ 2 + D / ‖x - y‖ := by
              have := div_le_div_of_nonneg_right hdiam_le_D hr_pos.le; linarith
          _ ≤ 2 * (D / ‖x - y‖) + D / ‖x - y‖ := by
              have : 1 ≤ D / ‖x - y‖ := (one_le_div hr_pos).mpr hr_le_D; linarith
          _ = 3 * D * ‖x - y‖⁻¹ := by rw [div_eq_mul_inv]; ring
      calc boundaryGreenKernel 2 Ω x y
          ≤ C₀ * Real.log (2 + Metric.diam Ω / ‖x - y‖) := (h_kel2 rfl hx hy hxy).1
        _ ≤ C₀ * (3 * D * ‖x - y‖⁻¹) := mul_le_mul_of_nonneg_left hlog_le hC₀_pos.le
        _ ≤ C₀ * (3 * D * ‖x - y‖⁻¹) * (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') :=
            le_mul_of_one_le_right (by positivity) hq_pow_ge1
        _ = (3 * C₀ * D) * ((Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') * ‖x - y‖⁻¹) := by
            ring
        _ ≤ (6 * C₀ * D) * ((Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') * ‖x - y‖⁻¹) := by
            have : 0 ≤ (Metric.boundaryDist Ω y / ‖x - y‖) ^ (1 - β') * ‖x - y‖⁻¹ := by
              positivity
            nlinarith [mul_pos hC₀_pos hD_pos]
  · refine ⟨C₀ * D, mul_pos hC₀_pos hD_pos, fun {x y} hx hy hxy ↦ ?_⟩
    have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hr_le_D : ‖x - y‖ ≤ D := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hΩ.isBounded hx hy).trans hdiam_le_D
    have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
    set a : ℝ := ‖x - y‖ ^ (2 - (N : ℝ))
    set b : ℝ := Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ))
    have ha_nn : 0 ≤ a := (Real.rpow_pos_of_pos hr_pos _).le
    have hb_nn : 0 ≤ b := mul_nonneg hdy_nn (Real.rpow_pos_of_pos hr_pos _).le
    have h_interp : min a b ≤ a ^ β' * b ^ (1 - β') := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab]
        calc a = a ^ (β' + (1 - β')) := by ring_nf; rw [Real.rpow_one]
          _ = a ^ β' * a ^ (1 - β') := Real.rpow_add_of_nonneg ha_nn hβ'0.le (by linarith)
          _ ≤ a ^ β' * b ^ (1 - β') :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_nn hab (by linarith))
                (Real.rpow_nonneg ha_nn _)
      · rw [min_eq_right hba]
        calc b = b ^ (β' + (1 - β')) := by ring_nf; rw [Real.rpow_one]
          _ = b ^ β' * b ^ (1 - β') := Real.rpow_add_of_nonneg hb_nn hβ'0.le (by linarith)
          _ ≤ a ^ β' * b ^ (1 - β') :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb_nn hba hβ'0.le)
                (Real.rpow_nonneg hb_nn _)
    have h_alg : a ^ β' * b ^ (1 - β') =
        ‖x - y‖ * (Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')) := by
      dsimp [a, b]
      rw [Real.mul_rpow hdy_nn (Real.rpow_pos_of_pos hr_pos _).le,
        ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
      have h_comb : ‖x - y‖ ^ ((2 - (N : ℝ)) * β') *
          (Metric.boundaryDist Ω y ^ (1 - β') * ‖x - y‖ ^ ((1 - (N : ℝ)) * (1 - β'))) =
          Metric.boundaryDist Ω y ^ (1 - β') *
            (‖x - y‖ ^ ((2 - (N : ℝ)) * β') * ‖x - y‖ ^ ((1 - (N : ℝ)) * (1 - β'))) := by ring
      rw [h_comb, ← Real.rpow_add hr_pos]
      have hexp : (2 - (N : ℝ)) * β' + (1 - (N : ℝ)) * (1 - β') =
          1 + -((N : ℝ) - β') := by ring
      rw [hexp, Real.rpow_add hr_pos, Real.rpow_one]
      ring
    calc boundaryGreenKernel N Ω x y
        ≤ C₀ * min a b := h_kel3 hN3 hx hy hxy
      _ ≤ C₀ * (a ^ β' * b ^ (1 - β')) := mul_le_mul_of_nonneg_left h_interp hC₀_pos.le
      _ = C₀ * (‖x - y‖ * (Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β'))) := by
          rw [h_alg]
      _ ≤ C₀ * (D * (Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le_D (by positivity)) hC₀_pos.le
      _ = (C₀ * D) * (Metric.boundaryDist Ω y ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')) := by ring

end TauCeti.PDE
