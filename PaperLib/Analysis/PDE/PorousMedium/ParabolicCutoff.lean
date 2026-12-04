/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PDE.PorousMedium.ParabolicInterpolation
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Scale-Invariant Radial Spatial Cutoffs and Smooth Classical Localizations

Provides reusable standard-Lean-axioms spatial cutoff constructions in TauCeti's parabolic Hölder
space `ParabolicC2HolderSpace (1/2) (EuclideanSpace ℝ (Fin d)) ℝ hτ`:

1. `exists_radialSpatialCutoff`: universal scale-invariant radial spatial cutoffs `χ` equal to `1`
   on `closedBall x₀ r` and `0` outside `ball x₀ (r + ρ)`, with sharp `ρ`-scaled derivative and
   Hölder seminorm bounds up to order `2 + 1/2`.
2. `exists_parabolic_cutoff_of_classical`: local wrapping of any `C^∞` spacetime function `v - ε`
   into `ParabolicC2HolderSpace halfNN` via a compactly supported radial cutoff.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, AMS, 1996, Chapter 8.
- A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Chapter 3.
-/

public section
noncomputable section

namespace PaperLib.PorousMedium

open Metric Set Filter Topology TauCeti
open TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime
open scoped NNReal ENNReal ContDiff BoundedContinuousFunction

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma holderWith_of_dist_le_aux {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * (dist x y) ^ (r : ℝ)) :
    HolderWith C r f := by
  intro x y
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f x) (f y))
      ≤ ENNReal.ofReal ((C : ℝ) * (dist x y) ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal (h x y)
    _ = (C : ℝ≥0∞) * ENNReal.ofReal ((dist x y) ^ (r : ℝ)) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ = (C : ℝ≥0∞) * (ENNReal.ofReal (dist x y)) ^ (r : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) (NNReal.coe_nonneg r)]

/-! ### 3. Scale-Invariant Radial Spatial Cutoffs in `ParabolicC2HolderSpace halfNN` -/

private lemma holderWith_spatial_of_lipschitz {d : ℕ} {τ : ℝ}
    {W : Type*} [NormedAddCommGroup W] {F : E d → W} {A B ρ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hF_bound : ∀ x, ‖F x‖ ≤ A)
    (hF_lip : ∀ x y, dist (F x) (F y) ≤ (B / ρ) * dist x y) :
    HolderWith ⟨(B + 2 * A) * ρ ^ (-(1 / 2 : ℝ)), by positivity⟩ halfNN
      (fun p : slab (E := E d) 0 τ ↦ F (p : ParabolicSpaceTime (E d)).space) := by
  refine holderWith_of_dist_le_aux fun p q ↦ ?_
  rw [halfNN_coe]
  let x := (p : ParabolicSpaceTime (E d)).space
  let y := (q : ParabolicSpaceTime (E d)).space
  have hsp : dist x y ≤ dist p q := by
    simpa [x, y, Subtype.dist_eq] using dist_space_le (p : ParabolicSpaceTime (E d)) q
  by_cases hxy : dist x y ≤ ρ
  · have hsqrt : dist x y ≤ ρ ^ (1 / 2 : ℝ) * (dist x y) ^ (1 / 2 : ℝ) := by
      rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num), mul_zero]
      · calc dist x y = (dist x y) ^ (1 / 2 : ℝ) * (dist x y) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hpos]; norm_num
          _ ≤ ρ ^ (1 / 2 : ℝ) * (dist x y) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow dist_nonneg hxy (by norm_num))
                (Real.rpow_nonneg dist_nonneg _)
    have hpow : ρ ^ (1 / 2 : ℝ) / ρ = ρ ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one ρ]
      rw [← Real.rpow_sub hρ]; norm_num
    calc dist (F x) (F y) ≤ (B / ρ) * dist x y := hF_lip x y
      _ ≤ (B / ρ) * (ρ ^ (1 / 2 : ℝ) * (dist x y) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = B * (ρ ^ (1 / 2 : ℝ) / ρ) * (dist x y) ^ (1 / 2 : ℝ) := by ring
      _ = B * ρ ^ (-(1 / 2 : ℝ)) * (dist x y) ^ (1 / 2 : ℝ) := by rw [hpow]
      _ ≤ (B + 2 * A) * ρ ^ (-(1 / 2 : ℝ)) * (dist p q) ^ (1 / 2 : ℝ) := by
          gcongr
          linarith
  · have hgt : ρ < dist x y := not_le.mp hxy
    have hosc : dist (F x) (F y) ≤ 2 * A := by
      calc dist (F x) (F y) = ‖F x - F y‖ := dist_eq_norm _ _
        _ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
        _ ≤ A + A := add_le_add (hF_bound x) (hF_bound y)
        _ = 2 * A := by ring
    have h1 : 1 ≤ ρ ^ (-(1 / 2 : ℝ)) * (dist x y) ^ (1 / 2 : ℝ) := by
      have hle := Real.rpow_le_rpow hρ.le hgt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc (1 : ℝ) = ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
        _ ≤ ρ ^ (-(1 / 2 : ℝ)) * (dist x y) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hρ.le _)
    calc dist (F x) (F y) ≤ (2 * A) * (ρ ^ (-(1 / 2 : ℝ)) * (dist x y) ^ (1 / 2 : ℝ)) :=
          hosc.trans (le_mul_of_one_le_right (by positivity) h1)
      _ = (2 * A * ρ ^ (-(1 / 2 : ℝ))) * (dist x y) ^ (1 / 2 : ℝ) := by ring
      _ ≤ ((B + 2 * A) * ρ ^ (-(1 / 2 : ℝ))) * (dist p q) ^ (1 / 2 : ℝ) := by
          gcongr
          linarith

private lemma exists_smoothTransition_deriv_bounds :
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ L) ∧
      (∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ L) ∧
      (∀ t : ℝ, |deriv (deriv (deriv Real.smoothTransition)) t| ≤ L) := by
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨L₂, hL₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hcd3 : Continuous (deriv (deriv (deriv Real.smoothTransition))) := by
    have hcd : ContDiff ℝ ((0 + 3 : ℕ) : WithTop ℕ∞) Real.smoothTransition :=
      Real.smoothTransition.contDiff
    have h3 : ContDiff ℝ (0 : ℕ) (deriv^[3] Real.smoothTransition) :=
      hcd.iterate_deriv' 0 3
    simpa [Function.iterate_succ_apply'] using h3.continuous
  have hsupp3 : HasCompactSupport (deriv (deriv (deriv Real.smoothTransition))) :=
    (Real.smoothTransition.hasCompactSupport_deriv.deriv).deriv
  obtain ⟨L₃, hL₃⟩ := hcd3.bounded_above_of_compact_support hsupp3
  let L : ℝ := max 1 (max L₁ (max L₂ L₃))
  refine ⟨L, le_max_left _ _, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (Real.norm_eq_abs _ ▸ hL₁ t).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Real.norm_eq_abs _ ▸ hL₂ t).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (Real.norm_eq_abs _ ▸ hL₃ t).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma radialSpatialCutoff_fields {d : ℕ} (x₀ : E d) {r ρ L : ℝ}
    (hr : 0 ≤ r) (hρ : 0 < ρ) (hL1 : 1 ≤ L)
    (hL₁ : ∀ t, |deriv Real.smoothTransition t| ≤ L)
    (hL₂ : ∀ t, |deriv (deriv Real.smoothTransition) t| ≤ L)
    (hL₃ : ∀ t, |deriv (deriv (deriv Real.smoothTransition)) t| ≤ L) :
    ∃ (f : E d → ℝ) (Df : E d → E d →L[ℝ] ℝ) (D2f : E d → E d →L[ℝ] E d →L[ℝ] ℝ),
      (∀ y, f y ∈ Set.Icc 0 1) ∧
      (∀ y, dist y x₀ ≤ r → f y = 1) ∧
      (∀ y, r + ρ ≤ dist y x₀ → f y = 0) ∧
      (∀ y, HasFDerivAt f (Df y) y) ∧
      (∀ y, HasFDerivAt Df (D2f y) y) ∧
      (∀ y, ‖f y‖ ≤ 1) ∧
      (∀ y, ‖Df y‖ ≤ 2 * L / ρ) ∧
      (∀ y, ‖D2f y‖ ≤ 6 * L / ρ ^ 2) ∧
      (∀ x y, dist (f x) (f y) ≤ (2 * L / ρ) * dist x y) ∧
      (∀ x y, dist (Df x) (Df y) ≤ (6 * L / ρ ^ 2) * dist x y) ∧
      (∀ x y, dist (D2f x) (D2f y) ≤ (20 * L / ρ ^ 3) * dist x y) := by
  let D : ℝ := (r + ρ) ^ 2 - r ^ 2
  have hD_eq : D = ρ * (2 * r + ρ) := by dsimp [D]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have h2rD : 2 * (r + ρ) / D ≤ 2 / ρ := by
    rw [hD_eq, div_le_div_iff₀ (by positivity) hρ]
    nlinarith [hr, hρ]
  have h2D : 2 / D ≤ 2 / ρ ^ 2 := by
    rw [hD_eq, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hρ)]
    nlinarith [hr, hρ]
  -- Quadratic radial profile q(y) = ((r + ρ)^2 - ‖y - x₀‖^2) / D
  let q : E d → ℝ := fun y ↦ ((r + ρ) ^ 2 - ‖y - x₀‖ ^ 2) / D
  let Dq : E d → E d →L[ℝ] ℝ := fun y ↦ (-2 / D) • innerSL ℝ (y - x₀)
  let D2q : E d →L[ℝ] E d →L[ℝ] ℝ := (-2 / D) • innerSL ℝ
  have hq_fd : ∀ y, HasFDerivAt q (Dq y) y := fun y ↦ by
    have hsub : HasFDerivAt (fun z : E d ↦ z - x₀) (ContinuousLinearMap.id ℝ (E d)) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hnsq : HasFDerivAt (fun z : E d ↦ ‖z - x₀‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (y - x₀)) y := by
      have h1 := (hasStrictFDerivAt_norm_sq (y - x₀)).hasFDerivAt.comp y hsub
      exact h1.congr_fderiv (by ext v; simp)
    have hnum : HasFDerivAt (fun z : E d ↦ (r + ρ) ^ 2 - ‖z - x₀‖ ^ 2)
        (-((2 : ℝ) • innerSL ℝ (y - x₀))) y := by
      have h1 : HasFDerivAt (fun z : E d ↦ (r + ρ) ^ 2 - ‖z - x₀‖ ^ 2)
          ((0 : E d →L[ℝ] ℝ) - (2 : ℝ) • innerSL ℝ (y - x₀)) y :=
        (hasFDerivAt_const ((r + ρ) ^ 2) y).sub hnsq
      exact h1.congr_fderiv (by ext v; simp)
    have hmul : HasFDerivAt (fun z : E d ↦ ((r + ρ) ^ 2 - ‖z - x₀‖ ^ 2) * D⁻¹)
        (D⁻¹ • (-((2 : ℝ) • innerSL ℝ (y - x₀)))) y :=
      (hnum.const_smul D⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [smul_eq_mul, mul_comm])
    have hq_eq : HasFDerivAt q (D⁻¹ • (-((2 : ℝ) • innerSL ℝ (y - x₀)))) y :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [q, div_eq_mul_inv])
    exact hq_eq.congr_fderiv (by
      ext v
      simp [Dq, div_eq_mul_inv]
      ring)
  have hDq_fd : ∀ y, HasFDerivAt Dq D2q y := fun y ↦ by
    have hsub : HasFDerivAt (fun z : E d ↦ z - x₀) (ContinuousLinearMap.id ℝ (E d)) y :=
      (hasFDerivAt_id y).sub_const x₀
    have h1 : HasFDerivAt (fun z : E d ↦ (-2 / D) • innerSL ℝ (z - x₀))
        ((-2 / D) • ((innerSL ℝ (E := E d)).comp (ContinuousLinearMap.id ℝ (E d)))) y :=
      ((innerSL ℝ (E := E d)).hasFDerivAt.comp y hsub).const_smul (-2 / D)
    exact h1.congr_fderiv (by simp [D2q])
  have hDq_norm : ∀ y, ‖y - x₀‖ ≤ r + ρ → ‖Dq y‖ ≤ 2 / ρ := fun y hy ↦ by
    have hinner : ‖innerSL ℝ (y - x₀)‖ ≤ ‖y - x₀‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [Real.norm_eq_abs, innerSL_apply_apply]
        exact abs_real_inner_le_norm (y - x₀) v
    calc ‖Dq y‖ = |(-2 / D)| * ‖innerSL ℝ (y - x₀)‖ := by
          dsimp [Dq]; rw [norm_smul, Real.norm_eq_abs]
      _ = (2 / D) * ‖innerSL ℝ (y - x₀)‖ := by
          rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hD_pos]
      _ ≤ (2 / D) * (r + ρ) := mul_le_mul_of_nonneg_left (hinner.trans hy) (by positivity)
      _ = 2 * (r + ρ) / D := by ring
      _ ≤ 2 / ρ := h2rD
  have hD2q_norm : ‖D2q‖ ≤ 2 / ρ ^ 2 := by
    have hinner : ‖(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ by
          rw [Real.norm_eq_abs, innerSL_apply_apply]
          exact abs_real_inner_le_norm u v
    calc ‖D2q‖ = |(-2 / D)| * ‖(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)‖ := by
          dsimp [D2q]; rw [norm_smul, Real.norm_eq_abs]
      _ = (2 / D) * ‖(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)‖ := by
          rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hD_pos]
      _ ≤ (2 / D) * 1 := mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 2 / D := mul_one _
      _ ≤ 2 / ρ ^ 2 := h2D
  -- Support helper: derivatives of smoothTransition vanish when ‖y - x₀‖ > r + ρ (i.e. q y < 0)
  have hq_neg_of_gt : ∀ y, r + ρ < ‖y - x₀‖ → q y < 0 := fun y hy ↦ by
    dsimp [q]
    exact div_neg_of_neg_of_pos (by nlinarith [hr, hρ]) hD_pos
  have hψ1_zero : ∀ y, r + ρ < ‖y - x₀‖ → deriv Real.smoothTransition (q y) = 0 := fun y hy ↦
    Real.smoothTransition.deriv_of_neg (hq_neg_of_gt y hy)
  have hψ2_zero : ∀ y, r + ρ < ‖y - x₀‖ → deriv (deriv Real.smoothTransition) (q y) = 0 :=
    fun y hy ↦ Real.smoothTransition.deriv_deriv_of_neg (hq_neg_of_gt y hy)
  have hψ3_zero : ∀ y, r + ρ < ‖y - x₀‖ →
      deriv (deriv (deriv Real.smoothTransition)) (q y) = 0 := fun y hy ↦ by
    have hq_lt : q y < 0 := hq_neg_of_gt y hy
    have hev : deriv (deriv Real.smoothTransition) =ᶠ[𝓝 (q y)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hq_lt] with t ht
      exact Real.smoothTransition.deriv_deriv_of_neg ht
    rw [hev.deriv_eq, deriv_const]
  -- Define f, Df, D2f
  let B : (E d →L[ℝ] ℝ) →L[ℝ] (E d →L[ℝ] ℝ) →L[ℝ] (E d →L[ℝ] E d →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ (E d) (E d →L[ℝ] ℝ)
  let f : E d → ℝ := fun y ↦ Real.smoothTransition (q y)
  let Df : E d → E d →L[ℝ] ℝ := fun y ↦ deriv Real.smoothTransition (q y) • Dq y
  let D2f : E d → E d →L[ℝ] E d →L[ℝ] ℝ := fun y ↦
    deriv (deriv Real.smoothTransition) (q y) • B (Dq y) (Dq y) +
      deriv Real.smoothTransition (q y) • D2q
  have hf_fd : ∀ y, HasFDerivAt f (Df y) y := fun y ↦ by
    have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
      (q y)).hasDerivAt.comp_hasFDerivAt y (hq_fd y)
    exact h1
  have hψ1_comp_fd : ∀ y, HasFDerivAt (fun z ↦ deriv Real.smoothTransition (q z))
      (deriv (deriv Real.smoothTransition) (q y) • Dq y) y := fun y ↦
    (Real.smoothTransition.differentiable_deriv (q y)).hasDerivAt.comp_hasFDerivAt y (hq_fd y)
  have hψ2_comp_fd : ∀ y, HasFDerivAt (fun z ↦ deriv (deriv Real.smoothTransition) (q z))
      (deriv (deriv (deriv Real.smoothTransition)) (q y) • Dq y) y := fun y ↦ by
    have hcd : ContDiff ℝ ((1 + 2 : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
      Real.smoothTransition.contDiff
    have hcd2 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv (deriv Real.smoothTransition)) := by
      simpa [Function.iterate_succ_apply'] using hcd.iterate_deriv' 1 2
    exact (hcd2.differentiable (by simp) (q y)).hasDerivAt.comp_hasFDerivAt y (hq_fd y)
  have hDf_fd : ∀ y, HasFDerivAt Df (D2f y) y := fun y ↦ by
    have hsmul := (hψ1_comp_fd y).smul (hDq_fd y)
    refine hsmul.congr_fderiv ?_
    ext u v
    simp [D2f, B]; ring
  -- Bounds on f, Df, D2f, and Lipschitz constant of D2f
  have hf_bound : ∀ y, ‖f y‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_eq_abs]; exact Real.smoothTransition.abs_le_one (q y)
  have hDf_bound : ∀ y, ‖Df y‖ ≤ 2 * L / ρ := fun y ↦ by
    by_cases hy : ‖y - x₀‖ ≤ r + ρ
    · calc ‖Df y‖ = |deriv Real.smoothTransition (q y)| * ‖Dq y‖ := by
            dsimp [Df]; rw [norm_smul, Real.norm_eq_abs]
        _ ≤ L * (2 / ρ) := mul_le_mul (hL₁ (q y)) (hDq_norm y hy) (norm_nonneg _) (by positivity)
        _ = 2 * L / ρ := by ring
    · rw [show Df y = 0 by simp [Df, hψ1_zero y (not_le.mp hy)], norm_zero]
      positivity
  have hsmulRight_norm : ∀ (a b : E d →L[ℝ] ℝ), ‖B a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg b)) fun u ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [B, ContinuousLinearMap.smulRightL_apply_apply,
        ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_mul]
      calc |a u| * |b v| ≤ (‖a‖ * ‖u‖) * (‖b‖ * ‖v‖) :=
            mul_le_mul (a.le_opNorm u) (b.le_opNorm v) (abs_nonneg _) (by positivity)
        _ = ‖a‖ * ‖b‖ * ‖u‖ * ‖v‖ := by ring
  have hD2f_bound : ∀ y, ‖D2f y‖ ≤ 6 * L / ρ ^ 2 := fun y ↦ by
    by_cases hy : ‖y - x₀‖ ≤ r + ρ
    · have ht1 : ‖deriv (deriv Real.smoothTransition) (q y) • B (Dq y) (Dq y)‖ ≤
          4 * L / ρ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |deriv (deriv Real.smoothTransition) (q y)| * ‖B (Dq y) (Dq y)‖
            ≤ L * (‖Dq y‖ * ‖Dq y‖) :=
              mul_le_mul (hL₂ (q y)) (hsmulRight_norm (Dq y) (Dq y)) (norm_nonneg _) (by positivity)
          _ ≤ L * ((2 / ρ) * (2 / ρ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hDq_norm y hy) (hDq_norm y hy) (norm_nonneg _) (by positivity))
                (by positivity)
          _ = 4 * L / ρ ^ 2 := by ring
      have ht2 : ‖deriv Real.smoothTransition (q y) • D2q‖ ≤ 2 * L / ρ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |deriv Real.smoothTransition (q y)| * ‖D2q‖
            ≤ L * (2 / ρ ^ 2) := mul_le_mul (hL₁ (q y)) hD2q_norm (norm_nonneg _) (by positivity)
          _ = 2 * L / ρ ^ 2 := by ring
      calc ‖D2f y‖ ≤ 4 * L / ρ ^ 2 + 2 * L / ρ ^ 2 := (norm_add_le _ _).trans (add_le_add ht1 ht2)
        _ = 6 * L / ρ ^ 2 := by ring
    · have hgt := not_le.mp hy
      rw [show D2f y = 0 by simp [D2f, hψ1_zero y hgt, hψ2_zero y hgt], norm_zero]
      positivity
  -- Scalar Lipschitz bounds for ψ'(q ·), ψ''(q ·), and Dq, giving Lipschitz bound for D2f
  have hψ1_lip : ∀ x y,
      |deriv Real.smoothTransition (q x) - deriv Real.smoothTransition (q y)| ≤
        (2 * L / ρ) * ‖x - y‖ := fun x y ↦ by
    have hbd : ∀ z, ‖deriv (deriv Real.smoothTransition) (q z) • Dq z‖ ≤ 2 * L / ρ := fun z ↦ by
      by_cases hz : ‖z - x₀‖ ≤ r + ρ
      · rw [norm_smul, Real.norm_eq_abs]
        calc |deriv (deriv Real.smoothTransition) (q z)| * ‖Dq z‖
            ≤ L * (2 / ρ) := mul_le_mul (hL₂ (q z)) (hDq_norm z hz) (norm_nonneg _) (by positivity)
          _ = 2 * L / ρ := by ring
      · rw [hψ2_zero z (not_le.mp hz), zero_smul, norm_zero]; positivity
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hψ1_comp_fd z).hasFDerivWithinAt) (fun z _ ↦ hbd z)
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using hmv
  have hψ2_lip : ∀ x y,
      |deriv (deriv Real.smoothTransition) (q x) - deriv (deriv Real.smoothTransition) (q y)| ≤
        (2 * L / ρ) * ‖x - y‖ := fun x y ↦ by
    have hbd : ∀ z, ‖deriv (deriv (deriv Real.smoothTransition)) (q z) • Dq z‖ ≤
        2 * L / ρ := fun z ↦ by
      by_cases hz : ‖z - x₀‖ ≤ r + ρ
      · rw [norm_smul, Real.norm_eq_abs]
        calc |deriv (deriv (deriv Real.smoothTransition)) (q z)| * ‖Dq z‖
            ≤ L * (2 / ρ) := mul_le_mul (hL₃ (q z)) (hDq_norm z hz) (norm_nonneg _) (by positivity)
          _ = 2 * L / ρ := by ring
      · rw [hψ3_zero z (not_le.mp hz), zero_smul, norm_zero]; positivity
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hψ2_comp_fd z).hasFDerivWithinAt) (fun z _ ↦ hbd z)
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using hmv
  have hDq_lip : ∀ x y, ‖Dq x - Dq y‖ ≤ (2 / ρ ^ 2) * ‖x - y‖ := fun x y ↦ by
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hDq_fd z).hasFDerivWithinAt) (fun _ _ ↦ hD2q_norm)
      (Set.mem_univ y) (Set.mem_univ x)
  have hD2f_lip_aux : ∀ x y, ‖y - x₀‖ ≤ r + ρ →
      ‖D2f x - D2f y‖ ≤ (20 * L / ρ ^ 3) * ‖x - y‖ := fun x y hy ↦ by
    have hBy_norm : ‖B (Dq y) (Dq y)‖ ≤ 4 / ρ ^ 2 := by
      calc ‖B (Dq y) (Dq y)‖ ≤ ‖Dq y‖ * ‖Dq y‖ := hsmulRight_norm _ _
        _ ≤ (2 / ρ) * (2 / ρ) :=
            mul_le_mul (hDq_norm y hy) (hDq_norm y hy) (norm_nonneg _) (by positivity)
        _ = 4 / ρ ^ 2 := by ring
    by_cases hx : ‖x - x₀‖ ≤ r + ρ
    · have hBx_norm : ‖B (Dq x) (Dq x)‖ ≤ 4 / ρ ^ 2 := by
        calc ‖B (Dq x) (Dq x)‖ ≤ ‖Dq x‖ * ‖Dq x‖ := hsmulRight_norm _ _
          _ ≤ (2 / ρ) * (2 / ρ) :=
              mul_le_mul (hDq_norm x hx) (hDq_norm x hx) (norm_nonneg _) (by positivity)
          _ = 4 / ρ ^ 2 := by ring
      have hdecomp : D2f x - D2f y =
          (deriv (deriv Real.smoothTransition) (q x) -
            deriv (deriv Real.smoothTransition) (q y)) • B (Dq x) (Dq x) +
          deriv (deriv Real.smoothTransition) (q y) •
            (B (Dq x - Dq y) (Dq x) + B (Dq y) (Dq x - Dq y)) +
          (deriv Real.smoothTransition (q x) - deriv Real.smoothTransition (q y)) • D2q := by
        ext u v
        simp [D2f, B]
        ring
      rw [hdecomp]
      have ht1 : ‖(deriv (deriv Real.smoothTransition) (q x) -
            deriv (deriv Real.smoothTransition) (q y)) • B (Dq x) (Dq x)‖ ≤
          (8 * L / ρ ^ 3) * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |deriv (deriv Real.smoothTransition) (q x) -
                deriv (deriv Real.smoothTransition) (q y)| * ‖B (Dq x) (Dq x)‖
            ≤ ((2 * L / ρ) * ‖x - y‖) * (4 / ρ ^ 2) :=
              mul_le_mul (hψ2_lip x y) hBx_norm (norm_nonneg _) (by positivity)
          _ = (8 * L / ρ ^ 3) * ‖x - y‖ := by ring
      have ht2 : ‖deriv (deriv Real.smoothTransition) (q y) •
            (B (Dq x - Dq y) (Dq x) + B (Dq y) (Dq x - Dq y))‖ ≤
          (8 * L / ρ ^ 3) * ‖x - y‖ := by
        have hBdiff : ‖B (Dq x - Dq y) (Dq x) + B (Dq y) (Dq x - Dq y)‖ ≤
            (8 / ρ ^ 3) * ‖x - y‖ := by
          have ha : ‖B (Dq x - Dq y) (Dq x)‖ ≤ ((2 / ρ ^ 2) * ‖x - y‖) * (2 / ρ) :=
            (hsmulRight_norm _ _).trans
              (mul_le_mul (hDq_lip x y) (hDq_norm x hx) (norm_nonneg _) (by positivity))
          have hb : ‖B (Dq y) (Dq x - Dq y)‖ ≤ (2 / ρ) * ((2 / ρ ^ 2) * ‖x - y‖) :=
            (hsmulRight_norm _ _).trans
              (mul_le_mul (hDq_norm y hy) (hDq_lip x y) (norm_nonneg _) (by positivity))
          calc ‖B (Dq x - Dq y) (Dq x) + B (Dq y) (Dq x - Dq y)‖
              ≤ ‖B (Dq x - Dq y) (Dq x)‖ + ‖B (Dq y) (Dq x - Dq y)‖ := norm_add_le _ _
            _ ≤ ((2 / ρ ^ 2) * ‖x - y‖) * (2 / ρ) + (2 / ρ) * ((2 / ρ ^ 2) * ‖x - y‖) :=
                add_le_add ha hb
            _ = (8 / ρ ^ 3) * ‖x - y‖ := by ring
        rw [norm_smul, Real.norm_eq_abs]
        calc |deriv (deriv Real.smoothTransition) (q y)| *
              ‖B (Dq x - Dq y) (Dq x) + B (Dq y) (Dq x - Dq y)‖
            ≤ L * ((8 / ρ ^ 3) * ‖x - y‖) :=
              mul_le_mul (hL₂ (q y)) hBdiff (norm_nonneg _) (by positivity)
          _ = (8 * L / ρ ^ 3) * ‖x - y‖ := by ring
      have ht3 : ‖(deriv Real.smoothTransition (q x) -
            deriv Real.smoothTransition (q y)) • D2q‖ ≤ (4 * L / ρ ^ 3) * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |deriv Real.smoothTransition (q x) - deriv Real.smoothTransition (q y)| * ‖D2q‖
            ≤ ((2 * L / ρ) * ‖x - y‖) * (2 / ρ ^ 2) :=
              mul_le_mul (hψ1_lip x y) hD2q_norm (norm_nonneg _) (by positivity)
          _ = (4 * L / ρ ^ 3) * ‖x - y‖ := by ring
      calc ‖(deriv (deriv Real.smoothTransition) (q x) -
              deriv (deriv Real.smoothTransition) (q y)) • B (Dq x) (Dq x) +
            deriv (deriv Real.smoothTransition) (q y) •
              (B (Dq x - Dq y) (Dq x) + B (Dq y) (Dq x - Dq y)) +
            (deriv Real.smoothTransition (q x) - deriv Real.smoothTransition (q y)) • D2q‖
          ≤ ‖(deriv (deriv Real.smoothTransition) (q x) -
                deriv (deriv Real.smoothTransition) (q y)) • B (Dq x) (Dq x)‖ +
              ‖deriv (deriv Real.smoothTransition) (q y) •
                (B (Dq x - Dq y) (Dq x) + B (Dq y) (Dq x - Dq y))‖ +
              ‖(deriv Real.smoothTransition (q x) - deriv Real.smoothTransition (q y)) • D2q‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (8 * L / ρ ^ 3) * ‖x - y‖ + (8 * L / ρ ^ 3) * ‖x - y‖ + (4 * L / ρ ^ 3) * ‖x - y‖ :=
            add_le_add (add_le_add ht1 ht2) ht3
        _ = (20 * L / ρ ^ 3) * ‖x - y‖ := by ring
    · have hxgt := not_le.mp hx
      have hD2fx : D2f x = 0 := by simp [D2f, hψ1_zero x hxgt, hψ2_zero x hxgt]
      rw [hD2fx, zero_sub, norm_neg]
      have hdecomp : D2f y =
          (deriv (deriv Real.smoothTransition) (q y) -
            deriv (deriv Real.smoothTransition) (q x)) • B (Dq y) (Dq y) +
          (deriv Real.smoothTransition (q y) - deriv Real.smoothTransition (q x)) • D2q := by
        simp [D2f, hψ1_zero x hxgt, hψ2_zero x hxgt]
      rw [hdecomp]
      have ht1 : ‖(deriv (deriv Real.smoothTransition) (q y) -
            deriv (deriv Real.smoothTransition) (q x)) • B (Dq y) (Dq y)‖ ≤
          (8 * L / ρ ^ 3) * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        calc |deriv (deriv Real.smoothTransition) (q x) -
                deriv (deriv Real.smoothTransition) (q y)| * ‖B (Dq y) (Dq y)‖
            ≤ ((2 * L / ρ) * ‖x - y‖) * (4 / ρ ^ 2) :=
              mul_le_mul (hψ2_lip x y) hBy_norm (norm_nonneg _) (by positivity)
          _ = (8 * L / ρ ^ 3) * ‖x - y‖ := by ring
      have ht2 : ‖(deriv Real.smoothTransition (q y) -
            deriv Real.smoothTransition (q x)) • D2q‖ ≤ (4 * L / ρ ^ 3) * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        calc |deriv Real.smoothTransition (q x) - deriv Real.smoothTransition (q y)| * ‖D2q‖
            ≤ ((2 * L / ρ) * ‖x - y‖) * (2 / ρ ^ 2) :=
              mul_le_mul (hψ1_lip x y) hD2q_norm (norm_nonneg _) (by positivity)
          _ = (4 * L / ρ ^ 3) * ‖x - y‖ := by ring
      calc ‖(deriv (deriv Real.smoothTransition) (q y) -
              deriv (deriv Real.smoothTransition) (q x)) • B (Dq y) (Dq y) +
            (deriv Real.smoothTransition (q y) - deriv Real.smoothTransition (q x)) • D2q‖
          ≤ (8 * L / ρ ^ 3) * ‖x - y‖ + (4 * L / ρ ^ 3) * ‖x - y‖ :=
            (norm_add_le _ _).trans (add_le_add ht1 ht2)
        _ = (12 * L / ρ ^ 3) * ‖x - y‖ := by ring
        _ ≤ (20 * L / ρ ^ 3) * ‖x - y‖ := by gcongr; norm_num
  have hf_lip : ∀ x y, dist (f x) (f y) ≤ (2 * L / ρ) * dist x y := fun x y ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hf_fd z).hasFDerivWithinAt) (fun z _ ↦ hDf_bound z)
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [dist_eq_norm] using hmv
  have hDf_lip : ∀ x y, dist (Df x) (Df y) ≤ (6 * L / ρ ^ 2) * dist x y := fun x y ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hDf_fd z).hasFDerivWithinAt) (fun z _ ↦ hD2f_bound z)
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [dist_eq_norm] using hmv
  have hD2f_lip : ∀ x y, dist (D2f x) (D2f y) ≤ (20 * L / ρ ^ 3) * dist x y := fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hy : ‖y - x₀‖ ≤ r + ρ
    · exact hD2f_lip_aux x y hy
    · by_cases hx : ‖x - x₀‖ ≤ r + ρ
      · rw [norm_sub_rev (D2f x), norm_sub_rev x]; exact hD2f_lip_aux y x hx
      · rw [show D2f x = 0 by simp [D2f, hψ1_zero x (not_le.mp hx), hψ2_zero x (not_le.mp hx)],
          show D2f y = 0 by simp [D2f, hψ1_zero y (not_le.mp hy), hψ2_zero y (not_le.mp hy)],
          sub_self, norm_zero]
        positivity
  refine ⟨f, Df, D2f, fun y ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun y hy ↦ ?_, fun y hy ↦ ?_, hf_fd, hDf_fd, hf_bound, hDf_bound, hD2f_bound,
    hf_lip, hDf_lip, hD2f_lip⟩
  · apply Real.smoothTransition.one_of_one_le
    dsimp [q]
    rw [one_le_div hD_pos]
    have hnorm : ‖y - x₀‖ ≤ r := by simpa [dist_eq_norm] using hy
    have hsq : ‖y - x₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (y - x₀), hr]
    dsimp [D]; linarith
  · apply Real.smoothTransition.zero_of_nonpos
    dsimp [q]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hD_pos.le
    have hnorm : r + ρ ≤ ‖y - x₀‖ := by simpa [dist_eq_norm] using hy
    nlinarith [hr, hρ]

private lemma radialSpatialCutoff_mk {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {f : E d → ℝ} {Df : E d → E d →L[ℝ] ℝ} {D2f : E d → E d →L[ℝ] E d →L[ℝ] ℝ}
    {M0 M1 M2 : ℝ} {K0 K1 K2 : ℝ≥0}
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hf_fd : ∀ y, HasFDerivAt f (Df y) y)
    (hDf_fd : ∀ y, HasFDerivAt Df (D2f y) y)
    (hD2f_cont : Continuous D2f)
    (hf_bound : ∀ y, ‖f y‖ ≤ M0) (hDf_bound : ∀ y, ‖Df y‖ ≤ M1) (hD2f_bound : ∀ y, ‖D2f y‖ ≤ M2)
    (hf_H : HolderWith K0 halfNN fun p : slab (E := E d) 0 τ ↦
      f (p : ParabolicSpaceTime (E d)).space)
    (hDf_H : HolderWith K1 halfNN fun p : slab (E := E d) 0 τ ↦
      Df (p : ParabolicSpaceTime (E d)).space)
    (hD2f_H : HolderWith K2 halfNN fun p : slab (E := E d) 0 τ ↦
      D2f (p : ParabolicSpaceTime (E d)).space) :
    ∃ χ : ParabolicC2HolderSpace halfNN (E d) ℝ hτ,
      (∀ p : slab (E := E d) 0 τ, χ p = f (p : ParabolicSpaceTime (E d)).space) ∧
      timeDerivL χ = 0 ∧
      ‖valueL χ‖ ≤ M0 ∧
      (nnHolderNorm halfNN (valueL χ : slab (E := E d) 0 τ → ℝ) : ℝ) ≤ (K0 : ℝ) ∧
      ‖spatialFDerivL χ‖ ≤ M1 ∧
      (nnHolderNorm halfNN (spatialFDerivL χ :
        slab (E := E d) 0 τ → E d →L[ℝ] ℝ) : ℝ) ≤ (K1 : ℝ) ∧
      ‖(spatialSecondFDerivL χ).toBoundedContinuousFunction‖ ≤ M2 ∧
      (nnHolderNorm halfNN ((spatialSecondFDerivL χ).toBoundedContinuousFunction :
        slab (E := E d) 0 τ → E d →L[ℝ] E d →L[ℝ] ℝ) : ℝ) ≤ (K2 : ℝ) := by
  have hcont_sp : Continuous (fun p : slab (E := E d) 0 τ ↦
      (p : ParabolicSpaceTime (E d)).space) := continuous_space.comp continuous_subtype_val
  let uBCF : slab (E := E d) 0 τ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _
      ((continuous_iff_continuousAt.mpr fun y ↦ (hf_fd y).continuousAt).comp hcont_sp) M0
      fun p ↦ hf_bound _
  let DuBCF : slab (E := E d) 0 τ →ᵇ (E d →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _
      ((continuous_iff_continuousAt.mpr fun y ↦ (hDf_fd y).continuousAt).comp hcont_sp) M1
      fun p ↦ hDf_bound _
  let D2uBCF : slab (E := E d) 0 τ →ᵇ (E d →L[ℝ] E d →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _
      (hD2f_cont.comp hcont_sp) M2 fun p ↦ hD2f_bound _
  have hD2f_H_bcf :
      HolderWith K2 halfNN (D2uBCF : slab (E := E d) 0 τ → E d →L[ℝ] E d →L[ℝ] ℝ) := by
    simpa [D2uBCF, Function.comp_def] using hD2f_H
  let D2uH : HolderSpace halfNN (slab (E := E d) 0 τ) (E d →L[ℝ] E d →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction D2uBCF hD2f_H_bcf.memHolder
  have hD2_bcf : D2uH.toBoundedContinuousFunction = D2uBCF :=
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction D2uBCF hD2f_H_bcf.memHolder
  have hx : ∀ (t : Set.Icc (0 : ℝ) τ) (x : E d),
      HasFDerivAt (fun y ↦ uBCF (slabMk y t)) (DuBCF (slabMk x t)) x := fun t x ↦ by
    have heq : (fun y ↦ uBCF (slabMk y t)) = f := funext fun y ↦ by simp [uBCF]
    rw [heq]
    have hD : DuBCF (slabMk x t) = Df x := by simp [DuBCF]
    rw [hD]
    exact hf_fd x
  have hxx : ∀ (t : Set.Icc (0 : ℝ) τ) (x : E d),
      HasFDerivAt (fun y ↦ DuBCF (slabMk y t)) (D2uH (slabMk x t)) x := fun t x ↦ by
    have heq : (fun y ↦ DuBCF (slabMk y t)) = Df := funext fun y ↦ by simp [DuBCF]
    rw [heq]
    have hD2 : D2uH (slabMk x t) = D2f x := by
      rw [show D2uH (slabMk x t) = D2uBCF (slabMk x t) from
        HolderSpace.ofBoundedContinuousFunction_apply _ _ _]
      simp [D2uBCF]
    rw [hD2]
    exact hDf_fd x
  have ht : ∀ (x : E d) (t : Set.Icc (0 : ℝ) τ),
      HasDerivWithinAt (timeExtension hτ.le uBCF x) ((0 : HolderSpace halfNN _ ℝ) (slabMk x t))
        (Set.Icc 0 τ) (t : ℝ) := fun x t ↦ by
    have hconst : HasDerivWithinAt (fun _ : ℝ ↦ f x) 0 (Set.Icc 0 τ) (t : ℝ) :=
      hasDerivWithinAt_const _ _ _
    refine hconst.congr_of_mem (fun s hs ↦ ?_) t.2
    simp [uBCF, timeExtension_def, projIcc_of_mem hτ.le hs]
  refine ⟨mk uBCF DuBCF D2uH 0 hx hxx ht, fun p ↦ ?_, timeDerivL_mk .., ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change valueL (mk uBCF DuBCF D2uH 0 hx hxx ht) p = _
    rw [valueL_mk]; rfl
  · rw [valueL_mk]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM0 _
  · rw [valueL_mk]
    exact_mod_cast hf_H.nnholderNorm_le
  · rw [spatialFDerivL_mk]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM1 _
  · rw [spatialFDerivL_mk]
    exact_mod_cast hDf_H.nnholderNorm_le
  · rw [spatialSecondFDerivL_mk, hD2_bcf]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM2 _
  · rw [spatialSecondFDerivL_mk, hD2_bcf]
    exact_mod_cast hD2f_H_bcf.nnholderNorm_le

/-- **Scale-invariant radial spatial cutoffs.** There is a universal constant `C ≥ 1` (independent
of `d, x₀, r, ρ, τ`) such that for every `d : ℕ`, `τ > 0`, `x₀ : ℝ^d`, `r ≥ 0`, and `ρ > 0`,
there exists a time-independent cutoff `χ : ParabolicC2HolderSpace halfNN (E d) ℝ hτ` with
`0 ≤ χ ≤ 1`, `χ = 1` on `closedBall x₀ r`, `χ = 0` outside `ball x₀ (r + ρ)`, `timeDerivL χ = 0`,
and exact `ρ`-scaled bounds on all derivatives and Hölder seminorms up to order `2 + 1/2`. -/
theorem exists_radialSpatialCutoff :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (x₀ : EuclideanSpace ℝ (Fin d)) {r ρ : ℝ},
      0 ≤ r → 0 < ρ →
      ∃ χ : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ,
        (∀ p, χ p ∈ Set.Icc 0 1) ∧
        (∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ,
          dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r → χ p = 1) ∧
        (∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ,
          r + ρ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ →
          χ p = 0) ∧
        timeDerivL χ = 0 ∧
        ‖valueL χ‖ ≤ 1 ∧
        (nnHolderNorm halfNN
          (valueL χ : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ → ℝ) : ℝ) ≤
          C * ρ ^ (-(1 / 2 : ℝ)) ∧
        ‖spatialFDerivL χ‖ ≤ C * ρ⁻¹ ∧
        (nnHolderNorm halfNN (spatialFDerivL χ :
          slab (E := EuclideanSpace ℝ (Fin d)) 0 τ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ℝ) ≤
          C * ρ ^ (-(3 / 2 : ℝ)) ∧
        ‖(spatialSecondFDerivL χ).toBoundedContinuousFunction‖ ≤ C * ρ ^ (-2 : ℤ) ∧
        (nnHolderNorm halfNN
          ((spatialSecondFDerivL χ).toBoundedContinuousFunction :
            slab (E := EuclideanSpace ℝ (Fin d)) 0 τ →
              EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ℝ) ≤
          C * ρ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨L, hL1, hL₁, hL₂, hL₃⟩ := exists_smoothTransition_deriv_bounds
  refine ⟨40 * L, by linarith, fun d τ hτ x₀ r ρ hr hρ ↦ ?_⟩
  obtain ⟨f, Df, D2f, hf_Icc, hf_one, hf_zero, hf_fd, hDf_fd, hf_bound, hDf_bound, hD2f_bound,
    hf_lip, hDf_lip, hD2f_lip⟩ := radialSpatialCutoff_fields x₀ hr hρ hL1 hL₁ hL₂ hL₃
  have hD2f_cont : Continuous D2f :=
    (LipschitzWith.of_dist_le_mul (K := ⟨20 * L / ρ ^ 3, by positivity⟩) hD2f_lip).continuous
  have hf_H := holderWith_spatial_of_lipschitz (τ := τ) zero_le_one (by positivity : 0 ≤ 2 * L)
    hρ hf_bound hf_lip
  have hDf_H := holderWith_spatial_of_lipschitz (τ := τ) (by positivity : 0 ≤ 2 * L / ρ)
    (by positivity : 0 ≤ 6 * L / ρ) hρ hDf_bound (fun x y ↦ by
      have h := hDf_lip x y
      rwa [show 6 * L / ρ ^ 2 = (6 * L / ρ) / ρ by ring] at h)
  have hD2f_H := holderWith_spatial_of_lipschitz (τ := τ) (by positivity : 0 ≤ 6 * L / ρ ^ 2)
    (by positivity : 0 ≤ 20 * L / ρ ^ 2) hρ hD2f_bound (fun x y ↦ by
      have h := hD2f_lip x y
      rwa [show 20 * L / ρ ^ 3 = (20 * L / ρ ^ 2) / ρ by ring] at h)
  obtain ⟨χ, hχ_apply, hχ_t, hχ_v, hχ_vh, hχ_d, hχ_dh, hχ_d2, hχ_d2h⟩ :=
    radialSpatialCutoff_mk hτ zero_le_one (by positivity) (by positivity) hf_fd hDf_fd hD2f_cont
      hf_bound hDf_bound hD2f_bound hf_H hDf_H hD2f_H
  refine ⟨χ, fun p ↦ hχ_apply p ▸ hf_Icc _, fun p hp ↦ (hχ_apply p).trans (hf_one _ hp),
    fun p hp ↦ (hχ_apply p).trans (hf_zero _ hp), hχ_t, hχ_v, ?_, ?_, ?_, ?_, ?_⟩
  · refine hχ_vh.trans ?_
    change (2 * L + 2 * 1) * ρ ^ (-(1 / 2 : ℝ)) ≤ 40 * L * ρ ^ (-(1 / 2 : ℝ))
    gcongr; linarith only [hL1]
  · exact hχ_d.trans (by rw [div_eq_mul_inv]; gcongr; linarith only [hL1])
  · have hpow : ρ⁻¹ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one ρ, ← Real.rpow_add hρ]; norm_num
    refine hχ_dh.trans ?_
    change (6 * L / ρ + 2 * (2 * L / ρ)) * ρ ^ (-(1 / 2 : ℝ)) ≤ 40 * L * ρ ^ (-(3 / 2 : ℝ))
    calc (6 * L / ρ + 2 * (2 * L / ρ)) * ρ ^ (-(1 / 2 : ℝ))
        = 10 * L * (ρ⁻¹ * ρ ^ (-(1 / 2 : ℝ))) := by ring
      _ = 10 * L * ρ ^ (-(3 / 2 : ℝ)) := by rw [hpow]
      _ ≤ 40 * L * ρ ^ (-(3 / 2 : ℝ)) := by gcongr; linarith only [hL1]
  · refine hχ_d2.trans ?_
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, div_eq_mul_inv]
    gcongr; linarith only [hL1]
  · have hpow : (ρ ^ 2)⁻¹ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]; norm_num
    refine hχ_d2h.trans ?_
    change (20 * L / ρ ^ 2 + 2 * (6 * L / ρ ^ 2)) * ρ ^ (-(1 / 2 : ℝ)) ≤
      40 * L * ρ ^ (-(5 / 2 : ℝ))
    calc (20 * L / ρ ^ 2 + 2 * (6 * L / ρ ^ 2)) * ρ ^ (-(1 / 2 : ℝ))
        = 32 * L * ((ρ ^ 2)⁻¹ * ρ ^ (-(1 / 2 : ℝ))) := by ring
      _ = 32 * L * ρ ^ (-(5 / 2 : ℝ)) := by rw [hpow]
      _ ≤ 40 * L * ρ ^ (-(5 / 2 : ℝ)) := by gcongr; linarith only [hL1]


/-! ### 2. Local Wrapping of Classical Smooth Functions -/

/-- Any `C¹` map on `ℝ^d × [0, τ + 1)` vanishing outside a spatial ball defines an element of
`HolderSpace halfNN` on the closed parabolic slab `ℝ^d × [0, τ]`. -/
private lemma exists_holderSpace_of_contDiffOn_compact_support
    {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {τ : ℝ} (_hτ : 0 < τ) (x₀ : E d) {R : ℝ} (_hR : 0 ≤ R)
    {G : E d × ℝ → Y}
    (hG : ContDiffOn ℝ 1 G (Set.univ ×ˢ Set.Ico 0 (τ + 1)))
    (hsupp : ∀ p ∈ (Set.univ : Set (E d)) ×ˢ Set.Ico (0 : ℝ) (τ + 1),
      R < ‖p.1 - x₀‖ → G p = 0) :
    ∃ H : HolderSpace halfNN (slab (E := E d) 0 τ) Y,
      ∀ p : slab (E := E d) 0 τ,
        H p = G ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time) := by
  set S : Set (E d × ℝ) := Set.univ ×ˢ Set.Ico 0 (τ + 1)
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico (0 : ℝ) (τ + 1))
  set K : Set (E d × ℝ) := closedBall x₀ (R + 1) ×ˢ Set.Icc 0 τ
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ (R + 1)).prod isCompact_Icc
  have hK_sub : K ⊆ S := Set.prod_mono (Set.subset_univ _) fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hG_contK : ContinuousOn G K := hG.continuousOn.mono hK_sub
  have hDF_contS : ContinuousOn (fderivWithin ℝ G S) S :=
    hG.continuousOn_fderivWithin hS_ud le_rfl
  have hDF_contK : ContinuousOn (fderivWithin ℝ G S) K := hDF_contS.mono hK_sub
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG_contK
  obtain ⟨L, hL⟩ := hK_comp.exists_bound_of_continuousOn hDF_contK
  set M' : ℝ := max M 0
  set L' : ℝ := max L 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hL'_nn : 0 ≤ L' := le_max_right _ _
  have hG_bd : ∀ p ∈ (Set.univ : Set (E d)) ×ˢ Set.Icc (0 : ℝ) τ, ‖G p‖ ≤ M' := by
    intro p hp
    by_cases hpK : p ∈ K
    · exact (hM p hpK).trans (le_max_left _ _)
    · have hgt : R + 1 < ‖p.1 - x₀‖ := by
        by_contra hle
        exact hpK ⟨by simpa [mem_closedBall, dist_eq_norm] using not_lt.mp hle, hp.2⟩
      have hpS : p ∈ S := ⟨Set.mem_univ _, hp.2.1, by linarith [hp.2.2]⟩
      rw [hsupp p hpS (by linarith), norm_zero]; exact hM'_nn
  have hDF_bd : ∀ p ∈ (Set.univ : Set (E d)) ×ˢ Set.Icc (0 : ℝ) τ,
      ‖fderivWithin ℝ G S p‖ ≤ L' := by
    intro p hp
    by_cases hpK : p ∈ K
    · exact (hL p hpK).trans (le_max_left _ _)
    · have hgt : R + 1 < ‖p.1 - x₀‖ := by
        by_contra hle
        exact hpK ⟨by simpa [mem_closedBall, dist_eq_norm] using not_lt.mp hle, hp.2⟩
      have hpS : p ∈ S := ⟨Set.mem_univ _, hp.2.1, by linarith [hp.2.2]⟩
      have hev : G =ᶠ[𝓝[S] p] fun _ ↦ (0 : Y) := by
        have hopen : IsOpen {q : E d × ℝ | R < ‖q.1 - x₀‖} :=
          isOpen_lt continuous_const ((continuous_fst.sub continuous_const).norm)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show R < ‖p.1 - x₀‖ by linarith)),
          self_mem_nhdsWithin] with q hq hqS
        exact hsupp q hqS hq
      have hfd0 : HasFDerivWithinAt G (0 : E d × ℝ →L[ℝ] Y) S p :=
        (hasFDerivWithinAt_const (0 : Y) p S).congr_of_eventuallyEq hev (hsupp p hpS (by linarith))
      rw [hfd0.fderivWithin (hS_ud p hpS), norm_zero]
      exact hL'_nn
  have hLip : ∀ p q : slab (E := E d) 0 τ,
      ‖G ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time) -
        G ((q : ParabolicSpaceTime (E d)).space, (q : ParabolicSpaceTime (E d)).time)‖ ≤
        L' * (dist (p : ParabolicSpaceTime (E d)).space (q : ParabolicSpaceTime (E d)).space +
          |(p : ParabolicSpaceTime (E d)).time - (q : ParabolicSpaceTime (E d)).time|) := by
    intro p q
    set p' : E d × ℝ := ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time)
    set q' : E d × ℝ := ((q : ParabolicSpaceTime (E d)).space, (q : ParabolicSpaceTime (E d)).time)
    have hsub : (Set.univ : Set (E d)) ×ˢ Set.Icc (0 : ℝ) τ ⊆ S :=
      Set.prod_mono (Set.subset_univ _) fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩
    have hmv :=
      (convex_univ.prod (convex_Icc (0 : ℝ) τ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := G) (f' := fderivWithin ℝ G S)
      (fun r hr ↦ ((hG.differentiableOn one_ne_zero r (hsub hr)).hasFDerivWithinAt).mono hsub)
      hDF_bd (x := q') (y := p') ⟨Set.mem_univ _, mem_slab.mp q.2⟩
      ⟨Set.mem_univ _, mem_slab.mp p.2⟩
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hL'_nn)
    rw [Prod.norm_def]
    exact max_le
      (by simp only [Prod.fst_sub, p', q', dist_eq_norm]; linarith [abs_nonneg (p'.2 - q'.2)])
      (by
        simp only [Prod.snd_sub, p', q', Real.norm_eq_abs]
        linarith [dist_nonneg (x := p'.1) (y := q'.1)])
  have hH_val : HolderWith ⟨2 * L' + 2 * M', by positivity⟩ halfNN
      (fun p : slab (E := E d) 0 τ ↦
        G ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time)) := by
    refine holderWith_of_dist_le_aux fun p q ↦ ?_
    rw [halfNN_coe, dist_eq_norm]
    by_cases hpq : dist p q ≤ 1
    · have hsp : dist (p : ParabolicSpaceTime (E d)).space (q : ParabolicSpaceTime (E d)).space ≤
          dist p q := by
        simpa [Subtype.dist_eq] using
          dist_space_le (p : ParabolicSpaceTime (E d)) (q : ParabolicSpaceTime (E d))
      have htm : |(p : ParabolicSpaceTime (E d)).time - (q : ParabolicSpaceTime (E d)).time| ≤
          (dist p q) ^ 2 := by
        have hs := sqrt_abs_time_sub_le_dist (p : ParabolicSpaceTime (E d))
          (q : ParabolicSpaceTime (E d))
        rw [← Subtype.dist_eq] at hs
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hs
        rwa [Real.mul_self_sqrt (abs_nonneg _), ← sq] at hsq
      have h1 : dist p q ≤ (dist p q) ^ (1 / 2 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hpq (by norm_num)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simpa using this
      have h2 : (dist p q) ^ 2 ≤ (dist p q) ^ (1 / 2 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hpq (by norm_num)
          (by norm_num : (1 / 2 : ℝ) ≤ 2)
        simpa using this
      have hsum : dist (p : ParabolicSpaceTime (E d)).space (q : ParabolicSpaceTime (E d)).space +
          |(p : ParabolicSpaceTime (E d)).time - (q : ParabolicSpaceTime (E d)).time| ≤
          2 * (dist p q) ^ (1 / 2 : ℝ) := by linarith
      calc ‖G ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time) -
              G ((q : ParabolicSpaceTime (E d)).space, (q : ParabolicSpaceTime (E d)).time)‖
          ≤ L' * (2 * (dist p q) ^ (1 / 2 : ℝ)) :=
            (hLip p q).trans (mul_le_mul_of_nonneg_left hsum hL'_nn)
        _ = (2 * L') * (dist p q) ^ (1 / 2 : ℝ) := by ring
        _ ≤ (2 * L' + 2 * M') * (dist p q) ^ (1 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
    · have hgt : 1 < dist p q := not_le.mp hpq
      have h1le : (1 : ℝ) ≤ (dist p q) ^ (1 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow zero_le_one hgt.le (by positivity : (0 : ℝ) ≤ 1 / 2)
      have htri : ‖G ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time) -
            G ((q : ParabolicSpaceTime (E d)).space, (q : ParabolicSpaceTime (E d)).time)‖ ≤
          2 * M' := by
        have hp := hG_bd ((p : ParabolicSpaceTime (E d)).space,
          (p : ParabolicSpaceTime (E d)).time) ⟨Set.mem_univ _, mem_slab.mp p.2⟩
        have hq := hG_bd ((q : ParabolicSpaceTime (E d)).space,
          (q : ParabolicSpaceTime (E d)).time) ⟨Set.mem_univ _, mem_slab.mp q.2⟩
        linarith [norm_sub_le
          (G ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time))
          (G ((q : ParabolicSpaceTime (E d)).space, (q : ParabolicSpaceTime (E d)).time))]
      calc ‖G ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time) -
              G ((q : ParabolicSpaceTime (E d)).space, (q : ParabolicSpaceTime (E d)).time)‖
          ≤ (2 * M') * 1 := by linarith
        _ ≤ (2 * M') * (dist p q) ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ (2 * L' + 2 * M') * (dist p q) ^ (1 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
  have hcont : Continuous (fun p : slab (E := E d) 0 τ ↦
      G ((p : ParabolicSpaceTime (E d)).space, (p : ParabolicSpaceTime (E d)).time)) :=
    hH_val.continuous halfNN_pos
  let bcf : slab (E := E d) 0 τ →ᵇ Y :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hcont M' fun p ↦
      hG_bd _ ⟨Set.mem_univ _, mem_slab.mp p.2⟩
  refine ⟨HolderSpace.ofBoundedContinuousFunction bcf hH_val.memHolder, fun p ↦ ?_⟩
  exact HolderSpace.ofBoundedContinuousFunction_apply _ _ p

/-- Local spatial cutoff of a smooth classical spacetime function `v - ε` into
`ParabolicC2HolderSpace halfNN` on the closed slab `ℝ^d × [0, τ]`. -/
theorem exists_parabolic_cutoff_of_classical {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hcd : ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 (τ + 1)))
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) :
    ∃ g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ,
      (∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ,
        dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r →
          g p = v (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time - ε) ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ,
        r + ρ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → g p = 0) ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ,
        ∃ c ∈ Set.Icc (0 : ℝ) 1,
          g p = c * (v (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time - ε)) := by
  set D : ℝ := (r + ρ) ^ 2 - r ^ 2
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  let β : E d → ℝ := fun y ↦ Real.smoothTransition (((r + ρ) ^ 2 - ‖y - x₀‖ ^ 2) / D)
  have hβ_cd : ContDiff ℝ ∞ β := by
    have hq : ContDiff ℝ ∞ (fun y : E d ↦ ((r + ρ) ^ 2 - ‖y - x₀‖ ^ 2) / D) :=
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const D
    exact Real.smoothTransition.contDiff.comp hq
  set S : Set (E d × ℝ) := Set.univ ×ˢ Set.Ico 0 (τ + 1)
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico (0 : ℝ) (τ + 1))
  let F : E d × ℝ → ℝ := fun p ↦ β p.1 * (v p.1 p.2 - ε)
  have hF_cd : ContDiffOn ℝ ∞ F S :=
    (hβ_cd.comp contDiff_fst).contDiffOn.mul (hcd.sub contDiffOn_const)
  have hβ_zero : ∀ y : E d, r + ρ ≤ ‖y - x₀‖ → β y = 0 := fun y hy ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD_pos.le
  have hF_supp : ∀ p ∈ S, r + ρ < ‖p.1 - x₀‖ → F p = 0 := fun p _ hp ↦ by
    simp [F, hβ_zero p.1 hp.le]
  let inlL : E d →L[ℝ] E d × ℝ := ContinuousLinearMap.inl ℝ (E d) ℝ
  let Fx : E d × ℝ → E d →L[ℝ] ℝ := fun p ↦ (fderivWithin ℝ F S p).comp inlL
  let Fxx : E d × ℝ → E d →L[ℝ] E d →L[ℝ] ℝ := fun p ↦ (fderivWithin ℝ Fx S p).comp inlL
  let Ft : E d × ℝ → ℝ := fun p ↦ fderivWithin ℝ F S p (0, 1)
  have hF_cd3 : ContDiffOn ℝ 3 F S := hF_cd.of_le (by decide)
  have hF_df_cd2 : ContDiffOn ℝ 2 (fderivWithin ℝ F S) S :=
    hF_cd3.fderivWithin hS_ud (by decide)
  have hFx_cd2 : ContDiffOn ℝ 2 Fx S :=
    ((ContinuousLinearMap.compL ℝ (E d) (E d × ℝ) ℝ).flip inlL).contDiff.comp_contDiffOn hF_df_cd2
  have hFx_df_cd1 : ContDiffOn ℝ 1 (fderivWithin ℝ Fx S) S :=
    hFx_cd2.fderivWithin hS_ud (by decide)
  have hFxx_cd1 : ContDiffOn ℝ 1 Fxx S :=
    ((ContinuousLinearMap.compL ℝ (E d) (E d × ℝ) (E d →L[ℝ] ℝ)).flip inlL).contDiff.comp_contDiffOn
      hFx_df_cd1
  have hFt_cd1 : ContDiffOn ℝ 1 Ft S :=
    (hF_df_cd2.of_le (by decide)).clm_apply contDiffOn_const
  have hopen_out : IsOpen {q : E d × ℝ | r + ρ < ‖q.1 - x₀‖} :=
    isOpen_lt continuous_const ((continuous_fst.sub continuous_const).norm)
  have hFx_supp : ∀ p ∈ S, r + ρ < ‖p.1 - x₀‖ → Fx p = 0 := fun p hpS hp ↦ by
    have hev : F =ᶠ[𝓝[S] p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (hopen_out.mem_nhds hp), self_mem_nhdsWithin] with q hq hqS
      exact hF_supp q hqS hq
    have hfd0 : HasFDerivWithinAt F (0 : E d × ℝ →L[ℝ] ℝ) S p :=
      (hasFDerivWithinAt_const (0 : ℝ) p S).congr_of_eventuallyEq hev (hF_supp p hpS hp)
    simp [Fx, hfd0.fderivWithin (hS_ud p hpS)]
  have hFxx_supp : ∀ p ∈ S, r + ρ < ‖p.1 - x₀‖ → Fxx p = 0 := fun p hpS hp ↦ by
    have hev : Fx =ᶠ[𝓝[S] p] fun _ ↦ (0 : E d →L[ℝ] ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (hopen_out.mem_nhds hp), self_mem_nhdsWithin] with q hq hqS
      exact hFx_supp q hqS hq
    have hfd0 : HasFDerivWithinAt Fx (0 : E d × ℝ →L[ℝ] E d →L[ℝ] ℝ) S p :=
      (hasFDerivWithinAt_const (0 : E d →L[ℝ] ℝ) p S).congr_of_eventuallyEq hev (hFx_supp p hpS hp)
    simp [Fxx, hfd0.fderivWithin (hS_ud p hpS)]
  have hFt_supp : ∀ p ∈ S, r + ρ < ‖p.1 - x₀‖ → Ft p = 0 := fun p hpS hp ↦ by
    have hev : F =ᶠ[𝓝[S] p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (hopen_out.mem_nhds hp), self_mem_nhdsWithin] with q hq hqS
      exact hF_supp q hqS hq
    have hfd0 : HasFDerivWithinAt F (0 : E d × ℝ →L[ℝ] ℝ) S p :=
      (hasFDerivWithinAt_const (0 : ℝ) p S).congr_of_eventuallyEq hev (hF_supp p hpS hp)
    simp [Ft, hfd0.fderivWithin (hS_ud p hpS)]
  obtain ⟨uH, huH⟩ := exists_holderSpace_of_contDiffOn_compact_support hτ x₀ (by linarith)
    (hF_cd3.of_le (by decide)) hF_supp
  obtain ⟨uxH, huxH⟩ := exists_holderSpace_of_contDiffOn_compact_support hτ x₀ (by linarith)
    (hFx_cd2.of_le (by decide)) hFx_supp
  obtain ⟨uxxH, huxxH⟩ := exists_holderSpace_of_contDiffOn_compact_support hτ x₀ (by linarith)
    hFxx_cd1 hFxx_supp
  obtain ⟨utH, hutH⟩ := exists_holderSpace_of_contDiffOn_compact_support hτ x₀ (by linarith)
    hFt_cd1 hFt_supp
  have hx : ∀ (t : Set.Icc (0 : ℝ) τ) (x : E d),
      HasFDerivAt (fun y ↦ uH.toBoundedContinuousFunction (slabMk y t))
        (uxH.toBoundedContinuousFunction (slabMk x t)) x := fun t x ↦ by
    have hmem : (x, (t : ℝ)) ∈ S := ⟨Set.mem_univ _, t.2.1, by linarith [t.2.2]⟩
    have hF_fd : HasFDerivWithinAt F (fderivWithin ℝ F S (x, (t : ℝ))) S (x, (t : ℝ)) :=
      (hF_cd3.differentiableOn (by decide) (x, (t : ℝ)) hmem).hasFDerivWithinAt
    have hslice : HasFDerivWithinAt (fun y : E d ↦ (y, (t : ℝ))) inlL Set.univ x :=
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (t : ℝ) x)).hasFDerivWithinAt
    have hmaps : Set.MapsTo (fun y : E d ↦ (y, (t : ℝ))) Set.univ S := fun y _ ↦
      ⟨Set.mem_univ y, t.2.1, by linarith [t.2.2]⟩
    have hcomp := (hF_fd.comp x hslice hmaps).hasFDerivAt Filter.univ_mem
    have heq_fn : (fun y ↦ uH.toBoundedContinuousFunction (slabMk y t)) =
        fun y ↦ F (y, (t : ℝ)) := funext fun y ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply, huH, space_slabMk, time_slabMk]
    have hux_eq : uxH.toBoundedContinuousFunction (slabMk x t) = Fx (x, (t : ℝ)) := by
      rw [HolderSpace.toBoundedContinuousFunction_apply, huxH, space_slabMk, time_slabMk]
    rw [heq_fn, hux_eq]
    exact hcomp
  have hxx : ∀ (t : Set.Icc (0 : ℝ) τ) (x : E d),
      HasFDerivAt (fun y ↦ uxH.toBoundedContinuousFunction (slabMk y t))
        (uxxH (slabMk x t)) x := fun t x ↦ by
    have hmem : (x, (t : ℝ)) ∈ S := ⟨Set.mem_univ _, t.2.1, by linarith [t.2.2]⟩
    have hFx_fd : HasFDerivWithinAt Fx (fderivWithin ℝ Fx S (x, (t : ℝ))) S (x, (t : ℝ)) :=
      (hFx_cd2.differentiableOn (by decide) (x, (t : ℝ)) hmem).hasFDerivWithinAt
    have hslice : HasFDerivWithinAt (fun y : E d ↦ (y, (t : ℝ))) inlL Set.univ x :=
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (t : ℝ) x)).hasFDerivWithinAt
    have hmaps : Set.MapsTo (fun y : E d ↦ (y, (t : ℝ))) Set.univ S := fun y _ ↦
      ⟨Set.mem_univ y, t.2.1, by linarith [t.2.2]⟩
    have hcomp := (hFx_fd.comp x hslice hmaps).hasFDerivAt Filter.univ_mem
    have heq_fn : (fun y ↦ uxH.toBoundedContinuousFunction (slabMk y t)) =
        fun y ↦ Fx (y, (t : ℝ)) := funext fun y ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply, huxH, space_slabMk, time_slabMk]
    have huxx_eq : uxxH (slabMk x t) = Fxx (x, (t : ℝ)) := by
      rw [huxxH, space_slabMk, time_slabMk]
    rw [heq_fn, huxx_eq]
    exact hcomp
  have ht : ∀ (x : E d) (t : Set.Icc (0 : ℝ) τ),
      HasDerivWithinAt (timeExtension hτ.le uH.toBoundedContinuousFunction x)
        (utH (slabMk x t)) (Set.Icc 0 τ) t := fun x t ↦ by
    have hmem : (x, (t : ℝ)) ∈ S := ⟨Set.mem_univ _, t.2.1, by linarith [t.2.2]⟩
    have hF_fd : HasFDerivWithinAt F (fderivWithin ℝ F S (x, (t : ℝ))) S (x, (t : ℝ)) :=
      (hF_cd3.differentiableOn (by decide) (x, (t : ℝ)) hmem).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) ((0 : E d), (1 : ℝ)) (Set.Icc 0 τ) t :=
      (hasDerivWithinAt_const (t : ℝ) (Set.Icc 0 τ) x).prodMk
        (hasDerivWithinAt_id (t : ℝ) (Set.Icc 0 τ))
    have hmaps : Set.MapsTo (fun s : ℝ ↦ (x, s)) (Set.Icc 0 τ) S := fun s hs ↦
      ⟨Set.mem_univ x, hs.1, by linarith [hs.2]⟩
    have hcomp : HasDerivWithinAt (fun s : ℝ ↦ F (x, s)) (Ft (x, (t : ℝ))) (Set.Icc 0 τ) t :=
      hF_fd.comp_hasDerivWithinAt (t : ℝ) hline hmaps
    have hut_eq : utH (slabMk x t) = Ft (x, (t : ℝ)) := by
      rw [hutH, space_slabMk, time_slabMk]
    rw [hut_eq]
    exact hcomp.congr_of_mem (fun s hs ↦ by
      simp only [timeExtension_def, projIcc_of_mem hτ.le hs,
        HolderSpace.toBoundedContinuousFunction_apply]
      rw [huH, space_slabMk, time_slabMk]) t.2
  let g : ParabolicC2HolderSpace halfNN (E d) ℝ hτ :=
    mk uH.toBoundedContinuousFunction uxH.toBoundedContinuousFunction uxxH utH hx hxx ht
  have hg_apply : ∀ p : slab (E := E d) 0 τ,
      g p = β (p : ParabolicSpaceTime (E d)).space *
        (v (p : ParabolicSpaceTime (E d)).space
          (p : ParabolicSpaceTime (E d)).time - ε) := fun p ↦ by
    change valueL g p = _
    rw [valueL_mk, HolderSpace.toBoundedContinuousFunction_apply]
    exact huH p
  refine ⟨g, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p ↦ ?_⟩
  · rw [hg_apply]
    have hβ1 : β (p : ParabolicSpaceTime (E d)).space = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div hD_pos]
      have hnorm : ‖(p : ParabolicSpaceTime (E d)).space - x₀‖ ≤ r := by
        simpa [dist_eq_norm] using hp
      have hsq : ‖(p : ParabolicSpaceTime (E d)).space - x₀‖ ^ 2 ≤ r ^ 2 := by
        nlinarith [norm_nonneg ((p : ParabolicSpaceTime (E d)).space - x₀), hr]
      dsimp [D]; linarith
    rw [hβ1, one_mul]
  · rw [hg_apply]
    have hnorm : r + ρ ≤ ‖(p : ParabolicSpaceTime (E d)).space - x₀‖ := by
      simpa [dist_eq_norm] using hp
    rw [hβ_zero _ hnorm, zero_mul]
  · exact ⟨β (p : ParabolicSpaceTime (E d)).space,
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, hg_apply p⟩


end PaperLib.PorousMedium
