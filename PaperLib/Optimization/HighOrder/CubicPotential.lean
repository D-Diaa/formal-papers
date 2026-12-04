/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Cubic Norm Potential and Degree-3 Uniform Convexity

Reusable Hilbert-space infrastructure for third-order / cubic-Bregman potentials and degree-3
uniform convexity (`Nesterov 2008`, `Doikov–Nesterov 2020`):

- **Cubic norm potential (`Optimization.cubicNormPot`)**: global Fréchet derivative, exact
  Hilbert gradient `‖x - x₀‖ • (x - x₀)`, Hessian differentiability at and away from `x₀`,
  symmetry, sharp global `PaperLib.Optimization.HasLipschitzHessian 2`
  (`hasLipschitzHessian_cubicNormPot`) via operator polarization without dimension restrictions,
  and sharp degree-3 uniform convexity
  `(1 / 6) * ‖y - x‖ ^ 3 ≤ bregmanDivergence (cubicNormPot x₀) y x`.
- **Degree-3 uniform convexity (`Optimization.IsUniformlyConvexCubic`)**: convex function bounds,
  automatic global boundedness below on Hilbert spaces, sublevel diameter bound, degree-`3/2`
  gradient dominance, and quadratic-cubic lower value gap under
  `PaperLib.Optimization.HasLipschitzHessian`.
- **Nontrivial witnesses**: sharpness of the constant `2` in `hasLipschitzHessian_cubicNormPot`,
  and non-quadratic separation showing `x ↦ (1 / 2) * x ^ 2` is not uniformly convex of degree `3`.

## Main declarations

- `Optimization.cubicNormPot`, `Optimization.cubicNormPot_def`, `Optimization.cubicNormPot_self`,
  `Optimization.cubicNormPot_nonneg`, `Optimization.hasFDerivAt_cubicNormPot`,
  `Optimization.differentiable_cubicNormPot`, `Optimization.hasGradientAt_cubicNormPot`,
  `Optimization.gradient_cubicNormPot`, `Optimization.hasFDerivAt_gradient_cubicNormPot_zero`,
  `Optimization.hasFDerivAt_gradient_cubicNormPot_ne`,
  `Optimization.differentiable_gradient_cubicNormPot`,
  `Optimization.hessianOperator_cubicNormPot_self`,
  `Optimization.hessianOperator_cubicNormPot_ne`,
  `Optimization.isSymmetric_hessianOperator_cubicNormPot`,
  `Optimization.hasLipschitzHessian_cubicNormPot`, `Optimization.bregmanDivergence_cubicNormPot_ge`,
  `Optimization.bregmanDivergence_cubicNormPot_nonneg`, `Optimization.convexOn_cubicNormPot`.
- `Optimization.IsUniformlyConvexCubic`, `Optimization.isUniformlyConvexCubic_def`,
  `Optimization.isUniformlyConvexCubic_iff`, `Optimization.isUniformlyConvexCubic_cubicNormPot`,
  `Optimization.IsUniformlyConvexCubic.tangent_cubic_le`,
  `Optimization.IsUniformlyConvexCubic.convexOn`,
- `Optimization.IsUniformlyConvexCubic.norm_sub_le_of_le`,
  `Optimization.IsUniformlyConvexCubic.cubic_gradient_dominance`,
  `Optimization.IsUniformlyConvexCubic.bddBelow`,
  `Optimization.IsUniformlyConvexCubic.sub_inf_le_cubic_grad`,
  `Optimization.sub_lower_ge_of_norm_grad`,
  `Optimization.sublevel_grad_lower_gap`.
- Witnesses: `Optimization.not_hasLipschitzHessian_cubicNormPot_of_lt`,
  `Optimization.not_isUniformlyConvexCubic_half_norm_sq_witness`.
-/

@[expose] public section

open Filter Set TauCeti
open PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace Optimization

/-! ### Private Algebraic and Polarization Helpers -/

section PrivateHelpers

private lemma opNorm_le_of_symm_abs_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v : E, |⟪T v, v⟫| ≤ C * ‖v‖ ^ 2) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC fun u ↦ ?_
  by_cases hu : u = 0
  · simp [hu]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_cases hTu : T u = 0
  · simp only [hTu, norm_zero]; positivity
  have hTun : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
  set u₁ : E := ‖u‖⁻¹ • u
  set v₁ : E := ‖T u‖⁻¹ • (T u)
  have hu₁ : ‖u₁‖ = 1 := by
    simp [u₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le), inv_mul_cancel₀ hun.ne']
  have hv₁ : ‖v₁‖ = 1 := by
    simp [v₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTun.le), inv_mul_cancel₀ hTun.ne']
  have hpol : 4 * ⟪T u₁, v₁⟫ = ⟪T (u₁ + v₁), u₁ + v₁⟫ - ⟪T (u₁ - v₁), u₁ - v₁⟫ := by
    have hsym : ⟪T v₁, u₁⟫ = ⟪T u₁, v₁⟫ := by
      change ⟪(T : E →ₗ[ℝ] E) v₁, u₁⟫ = ⟪(T : E →ₗ[ℝ] E) u₁, v₁⟫
      rw [hT v₁ u₁, real_inner_comm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hsym]
    ring
  have h4 : 4 * |⟪T u₁, v₁⟫| ≤ 4 * C := by
    calc 4 * |⟪T u₁, v₁⟫|
        = |4 * ⟪T u₁, v₁⟫| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      _ = |⟪T (u₁ + v₁), u₁ + v₁⟫ - ⟪T (u₁ - v₁), u₁ - v₁⟫| := by rw [hpol]
      _ ≤ |⟪T (u₁ + v₁), u₁ + v₁⟫| + |⟪T (u₁ - v₁), u₁ - v₁⟫| := abs_sub _ _
      _ ≤ C * ‖u₁ + v₁‖ ^ 2 + C * ‖u₁ - v₁‖ ^ 2 :=
          add_le_add (hbound (u₁ + v₁)) (hbound (u₁ - v₁))
      _ = C * (‖u₁ + v₁‖ ^ 2 + ‖u₁ - v₁‖ ^ 2) := by ring
      _ = C * (2 * (‖u₁‖ ^ 2 + ‖v₁‖ ^ 2)) := by
          rw [parallelogram_law_with_norm ℝ u₁ v₁]
      _ = 4 * C := by rw [hu₁, hv₁]; ring
  have hinner_eq : ⟪T u₁, v₁⟫ = ‖T u‖ / ‖u‖ := by
    simp only [u₁, v₁, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, sq]
    field_simp [hun.ne', hTun.ne']
  have hunit_le : ‖T u‖ / ‖u‖ ≤ C := by
    rw [← hinner_eq]
    have hnonneg : 0 ≤ ⟪T u₁, v₁⟫ := by rw [hinner_eq]; positivity
    rw [abs_of_nonneg hnonneg] at h4
    linarith
  exact (div_le_iff₀ hun).mp hunit_le

private lemma cubic_hessian_scalar_bound {a b α β d : ℝ}
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hab : |a - b| ≤ d) (hproj : |a * α - b * β| ≤ d) :
    |a * (1 + α ^ 2) - b * (1 + β ^ 2)| ≤ 2 * d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans hab
  have hid : a * (1 + α ^ 2) - b * (1 + β ^ 2) =
      (a - b) * (1 - α * β) + (α + β) * (a * α - b * β) := by ring
  have hαβ_abs : |α * β| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg β]
  have h1 : 0 ≤ 1 - α * β := by linarith [(abs_le.mp hαβ_abs).2]
  have hsum_le : |1 - α * β| + |α + β| ≤ 2 := by
    rw [abs_of_nonneg h1]
    rcases abs_cases (α + β) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · rw [hpos]
      have hα1 : 0 ≤ 1 - α := by linarith [(abs_le.mp hα).2]
      have hβ1 : 0 ≤ 1 - β := by linarith [(abs_le.mp hβ).2]
      nlinarith
    · rw [hneg]
      have hα1 : 0 ≤ 1 + α := by linarith [(abs_le.mp hα).1]
      have hβ1 : 0 ≤ 1 + β := by linarith [(abs_le.mp hβ).1]
      nlinarith
  rw [hid]
  calc |(a - b) * (1 - α * β) + (α + β) * (a * α - b * β)|
      ≤ |(a - b) * (1 - α * β)| + |(α + β) * (a * α - b * β)| := abs_add_le _ _
    _ = |a - b| * |1 - α * β| + |α + β| * |a * α - b * β| := by rw [abs_mul, abs_mul]
    _ ≤ d * |1 - α * β| + |α + β| * d := add_le_add
        (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hproj (abs_nonneg _))
    _ = (|1 - α * β| + |α + β|) * d := by ring
    _ ≤ 2 * d := mul_le_mul_of_nonneg_right hsum_le hd

private lemma cubic_bregman_algebraic_ineq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htri : c ≤ a + b) :
    0 ≤ (a - b) ^ 2 * (2 * a + b) + 3 * b * c ^ 2 - c ^ 3 := by
  by_cases hcb : c ≤ 3 * b
  · have h1 : 0 ≤ (a - b) ^ 2 * (2 * a + b) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ c ^ 2 * (3 * b - c) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · push Not at hcb
    have hba : c - 2 * b ≤ a - b := by linarith
    have hc2b : 0 < c - 2 * b := by linarith
    have h2a : 2 * c - b ≤ 2 * a + b := by linarith
    have hsq : (c - 2 * b) ^ 2 ≤ (a - b) ^ 2 := by nlinarith
    have hprod : (c - 2 * b) ^ 2 * (2 * c - b) ≤ (a - b) ^ 2 * (2 * a + b) :=
      mul_le_mul hsq h2a (by linarith) (sq_nonneg _)
    have hcube : (c - 2 * b) ^ 2 * (2 * c - b) + 3 * b * c ^ 2 - c ^ 3 =
        (c - 2 * b) ^ 3 + 4 * b ^ 3 := by ring
    have hrhs : 0 ≤ (c - 2 * b) ^ 3 + 4 * b ^ 3 :=
      add_nonneg (pow_nonneg hc2b.le 3) (mul_nonneg (by norm_num) (pow_nonneg hb 3))
    linarith

private lemma young_cubic_three_halves {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (ht : 0 ≤ t) :
    r ^ 2 * t - s ^ 2 / 3 * t ^ 3 ≤ 2 / (3 * s) * r ^ 3 := by
  have hprod : 0 ≤ (s * t - r) ^ 2 * (s * t + 2 * r) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have halg : 2 * r ^ 3 - 3 * s * r ^ 2 * t + s ^ 3 * t ^ 3 =
      (s * t - r) ^ 2 * (s * t + 2 * r) := by ring
  have h0 : 0 ≤ 2 * r ^ 3 - 3 * s * r ^ 2 * t + s ^ 3 * t ^ 3 := halg ▸ hprod
  have hdiv : 0 ≤ (2 * r ^ 3 - 3 * s * r ^ 2 * t + s ^ 3 * t ^ 3) / (3 * s) :=
    div_nonneg h0 (by positivity)
  have hsplit : (2 * r ^ 3 - 3 * s * r ^ 2 * t + s ^ 3 * t ^ 3) / (3 * s) =
      2 / (3 * s) * r ^ 3 - (r ^ 2 * t - s ^ 2 / 3 * t ^ 3) := by
    field_simp [hs.ne']; ring
  linarith

end PrivateHelpers

/-! ### Cubic Norm Potential `(1 / 3) * ‖x - x₀‖ ^ 3` -/

section CubicPotential

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- Cubic norm potential `x ↦ (1 / 3) * ‖x - x₀‖ ^ 3` centered at `x₀`. -/
noncomputable def cubicNormPot (x₀ x : E) : ℝ := (1 / 3 : ℝ) * ‖x - x₀‖ ^ 3

lemma cubicNormPot_def (x₀ x : E) : cubicNormPot x₀ x = (1 / 3 : ℝ) * ‖x - x₀‖ ^ 3 := rfl

@[simp, grind =]
lemma cubicNormPot_self (x₀ : E) : cubicNormPot x₀ x₀ = 0 := by simp [cubicNormPot]

lemma cubicNormPot_nonneg (x₀ x : E) : 0 ≤ cubicNormPot x₀ x := by
  rw [cubicNormPot_def]; positivity

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global Fréchet derivative of `cubicNormPot x₀` at every `x : E`, including `x = x₀`. -/
theorem hasFDerivAt_cubicNormPot (x₀ x : E) :
    HasFDerivAt (cubicNormPot x₀) (‖x - x₀‖ • innerSL ℝ (x - x₀)) x := by
  have h0 : HasFDerivAt (fun y : E ↦ (1 / 3 : ℝ) * ‖y‖ ^ 3)
      (‖x - x₀‖ • innerSL ℝ (x - x₀)) (x - x₀) := by
    by_cases hzero : x - x₀ = 0
    · rw [hzero, norm_zero, zero_smul, hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, zero_apply]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < Real.sqrt (3 * c) by positivity)]
        with y hy
      rw [mem_ball_zero_iff] at hy
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖y‖ ^ 2 ≤ 3 * c :=
        (pow_le_pow_left₀ (norm_nonneg _) hy.le 2).trans_eq (Real.sq_sqrt (by positivity))
      have hmul : ‖y‖ ^ 2 * ‖y‖ ≤ (3 * c) * ‖y‖ :=
        mul_le_mul_of_nonneg_right hsq (norm_nonneg y)
      linarith
    · have hr := (TauCeti.hasFDerivAt_norm_rpow_of_ne 3 hzero).const_mul (1 / 3 : ℝ)
      convert hr using 1
      · funext y; simp
      · ext v
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
          show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
        ring
  have hsub : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  exact (h0.comp x hsub).congr_fderiv (ContinuousLinearMap.comp_id _)

/-- Fréchet differentiability of `cubicNormPot x₀` everywhere on `E`. -/
theorem differentiable_cubicNormPot (x₀ : E) : Differentiable ℝ (cubicNormPot x₀) :=
  fun x ↦ (hasFDerivAt_cubicNormPot x₀ x).differentiableAt

end InnerProduct

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global gradient formula `HasGradientAt (cubicNormPot x₀) (‖x - x₀‖ • (x - x₀)) x`. -/
theorem hasGradientAt_cubicNormPot (x₀ x : E) :
    HasGradientAt (cubicNormPot x₀) (‖x - x₀‖ • (x - x₀)) x := by
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
  exact (hasFDerivAt_cubicNormPot x₀ x).congr_fderiv (by ext v; simp)

/-- Gradient evaluation `∇ (cubicNormPot x₀) x = ‖x - x₀‖ • (x - x₀)` everywhere on `E`. -/
@[simp, grind =]
theorem gradient_cubicNormPot (x₀ x : E) :
    ∇ (cubicNormPot x₀) x = ‖x - x₀‖ • (x - x₀) :=
  (hasGradientAt_cubicNormPot x₀ x).gradient

/-- At the center `x₀`, `gradient (cubicNormPot x₀)` has zero Fréchet derivative. -/
theorem hasFDerivAt_gradient_cubicNormPot_zero (x₀ : E) :
    HasFDerivAt (gradient (cubicNormPot x₀)) (0 : E →L[ℝ] E) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [gradient_cubicNormPot, sub_self, norm_zero, zero_smul, sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with y hy
  rw [mem_ball_zero_iff] at hy
  simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (norm_nonneg y)]
  exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)

/-- Away from `x₀`, `gradient (cubicNormPot x₀)` has explicit Fréchet derivative
`(‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)).smulRight (x - x₀) + ‖x - x₀‖ • ContinuousLinearMap.id ℝ E`.
-/
theorem hasFDerivAt_gradient_cubicNormPot_ne {x₀ x : E} (hx : x ≠ x₀) :
    HasFDerivAt (gradient (cubicNormPot x₀))
      ((‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)).smulRight (x - x₀) +
        ‖x - x₀‖ • ContinuousLinearMap.id ℝ E) x := by
  have hsub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hsub : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y - x₀‖) (‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)) x := by
    simpa [Function.comp_def] using (TauCeti.hasFDerivAt_norm_of_ne hsub_ne).comp x hsub
  have hfun : gradient (cubicNormPot x₀) = fun y : E ↦ ‖y - x₀‖ • (y - x₀) :=
    funext (gradient_cubicNormPot x₀)
  rw [hfun]
  have hsm : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ • (y - x₀))
      ((‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)).smulRight (x - x₀) +
        ‖x - x₀‖ • ContinuousLinearMap.id ℝ E) x :=
    (hnorm.smul hsub).congr_fderiv (add_comm _ _)
  exact hsm

/-- Global Fréchet differentiability of `gradient (cubicNormPot x₀)`. -/
theorem differentiable_gradient_cubicNormPot (x₀ : E) :
    Differentiable ℝ (gradient (cubicNormPot x₀)) := fun x ↦ by
  by_cases hx : x = x₀
  · subst hx; exact (hasFDerivAt_gradient_cubicNormPot_zero x).differentiableAt
  · exact (hasFDerivAt_gradient_cubicNormPot_ne hx).differentiableAt

/-- Hessian operator of `cubicNormPot x₀` vanishes at `x₀`. -/
@[simp, grind =]
theorem hessianOperator_cubicNormPot_self (x₀ : E) :
    TauCeti.hessianOperator (cubicNormPot x₀) x₀ = 0 := by
  rw [← TauCeti.fderiv_gradient]
  exact (hasFDerivAt_gradient_cubicNormPot_zero x₀).fderiv

/-- Hessian operator of `cubicNormPot x₀` away from `x₀`. -/
theorem hessianOperator_cubicNormPot_ne {x₀ x : E} (hx : x ≠ x₀) :
    TauCeti.hessianOperator (cubicNormPot x₀) x =
      (‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)).smulRight (x - x₀) +
        ‖x - x₀‖ • ContinuousLinearMap.id ℝ E := by
  rw [← TauCeti.fderiv_gradient]
  exact (hasFDerivAt_gradient_cubicNormPot_ne hx).fderiv

/-- Symmetry of `hessianOperator (cubicNormPot x₀) x` for all `x₀, x : E`. -/
theorem isSymmetric_hessianOperator_cubicNormPot (x₀ x : E) :
    (TauCeti.hessianOperator (cubicNormPot x₀) x : E →ₗ[ℝ] E).IsSymmetric :=
  PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt
    (Eventually.of_forall fun y ↦ (hasFDerivAt_cubicNormPot x₀ y).differentiableAt)
    (differentiable_gradient_cubicNormPot x₀ x)

private lemma inner_hessianOperator_cubicNormPot_ne {x₀ x : E} (hx : x ≠ x₀) (v : E) :
    ⟪TauCeti.hessianOperator (cubicNormPot x₀) x v, v⟫ =
      ‖x - x₀‖ * ‖v‖ ^ 2 + ‖x - x₀‖⁻¹ * ⟪x - x₀, v⟫ ^ 2 := by
  rw [hessianOperator_cubicNormPot_ne hx]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- Sharp global `2`-Lipschitz Hessian bound for `cubicNormPot x₀` on any real Hilbert space `E`
(without finite-dimensionality or smoothness axioms). -/
theorem hasLipschitzHessian_cubicNormPot (x₀ : E) :
    PaperLib.Optimization.HasLipschitzHessian 2 (cubicNormPot x₀) := by
  refine ⟨by norm_num, differentiable_cubicNormPot x₀, differentiable_gradient_cubicNormPot x₀,
    fun x y ↦ ?_⟩
  set T : E →L[ℝ] E :=
    TauCeti.hessianOperator (cubicNormPot x₀) x - TauCeti.hessianOperator (cubicNormPot x₀) y
  have hT : (T : E →ₗ[ℝ] E).IsSymmetric := fun u v ↦ by
    change ⟪TauCeti.hessianOperator (cubicNormPot x₀) x u -
        TauCeti.hessianOperator (cubicNormPot x₀) y u, v⟫ =
      ⟪u, TauCeti.hessianOperator (cubicNormPot x₀) x v -
        TauCeti.hessianOperator (cubicNormPot x₀) y v⟫
    have hx := isSymmetric_hessianOperator_cubicNormPot x₀ x u v
    have hy := isSymmetric_hessianOperator_cubicNormPot x₀ y u v
    rw [inner_sub_left, inner_sub_right]
    exact congrArg₂ (· - ·) hx hy
  refine opNorm_le_of_symm_abs_inner_le hT (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  suffices hunit : ∀ w : E, ‖w‖ = 1 → |⟪T w, w⟫| ≤ 2 * ‖x - y‖ by
    set w : E := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    have hscaled : |⟪T w, w⟫| = ‖v‖⁻¹ ^ 2 * |⟪T v, v⟫| := by
      simp only [w, map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hvn.le)]
      ring
    have hu := hunit w hw
    rw [hscaled] at hu
    have hmul := mul_le_mul_of_nonneg_left hu (sq_nonneg ‖v‖)
    calc |⟪T v, v⟫| = ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * |⟪T v, v⟫|) := by
          field_simp [hvn.ne']
      _ ≤ ‖v‖ ^ 2 * (2 * ‖x - y‖) := hmul
      _ = 2 * ‖x - y‖ * ‖v‖ ^ 2 := by ring
  intro w hw
  have hT_eq : ⟪T w, w⟫ = ⟪TauCeti.hessianOperator (cubicNormPot x₀) x w, w⟫ -
      ⟪TauCeti.hessianOperator (cubicNormPot x₀) y w, w⟫ := by
    simp only [T, sub_apply, inner_sub_left]
  rw [hT_eq]
  have hsingle : ∀ z : E, z ≠ x₀ →
      |⟪TauCeti.hessianOperator (cubicNormPot x₀) z w, w⟫| ≤ 2 * ‖z - x₀‖ := fun z hz ↦ by
    rw [inner_hessianOperator_cubicNormPot_ne hz w, hw, one_pow, mul_one]
    have hzn : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hnn : 0 ≤ ‖z - x₀‖ + ‖z - x₀‖⁻¹ * ⟪z - x₀, w⟫ ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    have hcs : |⟪z - x₀, w⟫| ≤ ‖z - x₀‖ := by
      simpa [hw] using abs_real_inner_le_norm (z - x₀) w
    have hsq : ⟪z - x₀, w⟫ ^ 2 ≤ ‖z - x₀‖ ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
    calc ‖z - x₀‖ + ‖z - x₀‖⁻¹ * ⟪z - x₀, w⟫ ^ 2
        ≤ ‖z - x₀‖ + ‖z - x₀‖⁻¹ * ‖z - x₀‖ ^ 2 := by gcongr
      _ = 2 * ‖z - x₀‖ := by field_simp [hzn.ne']; ring
  by_cases hx : x = x₀
  · subst hx
    rw [hessianOperator_cubicNormPot_self, zero_apply, inner_zero_left, zero_sub, abs_neg]
    by_cases hy : y = x
    · subst hy; simp
    · simpa [norm_sub_rev] using hsingle y hy
  · by_cases hy : y = x₀
    · subst hy
      rw [hessianOperator_cubicNormPot_self, zero_apply, inner_zero_left, sub_zero]
      simpa using hsingle x hx
    · rw [inner_hessianOperator_cubicNormPot_ne hx w, inner_hessianOperator_cubicNormPot_ne hy w]
      simp only [hw, one_pow, mul_one]
      have hxn : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hyn : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      set a : ℝ := ‖x - x₀‖
      set b : ℝ := ‖y - x₀‖
      set α : ℝ := ⟪x - x₀, w⟫ / a
      set β : ℝ := ⟪y - x₀, w⟫ / b
      have hα : |α| ≤ 1 := by
        rw [abs_div, abs_of_pos hxn, div_le_one hxn]
        simpa [hw] using abs_real_inner_le_norm (x - x₀) w
      have hβ : |β| ≤ 1 := by
        rw [abs_div, abs_of_pos hyn, div_le_one hyn]
        simpa [hw] using abs_real_inner_le_norm (y - x₀) w
      have hab : |a - b| ≤ ‖x - y‖ := by
        simpa only [a, b, show (x - x₀) - (y - x₀) = x - y by abel] using
          abs_norm_sub_norm_le (x - x₀) (y - x₀)
      have hproj : |a * α - b * β| ≤ ‖x - y‖ := by
        have h1 : a * α = ⟪x - x₀, w⟫ := mul_div_cancel₀ _ hxn.ne'
        have h2 : b * β = ⟪y - x₀, w⟫ := mul_div_cancel₀ _ hyn.ne'
        rw [h1, h2, ← inner_sub_left, show (x - x₀) - (y - x₀) = x - y by abel]
        simpa [hw] using abs_real_inner_le_norm (x - y) w
      have hmain := cubic_hessian_scalar_bound hα hβ hab hproj
      have hx_eq : a + a⁻¹ * ⟪x - x₀, w⟫ ^ 2 = a * (1 + α ^ 2) := by
        dsimp [α]; field_simp [hxn.ne']
      have hy_eq : b + b⁻¹ * ⟪y - x₀, w⟫ ^ 2 = b * (1 + β ^ 2) := by
        dsimp [β]; field_simp [hyn.ne']
      rw [← hx_eq, ← hy_eq] at hmain
      exact hmain

end Hilbert

section BregmanAndConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sharp cubic Bregman lower bound `(1 / 6) * ‖y - x‖ ^ 3 ≤ D_d(y, x)` for
`d = cubicNormPot x₀` on any real inner product space `E`. -/
theorem bregmanDivergence_cubicNormPot_ge (x₀ y x : E) :
    (1 / 6 : ℝ) * ‖y - x‖ ^ 3 ≤ bregmanDivergence (cubicNormPot x₀) y x := by
  rw [(hasFDerivAt_cubicNormPot x₀ x).bregmanDivergence_eq]
  simp only [cubicNormPot_def, smul_apply, innerSL_apply_apply, smul_eq_mul]
  set a : ℝ := ‖y - x₀‖
  set b : ℝ := ‖x - x₀‖
  set c : ℝ := ‖y - x‖
  have hpol : ⟪x - x₀, y - x⟫ = (a ^ 2 - b ^ 2 - c ^ 2) / 2 := by
    have hnorm : c ^ 2 = a ^ 2 - 2 * ⟪y - x₀, x - x₀⟫ + b ^ 2 := by
      simpa only [c, a, b, show y - x = (y - x₀) - (x - x₀) by abel] using
        norm_sub_sq_real (y - x₀) (x - x₀)
    have hsplit : ⟪x - x₀, y - x⟫ = ⟪y - x₀, x - x₀⟫ - b ^ 2 := by
      rw [show y - x = (y - x₀) - (x - x₀) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  have htri : c ≤ a + b := by
    simpa only [c, a, b, show y - x = (y - x₀) + (x₀ - x) by abel, norm_sub_rev x x₀] using
      norm_add_le (y - x₀) (x₀ - x)
  have hcub := cubic_bregman_algebraic_ineq (norm_nonneg _) (norm_nonneg _) htri
  have hexpand : 6 * ((1 / 3 : ℝ) * a ^ 3 - (1 / 3 : ℝ) * b ^ 3 - b * ⟪x - x₀, y - x⟫) - c ^ 3 =
      (a - b) ^ 2 * (2 * a + b) + 3 * b * c ^ 2 - c ^ 3 := by
    rw [hpol]; ring
  linarith

/-- Nonnegativity of `bregmanDivergence (cubicNormPot x₀)` across `E`. -/
theorem bregmanDivergence_cubicNormPot_nonneg (x₀ y x : E) :
    0 ≤ bregmanDivergence (cubicNormPot x₀) y x :=
  (by positivity : (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖y - x‖ ^ 3).trans
    (bregmanDivergence_cubicNormPot_ge x₀ y x)

/-- Global convexity of `cubicNormPot x₀` on `Set.univ`. -/
theorem convexOn_cubicNormPot (x₀ : E) : ConvexOn ℝ univ (cubicNormPot x₀) :=
  (convexOn_univ_iff_bregmanDivergence_nonneg
    (fun x ↦ (hasFDerivAt_cubicNormPot x₀ x).differentiableAt)).mpr
      (fun y x ↦ bregmanDivergence_cubicNormPot_nonneg x₀ y x)

end BregmanAndConvex

end CubicPotential

/-! ### Degree-3 Uniform Convexity and Gradient/Value Dominance -/

section UniformlyConvexCubic

section NormedUniformConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Degree-3 uniform convexity predicate on a real normed space: `0 ≤ σ`, `h` is everywhere
Fréchet differentiable, and `(σ / 3) * ‖y - x‖ ^ 3 ≤ bregmanDivergence h y x` for all `x, y : E`.
-/
def IsUniformlyConvexCubic (σ : ℝ) (h : E → ℝ) : Prop :=
  0 ≤ σ ∧ Differentiable ℝ h ∧
    ∀ x y : E, (σ / 3) * ‖y - x‖ ^ 3 ≤ bregmanDivergence h y x

lemma isUniformlyConvexCubic_def (σ : ℝ) (h : E → ℝ) :
    IsUniformlyConvexCubic σ h =
      (0 ≤ σ ∧ Differentiable ℝ h ∧
        ∀ x y : E, (σ / 3) * ‖y - x‖ ^ 3 ≤ bregmanDivergence h y x) := rfl

@[simp, grind =]
lemma isUniformlyConvexCubic_iff {σ : ℝ} {h : E → ℝ} :
    IsUniformlyConvexCubic σ h ↔
      0 ≤ σ ∧ Differentiable ℝ h ∧
        ∀ x y : E, (σ / 3) * ‖y - x‖ ^ 3 ≤ bregmanDivergence h y x := Iff.rfl

namespace IsUniformlyConvexCubic

lemma nonneg {σ : ℝ} {h : E → ℝ} (huc : IsUniformlyConvexCubic σ h) : 0 ≤ σ := huc.1

lemma differentiable {σ : ℝ} {h : E → ℝ} (huc : IsUniformlyConvexCubic σ h) :
    Differentiable ℝ h := huc.2.1

/-- Any degree-3 uniformly convex function is convex on `Set.univ`. -/
theorem convexOn {σ : ℝ} {h : E → ℝ} (huc : IsUniformlyConvexCubic σ h) :
    ConvexOn ℝ univ h :=
  (convexOn_univ_iff_bregmanDivergence_nonneg huc.differentiable).mpr fun y x ↦
    (mul_nonneg (div_nonneg huc.nonneg (by norm_num)) (pow_nonneg (norm_nonneg _) 3)).trans
      (huc.2.2 x y)

end IsUniformlyConvexCubic

end NormedUniformConvex

section InnerUniformConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `cubicNormPot x₀` is uniformly convex of degree `3` with constant `σ = 1 / 2`. -/
theorem isUniformlyConvexCubic_cubicNormPot (x₀ : E) :
    IsUniformlyConvexCubic (1 / 2 : ℝ) (cubicNormPot x₀) := by
  refine ⟨by norm_num, differentiable_cubicNormPot x₀, fun x y ↦ ?_⟩
  have hge := bregmanDivergence_cubicNormPot_ge x₀ y x
  linarith

end InnerUniformConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsUniformlyConvexCubic

/-- Tangent-cubic lower bound in inner-product gradient form:
`h x + ⟪∇ h x, y - x⟫ + (σ / 3) * ‖y - x‖ ^ 3 ≤ h y`. -/
theorem tangent_cubic_le {σ : ℝ} {h : E → ℝ} (huc : IsUniformlyConvexCubic σ h) (x y : E) :
    h x + ⟪∇ h x, y - x⟫ + (σ / 3) * ‖y - x‖ ^ 3 ≤ h y := by
  have hb := huc.2.2 x y
  have hfd : HasFDerivAt h (innerSL ℝ (∇ h x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (huc.differentiable x).hasGradientAt
  rw [hfd.bregmanDivergence_eq, innerSL_apply_apply] at hb
  linarith

/-- Sublevel displacement bound: if `h y ≤ h x` and `0 < σ`, then
`‖y - x‖ ≤ Real.sqrt (3 * ‖∇ h x‖ / σ)`. -/
theorem norm_sub_le_of_le {σ : ℝ} {h : E → ℝ} (huc : IsUniformlyConvexCubic σ h) (hσ : 0 < σ)
    {x y : E} (hy : h y ≤ h x) :
    ‖y - x‖ ≤ Real.sqrt (3 * ‖∇ h x‖ / σ) := by
  have htan := huc.tangent_cubic_le x y
  have hcs : -⟪∇ h x, y - x⟫ ≤ ‖∇ h x‖ * ‖y - x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hcub : (σ / 3) * ‖y - x‖ ^ 3 ≤ ‖∇ h x‖ * ‖y - x‖ := by linarith
  by_cases hxy : ‖y - x‖ = 0
  · rw [hxy]; exact Real.sqrt_nonneg _
  · have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hsq : ‖y - x‖ ^ 2 ≤ 3 * ‖∇ h x‖ / σ := by
      have hmul : (σ / 3) * ‖y - x‖ ^ 2 ≤ ‖∇ h x‖ := by nlinarith
      rw [le_div_iff₀ hσ]
      linarith
    exact Real.le_sqrt_of_sq_le hsq

/-- **Degree-`3/2` gradient dominance**: for all `x, y : E` and `0 < σ`,
`h x - h y ≤ (2 / (3 * Real.sqrt σ)) * (‖∇ h x‖ * Real.sqrt ‖∇ h x‖)`. -/
theorem cubic_gradient_dominance {σ : ℝ} {h : E → ℝ} (huc : IsUniformlyConvexCubic σ h)
    (hσ : 0 < σ) (x y : E) :
    h x - h y ≤ (2 / (3 * Real.sqrt σ)) * (‖∇ h x‖ * Real.sqrt ‖∇ h x‖) := by
  have htan := huc.tangent_cubic_le x y
  have hcs : -⟪∇ h x, y - x⟫ ≤ ‖∇ h x‖ * ‖y - x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hgap : h x - h y ≤ ‖∇ h x‖ * ‖y - x‖ - (σ / 3) * ‖y - x‖ ^ 3 := by linarith
  have hy := young_cubic_three_halves (r := Real.sqrt ‖∇ h x‖) (s := Real.sqrt σ)
    (t := ‖y - x‖) (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hσ) (norm_nonneg _)
  rw [Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt hσ.le] at hy
  have hpow : Real.sqrt ‖∇ h x‖ ^ 3 = ‖∇ h x‖ * Real.sqrt ‖∇ h x‖ := by
    calc Real.sqrt ‖∇ h x‖ ^ 3 = Real.sqrt ‖∇ h x‖ ^ 2 * Real.sqrt ‖∇ h x‖ := by ring
      _ = ‖∇ h x‖ * Real.sqrt ‖∇ h x‖ := by rw [Real.sq_sqrt (norm_nonneg _)]
  rw [hpow] at hy
  linarith

/-- Any degree-3 uniformly convex function (`0 < σ`) on a real Hilbert space is bounded below. -/
theorem bddBelow {σ : ℝ} {h : E → ℝ} (huc : IsUniformlyConvexCubic σ h) (hσ : 0 < σ) :
    BddBelow (Set.range h) := by
  refine ⟨h 0 - (2 / (3 * Real.sqrt σ)) * (‖∇ h 0‖ * Real.sqrt ‖∇ h 0‖), ?_⟩
  rintro _ ⟨y, rfl⟩
  linarith [huc.cubic_gradient_dominance hσ 0 y]

/-- Gap against `sInf (Set.range h)` under degree-3 uniform convexity (`0 < σ`). -/
theorem sub_inf_le_cubic_grad {σ : ℝ} {h : E → ℝ} (huc : IsUniformlyConvexCubic σ h)
    (hσ : 0 < σ) (x : E) :
    h x - sInf (Set.range h) ≤ (2 / (3 * Real.sqrt σ)) * (‖∇ h x‖ * Real.sqrt ‖∇ h x‖) := by
  have hle : ∀ y : E, h x - (2 / (3 * Real.sqrt σ)) * (‖∇ h x‖ * Real.sqrt ‖∇ h x‖) ≤ h y :=
    fun y ↦ by linarith [huc.cubic_gradient_dominance hσ x y]
  have hinf : h x - (2 / (3 * Real.sqrt σ)) * (‖∇ h x‖ * Real.sqrt ‖∇ h x‖) ≤ sInf (Set.range h) :=
    le_csInf (Set.range_nonempty h) fun _ ⟨y, hy⟩ ↦ hy ▸ hle y
  linarith

end IsUniformlyConvexCubic

/-- Quadratic-cubic gradient lower bound on the value gap for `HasLipschitzHessian L h` (`L > 0`):
if `‖hessianOperator h z‖ ≤ B` (`0 ≤ B`), `hLow ≤ h y` for all `y`, and `g = ‖∇ h z‖ > 0`, then
`h z - hLow ≥ (7 / 12) * g ^ 2 / (2 * B + Real.sqrt (L * g))`. -/
theorem sub_lower_ge_of_norm_grad {L B hLow : ℝ} {h : E → ℝ} {z : E}
    (hLip : PaperLib.Optimization.HasLipschitzHessian L h) (hL : 0 < L) (hB : 0 ≤ B)
    (hHess : ‖TauCeti.hessianOperator h z‖ ≤ B) (hLow_le : ∀ y : E, hLow ≤ h y)
    (hg : 0 < ‖∇ h z‖) :
    (7 / 12 : ℝ) * ‖∇ h z‖ ^ 2 / (2 * B + Real.sqrt (L * ‖∇ h z‖)) ≤ h z - hLow := by
  set g : ℝ := ‖∇ h z‖
  set C : ℝ := 2 * B + Real.sqrt (L * g)
  have hC : 0 < C := by positivity
  set y : E := z - C⁻¹ • ∇ h z
  have hcub := hLip.apply_le_add_inner_add_half_hessian_add_cubic z y
  have hyz : y - z = -(C⁻¹ • ∇ h z) := by simp [y]
  have hlin : ⟪∇ h z, y - z⟫ = -C⁻¹ * g ^ 2 := by
    rw [hyz, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hquad : ⟪TauCeti.hessianOperator h z (y - z), y - z⟫ ≤ B * C⁻¹ ^ 2 * g ^ 2 := by
    rw [hyz, map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, real_inner_smul_right]
    have hcs := abs_real_inner_le_norm (TauCeti.hessianOperator h z (∇ h z)) (∇ h z)
    have hq0 : ⟪TauCeti.hessianOperator h z (∇ h z), ∇ h z⟫ ≤ B * g ^ 2 := by
      calc ⟪TauCeti.hessianOperator h z (∇ h z), ∇ h z⟫
          ≤ |⟪TauCeti.hessianOperator h z (∇ h z), ∇ h z⟫| := le_abs_self _
        _ ≤ ‖TauCeti.hessianOperator h z (∇ h z)‖ * g := hcs
        _ ≤ (‖TauCeti.hessianOperator h z‖ * g) * g :=
            mul_le_mul_of_nonneg_right ((TauCeti.hessianOperator h z).le_opNorm _) hg.le
        _ ≤ (B * g) * g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHess hg.le) hg.le
        _ = B * g ^ 2 := by ring
    calc C⁻¹ * (C⁻¹ * ⟪TauCeti.hessianOperator h z (∇ h z), ∇ h z⟫)
        ≤ C⁻¹ * (C⁻¹ * (B * g ^ 2)) := by gcongr
      _ = B * C⁻¹ ^ 2 * g ^ 2 := by ring
  have hnorm3 : ‖y - z‖ ^ 3 = C⁻¹ ^ 3 * g ^ 3 := by
    rw [hyz, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), mul_pow]
  rw [hlin, hnorm3] at hcub
  have hlow_y := hLow_le y
  have hB_le : B ≤ C / 2 := by linarith [Real.sqrt_nonneg (L * g)]
  have hLg_le : L * g ≤ C ^ 2 := by
    have hsqrt_le : Real.sqrt (L * g) ≤ C := by linarith
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg (L * g)) hC.le).mpr hsqrt_le
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hq_bound : (1 / 2 : ℝ) * (B * C⁻¹ ^ 2 * g ^ 2) ≤ (1 / 4 : ℝ) * C⁻¹ * g ^ 2 := by
    have h1 : B * C⁻¹ ≤ 1 / 2 := by
      calc B * C⁻¹ ≤ (C / 2) * C⁻¹ := mul_le_mul_of_nonneg_right hB_le (inv_nonneg.mpr hC.le)
        _ = 1 / 2 := by field_simp [hC.ne']
    calc (1 / 2 : ℝ) * (B * C⁻¹ ^ 2 * g ^ 2) = (1 / 2 : ℝ) * (B * C⁻¹) * (C⁻¹ * g ^ 2) := by
          ring
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) * (C⁻¹ * g ^ 2) := by gcongr
      _ = (1 / 4 : ℝ) * C⁻¹ * g ^ 2 := by ring
  have hc_bound : L / 6 * (C⁻¹ ^ 3 * g ^ 3) ≤ (1 / 6 : ℝ) * C⁻¹ * g ^ 2 := by
    have h1 : (L * g) * C⁻¹ ^ 2 ≤ 1 := by
      calc (L * g) * C⁻¹ ^ 2 ≤ C ^ 2 * C⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hLg_le (by positivity)
        _ = 1 := by field_simp [hC.ne']
    calc L / 6 * (C⁻¹ ^ 3 * g ^ 3) = (1 / 6 : ℝ) * ((L * g) * C⁻¹ ^ 2) * (C⁻¹ * g ^ 2) := by
          ring
      _ ≤ (1 / 6 : ℝ) * 1 * (C⁻¹ * g ^ 2) := by gcongr
      _ = (1 / 6 : ℝ) * C⁻¹ * g ^ 2 := by ring
  have hstep : h z - h y ≥ (7 / 12 : ℝ) * g ^ 2 / C := by
    rw [div_eq_mul_inv]
    linarith
  linarith

/-- Uniform sublevel Hessian and gradient bounds for
`PaperLib.Optimization.HasLipschitzHessian L h` coupled with `IsUniformlyConvexCubic σ h`
(`0 < σ`), together with the uniform lower value-gap bound across `{z | h z ≤ h z₀}` when
`‖∇ h z‖ ≥ δ > 0`. -/
theorem sublevel_grad_lower_gap {L σ hLow : ℝ} {h : E → ℝ} {z₀ z : E}
    (hLip : PaperLib.Optimization.HasLipschitzHessian L h) (hL : 0 < L)
    (huc : IsUniformlyConvexCubic σ h) (hσ : 0 < σ)
    (hLow_le : ∀ y : E, hLow ≤ h y) (hle : h z ≤ h z₀) {δ : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ‖∇ h z‖) :
    let R₀ : ℝ := Real.sqrt (3 * ‖∇ h z₀‖ / σ)
    let L₁ : ℝ := ‖TauCeti.hessianOperator h z₀‖ + L * R₀
    let G₀ : ℝ := ‖∇ h z₀‖ + ‖TauCeti.hessianOperator h z₀‖ * R₀ + (L / 2) * R₀ ^ 2
    (7 / 12 : ℝ) * δ ^ 2 / (2 * L₁ + Real.sqrt (L * G₀)) ≤ h z - hLow := by
  intro R₀ L₁ G₀
  have hR : ‖z - z₀‖ ≤ R₀ := huc.norm_sub_le_of_le hσ hle
  have hHess : ‖TauCeti.hessianOperator h z‖ ≤ L₁ := by
    have htri : ‖TauCeti.hessianOperator h z‖ ≤ ‖TauCeti.hessianOperator h z₀‖ +
        ‖TauCeti.hessianOperator h z - TauCeti.hessianOperator h z₀‖ := by
      calc ‖TauCeti.hessianOperator h z‖
          = ‖TauCeti.hessianOperator h z₀ +
              (TauCeti.hessianOperator h z - TauCeti.hessianOperator h z₀)‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖TauCeti.hessianOperator h z₀‖ +
              ‖TauCeti.hessianOperator h z - TauCeti.hessianOperator h z₀‖ := norm_add_le _ _
    have hlip_h := hLip.lipschitz_hessian z z₀
    dsimp [L₁]
    nlinarith [norm_nonneg (z - z₀), htri, hlip_h, hR, hL.le]
  have hGrad : ‖∇ h z‖ ≤ G₀ := by
    have hrem := hLip.norm_gradient_sub_sub_hessian_le z₀ z
    have hH0 : ‖TauCeti.hessianOperator h z₀ (z - z₀)‖ ≤
        ‖TauCeti.hessianOperator h z₀‖ * ‖z - z₀‖ := (TauCeti.hessianOperator h z₀).le_opNorm _
    have htri : ‖∇ h z‖ ≤ ‖∇ h z₀ + TauCeti.hessianOperator h z₀ (z - z₀)‖ +
        ‖∇ h z - ∇ h z₀ - TauCeti.hessianOperator h z₀ (z - z₀)‖ := by
      calc ‖∇ h z‖
          = ‖(∇ h z₀ + TauCeti.hessianOperator h z₀ (z - z₀)) +
              (∇ h z - ∇ h z₀ - TauCeti.hessianOperator h z₀ (z - z₀))‖ := by
            congr 1; abel
        _ ≤ ‖∇ h z₀ + TauCeti.hessianOperator h z₀ (z - z₀)‖ +
              ‖∇ h z - ∇ h z₀ - TauCeti.hessianOperator h z₀ (z - z₀)‖ := norm_add_le _ _
    have htri0 : ‖∇ h z₀ + TauCeti.hessianOperator h z₀ (z - z₀)‖ ≤
        ‖∇ h z₀‖ + ‖TauCeti.hessianOperator h z₀ (z - z₀)‖ := norm_add_le _ _
    dsimp [G₀]
    nlinarith [mul_le_mul_of_nonneg_left hR (norm_nonneg (TauCeti.hessianOperator h z₀)),
      sq_le_sq' (by linarith [norm_nonneg (z - z₀), hR]) hR, hL.le]
  have hL₁ : 0 ≤ L₁ := by positivity
  have hLg_pos : 0 < L * ‖∇ h z‖ := mul_pos hL (hδ.trans_le hz)
  have hbase := sub_lower_ge_of_norm_grad hLip hL hL₁ hHess hLow_le (hδ.trans_le hz)
  have hden1 : 0 < 2 * L₁ + Real.sqrt (L * ‖∇ h z‖) := by positivity
  calc (7 / 12 : ℝ) * δ ^ 2 / (2 * L₁ + Real.sqrt (L * G₀))
      ≤ (7 / 12 : ℝ) * δ ^ 2 / (2 * L₁ + Real.sqrt (L * ‖∇ h z‖)) := by gcongr
    _ ≤ (7 / 12 : ℝ) * ‖∇ h z‖ ^ 2 / (2 * L₁ + Real.sqrt (L * ‖∇ h z‖)) := by gcongr
    _ ≤ h z - hLow := hbase

end UniformlyConvexCubic

/-! ### Sharpness and Non-Quadratic Separation Witnesses -/

section Witnesses

/-- Sharpness witness for `hasLipschitzHessian_cubicNormPot`: the Lipschitz Hessian constant `2`
for `cubicNormPot 0` on `ℝ` cannot be lowered to any `L < 2`. -/
theorem not_hasLipschitzHessian_cubicNormPot_of_lt {L : ℝ} (hL : L < 2) :
    ¬ PaperLib.Optimization.HasLipschitzHessian L (cubicNormPot (0 : ℝ)) := by
  intro h
  have hlip := h.lipschitz_hessian (1 : ℝ) 0
  have h1 : TauCeti.hessianOperator (cubicNormPot (0 : ℝ)) 1 =
      (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hessianOperator_cubicNormPot_ne (one_ne_zero)]
    ext
    simp [innerSL_apply_apply]
    ring
  have h0 : TauCeti.hessianOperator (cubicNormPot (0 : ℝ)) 0 = 0 :=
    hessianOperator_cubicNormPot_self 0
  rw [h1, h0, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num),
    ContinuousLinearMap.norm_id, sub_zero, norm_one, mul_one, mul_one] at hlip
  linarith

/-- Non-quadratic separation witness: `x ↦ (1 / 2) * x ^ 2` on `ℝ` is not uniformly convex of
degree `3` for any `σ > 0`. -/
theorem not_isUniformlyConvexCubic_half_norm_sq_witness {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsUniformlyConvexCubic σ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) := by
  intro huc
  have hsub := huc.2.2 (0 : ℝ) (3 / σ : ℝ)
  have hfd : HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) := by
    have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) 0 (0 : ℝ) := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ) using 1; ring
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
  rw [hfd.bregmanDivergence_eq, zero_apply] at hsub
  have h3pos : 0 < (3 / σ : ℝ) := by positivity
  have hcalc : (3 / σ) ^ 2 ≤ (1 / 2 : ℝ) * (3 / σ) ^ 2 := by
    calc (3 / σ) ^ 2 = σ / 3 * (3 / σ) ^ 3 := by field_simp [hσ.ne']
      _ = σ / 3 * ‖(3 / σ : ℝ) - 0‖ ^ 3 := by
        rw [sub_zero, Real.norm_eq_abs, abs_of_pos h3pos]
      _ ≤ 1 / 2 * (3 / σ) ^ 2 - 1 / 2 * 0 ^ 2 - 0 := hsub
      _ = (1 / 2 : ℝ) * (3 / σ) ^ 2 := by norm_num
  have hpos : 0 < (3 / σ) ^ 2 := by positivity
  linarith

end Witnesses

end Optimization
