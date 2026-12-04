/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHolderSpace
public import PaperLib.Analysis.NonlinearPotentialPDE.HalfSpaceSchauder
public import TauCeti.Analysis.Holder.Algebra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary-Flattening Calculus and Boundary Patch Schauder Estimate

This module develops the explicit algebraic calculus for the local boundary-flattening chart
`ballFlatten` on `ball (0 : ℝ^{n+1}) (1 / 2)` and proves the uniform boundary patch Schauder
estimate `exists_boundary_patch_schauder` near every boundary point `p ∈ sphere 0 1`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace
namespace TauCeti.PDE
section PatchHelpers
variable {n : ℕ} {α : ℝ≥0}
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
private theorem le_two_mul_rpow_of_le_two {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hα1 : α ≤ 1) :
    d ≤ 2 * d ^ (α : ℝ) := by
  rcases eq_or_lt_of_le hd0 with rfl | hdpos
  · positivity
  · have hhalf : (d / 2) ≤ (d / 2) ^ (α : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (d / 2)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by exact_mod_cast hα1)
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (α : ℝ) := Real.one_le_rpow (by norm_num) α.coe_nonneg
    have hdiv : (d / 2) ^ (α : ℝ) ≤ d ^ (α : ℝ) := by
      rw [Real.div_rpow hd0 (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_self (by positivity) h2pow
    linarith
private theorem holderOnWith_of_norm_sub_le {Y : Type*} [NormedAddCommGroup Y]
    {s : Set E} {f : E → Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ (α : ℝ)) :
    HolderOnWith C.toNNReal α f s := fun x hx y hy => by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)
private theorem norm_sub_le_of_holderOnWith {Y : Type*} [NormedAddCommGroup Y]
    {s : Set E} {f : E → Y} {K : ℝ≥0} (h : HolderOnWith K α f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  simpa only [dist_eq_norm] using h.dist_le hx hy
private theorem continuousOn_of_lip_ball {Y : Type*} [NormedAddCommGroup Y]
    {f : E → Y} {R L : ℝ} (hR : R ≤ 1 / 2) (hL : 0 < L)
    (hlip : ∀ y z : E, ‖y‖ ≤ 1 / 2 → ‖z‖ ≤ 1 / 2 → ‖f y - f z‖ ≤ L * ‖y - z‖) :
    ContinuousOn f (ball (0 : E) R) := by
  refine Metric.continuousOn_iff.2 fun y hy ε hε =>
    ⟨min (ε / L) (1 / 2 - ‖y‖), ?_, fun z hz hlt => ?_⟩
  · have hyn : ‖y‖ < 1 / 2 := (mem_ball_zero_iff.1 hy).trans_le hR
    exact lt_min (by positivity) (by linarith)
  · have hyn : ‖y‖ ≤ 1 / 2 := (mem_ball_zero_iff.1 hy).le.trans hR
    have hzn : ‖z‖ ≤ 1 / 2 := (mem_ball_zero_iff.1 hz).le.trans hR
    rw [dist_eq_norm] at hlt ⊢
    have h1 : ‖z - y‖ < ε / L := lt_of_lt_of_le hlt (min_le_left _ _)
    calc ‖f z - f y‖ ≤ L * ‖z - y‖ := hlip z y hzn hyn
      _ < L * (ε / L) := mul_lt_mul_of_pos_left h1 hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
end PatchHelpers

/-! ### Section 2: Explicit Boundary-Flattening Calculus on `ball 0 (1 / 2)` -/
section FlatteningCalculus
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
private def e0 (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (0 : Fin (n + 1)) 1
private theorem norm_e0 : ‖e0 n‖ = 1 := by simp [e0]
private theorem norm_single_one (i : Fin (n + 1)) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
private theorem inner_e0_right (x : E) : ⟪x, e0 n⟫_ℝ = x 0 := by
  simp [e0]
private theorem inner_e0_left (x : E) : ⟪e0 n, x⟫_ℝ = x 0 := by
  simp [e0]
/-- Tangential orthogonal projection `y ↦ y - (y 0) • e₀`. -/
private def projTangential : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ (e0 n)).smulRight (e0 n)
private theorem projTangential_apply (y : E) :
    projTangential (n := n) y = y - (y 0) • e0 n := by
  simp [projTangential, inner_e0_left]
private theorem projTangential_inner_e0 (y : E) :
    ⟪projTangential (n := n) y, e0 n⟫_ℝ = 0 := by
  rw [projTangential_apply, inner_sub_left, real_inner_smul_left, inner_e0_right,
    real_inner_self_eq_norm_sq, norm_e0]
  ring
private theorem norm_sq_projTangential (y : E) :
    ‖projTangential (n := n) y‖ ^ 2 = tailNormSq y := by
  rw [projTangential_apply, norm_sub_sq_real, norm_smul, norm_e0, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_smul_right, inner_e0_right, tailNormSq_def]
  ring
private theorem norm_projTangential_le_one : ‖projTangential (n := n)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  have hsq : ‖projTangential (n := n) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_sq_projTangential]; exact tailNormSq_le_norm_sq y
  nlinarith [norm_nonneg (projTangential (n := n) y), norm_nonneg y]
private theorem norm_projTangential_apply_le (y : E) :
    ‖projTangential (n := n) y‖ ≤ ‖y‖ := by
  simpa using (projTangential (n := n)).le_of_opNorm_le_of_le norm_projTangential_le_one le_rfl
/-- Height function `φ(y) = √(1 - tailNormSq y)` of the boundary flattening map. -/
private def flattenPhi (y : E) : ℝ := √(1 - tailNormSq y)
/-- Gradient `gφ(y) = -(φ(y))⁻¹ • projTangential y` of `flattenPhi`. -/
private def flattenGradPhi (y : E) : E := -(flattenPhi y)⁻¹ • projTangential y
/-- Hessian `Hφ(y) = -(φ(y))⁻¹ • (projTangential + gφ(y) ⊗ gφ(y))` of `flattenPhi`. -/
private def flattenHessPhi (y : E) : E →L[ℝ] E :=
  -(flattenPhi y)⁻¹ • (projTangential + (innerSL ℝ (flattenGradPhi y)).smulRight (flattenGradPhi y))
/-- Jacobian `P(y) = I - e₀ ⊗ gφ(y)` of `ballFlatten`. -/
private def flattenP (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ (flattenGradPhi y)).smulRight (e0 n)
/-- Adjoint Jacobian `P(y)* = I - gφ(y) ⊗ e₀`. -/
private def flattenPAdj (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ (e0 n)).smulRight (flattenGradPhi y)
/-- Exact inverse `P(y)⁻¹ = I + e₀ ⊗ gφ(y)` of `flattenP y`. -/
private def flattenPInv (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ (flattenGradPhi y)).smulRight (e0 n)
/-- Exact adjoint inverse `(P(y)⁻¹)* = I + gφ(y) ⊗ e₀` of `flattenPAdj y`. -/
private def flattenPInvAdj (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ (e0 n)).smulRight (flattenGradPhi y)
private theorem flattenGradPhi_inner_e0 (y : E) : ⟪flattenGradPhi y, e0 n⟫_ℝ = 0 := by
  simp [flattenGradPhi, real_inner_smul_left, projTangential_inner_e0]
private theorem inner_flattenP_eq (y v w : E) :
    ⟪flattenP y v, w⟫_ℝ = ⟪v, flattenPAdj y w⟫_ℝ := by
  simp only [flattenP, flattenPAdj, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v (flattenGradPhi y)]
  ring
private theorem flattenP_flattenPInv (y v : E) : flattenP y (flattenPInv y v) = v := by
  simp only [flattenP, flattenPInv, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_add_right, real_inner_smul_right, flattenGradPhi_inner_e0, mul_zero, add_zero]
  abel
private theorem flattenPInvAdj_flattenPAdj (y v : E) :
    flattenPInvAdj y (flattenPAdj y v) = v := by
  simp only [flattenPAdj, flattenPInvAdj, sub_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right,
    real_inner_smul_right]
  rw [real_inner_comm (flattenGradPhi y) (e0 n), flattenGradPhi_inner_e0, mul_zero, sub_zero]
  abel
private theorem one_half_le_flattenPhi {y : E} (hy : ‖y‖ ≤ 1 / 2) :
    1 / 2 ≤ flattenPhi y ∧ flattenPhi y ≤ 1 := by
  have htl0 : 0 ≤ tailNormSq y := tailNormSq_nonneg y
  have htl : tailNormSq y ≤ 1 / 4 :=
    (tailNormSq_le_norm_sq y).trans (by nlinarith [norm_nonneg y])
  constructor
  · rw [flattenPhi, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  · calc flattenPhi y = √(1 - tailNormSq y) := rfl
      _ ≤ √1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
private theorem inv_flattenPhi_le_two {y : E} (hy : ‖y‖ ≤ 1 / 2) :
    (flattenPhi y)⁻¹ ≤ 2 := by
  have h := (one_half_le_flattenPhi hy).1
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith
private theorem norm_flattenGradPhi_le {y : E} (hy : ‖y‖ ≤ 1 / 2) :
    ‖flattenGradPhi y‖ ≤ 2 * ‖y‖ := by
  have hφ := (one_half_le_flattenPhi hy).1
  have hinv := inv_flattenPhi_le_two hy
  rw [flattenGradPhi, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  exact mul_le_mul hinv (norm_projTangential_apply_le y) (norm_nonneg _) (by norm_num)
private theorem norm_flattenGradPhi_le_one {y : E} (hy : ‖y‖ ≤ 1 / 2) :
    ‖flattenGradPhi y‖ ≤ 1 := by
  linarith [norm_flattenGradPhi_le hy]
private theorem norm_smulRight_innerSL_le (u w : E) :
    ‖(innerSL ℝ u).smulRight w‖ ≤ ‖u‖ * ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪u, v⟫_ℝ| * ‖w‖ ≤ (‖u‖ * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u v) (norm_nonneg w)
      _ = ‖u‖ * ‖w‖ * ‖v‖ := by ring
private theorem norm_flattenHessPhi_le {y : E} (hy : ‖y‖ ≤ 1 / 2) :
    ‖flattenHessPhi y‖ ≤ 4 := by
  have hφ := (one_half_le_flattenPhi hy).1
  have hinv := inv_flattenPhi_le_two hy
  have hg := norm_flattenGradPhi_le_one hy
  rw [flattenHessPhi, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  have hsm : ‖(innerSL ℝ (flattenGradPhi y)).smulRight (flattenGradPhi y)‖ ≤ 1 :=
    (norm_smulRight_innerSL_le _ _).trans (by nlinarith [norm_nonneg (flattenGradPhi y)])
  have hsum : ‖projTangential (n := n) +
      (innerSL ℝ (flattenGradPhi y)).smulRight (flattenGradPhi y)‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [norm_projTangential_le_one (n := n)])
  nlinarith [norm_nonneg (projTangential (n := n) +
    (innerSL ℝ (flattenGradPhi y)).smulRight (flattenGradPhi y))]
private theorem norm_flattenP_sub_id_le {y : E} (hy : ‖y‖ ≤ 1 / 2) :
    ‖flattenP y - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ‖y‖ := by
  rw [flattenP, sub_sub_cancel_left, norm_neg]
  calc ‖(innerSL ℝ (flattenGradPhi y)).smulRight (e0 n)‖
      ≤ ‖flattenGradPhi y‖ * ‖e0 n‖ := norm_smulRight_innerSL_le _ _
    _ = ‖flattenGradPhi y‖ := by rw [norm_e0, mul_one]
    _ ≤ 2 * ‖y‖ := norm_flattenGradPhi_le hy
private theorem norm_flattenPAdj_sub_id_le {y : E} (hy : ‖y‖ ≤ 1 / 2) :
    ‖flattenPAdj y - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ‖y‖ := by
  rw [flattenPAdj, sub_sub_cancel_left, norm_neg]
  calc ‖(innerSL ℝ (e0 n)).smulRight (flattenGradPhi y)‖
      ≤ ‖e0 n‖ * ‖flattenGradPhi y‖ := norm_smulRight_innerSL_le _ _
    _ = ‖flattenGradPhi y‖ := by rw [norm_e0, one_mul]
    _ ≤ 2 * ‖y‖ := norm_flattenGradPhi_le hy
private theorem norm_flattenP_le {y : E} (hy : ‖y‖ ≤ 1 / 2) : ‖flattenP y‖ ≤ 2 := by
  have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖(innerSL ℝ (flattenGradPhi y)).smulRight (e0 n)‖ ≤ 1 :=
    (norm_smulRight_innerSL_le (flattenGradPhi y) (e0 n)).trans
      (by rw [norm_e0, mul_one]; exact norm_flattenGradPhi_le_one hy)
  exact (norm_sub_le _ _).trans (by linarith)
private theorem norm_flattenPAdj_le {y : E} (hy : ‖y‖ ≤ 1 / 2) : ‖flattenPAdj y‖ ≤ 2 := by
  have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖(innerSL ℝ (e0 n)).smulRight (flattenGradPhi y)‖ ≤ 1 :=
    (norm_smulRight_innerSL_le (e0 n) (flattenGradPhi y)).trans
      (by rw [norm_e0, one_mul]; exact norm_flattenGradPhi_le_one hy)
  exact (norm_sub_le _ _).trans (by linarith)
private theorem norm_flattenPInv_le {y : E} (hy : ‖y‖ ≤ 1 / 2) : ‖flattenPInv y‖ ≤ 2 := by
  have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖(innerSL ℝ (flattenGradPhi y)).smulRight (e0 n)‖ ≤ 1 :=
    (norm_smulRight_innerSL_le (flattenGradPhi y) (e0 n)).trans
      (by rw [norm_e0, mul_one]; exact norm_flattenGradPhi_le_one hy)
  exact (norm_add_le _ _).trans (by linarith)
private theorem norm_flattenPInvAdj_le {y : E} (hy : ‖y‖ ≤ 1 / 2) : ‖flattenPInvAdj y‖ ≤ 2 := by
  have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖(innerSL ℝ (e0 n)).smulRight (flattenGradPhi y)‖ ≤ 1 :=
    (norm_smulRight_innerSL_le (e0 n) (flattenGradPhi y)).trans
      (by rw [norm_e0, one_mul]; exact norm_flattenGradPhi_le_one hy)
  exact (norm_add_le _ _).trans (by linarith)
private theorem abs_flattenPhi_sub_le_of_tail {y z : E}
    (hy : tailNormSq y ≤ 1 / 4) (hz : tailNormSq z ≤ 1 / 4) :
    |flattenPhi y - flattenPhi z| ≤ ‖y - z‖ := by
  have hge : ∀ w : E, tailNormSq w ≤ 1 / 4 →
      1 / 2 ≤ flattenPhi w ∧ ‖projTangential (n := n) w‖ ≤ 1 / 2 := fun w hw =>
    ⟨by rw [flattenPhi, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith),
      by have := norm_sq_projTangential w; nlinarith [norm_nonneg (projTangential (n := n) w)]⟩
  obtain ⟨hpy, hpy_norm⟩ := hge y hy; obtain ⟨hpz, hpz_norm⟩ := hge z hz
  have hsum : 1 ≤ flattenPhi y + flattenPhi z := by linarith
  have hsq : (flattenPhi y - flattenPhi z) * (flattenPhi y + flattenPhi z) =
      tailNormSq z - tailNormSq y := by
    have h1 : flattenPhi y ^ 2 = 1 - tailNormSq y := Real.sq_sqrt (by linarith)
    have h2 : flattenPhi z ^ 2 = 1 - tailNormSq z := Real.sq_sqrt (by linarith)
    linarith [sq_sub_sq (flattenPhi y) (flattenPhi z)]
  have hdiff_tail : |tailNormSq z - tailNormSq y| ≤ ‖y - z‖ := by
    rw [← norm_sq_projTangential z, ← norm_sq_projTangential y, sq_sub_sq, abs_mul]
    have hsub : |‖projTangential (n := n) z‖ - ‖projTangential (n := n) y‖| ≤ ‖y - z‖ := by
      calc |‖projTangential (n := n) z‖ - ‖projTangential (n := n) y‖|
          ≤ ‖projTangential (n := n) z - projTangential (n := n) y‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖projTangential (n := n) (z - y)‖ := by rw [← map_sub]
        _ ≤ ‖z - y‖ := norm_projTangential_apply_le _
        _ = ‖y - z‖ := norm_sub_rev z y
    have hadd : |‖projTangential (n := n) z‖ + ‖projTangential (n := n) y‖| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    calc |‖projTangential (n := n) z‖ + ‖projTangential (n := n) y‖| *
          |‖projTangential (n := n) z‖ - ‖projTangential (n := n) y‖|
        ≤ 1 * ‖y - z‖ := mul_le_mul hadd hsub (abs_nonneg _) zero_le_one
      _ = ‖y - z‖ := one_mul _
  have habs_eq : |flattenPhi y - flattenPhi z| * (flattenPhi y + flattenPhi z) =
      |tailNormSq z - tailNormSq y| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ flattenPhi y + flattenPhi z), ← abs_mul, hsq]
  nlinarith [abs_nonneg (flattenPhi y - flattenPhi z)]
private theorem norm_ballFlatten_sub_le {y z : E} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    ‖ballFlatten y - ballFlatten z‖ ≤ 2 * ‖y - z‖ := by
  have hty : tailNormSq y ≤ 1 / 4 :=
    (tailNormSq_le_norm_sq y).trans (by nlinarith [norm_nonneg y])
  have htz : tailNormSq z ≤ 1 / 4 :=
    (tailNormSq_le_norm_sq z).trans (by nlinarith [norm_nonneg z])
  have hEq : ballFlatten y - ballFlatten z =
      (y - z) - (flattenPhi y - flattenPhi z) • e0 n := by
    simp only [ballFlatten_def, flattenPhi, e0]; module
  rw [hEq]
  calc ‖(y - z) - (flattenPhi y - flattenPhi z) • e0 n‖
      ≤ ‖y - z‖ + ‖(flattenPhi y - flattenPhi z) • e0 n‖ := norm_sub_le _ _
    _ = ‖y - z‖ + |flattenPhi y - flattenPhi z| := by
        rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
    _ ≤ ‖y - z‖ + ‖y - z‖ := add_le_add le_rfl (abs_flattenPhi_sub_le_of_tail hty htz)
    _ = 2 * ‖y - z‖ := by ring
private theorem norm_ballUnflatten_sub_le {x x' : E}
    (hx : ‖x - (-e0 n)‖ ≤ 1 / 2) (hx' : ‖x' - (-e0 n)‖ ≤ 1 / 2) :
    ‖ballUnflatten x - ballUnflatten x'‖ ≤ 2 * ‖x - x'‖ := by
  have htail : ∀ w : E, ‖w - (-e0 n)‖ ≤ 1 / 2 → tailNormSq w ≤ 1 / 4 := fun w hw => by
    have heq : tailNormSq (w - (-e0 n)) = tailNormSq w := by
      simpa [e0, sub_neg_eq_add, one_smul] using tailNormSq_add_smul_e0 w 1
    rw [← heq]; exact (tailNormSq_le_norm_sq _).trans (by nlinarith [norm_nonneg (w - (-e0 n))])
  have htx := htail x hx; have htx' := htail x' hx'
  have hEq : ballUnflatten x - ballUnflatten x' =
      (x - x') + (flattenPhi x - flattenPhi x') • e0 n := by
    simp only [ballUnflatten_def, flattenPhi, e0]; module
  rw [hEq]
  calc ‖(x - x') + (flattenPhi x - flattenPhi x') • e0 n‖
      ≤ ‖x - x'‖ + ‖(flattenPhi x - flattenPhi x') • e0 n‖ := norm_add_le _ _
    _ = ‖x - x'‖ + |flattenPhi x - flattenPhi x'| := by
        rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
    _ ≤ ‖x - x'‖ + ‖x - x'‖ := add_le_add le_rfl (abs_flattenPhi_sub_le_of_tail htx htx')
    _ = 2 * ‖x - x'‖ := by ring
private theorem abs_inv_flattenPhi_sub_le {y z : E} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    |(flattenPhi y)⁻¹ - (flattenPhi z)⁻¹| ≤ 4 * ‖y - z‖ := by
  have hpy := (one_half_le_flattenPhi hy).1
  have hpz := (one_half_le_flattenPhi hz).1
  have hty : tailNormSq y ≤ 1 / 4 :=
    (tailNormSq_le_norm_sq y).trans (by nlinarith [norm_nonneg y])
  have htz : tailNormSq z ≤ 1 / 4 :=
    (tailNormSq_le_norm_sq z).trans (by nlinarith [norm_nonneg z])
  have hEq : (flattenPhi y)⁻¹ - (flattenPhi z)⁻¹ =
      (flattenPhi z - flattenPhi y) / (flattenPhi y * flattenPhi z) := by
    field_simp
  rw [hEq, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < flattenPhi y * flattenPhi z)]
  have hprod : (1 / 4 : ℝ) ≤ flattenPhi y * flattenPhi z := by nlinarith
  calc |flattenPhi y - flattenPhi z| / (flattenPhi y * flattenPhi z)
      ≤ ‖y - z‖ / (1 / 4) :=
        div_le_div₀ (norm_nonneg _) (abs_flattenPhi_sub_le_of_tail hty htz) (by norm_num) hprod
    _ = 4 * ‖y - z‖ := by ring
private theorem norm_flattenGradPhi_sub_le {y z : E} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    ‖flattenGradPhi y - flattenGradPhi z‖ ≤ 4 * ‖y - z‖ := by
  have hEq : flattenGradPhi y - flattenGradPhi z =
      -((flattenPhi y)⁻¹ - (flattenPhi z)⁻¹) • projTangential y -
        (flattenPhi z)⁻¹ • projTangential (y - z) := by
    simp only [flattenGradPhi, map_sub]; module
  rw [hEq]
  have hpz := (one_half_le_flattenPhi hz).1
  have hinvz := inv_flattenPhi_le_two hz
  calc ‖-((flattenPhi y)⁻¹ - (flattenPhi z)⁻¹) • projTangential y -
        (flattenPhi z)⁻¹ • projTangential (y - z)‖
      ≤ ‖-((flattenPhi y)⁻¹ - (flattenPhi z)⁻¹) • projTangential y‖ +
          ‖(flattenPhi z)⁻¹ • projTangential (y - z)‖ := norm_sub_le _ _
    _ = |(flattenPhi y)⁻¹ - (flattenPhi z)⁻¹| * ‖projTangential (n := n) y‖ +
          (flattenPhi z)⁻¹ * ‖projTangential (n := n) (y - z)‖ := by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs,
          Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    _ ≤ (4 * ‖y - z‖) * (1 / 2) + 2 * ‖y - z‖ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (abs_inv_flattenPhi_sub_le hy hz)
            ((norm_projTangential_apply_le y).trans hy) (norm_nonneg _) (by positivity)
        · exact mul_le_mul hinvz (norm_projTangential_apply_le (y - z))
            (norm_nonneg _) (by norm_num)
    _ = 4 * ‖y - z‖ := by ring
private theorem norm_flattenHessPhi_sub_le {y z : E} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    ‖flattenHessPhi y - flattenHessPhi z‖ ≤ 24 * ‖y - z‖ := by
  set Ay : E →L[ℝ] E :=
    projTangential + (innerSL ℝ (flattenGradPhi y)).smulRight (flattenGradPhi y)
  set Az : E →L[ℝ] E :=
    projTangential + (innerSL ℝ (flattenGradPhi z)).smulRight (flattenGradPhi z)
  have hAy : ‖Ay‖ ≤ 2 := by
    have hsm : ‖(innerSL ℝ (flattenGradPhi y)).smulRight (flattenGradPhi y)‖ ≤ 1 :=
      (norm_smulRight_innerSL_le _ _).trans
        (by nlinarith [norm_flattenGradPhi_le_one hy, norm_nonneg (flattenGradPhi y)])
    exact (norm_add_le _ _).trans (by linarith [norm_projTangential_le_one (n := n)])
  have hAdiff : ‖Ay - Az‖ ≤ 8 * ‖y - z‖ := by
    have hsplit : Ay - Az =
        (innerSL ℝ (flattenGradPhi y - flattenGradPhi z)).smulRight (flattenGradPhi y) +
        (innerSL ℝ (flattenGradPhi z)).smulRight (flattenGradPhi y - flattenGradPhi z) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [Ay, Az, sub_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left]
      module
    rw [hsplit]
    have h1 := (norm_smulRight_innerSL_le (flattenGradPhi y - flattenGradPhi z)
      (flattenGradPhi y)).trans (mul_le_mul (norm_flattenGradPhi_sub_le hy hz)
        (norm_flattenGradPhi_le_one hy) (norm_nonneg _) (by positivity))
    have h2 := (norm_smulRight_innerSL_le (flattenGradPhi z)
      (flattenGradPhi y - flattenGradPhi z)).trans (mul_le_mul (norm_flattenGradPhi_le_one hz)
        (norm_flattenGradPhi_sub_le hy hz) (norm_nonneg _) zero_le_one)
    exact (norm_add_le _ _).trans (by linarith)
  have hEq : flattenHessPhi y - flattenHessPhi z =
      -((flattenPhi y)⁻¹ - (flattenPhi z)⁻¹) • Ay - (flattenPhi z)⁻¹ • (Ay - Az) := by
    simp only [flattenHessPhi, Ay, Az]; module
  rw [hEq]
  have hpz := (one_half_le_flattenPhi hz).1
  have hinvz := inv_flattenPhi_le_two hz
  calc ‖-((flattenPhi y)⁻¹ - (flattenPhi z)⁻¹) • Ay - (flattenPhi z)⁻¹ • (Ay - Az)‖
      ≤ ‖-((flattenPhi y)⁻¹ - (flattenPhi z)⁻¹) • Ay‖ + ‖(flattenPhi z)⁻¹ • (Ay - Az)‖ :=
        norm_sub_le _ _
    _ = |(flattenPhi y)⁻¹ - (flattenPhi z)⁻¹| * ‖Ay‖ + (flattenPhi z)⁻¹ * ‖Ay - Az‖ := by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs,
          Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    _ ≤ (4 * ‖y - z‖) * 2 + 2 * (8 * ‖y - z‖) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (abs_inv_flattenPhi_sub_le hy hz) hAy (norm_nonneg _) (by positivity)
        · exact mul_le_mul hinvz hAdiff (norm_nonneg _) (by norm_num)
    _ = 24 * ‖y - z‖ := by ring
private theorem norm_flattenPInv_sub_le {y z : E} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    ‖flattenPInv y - flattenPInv z‖ ≤ 4 * ‖y - z‖ := by
  have hEq : flattenPInv y - flattenPInv z =
      (innerSL ℝ (flattenGradPhi y - flattenGradPhi z)).smulRight (e0 n) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [flattenPInv, sub_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sub_left]; module
  rw [hEq]
  exact (norm_smulRight_innerSL_le _ _).trans
    (by rw [norm_e0, mul_one]; exact norm_flattenGradPhi_sub_le hy hz)
private theorem norm_flattenP_sub_le {y z : E} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    ‖flattenP y - flattenP z‖ ≤ 4 * ‖y - z‖ := by
  have hEq : flattenP y - flattenP z = -(flattenPInv y - flattenPInv z) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [flattenP, flattenPInv, sub_apply, add_apply,
      neg_apply, ContinuousLinearMap.id_apply]; module
  rw [hEq, norm_neg]; exact norm_flattenPInv_sub_le hy hz
private theorem norm_flattenPInvAdj_sub_le {y z : E} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    ‖flattenPInvAdj y - flattenPInvAdj z‖ ≤ 4 * ‖y - z‖ := by
  have hEq : flattenPInvAdj y - flattenPInvAdj z =
      (innerSL ℝ (e0 n)).smulRight (flattenGradPhi y - flattenGradPhi z) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [flattenPInvAdj, sub_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    module
  rw [hEq]
  exact (norm_smulRight_innerSL_le _ _).trans
    (by rw [norm_e0, one_mul]; exact norm_flattenGradPhi_sub_le hy hz)
private theorem norm_flattenPAdj_sub_le {y z : E} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    ‖flattenPAdj y - flattenPAdj z‖ ≤ 4 * ‖y - z‖ := by
  have hEq : flattenPAdj y - flattenPAdj z = -(flattenPInvAdj y - flattenPInvAdj z) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [flattenPAdj, flattenPInvAdj, sub_apply,
      add_apply, neg_apply, ContinuousLinearMap.id_apply]
    module
  rw [hEq, norm_neg]; exact norm_flattenPInvAdj_sub_le hy hz
private theorem hasFDerivAt_flattenPhi {y : E} (hy : ‖y‖ < 3 / 4) :
    HasFDerivAt (flattenPhi (n := n)) (innerSL ℝ (flattenGradPhi y)) y := by
  have htl : tailNormSq y < 9 / 16 :=
    (tailNormSq_le_norm_sq y).trans_lt (by nlinarith [norm_nonneg y])
  have hpos : 0 < 1 - tailNormSq y := by linarith
  have h1t : HasFDerivAt (fun z : E => 1 - tailNormSq z)
      (-((2 : ℝ) • innerSL ℝ (projTangential y))) y := by
    have ht := hasFDerivAt_tailNormSq (n := n) y
    refine ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y).fun_sub ht).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [sub_apply, zero_apply,
      neg_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      projTangential_apply, inner_sub_left, real_inner_smul_left, smul_eq_mul, e0]
    ring
  have hrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt y h1t
  refine hrt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [FunLike.coe_smul, neg_apply, Pi.smul_apply,
    innerSL_apply_apply, flattenGradPhi, flattenPhi, real_inner_smul_left, smul_eq_mul]
  have hφne : √(1 - tailNormSq y) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp
private theorem hasFDerivAt_ballFlatten {y : E} (hy : ‖y‖ < 3 / 4) :
    HasFDerivAt (ballFlatten (n := n)) (flattenP y) y := by
  have hsm := (hasFDerivAt_flattenPhi hy).smul_const (e0 n)
  exact (hasFDerivAt_id (𝕜 := ℝ) y).fun_sub hsm
private theorem hasFDerivAt_flattenGradPhi {y : E} (hy : ‖y‖ < 3 / 4) :
    HasFDerivAt (flattenGradPhi (n := n)) (flattenHessPhi y) y := by
  have htl : tailNormSq y < 9 / 16 :=
    (tailNormSq_le_norm_sq y).trans_lt (by nlinarith [norm_nonneg y])
  have hφpos : 0 < flattenPhi y := Real.sqrt_pos.2 (by linarith)
  have hinv : HasFDerivAt (fun z : E => -(flattenPhi z)⁻¹)
      ((flattenPhi y)⁻¹ ^ 2 • innerSL ℝ (flattenGradPhi y)) y := by
    have h1 := ((hasDerivAt_inv hφpos.ne').comp_hasFDerivAt y (hasFDerivAt_flattenPhi hy)).neg
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [neg_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp
  have hprod := hinv.smul (projTangential (n := n)).hasFDerivAt
  refine hprod.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [flattenHessPhi, add_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hpt : projTangential (n := n) y = -(flattenPhi y) • flattenGradPhi y := by
    rw [flattenGradPhi, smul_smul, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hφpos.ne', one_smul]
  rw [hpt, smul_smul, smul_add, smul_smul]
  have hcoeff : (flattenPhi y)⁻¹ ^ 2 * ⟪flattenGradPhi y, v⟫_ℝ * -flattenPhi y =
      -(flattenPhi y)⁻¹ * ⟪flattenGradPhi y, v⟫_ℝ := by
    field_simp
  rw [hcoeff]
private theorem hasFDerivAt_flattenPAdj_comp {G : E → E} {H : E → E →L[ℝ] E} {y : E}
    (hy : ‖y‖ < 3 / 4) (hG : HasFDerivAt G (H (ballFlatten y)) (ballFlatten y)) :
    HasFDerivAt (fun z : E => flattenPAdj z (G (ballFlatten z)))
      ((flattenPAdj y).comp ((H (ballFlatten y)).comp (flattenP y)) -
        ⟪G (ballFlatten y), e0 n⟫_ℝ • flattenHessPhi y) y := by
  have hw : HasFDerivAt (fun z : E => G (ballFlatten z))
      ((H (ballFlatten y)).comp (flattenP y)) y :=
    hG.comp y (hasFDerivAt_ballFlatten hy)
  have hsc : HasFDerivAt (fun z : E => ⟪e0 n, G (ballFlatten z)⟫_ℝ)
      ((innerSL ℝ (e0 n)).comp ((H (ballFlatten y)).comp (flattenP y))) y :=
    (innerSL ℝ (e0 n)).hasFDerivAt.comp y hw
  have hsm := hsc.smul (hasFDerivAt_flattenGradPhi hy)
  have hsub := hw.fun_sub hsm
  have hsub' : HasFDerivAt (fun z : E => flattenPAdj z (G (ballFlatten z))) _ y :=
    hsub.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [flattenPAdj])
  refine hsub'.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [flattenPAdj, sub_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply]
  rw [real_inner_comm (e0 n) (G (ballFlatten y))]
  abel
end FlatteningCalculus

/-! ### Section 3: Uniform Boundary Patch Schauder Estimate -/
section BoundaryPatch
variable {n : ℕ} {α : ℝ≥0}
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
private theorem basis_expansion (x : E) :
    x = ∑ i : Fin (n + 1), (x i) • EuclideanSpace.single i 1 := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]
/-- Rotated frozen coefficient matrix `A_p i j = ∑ r s, A r s * (Q e_r)_i * (Q e_s)_j`. -/
private def rotatedMatrix (Q : E ≃ₗᵢ[ℝ] E) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    ∑ r, ∑ s, A r s * (Q (EuclideanSpace.single r 1)) i * (Q (EuclideanSpace.single s 1)) j
private theorem sum4_comm {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ r, ∑ s, f i j r s = ∑ r, ∑ s, ∑ i, ∑ j, f i j r s := by
  calc ∑ i, ∑ j, ∑ r, ∑ s, f i j r s
      = ∑ i, ∑ r, ∑ j, ∑ s, f i j r s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ s, f i j r s := Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ s, ∑ j, f i j r s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ i, ∑ j, f i j r s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
private theorem toQuadraticForm'_rotatedMatrix (Q : E ≃ₗᵢ[ℝ] E)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ξ : E) :
    (rotatedMatrix Q A).toQuadraticForm' ξ = A.toQuadraticForm' (Q.symm ξ) := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
  have hQsymm : ∀ r : Fin (n + 1),
      ∑ i : Fin (n + 1), (Q (EuclideanSpace.single r 1)) i * ξ i = (Q.symm ξ) r := fun r => by
    have h1 : ⟪Q (EuclideanSpace.single r 1), ξ⟫_ℝ = (Q.symm ξ) r := by
      calc ⟪Q (EuclideanSpace.single r 1), ξ⟫_ℝ
          = ⟪Q (EuclideanSpace.single r 1), Q (Q.symm ξ)⟫_ℝ := by rw [Q.apply_symm_apply]
        _ = ⟪EuclideanSpace.single r 1, Q.symm ξ⟫_ℝ := Q.inner_map_map _ _
        _ = (Q.symm ξ) r := by simp
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [dotProduct, Matrix.mulVec, rotatedMatrix, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  calc ∑ i, ∑ j, ξ i * (A r s * (Q (EuclideanSpace.single r 1)) i *
        (Q (EuclideanSpace.single s 1)) j * ξ j)
      = A r s * (∑ i, (Q (EuclideanSpace.single r 1)) i * ξ i) *
          (∑ j, (Q (EuclideanSpace.single s 1)) j * ξ j) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (Q.symm ξ) r * (A r s * (Q.symm ξ) s) := by rw [hQsymm r, hQsymm s]; ring
private theorem sum_rotatedMatrix_inner (Q : E ≃ₗᵢ[ℝ] E)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (T : E →L[ℝ] E) :
    ∑ i, ∑ j, rotatedMatrix Q A i j *
        ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ∑ r, ∑ s, A r s * ⟪T (Q (EuclideanSpace.single r 1)), Q (EuclideanSpace.single s 1)⟫_ℝ := by
  simp only [rotatedMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have hT : ⟪T (Q (EuclideanSpace.single r 1)), Q (EuclideanSpace.single s 1)⟫_ℝ =
      ∑ i, ∑ j, (Q (EuclideanSpace.single r 1)) i * (Q (EuclideanSpace.single s 1)) j *
        ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
    conv_lhs =>
      rw [basis_expansion (Q (EuclideanSpace.single r 1)),
        basis_expansion (Q (EuclideanSpace.single s 1))]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring
private theorem sum_abs_rotatedMatrix_le (Q : E ≃ₗᵢ[ℝ] E)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ r s, |A r s| ≤ M) :
    ∑ i, ∑ j, |rotatedMatrix Q A i j| ≤ ((n : ℝ) + 1) ^ 4 * M := by
  have hentry : ∀ i j, |rotatedMatrix Q A i j| ≤ ((n : ℝ) + 1) ^ 2 * M := fun i j => by
    simp only [rotatedMatrix, Matrix.of_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin (n + 1), |∑ s : Fin (n + 1), A r s * (Q (EuclideanSpace.single r 1)) i *
            (Q (EuclideanSpace.single s 1)) j|
        ≤ ∑ _r : Fin (n + 1), ∑ _s : Fin (n + 1), M :=
          Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun s _ => by
              rw [abs_mul, abs_mul]
              have hr : |(Q (EuclideanSpace.single r 1)) i| ≤ 1 :=
                (PiLp.norm_apply_le _ i).trans (by rw [Q.norm_map, norm_single_one r])
              have hs : |(Q (EuclideanSpace.single s 1)) j| ≤ 1 :=
                (PiLp.norm_apply_le _ j).trans (by rw [Q.norm_map, norm_single_one s])
              calc |A r s| * |(Q (EuclideanSpace.single r 1)) i| *
                    |(Q (EuclideanSpace.single s 1)) j|
                  ≤ (M * 1) * 1 := mul_le_mul (mul_le_mul (hA r s) hr (abs_nonneg _) hM) hs
                      (abs_nonneg _) (by positivity)
                _ = M := by ring
      _ = ((n : ℝ) + 1) ^ 2 * M := by simp [sq]; ring
  calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |rotatedMatrix Q A i j|
      ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), ((n : ℝ) + 1) ^ 2 * M :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = ((n : ℝ) + 1) ^ 4 * M := by simp; ring
private theorem norm_sub_comp_clm_le {A B : E → E →L[ℝ] E} {x y : E}
    {MA MB KA KB d : ℝ} (hMA : ‖A x‖ ≤ MA) (hMB : ‖B y‖ ≤ MB)
    (hKA : ‖A x - A y‖ ≤ KA * d) (hKB : ‖B x - B y‖ ≤ KB * d) :
    ‖(A x).comp (B x) - (A y).comp (B y)‖ ≤ (MA * KB + KA * MB) * d := by
  have hsplit : (A x).comp (B x) - (A y).comp (B y) =
      (A x).comp (B x - B y) + (A x - A y).comp (B y) := by
    ext v; simp [sub_eq_add_neg, add_assoc]
  rw [hsplit]
  have h1 : ‖(A x).comp (B x - B y)‖ ≤ MA * (KB * d) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hMA hKB (norm_nonneg _) ((norm_nonneg _).trans hMA))
  have h2 : ‖(A x - A y).comp (B y)‖ ≤ (KA * d) * MB :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hKA hMB (norm_nonneg _) ((norm_nonneg _).trans hKA))
  exact (norm_add_le _ _).trans (by linarith)
private theorem norm_sub_smul_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → ℝ} {g : E → Y} {x y : E} {Mf Mg Kf Kg d : ℝ}
    (hMf : |f x| ≤ Mf) (hMg : ‖g y‖ ≤ Mg)
    (hKf : |f x - f y| ≤ Kf * d) (hKg : ‖g x - g y‖ ≤ Kg * d) :
    ‖f x • g x - f y • g y‖ ≤ (Mf * Kg + Kf * Mg) * d := by
  have hsplit : f x • g x - f y • g y = f x • (g x - g y) + (f x - f y) • g y := by module
  rw [hsplit]
  have h1 : ‖f x • (g x - g y)‖ ≤ Mf * (Kg * d) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hMf hKg (norm_nonneg _) ((abs_nonneg _).trans hMf)
  have h2 : ‖(f x - f y) • g y‖ ≤ (Kf * d) * Mg := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hKf hMg (norm_nonneg _) ((abs_nonneg _).trans hKf)
  exact (norm_add_le _ _).trans (by linarith)
private theorem abs_sub_mul_le {f g : E → ℝ} {x y : E} {Mf Mg Kf Kg d : ℝ}
    (hMf : |f x| ≤ Mf) (hMg : |g y| ≤ Mg)
    (hKf : |f x - f y| ≤ Kf * d) (hKg : |g x - g y| ≤ Kg * d) :
    |f x * g x - f y * g y| ≤ (Mf * Kg + Kf * Mg) * d := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    norm_sub_smul_le (f := f) (g := g) hMf hMg hKf hKg
private theorem rpow_two_mul_le (hα1 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (2 * t) ^ (α : ℝ) ≤ 2 * t ^ (α : ℝ) := by
  rw [Real.mul_rpow (by norm_num) ht]
  have h2 : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hα1)
  exact mul_le_mul_of_nonneg_right h2 (by positivity)
theorem quadForm_le_nd_sq_mul {a : Fin (n + 1) → Fin (n + 1) →
    HolderSpace α (closedBall (0 : E) 1) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M) (x : closedBall (0 : E) 1) (ξ : E) :
    (Matrix.of fun i j => a i j x).toQuadraticForm' ξ ≤
      ((n : ℝ) + 1) ^ 2 * M * ‖ξ‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, dotProduct]
  calc ∑ i : Fin (n + 1), ξ i * (Matrix.mulVec (Matrix.of fun r s => a r s x) ξ.ofLp) i
      = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a i j x * ξ i * ξ j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), M * ‖ξ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have ha : |a i j x| ≤ M := by
            have h1 := (a i j).toBoundedContinuousFunction.norm_coe_le_norm x
            rw [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] at h1
            exact h1.trans ((HolderSpace.norm_toBoundedContinuousFunction_le _).trans (ha_bd i j))
          have hi : |ξ i| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
          have hj : |ξ j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
          calc a i j x * ξ i * ξ j ≤ |a i j x * ξ i * ξ j| := le_abs_self _
            _ = |a i j x| * |ξ i| * |ξ j| := by rw [abs_mul, abs_mul]
            _ ≤ (M * ‖ξ‖) * ‖ξ‖ := mul_le_mul (mul_le_mul ha hi (abs_nonneg _) hM) hj
                (abs_nonneg _) (by positivity)
            _ = M * ‖ξ‖ ^ 2 := by ring
    _ = ((n : ℝ) + 1) ^ 2 * M * ‖ξ‖ ^ 2 := by simp [sq]; ring
private def rotGrad (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (x : E) : E :=
  Q ((InnerProductSpace.toDual ℝ E).symm (u0.extendFDeriv (Q.symm x)))
private def rotHess (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (x : E) : E →L[ℝ] E :=
  Q.toContinuousLinearMap.comp
    (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
      (u0.extendSecondFDeriv (Q.symm x))).comp Q.symm.toContinuousLinearMap)
private def flatHess (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (y : E) : E →L[ℝ] E :=
  (flattenPAdj y).comp ((rotHess Q u0 (ballFlatten y)).comp (flattenP y)) -
    ⟪rotGrad Q u0 (ballFlatten y), e0 n⟫_ℝ • flattenHessPhi y
private theorem rotConj_norm (Q : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖Q.toContinuousLinearMap.comp
      (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp T).comp
        Q.symm.toContinuousLinearMap)‖ = ‖T‖ := by
  set R_riesz := (InnerProductSpace.toDual ℝ E).symm
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      change ‖Q (R_riesz (T (Q.symm v)))‖ ≤ _
      rw [Q.norm_map, R_riesz.norm_map]
      simpa [Q.symm.norm_map] using T.le_opNorm (Q.symm v))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      have h := (Q.toContinuousLinearMap.comp
        ((R_riesz.toContinuousLinearMap.comp T).comp Q.symm.toContinuousLinearMap)).le_opNorm (Q v)
      change ‖Q (R_riesz (T (Q.symm (Q v))))‖ ≤ _ at h
      rwa [Q.norm_map, R_riesz.norm_map, Q.symm_apply_apply, Q.norm_map] at h)
private theorem rotGrad_inner (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (x h : E) :
    ⟪rotGrad Q u0 x, h⟫_ℝ = u0.extendFDeriv (Q.symm x) (Q.symm h) := by
  rw [rotGrad, ← Q.apply_symm_apply h, Q.inner_map_map, InnerProductSpace.toDual_symm_apply,
    Q.symm_apply_apply]
private theorem rotHess_inner (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (x v w : E) :
    ⟪rotHess Q u0 x v, w⟫_ℝ = u0.extendSecondFDeriv (Q.symm x) (Q.symm v) (Q.symm w) := by
  change ⟪Q ((InnerProductSpace.toDual ℝ E).symm
    (u0.extendSecondFDeriv (Q.symm x) (Q.symm v))), w⟫_ℝ = _
  rw [← Q.apply_symm_apply w, Q.inner_map_map, InnerProductSpace.toDual_symm_apply,
    Q.symm_apply_apply]
private theorem abs_sub_six_le (x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℝ) :
    |(x1 + x2 - x3 - x4 + x5 + x6) - (y1 + y2 - y3 - y4 + y5 + y6)| ≤
      |x1 - y1| + |x2 - y2| + |x3 - y3| + |x4 - y4| + |x5 - y5| + |x6 - y6| := by
  have h := abs_add_le ((x1 - y1) + (x2 - y2) + (y3 - x3) + (y4 - x4) + (x5 - y5)) (x6 - y6)
  have h2 := abs_add_le ((x1 - y1) + (x2 - y2) + (y3 - x3) + (y4 - x4)) (x5 - y5)
  have h3 := abs_add_le ((x1 - y1) + (x2 - y2) + (y3 - x3)) (y4 - x4)
  have h4 := abs_add_le ((x1 - y1) + (x2 - y2)) (y3 - x3); have h5 := abs_add_le (x1 - y1) (x2 - y2)
  rw [abs_sub_comm y4 x4] at h3; rw [abs_sub_comm y3 x3] at h4
  have heq : (x1 + x2 - x3 - x4 + x5 + x6) - (y1 + y2 - y3 - y4 + y5 + y6) =
      (x1 - y1) + (x2 - y2) + (y3 - x3) + (y4 - x4) + (x5 - y5) + (x6 - y6) := by ring
  rw [heq]; linarith only [h, h2, h3, h4, h5]
private theorem rotGrad_norm_le (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (x : E) :
    ‖rotGrad Q u0 x‖ ≤ ‖u0.fderivBCF‖ := by
  rw [rotGrad, Q.norm_map, (InnerProductSpace.toDual ℝ E).symm.norm_map, u0.extendFDeriv_eq]
  exact u0.fderivBCF.norm_coe_le_norm _
private theorem rotHess_norm_le (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (x : E) :
    ‖rotHess Q u0 x‖ ≤ ‖u0.secondFDeriv.toBoundedContinuousFunction‖ := by
  rw [rotHess, rotConj_norm, u0.extendSecondFDeriv_eq,
    ← HolderSpace.toBoundedContinuousFunction_apply]
  exact u0.secondFDeriv.toBoundedContinuousFunction.norm_coe_le_norm _
private theorem rotHess_sub_norm (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (z₁ z₂ : E) :
    ‖rotHess Q u0 z₁ - rotHess Q u0 z₂‖ =
      ‖u0.extendSecondFDeriv (Q.symm z₁) - u0.extendSecondFDeriv (Q.symm z₂)‖ := by
  have hEq : rotHess Q u0 z₁ - rotHess Q u0 z₂ = Q.toContinuousLinearMap.comp
      (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (u0.extendSecondFDeriv (Q.symm z₁) - u0.extendSecondFDeriv (Q.symm z₂))).comp
        Q.symm.toContinuousLinearMap) := by ext v; simp [rotHess]
  rw [hEq, rotConj_norm]
private theorem rotGrad_lip (Q : E ≃ₗᵢ[ℝ] E) (u0 : BallC2HolderSpace α n) (z₁ z₂ : E) :
    ‖rotGrad Q u0 z₁ - rotGrad Q u0 z₂‖ ≤
      ‖u0.secondFDeriv.toBoundedContinuousFunction‖ * ‖z₁ - z₂‖ := by
  rw [rotGrad, rotGrad, ← map_sub, ← map_sub, Q.norm_map,
    (InnerProductSpace.toDual ℝ E).symm.norm_map, u0.extendFDeriv_eq, u0.extendFDeriv_eq]
  have hlip := u0.lipschitzWith_fderivBCF.dist_le_mul
    (projClosedBall (Q.symm z₁)) (projClosedBall (Q.symm z₂))
  rw [coe_nnNorm, dist_eq_norm] at hlip
  have hp_lip := projClosedBall_lipschitz.dist_le_mul (Q.symm z₁) (Q.symm z₂)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, Q.symm.norm_map] at hp_lip
  exact hlip.trans (mul_le_mul_of_nonneg_left hp_lip (norm_nonneg _))
private theorem flatHess_pde_holder (hα1 : α < 1) {M R_big : ℝ} (hM : 0 < M)
    (hRbig_pos : 0 < R_big) (hRbig_half : R_big ≤ 1 / 2)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {c f : HolderSpace α (closedBall (0 : E) 1) ℝ}
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M) (hb_bd : ∀ i, ‖b i‖ ≤ M) (hc_bd : ‖c‖ ≤ M)
    (u0 : BallC2HolderSpace α n)
    (hf_eq_all : ∀ x : closedBall (0 : E) 1,
      (∑ i, ∑ j, a i j x * u0.secondFDeriv x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) +
      (∑ i, b i x * u0.fderivBCF x (EuclideanSpace.single i 1)) + c x * u0 x = f x)
    {p : E} (hp_cl : p ∈ closedBall (0 : E) 1) (Q : E ≃ₗᵢ[ℝ] E) (hQsymm_e0 : Q.symm (-e0 n) = p) :
    HolderOnWith
      (16 * ((n : ℝ) + 1) ^ 4 * M * R_big ^ (α : ℝ) *
          (nnHolderNorm α (u0.secondFDeriv :
            closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ) +
        (2 + 60 * ((n : ℝ) + 1) ^ 4 * M) *
          (‖f‖ + ‖u0.toBCF‖ + ‖u0.fderivBCF‖ +
            ‖u0.secondFDeriv.toBoundedContinuousFunction‖)).toNNReal α
      (fun y => ∑ i, ∑ j,
        rotatedMatrix Q (Matrix.of fun r s => a r s ⟨p, hp_cl⟩) i j *
          ⟪flatHess Q u0 y (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
      (upperHalfSpace n ∩ ball (0 : E) R_big) := by
  set Ndim : ℝ := (n : ℝ) + 1
  have hN1 : 1 ≤ Ndim := by simp only [Ndim]; linarith
  set F : ℝ := ‖f‖; set M₀ : ℝ := ‖u0.toBCF‖; set M₁ : ℝ := ‖u0.fderivBCF‖
  set M₂ : ℝ := ‖u0.secondFDeriv.toBoundedContinuousFunction‖
  set H₂ : ℝ := (nnHolderNorm α (u0.secondFDeriv :
    closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ)
  have hF0 : 0 ≤ F := norm_nonneg _; have hM0 : 0 ≤ M₀ := norm_nonneg _
  have hM1 : 0 ≤ M₁ := norm_nonneg _; have hM2 : 0 ≤ M₂ := norm_nonneg _
  have hH2 : 0 ≤ H₂ := NNReal.coe_nonneg _
  set A0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun r s => a r s ⟨p, hp_cl⟩
  set A_p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := rotatedMatrix Q A0
  have hhol_abs : ∀ {g : HolderSpace α (closedBall (0 : E) 1) ℝ}, ‖g‖ ≤ M →
      ∀ q, |g q| ≤ M := fun {g} hg q => by
    have h1 := g.toBoundedContinuousFunction.norm_coe_le_norm q
    rw [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] at h1
    exact h1.trans ((HolderSpace.norm_toBoundedContinuousFunction_le _).trans hg)
  have hhol_diff : ∀ {g : HolderSpace α (closedBall (0 : E) 1) ℝ}, ‖g‖ ≤ M →
      ∀ q₁ q₂, |g q₁ - g q₂| ≤ M * dist q₁ q₂ ^ (α : ℝ) := fun {g} hg q₁ q₂ => by
    have h1 := g.holderWith_nnnorm.dist_le q₁ q₂
    rw [Real.dist_eq, coe_nnNorm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hg (by positivity))
  have hAp_sum : ∑ i, ∑ j, |A_p i j| ≤ Ndim ^ 4 * M :=
    sum_abs_rotatedMatrix_le Q A0 hM.le fun r s => hhol_abs (ha_bd r s) ⟨p, hp_cl⟩
  have hball_sub : ball (0 : E) R_big ⊆ ball (0 : E) (1 / 2) := Metric.ball_subset_ball hRbig_half
  refine holderOnWith_of_norm_sub_le (by positivity) fun y hy z hz => ?_
  rw [Real.norm_eq_abs]
  have hyn : ‖y‖ < R_big := mem_ball_zero_iff.1 hy.2
  have hzn : ‖z‖ < R_big := mem_ball_zero_iff.1 hz.2
  have hyn_half : ‖y‖ ≤ 1 / 2 := hyn.le.trans hRbig_half
  have hzn_half : ‖z‖ ≤ 1 / 2 := hzn.le.trans hRbig_half
  have hyz_le2 : ‖y - z‖ ≤ 2 := (norm_sub_le y z).trans (by linarith only [hyn_half, hzn_half])
  set d : ℝ := ‖y - z‖ ^ (α : ℝ)
  have hd_nn : 0 ≤ d := by positivity
  have hyz_le_2d : ‖y - z‖ ≤ 2 * d := le_two_mul_rpow_of_le_two (norm_nonneg _) hyz_le2 hα1.le
  have hΦ_diff : ‖ballFlatten y - ballFlatten z‖ ≤ 2 * ‖y - z‖ :=
    norm_ballFlatten_sub_le hyn_half hzn_half
  let qpt : E → closedBall (0 : E) 1 := fun w => projClosedBall (Q.symm (ballFlatten w))
  have hq_mem : ∀ w ∈ upperHalfSpace n ∩ ball (0 : E) R_big,
      (qpt w : E) = Q.symm (ballFlatten w) := fun w hw => by
    have hwb : ballFlatten w ∈ ball (0 : E) 1 := ballFlatten_mapsTo_ball ⟨hw.1, hball_sub hw.2⟩
    have hqb : Q.symm (ballFlatten w) ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, Q.symm.norm_map]; exact (mem_ball_zero_iff.1 hwb).le
    exact projClosedBallVal_of_mem hqb
  have hq_dist : dist (qpt y) (qpt z) ≤ 2 * ‖y - z‖ := by
    rw [Subtype.dist_eq, hq_mem y hy, hq_mem z hz, dist_eq_norm, ← map_sub, Q.symm.norm_map]
    exact hΦ_diff
  have hq_pow : dist (qpt y) (qpt z) ^ (α : ℝ) ≤ 2 * d :=
    (Real.rpow_le_rpow dist_nonneg hq_dist α.coe_nonneg).trans
      (rpow_two_mul_le hα1.le (norm_nonneg _))
  have hqp_dist : dist (⟨p, hp_cl⟩ : closedBall (0 : E) 1) (qpt y) ≤ 2 * R_big := by
    simp only [Subtype.dist_eq, hq_mem y hy, dist_eq_norm]
    rw [← hQsymm_e0, ← map_sub, Q.symm.norm_map, e0, ← ballFlatten_zero (n := n)]
    calc ‖ballFlatten (0 : E) - ballFlatten y‖ ≤ 2 * ‖(0 : E) - y‖ :=
          norm_ballFlatten_sub_le (by simp) hyn_half
      _ = 2 * ‖y‖ := by simp
      _ ≤ 2 * R_big := by linarith only [hyn]
  let E1 : E → E →L[ℝ] E := fun w =>
    (flattenPAdj w - ContinuousLinearMap.id ℝ E).comp
      ((rotHess Q u0 (ballFlatten w)).comp (flattenP w)) +
    (rotHess Q u0 (ballFlatten w)).comp (flattenP w - ContinuousLinearMap.id ℝ E)
  let E2 : E → E →L[ℝ] E := fun w => -⟪rotGrad Q u0 (ballFlatten w), e0 n⟫_ℝ • flattenHessPhi w
  have hHv_split : ∀ w, flatHess Q u0 w = rotHess Q u0 (ballFlatten w) + E1 w + E2 w := fun w => by
    refine ContinuousLinearMap.ext fun ξ => ?_
    simp only [flatHess, E1, E2, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, neg_smul, neg_apply, smul_apply, map_sub]
    abel
  have hHrot_hol : ‖rotHess Q u0 (ballFlatten y) - rotHess Q u0 (ballFlatten z)‖ ≤ 2 * H₂ * d := by
    rw [rotHess_sub_norm, u0.extendSecondFDeriv_eq, u0.extendSecondFDeriv_eq, ← dist_eq_norm]
    calc dist (u0.secondFDeriv (qpt y)) (u0.secondFDeriv (qpt z))
        ≤ H₂ * dist (qpt y) (qpt z) ^ (α : ℝ) := u0.secondFDeriv.holderWith.dist_le _ _
      _ ≤ H₂ * (2 * d) := mul_le_mul_of_nonneg_left hq_pow hH2
      _ = 2 * H₂ * d := by ring
  have hP_lip_d : ‖flattenP y - flattenP z‖ ≤ 8 * d :=
    (norm_flattenP_sub_le hyn_half hzn_half).trans (by linarith only [hyz_le_2d])
  have hPAdj_lip_d : ‖flattenPAdj y - flattenPAdj z‖ ≤ 8 * d :=
    (norm_flattenPAdj_sub_le hyn_half hzn_half).trans (by linarith only [hyz_le_2d])
  have hE1_diff : ‖E1 y - E1 z‖ ≤ (12 * R_big ^ (α : ℝ) * H₂ + 32 * M₂) * d := by
    have hHP_diff : ‖(rotHess Q u0 (ballFlatten y)).comp (flattenP y) -
        (rotHess Q u0 (ballFlatten z)).comp (flattenP z)‖ ≤ (4 * H₂ + 8 * M₂) * d := by
      have h := norm_sub_comp_clm_le (A := fun w => rotHess Q u0 (ballFlatten w)) (B := flattenP)
        (rotHess_norm_le Q u0 _) (norm_flattenP_le hzn_half) hHrot_hol hP_lip_d
      linarith only [h]
    have hHP_bd : ‖(rotHess Q u0 (ballFlatten z)).comp (flattenP z)‖ ≤ 2 * M₂ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (rotHess_norm_le Q u0 _) (norm_flattenP_le hzn_half)
          (norm_nonneg _) hM2).trans_eq (by ring))
    have hPAdj_id_y : ‖flattenPAdj y - ContinuousLinearMap.id ℝ E‖ ≤ 2 * R_big :=
      (norm_flattenPAdj_sub_id_le hyn_half).trans (by linarith only [hyn])
    have hP_id_z : ‖flattenP z - ContinuousLinearMap.id ℝ E‖ ≤ 2 * R_big :=
      (norm_flattenP_sub_id_le hzn_half).trans (by linarith only [hzn])
    have hPAdj_id_diff : ‖(flattenPAdj y - ContinuousLinearMap.id ℝ E) -
        (flattenPAdj z - ContinuousLinearMap.id ℝ E)‖ ≤ 8 * d := by
      simpa only [sub_sub_sub_cancel_right] using hPAdj_lip_d
    have hP_id_diff : ‖(flattenP y - ContinuousLinearMap.id ℝ E) -
        (flattenP z - ContinuousLinearMap.id ℝ E)‖ ≤ 8 * d := by
      simpa only [sub_sub_sub_cancel_right] using hP_lip_d
    have ht1 := norm_sub_comp_clm_le
      (A := fun w => flattenPAdj w - ContinuousLinearMap.id ℝ E)
      (B := fun w => (rotHess Q u0 (ballFlatten w)).comp (flattenP w))
      hPAdj_id_y hHP_bd hPAdj_id_diff hHP_diff
    have ht2 := norm_sub_comp_clm_le (A := fun w => rotHess Q u0 (ballFlatten w))
      (B := fun w => flattenP w - ContinuousLinearMap.id ℝ E)
      (rotHess_norm_le Q u0 _) hP_id_z hHrot_hol hP_id_diff
    have hR_le_pow : R_big ≤ R_big ^ (α : ℝ) := by
      conv_lhs => rw [← Real.rpow_one R_big]
      exact Real.rpow_le_rpow_of_exponent_ge hRbig_pos (by linarith only [hRbig_half])
        (by exact_mod_cast hα1.le)
    have hsplit : E1 y - E1 z =
        ((flattenPAdj y - ContinuousLinearMap.id ℝ E).comp
            ((rotHess Q u0 (ballFlatten y)).comp (flattenP y)) -
          (flattenPAdj z - ContinuousLinearMap.id ℝ E).comp
            ((rotHess Q u0 (ballFlatten z)).comp (flattenP z))) +
        ((rotHess Q u0 (ballFlatten y)).comp (flattenP y - ContinuousLinearMap.id ℝ E) -
          (rotHess Q u0 (ballFlatten z)).comp (flattenP z - ContinuousLinearMap.id ℝ E)) := by
      simp only [E1]; abel
    rw [hsplit]
    have hcomb : (2 * R_big * (4 * H₂ + 8 * M₂) + 8 * (2 * M₂)) +
        (M₂ * 8 + 2 * H₂ * (2 * R_big)) ≤ 12 * R_big ^ (α : ℝ) * H₂ + 32 * M₂ := by
      have h1 := mul_le_mul_of_nonneg_right hR_le_pow hH2
      have h2 := mul_le_mul_of_nonneg_right hRbig_half hM2; linarith only [h1, h2]
    exact (norm_add_le _ _).trans <| (add_le_add ht1 ht2).trans <| by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right hcomb hd_nn
  have hE2_diff : ‖E2 y - E2 z‖ ≤ (48 * M₁ + 16 * M₂) * d := by
    have hG_bd : |⟪rotGrad Q u0 (ballFlatten y), e0 n⟫_ℝ| ≤ M₁ :=
      (abs_real_inner_le_norm _ _).trans (by rw [norm_e0, mul_one]; exact rotGrad_norm_le Q u0 _)
    have hG_d : |⟪rotGrad Q u0 (ballFlatten y), e0 n⟫_ℝ -
        ⟪rotGrad Q u0 (ballFlatten z), e0 n⟫_ℝ| ≤ 4 * M₂ * d := by
      rw [← inner_sub_left]
      calc |⟪rotGrad Q u0 (ballFlatten y) - rotGrad Q u0 (ballFlatten z), e0 n⟫_ℝ|
          ≤ ‖rotGrad Q u0 (ballFlatten y) - rotGrad Q u0 (ballFlatten z)‖ * ‖e0 n‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ M₂ * ‖ballFlatten y - ballFlatten z‖ := by
            rw [norm_e0, mul_one]; exact rotGrad_lip Q u0 _ _
        _ ≤ M₂ * (2 * ‖y - z‖) := mul_le_mul_of_nonneg_left hΦ_diff hM2
        _ ≤ M₂ * (2 * (2 * d)) := mul_le_mul_of_nonneg_left (by linarith only [hyz_le_2d]) hM2
        _ = 4 * M₂ * d := by ring
    have hHp_d : ‖flattenHessPhi y - flattenHessPhi z‖ ≤ 48 * d :=
      (norm_flattenHessPhi_sub_le hyn_half hzn_half).trans (by linarith only [hyz_le_2d])
    have hneg := norm_sub_smul_le (f := fun w => ⟪rotGrad Q u0 (ballFlatten w), e0 n⟫_ℝ)
      (g := flattenHessPhi) hG_bd (norm_flattenHessPhi_le hzn_half) hG_d hHp_d
    have hEq : E2 y - E2 z = -(⟪rotGrad Q u0 (ballFlatten y), e0 n⟫_ℝ • flattenHessPhi y -
        ⟪rotGrad Q u0 (ballFlatten z), e0 n⟫_ℝ • flattenHessPhi z) := by
      simp only [E2, neg_smul]; abel
    rw [hEq, norm_neg]; linarith only [hneg]
  have hHrot_pde : ∀ w ∈ upperHalfSpace n ∩ ball (0 : E) R_big,
      ∑ i, ∑ j, A_p i j *
        ⟪rotHess Q u0 (ballFlatten w) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      (∑ r, ∑ s, (a r s ⟨p, hp_cl⟩ - a r s (qpt w)) *
        u0.secondFDeriv (qpt w) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)) +
      f (qpt w) -
      (∑ r, b r (qpt w) * u0.fderivBCF (qpt w) (EuclideanSpace.single r 1)) -
      c (qpt w) * u0 (qpt w) := fun w hw => by
    rw [sum_rotatedMatrix_inner]
    have hterm : ∀ r s,
        ⟪rotHess Q u0 (ballFlatten w) (Q (EuclideanSpace.single r 1)),
          Q (EuclideanSpace.single s 1)⟫_ℝ =
        u0.secondFDeriv (qpt w) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) :=
      fun r s => by
        rw [rotHess_inner, Q.symm_apply_apply, Q.symm_apply_apply, u0.extendSecondFDeriv_eq]
    simp_rw [hterm]
    have hf_eq := (hf_eq_all (qpt w)).symm
    change ∑ r, ∑ s, a r s ⟨p, hp_cl⟩ *
        u0.secondFDeriv (qpt w) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) = _
    have hsub_sum :
        ∑ r, ∑ s, (a r s ⟨p, hp_cl⟩ - a r s (qpt w)) *
          u0.secondFDeriv (qpt w) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) =
        (∑ r, ∑ s, a r s ⟨p, hp_cl⟩ *
          u0.secondFDeriv (qpt w) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)) -
        (∑ r, ∑ s, a r s (qpt w) *
          u0.secondFDeriv (qpt w) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    linarith only [hf_eq, hsub_sum]
  have hf_diff : |f (qpt y) - f (qpt z)| ≤ 2 * F * d := by
    have h1 := f.holderWith_nnnorm.dist_le (qpt y) (qpt z)
    rw [Real.dist_eq, coe_nnNorm] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hq_pow hF0).trans_eq (by ring))
  have hE5_diff : |c (qpt y) * u0 (qpt y) - c (qpt z) * u0 (qpt z)| ≤
      (2 * M * M₀ + 4 * M * M₁) * d := by
    have hc_d : |c (qpt y) - c (qpt z)| ≤ 2 * M * d :=
      (hhol_diff hc_bd _ _).trans ((mul_le_mul_of_nonneg_left hq_pow hM.le).trans_eq (by ring))
    have hu_bd' : |u0 (qpt z)| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using u0.toBCF.norm_coe_le_norm (qpt z)
    have hu_d : |u0 (qpt y) - u0 (qpt z)| ≤ 4 * M₁ * d := by
      have h1 := u0.lipschitzWith_toBCF.dist_le_mul (qpt y) (qpt z)
      rw [coe_nnNorm, Real.dist_eq] at h1
      calc |u0 (qpt y) - u0 (qpt z)| ≤ M₁ * dist (qpt y) (qpt z) := h1
        _ ≤ M₁ * (2 * ‖y - z‖) := mul_le_mul_of_nonneg_left hq_dist hM1
        _ ≤ M₁ * (2 * (2 * d)) := mul_le_mul_of_nonneg_left (by linarith only [hyz_le_2d]) hM1
        _ = 4 * M₁ * d := by ring
    have h := abs_sub_mul_le (f := fun w => c (qpt w)) (g := fun w => u0 (qpt w))
      (hhol_abs hc_bd (qpt y)) hu_bd' hc_d hu_d
    linarith only [h]
  have hE4_diff : |(∑ r, b r (qpt y) * u0.fderivBCF (qpt y) (EuclideanSpace.single r 1)) -
      (∑ r, b r (qpt z) * u0.fderivBCF (qpt z) (EuclideanSpace.single r 1))| ≤
      Ndim * (4 * M * M₂ + 2 * M * M₁) * d := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin (n + 1), |b r (qpt y) * u0.fderivBCF (qpt y) (EuclideanSpace.single r 1) -
          b r (qpt z) * u0.fderivBCF (qpt z) (EuclideanSpace.single r 1)|
        ≤ ∑ _r : Fin (n + 1), (4 * M * M₂ + 2 * M * M₁) * d := Finset.sum_le_sum fun r _ => by
          have hb_d : |b r (qpt y) - b r (qpt z)| ≤ 2 * M * d :=
            (hhol_diff (hb_bd r) _ _).trans
              ((mul_le_mul_of_nonneg_left hq_pow hM.le).trans_eq (by ring))
          have hDu_bd' : |u0.fderivBCF (qpt z) (EuclideanSpace.single r 1)| ≤ M₁ := by
            have h1 := (u0.fderivBCF (qpt z)).le_opNorm (EuclideanSpace.single r 1)
            rw [Real.norm_eq_abs, norm_single_one r, mul_one] at h1
            exact h1.trans (u0.fderivBCF.norm_coe_le_norm _)
          have hDu_d : |u0.fderivBCF (qpt y) (EuclideanSpace.single r 1) -
              u0.fderivBCF (qpt z) (EuclideanSpace.single r 1)| ≤ 4 * M₂ * d := by
            have h1 : |u0.fderivBCF (qpt y) (EuclideanSpace.single r 1) -
                u0.fderivBCF (qpt z) (EuclideanSpace.single r 1)| ≤
                ‖u0.fderivBCF (qpt y) - u0.fderivBCF (qpt z)‖ := by
              simpa using (u0.fderivBCF (qpt y) - u0.fderivBCF (qpt z)).le_opNorm
                (EuclideanSpace.single r 1)
            have h2 := u0.lipschitzWith_fderivBCF.dist_le_mul (qpt y) (qpt z)
            rw [coe_nnNorm, dist_eq_norm] at h2
            calc |u0.fderivBCF (qpt y) (EuclideanSpace.single r 1) -
                  u0.fderivBCF (qpt z) (EuclideanSpace.single r 1)|
                ≤ M₂ * dist (qpt y) (qpt z) := h1.trans h2
              _ ≤ M₂ * (2 * ‖y - z‖) := mul_le_mul_of_nonneg_left hq_dist hM2
              _ ≤ M₂ * (2 * (2 * d)) := mul_le_mul_of_nonneg_left (by linarith only [hyz_le_2d]) hM2
              _ = 4 * M₂ * d := by ring
          have h := abs_sub_mul_le (f := fun w => b r (qpt w))
            (g := fun w => u0.fderivBCF (qpt w) (EuclideanSpace.single r 1))
            (hhol_abs (hb_bd r) (qpt y)) hDu_bd' hb_d hDu_d
          linarith only [h]
      _ = Ndim * (4 * M * M₂ + 2 * M * M₁) * d := by simp [Ndim]; ring
  have hE3_diff : |(∑ r, ∑ s, (a r s ⟨p, hp_cl⟩ - a r s (qpt y)) *
          u0.secondFDeriv (qpt y) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)) -
        (∑ r, ∑ s, (a r s ⟨p, hp_cl⟩ - a r s (qpt z)) *
          u0.secondFDeriv (qpt z) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1))| ≤
      (4 * Ndim ^ 2 * M * R_big ^ (α : ℝ) * H₂ + 2 * Ndim ^ 2 * M * M₂) * d := by
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin (n + 1), |∑ s : Fin (n + 1),
          ((a r s ⟨p, hp_cl⟩ - a r s (qpt y)) *
            u0.secondFDeriv (qpt y) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) -
          (a r s ⟨p, hp_cl⟩ - a r s (qpt z)) *
            u0.secondFDeriv (qpt z) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1))|
        ≤ ∑ _r : Fin (n + 1), ∑ _s : Fin (n + 1),
            (4 * M * R_big ^ (α : ℝ) * H₂ + 2 * M * M₂) * d :=
          Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun s _ => by
              have ha_sm : |a r s ⟨p, hp_cl⟩ - a r s (qpt y)| ≤ 2 * M * R_big ^ (α : ℝ) :=
                (hhol_diff (ha_bd r s) _ _).trans
                  ((mul_le_mul_of_nonneg_left
                    ((Real.rpow_le_rpow dist_nonneg hqp_dist α.coe_nonneg).trans
                      (rpow_two_mul_le hα1.le hRbig_pos.le)) hM.le).trans_eq (by ring))
              have ha_d : |(a r s ⟨p, hp_cl⟩ - a r s (qpt y)) -
                  (a r s ⟨p, hp_cl⟩ - a r s (qpt z))| ≤ 2 * M * d := by
                rw [show (a r s ⟨p, hp_cl⟩ - a r s (qpt y)) -
                    (a r s ⟨p, hp_cl⟩ - a r s (qpt z)) = a r s (qpt z) - a r s (qpt y) by ring,
                  abs_sub_comm]
                exact (hhol_diff (ha_bd r s) _ _).trans
                  ((mul_le_mul_of_nonneg_left hq_pow hM.le).trans_eq (by ring))
              have hD2_bd' : |u0.secondFDeriv (qpt z) (EuclideanSpace.single r 1)
                  (EuclideanSpace.single s 1)| ≤ M₂ := by
                have h1 := (u0.secondFDeriv (qpt z)).le_opNorm₂
                  (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)
                rw [norm_single_one r, norm_single_one s, mul_one, mul_one, Real.norm_eq_abs] at h1
                refine h1.trans ?_
                rw [← HolderSpace.toBoundedContinuousFunction_apply]
                exact u0.secondFDeriv.toBoundedContinuousFunction.norm_coe_le_norm _
              have hD2_d : |u0.secondFDeriv (qpt y) (EuclideanSpace.single r 1)
                    (EuclideanSpace.single s 1) -
                  u0.secondFDeriv (qpt z) (EuclideanSpace.single r 1)
                    (EuclideanSpace.single s 1)| ≤ 2 * H₂ * d := by
                have h1 : |u0.secondFDeriv (qpt y) (EuclideanSpace.single r 1)
                      (EuclideanSpace.single s 1) -
                    u0.secondFDeriv (qpt z) (EuclideanSpace.single r 1)
                      (EuclideanSpace.single s 1)| ≤
                    ‖u0.secondFDeriv (qpt y) - u0.secondFDeriv (qpt z)‖ := by
                  simpa using (u0.secondFDeriv (qpt y) - u0.secondFDeriv (qpt z)).le_opNorm₂
                    (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)
                have h2 := u0.secondFDeriv.holderWith.dist_le (qpt y) (qpt z)
                rw [dist_eq_norm] at h2
                exact (h1.trans h2).trans
                  ((mul_le_mul_of_nonneg_left hq_pow hH2).trans_eq (by ring))
              have h := abs_sub_mul_le (f := fun w => a r s ⟨p, hp_cl⟩ - a r s (qpt w))
                (g := fun w => u0.secondFDeriv (qpt w) (EuclideanSpace.single r 1)
                  (EuclideanSpace.single s 1)) ha_sm hD2_bd' ha_d hD2_d
              linarith only [h]
      _ = (4 * Ndim ^ 2 * M * R_big ^ (α : ℝ) * H₂ + 2 * Ndim ^ 2 * M * M₂) * d := by
          simp [Ndim, sq]; ring
  have hpair_op : ∀ (S : E → E →L[ℝ] E) {C_S : ℝ}, 0 ≤ C_S → ‖S y - S z‖ ≤ C_S * d →
      |(∑ i, ∑ j, A_p i j * ⟪S y (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) -
       (∑ i, ∑ j, A_p i j * ⟪S z (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)| ≤
      (Ndim ^ 4 * M * C_S) * d := fun S C_S hCS hSd => by
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub, ← inner_sub_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∑ i : Fin (n + 1), |∑ j : Fin (n + 1), A_p i j *
          ⟪S y (EuclideanSpace.single i 1) - S z (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ| ≤
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |A_p i j|) * (C_S * d) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |⟪S y (EuclideanSpace.single i 1) - S z (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ|
          ≤ ‖(S y - S z) (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖S y - S z‖ := by
            rw [norm_single_one j, mul_one]
            simpa using (S y - S z).le_opNorm (EuclideanSpace.single i 1)
        _ ≤ C_S * d := hSd
    exact hstep.trans ((mul_le_mul_of_nonneg_right hAp_sum (by positivity)).trans_eq (by ring))
  have hE1_pair := hpair_op E1 (by positivity) hE1_diff
  have hE2_pair := hpair_op E2 (by positivity) hE2_diff
  have hsum_split : ∀ w,
      (∑ i, ∑ j, A_p i j * ⟪flatHess Q u0 w (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ) =
      (∑ i, ∑ j, A_p i j * ⟪rotHess Q u0 (ballFlatten w) (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ) +
      (∑ i, ∑ j, A_p i j * ⟪E1 w (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) +
      (∑ i, ∑ j, A_p i j * ⟪E2 w (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) :=
    fun w => by simp only [hHv_split, add_apply, inner_add_left, mul_add, Finset.sum_add_distrib]
  rw [hsum_split y, hsum_split z, hHrot_pde y hy, hHrot_pde z hz]
  have h1_le_N2 : (1 : ℝ) ≤ Ndim ^ 2 := one_le_pow₀ hN1
  have hN2_le : Ndim ^ 2 ≤ Ndim ^ 4 := by
    simpa [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_left h1_le_N2 (sq_nonneg Ndim)
  have hN1_le : Ndim ≤ Ndim ^ 4 :=
    (le_self_pow₀ hN1 (by norm_num : 2 ≠ 0)).trans hN2_le
  have h1_le : (1 : ℝ) ≤ Ndim ^ 4 := h1_le_N2.trans hN2_le
  have hcoeff_H2 : (4 * Ndim ^ 2 * M * R_big ^ (α : ℝ) * H₂ +
      Ndim ^ 4 * M * (12 * R_big ^ (α : ℝ) * H₂)) * d ≤
      (16 * Ndim ^ 4 * M * R_big ^ (α : ℝ) * H₂) * d := by
    have h4 := mul_le_mul_of_nonneg_right hN2_le (by positivity : 0 ≤ M * R_big ^ (α : ℝ) * H₂ * d)
    linarith only [h4]
  have hcoeff_low : (2 * F + 2 * M * M₀ + (4 * M + 2 * Ndim * M + 48 * Ndim ^ 4 * M) * M₁ +
      (4 * Ndim * M + 2 * Ndim ^ 2 * M + 48 * Ndim ^ 4 * M) * M₂) * d ≤
      ((2 + 60 * Ndim ^ 4 * M) * (F + M₀ + M₁ + M₂)) * d := by
    have hM0' : 2 * M * M₀ ≤ 60 * Ndim ^ 4 * M * M₀ := by
      have h0 := mul_le_mul_of_nonneg_right (by linarith only [h1_le] : (2 : ℝ) ≤ 60 * Ndim ^ 4)
        (mul_nonneg hM.le hM0)
      linarith only [h0]
    have hM1' : (4 * M + 2 * Ndim * M + 48 * Ndim ^ 4 * M) * M₁ ≤ 60 * Ndim ^ 4 * M * M₁ :=
      calc (4 * M + 2 * Ndim * M + 48 * Ndim ^ 4 * M) * M₁
          = (4 + 2 * Ndim + 48 * Ndim ^ 4) * (M * M₁) := by ring
        _ ≤ (60 * Ndim ^ 4) * (M * M₁) := mul_le_mul_of_nonneg_right
            (by linarith only [h1_le, hN1_le]) (mul_nonneg hM.le hM1)
        _ = 60 * Ndim ^ 4 * M * M₁ := by ring
    have hM2' : (4 * Ndim * M + 2 * Ndim ^ 2 * M + 48 * Ndim ^ 4 * M) * M₂ ≤
        60 * Ndim ^ 4 * M * M₂ :=
      calc (4 * Ndim * M + 2 * Ndim ^ 2 * M + 48 * Ndim ^ 4 * M) * M₂
          = (4 * Ndim + 2 * Ndim ^ 2 + 48 * Ndim ^ 4) * (M * M₂) := by ring
        _ ≤ (60 * Ndim ^ 4) * (M * M₂) := mul_le_mul_of_nonneg_right
            (by linarith only [h1_le, hN1_le, hN2_le]) (mul_nonneg hM.le hM2)
        _ = 60 * Ndim ^ 4 * M * M₂ := by ring
    have hF' : 0 ≤ 60 * Ndim ^ 4 * M * F := by positivity
    have hex : (2 + 60 * Ndim ^ 4 * M) * (F + M₀ + M₁ + M₂) = 2 * F + 60 * Ndim ^ 4 * M * F +
        2 * M₀ + 60 * Ndim ^ 4 * M * M₀ + 2 * M₁ + 60 * Ndim ^ 4 * M * M₁ + 2 * M₂ +
        60 * Ndim ^ 4 * M * M₂ := by ring
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hM0', hM1', hM2', hF', hex, hM0, hM1, hM2]) hd_nn
  refine (abs_sub_six_le _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith only [hE3_diff, hf_diff, hE4_diff, hE5_diff, hE1_pair, hE2_pair, hcoeff_H2, hcoeff_low]
private theorem flatHess_pullback_bound (hα1 : α < 1) (Q : E ≃ₗᵢ[ℝ] E)
    (u0 : BallC2HolderSpace α n) {p : E} (hQp : Q p = -e0 n)
    {R r K_Hv : ℝ} (hR_half : R ≤ 1 / 2) (hr_le : r ≤ R / 4) (hKHv_nn : 0 ≤ K_Hv)
    (hHv_hol : ∀ y₁ ∈ closedUpperHalfSpace n ∩ closedBall (0 : E) (R / 2),
      ∀ y₂ ∈ closedUpperHalfSpace n ∩ closedBall (0 : E) (R / 2),
        ‖flatHess Q u0 y₁ - flatHess Q u0 y₂‖ ≤ K_Hv * ‖y₁ - y₂‖ ^ (α : ℝ))
    {x₁ x₂ : E} (hx₁ : x₁ ∈ closedBall p r ∩ closedBall (0 : E) 1)
    (hx₂ : x₂ ∈ closedBall p r ∩ closedBall (0 : E) 1) :
    ‖u0.extendSecondFDeriv x₁ - u0.extendSecondFDeriv x₂‖ ≤
      (8 * K_Hv + 896 * ‖u0.fderivBCF‖ +
        288 * ‖u0.secondFDeriv.toBoundedContinuousFunction‖) * ‖x₁ - x₂‖ ^ (α : ℝ) := by
  set M₁ : ℝ := ‖u0.fderivBCF‖; set M₂ : ℝ := ‖u0.secondFDeriv.toBoundedContinuousFunction‖
  have hM1 : 0 ≤ M₁ := norm_nonneg _; have hM2 : 0 ≤ M₂ := norm_nonneg _
  set z₁ : E := Q x₁; set z₂ : E := Q x₂
  set y₁ : E := ballUnflatten z₁; set y₂ : E := ballUnflatten z₂
  have hbu_neg : ballUnflatten (-e0 n) = 0 := by
    change ballUnflatten (-EuclideanSpace.single (0 : Fin (n + 1)) 1) = 0
    rw [← ballFlatten_zero (n := n)]; exact ballUnflatten_ballFlatten (0 : E)
  have hpt : ∀ x ∈ closedBall p r ∩ closedBall (0 : E) 1,
      ‖Q x - (-e0 n)‖ ≤ r ∧
      ballUnflatten (Q x) ∈ closedUpperHalfSpace n ∩ closedBall (0 : E) (R / 2) ∧
      ‖ballUnflatten (Q x)‖ ≤ 1 / 2 := fun x hx => by
    have hzd : ‖Q x - (-e0 n)‖ ≤ r := by
      rw [← hQp, ← map_sub, Q.norm_map]; exact mem_closedBall_iff_norm.1 hx.1
    have hyn : ‖ballUnflatten (Q x)‖ ≤ R / 2 := by
      have h1 := norm_ballUnflatten_sub_le (x := Q x) (x' := -e0 n)
        (hzd.trans (by linarith only [hr_le, hR_half])) (by simp)
      rw [hbu_neg, sub_zero] at h1; linarith only [h1, hzd, hr_le]
    refine ⟨hzd, ⟨ballUnflatten_mapsTo_closedUpperHalfSpace ?_, mem_closedBall_zero_iff.2 hyn⟩,
      hyn.trans (by linarith only [hR_half])⟩
    rw [mem_closedBall_zero_iff, Q.norm_map]; exact mem_closedBall_zero_iff.1 hx.2
  obtain ⟨hz1_dist, hy1_mem, hy1_half⟩ := hpt x₁ hx₁
  obtain ⟨hz2_dist, hy2_mem, hy2_half⟩ := hpt x₂ hx₂
  have hy12_lip : ‖y₁ - y₂‖ ≤ 2 * ‖x₁ - x₂‖ := by
    have h := norm_ballUnflatten_sub_le
      (hz1_dist.trans (by linarith only [hr_le, hR_half]))
      (hz2_dist.trans (by linarith only [hr_le, hR_half]))
    simpa only [z₁, z₂, ← map_sub, Q.norm_map] using h
  set dx : ℝ := ‖x₁ - x₂‖ ^ (α : ℝ)
  have hdx_nn : 0 ≤ dx := by positivity
  have hx12_le2 : ‖x₁ - x₂‖ ≤ 2 := (norm_sub_le x₁ x₂).trans
    (by linarith only [mem_closedBall_zero_iff.1 hx₁.2, mem_closedBall_zero_iff.1 hx₂.2])
  have hx12_le_2d : ‖x₁ - x₂‖ ≤ 2 * dx := le_two_mul_rpow_of_le_two (norm_nonneg _) hx12_le2 hα1.le
  have hy12_pow : ‖y₁ - y₂‖ ^ (α : ℝ) ≤ 2 * dx :=
    (Real.rpow_le_rpow (norm_nonneg _) hy12_lip α.coe_nonneg).trans
      (rpow_two_mul_le hα1.le (norm_nonneg _))
  have hHv_12 : ‖flatHess Q u0 y₁ - flatHess Q u0 y₂‖ ≤ 2 * K_Hv * dx :=
    (hHv_hol y₁ hy1_mem y₂ hy2_mem).trans
      ((mul_le_mul_of_nonneg_left hy12_pow hKHv_nn).trans_eq (by ring))
  let W : E → E →L[ℝ] E := fun y =>
    flatHess Q u0 y + ⟪rotGrad Q u0 (ballFlatten y), e0 n⟫_ℝ • flattenHessPhi y
  have hHrot_pull : ∀ w : E,
      rotHess Q u0 (ballFlatten w) = (flattenPInvAdj w).comp ((W w).comp (flattenPInv w)) :=
    fun w => by
      ext ξ
      have hW : W w = (flattenPAdj w).comp ((rotHess Q u0 (ballFlatten w)).comp (flattenP w)) := by
        simp only [W, flatHess, sub_add_cancel]
      simp only [hW, ContinuousLinearMap.comp_apply, flattenP_flattenPInv,
        flattenPInvAdj_flattenPAdj]
  have hW_bd : ∀ w, ‖w‖ ≤ 1 / 2 → ‖W w‖ ≤ 8 * M₁ + 4 * M₂ := fun w hw => by
    rw [show W w = (flattenPAdj w).comp ((rotHess Q u0 (ballFlatten w)).comp (flattenP w)) by
      simp only [W, flatHess, sub_add_cancel]]
    have h1 : ‖(flattenPAdj w).comp ((rotHess Q u0 (ballFlatten w)).comp (flattenP w))‖ ≤ 4 * M₂ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (norm_flattenPAdj_le hw) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (rotHess_norm_le Q u0 _) (norm_flattenP_le hw) (norm_nonneg _) hM2))
          (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    linarith only [h1, hM1]
  have hW_diff : ‖W y₁ - W y₂‖ ≤ (2 * K_Hv + 96 * M₁ + 8 * M₂) * dx := by
    have hG_bd : |⟪rotGrad Q u0 (ballFlatten y₁), e0 n⟫_ℝ| ≤ M₁ :=
      (abs_real_inner_le_norm _ _).trans (by rw [norm_e0, mul_one]; exact rotGrad_norm_le Q u0 _)
    have hG_dx : |⟪rotGrad Q u0 (ballFlatten y₁), e0 n⟫_ℝ -
        ⟪rotGrad Q u0 (ballFlatten y₂), e0 n⟫_ℝ| ≤ 2 * M₂ * dx := by
      rw [ballFlatten_ballUnflatten, ballFlatten_ballUnflatten, ← inner_sub_left]
      calc |⟪rotGrad Q u0 z₁ - rotGrad Q u0 z₂, e0 n⟫_ℝ|
          ≤ ‖rotGrad Q u0 z₁ - rotGrad Q u0 z₂‖ * ‖e0 n‖ := abs_real_inner_le_norm _ _
        _ ≤ M₂ * ‖z₁ - z₂‖ := by rw [norm_e0, mul_one]; exact rotGrad_lip Q u0 _ _
        _ = M₂ * ‖x₁ - x₂‖ := by simp only [z₁, z₂, ← map_sub, Q.norm_map]
        _ ≤ M₂ * (2 * dx) := mul_le_mul_of_nonneg_left hx12_le_2d hM2
        _ = 2 * M₂ * dx := by ring
    have hHp_dx : ‖flattenHessPhi y₁ - flattenHessPhi y₂‖ ≤ 96 * dx :=
      (norm_flattenHessPhi_sub_le hy1_half hy2_half).trans (by linarith only [hy12_lip, hx12_le_2d])
    have hsm := norm_sub_smul_le (f := fun w => ⟪rotGrad Q u0 (ballFlatten w), e0 n⟫_ℝ)
      (g := flattenHessPhi) hG_bd (norm_flattenHessPhi_le hy2_half) hG_dx hHp_dx
    have hsplit : W y₁ - W y₂ = (flatHess Q u0 y₁ - flatHess Q u0 y₂) +
        (⟪rotGrad Q u0 (ballFlatten y₁), e0 n⟫_ℝ • flattenHessPhi y₁ -
          ⟪rotGrad Q u0 (ballFlatten y₂), e0 n⟫_ℝ • flattenHessPhi y₂) := by simp only [W]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith only [hHv_12, hsm])
  have hPInv_dx : ‖flattenPInv y₁ - flattenPInv y₂‖ ≤ 16 * dx :=
    (norm_flattenPInv_sub_le hy1_half hy2_half).trans (by linarith only [hy12_lip, hx12_le_2d])
  have hPInvAdj_dx : ‖flattenPInvAdj y₁ - flattenPInvAdj y₂‖ ≤ 16 * dx :=
    (norm_flattenPInvAdj_sub_le hy1_half hy2_half).trans (by linarith only [hy12_lip, hx12_le_2d])
  have hWP_diff : ‖(W y₁).comp (flattenPInv y₁) - (W y₂).comp (flattenPInv y₂)‖ ≤
      (4 * K_Hv + 320 * M₁ + 80 * M₂) * dx := by
    have h := norm_sub_comp_clm_le (A := W) (B := flattenPInv)
      (hW_bd y₁ hy1_half) (norm_flattenPInv_le hy2_half) hW_diff hPInv_dx
    linarith only [h]
  have hWP_bd : ‖(W y₂).comp (flattenPInv y₂)‖ ≤ 16 * M₁ + 8 * M₂ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hW_bd y₂ hy2_half) (norm_flattenPInv_le hy2_half)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hfinal := norm_sub_comp_clm_le (A := flattenPInvAdj)
    (B := fun w => (W w).comp (flattenPInv w))
    (norm_flattenPInvAdj_le hy1_half) hWP_bd hPInvAdj_dx hWP_diff
  have hLHS : ‖u0.extendSecondFDeriv x₁ - u0.extendSecondFDeriv x₂‖ =
      ‖(flattenPInvAdj y₁).comp ((W y₁).comp (flattenPInv y₁)) -
        (flattenPInvAdj y₂).comp ((W y₂).comp (flattenPInv y₂))‖ := by
    rw [← hHrot_pull y₁, ← hHrot_pull y₂, ballFlatten_ballUnflatten, ballFlatten_ballUnflatten,
      rotHess_sub_norm, Q.symm_apply_apply, Q.symm_apply_apply]
  rw [hLHS]; exact hfinal.trans_eq (by ring)
private theorem flatHess_halfSpace_data (Q : E ≃ₗᵢ[ℝ] E) (u : BallC2ZeroHolderSpace α n)
    {R_big : ℝ} (hRbig_half : R_big ≤ 1 / 2) :
    ContinuousOn (fun y => u.toBallC2.extend (Q.symm (ballFlatten y)))
      (closedUpperHalfSpace n ∩ ball (0 : E) R_big) ∧
    ContinuousOn (fun y => flattenPAdj y (rotGrad Q u.toBallC2 (ballFlatten y)))
      (closedUpperHalfSpace n ∩ ball (0 : E) R_big) ∧
    ContinuousOn (flatHess Q u.toBallC2) (closedUpperHalfSpace n ∩ ball (0 : E) R_big) ∧
    (∀ y ∈ boundaryHyperplane n ∩ ball (0 : E) R_big,
      u.toBallC2.extend (Q.symm (ballFlatten y)) = 0) ∧
    (∀ y ∈ upperHalfSpace n ∩ ball (0 : E) R_big,
      HasFDerivAt (fun y => u.toBallC2.extend (Q.symm (ballFlatten y)))
        (innerSL ℝ (flattenPAdj y (rotGrad Q u.toBallC2 (ballFlatten y)))) y) ∧
    (∀ y ∈ upperHalfSpace n ∩ ball (0 : E) R_big,
      HasFDerivAt (fun y => flattenPAdj y (rotGrad Q u.toBallC2 (ballFlatten y)))
        (flatHess Q u.toBallC2 y) y) ∧
    (∀ y ∈ closedUpperHalfSpace n ∩ ball (0 : E) R_big,
      ‖flatHess Q u.toBallC2 y‖ ≤
        4 * (‖u.toBallC2.fderivBCF‖ + ‖u.toBallC2.secondFDeriv.toBoundedContinuousFunction‖)) := by
  set u0 := u.toBallC2; set R_riesz := (InnerProductSpace.toDual ℝ E).symm
  have hball_sub : ball (0 : E) R_big ⊆ ball (0 : E) (1 / 2) := Metric.ball_subset_ball hRbig_half
  have hflat_cont : ContinuousOn (ballFlatten (n := n)) (ball (0 : E) R_big) :=
    (contDiffOn_ballFlatten.continuousOn).mono
      (hball_sub.trans (Metric.ball_subset_ball (by norm_num)))
  have hP_cont : ContinuousOn (flattenP (n := n)) (ball (0 : E) R_big) :=
    continuousOn_of_lip_ball hRbig_half (by norm_num) (fun _ _ => norm_flattenP_sub_le)
  have hPAdj_cont : ContinuousOn (flattenPAdj (n := n)) (ball (0 : E) R_big) :=
    continuousOn_of_lip_ball hRbig_half (by norm_num) (fun _ _ => norm_flattenPAdj_sub_le)
  have hHessPhi_cont : ContinuousOn (flattenHessPhi (n := n)) (ball (0 : E) R_big) :=
    continuousOn_of_lip_ball hRbig_half (by norm_num) (fun _ _ => norm_flattenHessPhi_sub_le)
  have hG_rot_cont : Continuous (rotGrad Q u0) :=
    Q.continuous.comp (R_riesz.continuous.comp (u0.continuous_extendFDeriv.comp Q.symm.continuous))
  have hH_rot_cont : Continuous (rotHess Q u0) :=
    (ContinuousLinearMap.compL ℝ E E E Q.toContinuousLinearMap).continuous.comp <|
      ((ContinuousLinearMap.compL ℝ E E E).flip Q.symm.toContinuousLinearMap).continuous.comp <|
        (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E R_riesz.toContinuousLinearMap).continuous.comp
          (u0.continuous_extendSecondFDeriv.comp Q.symm.continuous)
  refine ⟨((u0.continuous_extend.comp Q.symm.continuous).comp_continuousOn hflat_cont).mono
      Set.inter_subset_right,
    (hPAdj_cont.clm_apply (hG_rot_cont.comp_continuousOn hflat_cont)).mono Set.inter_subset_right,
    ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hcomp1 : ContinuousOn (fun y => (rotHess Q u0 (ballFlatten y)).comp (flattenP y))
        (ball (0 : E) R_big) :=
      ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn
        (hH_rot_cont.comp_continuousOn hflat_cont)).clm_apply hP_cont
    have hcomp2 : ContinuousOn
        (fun y => (flattenPAdj y).comp ((rotHess Q u0 (ballFlatten y)).comp (flattenP y)))
        (ball (0 : E) R_big) :=
      ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hPAdj_cont).clm_apply hcomp1
    have hinner : ContinuousOn (fun y => ⟪rotGrad Q u0 (ballFlatten y), e0 n⟫_ℝ)
        (ball (0 : E) R_big) :=
      (hG_rot_cont.comp_continuousOn hflat_cont).inner continuousOn_const
    exact (hcomp2.sub (hinner.smul hHessPhi_cont)).mono Set.inter_subset_right
  · have hq_norm : ‖Q.symm (ballFlatten y)‖ = 1 := by
      rw [Q.symm.norm_map, ballFlatten_mapsTo_sphere ⟨hy.1, hball_sub hy.2⟩]
    have hq_cl : Q.symm (ballFlatten y) ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, hq_norm]
    rw [u0.extend_of_mem hq_cl]
    exact u.eq_zero_of_norm_eq_one ⟨Q.symm (ballFlatten y), hq_cl⟩ hq_norm
  · have hyn : ‖y‖ < 3 / 4 := (mem_ball_zero_iff.1 (hball_sub hy.2)).trans (by norm_num)
    have hqx : Q.symm (ballFlatten y) ∈ ball (0 : E) 1 := by
      simpa [mem_ball, dist_zero_right] using ballFlatten_mapsTo_ball ⟨hy.1, hball_sub hy.2⟩
    have h1 := ((u0.hasFDerivAt_extend hqx).comp (ballFlatten y)
      Q.symm.toContinuousLinearMap.hasFDerivAt).comp y (hasFDerivAt_ballFlatten hyn)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    change u0.fderivBCF ⟨Q.symm (ballFlatten y), ball_subset_closedBall hqx⟩
      (Q.symm (flattenP y h)) = ⟪flattenPAdj y (rotGrad Q u0 (ballFlatten y)), h⟫_ℝ
    rw [← u0.extendFDeriv_of_mem (ball_subset_closedBall hqx), ← rotGrad_inner Q u0,
      real_inner_comm (flattenP y h) (rotGrad Q u0 (ballFlatten y)), inner_flattenP_eq,
      real_inner_comm]
  · have hyn : ‖y‖ < 3 / 4 := (mem_ball_zero_iff.1 (hball_sub hy.2)).trans (by norm_num)
    have hqx : Q.symm (ballFlatten y) ∈ ball (0 : E) 1 := by
      simpa [mem_ball, dist_zero_right] using ballFlatten_mapsTo_ball ⟨hy.1, hball_sub hy.2⟩
    have hG_diff : HasFDerivAt (rotGrad Q u0) (rotHess Q u0 (ballFlatten y)) (ballFlatten y) := by
      have h1 := ((Q.toContinuousLinearMap.comp R_riesz.toContinuousLinearMap).hasFDerivAt.comp
        (Q.symm (ballFlatten y)) (u0.hasFDerivAt_extendFDeriv hqx)).comp
        (ballFlatten y) Q.symm.toContinuousLinearMap.hasFDerivAt
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
      change Q (R_riesz (u0.secondFDeriv ⟨Q.symm (ballFlatten y), ball_subset_closedBall hqx⟩
        (Q.symm h))) = Q (R_riesz (u0.extendSecondFDeriv (Q.symm (ballFlatten y)) (Q.symm h)))
      rw [u0.extendSecondFDeriv_of_mem (ball_subset_closedBall hqx)]
    exact hasFDerivAt_flattenPAdj_comp hyn hG_diff
  · have hyn : ‖y‖ ≤ 1 / 2 := (mem_ball_zero_iff.1 (hball_sub hy.2)).le
    have h1 : ‖(flattenPAdj y).comp ((rotHess Q u0 (ballFlatten y)).comp (flattenP y))‖ ≤
        4 * ‖u0.secondFDeriv.toBoundedContinuousFunction‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (norm_flattenPAdj_le hyn) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (rotHess_norm_le Q u0 _) (norm_flattenP_le hyn)
            (norm_nonneg _) (norm_nonneg _)))
          (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have h2 : ‖⟪rotGrad Q u0 (ballFlatten y), e0 n⟫_ℝ • flattenHessPhi y‖ ≤ 4 * ‖u0.fderivBCF‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsc : |⟪rotGrad Q u0 (ballFlatten y), e0 n⟫_ℝ| ≤ ‖u0.fderivBCF‖ :=
        (abs_real_inner_le_norm _ _).trans (by rw [norm_e0, mul_one]; exact rotGrad_norm_le Q u0 _)
      exact (mul_le_mul hsc (norm_flattenHessPhi_le hyn) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (by ring)
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
private theorem exists_boundary_patch_constants (hα : 0 < α) {lam M C_HS : ℝ}
    (hlam : 0 < lam) (hM : 0 < M) (hCHS : 0 ≤ C_HS) :
    ∃ Lam κ R_big R r C_low C_bdy : ℝ,
      ((n : ℝ) + 1) ^ 2 * M ≤ Lam ∧ 0 ≤ κ ∧ κ = C_HS * (Lam / lam) ^ (1 + (α : ℝ) / 2) ∧
      0 < R_big ∧ R_big ≤ 1 / 2 ∧ 0 < R ∧ R ≤ 1 / 2 ∧ 0 < r ∧ r ≤ 1 / 8 ∧ r ≤ R / 4 ∧
      4 * √(Lam / lam) * R = R_big ∧
      128 * κ * ((n : ℝ) + 1) ^ 4 * M / lam * R_big ^ (α : ℝ) ≤ 1 / 4 ∧
      0 ≤ C_low ∧ C_low = 2 + 60 * ((n : ℝ) + 1) ^ 4 * M ∧
      0 ≤ C_bdy ∧ C_bdy = 8 * κ * (C_low / lam + 4 * R ^ (-(α : ℝ))) + 896 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let Lam := max lam (((n : ℝ) + 1) ^ 2 * M)
  have hLam_lo : lam ≤ Lam := le_max_left _ _
  have hLam_pos : 0 < Lam := hlam.trans_le hLam_lo
  have hsqrt1 : 1 ≤ √(Lam / lam) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hlam).2 hLam_lo)
  let κ := C_HS * (Lam / lam) ^ (1 + (α : ℝ) / 2)
  have hκ : 0 ≤ κ := mul_nonneg hCHS (Real.rpow_nonneg (div_nonneg hLam_pos.le hlam.le) _)
  let B := max (1 : ℝ) (512 * κ * ((n : ℝ) + 1) ^ 4 * M / lam)
  have hBpos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let R_big := min (1 / 2 : ℝ) (B ^ (-(α : ℝ)⁻¹))
  have hRb_pos : 0 < R_big := lt_min (by norm_num) (Real.rpow_pos_of_pos hBpos _)
  have hRb_half : R_big ≤ 1 / 2 := min_le_left _ _
  have hRb_pow : R_big ^ (α : ℝ) ≤ B⁻¹ :=
    (Real.rpow_le_rpow hRb_pos.le (min_le_right _ _) α.coe_nonneg).trans_eq <| by
      rw [← Real.rpow_mul hBpos.le, neg_mul, inv_mul_cancel₀ (by exact_mod_cast hα.ne'),
        Real.rpow_neg_one]
  let R := R_big / (4 * √(Lam / lam))
  have hden : 0 < 4 * √(Lam / lam) := by linarith only [hsqrt1]
  have hR_pos : 0 < R := div_pos hRb_pos hden
  have hR_le : R ≤ R_big / 4 :=
    div_le_div_of_nonneg_left hRb_pos.le (by norm_num) (by linarith only [hsqrt1])
  let C_low := 2 + 60 * ((n : ℝ) + 1) ^ 4 * M
  have hClow : 0 ≤ C_low := by
    have : 0 ≤ ((n : ℝ) + 1) ^ 4 * M := mul_nonneg (pow_nonneg hN.le 4) hM.le
    linarith only [this]
  let C_bdy := 8 * κ * (C_low / lam + 4 * R ^ (-(α : ℝ))) + 896
  have hCbdy : 0 ≤ C_bdy := by
    have h1 : 0 ≤ C_low / lam + 4 * R ^ (-(α : ℝ)) :=
      add_nonneg (div_nonneg hClow hlam.le)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hR_pos.le _))
    have h2 : 0 ≤ 8 * κ * (C_low / lam + 4 * R ^ (-(α : ℝ))) :=
      mul_nonneg (by linarith only [hκ]) h1
    linarith only [h2]
  have hcoeff : 128 * κ * ((n : ℝ) + 1) ^ 4 * M / lam * R_big ^ (α : ℝ) ≤ 1 / 4 := by
    have hnn : 0 ≤ 128 * κ * ((n : ℝ) + 1) ^ 4 * M / lam :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hκ])
        (pow_nonneg hN.le 4)) hM.le) hlam.le
    have hq : 128 * κ * ((n : ℝ) + 1) ^ 4 * M / lam ≤ B / 4 := by
      have h4 : 128 * κ * ((n : ℝ) + 1) ^ 4 * M / lam =
          (512 * κ * ((n : ℝ) + 1) ^ 4 * M / lam) / 4 := by ring
      rw [h4]; exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
    calc 128 * κ * ((n : ℝ) + 1) ^ 4 * M / lam * R_big ^ (α : ℝ)
        ≤ (128 * κ * ((n : ℝ) + 1) ^ 4 * M / lam) * B⁻¹ := mul_le_mul_of_nonneg_left hRb_pow hnn
      _ ≤ (B / 4) * B⁻¹ := mul_le_mul_of_nonneg_right hq (inv_nonneg.2 hBpos.le)
      _ = 1 / 4 := by rw [div_mul_eq_mul_div, mul_inv_cancel₀ hBpos.ne']
  exact ⟨Lam, κ, R_big, R, R / 4, C_low, C_bdy, le_max_right _ _, hκ, rfl, hRb_pos, hRb_half,
    hR_pos, by linarith only [hR_le, hRb_half], div_pos hR_pos (by norm_num),
    by linarith only [hR_le, hRb_half], le_rfl, mul_div_cancel₀ R_big hden.ne', hcoeff,
    hClow, rfl, hCbdy, rfl⟩
/-- **Uniform boundary patch Schauder estimate on the unit ball.**
There exist `0 < r ≤ 1 / 8` and `C_bdy ≥ 0`, depending ONLY on `(n, α, lam, M)`, such that at
every boundary point `p ∈ sphere 0 1`, for every elliptic operator `(a, b, c)` with bounds
`(lam, M)` and every `u ∈ BallC2ZeroHolderSpace α n`, the second derivative `D²u` satisfies on
`closedBall p r ∩ closedBall 0 1` the `α`-Hölder bound with top-order absorption factor `1 / 4`. -/
theorem exists_boundary_patch_schauder (hα : 0 < α) (hα1 : α < 1)
    {lam M : ℝ} (hlam : 0 < lam) (hM : 0 < M) :
    ∃ r C_bdy : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ 0 ≤ C_bdy ∧
      ∀ {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
        {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
        {c f : HolderSpace α (closedBall (0 : E) 1) ℝ},
        (∀ (x : closedBall (0 : E) 1) (ξ : E),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ) →
        (∀ i j, ‖a i j‖ ≤ M) → (∀ i, ‖b i‖ ≤ M) → ‖c‖ ≤ M →
        ∀ (u : BallC2ZeroHolderSpace α n),
        (∀ x : closedBall (0 : E) 1,
          (∑ i, ∑ j, a i j x * u.toBallC2.secondFDeriv x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
          (∑ i, b i x * u.toBallC2.fderivBCF x (EuclideanSpace.single i 1)) +
          c x * u.toBallC2 x = f x) →
        ∀ {p : E}, ‖p‖ = 1 →
        ∀ x₁ ∈ closedBall p r ∩ closedBall (0 : E) 1,
        ∀ x₂ ∈ closedBall p r ∩ closedBall (0 : E) 1,
          ‖u.toBallC2.extendSecondFDeriv x₁ - u.toBallC2.extendSecondFDeriv x₂‖ ≤
            ((1 / 4 : ℝ) * (nnHolderNorm α (u.toBallC2.secondFDeriv :
                closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ) +
              C_bdy * (‖f‖ + ‖u.toBallC2.toBCF‖ + ‖u.toBallC2.fderivBCF‖ +
                ‖u.toBallC2.secondFDeriv.toBoundedContinuousFunction‖)) *
              ‖x₁ - x₂‖ ^ (α : ℝ) := by
  obtain ⟨C_HS, hCHS, hHS⟩ := exists_holderOnWith_halfSpace_constCoeff (n := n) hα hα1
  obtain ⟨Lam, κ, R_big, R, r, C_low, C_bdy, hLam_M, hκ, hκ_eq, hRbig_pos, hRbig_half, hR_pos,
    hR_half, hr_pos, hr_8, hr_le, hR_mul, hcoeff, hClow0, hC_low_eq, hCbdy0, hC_bdy_eq⟩ :=
    exists_boundary_patch_constants (n := n) hα hlam hM hCHS
  refine ⟨r, C_bdy, hr_pos, hr_8, hCbdy0, ?_⟩
  intro a b c f ha_ell ha_bd hb_bd hc_bd u hf_eq_all p hp x₁ hx₁ x₂ hx₂
  set u0 : BallC2HolderSpace α n := u.toBallC2
  set F : ℝ := ‖f‖; set M₀ : ℝ := ‖u0.toBCF‖; set M₁ : ℝ := ‖u0.fderivBCF‖
  set M₂ : ℝ := ‖u0.secondFDeriv.toBoundedContinuousFunction‖
  set H₂ : ℝ := (nnHolderNorm α (u0.secondFDeriv :
    closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ)
  have hF0 : 0 ≤ F := norm_nonneg _; have hM0 : 0 ≤ M₀ := norm_nonneg _
  have hM1 : 0 ≤ M₁ := norm_nonneg _; have hM2 : 0 ≤ M₂ := norm_nonneg _
  have hH2 : 0 ≤ H₂ := NNReal.coe_nonneg _
  set Q : E ≃ₗᵢ[ℝ] E := rotateToNegE0 p hp
  have hQp : Q p = -e0 n := rotateToNegE0_apply_self hp
  have hQsymm_e0 : Q.symm (-e0 n) = p := by rw [← hQp, Q.symm_apply_apply]
  obtain ⟨hv_cont, hgv_cont, hHv_cont, hv_bd, hv_diff, hgv_diff, hHv_bd⟩ :=
    flatHess_halfSpace_data Q u hRbig_half
  have hp_cl : p ∈ closedBall (0 : E) 1 := by rw [mem_closedBall_zero_iff, hp]
  set A_p := rotatedMatrix Q (Matrix.of fun r s => a r s ⟨p, hp_cl⟩)
  have hAp_lo : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A_p.toQuadraticForm' ξ := fun ξ => by
    rw [toQuadraticForm'_rotatedMatrix]; simpa [Q.symm.norm_map] using ha_ell ⟨p, hp_cl⟩ (Q.symm ξ)
  have hAp_hi : ∀ ξ : E, A_p.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun ξ => by
    rw [toQuadraticForm'_rotatedMatrix]
    have h1 := quadForm_le_nd_sq_mul hM.le ha_bd ⟨p, hp_cl⟩ (Q.symm ξ)
    rw [Q.symm.norm_map] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hLam_M (sq_nonneg _))
  set K_real : ℝ := 16 * ((n : ℝ) + 1) ^ 4 * M * R_big ^ (α : ℝ) * H₂ + C_low * (F + M₀ + M₁ + M₂)
  have hK_nn : 0 ≤ K_real :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hM.le)
      (Real.rpow_nonneg hRbig_pos.le _)) hH2)
      (mul_nonneg hClow0 (by linarith only [hF0, hM0, hM1, hM2]))
  have hPDE_hol : HolderOnWith K_real.toNNReal α
      (fun y => ∑ i, ∑ j, A_p i j *
        ⟪flatHess Q u0 y (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
      (upperHalfSpace n ∩ ball (0 : E) R_big) := by
    have h0 := flatHess_pde_holder hα1 hM hRbig_pos hRbig_half ha_bd hb_bd hc_bd u0 hf_eq_all
      hp_cl Q hQsymm_e0
    have hK_eq : 16 * ((n : ℝ) + 1) ^ 4 * M * R_big ^ (α : ℝ) * H₂ +
        (2 + 60 * ((n : ℝ) + 1) ^ 4 * M) * (F + M₀ + M₁ + M₂) = K_real := by rw [← hC_low_eq]
    rw [hK_eq] at h0; exact h0
  have hHv_hol := hHS (A := A_p) (lam := lam) (Lam := Lam) hlam hAp_lo hAp_hi
    (R := R) (M_H := 4 * (M₁ + M₂)) (K := K_real.toNNReal)
    (u := fun y => u0.extend (Q.symm (ballFlatten y)))
    (g := fun y => flattenPAdj y (rotGrad Q u0 (ballFlatten y))) (H := flatHess Q u0)
    hR_pos (by rw [hR_mul]; exact hv_cont) (by rw [hR_mul]; exact hgv_cont)
    (by rw [hR_mul]; exact hHv_cont) (by rw [hR_mul]; exact hv_bd)
    (by rw [hR_mul]; exact hv_diff) (by rw [hR_mul]; exact hgv_diff)
    (by rw [hR_mul]; exact hHv_bd) (by rw [hR_mul]; exact hPDE_hol)
  set K_Hv : ℝ := κ * (K_real / lam + R ^ (-(α : ℝ)) * (4 * (M₁ + M₂)))
  have hKHv_nn : 0 ≤ K_Hv := mul_nonneg hκ (add_nonneg (div_nonneg hK_nn hlam.le)
    (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (by linarith only [hM1, hM2])))
  have hpull := flatHess_pullback_bound hα1 Q u0 hQp hR_half hr_le hKHv_nn
    (fun y₁ hy₁ y₂ hy₂ => by
      have h := norm_sub_le_of_holderOnWith hHv_hol hy₁ hy₂
      have h1 : 0 ≤ κ * ((K_real.toNNReal : ℝ) / lam + R ^ (-(α : ℝ)) * (4 * (M₁ + M₂))) :=
        mul_nonneg hκ (add_nonneg (div_nonneg (NNReal.coe_nonneg _) hlam.le)
          (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (by linarith only [hM1, hM2])))
      rw [← hκ_eq, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ hK_nn] at h; exact h) hx₁ hx₂
  have hH2_abs : 8 * κ * (16 * ((n : ℝ) + 1) ^ 4 * M * R_big ^ (α : ℝ) * H₂ / lam) ≤
      (1 / 4 : ℝ) * H₂ := by
    calc 8 * κ * (16 * ((n : ℝ) + 1) ^ 4 * M * R_big ^ (α : ℝ) * H₂ / lam)
        = (128 * κ * ((n : ℝ) + 1) ^ 4 * M / lam * R_big ^ (α : ℝ)) * H₂ := by ring
      _ ≤ (1 / 4 : ℝ) * H₂ := mul_le_mul_of_nonneg_right hcoeff hH2
  have h8KHv : 8 * K_Hv + 896 * M₁ + 288 * M₂ ≤
      (1 / 4 : ℝ) * H₂ + C_bdy * (F + M₀ + M₁ + M₂) := by
    have hsplit : 8 * K_Hv = 8 * κ * (16 * ((n : ℝ) + 1) ^ 4 * M * R_big ^ (α : ℝ) * H₂ / lam) +
        8 * κ * (C_low / lam) * (F + M₀ + M₁ + M₂) +
        8 * κ * (4 * R ^ (-(α : ℝ))) * (M₁ + M₂) := by simp only [K_Hv, K_real]; ring
    have hFM : 0 ≤ 8 * κ * (4 * R ^ (-(α : ℝ))) * (F + M₀) :=
      mul_nonneg (mul_nonneg (by linarith only [hκ])
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hR_pos.le _))) (by linarith only [hF0, hM0])
    have hC : C_bdy * (F + M₀ + M₁ + M₂) = 8 * κ * (C_low / lam) * (F + M₀ + M₁ + M₂) +
        8 * κ * (4 * R ^ (-(α : ℝ))) * (F + M₀) + 8 * κ * (4 * R ^ (-(α : ℝ))) * (M₁ + M₂) +
        896 * (F + M₀ + M₁ + M₂) := by rw [hC_bdy_eq]; ring
    linarith only [hsplit, hC, hH2_abs, hFM, hF0, hM0, hM1, hM2]
  exact hpull.trans (mul_le_mul_of_nonneg_right h8KHv (Real.rpow_nonneg (norm_nonneg _) _))
end BoundaryPatch
end TauCeti.PDE
