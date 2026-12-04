/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallBoundaryHessian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Boundary-to-Interior Evans–Krylov $C^{2,\gamma}$ Estimate on the Unit Ball

This module proves the global Evans–Krylov $C^{2,\gamma}(\overline{B_1})$ a priori estimate for
orthogonally invariant, concave, uniformly elliptic fully nonlinear equations `G(D²v) = g` on the
unit ball `B₁(0) ⊆ ℝ^{n+1}` with smooth Dirichlet boundary data `v = φ` on `∂B₁(0)`:

* `TauCeti.PDE.exists_ball_evansKrylov_holder`: formulated directly in terms of a continuous
  second-order jet `(v, Dv, D2v)` on `closedBall 0 1` agreeing with `fderiv` on `ball 0 1` and
  `v ∈ C⁴(ball 0 1)`, matching `BallC2HolderSpace` without assuming differentiability across
  `∂B₁(0)`.

## Proof outline

1. **Boundary angular derivatives & `C^{γ_b}(∂B₁)` estimate**: applies
   `exists_ball_boundary_limit_holder` to each shifted angular derivative
   `w_{ij} = rotDeriv (Dv - Dφ) i j`, identifies its boundary limit
   `ℓ_{ij}(q) = -D2h q q (rotGen i j q)`, and invokes `ball_boundary_hessian_holder`.
2. **Radial-to-boundary `C^γ` estimate**: combines `fderiv_rotResid_at_radial`, interior
   Evans–Krylov on `B(x, ρ/2)`, and 1D mean-value interpolation at scale
   `ε = (1/4) ρ^{1 + γ_b/(1+γ_i)}`.
3. **Global patching**: combines boundary, radial, and shifted-quadratic interior Evans–Krylov
   estimates over all pairs `x, y ∈ closedBall 0 1`.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology PaperLib.Analysis.NonlinearPotentialPDE
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

private theorem contDiffOn_sub_quadForm {v : E → ℝ} {B₀ : Bilin} {Ω : Set E}
    (hv : ContDiffOn ℝ 4 v Ω) :
    ContDiffOn ℝ 4 (fun z => v z - (1 / 2 : ℝ) * B₀ z z) Ω := by
  have hq : ContDiff ℝ 4 (fun z : E => (1 / 2 : ℝ) * B₀ z z) :=
    contDiff_const.mul (B₀.contDiff.clm_apply contDiff_id)
  exact hv.sub hq.contDiffOn

private theorem gradMat_comp_add (G : Bilin → ℝ) (B₀ B : Bilin) :
    gradMat (fun M => G (M + B₀)) B = gradMat G (B + B₀) := by
  ext i j
  rw [gradMat_apply, gradMat_apply, fderiv_comp_add_right B₀]

private theorem rpow_le_two_mul_rpow {γ γb t : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < γb) (hγb_lt1 : γb < 1) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    t ^ γb ≤ 2 * t ^ γ := by
  by_cases h0 : t = 0
  · rw [h0, Real.zero_rpow (hγ_pos.trans hγ_lt).ne', Real.zero_rpow hγ_pos.ne', mul_zero]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    have h1 : (t / 2) ^ γb ≤ (t / 2) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one (by norm_num)).2 ht2)
        hγ_lt.le
    rw [Real.div_rpow ht0 (by norm_num : (0 : ℝ) ≤ 2),
      Real.div_rpow ht0 (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2b : (2 : ℝ) ^ γb ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγb_lt1.le
    have h2g : (1 : ℝ) ≤ (2 : ℝ) ^ γ := Real.one_le_rpow (by norm_num) hγ_pos.le
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ γb := by positivity
    calc t ^ γb = (2 : ℝ) ^ γb * (t ^ γb / (2 : ℝ) ^ γb) := by field_simp [h2b_pos.ne']
      _ ≤ 2 * (t ^ γ / (2 : ℝ) ^ γ) := mul_le_mul h2b h1 (by positivity) (by norm_num)
      _ ≤ 2 * t ^ γ :=
          mul_le_mul_of_nonneg_left (div_le_self (by positivity) h2g) (by norm_num)

private theorem norm_unit_sub_unit_le {u w : E} (hu : 0 < ‖u‖) (hw : 0 < ‖w‖) :
    ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖ ≤ 2 * ‖u - w‖ / ‖u‖ := by
  have hsp : ‖u‖⁻¹ • u - ‖w‖⁻¹ • w = ‖u‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • w := by module
  rw [hsp]
  have h1 : ‖‖u‖⁻¹ • (u - w)‖ = ‖u - w‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu.le), inv_mul_eq_div]
  have h2 : ‖(‖u‖⁻¹ - ‖w‖⁻¹) • w‖ ≤ ‖u - w‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have heq : |‖u‖⁻¹ - ‖w‖⁻¹| * ‖w‖ = |‖w‖ - ‖u‖| / ‖u‖ := by
      have hsub : ‖u‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖u‖) / (‖u‖ * ‖w‖) := by
        field_simp [hu.ne', hw.ne']
      rw [hsub, abs_div, abs_of_pos (mul_pos hu hw)]
      field_simp [hu.ne', hw.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right
      ((abs_norm_sub_norm_le w u).trans (by rw [norm_sub_rev])) hu.le
  calc ‖‖u‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • w‖
      ≤ ‖‖u‖⁻¹ • (u - w)‖ + ‖(‖u‖⁻¹ - ‖w‖⁻¹) • w‖ := norm_add_le _ _
    _ ≤ ‖u - w‖ / ‖u‖ + ‖u - w‖ / ‖u‖ := by linarith
    _ = 2 * ‖u - w‖ / ‖u‖ := by ring

/-- Helper for Step 3: radial bound on `(D2h x - D2h q) a (rotGen i j q)` via 1D MVT
interpolation of `L(y) = rotDeriv Dh i j y - ℓ * ballDist y` at scale `ε = (1/4) ρ^{1+β}`. -/
private theorem ball_radial_rotDeriv_diff_bound
    {h φ : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2v D2h : E → Bilin}
    {γ γb β cEK Cb cK M₁ M₂ Mφ₁ Mφ₂ Mφ₃ Mtot ρ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (hγb_pos : 0 < γb) (hγb_lt1 : γb < 1)
    (hβ_pos : 0 < β) (hγ_eq_sub : γb - β = γ)
    (hcEK_pos : 0 < cEK) (hCb_pos : 0 < Cb) (hcK_pos : 0 < cK)
    (hMtot_nn : 0 ≤ Mtot) (hM12 : M₁ + Mφ₁ ≤ Mtot) (hM22 : M₂ + Mφ₂ ≤ Mtot)
    (hMφ3_le : Mφ₃ ≤ Mtot)
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ y ∈ ball (0 : E) 1, HasFDerivAt h (Dh y) y)
    (hD2h_eq : ∀ y ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h y) y)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    (hD2h_def : ∀ y, D2h y = D2v y - _root_.fderiv ℝ (_root_.fderiv ℝ φ) y)
    (hDh_bd : ∀ y ∈ closedBall (0 : E) 1, ‖Dh y‖ ≤ M₁ + Mφ₁)
    (hD2h_bd : ∀ y ∈ closedBall (0 : E) 1, ‖D2h y‖ ≤ M₂ + Mφ₂)
    (hDh_lip : ∀ y₁ ∈ closedBall (0 : E) 1, ∀ y₂ ∈ closedBall (0 : E) 1,
      ‖Dh y₁ - Dh y₂‖ ≤ (M₂ + Mφ₂) * ‖y₁ - y₂‖)
    (hD2φ_lip : ∀ y₁ ∈ closedBall (0 : E) 1, ∀ y₂ ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) y₁ - _root_.fderiv ℝ (_root_.fderiv ℝ φ) y₂‖ ≤
        Mφ₃ * ‖y₁ - y₂‖)
    {q : E} (hq : q ∈ sphere (0 : E) 1) (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / 4)
    (hsub_ball : closedBall ((1 - ρ) • q) (ρ / 2) ⊆ ball (0 : E) 1)
    (hD2v_osc : ∀ y ∈ closedBall ((1 - ρ) • q) ((1 / 4 : ℝ) * (ρ * ρ ^ β)),
      ‖D2v y - D2v ((1 - ρ) • q)‖ ≤ cEK * Mtot * ρ ^ γ)
    {i j : Fin (n + 1)}
    (hrot_bd : |D2h q q (rotGen i j q)| ≤ cK * Mtot)
    (hrot_hol : ∀ y ∈ ball (0 : E) 1,
      |rotDeriv Dh i j y / ballDist y + D2h q q (rotGen i j q)| ≤
        Cb * cK * Mtot * ‖y - q‖ ^ γb)
    (a : E) :
    |(D2h ((1 - ρ) • q) - D2h q) a (rotGen i j q)| ≤
      2 * (24 * Cb * cK + (2 * cEK + 3 + cK) + 2) * Mtot * ρ ^ γ * ‖a‖ := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hq_cl : q ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hq
  have hρ_lt1 : ρ < 1 := by linarith
  have hρ_le1 : ρ ≤ 1 := hρ_lt1.le
  set x : E := (1 - ρ) • q
  have hx_sub_q : ‖x - q‖ = ρ := by
    have heq : x - q = (-ρ) • q := by simp only [x]; module
    rw [heq, norm_smul, hq_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hρ0]
  have hx_ball : x ∈ ball (0 : E) 1 := hsub_ball (mem_closedBall_self (by positivity))
  have hx_cl : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx_ball
  set ε : ℝ := (1 / 4 : ℝ) * (ρ * ρ ^ β)
  have hε_pos : 0 < ε := by positivity
  have hρ_pow_le1 : ρ ^ β ≤ 1 := Real.rpow_le_one hρ0.le hρ_le1 hβ_pos.le
  have hε_le : ε ≤ ρ / 4 := by simp only [ε]; nlinarith [hρ_pow_le1]
  have hρ_le_pow_γ : ρ ≤ ρ ^ γ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hρ0 hρ_le1 hγ_lt1.le
  set cDL : ℝ := 2 * cEK + 3 + cK
  set cGradL : ℝ := 24 * Cb * cK + cDL
  set ℓ : ℝ := -D2h q q (rotGen i j q)
  let L : E → ℝ := fun y => rotDeriv Dh i j y - ℓ * ballDist y
  let DL : E → E →L[ℝ] ℝ := fun y =>
    (Dh y).comp (rotGen i j) + (D2h y).flip (rotGen i j y) - ℓ • (-(innerSL ℝ y))
  have hDL_fd : ∀ y ∈ ball (0 : E) 1, HasFDerivAt L (DL y) y := fun y hy =>
    ((hD2h_eq y hy).clm_apply (rotGen i j).hasFDerivAt).fun_sub
      ((hasFDerivAt_ballDist y).const_mul ℓ)
  have hDL_osc : ∀ y ∈ closedBall x ε, ‖DL y - DL x‖ ≤ cDL * Mtot * ρ ^ γ := fun y hy => by
    have hy_ball : y ∈ ball (0 : E) 1 :=
      hsub_ball (closedBall_subset_closedBall (by linarith) hy)
    have hy_cl : y ∈ closedBall (0 : E) 1 := ball_subset_closedBall hy_ball
    have hyx_le : ‖y - x‖ ≤ ρ ^ γ := by
      rw [mem_closedBall, dist_eq_norm] at hy; linarith [hε_le, hρ_le_pow_γ]
    have hD2h_osc : ‖D2h y - D2h x‖ ≤ (cEK + 1) * Mtot * ρ ^ γ := by
      have hsp : D2h y - D2h x = (D2v y - D2v x) -
          (_root_.fderiv ℝ (_root_.fderiv ℝ φ) y - _root_.fderiv ℝ (_root_.fderiv ℝ φ) x) := by
        rw [hD2h_def y, hD2h_def x]; abel
      rw [hsp]
      calc ‖(D2v y - D2v x) - (_root_.fderiv ℝ (_root_.fderiv ℝ φ) y -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) x)‖
          ≤ ‖D2v y - D2v x‖ + ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) y -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ := norm_sub_le _ _
        _ ≤ cEK * Mtot * ρ ^ γ + Mφ₃ * ‖y - x‖ :=
            add_le_add (hD2v_osc y hy) (hD2φ_lip y hy_cl x hx_cl)
        _ ≤ cEK * Mtot * ρ ^ γ + Mtot * ρ ^ γ :=
            add_le_add le_rfl (mul_le_mul hMφ3_le hyx_le (norm_nonneg _) hMtot_nn)
        _ = (cEK + 1) * Mtot * ρ ^ γ := by ring
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [Real.norm_eq_abs]
    have hsp : (DL y - DL x) v =
        (Dh y - Dh x) (rotGen i j v) + (D2h y - D2h x) v (rotGen i j y) +
        D2h x v (rotGen i j (y - x)) + ℓ * ⟪y - x, v⟫ := by
      simp only [DL, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, smul_apply, neg_apply, coe_innerSL_apply,
        smul_eq_mul, map_sub, inner_sub_left]
      ring
    rw [hsp]
    have hM2_nn : 0 ≤ M₂ + Mφ₂ := (norm_nonneg (D2h x)).trans (hD2h_bd x hx_cl)
    have ht1 : |(Dh y - Dh x) (rotGen i j v)| ≤ Mtot * ρ ^ γ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖(Dh y - Dh x) (rotGen i j v)‖
          ≤ ‖Dh y - Dh x‖ * ‖rotGen i j v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((M₂ + Mφ₂) * ‖y - x‖) * ‖v‖ :=
            mul_le_mul (hDh_lip y hy_cl x hx_cl) (norm_rotGen_apply_le i j v) (norm_nonneg _)
              (mul_nonneg hM2_nn (norm_nonneg _))
        _ ≤ (Mtot * ρ ^ γ) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hM22 hyx_le (norm_nonneg _) hMtot_nn) (norm_nonneg _)
    have ht2 : |(D2h y - D2h x) v (rotGen i j y)| ≤ (cEK + 1) * Mtot * ρ ^ γ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖(D2h y - D2h x) v (rotGen i j y)‖
          ≤ (‖D2h y - D2h x‖ * ‖v‖) * ‖rotGen i j y‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (((cEK + 1) * Mtot * ρ ^ γ) * ‖v‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hD2h_osc (norm_nonneg _))
              ((norm_rotGen_apply_le i j y).trans (mem_closedBall_zero_iff.1 hy_cl))
              (norm_nonneg _) (by positivity)
        _ = (cEK + 1) * Mtot * ρ ^ γ * ‖v‖ := by ring
    have ht3 : |D2h x v (rotGen i j (y - x))| ≤ Mtot * ρ ^ γ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖D2h x v (rotGen i j (y - x))‖
          ≤ (‖D2h x‖ * ‖v‖) * ‖rotGen i j (y - x)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ ((M₂ + Mφ₂) * ‖v‖) * ‖y - x‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hD2h_bd x hx_cl) (norm_nonneg _))
              (norm_rotGen_apply_le i j _) (norm_nonneg _) (mul_nonneg hM2_nn (norm_nonneg _))
        _ ≤ (Mtot * ‖v‖) * ρ ^ γ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hM22 (norm_nonneg _)) hyx_le
              (norm_nonneg _) (by positivity)
        _ = Mtot * ρ ^ γ * ‖v‖ := by ring
    have ht4 : |ℓ * ⟪y - x, v⟫| ≤ cK * Mtot * ρ ^ γ * ‖v‖ := by
      rw [abs_mul]
      have hℓ_bd : |ℓ| ≤ cK * Mtot := by
        rw [show ℓ = -D2h q q (rotGen i j q) from rfl, abs_neg]
        exact hrot_bd
      calc |ℓ| * |⟪y - x, v⟫|
          ≤ (cK * Mtot) * (‖y - x‖ * ‖v‖) :=
            mul_le_mul hℓ_bd (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        _ ≤ (cK * Mtot) * (ρ ^ γ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyx_le (norm_nonneg _))
              (by positivity)
        _ = cK * Mtot * ρ ^ γ * ‖v‖ := by ring
    have htri : |(Dh y - Dh x) (rotGen i j v) + (D2h y - D2h x) v (rotGen i j y) +
        D2h x v (rotGen i j (y - x)) + ℓ * ⟪y - x, v⟫| ≤
        |(Dh y - Dh x) (rotGen i j v)| + |(D2h y - D2h x) v (rotGen i j y)| +
        |D2h x v (rotGen i j (y - x))| + |ℓ * ⟪y - x, v⟫| := by
      have h1 := abs_add_le ((Dh y - Dh x) (rotGen i j v) +
        (D2h y - D2h x) v (rotGen i j y) + D2h x v (rotGen i j (y - x))) (ℓ * ⟪y - x, v⟫)
      have h2 := abs_add_le ((Dh y - Dh x) (rotGen i j v) +
        (D2h y - D2h x) v (rotGen i j y)) (D2h x v (rotGen i j (y - x)))
      have h3 := abs_add_le ((Dh y - Dh x) (rotGen i j v)) ((D2h y - D2h x) v (rotGen i j y))
      linarith
    have hsum_le : (cEK + 3 + cK) * Mtot * ρ ^ γ * ‖v‖ ≤ cDL * Mtot * ρ ^ γ * ‖v‖ := by
      have h1 : cEK + 3 + cK ≤ cDL := by simp only [cDL]; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 hMtot_nn) (by positivity)) (norm_nonneg _)
    linarith
  have hL_bd : ∀ y ∈ ball (0 : E) 1,
      |L y| ≤ Cb * cK * Mtot * ‖y - q‖ * ‖y - q‖ ^ γb := fun y hy => by
    have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    have hbd_pos : 0 < ballDist y := by rw [ballDist_def]; nlinarith [norm_nonneg y]
    have hbd_le : ballDist y ≤ ‖y - q‖ := by
      rw [ballDist_def]
      have h1 : 1 - ‖y‖ ≤ ‖y - q‖ := by
        have := norm_sub_norm_le q y; rw [hq_norm, norm_sub_rev] at this; exact this
      nlinarith [norm_nonneg y]
    have hL_eq : L y = (rotDeriv Dh i j y / ballDist y + D2h q q (rotGen i j q)) *
        ballDist y := by
      simp only [L, ℓ]; field_simp [hbd_pos.ne']; ring
    rw [hL_eq, abs_mul, abs_of_pos hbd_pos]
    calc |rotDeriv Dh i j y / ballDist y + D2h q q (rotGen i j q)| * ballDist y
        ≤ (Cb * cK * Mtot * ‖y - q‖ ^ γb) * ‖y - q‖ :=
          mul_le_mul (hrot_hol y hy) hbd_le hbd_pos.le (by positivity)
      _ = Cb * cK * Mtot * ‖y - q‖ * ‖y - q‖ ^ γb := by ring
  have hDL_unit : ∀ u : E, ‖u‖ = 1 → |DL x u| ≤ cGradL * Mtot * ρ ^ γ := fun u hu => by
    have hline_mem : ∀ t ∈ Icc (0 : ℝ) ε, x + t • u ∈ closedBall x ε := fun t ht => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg ht.1]
      exact ht.2
    have hline_d : ∀ t ∈ Icc (0 : ℝ) ε,
        HasDerivAt (fun s : ℝ => L (x + s • u)) (DL (x + t • u) u) t := fun t ht => by
      have hball_t : x + t • u ∈ ball (0 : E) 1 :=
        hsub_ball (closedBall_subset_closedBall (by linarith) (hline_mem t ht))
      have hseg : HasDerivAt (fun s : ℝ => x + s • u) u t := by
        simpa using (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const u)
      exact (hDL_fd _ hball_t).comp_hasDerivAt t hseg
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_hasDerivAt_eq_slope (fun s => L (x + s • u))
      (fun s => DL (x + s • u) u) hε_pos
      (fun t ht => (hline_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => hline_d t ⟨ht.1.le, ht.2.le⟩)
    have hmvt : DL (x + t₀ • u) u = (L (x + ε • u) - L x) / ε := by simpa using ht₀_eq
    have hsplit : DL x u = (L (x + ε • u) - L x) / ε + (DL x - DL (x + t₀ • u)) u := by
      have hsub_u : (DL x - DL (x + t₀ • u)) u = DL x u - DL (x + t₀ • u) u := rfl
      rw [hsub_u, hmvt]
      ring
    have hLx : |L x| ≤ Cb * cK * Mtot * (ρ * ρ ^ γb) := by
      have := hL_bd x hx_ball; rw [hx_sub_q] at this; linarith
    have hy_ball : x + ε • u ∈ ball (0 : E) 1 :=
      hsub_ball (closedBall_subset_closedBall (by linarith) (hline_mem ε ⟨hε_pos.le, le_rfl⟩))
    have hyq_le : ‖(x + ε • u) - q‖ ≤ (5 / 4 : ℝ) * ρ := by
      have hsp : (x + ε • u) - q = (x - q) + ε • u := by abel
      rw [hsp]
      calc ‖(x - q) + ε • u‖ ≤ ‖x - q‖ + ‖ε • u‖ := norm_add_le _ _
        _ = ρ + ε := by rw [hx_sub_q, norm_smul, hu, mul_one, Real.norm_of_nonneg hε_pos.le]
        _ ≤ (5 / 4 : ℝ) * ρ := by linarith [hε_le]
    have hLy : |L (x + ε • u)| ≤ 2 * Cb * cK * Mtot * (ρ * ρ ^ γb) := by
      have hpow54 : ((5 / 4 : ℝ) * ρ) ^ γb ≤ (5 / 4 : ℝ) * ρ ^ γb := by
        rw [Real.mul_rpow (by norm_num) hρ0.le]
        have h1 : (5 / 4 : ℝ) ^ γb ≤ (5 / 4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hγb_lt1.le
        rw [Real.rpow_one] at h1
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hyq_pow : ‖(x + ε • u) - q‖ ^ γb ≤ (5 / 4 : ℝ) * ρ ^ γb :=
        (Real.rpow_le_rpow (norm_nonneg _) hyq_le hγb_pos.le).trans hpow54
      calc |L (x + ε • u)|
          ≤ Cb * cK * Mtot * ‖(x + ε • u) - q‖ * ‖(x + ε • u) - q‖ ^ γb := hL_bd _ hy_ball
        _ = (Cb * cK * Mtot) * (‖(x + ε • u) - q‖ * ‖(x + ε • u) - q‖ ^ γb) := by ring
        _ ≤ (Cb * cK * Mtot) * (((5 / 4 : ℝ) * ρ) * ((5 / 4 : ℝ) * ρ ^ γb)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hyq_le hyq_pow (by positivity) (by positivity)) (by positivity)
        _ = (25 / 16 : ℝ) * (Cb * cK * Mtot * (ρ * ρ ^ γb)) := by ring
        _ ≤ 2 * Cb * cK * Mtot * (ρ * ρ ^ γb) := by
            have : 0 ≤ Cb * cK * Mtot * (ρ * ρ ^ γb) := by positivity
            linarith
    have hdiv_bd : |(L (x + ε • u) - L x) / ε| ≤ 24 * Cb * cK * Mtot * ρ ^ γ := by
      rw [abs_div, abs_of_pos hε_pos]
      have hnum : |L (x + ε • u) - L x| ≤ 3 * Cb * cK * Mtot * (ρ * ρ ^ γb) :=
        (abs_sub _ _).trans (by linarith)
      calc |L (x + ε • u) - L x| / ε
          ≤ (3 * Cb * cK * Mtot * (ρ * ρ ^ γb)) / ((1 / 4 : ℝ) * (ρ * ρ ^ β)) :=
            div_le_div_of_nonneg_right hnum hε_pos.le
        _ = 12 * Cb * cK * Mtot * (ρ ^ γb / ρ ^ β) := by
            field_simp [hρ0.ne', (Real.rpow_pos_of_pos hρ0 β).ne']
            ring
        _ = 12 * Cb * cK * Mtot * ρ ^ γ := by rw [← Real.rpow_sub hρ0, hγ_eq_sub]
        _ ≤ 24 * Cb * cK * Mtot * ρ ^ γ := by
            have : 0 ≤ Cb * cK * Mtot * ρ ^ γ := by positivity
            linarith
    have hosc_bd : |(DL x - DL (x + t₀ • u)) u| ≤ cDL * Mtot * ρ ^ γ := by
      rw [← Real.norm_eq_abs]
      calc ‖(DL x - DL (x + t₀ • u)) u‖
          ≤ ‖DL x - DL (x + t₀ • u)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖DL (x + t₀ • u) - DL x‖ := by rw [hu, mul_one, norm_sub_rev]
        _ ≤ cDL * Mtot * ρ ^ γ := hDL_osc _ (hline_mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
    rw [hsplit]
    calc |(L (x + ε • u) - L x) / ε + (DL x - DL (x + t₀ • u)) u|
        ≤ |(L (x + ε • u) - L x) / ε| + |(DL x - DL (x + t₀ • u)) u| := abs_add_le _ _
      _ ≤ 24 * Cb * cK * Mtot * ρ ^ γ + cDL * Mtot * ρ ^ γ := add_le_add hdiv_bd hosc_bd
      _ = cGradL * Mtot * ρ ^ γ := by simp only [cGradL]; ring
  have hDL_a : |DL x a| ≤ cGradL * Mtot * ρ ^ γ * ‖a‖ := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha0
      have hu : ‖‖a‖⁻¹ • a‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
      have h1 := hDL_unit (‖a‖⁻¹ • a) hu
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 ha_pos)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 ha_pos.le
      rwa [mul_comm (‖a‖⁻¹) |DL x a|, mul_assoc, inv_mul_cancel₀ ha_pos.ne', mul_one] at h2
  have hid : DL x a =
      (1 - ρ) * (D2h x a (rotGen i j q) - D2h q a (rotGen i j q)) +
        (Dh x - Dh q) (rotGen i j a) + ρ * Dh q (rotGen i j a) :=
    (fderiv_rotResid_at_radial hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq hh_zero
      i j hq hρ0 hρ_lt1 a).2
  have hM2_nn : 0 ≤ M₂ + Mφ₂ := (norm_nonneg (D2h x)).trans (hD2h_bd x hx_cl)
  have hM1_nn : 0 ≤ M₁ + Mφ₁ := (norm_nonneg (Dh q)).trans (hDh_bd q hq_cl)
  have hDh_diff : |(Dh x - Dh q) (rotGen i j a)| ≤ Mtot * ρ ^ γ * ‖a‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖(Dh x - Dh q) (rotGen i j a)‖
        ≤ ‖Dh x - Dh q‖ * ‖rotGen i j a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((M₂ + Mφ₂) * ‖x - q‖) * ‖a‖ :=
          mul_le_mul (hDh_lip x hx_cl q hq_cl) (norm_rotGen_apply_le i j a) (norm_nonneg _)
            (mul_nonneg hM2_nn (norm_nonneg _))
      _ ≤ (Mtot * ρ ^ γ) * ‖a‖ := by
          rw [hx_sub_q]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hM22 hρ_le_pow_γ hρ0.le hMtot_nn) (norm_nonneg _)
  have hDh_q : |ρ * Dh q (rotGen i j a)| ≤ Mtot * ρ ^ γ * ‖a‖ := by
    rw [abs_mul, abs_of_pos hρ0, ← Real.norm_eq_abs]
    calc ρ * ‖Dh q (rotGen i j a)‖
        ≤ ρ * (‖Dh q‖ * ‖rotGen i j a‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hρ0.le
      _ ≤ ρ * ((M₁ + Mφ₁) * ‖a‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hDh_bd q hq_cl) (norm_rotGen_apply_le i j a) (norm_nonneg _)
              hM1_nn) hρ0.le
      _ ≤ ρ ^ γ * (Mtot * ‖a‖) :=
          mul_le_mul hρ_le_pow_γ
            (mul_le_mul_of_nonneg_right hM12 (norm_nonneg _))
            (mul_nonneg hM1_nn (norm_nonneg _)) (by positivity)
      _ = Mtot * ρ ^ γ * ‖a‖ := by ring
  have hmul_bd : (1 - ρ) * |(D2h x - D2h q) a (rotGen i j q)| ≤
      (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ := by
    have hrearr : (1 - ρ) * ((D2h x - D2h q) a (rotGen i j q)) =
        DL x a - (Dh x - Dh q) (rotGen i j a) - ρ * Dh q (rotGen i j a) := by
      have hsub_eq : (D2h x - D2h q) a (rotGen i j q) =
          D2h x a (rotGen i j q) - D2h q a (rotGen i j q) := rfl
      rw [hsub_eq]
      linarith only [hid]
    have h1mρ : 0 < 1 - ρ := by linarith only [hρ_lt1]
    have habs : (1 - ρ) * |(D2h x - D2h q) a (rotGen i j q)| =
        |DL x a - (Dh x - Dh q) (rotGen i j a) - ρ * Dh q (rotGen i j a)| := by
      rw [← hrearr, abs_mul, abs_of_pos h1mρ]
    rw [habs]
    calc |DL x a - (Dh x - Dh q) (rotGen i j a) - ρ * Dh q (rotGen i j a)|
        ≤ |DL x a| + |(Dh x - Dh q) (rotGen i j a)| + |ρ * Dh q (rotGen i j a)| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ := by linarith only [hDL_a, hDh_diff, hDh_q]
  have hhalf : (1 / 2 : ℝ) * |(D2h x - D2h q) a (rotGen i j q)| ≤
      (1 - ρ) * |(D2h x - D2h q) a (rotGen i j q)| :=
    mul_le_mul_of_nonneg_right (by linarith only [hρ_le]) (abs_nonneg _)
  linarith only [hhalf, hmul_bd]

/-- Step 3 helper: radial-to-boundary `C^γ` Hessian estimate
`‖D2v ((1 - ρ) • q) - D2v q‖ ≤ cRad * Mtot * ρ ^ γ`. -/
private theorem ball_radial_hessian_holder
    {U : Set Bilin} {G : Bilin → ℝ} {h φ g : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2v D2h : E → Bilin}
    {lam Lam γ γb β cEK Cb cK M₁ M₂ Mg₁ Mφ₁ Mφ₂ Mφ₃ Mtot ρ : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hG_diff : DifferentiableOn ℝ G U)
    (hlam : 0 < lam)
    (hG_ell : ∀ B ∈ U,
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖))
    (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (hγb_pos : 0 < γb) (hγb_lt1 : γb < 1)
    (hβ_pos : 0 < β) (hγ_eq_sub : γb - β = γ)
    (hcEK_pos : 0 < cEK) (hCb_pos : 0 < Cb) (hcK_pos : 0 < cK)
    (hMtot_nn : 0 ≤ Mtot) (hM12 : M₁ + Mφ₁ ≤ Mtot) (hM22 : M₂ + Mφ₂ ≤ Mtot)
    (hMg1_le : Mg₁ ≤ Mtot) (hMφ3_le : Mφ₃ ≤ Mtot)
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ y ∈ ball (0 : E) 1, HasFDerivAt h (Dh y) y)
    (hD2h_eq : ∀ y ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h y) y)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    (hD2h_def : ∀ y, D2h y = D2v y - _root_.fderiv ℝ (_root_.fderiv ℝ φ) y)
    (hD2v_sym : ∀ y ∈ closedBall (0 : E) 1, ∀ a b : E, D2v y a b = D2v y b a)
    (hD2v_U : ∀ y ∈ closedBall (0 : E) 1, D2v y ∈ U)
    (hpde_cl : ∀ y ∈ closedBall (0 : E) 1, G (D2v y) = g y)
    (hDh_bd : ∀ y ∈ closedBall (0 : E) 1, ‖Dh y‖ ≤ M₁ + Mφ₁)
    (hD2h_bd : ∀ y ∈ closedBall (0 : E) 1, ‖D2h y‖ ≤ M₂ + Mφ₂)
    (hDh_lip : ∀ y₁ ∈ closedBall (0 : E) 1, ∀ y₂ ∈ closedBall (0 : E) 1,
      ‖Dh y₁ - Dh y₂‖ ≤ (M₂ + Mφ₂) * ‖y₁ - y₂‖)
    (hg_lip : ∀ y₁ ∈ closedBall (0 : E) 1, ∀ y₂ ∈ closedBall (0 : E) 1,
      |g y₁ - g y₂| ≤ Mg₁ * ‖y₁ - y₂‖)
    (hD2φ_lip : ∀ y₁ ∈ closedBall (0 : E) 1, ∀ y₂ ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) y₁ - _root_.fderiv ℝ (_root_.fderiv ℝ φ) y₂‖ ≤
        Mφ₃ * ‖y₁ - y₂‖)
    (hrot_bd : ∀ i j : Fin (n + 1), ∀ q ∈ sphere (0 : E) 1, |D2h q q (rotGen i j q)| ≤ cK * Mtot)
    (hrot_hol : ∀ i j : Fin (n + 1), ∀ q ∈ sphere (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      |rotDeriv Dh i j y / ballDist y + D2h q q (rotGen i j q)| ≤
        Cb * cK * Mtot * ‖y - q‖ ^ γb)
    {q : E} (hq : q ∈ sphere (0 : E) 1) (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / 4)
    (hsub_ball : closedBall ((1 - ρ) • q) (ρ / 2) ⊆ ball (0 : E) 1)
    (hD2v_osc : ∀ y ∈ closedBall ((1 - ρ) • q) ((1 / 4 : ℝ) * (ρ * ρ ^ β)),
      ‖D2v y - D2v ((1 - ρ) • q)‖ ≤ cEK * Mtot * ρ ^ γ) :
    ‖D2v ((1 - ρ) • q) - D2v q‖ ≤
      ((1 + (n + 1 : ℝ) ^ 2 * (Lam / lam)) *
        (3 * (2 * (n + 1 : ℝ) ^ 2 * (24 * Cb * cK + (2 * cEK + 3 + cK) + 2) + 1)) +
        1 / lam) * Mtot * ρ ^ γ := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hq_cl : q ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hq
  set N : ℝ := (n + 1 : ℝ)
  set cGradL : ℝ := 24 * Cb * cK + (2 * cEK + 3 + cK)
  set cRec : ℝ := 1 + N ^ 2 * (Lam / lam)
  set x : E := (1 - ρ) • q
  have hx_sub_q : ‖x - q‖ = ρ := by
    have heq : x - q = (-ρ) • q := by simp only [x]; module
    rw [heq, norm_smul, hq_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hρ0]
  have hx_ball : x ∈ ball (0 : E) 1 := hsub_ball (mem_closedBall_self (by positivity))
  have hx_cl : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx_ball
  have hρ_le_pow_γ : ρ ≤ ρ ^ γ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hρ0 (by linarith : ρ ≤ 1) hγ_lt1.le
  have hgrad_rot : ∀ i j : Fin (n + 1), ∀ a : E,
      |(D2h x - D2h q) a (rotGen i j q)| ≤ 2 * (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ :=
    fun i j a => ball_radial_rotDeriv_diff_bound hγ_pos hγ_lt1 hγb_pos hγb_lt1 hβ_pos hγ_eq_sub
      hcEK_pos hCb_pos hcK_pos hMtot_nn hM12 hM22 hMφ3_le hh_cont hDh_cont hD2h_cont hDh_eq
      hD2h_eq hh_zero hD2h_def hDh_bd hD2h_bd hDh_lip hD2φ_lip hq hρ0 hρ_le hsub_ball hD2v_osc
      (hrot_bd i j q hq) (hrot_hol i j q hq) a
  set Δ : Bilin := D2v x - D2v q
  have hΔ_sym : ∀ a b : E, Δ a b = Δ b a := fun a b => by
    simp only [Δ, sub_apply, hD2v_sym x hx_cl a b, hD2v_sym q hq_cl a b]
  have hBT : ∀ a b : E,
      |Δ a (b - ⟪b, q⟫ • q)| ≤ (2 * N ^ 2 * (cGradL + 2) + 1) * Mtot * ρ ^ γ * ‖a‖ * ‖b‖ := by
    intro a b
    set bT : E := b - ⟪b, q⟫ • q
    have hbT_norm : ‖bT‖ ≤ ‖b‖ := norm_orthProj_le hq_norm b
    have hterm_h : |(D2h x - D2h q) a bT| ≤
        2 * N ^ 2 * (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ * ‖b‖ := by
      have hexp : (D2h x - D2h q) a bT =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (q j * b i) * (D2h x - D2h q) a (rotGen i j q) := by
        rw [show bT = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * b i) • rotGen i j q from
          sub_inner_smul_eq_sum_rotGen hq_norm b]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [hexp]
      have hcomp : ∀ i j : Fin (n + 1),
          |(q j * b i) * (D2h x - D2h q) a (rotGen i j q)| ≤
            2 * (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ * ‖b‖ := fun i j => by
        have hqi : |q j| ≤ 1 := by
          have := PiLp.norm_apply_le q j; rw [hq_norm, Real.norm_eq_abs] at this; exact this
        have hbi : |b i| ≤ ‖b‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b i
        rw [abs_mul, abs_mul]
        calc |q j| * |b i| * |(D2h x - D2h q) a (rotGen i j q)|
            ≤ (1 * ‖b‖) * (2 * (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖) :=
              mul_le_mul (mul_le_mul hqi hbi (abs_nonneg _) zero_le_one) (hgrad_rot i j a)
                (abs_nonneg _) (by positivity)
          _ = 2 * (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ * ‖b‖ := by ring
      calc |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (q j * b i) * (D2h x - D2h q) a (rotGen i j q)|
          ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              |(q j * b i) * (D2h x - D2h q) a (rotGen i j q)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1),
              (2 * (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ * ‖b‖) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcomp i j
        _ = 2 * N ^ 2 * (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ * ‖b‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one, N]
            ring
    have hterm_φ : |(_root_.fderiv ℝ (_root_.fderiv ℝ φ) x -
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) a bT| ≤ Mtot * ρ ^ γ * ‖a‖ * ‖b‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖(_root_.fderiv ℝ (_root_.fderiv ℝ φ) x -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) a bT‖
          ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x -
              _root_.fderiv ℝ (_root_.fderiv ℝ φ) q‖ * ‖a‖) * ‖bT‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ ((Mφ₃ * ‖x - q‖) * ‖a‖) * ‖b‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hD2φ_lip x hx_cl q hq_cl) (norm_nonneg _))
              hbT_norm (norm_nonneg _)
              (mul_nonneg ((norm_nonneg _).trans (hD2φ_lip x hx_cl q hq_cl)) (norm_nonneg _))
        _ ≤ ((Mtot * ρ ^ γ) * ‖a‖) * ‖b‖ := by
            rw [hx_sub_q]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul hMφ3_le hρ_le_pow_γ hρ0.le hMtot_nn) (norm_nonneg _)) (norm_nonneg _)
        _ = Mtot * ρ ^ γ * ‖a‖ * ‖b‖ := by ring
    have hsp : Δ a bT = (D2h x - D2h q) a bT +
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x -
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) a bT := by
      simp only [Δ, hD2h_def x, hD2h_def q, sub_apply]; ring
    rw [hsp]
    calc |(D2h x - D2h q) a bT + (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x -
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) a bT|
        ≤ |(D2h x - D2h q) a bT| + |(_root_.fderiv ℝ (_root_.fderiv ℝ φ) x -
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) a bT| := abs_add_le _ _
      _ ≤ 2 * N ^ 2 * (cGradL + 2) * Mtot * ρ ^ γ * ‖a‖ * ‖b‖ + Mtot * ρ ^ γ * ‖a‖ * ‖b‖ :=
          add_le_add hterm_h hterm_φ
      _ = (2 * N ^ 2 * (cGradL + 2) + 1) * Mtot * ρ ^ γ * ‖a‖ * ‖b‖ := by ring
  have hT_bd : ∀ a b : E,
      |Δ (a - ⟪a, q⟫ • q) (b - ⟪b, q⟫ • q)| ≤
        ((2 * N ^ 2 * (cGradL + 2) + 1) * Mtot * ρ ^ γ) * ‖a‖ * ‖b‖ := fun a b =>
    (hBT (a - ⟪a, q⟫ • q) b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_orthProj_le hq_norm a) (by positivity)) (norm_nonneg _))
  have hM_bd : ∀ a : E,
      |Δ q (a - ⟪a, q⟫ • q)| ≤
        ((2 * N ^ 2 * (cGradL + 2) + 1) * Mtot * ρ ^ γ) * ‖a‖ := fun a => by
    simpa [hq_norm] using hBT q a
  have hrem_bd :=
    norm_nonnormal_part_le hΔ_sym hq_norm (by positivity) (by positivity) hT_bd hM_bd
  have hpde_diff : |G (D2v x) - G (D2v q)| ≤ Mtot * ρ ^ γ := by
    rw [hpde_cl x hx_cl, hpde_cl q hq_cl]
    calc |g x - g q| ≤ Mg₁ * ‖x - q‖ := hg_lip x hx_cl q hq_cl
      _ ≤ Mtot * ρ ^ γ := by
          rw [hx_sub_q]
          exact mul_le_mul hMg1_le hρ_le_pow_γ hρ0.le hMtot_nn
  have hrec := norm_sub_le_of_pde_nonnormal hU_open hU_conv hG_diff hlam hG_ell
    (hD2v_U x hx_cl) (hD2v_U q hq_cl) hq_norm hrem_bd
  calc ‖D2v x - D2v q‖
      ≤ cRec * ((2 * N ^ 2 * (cGradL + 2) + 1) * Mtot * ρ ^ γ +
          2 * ((2 * N ^ 2 * (cGradL + 2) + 1) * Mtot * ρ ^ γ)) +
        (Mtot * ρ ^ γ) / lam := by
          have hdiv := div_le_div_of_nonneg_right hpde_diff hlam.le
          simp only [cRec, N]
          linarith [hrec, hdiv]
    _ = (cRec * (3 * (2 * N ^ 2 * (cGradL + 2) + 1)) + 1 / lam) * Mtot * ρ ^ γ := by ring

/-- Subcase 3b helper: quadratic-shift interior Evans–Krylov in the intermediate collar
`4 * ‖x - y‖ < 1 - ‖x‖ < 1 / 6`. -/
private theorem ball_evansKrylov_collar_shift
    {U : Set Bilin} {G : Bilin → ℝ} {v g : E → ℝ} {D2v : E → Bilin}
    {lam Lam γ γb γi cEK cRad cBdry Mg₁ Mg₂ Mtot : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hG_diff : DifferentiableOn ℝ G U) (hG_conc : ConcaveOn ℝ U G)
    (hG_ell : ∀ B ∈ U,
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖))
    (hγ_pos : 0 < γ) (hγ_lt_γb : γ < γb) (hγ_lt_γi : γ < γi) (hγb_lt1 : γb < 1)
    (hcEK_pos : 0 < cEK) (hcRad_pos : 0 < cRad) (hcBdry_pos : 0 < cBdry)
    (hMg₁ : 0 ≤ Mg₁) (hMg₂ : 0 ≤ Mg₂) (hMtot_nn : 0 ≤ Mtot) (hMg_le : Mg₁ + Mg₂ ≤ Mtot)
    (hIntEK : ∀ ⦃U' : Set Bilin⦄ ⦃G' : Bilin → ℝ⦄ ⦃x₀ : E⦄ ⦃R M₂' Mg₁' Mg₂' : ℝ⦄
      ⦃v' g' : E → ℝ⦄,
      IsOpen U' → Convex ℝ U' → DifferentiableOn ℝ G' U' → ConcaveOn ℝ U' G' →
      (∀ M ∈ U', (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G' M).toQuadraticForm' ξ) ∧
        (∀ η ξ : E, |η ⬝ᵥ (gradMat G' M *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)) →
      0 < R → 0 ≤ M₂' → 0 ≤ Mg₁' → 0 ≤ Mg₂' →
      ContDiffOn ℝ 4 v' (ball x₀ R) →
      ContinuousOn (_root_.fderiv ℝ (_root_.fderiv ℝ v')) (closedBall x₀ R) →
      (∀ z ∈ closedBall x₀ R, ‖_root_.fderiv ℝ (_root_.fderiv ℝ v') z‖ ≤ M₂') →
      (∀ z ∈ ball x₀ R, _root_.fderiv ℝ (_root_.fderiv ℝ v') z ∈ U') →
      ContDiffOn ℝ 2 g' (ball x₀ R) →
      (∀ z ∈ ball x₀ R, ‖_root_.fderiv ℝ g' z‖ ≤ Mg₁') →
      (∀ z ∈ ball x₀ R, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g') z‖ ≤ Mg₂') →
      (∀ z ∈ ball x₀ R, G' (_root_.fderiv ℝ (_root_.fderiv ℝ v') z) = g' z) →
      ∀ z₁ ∈ closedBall x₀ (R / 2), ∀ z₂ ∈ closedBall x₀ (R / 2),
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ v') z₁ - _root_.fderiv ℝ (_root_.fderiv ℝ v') z₂‖ ≤
          cEK * (M₂' + R * Mg₁' + R ^ 2 * Mg₂') * (‖z₁ - z₂‖ / R) ^ γi)
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hv_c4 : ContDiffOn ℝ 4 v (ball (0 : E) 1))
    (hD2v_eq : ∀ z ∈ ball (0 : E) 1, _root_.fderiv ℝ (_root_.fderiv ℝ v) z = D2v z)
    (hD2v_sym : ∀ z ∈ closedBall (0 : E) 1, ∀ a b : E, D2v z a b = D2v z b a)
    (hD2v_U : ∀ z ∈ closedBall (0 : E) 1, D2v z ∈ U)
    (hg_c2 : ContDiffOn ℝ 2 g (ball (0 : E) 1))
    (hg1_bd : ∀ z ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g z‖ ≤ Mg₁)
    (hg2_bd : ∀ z ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) z‖ ≤ Mg₂)
    (hpde : ∀ z ∈ ball (0 : E) 1, G (D2v z) = g z)
    (hbdry_hol : ∀ q₁ ∈ sphere (0 : E) 1, ∀ q₂ ∈ sphere (0 : E) 1,
      ‖D2v q₁ - D2v q₂‖ ≤ cBdry * Mtot * ‖q₁ - q₂‖ ^ γb)
    (hrad_hol : ∀ q ∈ sphere (0 : E) 1, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 →
      ‖D2v ((1 - ρ) • q) - D2v q‖ ≤ cRad * Mtot * ρ ^ γ)
    {x y : E} (hr_pos : 0 < ‖x - y‖) (h4r_lt : 4 * ‖x - y‖ < 1 - ‖x‖)
    (hd_lt6 : 1 - ‖x‖ < 1 / 6) :
    ‖D2v x - D2v y‖ ≤
      (2 * cEK * (2 * cRad + 6 * cBdry + 2)) * Mtot * ‖x - y‖ ^ γ := by
  have hγ_lt1 : γ < 1 := hγ_lt_γb.trans hγb_lt1
  set r : ℝ := ‖x - y‖
  set d : ℝ := 1 - ‖x‖
  have hd_pos : 0 < d := by linarith
  set R : ℝ := d / 2
  have hR_pos : 0 < R := by positivity
  have hsub_ball : closedBall x R ⊆ ball (0 : E) 1 := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    simp only [R] at hz
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ d / 2 + ‖x‖ := by linarith
      _ < 1 := by simp only [d]; linarith
  have hsub_open : ball x R ⊆ ball (0 : E) 1 := ball_subset_closedBall.trans hsub_ball
  have hy_R2 : y ∈ closedBall x (R / 2) := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    simp only [R]; linarith
  have hrat_pow : (r / R) ^ γi ≤ (r / R) ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hR_pos).2 (by simp only [R]; linarith)) hγ_lt_γi.le
  have hx_gt : (5 / 6 : ℝ) < ‖x‖ := by simp only [d] at hd_lt6; linarith
  have hx_pos : 0 < ‖x‖ := by linarith
  set qx : E := ‖x‖⁻¹ • x
  have hqx_sph : qx ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, show qx = ‖x‖⁻¹ • x from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hqx_cl : qx ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hqx_sph
  set B₀ : Bilin := D2v qx
  have hB₀_sym : ∀ a b : E, B₀ a b = B₀ b a := hD2v_sym qx hqx_cl
  let vT : E → ℝ := fun z => v z - (1 / 2 : ℝ) * B₀ z z
  let UT : Set Bilin := (fun M => M + B₀) ⁻¹' U
  let GT : Bilin → ℝ := fun M => G (M + B₀)
  have hUT_open : IsOpen UT := hU_open.preimage (continuous_id.add continuous_const)
  have hUT_conv : Convex ℝ UT := fun M₁ hM₁ M₂ hM₂ a b ha hb hab => by
    change (a • M₁ + b • M₂) + B₀ ∈ U
    have heq : (a • M₁ + b • M₂) + B₀ = a • (M₁ + B₀) + b • (M₂ + B₀) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [heq]; exact hU_conv hM₁ hM₂ ha hb hab
  have hGT_diff : DifferentiableOn ℝ GT UT :=
    hG_diff.comp (differentiable_id.add_const B₀).differentiableOn fun _ h => h
  have hGT_conc : ConcaveOn ℝ UT GT := by
    refine ⟨hUT_conv, fun M₁ hM₁ M₂ hM₂ a b ha hb hab => ?_⟩
    change a • G (M₁ + B₀) + b • G (M₂ + B₀) ≤ G ((a • M₁ + b • M₂) + B₀)
    have heq : (a • M₁ + b • M₂) + B₀ = a • (M₁ + B₀) + b • (M₂ + B₀) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [heq]; exact hG_conc.2 hM₁ hM₂ ha hb hab
  have hGT_ell : ∀ M ∈ UT,
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat GT M).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat GT M *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) := fun M hM => by
    rw [gradMat_comp_add]; exact hG_ell (M + B₀) hM
  have hD2vT_eq : ∀ z ∈ closedBall x R,
      _root_.fderiv ℝ (_root_.fderiv ℝ vT) z = D2v z - B₀ := fun z hz => by
    have hz_ball : z ∈ ball (0 : E) 1 := hsub_ball hz
    rw [fderiv_fderiv_sub_quadForm isOpen_ball (hv_c4.of_le (by norm_num)) hB₀_sym hz_ball,
      hD2v_eq z hz_ball]
  set M₂T : ℝ := (2 * cRad + 6 * cBdry) * Mtot * d ^ γ
  have hM₂T_nn : 0 ≤ M₂T := by positivity
  have hosc_B₀ : ∀ z ∈ closedBall x R, ‖D2v z - B₀‖ ≤ M₂T := fun z hz => by
    have hzx : ‖z - x‖ ≤ d / 2 := by rw [mem_closedBall, dist_eq_norm] at hz; exact hz
    have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hsub_ball hz)
    have hdz_pos : 0 < 1 - ‖z‖ := by linarith
    have hdz_le : 1 - ‖z‖ ≤ (3 / 2 : ℝ) * d := by
      have := norm_sub_norm_le x z
      rw [norm_sub_rev] at this
      simp only [d]; linarith
    have hz_gt : (3 / 4 : ℝ) < ‖z‖ := by linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    set qz : E := ‖z‖⁻¹ • z
    have hqz_sph : qz ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, show qz = ‖z‖⁻¹ • z from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    have hz_rep : (1 - (1 - ‖z‖)) • qz = z := by
      rw [sub_sub_cancel, show qz = ‖z‖⁻¹ • z from rfl, smul_smul,
        mul_inv_cancel₀ hz_pos.ne', one_smul]
    have hrad_z : ‖D2v z - D2v qz‖ ≤ 2 * cRad * Mtot * d ^ γ := by
      have h1 := hrad_hol qz hqz_sph (1 - ‖z‖) hdz_pos (by linarith)
      rw [hz_rep] at h1
      have hpow : (1 - ‖z‖) ^ γ ≤ 2 * d ^ γ := by
        calc (1 - ‖z‖) ^ γ ≤ ((3 / 2 : ℝ) * d) ^ γ :=
              Real.rpow_le_rpow hdz_pos.le hdz_le hγ_pos.le
          _ = (3 / 2 : ℝ) ^ γ * d ^ γ := Real.mul_rpow (by norm_num) hd_pos.le
          _ ≤ 2 * d ^ γ := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2)
                hγ_lt1.le).trans (by norm_num)) (by positivity)
      calc ‖D2v z - D2v qz‖ ≤ cRad * Mtot * (1 - ‖z‖) ^ γ := h1
        _ ≤ cRad * Mtot * (2 * d ^ γ) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 2 * cRad * Mtot * d ^ γ := by ring
    have hqz_dist2 : ‖qz - qx‖ ≤ 2 := by
      calc ‖qz - qx‖ ≤ ‖qz‖ + ‖qx‖ := norm_sub_le _ _
        _ = 2 := by
            rw [mem_sphere_zero_iff_norm.1 hqz_sph, mem_sphere_zero_iff_norm.1 hqx_sph]; norm_num
    have hqz_dist3 : ‖qz - qx‖ ≤ 3 * d := by
      calc ‖qz - qx‖ ≤ 2 * ‖z - x‖ / ‖z‖ := norm_unit_sub_unit_le hz_pos hx_pos
        _ ≤ 2 * (d / 2) / (3 / 4 : ℝ) :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) hz_gt.le
        _ ≤ 3 * d := by linarith
    have hqz_pow : ‖qz - qx‖ ^ γb ≤ 6 * d ^ γ := by
      calc ‖qz - qx‖ ^ γb ≤ 2 * ‖qz - qx‖ ^ γ :=
            rpow_le_two_mul_rpow hγ_pos hγ_lt_γb hγb_lt1 (norm_nonneg _) hqz_dist2
        _ ≤ 2 * (3 * d) ^ γ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hqz_dist3 hγ_pos.le)
              (by norm_num)
        _ = 2 * ((3 : ℝ) ^ γ * d ^ γ) := by rw [Real.mul_rpow (by norm_num) hd_pos.le]
        _ ≤ 2 * (3 * d ^ γ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (by
                simpa using Real.rpow_le_rpow_of_exponent_le
                  (by norm_num : (1 : ℝ) ≤ 3) hγ_lt1.le) (by positivity)) (by norm_num)
        _ = 6 * d ^ γ := by ring
    have hbdry_z : ‖D2v qz - B₀‖ ≤ 6 * cBdry * Mtot * d ^ γ := by
      calc ‖D2v qz - D2v qx‖ ≤ cBdry * Mtot * ‖qz - qx‖ ^ γb := hbdry_hol qz hqz_sph qx hqx_sph
        _ ≤ cBdry * Mtot * (6 * d ^ γ) := mul_le_mul_of_nonneg_left hqz_pow (by positivity)
        _ = 6 * cBdry * Mtot * d ^ γ := by ring
    have hsp : D2v z - B₀ = (D2v z - D2v qz) + (D2v qz - B₀) := by abel
    rw [hsp]
    calc ‖(D2v z - D2v qz) + (D2v qz - B₀)‖
        ≤ ‖D2v z - D2v qz‖ + ‖D2v qz - B₀‖ := norm_add_le _ _
      _ ≤ 2 * cRad * Mtot * d ^ γ + 6 * cBdry * Mtot * d ^ γ := add_le_add hrad_z hbdry_z
      _ = M₂T := by simp only [M₂T]; ring
  have hEK_sh := hIntEK hUT_open hUT_conv hGT_diff hGT_conc hGT_ell hR_pos hM₂T_nn hMg₁ hMg₂
    (contDiffOn_sub_quadForm (hv_c4.mono hsub_open))
    (((hD2v_cont.mono (hsub_ball.trans ball_subset_closedBall)).sub continuousOn_const).congr
      hD2vT_eq)
    (fun z hz => by rw [hD2vT_eq z hz]; exact hosc_B₀ z hz)
    (fun z hz => by
      rw [hD2vT_eq z (ball_subset_closedBall hz)]
      change (D2v z - B₀) + B₀ ∈ U
      rw [sub_add_cancel]; exact hD2v_U z (ball_subset_closedBall (hsub_open hz)))
    (hg_c2.mono hsub_open) (fun z hz => hg1_bd z (hsub_open hz))
    (fun z hz => hg2_bd z (hsub_open hz))
    (fun z hz => by
      rw [hD2vT_eq z (ball_subset_closedBall hz)]
      change G ((D2v z - B₀) + B₀) = g z
      rw [sub_add_cancel]; exact hpde z (hsub_open hz))
    x (mem_closedBall_self (by positivity)) y hy_R2
  rw [hD2vT_eq x (mem_closedBall_self hR_pos.le),
    hD2vT_eq y (closedBall_subset_closedBall (by linarith) hy_R2), sub_sub_sub_cancel_right]
    at hEK_sh
  have hd_le_pow : d ≤ d ^ γ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hd_pos (by linarith : d ≤ 1) hγ_lt1.le
  have hM_sh : M₂T + R * Mg₁ + R ^ 2 * Mg₂ ≤ (2 * cRad + 6 * cBdry + 2) * Mtot * d ^ γ := by
    have hR_le_d : R ≤ d ^ γ := (by simp only [R]; linarith : R ≤ d).trans hd_le_pow
    have hR2_le_d : R ^ 2 ≤ d ^ γ := (by simp only [R]; nlinarith : R ^ 2 ≤ d).trans hd_le_pow
    have hadd : R * Mg₁ + R ^ 2 * Mg₂ ≤ 2 * Mtot * d ^ γ := by
      calc R * Mg₁ + R ^ 2 * Mg₂ ≤ d ^ γ * Mg₁ + d ^ γ * Mg₂ :=
            add_le_add (mul_le_mul_of_nonneg_right hR_le_d hMg₁)
              (mul_le_mul_of_nonneg_right hR2_le_d hMg₂)
        _ = (Mg₁ + Mg₂) * d ^ γ := by ring
        _ ≤ 2 * Mtot * d ^ γ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    simp only [M₂T]; linarith
  have hrat_sh : (r / R) ^ γi ≤ 2 * r ^ γ / d ^ γ := by
    have h2g : (2 : ℝ) ^ γ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ_lt1.le
    calc (r / R) ^ γi ≤ (r / R) ^ γ := hrat_pow
      _ = ((2 * r) / d) ^ γ := by
          congr 1; simp only [R]; field_simp [hd_pos.ne']
      _ = (2 * r) ^ γ / d ^ γ := Real.div_rpow (by positivity) hd_pos.le γ
      _ = ((2 : ℝ) ^ γ * r ^ γ) / d ^ γ := by rw [Real.mul_rpow (by norm_num) hr_pos.le]
      _ ≤ (2 * r ^ γ) / d ^ γ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2g (by positivity))
            (by positivity)
      _ = 2 * r ^ γ / d ^ γ := by ring
  calc ‖D2v x - D2v y‖
      ≤ cEK * (M₂T + R * Mg₁ + R ^ 2 * Mg₂) * (r / R) ^ γi := hEK_sh
    _ ≤ (cEK * ((2 * cRad + 6 * cBdry + 2) * Mtot * d ^ γ)) * (2 * r ^ γ / d ^ γ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_sh hcEK_pos.le) hrat_sh (by positivity)
          (by positivity)
    _ = (2 * cEK * (2 * cRad + 6 * cBdry + 2)) * Mtot * r ^ γ := by
        field_simp [(Real.rpow_pos_of_pos hd_pos γ).ne']

/-- Step 4 helper: global patching for ordered pairs `‖x‖ ≤ ‖y‖` on `closedBall 0 1`. -/
private theorem ball_evansKrylov_pair_ordered
    {U : Set Bilin} {G : Bilin → ℝ} {v g : E → ℝ} {D2v : E → Bilin}
    {lam Lam γ γb γi cEK cRad cBdry M₂ Mg₁ Mg₂ Mtot : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hG_diff : DifferentiableOn ℝ G U) (hG_conc : ConcaveOn ℝ U G)
    (hG_ell : ∀ B ∈ U,
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖))
    (hγ_pos : 0 < γ) (hγ_lt_γb : γ < γb) (hγ_lt_γi : γ < γi) (hγb_lt1 : γb < 1)
    (hcEK_pos : 0 < cEK) (hcRad_pos : 0 < cRad) (hcBdry_pos : 0 < cBdry)
    (hM₂ : 0 ≤ M₂) (hMg₁ : 0 ≤ Mg₁) (hMg₂ : 0 ≤ Mg₂) (hMtot_nn : 0 ≤ Mtot)
    (hM_sum_le : M₂ + Mg₁ + Mg₂ ≤ Mtot)
    (hIntEK : ∀ ⦃U' : Set Bilin⦄ ⦃G' : Bilin → ℝ⦄ ⦃x₀ : E⦄ ⦃R M₂' Mg₁' Mg₂' : ℝ⦄
      ⦃v' g' : E → ℝ⦄,
      IsOpen U' → Convex ℝ U' → DifferentiableOn ℝ G' U' → ConcaveOn ℝ U' G' →
      (∀ M ∈ U', (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G' M).toQuadraticForm' ξ) ∧
        (∀ η ξ : E, |η ⬝ᵥ (gradMat G' M *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)) →
      0 < R → 0 ≤ M₂' → 0 ≤ Mg₁' → 0 ≤ Mg₂' →
      ContDiffOn ℝ 4 v' (ball x₀ R) →
      ContinuousOn (_root_.fderiv ℝ (_root_.fderiv ℝ v')) (closedBall x₀ R) →
      (∀ z ∈ closedBall x₀ R, ‖_root_.fderiv ℝ (_root_.fderiv ℝ v') z‖ ≤ M₂') →
      (∀ z ∈ ball x₀ R, _root_.fderiv ℝ (_root_.fderiv ℝ v') z ∈ U') →
      ContDiffOn ℝ 2 g' (ball x₀ R) →
      (∀ z ∈ ball x₀ R, ‖_root_.fderiv ℝ g' z‖ ≤ Mg₁') →
      (∀ z ∈ ball x₀ R, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g') z‖ ≤ Mg₂') →
      (∀ z ∈ ball x₀ R, G' (_root_.fderiv ℝ (_root_.fderiv ℝ v') z) = g' z) →
      ∀ z₁ ∈ closedBall x₀ (R / 2), ∀ z₂ ∈ closedBall x₀ (R / 2),
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ v') z₁ - _root_.fderiv ℝ (_root_.fderiv ℝ v') z₂‖ ≤
          cEK * (M₂' + R * Mg₁' + R ^ 2 * Mg₂') * (‖z₁ - z₂‖ / R) ^ γi)
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hv_c4 : ContDiffOn ℝ 4 v (ball (0 : E) 1))
    (hD2v_eq : ∀ z ∈ ball (0 : E) 1, _root_.fderiv ℝ (_root_.fderiv ℝ v) z = D2v z)
    (hD2v_sym : ∀ z ∈ closedBall (0 : E) 1, ∀ a b : E, D2v z a b = D2v z b a)
    (hD2v_bd : ∀ z ∈ closedBall (0 : E) 1, ‖D2v z‖ ≤ M₂)
    (hD2v_U : ∀ z ∈ closedBall (0 : E) 1, D2v z ∈ U)
    (hg_c2 : ContDiffOn ℝ 2 g (ball (0 : E) 1))
    (hg1_bd : ∀ z ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g z‖ ≤ Mg₁)
    (hg2_bd : ∀ z ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) z‖ ≤ Mg₂)
    (hpde : ∀ z ∈ ball (0 : E) 1, G (D2v z) = g z)
    (hbdry_hol : ∀ q₁ ∈ sphere (0 : E) 1, ∀ q₂ ∈ sphere (0 : E) 1,
      ‖D2v q₁ - D2v q₂‖ ≤ cBdry * Mtot * ‖q₁ - q₂‖ ^ γb)
    (hrad_hol : ∀ q ∈ sphere (0 : E) 1, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 →
      ‖D2v ((1 - ρ) • q) - D2v q‖ ≤ cRad * Mtot * ρ ^ γ)
    {x y : E} (hx : x ∈ closedBall (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1)
    (hxy_norm : ‖x‖ ≤ ‖y‖) :
    ‖D2v x - D2v y‖ ≤
      max (max (32 : ℝ) (8 * cRad + 18 * cBdry))
        (max (24 * cEK) (2 * cEK * (2 * cRad + 6 * cBdry + 2))) * Mtot * ‖x - y‖ ^ γ := by
  have hγ_lt1 : γ < 1 := hγ_lt_γb.trans hγb_lt1
  set cBig : ℝ := 32
  set cNear : ℝ := 8 * cRad + 18 * cBdry
  set cMid : ℝ := 24 * cEK
  set cShift : ℝ := 2 * cEK * (2 * cRad + 6 * cBdry + 2)
  set cBEK : ℝ := max (max cBig cNear) (max cMid cShift)
  set r : ℝ := ‖x - y‖
  set d : ℝ := 1 - ‖x‖
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
  have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
  by_cases hr0 : r = 0
  · have hxy_eq : x = y := sub_eq_zero.1 (norm_eq_zero.1 hr0)
    subst hxy_eq
    have hcBEK_nn : 0 ≤ cBEK := le_trans (by norm_num : (0 : ℝ) ≤ 32)
      ((le_max_left _ _).trans (le_max_left _ _))
    simp only [sub_self, norm_zero]
    positivity
  have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
  by_cases hbig : (1 / 16 : ℝ) ≤ r
  · have hpow_ge : (1 / 16 : ℝ) ≤ r ^ γ := by
      have h1 : (1 / 16 : ℝ) ≤ (1 / 16 : ℝ) ^ γ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 16)
          (by norm_num : (1 / 16 : ℝ) ≤ 1) hγ_lt1.le
      exact h1.trans (Real.rpow_le_rpow (by norm_num) hbig hγ_pos.le)
    have hcBig_le : cBig ≤ cBEK := (le_max_left _ _).trans (le_max_left _ _)
    calc ‖D2v x - D2v y‖ ≤ ‖D2v x‖ + ‖D2v y‖ := norm_sub_le _ _
      _ ≤ M₂ + M₂ := add_le_add (hD2v_bd x hx) (hD2v_bd y hy)
      _ ≤ 2 * Mtot := by linarith
      _ = cBig * Mtot * (1 / 16 : ℝ) := by simp only [cBig]; ring
      _ ≤ cBig * Mtot * r ^ γ := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ ≤ cBEK * Mtot * r ^ γ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcBig_le hMtot_nn) (by positivity)
  have hr_lt : r < 1 / 16 := not_le.1 hbig
  by_cases hnear : d ≤ 4 * r
  · have hd_le4 : d ≤ 1 / 4 := by linarith
    have hx_ge : (3 / 4 : ℝ) ≤ ‖x‖ := by simp only [d] at hd_le4; linarith
    have hx_pos : 0 < ‖x‖ := by linarith
    have hy_pos : 0 < ‖y‖ := hx_pos.trans_le hxy_norm
    set qx : E := ‖x‖⁻¹ • x
    set qy : E := ‖y‖⁻¹ • y
    have hqx_sph : qx ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, show qx = ‖x‖⁻¹ • x from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hqy_sph : qy ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, show qy = ‖y‖⁻¹ • y from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have hrad_pt : ∀ z : E, ‖z‖ ≤ 1 → 0 < ‖z‖ → 1 - ‖z‖ ≤ 4 * r →
        ‖D2v z - D2v (‖z‖⁻¹ • z)‖ ≤ 4 * cRad * Mtot * r ^ γ := fun z hz1 hz_pos hdz => by
      by_cases hdz0 : 1 - ‖z‖ = 0
      · have hz_eq : ‖z‖ = 1 := by linarith
        have : ‖z‖⁻¹ • z = z := by rw [hz_eq, inv_one, one_smul]
        rw [this, sub_self, norm_zero]; positivity
      · have hdz_pos : 0 < 1 - ‖z‖ := lt_of_le_of_ne (by linarith) (Ne.symm hdz0)
        have hqz_sph : ‖z‖⁻¹ • z ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
        have hz_rep : (1 - (1 - ‖z‖)) • (‖z‖⁻¹ • z) = z := by
          rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
        have h1 := hrad_hol (‖z‖⁻¹ • z) hqz_sph (1 - ‖z‖) hdz_pos (by linarith)
        rw [hz_rep] at h1
        have hpow4 : (1 - ‖z‖) ^ γ ≤ 4 * r ^ γ := by
          calc (1 - ‖z‖) ^ γ ≤ (4 * r) ^ γ := Real.rpow_le_rpow hdz_pos.le hdz hγ_pos.le
            _ = (4 : ℝ) ^ γ * r ^ γ := Real.mul_rpow (by norm_num) hr_pos.le
            _ ≤ 4 * r ^ γ := mul_le_mul_of_nonneg_right
                (by
                  simpa using Real.rpow_le_rpow_of_exponent_le
                    (by norm_num : (1 : ℝ) ≤ 4) hγ_lt1.le) (by positivity)
        calc ‖D2v z - D2v (‖z‖⁻¹ • z)‖ ≤ cRad * Mtot * (1 - ‖z‖) ^ γ := h1
          _ ≤ cRad * Mtot * (4 * r ^ γ) := mul_le_mul_of_nonneg_left hpow4 (by positivity)
          _ = 4 * cRad * Mtot * r ^ γ := by ring
    have hqx_bd : ‖D2v x - D2v qx‖ ≤ 4 * cRad * Mtot * r ^ γ := hrad_pt x hx1 hx_pos hnear
    have hqy_bd : ‖D2v y - D2v qy‖ ≤ 4 * cRad * Mtot * r ^ γ :=
      hrad_pt y hy1 hy_pos (by simp only [d] at hnear; linarith)
    have hq_dist_le2 : ‖qx - qy‖ ≤ 2 := by
      calc ‖qx - qy‖ ≤ ‖qx‖ + ‖qy‖ := norm_sub_le _ _
        _ = 2 := by
            rw [mem_sphere_zero_iff_norm.1 hqx_sph, mem_sphere_zero_iff_norm.1 hqy_sph]; norm_num
    have hq_dist_le9 : ‖qx - qy‖ ≤ 9 * r := by
      calc ‖qx - qy‖ ≤ 2 * r / ‖x‖ := norm_unit_sub_unit_le hx_pos hy_pos
        _ ≤ 2 * r / (3 / 4 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hx_ge
        _ ≤ 9 * r := by linarith
    have hq_pow : ‖qx - qy‖ ^ γb ≤ 18 * r ^ γ := by
      calc ‖qx - qy‖ ^ γb ≤ 2 * ‖qx - qy‖ ^ γ :=
            rpow_le_two_mul_rpow hγ_pos hγ_lt_γb hγb_lt1 (norm_nonneg _) hq_dist_le2
        _ ≤ 2 * (9 * r) ^ γ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hq_dist_le9 hγ_pos.le)
              (by norm_num)
        _ = 2 * ((9 : ℝ) ^ γ * r ^ γ) := by rw [Real.mul_rpow (by norm_num) hr_pos.le]
        _ ≤ 2 * (9 * r ^ γ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (by
                simpa using Real.rpow_le_rpow_of_exponent_le
                  (by norm_num : (1 : ℝ) ≤ 9) hγ_lt1.le) (by positivity)) (by norm_num)
        _ = 18 * r ^ γ := by ring
    have hbdry_pair : ‖D2v qx - D2v qy‖ ≤ 18 * cBdry * Mtot * r ^ γ := by
      calc ‖D2v qx - D2v qy‖ ≤ cBdry * Mtot * ‖qx - qy‖ ^ γb := hbdry_hol qx hqx_sph qy hqy_sph
        _ ≤ cBdry * Mtot * (18 * r ^ γ) := mul_le_mul_of_nonneg_left hq_pow (by positivity)
        _ = 18 * cBdry * Mtot * r ^ γ := by ring
    have hcNear_le : cNear ≤ cBEK := (le_max_right _ _).trans (le_max_left _ _)
    have hsp : D2v x - D2v y = (D2v x - D2v qx) + (D2v qx - D2v qy) + (D2v qy - D2v y) := by abel
    rw [hsp]
    calc ‖(D2v x - D2v qx) + (D2v qx - D2v qy) + (D2v qy - D2v y)‖
        ≤ ‖D2v x - D2v qx‖ + ‖D2v qx - D2v qy‖ + ‖D2v qy - D2v y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖D2v x - D2v qx‖ + ‖D2v qx - D2v qy‖ + ‖D2v y - D2v qy‖ := by
          rw [norm_sub_rev (D2v qy) (D2v y)]
      _ ≤ 4 * cRad * Mtot * r ^ γ + 18 * cBdry * Mtot * r ^ γ + 4 * cRad * Mtot * r ^ γ := by
          linarith
      _ = cNear * Mtot * r ^ γ := by simp only [cNear]; ring
      _ ≤ cBEK * Mtot * r ^ γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcNear_le hMtot_nn)
            (by positivity)
  have h4r_lt : 4 * r < d := not_le.1 hnear
  have hd_pos : 0 < d := by linarith
  by_cases hmid : (1 / 6 : ℝ) ≤ d
  · set R : ℝ := d / 2
    have hR_pos : 0 < R := by positivity
    have hR_le1 : R ≤ 1 := by simp only [R, d]; linarith [norm_nonneg x]
    have hsub_ball : closedBall x R ⊆ ball (0 : E) 1 := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      simp only [R] at hz
      rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ d / 2 + ‖x‖ := by linarith
        _ < 1 := by simp only [d]; linarith
    have hsub_open : ball x R ⊆ ball (0 : E) 1 := ball_subset_closedBall.trans hsub_ball
    have hy_R2 : y ∈ closedBall x (R / 2) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; simp only [R]; linarith
    have hEK := hIntEK hU_open hU_conv hG_diff hG_conc hG_ell hR_pos hM₂ hMg₁ hMg₂
      (hv_c4.mono hsub_open)
      ((hD2v_cont.mono (hsub_ball.trans ball_subset_closedBall)).congr fun z hz =>
        hD2v_eq z (hsub_ball hz))
      (fun z hz => by
        rw [hD2v_eq z (hsub_ball hz)]; exact hD2v_bd z (ball_subset_closedBall (hsub_ball hz)))
      (fun z hz => by
        rw [hD2v_eq z (hsub_open hz)]; exact hD2v_U z (ball_subset_closedBall (hsub_open hz)))
      (hg_c2.mono hsub_open) (fun z hz => hg1_bd z (hsub_open hz))
      (fun z hz => hg2_bd z (hsub_open hz))
      (fun z hz => by rw [hD2v_eq z (hsub_open hz)]; exact hpde z (hsub_open hz))
      x (mem_closedBall_self (by positivity)) y hy_R2
    rw [hD2v_eq x (hsub_ball (mem_closedBall_self hR_pos.le)),
      hD2v_eq y (hsub_ball (closedBall_subset_closedBall (by linarith) hy_R2))] at hEK
    have hM_le : M₂ + R * Mg₁ + R ^ 2 * Mg₂ ≤ Mtot := by
      have hR2 : R ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hR_pow_ge : (1 / 12 : ℝ) ≤ R ^ γ := by
      have h1 : (1 / 12 : ℝ) ≤ (1 / 12 : ℝ) ^ γ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 12)
          (by norm_num : (1 / 12 : ℝ) ≤ 1) hγ_lt1.le
      exact h1.trans (Real.rpow_le_rpow (by norm_num) (by simp only [R]; linarith) hγ_pos.le)
    have hrat_pow : (r / R) ^ γi ≤ (r / R) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity)
        ((div_le_one hR_pos).2 (by simp only [R]; linarith)) hγ_lt_γi.le
    have hrat_bd : (r / R) ^ γi ≤ 24 * r ^ γ := by
      calc (r / R) ^ γi ≤ (r / R) ^ γ := hrat_pow
        _ = r ^ γ / R ^ γ := Real.div_rpow hr_pos.le hR_pos.le γ
        _ ≤ r ^ γ / (1 / 12 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hR_pow_ge
        _ ≤ 24 * r ^ γ := by
            have : 0 ≤ r ^ γ := by positivity
            linarith
    have hcMid_le : cMid ≤ cBEK := (le_max_left _ _).trans (le_max_right _ _)
    calc ‖D2v x - D2v y‖
        ≤ cEK * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (r / R) ^ γi := hEK
      _ ≤ (cEK * Mtot) * (24 * r ^ γ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_le hcEK_pos.le) hrat_bd (by positivity)
            (by positivity)
      _ = cMid * Mtot * r ^ γ := by simp only [cMid]; ring
      _ ≤ cBEK * Mtot * r ^ γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcMid_le hMtot_nn)
            (by positivity)
  · have hsh := ball_evansKrylov_collar_shift hU_open hU_conv hG_diff hG_conc hG_ell
      hγ_pos hγ_lt_γb hγ_lt_γi hγb_lt1 hcEK_pos hcRad_pos hcBdry_pos
      hMg₁ hMg₂ hMtot_nn (by linarith) hIntEK hD2v_cont hv_c4 hD2v_eq hD2v_sym hD2v_U
      hg_c2 hg1_bd hg2_bd hpde hbdry_hol hrad_hol hr_pos h4r_lt (not_le.1 hmid)
    have hcShift_le : cShift ≤ cBEK := (le_max_right _ _).trans (le_max_right _ _)
    exact hsh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcShift_le hMtot_nn) (by positivity))

/-- Extend `G (D2v x) = g x` from `ball 0 1` to `closedBall 0 1` by continuity along radii. -/
private theorem ball_pde_closedBall
    {U : Set Bilin} {G : Bilin → ℝ} {g : E → ℝ} {D2v : E → Bilin}
    (hU_open : IsOpen U) (hG_diff : DifferentiableOn ℝ G U)
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hD2v_U : ∀ x ∈ closedBall (0 : E) 1, D2v x ∈ U)
    (hg_cont : ContinuousOn g (closedBall (0 : E) 1))
    (hpde : ∀ x ∈ ball (0 : E) 1, G (D2v x) = g x) :
    ∀ q ∈ closedBall (0 : E) 1, G (D2v q) = g q := fun q hq => by
  have hseq_mem : ∀ m : ℕ, (1 - (1 : ℝ) / ((m : ℝ) + 2)) • q ∈ ball (0 : E) 1 := fun m => by
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 2) := div_pos one_pos hm
    have hlt1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one hm).2 (by linarith)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith only [hlt1])]
    calc (1 - 1 / ((m : ℝ) + 2)) * ‖q‖
        ≤ (1 - 1 / ((m : ℝ) + 2)) * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hq) (by linarith only [hlt1])
      _ < 1 := by linarith only [hpos]
  have hrad : Tendsto (fun m : ℕ => (1 - (1 : ℝ) / ((m : ℝ) + 2)) • q) atTop
      (𝓝[closedBall (0 : E) 1] q) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun m => ball_subset_closedBall (hseq_mem m))
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul_const q
  have hG_at : ContinuousAt G (D2v q) :=
    (hG_diff.differentiableAt (hU_open.mem_nhds (hD2v_U q hq))).continuousAt
  have hlim1 : Tendsto (fun m : ℕ => G (D2v ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q)))
      atTop (𝓝 (G (D2v q))) :=
    hG_at.tendsto.comp ((hD2v_cont q hq).tendsto.comp hrad)
  have hlim2 : Tendsto (fun m : ℕ => g ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q))
      atTop (𝓝 (g q)) := (hg_cont q hq).tendsto.comp hrad
  have heq : (fun m : ℕ => G (D2v ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q))) =
      fun m : ℕ => g ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q) :=
    funext fun m => hpde _ (hseq_mem m)
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Step 1 helper: boundary Krylov estimates for each shifted angular derivative
`rotDeriv Dh i j`. -/
private theorem ball_rotDeriv_krylov_bounds
    {U : Set Bilin} {G : Bilin → ℝ} {v φ g : E → ℝ} {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin}
    {lam Lam γb Cb Mg₁ Mφ₂ Mφ₃ : ℝ}
    (hU_open : IsOpen U) (hG_diff : DifferentiableOn ℝ G U)
    (hG_orth : ∀ (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin), B ∈ U → (∀ a b : E, B a b = B b a) →
      G (conjBilin Q B) = G B)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hG_ell : ∀ B ∈ U,
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖))
    (hγb_pos : 0 < γb)
    (hBdryKry : ∀ ⦃lam' Lam' K : ℝ⦄ ⦃a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ⦄ ⦃w : E → ℝ⦄,
      0 ≤ K → UniformlyEllipticOn (ball (0 : E) 1) a lam' Lam' → Lam' ≤ (Lam / lam) * lam' →
      ContinuousOn w (closedBall (0 : E) 1) → ContDiffOn ℝ 2 w (ball (0 : E) 1) →
      (∀ q ∈ sphere (0 : E) 1, w q = 0) →
      (∀ x ∈ ball (0 : E) 1,
        |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ w) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ K) →
      ∃ ℓ : E → ℝ,
        (∀ q ∈ sphere (0 : E) 1, |ℓ q| ≤ K / lam') ∧
        (∀ q ∈ sphere (0 : E) 1, ∀ x ∈ ball (0 : E) 1,
          |w x / ballDist x - ℓ q| ≤ Cb * (K / lam') * ‖x - q‖ ^ γb) ∧
        (∀ q₁ ∈ sphere (0 : E) 1, ∀ q₂ ∈ sphere (0 : E) 1,
          |ℓ q₁ - ℓ q₂| ≤ 3 * Cb * (K / lam') * ‖q₁ - q₂‖ ^ γb))
    (hMg₁ : 0 ≤ Mg₁) (hMφ₂ : 0 ≤ Mφ₂) (hMφ₃ : 0 ≤ Mφ₃)
    (hv_cont : ContinuousOn v (closedBall (0 : E) 1))
    (hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1))
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hv_c3 : ContDiffOn ℝ 3 v (ball (0 : E) 1))
    (hjet : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x ∧ HasFDerivAt Dv (D2v x) x)
    (hD2v_eq : ∀ x ∈ ball (0 : E) 1, _root_.fderiv ℝ (_root_.fderiv ℝ v) x = D2v x)
    (hD2v_U : ∀ x ∈ closedBall (0 : E) 1, D2v x ∈ U)
    (hφ_c3 : ContDiff ℝ 3 φ)
    (hφ2_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hφ3_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃)
    (hv_bdry : ∀ q ∈ sphere (0 : E) 1, v q = φ q)
    (hg_c2 : ContDiffOn ℝ 2 g (ball (0 : E) 1))
    (hg1_bd : ∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ Mg₁)
    (hpde : ∀ x ∈ ball (0 : E) 1, G (D2v x) = g x)
    (i j : Fin (n + 1)) :
    let Dh : E → E →L[ℝ] ℝ := fun x => Dv x - _root_.fderiv ℝ φ x
    let D2h : E → Bilin := fun x => D2v x - _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
    let K : ℝ := Mg₁ + (n + 1 : ℝ) ^ 2 * Lam * (Mφ₃ + 2 * Mφ₂)
    (∀ q ∈ sphere (0 : E) 1, |D2h q q (rotGen i j q)| ≤ K / lam) ∧
    (∀ q ∈ sphere (0 : E) 1, ∀ x ∈ ball (0 : E) 1,
      |rotDeriv Dh i j x / ballDist x + D2h q q (rotGen i j q)| ≤
        Cb * (K / lam) * ‖x - q‖ ^ γb) ∧
    (∀ q₁ ∈ sphere (0 : E) 1, ∀ q₂ ∈ sphere (0 : E) 1,
      |D2h q₁ q₁ (rotGen i j q₁) - D2h q₂ q₂ (rotGen i j q₂)| ≤
        3 * Cb * (K / lam) * ‖q₁ - q₂‖ ^ γb) := by
  intro Dh D2h K
  have hLam_nn : 0 ≤ Lam := (hlam.trans_le hlamLam).le
  have hK_nn : 0 ≤ K := by positivity
  let h : E → ℝ := fun x => v x - φ x
  have hφ_d1 : ∀ x : E, HasFDerivAt φ (_root_.fderiv ℝ φ x) x := fun x =>
    ((hφ_c3.of_le (by norm_num) : ContDiff ℝ 1 φ).differentiable one_ne_zero x).hasFDerivAt
  have hφ_d2 : ∀ x : E, HasFDerivAt (_root_.fderiv ℝ φ)
      (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x) x := fun x =>
    (((hφ_c3.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt
  have hh_cont : ContinuousOn h (closedBall (0 : E) 1) :=
    hv_cont.sub hφ_c3.continuous.continuousOn
  have hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1) :=
    hDv_cont.sub (hφ_c3.continuous_fderiv (by norm_num)).continuousOn
  have hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1) :=
    hD2v_cont.sub
      ((hφ_c3.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
  have hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x := fun x hx =>
    (hjet x hx).1.fun_sub (hφ_d1 x)
  have hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x := fun x hx =>
    (hjet x hx).2.fun_sub (hφ_d2 x)
  have hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0 := fun q hq => sub_eq_zero.2 (hv_bdry q hq)
  let aMat : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x => gradMat G (D2v x)
  have ha_ell : UniformlyEllipticOn (ball (0 : E) 1) aMat lam Lam := by
    rw [uniformlyEllipticOn_iff]
    exact ⟨hlam, hlamLam, fun x hx => hG_ell (D2v x) (hD2v_U x (ball_subset_closedBall hx))⟩
  have hw_eq_ball : ∀ x ∈ ball (0 : E) 1,
      rotDeriv Dh i j x = rotDeriv (_root_.fderiv ℝ (v - φ)) i j x := fun x hx => by
    have hfd : _root_.fderiv ℝ (v - φ) x = Dh x := ((hjet x hx).1.fun_sub (hφ_d1 x)).fderiv
    change Dh x (rotGen i j x) = _root_.fderiv ℝ (v - φ) x (rotGen i j x)
    rw [hfd]
  have hw_c2 : ContDiffOn ℝ 2 (rotDeriv Dh i j) (ball (0 : E) 1) :=
    (contDiffOn_rotDeriv isOpen_ball (hv_c3.sub hφ_c3.contDiffOn) i j).congr hw_eq_ball
  have hw_pde : ∀ x ∈ ball (0 : E) 1,
      |∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        aMat x a b * _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv Dh i j)) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ K := fun x hx => by
    have hev : rotDeriv Dh i j =ᶠ[𝓝 x] rotDeriv (_root_.fderiv ℝ (v - φ)) i j :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hw_eq_ball
    have hD2_eq : _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv Dh i j)) x =
        _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ (v - φ)) i j)) x :=
      (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).fderiv_eq
    simp only [aMat, hD2_eq, ← hD2v_eq x hx]
    exact abs_sum_gradMat_fderiv_fderiv_rotDeriv_sub_le hU_open hG_diff hG_orth
      (hG_ell _ (by rw [hD2v_eq x hx]; exact hD2v_U x (ball_subset_closedBall hx))).2
      hv_c3 hφ_c3.contDiffOn
      (fun y hy => by rw [hD2v_eq y hy]; exact hD2v_U y (ball_subset_closedBall hy))
      ((hg_c2.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
      (fun y hy => by rw [hD2v_eq y hy]; exact hpde y hy)
      hx (hg1_bd x hx) (hφ2_bd x (ball_subset_closedBall hx))
      (hφ3_bd x (ball_subset_closedBall hx)) i j
  obtain ⟨ℓ, hℓ_abs, hℓ_hol, hℓ_bdry⟩ := hBdryKry hK_nn ha_ell
    (le_of_eq (div_mul_cancel₀ _ hlam.ne').symm)
    (continuousOn_rotDeriv hDh_cont i j) hw_c2
    (fun q hq => ball_jet_rotDeriv_eq_zero_of_mem_sphere hh_cont hDh_cont hDh_eq hh_zero i j hq)
    hw_pde
  have hℓ_eq : ∀ q ∈ sphere (0 : E) 1, ℓ q = -D2h q q (rotGen i j q) := fun q hq =>
    eq_neg_secondFDeriv_rotGen_of_ballDist_holder hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
      hh_zero i j hq hγb_pos (hℓ_hol q hq)
  refine ⟨fun q hq => by
      have h1 := hℓ_abs q hq; rw [hℓ_eq q hq, abs_neg] at h1; exact h1,
    fun q hq x hx => by
      have h1 := hℓ_hol q hq x hx; rw [hℓ_eq q hq, sub_neg_eq_add] at h1; exact h1,
    fun q₁ hq₁ q₂ hq₂ => by
      have h1 := hℓ_bdry q₁ hq₁ q₂ hq₂
      rw [hℓ_eq q₁ hq₁, hℓ_eq q₂ hq₂,
        show -D2h q₁ q₁ (rotGen i j q₁) - -D2h q₂ q₂ (rotGen i j q₂) =
          -(D2h q₁ q₁ (rotGen i j q₁) - D2h q₂ q₂ (rotGen i j q₂)) by ring, abs_neg] at h1
      exact h1⟩

/-- **Global boundary-to-interior Evans–Krylov $C^{2,\gamma}$ estimate on the unit ball**:
for any ellipticity constants `0 < lam ≤ Lam`, there exist `γ ∈ (0, 1)` and `cBEK > 0` depending
only on `n, lam, Lam` such that for any orthogonally invariant, concave, uniformly elliptic
equation `G (D2v x) = g x` on `B₁(0)` with smooth boundary data `v = φ` on `∂B₁(0)`, the
continuous second-jet field `D2v` on `closedBall 0 1` satisfies
`‖D2v x - D2v y‖ ≤ cBEK * (M₁ + M₂ + Mg₁ + Mg₂ + Mφ₁ + Mφ₂ + Mφ₃) * ‖x - y‖ ^ γ`
for all `x, y ∈ closedBall (0 : E) 1`. -/
theorem exists_ball_evansKrylov_holder {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (γ cBEK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < cBEK ∧
      ∀ ⦃U : Set Bilin⦄ ⦃G : Bilin → ℝ⦄ ⦃M₁ M₂ Mg₁ Mg₂ Mφ₁ Mφ₂ Mφ₃ : ℝ⦄
        ⦃v φ g : E → ℝ⦄ ⦃Dv : E → E →L[ℝ] ℝ⦄ ⦃D2v : E → Bilin⦄,
        IsOpen U → Convex ℝ U → DifferentiableOn ℝ G U → ConcaveOn ℝ U G →
        (∀ (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin), B ∈ U → (∀ a b : E, B a b = B b a) →
          G (conjBilin Q B) = G B) →
        (∀ B ∈ U,
          (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
          (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)) →
        0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ Mg₁ → 0 ≤ Mg₂ → 0 ≤ Mφ₁ → 0 ≤ Mφ₂ → 0 ≤ Mφ₃ →
        ContinuousOn v (closedBall (0 : E) 1) →
        ContinuousOn Dv (closedBall (0 : E) 1) →
        ContinuousOn D2v (closedBall (0 : E) 1) →
        ContDiffOn ℝ 4 v (ball (0 : E) 1) →
        (∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x ∧ HasFDerivAt Dv (D2v x) x) →
        (∀ x ∈ closedBall (0 : E) 1, ‖Dv x‖ ≤ M₁) →
        (∀ x ∈ closedBall (0 : E) 1, ‖D2v x‖ ≤ M₂) →
        (∀ x ∈ closedBall (0 : E) 1, D2v x ∈ U) →
        ContDiff ℝ 3 φ →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁) →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃) →
        (∀ q ∈ sphere (0 : E) 1, v q = φ q) →
        ContDiffOn ℝ 2 g (ball (0 : E) 1) →
        ContinuousOn g (closedBall (0 : E) 1) →
        (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ Mg₁) →
        (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ Mg₂) →
        (∀ x ∈ ball (0 : E) 1, G (D2v x) = g x) →
        ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
          ‖D2v x - D2v y‖ ≤
            cBEK * (M₁ + M₂ + Mg₁ + Mg₂ + Mφ₁ + Mφ₂ + Mφ₃) * ‖x - y‖ ^ γ := by
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  set κ : ℝ := Lam / lam
  have hκ_pos : 0 < κ := div_pos hLam_pos hlam
  obtain ⟨γi, cEK, hγi_pos, hγi_lt1, hcEK_pos, hIntEK⟩ :=
    exists_interior_evansKrylov_holder (n := n) hlam hlamLam
  obtain ⟨γb, Cb, hγb_pos, hγb_lt1, hCb_pos, hBdryKry⟩ :=
    exists_ball_boundary_limit_holder (n := n) hκ_pos
  set N : ℝ := (n + 1 : ℝ)
  have hN_pos : 0 < N := by positivity
  set γ : ℝ := γb * γi / (1 + γi)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt_γb : γ < γb := by
    have h1 : γi / (1 + γi) < 1 := (div_lt_one (by linarith only [hγi_pos])).2 (by linarith)
    calc γ = γb * (γi / (1 + γi)) := by simp only [γ]; ring
      _ < γb * 1 := mul_lt_mul_of_pos_left h1 hγb_pos
      _ = γb := mul_one _
  have hγ_lt_γi : γ < γi := by
    have h1 : γb / (1 + γi) < 1 :=
      (div_lt_one (by linarith only [hγi_pos])).2 (by linarith only [hγb_lt1, hγi_pos])
    calc γ = γi * (γb / (1 + γi)) := by simp only [γ]; ring
      _ < γi * 1 := mul_lt_mul_of_pos_left h1 hγi_pos
      _ = γi := mul_one _
  have hγ_lt1 : γ < 1 := hγ_lt_γb.trans hγb_lt1
  set β : ℝ := γb / (1 + γi)
  have hβ_pos : 0 < β := by positivity
  have hγ_eq_sub : γb - β = γ := by
    simp only [β, γ]; field_simp [(by linarith only [hγi_pos] : (1 : ℝ) + γi ≠ 0)]; ring
  have hγ_eq_mul : β * γi = γ := by simp only [β, γ]; ring
  set cK : ℝ := (1 + 2 * N ^ 2 * Lam) / lam
  have hcK_pos : 0 < cK := by positivity
  set cRec : ℝ := 1 + N ^ 2 * κ
  set cBdry : ℝ := cRec * (18 + 2 * N ^ 2 * (3 * Cb * cK + 4)) + 2 / lam
  have hcBdry_pos : 0 < cBdry := by positivity
  set cGradL : ℝ := 24 * Cb * cK + (2 * cEK + 3 + cK)
  set cRad : ℝ := cRec * (3 * (2 * N ^ 2 * (cGradL + 2) + 1)) + 1 / lam
  have hcRad_pos : 0 < cRad := by positivity
  set cBEK : ℝ := max (max (32 : ℝ) (8 * cRad + 18 * cBdry))
    (max (24 * cEK) (2 * cEK * (2 * cRad + 6 * cBdry + 2)))
  have hcBEK_pos : 0 < cBEK := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 32)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨γ, cBEK, hγ_pos, hγ_lt1, hcBEK_pos, ?_⟩
  intro U G M₁ M₂ Mg₁ Mg₂ Mφ₁ Mφ₂ Mφ₃ v φ g Dv D2v
    hU_open hU_conv hG_diff hG_conc hG_orth hG_ell
    hM₁ hM₂ hMg₁ hMg₂ hMφ₁ hMφ₂ hMφ₃
    hv_cont hDv_cont hD2v_cont hv_c4 hjet
    hDv_bd hD2v_bd hD2v_U hφ_c3 hφ1_bd hφ2_bd hφ3_bd hv_bdry
    hg_c2 hg_cont hg1_bd hg2_bd hpde
  set Mtot : ℝ := M₁ + M₂ + Mg₁ + Mg₂ + Mφ₁ + Mφ₂ + Mφ₃
  have hMtot_nn : 0 ≤ Mtot := by positivity
  have hM12 : M₁ + Mφ₁ ≤ Mtot := by
    simp only [Mtot]; linarith only [hM₁, hM₂, hMg₁, hMg₂, hMφ₁, hMφ₂, hMφ₃]
  have hM22 : M₂ + Mφ₂ ≤ Mtot := by
    simp only [Mtot]; linarith only [hM₁, hM₂, hMg₁, hMg₂, hMφ₁, hMφ₂, hMφ₃]
  have hMg1_le : Mg₁ ≤ Mtot := by
    simp only [Mtot]; linarith only [hM₁, hM₂, hMg₁, hMg₂, hMφ₁, hMφ₂, hMφ₃]
  have hMφ3_le : Mφ₃ ≤ Mtot := by
    simp only [Mtot]; linarith only [hM₁, hM₂, hMg₁, hMg₂, hMφ₁, hMφ₂, hMφ₃]
  have hM2g_le : M₂ + Mg₁ + Mg₂ ≤ Mtot := by
    simp only [Mtot]; linarith only [hM₁, hM₂, hMg₁, hMg₂, hMφ₁, hMφ₂, hMφ₃]
  have hM6_le : M₁ + M₂ + Mg₁ + Mφ₁ + Mφ₂ + Mφ₃ ≤ Mtot := by
    simp only [Mtot]; linarith only [hM₁, hM₂, hMg₁, hMg₂, hMφ₁, hMφ₂, hMφ₃]
  have hDv_eq : ∀ x ∈ ball (0 : E) 1, _root_.fderiv ℝ v x = Dv x := fun x hx =>
    (hjet x hx).1.fderiv
  have hD2v_eq : ∀ x ∈ ball (0 : E) 1, _root_.fderiv ℝ (_root_.fderiv ℝ v) x = D2v x := by
    intro x hx
    have hev : _root_.fderiv ℝ v =ᶠ[𝓝 x] Dv :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hDv_eq
    rw [hev.fderiv_eq, (hjet x hx).2.fderiv]
  have hD2v_sym : ∀ q ∈ closedBall (0 : E) 1, ∀ a b : E, D2v q a b = D2v q b a := fun q hq =>
    ball_jet_secondFDeriv_symm hD2v_cont (fun x hx => (hjet x hx).1) (fun x hx => (hjet x hx).2) hq
  have hpde_cl : ∀ q ∈ closedBall (0 : E) 1, G (D2v q) = g q :=
    ball_pde_closedBall hU_open hG_diff hD2v_cont hD2v_U hg_cont hpde
  let h : E → ℝ := fun x => v x - φ x
  let Dh : E → E →L[ℝ] ℝ := fun x => Dv x - _root_.fderiv ℝ φ x
  let D2h : E → Bilin := fun x => D2v x - _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
  have hφ_d1 : ∀ x : E, HasFDerivAt φ (_root_.fderiv ℝ φ x) x := fun x =>
    ((hφ_c3.of_le (by norm_num) : ContDiff ℝ 1 φ).differentiable one_ne_zero x).hasFDerivAt
  have hφ_d2 : ∀ x : E, HasFDerivAt (_root_.fderiv ℝ φ)
      (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x) x := fun x =>
    (((hφ_c3.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt
  have hφ_d3 : ∀ x : E, HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ φ))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x) x := fun x =>
    ((((hφ_c3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero) x).hasFDerivAt
  have hh_cont : ContinuousOn h (closedBall (0 : E) 1) :=
    hv_cont.sub hφ_c3.continuous.continuousOn
  have hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1) :=
    hDv_cont.sub (hφ_c3.continuous_fderiv (by norm_num)).continuousOn
  have hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1) :=
    hD2v_cont.sub
      ((hφ_c3.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
  have hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x := fun x hx =>
    (hjet x hx).1.fun_sub (hφ_d1 x)
  have hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x := fun x hx =>
    (hjet x hx).2.fun_sub (hφ_d2 x)
  have hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0 := fun q hq => sub_eq_zero.2 (hv_bdry q hq)
  have hDh_bd : ∀ x ∈ closedBall (0 : E) 1, ‖Dh x‖ ≤ M₁ + Mφ₁ := fun x hx =>
    (norm_sub_le _ _).trans (add_le_add (hDv_bd x hx) (hφ1_bd x hx))
  have hD2h_bd : ∀ x ∈ closedBall (0 : E) 1, ‖D2h x‖ ≤ M₂ + Mφ₂ := fun x hx =>
    (norm_sub_le _ _).trans (add_le_add (hD2v_bd x hx) (hφ2_bd x hx))
  have hDh_lip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖Dh x - Dh y‖ ≤ (M₂ + Mφ₂) * ‖x - y‖ := fun x hx y hy =>
    norm_sub_le_mul_of_hasFDerivAt_ball hDh_cont hD2h_eq
      (fun z hz => hD2h_bd z (ball_subset_closedBall hz)) hx hy
  have hg_lip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      |g x - g y| ≤ Mg₁ * ‖x - y‖ := fun x hx y hy => by
    simpa [Real.norm_eq_abs] using norm_sub_le_mul_of_hasFDerivAt_ball hg_cont
      (fun z hz => ((hg_c2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by norm_num)).hasFDerivAt) hg1_bd hx hy
  have hD2φ_lip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x - _root_.fderiv ℝ (_root_.fderiv ℝ φ) y‖ ≤
        Mφ₃ * ‖x - y‖ := fun x hx y hy =>
    norm_sub_le_mul_of_hasFDerivAt_ball
      ((hφ_c3.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
      (fun z _ => hφ_d3 z) (fun z hz => hφ3_bd z (ball_subset_closedBall hz)) hx hy
  -- Step 1: Boundary Krylov estimate on each angular derivative.
  set K : ℝ := Mg₁ + N ^ 2 * Lam * (Mφ₃ + 2 * Mφ₂)
  have hK_div_le : K / lam ≤ cK * Mtot := by
    have h1 : K ≤ (1 + 2 * N ^ 2 * Lam) * Mtot := by
      have hN2L : 0 ≤ N ^ 2 * Lam := by positivity
      have hMφ_le : Mφ₃ + 2 * Mφ₂ ≤ 2 * Mtot := by
        simp only [Mtot]; linarith only [hM₁, hM₂, hMg₁, hMg₂, hMφ₁, hMφ₂, hMφ₃]
      calc K = Mg₁ + (N ^ 2 * Lam) * (Mφ₃ + 2 * Mφ₂) := rfl
        _ ≤ Mtot + (N ^ 2 * Lam) * (2 * Mtot) :=
            add_le_add hMg1_le (mul_le_mul_of_nonneg_left hMφ_le hN2L)
        _ = (1 + 2 * N ^ 2 * Lam) * Mtot := by ring
    exact (div_le_div_of_nonneg_right h1 hlam.le).trans_eq (by simp only [cK]; ring)
  have hrot_kry := fun i j => ball_rotDeriv_krylov_bounds hU_open hG_diff hG_orth hlam hlamLam
    hG_ell hγb_pos hBdryKry hMg₁ hMφ₂ hMφ₃ hv_cont hDv_cont hD2v_cont (hv_c4.of_le (by norm_num))
    hjet hD2v_eq hD2v_U hφ_c3 hφ2_bd hφ3_bd hv_bdry hg_c2 hg1_bd hpde i j
  -- Step 2: Boundary `C^{γ_b}` estimate on `sphere 0 1`.
  have hbdry_hol : ∀ q₁ ∈ sphere (0 : E) 1, ∀ q₂ ∈ sphere (0 : E) 1,
      ‖D2v q₁ - D2v q₂‖ ≤ cBdry * Mtot * ‖q₁ - q₂‖ ^ γb := fun q₁ hq₁ q₂ hq₂ => by
    have hraw := ball_boundary_hessian_holder hU_open hU_conv hG_diff hlam hG_ell
      hγb_pos hγb_lt1 hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq hh_zero hD2v_sym hD2v_U hpde_cl
      (fun x hx => (hDh_bd x hx).trans hM12)
      (fun x hx => (hD2h_bd x hx).trans hM22)
      hg_lip hD2φ_lip
      (fun i j p₁ hp₁ p₂ hp₂ =>
        calc |D2h p₁ p₁ (rotGen i j p₁) - D2h p₂ p₂ (rotGen i j p₂)|
            ≤ 3 * Cb * (K / lam) * ‖p₁ - p₂‖ ^ γb := (hrot_kry i j).2.2 p₁ hp₁ p₂ hp₂
          _ ≤ 3 * Cb * (cK * Mtot) * ‖p₁ - p₂‖ ^ γb :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hK_div_le (by positivity)) (by positivity)
          _ = 3 * Cb * cK * Mtot * ‖p₁ - p₂‖ ^ γb := by ring)
      hq₁ hq₂
    have hcoeff : (1 + N ^ 2 * (Lam / lam)) *
          (12 * Mtot + 6 * Mφ₃ + 2 * N ^ 2 * (3 * Cb * cK * Mtot + 4 * Mtot)) +
          2 * Mg₁ / lam ≤ cBdry * Mtot := by
      have h1 : 12 * Mtot + 6 * Mφ₃ + 2 * N ^ 2 * (3 * Cb * cK * Mtot + 4 * Mtot) ≤
          (18 + 2 * N ^ 2 * (3 * Cb * cK + 4)) * Mtot := by
        have h6 : 6 * Mφ₃ ≤ 6 * Mtot := mul_le_mul_of_nonneg_left hMφ3_le (by norm_num)
        nlinarith only [h6]
      have h2 : 2 * Mg₁ / lam ≤ (2 / lam) * Mtot := by
        calc 2 * Mg₁ / lam = (2 / lam) * Mg₁ := by ring
          _ ≤ (2 / lam) * Mtot := mul_le_mul_of_nonneg_left hMg1_le (by positivity)
      have hrec_nn : 0 ≤ 1 + N ^ 2 * (Lam / lam) := by positivity
      have hm1 := mul_le_mul_of_nonneg_left h1 hrec_nn
      have hsum := add_le_add hm1 h2
      simpa only [cBdry, cRec, add_mul, mul_assoc] using hsum
    exact hraw.trans (mul_le_mul_of_nonneg_right (by simpa [N] using hcoeff) (by positivity))
  -- Step 3: Radial-to-boundary `C^γ` estimate.
  have hrad_hol : ∀ q ∈ sphere (0 : E) 1, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 →
      ‖D2v ((1 - ρ) • q) - D2v q‖ ≤ cRad * Mtot * ρ ^ γ := fun q hq ρ hρ0 hρ_le => by
    have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    set x : E := (1 - ρ) • q
    have hsub_ball : closedBall x (ρ / 2) ⊆ ball (0 : E) 1 := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have hx_norm : ‖x‖ = 1 - ρ := by
        rw [show x = (1 - ρ) • q from rfl, norm_smul, hq_norm, mul_one,
          Real.norm_of_nonneg (by linarith only [hρ_le])]
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ρ / 2 + (1 - ρ) := by rw [hx_norm]; linarith only [hz]
        _ < 1 := by linarith only [hρ0]
    have hsub_open : ball x (ρ / 2) ⊆ ball (0 : E) 1 := ball_subset_closedBall.trans hsub_ball
    have hx_ball : x ∈ ball (0 : E) 1 := hsub_ball (mem_closedBall_self (by positivity))
    have hEK_loc := hIntEK hU_open hU_conv hG_diff hG_conc hG_ell (by positivity : 0 < ρ / 2)
      hM₂ hMg₁ hMg₂ (hv_c4.mono hsub_open)
      ((hD2v_cont.mono (hsub_ball.trans ball_subset_closedBall)).congr fun z hz =>
        hD2v_eq z (hsub_ball hz))
      (fun z hz => by
        rw [hD2v_eq z (hsub_ball hz)]; exact hD2v_bd z (ball_subset_closedBall (hsub_ball hz)))
      (fun z hz => by
        rw [hD2v_eq z (hsub_open hz)]; exact hD2v_U z (ball_subset_closedBall (hsub_open hz)))
      (hg_c2.mono hsub_open) (fun z hz => hg1_bd z (hsub_open hz))
      (fun z hz => hg2_bd z (hsub_open hz))
      (fun z hz => by rw [hD2v_eq z (hsub_open hz)]; exact hpde z (hsub_open hz))
    have hD2v_osc : ∀ y ∈ closedBall x ((1 / 4 : ℝ) * (ρ * ρ ^ β)),
        ‖D2v y - D2v x‖ ≤ cEK * Mtot * ρ ^ γ := fun y hy => by
      have hρ_pow_le1 : ρ ^ β ≤ 1 :=
        Real.rpow_le_one hρ0.le (by linarith only [hρ_le]) hβ_pos.le
      have hy_r4 : y ∈ closedBall x ((ρ / 2) / 2) := by
        rw [mem_closedBall] at hy ⊢
        have hstep : (1 / 4 : ℝ) * (ρ * ρ ^ β) ≤ (ρ / 2) / 2 := by
          calc (1 / 4 : ℝ) * (ρ * ρ ^ β) ≤ (1 / 4 : ℝ) * (ρ * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hρ_pow_le1 hρ0.le) (by norm_num)
            _ = (ρ / 2) / 2 := by ring
        exact hy.trans hstep
      have hy_ball : y ∈ ball (0 : E) 1 :=
        hsub_ball (closedBall_subset_closedBall (by linarith only [hρ0]) hy_r4)
      have h1 := hEK_loc y hy_r4 x (mem_closedBall_self (by positivity))
      rw [hD2v_eq y hy_ball, hD2v_eq x hx_ball] at h1
      have hM_le : M₂ + (ρ / 2) * Mg₁ + (ρ / 2) ^ 2 * Mg₂ ≤ Mtot := by
        have hr1 : ρ / 2 ≤ 1 := by linarith only [hρ_le]
        have hr2 : (ρ / 2) ^ 2 ≤ 1 := by
          have hr_nn : 0 ≤ ρ / 2 := by linarith only [hρ0]
          calc (ρ / 2) ^ 2 = (ρ / 2) * (ρ / 2) := sq _
            _ ≤ 1 * 1 := mul_le_mul hr1 hr1 hr_nn zero_le_one
            _ = 1 := one_mul 1
        have h1g : (ρ / 2) * Mg₁ ≤ Mg₁ := by simpa using mul_le_mul_of_nonneg_right hr1 hMg₁
        have h2g : (ρ / 2) ^ 2 * Mg₂ ≤ Mg₂ := by simpa using mul_le_mul_of_nonneg_right hr2 hMg₂
        linarith only [h1g, h2g, hM2g_le]
      have hrat_le : ‖y - x‖ / (ρ / 2) ≤ ρ ^ β := by
        rw [mem_closedBall, dist_eq_norm] at hy
        rw [div_le_iff₀ (by positivity : 0 < ρ / 2)]
        have hpow_nn : 0 ≤ ρ ^ β := (Real.rpow_pos_of_pos hρ0 β).le
        calc ‖y - x‖ ≤ (1 / 4 : ℝ) * (ρ * ρ ^ β) := hy
          _ = (1 / 2 : ℝ) * (ρ ^ β * (ρ / 2)) := by ring
          _ ≤ 1 * (ρ ^ β * (ρ / 2)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hpow_nn (by linarith only [hρ0]))
          _ = ρ ^ β * (ρ / 2) := one_mul _
      have hpow_le : (‖y - x‖ / (ρ / 2)) ^ γi ≤ ρ ^ γ := by
        calc (‖y - x‖ / (ρ / 2)) ^ γi ≤ (ρ ^ β) ^ γi :=
              Real.rpow_le_rpow (by positivity) hrat_le hγi_pos.le
          _ = ρ ^ (β * γi) := (Real.rpow_mul hρ0.le β γi).symm
          _ = ρ ^ γ := by rw [hγ_eq_mul]
      calc ‖D2v y - D2v x‖
          ≤ cEK * (M₂ + (ρ / 2) * Mg₁ + (ρ / 2) ^ 2 * Mg₂) * (‖y - x‖ / (ρ / 2)) ^ γi := h1
        _ ≤ (cEK * Mtot) * ρ ^ γ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM_le hcEK_pos.le) hpow_le (by positivity)
              (by positivity)
    exact ball_radial_hessian_holder hU_open hU_conv hG_diff hlam hG_ell hγ_pos hγ_lt1 hγb_pos
      hγb_lt1 hβ_pos hγ_eq_sub hcEK_pos hCb_pos hcK_pos hMtot_nn hM12 hM22 hMg1_le hMφ3_le
      hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq hh_zero (fun _ => rfl) hD2v_sym hD2v_U hpde_cl
      hDh_bd hD2h_bd hDh_lip hg_lip hD2φ_lip
      (fun i j p hp => ((hrot_kry i j).1 p hp).trans hK_div_le)
      (fun i j p hp y hy =>
        ((hrot_kry i j).2.1 p hp y hy).trans
          ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK_div_le hCb_pos.le) (by positivity)).trans_eq
              (by ring)))
      hq hρ0 hρ_le hsub_ball hD2v_osc
  -- Step 4: Global patching.
  intro x hx y hy
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact ball_evansKrylov_pair_ordered hU_open hU_conv hG_diff hG_conc hG_ell
      hγ_pos hγ_lt_γb hγ_lt_γi hγb_lt1 hcEK_pos hcRad_pos hcBdry_pos
      hM₂ hMg₁ hMg₂ hMtot_nn hM2g_le hIntEK hD2v_cont hv_c4 hD2v_eq hD2v_sym hD2v_bd hD2v_U
      hg_c2 hg1_bd hg2_bd hpde hbdry_hol hrad_hol hx hy hxy
  · rw [norm_sub_rev (D2v x) (D2v y), norm_sub_rev x y]
    exact ball_evansKrylov_pair_ordered hU_open hU_conv hG_diff hG_conc hG_ell
      hγ_pos hγ_lt_γb hγ_lt_γi hγb_lt1 hcEK_pos hcRad_pos hcBdry_pos
      hM₂ hMg₁ hMg₂ hMtot_nn hM2g_le hIntEK hD2v_cont hv_c4 hD2v_eq hD2v_sym hD2v_bd hD2v_U
      hg_c2 hg1_bd hg2_bd hpde hbdry_hol hrad_hol hy hx hyx

end TauCeti.PDE
