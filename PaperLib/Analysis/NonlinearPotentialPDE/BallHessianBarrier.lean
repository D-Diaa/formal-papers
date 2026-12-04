/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianFrame

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Minimum-Curvature Boundary Normal Barrier for the $k$-Hessian Equation

Establishes `PaperLib.Analysis.NonlinearPotentialPDE.ball_kHessian_bdry_normal_at_e0_min` under
standard Lean axioms: at a boundary minimizer `e₀` of `q ↦ qᵀ T_{k-1}(D²v(q)) q`, the pure
normal second derivative `D2v e₀ e₀ e₀` admits an explicit a priori upper bound via the normalized
Newton-tensor barrier and `TauCeti.PDE.fderiv_radial_le_of_local_quad_barrier`.
-/

noncomputable section

open Filter Matrix Metric Set Topology TauCeti.PDE
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Analysis.NonlinearPotentialPDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### Boundary Pure Normal $C^2$ A Priori Estimate -/

private theorem contDiffAt_one_sub_norm_sq (x : E) :
    ContDiffAt ℝ 2 (fun y : E => 1 - ‖y‖ ^ 2) x := by
  have hsq : ContDiff ℝ 2 (fun y : E => ‖y‖ ^ 2) :=
    ((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => y)).norm_sq ℝ).of_le (by norm_cast)
  exact contDiffAt_const.sub hsq.contDiffAt

private theorem contDiffAt_norm_sq_sub (c x : E) :
    ContDiffAt ℝ 2 (fun y : E => ‖y - c‖ ^ 2) x := by
  have hsq : ContDiff ℝ 2 (fun y : E => ‖y - c‖ ^ 2) :=
    (((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => y)).sub contDiff_const).norm_sq ℝ).of_le
      (by norm_cast)
  exact hsq.contDiffAt

private theorem fderiv_fderiv_sub_add_const_eq {f₁ f₂ f₃ : E → ℝ} {c : ℝ} {x : E}
    (hf₁ : ContDiffAt ℝ 2 f₁ x) (hf₂ : ContDiffAt ℝ 2 f₂ x) (hf₃ : ContDiffAt ℝ 2 f₃ x)
    (u w : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => f₁ y - f₂ y + f₃ y - c)) x u w =
      _root_.fderiv ℝ (_root_.fderiv ℝ f₁) x u w - _root_.fderiv ℝ (_root_.fderiv ℝ f₂) x u w +
        _root_.fderiv ℝ (_root_.fderiv ℝ f₃) x u w := by
  have hev : _root_.fderiv ℝ (fun z => f₁ z - f₂ z + f₃ z - c) =ᶠ[𝓝 x]
      (_root_.fderiv ℝ f₁ - _root_.fderiv ℝ f₂ + _root_.fderiv ℝ f₃) := by
    filter_upwards [hf₁.eventually (by norm_num), hf₂.eventually (by norm_num),
      hf₃.eventually (by norm_num)] with y h1 h2 h3
    exact ((((h1.differentiableAt (by norm_num)).hasFDerivAt.sub
      (h2.differentiableAt (by norm_num)).hasFDerivAt).add
      (h3.differentiableAt (by norm_num)).hasFDerivAt).sub_const c).fderiv
  rw [hev.fderiv_eq]
  have hd :=
    (((hf₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.sub
      ((hf₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).add
      ((hf₃.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [hd.fderiv]
  simp

private theorem fderiv_fderiv_neg_sub_quad_eq {W : E → ℝ} {K₁ K₂ : ℝ} {e0 x : E}
    (hW : ContDiffAt ℝ 2 W x) (u w : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ
      (fun y => -W y - K₁ * (1 - ‖y‖ ^ 2) - K₂ * ‖y - e0‖ ^ 2)) x u w =
      -_root_.fderiv ℝ (_root_.fderiv ℝ W) x u w -
      K₁ * _root_.fderiv ℝ (_root_.fderiv ℝ (fun y : E => 1 - ‖y‖ ^ 2)) x u w -
      K₂ * _root_.fderiv ℝ (_root_.fderiv ℝ (fun y : E => ‖y - e0‖ ^ 2)) x u w := by
  have hb1 : ContDiffAt ℝ 2 (fun y : E => 1 - ‖y‖ ^ 2) x := contDiffAt_one_sub_norm_sq x
  have hb2 : ContDiffAt ℝ 2 (fun y : E => ‖y - e0‖ ^ 2) x := contDiffAt_norm_sq_sub e0 x
  have hev : _root_.fderiv ℝ
      (fun z => -W z - K₁ * (1 - ‖z‖ ^ 2) - K₂ * ‖z - e0‖ ^ 2) =ᶠ[𝓝 x]
      (-_root_.fderiv ℝ W - K₁ • _root_.fderiv ℝ (fun z : E => 1 - ‖z‖ ^ 2) -
        K₂ • _root_.fderiv ℝ (fun z : E => ‖z - e0‖ ^ 2)) := by
    filter_upwards [hW.eventually (by norm_num), hb1.eventually (by norm_num),
      hb2.eventually (by norm_num)] with y hyW hy1 hy2
    exact (((hyW.differentiableAt (by norm_num)).hasFDerivAt.neg.sub
      ((hy1.differentiableAt (by norm_num)).hasFDerivAt.const_mul K₁)).sub
      ((hy2.differentiableAt (by norm_num)).hasFDerivAt.const_mul K₂)).fderiv
  rw [hev.fderiv_eq]
  have hd := ((((hW.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.neg).sub
    (((hb1.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.const_smul K₁)).sub
    (((hb2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.const_smul K₂)
  rw [hd.fderiv]
  simp [smul_eq_mul]

private theorem barrier_Phi0_bounds {B0 : Matrix (Fin n) (Fin n) ℝ} {D2φ : E → Bilin}
    {Mφ₂ Mφ₃ Mφ₄ C_F : ℝ}
    (hB0_entry : ∀ α β : Fin n, |B0 α β| ≤ 1)
    (hD2φ_c2 : ContDiff ℝ 2 D2φ)
    (hCF_bd : ∀ (α : Fin n) (x : E),
      x ∈ closedBall (EuclideanSpace.single (0 : Fin (n + 1)) 1) (1 / 2) →
        ‖frameVec α x‖ ≤ C_F ∧
        ‖_root_.fderiv ℝ (frameVec α) x‖ ≤ C_F ∧
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ (frameVec α)) x‖ ≤ C_F)
    (hD2φ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖D2φ x‖ ≤ Mφ₂)
    (hD3φ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ D2φ x‖ ≤ Mφ₃)
    (hD4φ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ D2φ) x‖ ≤ Mφ₄)
    {x : E} (hx : x ∈ closedBall (0 : E) 1 ∩
      closedBall (EuclideanSpace.single (0 : Fin (n + 1)) 1) (1 / 2)) :
    let Φ0 : E → ℝ := fun y =>
      ∑ α : Fin n, ∑ β : Fin n, B0 α β * D2φ y (frameVec α y) (frameVec β y)
    |Φ0 x| ≤ (n : ℝ) ^ 2 * Mφ₂ * C_F ^ 2 ∧
    ‖_root_.fderiv ℝ Φ0 x‖ ≤ (n : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂) * C_F ^ 2 ∧
    ‖_root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x‖ ≤
      (n : ℝ) ^ 2 * (Mφ₄ + 4 * Mφ₃ + 4 * Mφ₂) * C_F ^ 2 := by
  intro Φ0
  have hxU : x ∈ ball (EuclideanSpace.single (0 : Fin (n + 1)) 1) (3 / 4) :=
    closedBall_subset_ball (by norm_num) hx.2
  have hD2φ_at : ContDiffAt ℝ 2 D2φ x := hD2φ_c2.contDiffAt
  have hterm_cd : ∀ α β : Fin n,
      ContDiffAt ℝ 2 (fun y => D2φ y (frameVec α y) (frameVec β y)) x := fun α β =>
    (hD2φ_at.clm_apply
      ((contDiffOn_frameVec α).contDiffAt (isOpen_ball.mem_nhds hxU))).clm_apply
      ((contDiffOn_frameVec β).contDiffAt (isOpen_ball.mem_nhds hxU))
  have hterm_bds : ∀ α β : Fin n,
      |D2φ x (frameVec α x) (frameVec β x)| ≤ Mφ₂ * C_F ^ 2 ∧
      ‖_root_.fderiv ℝ (fun y => D2φ y (frameVec α y) (frameVec β y)) x‖ ≤
        (Mφ₃ + 2 * Mφ₂) * C_F ^ 2 ∧
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ
        (fun y => D2φ y (frameVec α y) (frameVec β y))) x‖ ≤
        (Mφ₄ + 4 * Mφ₃ + 4 * Mφ₂) * C_F ^ 2 := fun α β => by
    have hα := hCF_bd α x hx.2
    have hβ := hCF_bd β x hx.2
    have hM2_nn : 0 ≤ Mφ₂ := (norm_nonneg _).trans (hD2φ_bd x hx.1)
    have hCF_nn : 0 ≤ C_F := (norm_nonneg _).trans hα.1
    have h0 : |D2φ x (frameVec α x) (frameVec β x)| ≤ Mφ₂ * C_F ^ 2 := by
      rw [← Real.norm_eq_abs]
      calc ‖D2φ x (frameVec α x) (frameVec β x)‖
          ≤ ‖D2φ x (frameVec α x)‖ * ‖frameVec β x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D2φ x‖ * ‖frameVec α x‖) * ‖frameVec β x‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (Mφ₂ * C_F) * C_F :=
            mul_le_mul (mul_le_mul (hD2φ_bd x hx.1) hα.1 (norm_nonneg _) hM2_nn) hβ.1
              (norm_nonneg _) (mul_nonneg hM2_nn hCF_nn)
        _ = Mφ₂ * C_F ^ 2 := by ring
    have h12 := norm_fderiv_bilin_eval_le hD2φ_at
      ((contDiffOn_frameVec α).contDiffAt (isOpen_ball.mem_nhds hxU))
      ((contDiffOn_frameVec β).contDiffAt (isOpen_ball.mem_nhds hxU))
      (hD2φ_bd x hx.1) (hD3φ_bd x hx.1) (hD4φ_bd x hx.1)
      hα.1 hα.2.1 hα.2.2 hβ.1 hβ.2.1 hβ.2.2
    exact ⟨h0, h12.1, h12.2⟩
  refine ⟨?_, ?_, ?_⟩
  · calc |Φ0 x|
        ≤ ∑ α : Fin n, ∑ β : Fin n, |B0 α β * D2φ x (frameVec α x) (frameVec β x)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _α : Fin n, ∑ _β : Fin n, Mφ₂ * C_F ^ 2 := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          rw [abs_mul]
          calc |B0 α β| * |D2φ x (frameVec α x) (frameVec β x)|
              ≤ 1 * (Mφ₂ * C_F ^ 2) :=
                mul_le_mul (hB0_entry α β) (hterm_bds α β).1 (abs_nonneg _) zero_le_one
            _ = Mφ₂ * C_F ^ 2 := one_mul _
      _ = (n : ℝ) ^ 2 * Mφ₂ * C_F ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · have hfd : HasFDerivAt Φ0
        (∑ α : Fin n, ∑ β : Fin n, B0 α β •
          _root_.fderiv ℝ (fun y => D2φ y (frameVec α y) (frameVec β y)) x) x :=
      HasFDerivAt.fun_sum fun α _ => HasFDerivAt.fun_sum fun β _ =>
        ((hterm_cd α β).differentiableAt (by norm_num)).hasFDerivAt.const_mul (B0 α β)
    rw [hfd.fderiv]
    calc ‖∑ α : Fin n, ∑ β : Fin n, B0 α β •
            _root_.fderiv ℝ (fun y => D2φ y (frameVec α y) (frameVec β y)) x‖
        ≤ ∑ α : Fin n, ∑ β : Fin n, ‖B0 α β •
            _root_.fderiv ℝ (fun y => D2φ y (frameVec α y) (frameVec β y)) x‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => norm_sum_le _ _)
      _ ≤ ∑ _α : Fin n, ∑ _β : Fin n, (Mφ₃ + 2 * Mφ₂) * C_F ^ 2 := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          calc |B0 α β| *
                ‖_root_.fderiv ℝ (fun y => D2φ y (frameVec α y) (frameVec β y)) x‖
              ≤ 1 * ((Mφ₃ + 2 * Mφ₂) * C_F ^ 2) :=
                mul_le_mul (hB0_entry α β) (hterm_bds α β).2.1 (norm_nonneg _) zero_le_one
            _ = (Mφ₃ + 2 * Mφ₂) * C_F ^ 2 := one_mul _
      _ = (n : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂) * C_F ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  · have hfd2 : HasFDerivAt (_root_.fderiv ℝ Φ0)
        (∑ α : Fin n, ∑ β : Fin n, B0 α β •
          _root_.fderiv ℝ (_root_.fderiv ℝ
            (fun y => D2φ y (frameVec α y) (frameVec β y))) x) x := by
      have hev : ∀ᶠ y in 𝓝 x, _root_.fderiv ℝ Φ0 y =
          ∑ α : Fin n, ∑ β : Fin n, B0 α β •
            _root_.fderiv ℝ (fun z => D2φ z (frameVec α z) (frameVec β z)) y := by
        filter_upwards [isOpen_ball.mem_nhds hxU] with y hy
        exact (HasFDerivAt.fun_sum fun α _ => HasFDerivAt.fun_sum fun β _ =>
          (((hD2φ_c2.contDiffAt.clm_apply
            ((contDiffOn_frameVec α).contDiffAt (isOpen_ball.mem_nhds hy))).clm_apply
            ((contDiffOn_frameVec β).contDiffAt (isOpen_ball.mem_nhds hy))).differentiableAt
            (by norm_num)).hasFDerivAt.const_mul (B0 α β)).fderiv
      have hsum : HasFDerivAt
          (fun y => ∑ α : Fin n, ∑ β : Fin n, B0 α β •
            _root_.fderiv ℝ (fun z => D2φ z (frameVec α z) (frameVec β z)) y)
          (∑ α : Fin n, ∑ β : Fin n, B0 α β •
            _root_.fderiv ℝ (_root_.fderiv ℝ
              (fun z => D2φ z (frameVec α z) (frameVec β z))) x) x :=
        HasFDerivAt.fun_sum fun α _ => HasFDerivAt.fun_sum fun β _ =>
          (((hterm_cd α β).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero).hasFDerivAt.const_smul (B0 α β)
      exact hsum.congr_of_eventuallyEq hev
    rw [hfd2.fderiv]
    calc ‖∑ α : Fin n, ∑ β : Fin n, B0 α β •
            _root_.fderiv ℝ (_root_.fderiv ℝ
              (fun y => D2φ y (frameVec α y) (frameVec β y))) x‖
        ≤ ∑ α : Fin n, ∑ β : Fin n, ‖B0 α β •
            _root_.fderiv ℝ (_root_.fderiv ℝ
              (fun y => D2φ y (frameVec α y) (frameVec β y))) x‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => norm_sum_le _ _)
      _ ≤ ∑ _α : Fin n, ∑ _β : Fin n, (Mφ₄ + 4 * Mφ₃ + 4 * Mφ₂) * C_F ^ 2 := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          calc |B0 α β| *
                ‖_root_.fderiv ℝ (_root_.fderiv ℝ
                  (fun y => D2φ y (frameVec α y) (frameVec β y))) x‖
              ≤ 1 * ((Mφ₄ + 4 * Mφ₃ + 4 * Mφ₂) * C_F ^ 2) :=
                mul_le_mul (hB0_entry α β) (hterm_bds α β).2.2 (norm_nonneg _) zero_le_one
            _ = (Mφ₄ + 4 * Mφ₃ + 4 * Mφ₂) * C_F ^ 2 := one_mul _
      _ = (n : ℝ) ^ 2 * (Mφ₄ + 4 * Mφ₃ + 4 * Mφ₂) * C_F ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem barrier_G_subsolution {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {v φ g Φ0 : E → ℝ} {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin}
    {M_g₀ M_g₁ Mφ₂ Mφ₃ CΦ2 σ0 K₁ K₂ : ℝ} {e0 x : E}
    (hMg0 : 0 ≤ M_g₀) (hMg1 : 0 ≤ M_g₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃) (hCΦ2 : 0 ≤ CΦ2)
    (hK : 2 * (K₁ - K₂) = 2 * M_g₀ + M_g₁ + (n + 1 : ℝ) ^ 2 * (2 * Mφ₂ + Mφ₃ + CΦ2))
    (hx : x ∈ ball (0 : E) 1 ∩ ball e0 (1 / 2))
    (hv_c3 : ContDiffOn ℝ 3 v (ball (0 : E) 1))
    (hDv_eq : ∀ y ∈ ball (0 : E) 1, HasFDerivAt v (Dv y) y)
    (hD2v_eq_fd : ∀ y ∈ ball (0 : E) 1, D2v y = _root_.fderiv ℝ (_root_.fderiv ℝ v) y)
    (hv_cone : ∀ y ∈ closedBall (0 : E) 1, D2v y ∈ kHessianCone (n := n) k)
    (hφ_c4 : ContDiff ℝ 4 φ)
    (hD2φ_bd : ∀ y ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) y‖ ≤ Mφ₂)
    (hD3φ_bd : ∀ y ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) y‖ ≤ Mφ₃)
    (hg_diff : ∀ y ∈ ball (0 : E) 1, DifferentiableAt ℝ g y)
    (hpde : ∀ y ∈ ball (0 : E) 1, kHessianRoot k (D2v y) = g y)
    (hg_bd : ∀ y ∈ ball (0 : E) 1, |g y| ≤ M_g₀)
    (hDg_bd : ∀ y ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g y‖ ≤ M_g₁)
    (hΦ0_c2 : ContDiffOn ℝ 2 Φ0 (ball e0 (3 / 4)))
    (hD2Φ0_bd : ‖_root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x‖ ≤ CΦ2) :
    let W : E → ℝ := fun y => radDeriv (Dv - _root_.fderiv ℝ φ) y + Φ0 y - σ0
    let G : E → ℝ := fun y => -W y - K₁ * (1 - ‖y‖ ^ 2) - K₂ * ‖y - e0‖ ^ 2
    let a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)
    0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      a i j * _root_.fderiv ℝ (_root_.fderiv ℝ G) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  intro W G a
  have hx_cl1 : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx.1
  have ha_psd : a.PosSemidef :=
    (gradMat_kHessianRoot_posDef hk1 hkN (hD2v_eq_fd x hx.1 ▸ hv_cone x hx_cl1)).posSemidef
  have ha_tr1 : 1 ≤ a.trace :=
    trace_gradMat_kHessianRoot_ge_one hk1 hkN (hD2v_eq_fd x hx.1 ▸ hv_cone x hx_cl1)
  have hv_at : ContDiffAt ℝ 3 v x := hv_c3.contDiffAt (isOpen_ball.mem_nhds hx.1)
  have hradv_c2 : ContDiffAt ℝ 2 (radDeriv (_root_.fderiv ℝ v)) x :=
    (hv_at.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_id
  have hradφ_c2 : ContDiffAt ℝ 2 (radDeriv (_root_.fderiv ℝ φ)) x :=
    ((hφ_c4.fderiv_right (m := 3) (by norm_num)).contDiffAt.of_le (by norm_num)).clm_apply
      contDiffAt_id
  have hΦ0_at : ContDiffAt ℝ 2 Φ0 x :=
    hΦ0_c2.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hx.2))
  have hev_W : W =ᶠ[𝓝 x]
      fun y => radDeriv (_root_.fderiv ℝ v) y - radDeriv (_root_.fderiv ℝ φ) y + Φ0 y - σ0 := by
    filter_upwards [isOpen_ball.mem_nhds hx.1] with y hy
    simp [W, radDeriv_apply, (hDv_eq y hy).fderiv]
  have hW_at : ContDiffAt ℝ 2 W x :=
    (((hradv_c2.sub hradφ_c2).add hΦ0_at).sub contDiffAt_const).congr_of_eventuallyEq hev_W
  have hD2W_eq : ∀ i j : Fin (n + 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ W) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) =
      _root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ v))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      _root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ φ))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      _root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j => by
    rw [hev_W.fderiv.fderiv_eq]
    exact fderiv_fderiv_sub_add_const_eq hradv_c2 hradφ_c2 hΦ0_at _ _
  have hLG : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      a i j * _root_.fderiv ℝ (_root_.fderiv ℝ G) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -(∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a i j * _root_.fderiv ℝ (_root_.fderiv ℝ W) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      2 * (K₁ - K₂) * a.trace := by
    have hD2G : ∀ i j : Fin (n + 1),
        _root_.fderiv ℝ (_root_.fderiv ℝ G) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) =
        -_root_.fderiv ℝ (_root_.fderiv ℝ W) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) -
        K₁ * _root_.fderiv ℝ (_root_.fderiv ℝ (fun y : E => 1 - ‖y‖ ^ 2)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        K₂ * _root_.fderiv ℝ (_root_.fderiv ℝ (fun y : E => ‖y - e0‖ ^ 2)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j =>
      fderiv_fderiv_neg_sub_quad_eq hW_at _ _
    have hb1 := sum_mul_fderiv_fderiv_one_sub_norm_sq a x
    have hb2 := sum_mul_fderiv_fderiv_norm_sq_sub a e0 x
    calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a i j * _root_.fderiv ℝ (_root_.fderiv ℝ G) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        = -(∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a i j * _root_.fderiv ℝ (_root_.fderiv ℝ W) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          K₁ * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a i j * _root_.fderiv ℝ (_root_.fderiv ℝ (fun y : E => 1 - ‖y‖ ^ 2)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          K₂ * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a i j * _root_.fderiv ℝ (_root_.fderiv ℝ (fun y : E => ‖y - e0‖ ^ 2)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
          simp_rw [hD2G, mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib,
            Finset.mul_sum]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = -(∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a i j * _root_.fderiv ℝ (_root_.fderiv ℝ W) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          2 * (K₁ - K₂) * a.trace := by rw [hb1, hb2]; ring
  have hLradv : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      a i j * _root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ v))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * g x + _root_.fderiv ℝ g x x :=
    sum_gradMat_kHessianRoot_fderiv_fderiv_radDeriv hk1 hkN isOpen_ball hv_c3
      (fun y hy => (hD2v_eq_fd y hy) ▸ hv_cone y (ball_subset_closedBall hy))
      (hg_diff x hx.1)
      (fun y hy => by rw [← hD2v_eq_fd y hy]; exact hpde y hy) hx.1
  have hrem_bd : ∀ i j : Fin (n + 1),
      |-_root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ φ))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        _root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        2 * Mφ₂ + Mφ₃ + CΦ2 := fun i j => by
    rw [fderiv_fderiv_radDeriv (hφ_c4.of_le (by norm_num)).contDiffAt]
    have he : ∀ r : Fin (n + 1), ‖EuclideanSpace.single r (1 : ℝ)‖ = 1 := fun r => by
      simp [PiLp.norm_single]
    have hbilin : ∀ (B : Bilin) (M : ℝ), ‖B‖ ≤ M →
        |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M := fun B M hBM => by
      rw [← Real.norm_eq_abs]
      calc ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
          ≤ ‖B (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖B‖ := by rw [he i, he j, mul_one, mul_one]
        _ ≤ M := hBM
    have h1 := hbilin (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x) Mφ₂ (hD2φ_bd x hx_cl1)
    have h2 : |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mφ₃ := by
      refine hbilin (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x x) Mφ₃ ?_
      calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x x‖
          ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mφ₃ * 1 := mul_le_mul (hD3φ_bd x hx_cl1) (mem_closedBall_zero_iff.1 hx_cl1)
            (norm_nonneg _) hMφ3
        _ = Mφ₃ := mul_one _
    have h3 := hbilin (_root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x) CΦ2 hD2Φ0_bd
    have htri1 := abs_add_le
      (-(2 * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
      (_root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1))
    rw [abs_neg] at htri1
    have htri2 := abs_add_le
      (2 * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
    linarith
  have hLrem := abs_sum_psd_mul_le ha_psd (by linarith) hrem_bd
  have hsplit : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      a i j * _root_.fderiv ℝ (_root_.fderiv ℝ W) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (2 * g x + _root_.fderiv ℝ g x x) +
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a i j * (-_root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ φ))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          _root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    rw [← hLradv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD2W_eq i j]; ring
  have hDg_x : |_root_.fderiv ℝ g x x| ≤ M_g₁ := by
    rw [← Real.norm_eq_abs]
    calc ‖_root_.fderiv ℝ g x x‖ ≤ ‖_root_.fderiv ℝ g x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_g₁ * 1 := mul_le_mul (hDg_bd x hx.1) (mem_closedBall_zero_iff.1 hx_cl1)
          (norm_nonneg _) hMg1
      _ = M_g₁ := mul_one _
  have h2g : |2 * g x + _root_.fderiv ℝ g x x| ≤ (2 * M_g₀ + M_g₁) * a.trace := by
    have h1 : |2 * g x + _root_.fderiv ℝ g x x| ≤ 2 * M_g₀ + M_g₁ := by
      have := abs_add_le (2 * g x) (_root_.fderiv ℝ g x x)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith [hg_bd x hx.1]
    exact h1.trans (le_mul_of_one_le_right (by linarith) ha_tr1)
  have hLW_le : |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      a i j * _root_.fderiv ℝ (_root_.fderiv ℝ W) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      (2 * M_g₀ + M_g₁ + (n + 1 : ℝ) ^ 2 * (2 * Mφ₂ + Mφ₃ + CΦ2)) * a.trace := by
    rw [hsplit]
    calc |(2 * g x + _root_.fderiv ℝ g x x) +
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a i j * (-_root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ φ))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
              _root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))|
        ≤ |2 * g x + _root_.fderiv ℝ g x x| +
          |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a i j * (-_root_.fderiv ℝ (_root_.fderiv ℝ (radDeriv (_root_.fderiv ℝ φ))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
              _root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| := abs_add_le _ _
      _ ≤ (2 * M_g₀ + M_g₁) * a.trace +
          ((n + 1 : ℝ) ^ 2 * (2 * Mφ₂ + Mφ₃ + CΦ2)) * a.trace := add_le_add h2g hLrem
      _ = (2 * M_g₀ + M_g₁ + (n + 1 : ℝ) ^ 2 * (2 * Mφ₂ + Mφ₃ + CΦ2)) * a.trace := by ring
  rw [hLG, hK]
  linarith [(abs_le.1 hLW_le).2]

/-- At a boundary minimizer `e₀` of `q ↦ qᵀ T_{k-1}(D²v(q)) q`, the normalized tangential
Newton-tensor trace satisfies `tr(T₀ M₀) ≤ tr(T₀ M'(q))` on `∂B₁ ∩ B̄_{1/2}(e₀)`. -/
private lemma barrier_trace_ge_of_e0_min {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ n + 1)
    {D2v : E → Bilin}
    (hD2v_sym : ∀ x ∈ closedBall (0 : E) 1, ∀ a b : E, D2v x a b = D2v x b a)
    (hv_cone : ∀ x ∈ closedBall (0 : E) 1, D2v x ∈ kHessianCone (n := n) k)
    (he0_min : ∀ q ∈ sphere (0 : E) 1,
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp ⬝ᵥ
        (newtonTensor (k - 1) (symMat (D2v (EuclideanSpace.single 0 1))) *ᵥ
          (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp) ≤
      q.ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2v q)) *ᵥ q.ofLp))
    {q : E} (hq : q ∈ sphere (0 : E) 1 ∩ closedBall (EuclideanSpace.single 0 1) (1 / 2)) :
    let e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
    let M0 : Matrix (Fin n) (Fin n) ℝ := subMat0 (symMat (D2v e0))
    let T0 : Matrix (Fin n) (Fin n) ℝ := newtonTensor (k - 2) M0
    let Mq : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun α β => D2v q (frameVec α q) (frameVec β q)
    (T0 * M0).trace ≤ (T0 * Mq).trace := by
  intro e0 M0 T0 Mq
  have hk1 : 1 ≤ k := by omega
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he0_cl : e0 ∈ closedBall (0 : E) 1 :=
    sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 he0_norm)
  have hM0_strict : IsStrictKAdmPV (k - 1) M0 :=
    isStrictKAdmissibleMatrix_subMat0 hk1 hkN (hv_cone e0 he0_cl)
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq.1
  have hq0 : 1 + q 0 ≠ 0 :=
    (one_add_coord0_pos_of_mem_ball_e0 (closedBall_subset_ball (by norm_num) hq.2)).ne'
  let O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
    Fin.cases (q i) (fun α => frameVec α q i) j
  have hO_orth : Oᵀ * O = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hdot : ∀ u w : E, ∑ i : Fin (n + 1), u i * w i = ⟪u, w⟫ := fun u w => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    refine Fin.cases (Fin.cases ?_ (fun β => ?_) b) (fun α => Fin.cases ?_ (fun β => ?_) b) a
    · simp only [O, Matrix.of_apply, Fin.cases_zero, ite_true]
      rw [hdot, real_inner_self_eq_norm_sq, hq_norm, one_pow]
    · simp only [O, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero β).symm,
        ite_false]
      rw [hdot, real_inner_comm]; exact inner_frameVec_self hq_norm hq0 β
    · simp only [O, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero α,
        ite_false]
      rw [hdot]; exact inner_frameVec_self hq_norm hq0 α
    · simp only [O, Matrix.of_apply, Fin.cases_succ, Fin.succ_inj]
      rw [hdot]; exact inner_frameVec_frameVec hq_norm hq0 α β
  have hO_col0 : ∀ i : Fin (n + 1), O i 0 = q i := fun _ => rfl
  have hsub_eq : subMat0 (Oᵀ * symMat (D2v q) * O) = Mq := by
    ext α β
    have hexp : ∀ u w : E, D2v q u w = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        u i * w j * D2v q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun u w => by
      conv_lhs =>
        rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr u,
          ← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr w]
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
        _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [subMat0_apply, Mq, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, O, Fin.cases_succ,
      symMat_apply_of_symm (hD2v_sym q (sphere_subset_closedBall hq.1))]
    rw [hexp (frameVec α q) (frameVec β q)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hO_conj_adm : IsStrictKAdmPV k (Oᵀ * symMat (D2v q) * O) := by
    have hherm : (Oᵀ * symMat (D2v q) * O).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hs : (symMat (D2v q))ᵀ = symMat (D2v q) := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          symMat_isHermitian (D2v q)
      rw [hs]
    refine ⟨hherm, fun j hj1 hjk => ?_⟩
    rw [elemSymmMatrix_conj_orth j hO_orth]
    exact (hv_cone q (sphere_subset_closedBall hq.1)).2 j hj1 hjk
  have hMq_adm : IsStrictKAdmPV (k - 1) Mq := by
    rw [← hsub_eq]
    exact isStrictKAdmissibleMatrix_subMat0 hk1 hkN hO_conj_adm
  have hS_ge : elemSymmMatrix (k - 1) M0 ≤ elemSymmMatrix (k - 1) Mq := by
    have hL : elemSymmMatrix (k - 1) M0 =
        e0.ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2v e0)) *ᵥ e0.ofLp) := by
      have := elemSymmMatrix_subMat0_conj_orth (m := k - 1) (by omega)
        (A := symMat (D2v e0)) (O := 1) (by simp) (q := e0) (fun i => by
          by_cases hi : i = 0
          · subst hi; simp [e0, EuclideanSpace.single]
          · simp [e0, hi, EuclideanSpace.single])
      simpa [M0] using this
    have hR : elemSymmMatrix (k - 1) Mq =
        q.ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2v q)) *ᵥ q.ofLp) := by
      rw [← hsub_eq]
      exact elemSymmMatrix_subMat0_conj_orth (m := k - 1) (by omega) hO_orth hO_col0
    rw [hL, hR]
    exact he0_min q hq.1
  have hM0_pos : 0 < elemSymmMatrix (k - 1) M0 := hM0_strict.2 (k - 1) (by omega) le_rfl
  have heq_idx : k - 2 = (k - 1) - 1 := by omega
  have hmul_self : (T0 * M0).trace = ((k - 1 : ℕ) : ℝ) * elemSymmMatrix (k - 1) M0 := by
    simpa [T0, heq_idx] using trace_newtonTensor_mul_self (k := k - 1) (by omega) (by omega) M0
  have hgard := trace_newtonTensor_mul_ge_rpow (k := k - 1) (by omega) (by omega)
    hM0_strict hMq_adm.isKAdmissible
  have hpow_ge : elemSymmMatrix (k - 1) M0 ≤
      elemSymmMatrix (k - 1) M0 ^ ((((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ)) *
      elemSymmMatrix (k - 1) Mq ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    have hr_le : elemSymmMatrix (k - 1) M0 ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
        elemSymmMatrix (k - 1) Mq ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow hM0_pos.le hS_ge (by positivity)
    have hsum_exp : ((((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ)) +
        ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) = 1 := by
      have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hk1_ne]; ring
    calc elemSymmMatrix (k - 1) M0
        = elemSymmMatrix (k - 1) M0 ^ ((((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ)) *
            elemSymmMatrix (k - 1) M0 ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hM0_pos, hsum_exp, Real.rpow_one]
      _ ≤ elemSymmMatrix (k - 1) M0 ^ ((((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ)) *
            elemSymmMatrix (k - 1) Mq ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hr_le (Real.rpow_nonneg hM0_pos.le _)
  have hk1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hmul_self]
  calc ((k - 1 : ℕ) : ℝ) * elemSymmMatrix (k - 1) M0
      ≤ ((k - 1 : ℕ) : ℝ) *
          (elemSymmMatrix (k - 1) M0 ^ ((((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ)) *
            elemSymmMatrix (k - 1) Mq ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_ge hk1_nn
    _ = ((k - 1 : ℕ) : ℝ) *
          elemSymmMatrix (k - 1) M0 ^ ((((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ)) *
          elemSymmMatrix (k - 1) Mq ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) := by ring
    _ ≤ (newtonTensor ((k - 1) - 1) M0 * Mq).trace := hgard
    _ = (T0 * Mq).trace := by rw [← heq_idx]

/-- Maximum principle for the Ivochkina–CNS–Trudinger barrier `G = -W - K₁(1-‖x‖²) - K₂‖x-e₀‖²`
on `U = B₁(0) ∩ B_{1/2}(e₀)`. -/
private lemma barrier_G_nonpos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {v φ g Φ0 : E → ℝ} {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin}
    {M_g₀ M_g₁ Mφ₂ Mφ₃ CΦ2 CW K₁ K₂ σ0 : ℝ}
    (hMg0 : 0 ≤ M_g₀) (hMg1 : 0 ≤ M_g₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃) (hCΦ2 : 0 ≤ CΦ2)
    (_hCW : 0 ≤ CW) (hK1_nn : 0 ≤ K₁) (hK2_nn : 0 ≤ K₂)
    (hK : 2 * (K₁ - K₂) = 2 * M_g₀ + M_g₁ + (n + 1 : ℝ) ^ 2 * (2 * Mφ₂ + Mφ₃ + CΦ2))
    (hK2 : K₂ = 4 * CW)
    (hU_open : IsOpen (ball (0 : E) 1 ∩ ball (EuclideanSpace.single 0 1) (1 / 2)))
    (hU_sub : closure (ball (0 : E) 1 ∩ ball (EuclideanSpace.single 0 1) (1 / 2)) ⊆
      closedBall (0 : E) 1 ∩ closedBall (EuclideanSpace.single 0 1) (1 / 2))
    (hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1))
    (hv_c3 : ContDiffOn ℝ 3 v (ball (0 : E) 1))
    (hDv_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x)
    (hD2v_eq_fd : ∀ x ∈ ball (0 : E) 1, D2v x = _root_.fderiv ℝ (_root_.fderiv ℝ v) x)
    (hv_cone : ∀ x ∈ closedBall (0 : E) 1, D2v x ∈ kHessianCone (n := n) k)
    (hφ_c4 : ContDiff ℝ 4 φ)
    (hD2φ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hD3φ_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃)
    (hg_diff : ∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x)
    (hpde : ∀ x ∈ ball (0 : E) 1, kHessianRoot k (D2v x) = g x)
    (hg_bd : ∀ x ∈ ball (0 : E) 1, |g x| ≤ M_g₀)
    (hDg_bd : ∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁)
    (hΦ0_c2 : ContDiffOn ℝ 2 Φ0 (ball (EuclideanSpace.single 0 1) (3 / 4)))
    (hD2Φ0_bd : ∀ x ∈ closedBall (0 : E) 1 ∩ closedBall (EuclideanSpace.single 0 1) (1 / 2),
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x‖ ≤ CΦ2)
    (hW_sph_nn : ∀ q ∈ sphere (0 : E) 1 ∩ closedBall (EuclideanSpace.single 0 1) (1 / 2),
      0 ≤ radDeriv (Dv - _root_.fderiv ℝ φ) q + Φ0 q - σ0)
    (hW_bd : ∀ x ∈ closedBall (0 : E) 1 ∩ closedBall (EuclideanSpace.single 0 1) (1 / 2),
      |radDeriv (Dv - _root_.fderiv ℝ φ) x + Φ0 x - σ0| ≤ CW) :
    let e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
    ∀ x ∈ closure (ball (0 : E) 1 ∩ ball e0 (1 / 2)),
      -(radDeriv (Dv - _root_.fderiv ℝ φ) x + Φ0 x - σ0) - K₁ * (1 - ‖x‖ ^ 2) -
        K₂ * ‖x - e0‖ ^ 2 ≤ 0 := by
  intro e0
  set U : Set E := ball (0 : E) 1 ∩ ball e0 (1 / 2)
  let W : E → ℝ := fun x => radDeriv (Dv - _root_.fderiv ℝ φ) x + Φ0 x - σ0
  let G : E → ℝ := fun x => -W x - K₁ * (1 - ‖x‖ ^ 2) - K₂ * ‖x - e0‖ ^ 2
  set a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x => gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)
  have ha_psd : ∀ x ∈ U, (a x).PosSemidef := fun x hx => by
    have hD2 := hD2v_eq_fd x hx.1
    exact (gradMat_kHessianRoot_posDef hk1 hkN
      (hD2 ▸ hv_cone x (ball_subset_closedBall hx.1))).posSemidef
  have ha_tr1 : ∀ x ∈ U, 1 ≤ (a x).trace := fun x hx => by
    have hD2 := hD2v_eq_fd x hx.1
    exact trace_gradMat_kHessianRoot_ge_one hk1 hkN
      (hD2 ▸ hv_cone x (ball_subset_closedBall hx.1))
  refine le_of_sum_mul_fderiv_fderiv_nonneg_on_open hU_open
    ((isCompact_closedBall (0 : E) 1).inter_right isClosed_closedBall |>.of_isClosed_subset
      isClosed_closure hU_sub)
    (a := a) (f := G) (m := 0) ha_psd (fun x hx => lt_of_lt_of_le zero_lt_one (ha_tr1 x hx))
    ?_ ?_ ?_ ?_
  · have hW_cont : ContinuousOn W (closedBall (0 : E) 1 ∩ closedBall e0 (1 / 2)) := by
      refine ((continuousOn_radDeriv ((hDv_cont.sub
        (hφ_c4.continuous_fderiv (by norm_num)).continuousOn).mono inter_subset_left)).add
        (hΦ0_c2.continuousOn.mono (inter_subset_right.trans
          (closedBall_subset_ball (by norm_num))))).sub continuousOn_const
    exact (((hW_cont.neg.sub (continuousOn_const.mul (continuousOn_const.sub
      (continuous_id.norm.pow 2).continuousOn))).sub (continuousOn_const.mul
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)).mono hU_sub)
  · intro x hx
    have hrad_c2 : ContDiffAt ℝ 2 (radDeriv (Dv - _root_.fderiv ℝ φ)) x := by
      have hev : radDeriv (Dv - _root_.fderiv ℝ φ) =ᶠ[𝓝 x]
          fun y => radDeriv (_root_.fderiv ℝ v) y - radDeriv (_root_.fderiv ℝ φ) y := by
        filter_upwards [isOpen_ball.mem_nhds hx.1] with y hy
        simp [radDeriv_apply, (hDv_eq y hy).fderiv]
      have h1 : ContDiffAt ℝ 2 (radDeriv (_root_.fderiv ℝ v)) x :=
        ((hv_c3.contDiffAt (isOpen_ball.mem_nhds hx.1)).fderiv_right (m := 2)
          (by norm_num)).clm_apply contDiffAt_id
      have h2 : ContDiffAt ℝ 2 (radDeriv (_root_.fderiv ℝ φ)) x :=
        ((hφ_c4.fderiv_right (m := 3) (by norm_num)).contDiffAt.of_le (by norm_num)).clm_apply
          contDiffAt_id
      exact (h1.sub h2).congr_of_eventuallyEq hev
    have hΦ0_at : ContDiffAt ℝ 2 Φ0 x :=
      hΦ0_c2.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hx.2))
    have hW_at : ContDiffAt ℝ 2 W x := (hrad_c2.add hΦ0_at).sub contDiffAt_const
    exact ((hW_at.neg.sub (contDiffAt_const.mul (contDiffAt_one_sub_norm_sq x))).sub
      (contDiffAt_const.mul (contDiffAt_norm_sq_sub e0 x)))
  · intro x hx
    have hx_cl : x ∈ closedBall (0 : E) 1 ∩ closedBall e0 (1 / 2) :=
      ⟨ball_subset_closedBall hx.1, ball_subset_closedBall hx.2⟩
    exact barrier_G_subsolution hk1 hkN hMg0 hMg1 hMφ2 hMφ3 hCΦ2 hK hx hv_c3 hDv_eq hD2v_eq_fd
      hv_cone hφ_c4 hD2φ_bd hD3φ_bd hg_diff hpde hg_bd hDg_bd hΦ0_c2 (hD2Φ0_bd x hx_cl)
  · intro x hx
    have hx_cl : x ∈ closedBall (0 : E) 1 ∩ closedBall e0 (1 / 2) := hU_sub hx.1
    have hnotU : x ∉ U := by rw [← hU_open.interior_eq]; exact hx.2
    have hx_or : x ∈ sphere (0 : E) 1 ∩ closedBall e0 (1 / 2) ∨
        x ∈ closedBall (0 : E) 1 ∩ sphere e0 (1 / 2) := by
      by_cases h1 : x ∈ ball (0 : E) 1
      · right
        refine ⟨hx_cl.1, ?_⟩
        have hnot2 : x ∉ ball e0 (1 / 2) := fun h2 => hnotU ⟨h1, h2⟩
        rw [mem_sphere]
        exact le_antisymm (mem_closedBall.1 hx_cl.2) (not_lt.1 (by simpa [mem_ball] using hnot2))
      · left
        refine ⟨?_, hx_cl.2⟩
        rw [mem_sphere]
        exact le_antisymm (mem_closedBall.1 hx_cl.1) (not_lt.1 (by simpa [mem_ball] using h1))
    rcases hx_or with hsph1 | hsph2
    · have hnorm1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hsph1.1
      have hWx : 0 ≤ W x := hW_sph_nn x hsph1
      have hsq_nn : 0 ≤ K₂ * ‖x - e0‖ ^ 2 := by positivity
      simp only [G, hnorm1, one_pow, sub_self, mul_zero, sub_zero]
      linarith
    · have hdist : ‖x - e0‖ = 1 / 2 := by
        simpa [mem_sphere, dist_eq_norm] using hsph2.2
      have hWx : -CW ≤ W x := (abs_le.1 (hW_bd x hx_cl)).1
      have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by
        have := mem_closedBall_zero_iff.1 hx_cl.1
        nlinarith [norm_nonneg x]
      have hK1_nn' : 0 ≤ K₁ * (1 - ‖x‖ ^ 2) := mul_nonneg hK1_nn h1x
      simp only [G, hdist, hK2]
      linarith

/-- At a boundary minimizer `e₀` of `q ↦ qᵀ T_{k-1}(D²v(q)) q`, the pure normal second derivative
`D2v e₀ e₀ e₀` admits an explicit a priori upper bound independent of `v`. -/
public theorem ball_kHessian_bdry_normal_at_e0_min {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ n + 1)
    {v φ g : E → ℝ} {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin}
    {M_g₀ M_g₁ M₁ Mφ₁ Mφ₂ Mφ₃ Mφ₄ C_F : ℝ}
    (hMg0 : 0 ≤ M_g₀) (hMg1 : 0 ≤ M_g₁) (hM1 : 0 ≤ M₁)
    (hMφ1 : 0 ≤ Mφ₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃) (hMφ4 : 0 ≤ Mφ₄) (_hCF : 0 ≤ C_F)
    (hCF_bd : ∀ (α : Fin n) (x : E),
      x ∈ closedBall (EuclideanSpace.single (0 : Fin (n + 1)) 1) (1 / 2) →
        ‖frameVec α x‖ ≤ C_F ∧
        ‖_root_.fderiv ℝ (frameVec α) x‖ ≤ C_F ∧
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ (frameVec α)) x‖ ≤ C_F)
    (hv_cont : ContinuousOn v (closedBall (0 : E) 1))
    (hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1))
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hv_c3 : ContDiffOn ℝ 3 v (ball (0 : E) 1))
    (hDv_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x)
    (hD2v_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dv (D2v x) x)
    (hDv_bd : ∀ x ∈ closedBall (0 : E) 1, ‖Dv x‖ ≤ M₁)
    (hφ_c4 : ContDiff ℝ 4 φ)
    (hDφ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁)
    (hD2φ_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hD3φ_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃)
    (hD4φ_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ
        (_root_.fderiv ℝ φ))) x‖ ≤ Mφ₄)
    (hv_cone : ∀ x ∈ closedBall (0 : E) 1, D2v x ∈ kHessianCone (n := n) k)
    (hg_diff : ∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x)
    (hpde : ∀ x ∈ ball (0 : E) 1, kHessianRoot k (D2v x) = g x)
    (hg_bd : ∀ x ∈ ball (0 : E) 1, |g x| ≤ M_g₀)
    (hDg_bd : ∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁)
    (hbdry : ∀ q ∈ sphere (0 : E) 1, v q = φ q)
    (he0_min : ∀ q ∈ sphere (0 : E) 1,
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp ⬝ᵥ
        (newtonTensor (k - 1) (symMat (D2v (EuclideanSpace.single 0 1))) *ᵥ
          (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp) ≤
      q.ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2v q)) *ᵥ q.ofLp)) :
    let e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
    let CΦ0 : ℝ := (n : ℝ) ^ 2 * Mφ₂ * C_F ^ 2
    let CΦ1 : ℝ := (n : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂) * C_F ^ 2
    let CΦ2 : ℝ := (n : ℝ) ^ 2 * (Mφ₄ + 4 * Mφ₃ + 4 * Mφ₂) * C_F ^ 2
    let CW : ℝ := (M₁ + Mφ₁) + CΦ0 + (n : ℝ) ^ 2 * (Mφ₂ + M₁ + Mφ₁)
    let KW : ℝ := 2 * M_g₀ + M_g₁ + (n + 1 : ℝ) ^ 2 * (2 * Mφ₂ + Mφ₃ + CΦ2)
    D2v e0 e0 e0 ≤ (KW + 8 * CW) + Mφ₂ + (M₁ + Mφ₁) + CΦ1 := by
  intro e0 CΦ0 CΦ1 CΦ2 CW KW
  have hk1 : 1 ≤ k := by omega
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he0_sph : e0 ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 he0_norm
  have he0_cl : e0 ∈ closedBall (0 : E) 1 := sphere_subset_closedBall he0_sph
  set Dφ : E → E →L[ℝ] ℝ := _root_.fderiv ℝ φ
  set D2φ : E → Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ φ)
  have hDφ_eq : ∀ x : E, HasFDerivAt φ (Dφ x) x := fun x =>
    (hφ_c4.differentiable (by norm_num) x).hasFDerivAt
  have hD2φ_eq : ∀ x : E, HasFDerivAt Dφ (D2φ x) x := fun x =>
    ((hφ_c4.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have hD2φ_c2 : ContDiff ℝ 2 D2φ :=
    (hφ_c4.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hD2v_eq_fd : ∀ x ∈ ball (0 : E) 1, D2v x = _root_.fderiv ℝ (_root_.fderiv ℝ v) x :=
    fun x hx => by
      have hev : Dv =ᶠ[𝓝 x] _root_.fderiv ℝ v := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (hDv_eq y hy).fderiv.symm
      exact ((hD2v_eq x hx).congr_of_eventuallyEq hev.symm).fderiv.symm
  have hD2v_sym : ∀ x ∈ closedBall (0 : E) 1, ∀ a b : E, D2v x a b = D2v x b a := fun x hx =>
    ball_jet_secondFDeriv_symm hD2v_cont hDv_eq hD2v_eq hx
  have hD2φ_sym : ∀ x : E, ∀ a b : E, D2φ x a b = D2φ x b a := fun x a b =>
    (hφ_c4.of_le (m := 2) (by norm_num)).contDiffAt.isSymmSndFDerivAt (by simp) a b
  -- Tangential Hessian at e0 and normalized Newton tensor B₀
  set M0 : Matrix (Fin n) (Fin n) ℝ := subMat0 (symMat (D2v e0))
  have hM0_strict : IsStrictKAdmPV (k - 1) M0 :=
    isStrictKAdmissibleMatrix_subMat0 hk1 hkN (hv_cone e0 he0_cl)
  set T0 : Matrix (Fin n) (Fin n) ℝ := newtonTensor (k - 2) M0
  have hT0_pd : T0.PosDef := newtonTensor_pred_posDef hk2 hkN hM0_strict
  have hT0_tr_pos : 0 < T0.trace := by
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hdiag : ∀ i : Fin n, 0 < T0 i i := fun i => by
      simpa using hT0_pd.2 (x := Finsupp.single i (1 : ℝ)) (by simp)
    exact Finset.sum_pos (fun i _ => hdiag i) Finset.univ_nonempty
  set B0 : Matrix (Fin n) (Fin n) ℝ := (T0.trace)⁻¹ • T0
  have hB0_psd : B0.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hT0_pd.1.eq], fun x => by
      simp only [B0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hT0_tr_pos.le)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.1 hT0_pd.posSemidef).2 x)⟩
  have hB0_tr : B0.trace = 1 := by
    simp only [B0, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hT0_tr_pos.ne']
  have hB0_entry : ∀ α β : Fin n, |B0 α β| ≤ 1 := fun α β => by
    simpa [hB0_tr] using psd_entry_abs_le_trace hB0_psd α β
  -- Tangential Hessian matrix M'(q) in the smooth frame `frameVec`
  let M' : E → Matrix (Fin n) (Fin n) ℝ := fun q =>
    Matrix.of fun α β => D2v q (frameVec α q) (frameVec β q)
  have hM'_at_e0 : M' e0 = M0 := by
    ext α β
    simp only [M', M0, subMat0_apply, Matrix.of_apply, e0, frameVec_at_e0,
      symMat_apply_of_symm (hD2v_sym e0 he0_cl)]
  have hM'_eq_decomp : ∀ q ∈ sphere (0 : E) 1 ∩ closedBall e0 (1 / 2), ∀ α β : Fin n,
      M' q α β = D2φ q (frameVec α q) (frameVec β q) +
        (Dv q - Dφ q) q * (if α = β then (1 : ℝ) else 0) := by
    intro q hq α β
    have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq.1
    have hq0 : 1 + q 0 ≠ 0 :=
      (one_add_coord0_pos_of_mem_ball_e0 (closedBall_subset_ball (by norm_num) hq.2)).ne'
    have hα : ⟪q, frameVec α q⟫ = 0 := by
      rw [real_inner_comm]; exact inner_frameVec_self hq_norm hq0 α
    have hβ : ⟪q, frameVec β q⟫ = 0 := by
      rw [real_inner_comm]; exact inner_frameVec_self hq_norm hq0 β
    have htan := ball_jet_tangential_secondFDeriv_bilin (h := v - φ) (Dh := Dv - Dφ)
      (D2h := D2v - D2φ) (hv_cont.sub hφ_c4.continuous.continuousOn)
      (hDv_cont.sub (hφ_c4.continuous_fderiv (by norm_num)).continuousOn)
      (hD2v_cont.sub hD2φ_c2.continuous.continuousOn)
      (fun x hx => (hDv_eq x hx).sub (hDφ_eq x))
      (fun x hx => (hD2v_eq x hx).sub (hD2φ_eq x))
      (fun p hp => by simp [hbdry p hp]) hq.1 hα hβ
    have hinner := inner_frameVec_frameVec hq_norm hq0 α β
    simp only [M', Matrix.of_apply, Pi.sub_apply, sub_apply] at htan ⊢
    rw [hinner] at htan
    linarith
  -- Key monotonicity inequality: tr(B0 * M'(q)) ≥ tr(B0 * M0) on ∂B₁ ∩ B̄_{1/2}(e₀)
  have htr_ge : ∀ q ∈ sphere (0 : E) 1 ∩ closedBall e0 (1 / 2),
      (B0 * M0).trace ≤ (B0 * M' q).trace := fun q hq => by
    simp only [B0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (barrier_trace_ge_of_e0_min hk2 hkN hD2v_sym hv_cone he0_min hq)
      (inv_nonneg.2 hT0_tr_pos.le)
  -- Auxiliary function Φ₀(x) and barrier function W(x)
  let Φ0 : E → ℝ := fun x =>
    ∑ α : Fin n, ∑ β : Fin n, B0 α β * D2φ x (frameVec α x) (frameVec β x)
  let σ0 : ℝ := (B0 * M0).trace
  let W : E → ℝ := fun x => radDeriv (Dv - Dφ) x + Φ0 x - σ0
  have hΦ0_c2 : ContDiffOn ℝ 2 Φ0 (ball e0 (3 / 4)) := by
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    exact contDiffOn_const.mul ((hD2φ_c2.contDiffOn.clm_apply (contDiffOn_frameVec α)).clm_apply
      (contDiffOn_frameVec β))
  have hΦ0_bds : ∀ x ∈ closedBall (0 : E) 1 ∩ closedBall e0 (1 / 2),
      |Φ0 x| ≤ CΦ0 ∧ ‖_root_.fderiv ℝ Φ0 x‖ ≤ CΦ1 ∧
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ Φ0) x‖ ≤ CΦ2 := fun x hx =>
    barrier_Phi0_bounds hB0_entry hD2φ_c2 hCF_bd hD2φ_bd hD3φ_bd hD4φ_bd hx
  -- Boundary identity: W(q) = tr(B0 * M'(q)) - σ0 on ∂B₁ ∩ B̄_{1/2}(e₀)
  have hW_sph : ∀ q ∈ sphere (0 : E) 1 ∩ closedBall e0 (1 / 2),
      W q = (B0 * M' q).trace - σ0 := by
    intro q hq
    have htr_calc : (B0 * M' q).trace = Φ0 q + (Dv q - Dφ q) q := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Φ0]
      have h1 : ∑ α : Fin n, ∑ β : Fin n, B0 α β * M' q β α =
          (∑ α : Fin n, ∑ β : Fin n, B0 α β * D2φ q (frameVec α q) (frameVec β q)) +
          (Dv q - Dφ q) q * (∑ α : Fin n, B0 α α) := by
        calc ∑ α : Fin n, ∑ β : Fin n, B0 α β * M' q β α
            = ∑ α : Fin n, ∑ β : Fin n,
                (B0 α β * D2φ q (frameVec α q) (frameVec β q) +
                  B0 α β * ((Dv q - Dφ q) q * (if β = α then (1 : ℝ) else 0))) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
              rw [hM'_eq_decomp q hq β α, hD2φ_sym q (frameVec β q) (frameVec α q), mul_add]
          _ = (∑ α : Fin n, ∑ β : Fin n, B0 α β * D2φ q (frameVec α q) (frameVec β q)) +
              (∑ α : Fin n, ∑ β : Fin n,
                B0 α β * ((Dv q - Dφ q) q * (if β = α then (1 : ℝ) else 0))) := by
              simp only [Finset.sum_add_distrib]
          _ = (∑ α : Fin n, ∑ β : Fin n, B0 α β * D2φ q (frameVec α q) (frameVec β q)) +
              (Dv q - Dφ q) q * (∑ α : Fin n, B0 α α) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_eq_single α]
              · simp [mul_comm]
              · intro β _ hβα; simp [hβα]
              · intro h; exact absurd (Finset.mem_univ α) h
      have htr1 : ∑ α : Fin n, B0 α α = 1 := hB0_tr
      rw [h1, htr1, mul_one]
    simp only [W, radDeriv_apply, Pi.sub_apply, htr_calc]
    ring
  have hW_e0 : W e0 = 0 := by
    rw [hW_sph e0 ⟨he0_sph, mem_closedBall_self (by norm_num)⟩, hM'_at_e0, sub_self]
  have hW_sph_nn : ∀ q ∈ sphere (0 : E) 1 ∩ closedBall e0 (1 / 2), 0 ≤ W q := fun q hq => by
    rw [hW_sph q hq]
    exact sub_nonneg.2 (htr_ge q hq)
  -- Bound |σ0| and |W x| on closedBall 0 1 ∩ closedBall e0 (1/2)
  have hσ0_bd : |σ0| ≤ (n : ℝ) ^ 2 * (Mφ₂ + M₁ + Mφ₁) := by
    have hM0_bd : ∀ α β : Fin n, |M0 α β| ≤ Mφ₂ + M₁ + Mφ₁ := fun α β => by
      rw [← hM'_at_e0, hM'_eq_decomp e0 ⟨he0_sph, mem_closedBall_self (by norm_num)⟩ α β,
        frameVec_at_e0, frameVec_at_e0]
      have h1 :
          |D2φ e0 (EuclideanSpace.single α.succ 1) (EuclideanSpace.single β.succ 1)| ≤ Mφ₂ := by
        have he : ∀ r : Fin (n + 1), ‖EuclideanSpace.single r (1 : ℝ)‖ = 1 := fun r => by
          simp [PiLp.norm_single]
        rw [← Real.norm_eq_abs]
        calc ‖D2φ e0 (EuclideanSpace.single α.succ 1) (EuclideanSpace.single β.succ 1)‖
            ≤ ‖D2φ e0 (EuclideanSpace.single α.succ 1)‖ * 1 := by
              simpa [he β.succ] using ContinuousLinearMap.le_opNorm
                (D2φ e0 (EuclideanSpace.single α.succ 1)) (EuclideanSpace.single β.succ (1 : ℝ))
          _ ≤ (‖D2φ e0‖ * 1) * 1 := by
              gcongr
              simpa [he α.succ] using ContinuousLinearMap.le_opNorm (D2φ e0)
                (EuclideanSpace.single α.succ (1 : ℝ))
          _ ≤ Mφ₂ := by simpa using hD2φ_bd e0 he0_cl
      have h2 : |(Dv e0 - Dφ e0) e0| ≤ M₁ + Mφ₁ := by
        rw [← Real.norm_eq_abs]
        calc ‖(Dv e0 - Dφ e0) e0‖
            ≤ ‖Dv e0 - Dφ e0‖ * ‖e0‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖Dv e0‖ + ‖Dφ e0‖) * 1 := by rw [he0_norm]; gcongr; exact norm_sub_le _ _
          _ ≤ M₁ + Mφ₁ := by linarith [hDv_bd e0 he0_cl, hDφ_bd e0 he0_cl]
      calc |D2φ e0 (EuclideanSpace.single α.succ 1) (EuclideanSpace.single β.succ 1) +
              (Dv e0 - Dφ e0) e0 * (if α = β then (1 : ℝ) else 0)|
          ≤ |D2φ e0 (EuclideanSpace.single α.succ 1) (EuclideanSpace.single β.succ 1)| +
            |(Dv e0 - Dφ e0) e0| * |if α = β then (1 : ℝ) else 0| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ Mφ₂ + (M₁ + Mφ₁) * 1 := by
            gcongr
            split_ifs <;> norm_num
        _ = Mφ₂ + M₁ + Mφ₁ := by ring
    calc |σ0| = |∑ α : Fin n, ∑ β : Fin n, B0 α β * M0 β α| := by
          simp only [σ0, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ ≤ ∑ α : Fin n, ∑ β : Fin n, |B0 α β * M0 β α| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _α : Fin n, ∑ _β : Fin n, (Mφ₂ + M₁ + Mφ₁) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          rw [abs_mul]
          calc |B0 α β| * |M0 β α| ≤ 1 * (Mφ₂ + M₁ + Mφ₁) :=
                mul_le_mul (hB0_entry α β) (hM0_bd β α) (abs_nonneg _) zero_le_one
            _ = Mφ₂ + M₁ + Mφ₁ := one_mul _
      _ = (n : ℝ) ^ 2 * (Mφ₂ + M₁ + Mφ₁) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hW_bd : ∀ x ∈ closedBall (0 : E) 1 ∩ closedBall e0 (1 / 2), |W x| ≤ CW := by
    intro x hx
    have hrad : |radDeriv (Dv - Dφ) x| ≤ M₁ + Mφ₁ := by
      rw [radDeriv_apply, Pi.sub_apply, ← Real.norm_eq_abs]
      calc ‖(Dv x - Dφ x) x‖
          ≤ ‖Dv x - Dφ x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Dv x‖ + ‖Dφ x‖) * 1 := by
            gcongr
            · exact norm_sub_le _ _
            · exact mem_closedBall_zero_iff.1 hx.1
        _ ≤ M₁ + Mφ₁ := by linarith [hDv_bd x hx.1, hDφ_bd x hx.1]
    calc |W x| = |radDeriv (Dv - Dφ) x + Φ0 x - σ0| := rfl
      _ ≤ |radDeriv (Dv - Dφ) x + Φ0 x| + |σ0| := abs_sub _ _
      _ ≤ |radDeriv (Dv - Dφ) x| + |Φ0 x| + |σ0| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (M₁ + Mφ₁) + CΦ0 + (n : ℝ) ^ 2 * (Mφ₂ + M₁ + Mφ₁) := by
          linarith [(hΦ0_bds x hx).1, hσ0_bd]
      _ = CW := rfl
  -- Maximum principle on `U = ball 0 1 ∩ ball e0 (1/2)`
  have hCW_nn : 0 ≤ CW := by positivity
  have hKW_nn : 0 ≤ KW := by positivity
  set K₂ : ℝ := 4 * CW
  set K₁ : ℝ := KW / 2 + K₂
  have hK1_nn : 0 ≤ K₁ := by positivity
  have hK2_nn : 0 ≤ K₂ := by positivity
  let G : E → ℝ := fun x => -W x - K₁ * (1 - ‖x‖ ^ 2) - K₂ * ‖x - e0‖ ^ 2
  have hG_le : ∀ x ∈ closure (ball (0 : E) 1 ∩ ball e0 (1 / 2)), G x ≤ 0 := by
    have hU_open : IsOpen (ball (0 : E) 1 ∩ ball e0 (1 / 2)) := isOpen_ball.inter isOpen_ball
    have hU_sub : closure (ball (0 : E) 1 ∩ ball e0 (1 / 2)) ⊆
        closedBall (0 : E) 1 ∩ closedBall e0 (1 / 2) :=
      (closure_inter_subset_inter_closure _ _).trans (by
        rw [closure_ball 0 one_ne_zero, closure_ball e0 (by norm_num)])
    exact barrier_G_nonpos hk1 hkN hMg0 hMg1 hMφ2 hMφ3 (by positivity) hCW_nn hK1_nn hK2_nn
      (by simp only [K₁, KW]; ring) rfl hU_open hU_sub
      hDv_cont hv_c3 hDv_eq hD2v_eq_fd hv_cone hφ_c4 hD2φ_bd hD3φ_bd hg_diff hpde hg_bd hDg_bd
      hΦ0_c2 (fun x hx => (hΦ0_bds x hx).2.2) hW_sph_nn hW_bd
  -- Apply local quadratic barrier radial derivative bound to W at e0
  let DW : E → E →L[ℝ] ℝ := fun x => radDerivFDeriv (Dv - Dφ) (D2v - D2φ) x + _root_.fderiv ℝ Φ0 x
  have hDW_le : DW e0 e0 ≤ 2 * K₁ := by
    refine fderiv_radial_le_of_local_quad_barrier (K₂ := K₂) he0_sph
      (by norm_num : (0 : ℝ) < 1 / 2) ?_ ?_ ?_ hW_e0 ?_
    · exact ((continuousOn_radDeriv ((hDv_cont.sub
        (hφ_c4.continuous_fderiv (by norm_num)).continuousOn).mono inter_subset_left)).add
        (hΦ0_c2.continuousOn.mono (inter_subset_right.trans
          (closedBall_subset_ball (by norm_num))))).sub continuousOn_const
    · exact (continuousOn_radDerivFDeriv
        ((hDv_cont.sub (hφ_c4.continuous_fderiv (by norm_num)).continuousOn).mono inter_subset_left)
        ((hD2v_cont.sub hD2φ_c2.continuous.continuousOn).mono inter_subset_left)).add
        ((hΦ0_c2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn.mono
          (inter_subset_right.trans (closedBall_subset_ball (by norm_num))))
    · intro x hx
      have h1 : HasFDerivAt (radDeriv (Dv - Dφ)) (radDerivFDeriv (Dv - Dφ) (D2v - D2φ) x) x :=
        hasFDerivAt_radDeriv ((hD2v_eq x hx.1).sub (hD2φ_eq x))
      have h2 : HasFDerivAt Φ0 (_root_.fderiv ℝ Φ0 x) x :=
        ((hΦ0_c2.contDiffAt (isOpen_ball.mem_nhds
          (ball_subset_ball (by norm_num) hx.2))).differentiableAt (by norm_num)).hasFDerivAt
      simpa [W, DW] using (h1.add h2).sub_const σ0
    · intro x hx
      have hGx := hG_le x (subset_closure hx)
      simp only [G] at hGx
      linarith
  have hDW_eval : DW e0 e0 = (D2v e0 e0 e0 - D2φ e0 e0 e0) + (Dv e0 - Dφ e0) e0 +
      _root_.fderiv ℝ Φ0 e0 e0 := by
    simp [DW, radDerivFDeriv_apply, Pi.sub_apply, sub_apply]
  have hD2φ_e0 : |D2φ e0 e0 e0| ≤ Mφ₂ := by
    rw [← Real.norm_eq_abs]
    calc ‖D2φ e0 e0 e0‖ ≤ ‖D2φ e0 e0‖ * ‖e0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D2φ e0‖ * ‖e0‖) * ‖e0‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ Mφ₂ := by simpa [he0_norm] using hD2φ_bd e0 he0_cl
  have hDv_e0 : |(Dv e0 - Dφ e0) e0| ≤ M₁ + Mφ₁ := by
    rw [← Real.norm_eq_abs]
    calc ‖(Dv e0 - Dφ e0) e0‖ ≤ ‖Dv e0 - Dφ e0‖ * ‖e0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖Dv e0‖ + ‖Dφ e0‖) * 1 := by
          rw [he0_norm]
          exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) zero_le_one
      _ ≤ M₁ + Mφ₁ := by linarith [hDv_bd e0 he0_cl, hDφ_bd e0 he0_cl]
  have hDΦ0_e0 : |_root_.fderiv ℝ Φ0 e0 e0| ≤ CΦ1 := by
    rw [← Real.norm_eq_abs]
    calc ‖_root_.fderiv ℝ Φ0 e0 e0‖ ≤ ‖_root_.fderiv ℝ Φ0 e0‖ * ‖e0‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ CΦ1 := by
          simpa [he0_norm] using
            (hΦ0_bds e0 ⟨he0_cl, mem_closedBall_self (by norm_num)⟩).2.1
  have h2K1 : 2 * K₁ = KW + 8 * CW := by simp only [K₁, K₂]; ring
  rw [hDW_eval, h2K1] at hDW_le
  linarith [(abs_le.1 hD2φ_e0).2, (abs_le.1 hDv_e0).1, (abs_le.1 hDΦ0_e0).1]


end PaperLib.Analysis.NonlinearPotentialPDE
