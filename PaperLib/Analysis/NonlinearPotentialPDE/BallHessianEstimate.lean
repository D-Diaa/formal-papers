/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianBarrier

import PaperLib.Analysis.NonlinearPotentialPDE.InteriorEvansKrylov
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global $C^2$ A Priori Estimates for the $k$-Hessian Equation on the Unit Ball

Proves `TauCeti.PDE.exists_ball_kHessian_bdry_normal_c2_bound` and the global $C^2(\overline{B_1})$
a priori estimate `TauCeti.PDE.exists_ball_kHessian_apriori_c2`.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

private def conjBilinCLM (Q0 : E ≃ₗᵢ[ℝ] E) : Bilin →L[ℝ] Bilin :=
  LinearMap.mkContinuous
    { toFun := conjBilin Q0
      map_add' := fun B₁ B₂ => by ext u w; simp [conjBilin_apply]
      map_smul' := fun r B => by ext u w; simp [conjBilin_apply] } 1 fun B => by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun u => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg u))
      fun w => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, conjBilin_apply]
    calc ‖B (Q0 u) (Q0 w)‖ ≤ ‖B (Q0 u)‖ * ‖Q0 w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * ‖Q0 u‖) * ‖Q0 w‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖B‖ * ‖u‖ * ‖w‖ := by simp [Q0.norm_map]

private def conjTrilinCLM (Q0 : E ≃ₗᵢ[ℝ] E) :
    (E →L[ℝ] Bilin) →L[ℝ] (E →L[ℝ] Bilin) :=
  LinearMap.mkContinuous
    { toFun := fun T =>
        (conjBilinCLM Q0).comp (T.comp Q0.toLinearIsometry.toContinuousLinearMap)
      map_add' := fun T₁ T₂ => by ext a u w; simp [conjBilinCLM, conjBilin_apply]
      map_smul' := fun r T => by ext a u w; simp [conjBilinCLM, conjBilin_apply] } 1 fun T => by
    rw [one_mul]
    have hB : ‖conjBilinCLM Q0‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hQ : ‖Q0.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [Q0.norm_map]
    calc ‖(conjBilinCLM Q0).comp (T.comp Q0.toLinearIsometry.toContinuousLinearMap)‖
        ≤ ‖conjBilinCLM Q0‖ * ‖T.comp Q0.toLinearIsometry.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖T‖ * ‖Q0.toLinearIsometry.toContinuousLinearMap‖) :=
          mul_le_mul hB (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖T‖ * 1) := by gcongr
      _ = ‖T‖ := by ring

private lemma fderiv_comp_clm_orth {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F →L[ℝ] G) (Q0 : E ≃ₗᵢ[ℝ] E) {f : E → F} (hf : Differentiable ℝ f) (x : E) :
    _root_.fderiv ℝ (fun y => Φ (f (Q0 y))) x =
      Φ.comp ((_root_.fderiv ℝ f (Q0 x)).comp Q0.toLinearIsometry.toContinuousLinearMap) :=
  (Φ.hasFDerivAt.comp x
    ((hf (Q0 x)).hasFDerivAt.comp x
      Q0.toLinearIsometry.toContinuousLinearMap.hasFDerivAt)).fderiv

private lemma opNorm_clm_comp_orth_le {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F →L[ℝ] G) (Q0 : E ≃ₗᵢ[ℝ] E) (hΦ : ‖Φ‖ ≤ 1) (A : E →L[ℝ] F) :
    ‖Φ.comp (A.comp Q0.toLinearIsometry.toContinuousLinearMap)‖ ≤ ‖A‖ := by
  have hQ : ‖Q0.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [Q0.norm_map]
  calc ‖Φ.comp (A.comp Q0.toLinearIsometry.toContinuousLinearMap)‖
      ≤ ‖Φ‖ * ‖A.comp Q0.toLinearIsometry.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * ‖Q0.toLinearIsometry.toContinuousLinearMap‖) :=
        mul_le_mul hΦ (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖A‖ * 1) := by gcongr
    _ = ‖A‖ := by ring

private lemma contDiff_comp_orth_deriv_bounds (Q0 : E ≃ₗᵢ[ℝ] E)
    {φ : E → ℝ} {Mφ₁ Mφ₂ Mφ₃ Mφ₄ : ℝ}
    (hφ_c4 : ContDiff ℝ 4 φ)
    (hDφ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁)
    (hD2φ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hD3φ_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃)
    (hD4φ_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ))) x‖ ≤ Mφ₄) :
    ContDiff ℝ 4 (fun x => φ (Q0 x)) ∧
    (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (fun y => φ (Q0 y)) x‖ ≤ Mφ₁) ∧
    (∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (fun y => φ (Q0 y))) x‖ ≤ Mφ₂) ∧
    (∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ (fun y => φ (Q0 y)))) x‖ ≤ Mφ₃) ∧
    (∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ
        (_root_.fderiv ℝ (fun y => φ (Q0 y))))) x‖ ≤ Mφ₄) := by
  let φt : E → ℝ := fun x => φ (Q0 x)
  have hQ0_cl : ∀ x ∈ closedBall (0 : E) 1, Q0 x ∈ closedBall (0 : E) 1 := fun x hx => by
    simpa [mem_closedBall_zero_iff, Q0.norm_map] using hx
  have hφ1 : ContDiff ℝ 3 (_root_.fderiv ℝ φ) := hφ_c4.fderiv_right (m := 3) (by norm_num)
  have hφ2 : ContDiff ℝ 2 (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) :=
    hφ1.fderiv_right (m := 2) (by norm_num)
  have hφ3 : ContDiff ℝ 1 (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ))) :=
    hφ2.fderiv_right (m := 1) (by norm_num)
  have hφt_c4 : ContDiff ℝ 4 φt := hφ_c4.comp Q0.toLinearIsometry.toContinuousLinearMap.contDiff
  have hφt_d1 : ∀ x : E, _root_.fderiv ℝ φt x =
      (_root_.fderiv ℝ φ (Q0 x)).comp Q0.toLinearIsometry.toContinuousLinearMap := fun x =>
    (((hφ_c4.differentiable (by norm_num) (Q0 x)).hasFDerivAt).comp x
      Q0.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv
  have hQ0_op : ‖Q0.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [Q0.norm_map]
  have hDφt_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φt x‖ ≤ Mφ₁ := fun x hx => by
    rw [hφt_d1]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hQ0_op (norm_nonneg _)).trans
        (by rw [mul_one]; exact hDφ_bd (Q0 x) (hQ0_cl x hx)))
  let L1 : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip Q0.toLinearIsometry.toContinuousLinearMap
  have hφt_d2 : ∀ x : E, _root_.fderiv ℝ (_root_.fderiv ℝ φt) x =
      conjBilinCLM Q0 (_root_.fderiv ℝ (_root_.fderiv ℝ φ) (Q0 x)) := fun x => by
    have hev : _root_.fderiv ℝ φt = fun y => L1 (_root_.fderiv ℝ φ (Q0 y)) := funext hφt_d1
    rw [hev, fderiv_comp_clm_orth L1 Q0 (hφ1.differentiable (by norm_num)) x]
    ext a b; simp [L1, conjBilinCLM, conjBilin_apply]
  have hB_norm : ‖conjBilinCLM Q0‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hD2φt_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φt) x‖ ≤ Mφ₂ := fun x hx => by
    rw [hφt_d2]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _)).trans
        (by rw [one_mul]; exact hD2φ_bd (Q0 x) (hQ0_cl x hx)))
  have hφt_d3 : ∀ x : E, _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φt)) x =
      conjTrilinCLM Q0 (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) (Q0 x)) := fun x => by
    have hev : _root_.fderiv ℝ (_root_.fderiv ℝ φt) = fun y =>
        conjBilinCLM Q0 (_root_.fderiv ℝ (_root_.fderiv ℝ φ) (Q0 y)) := funext hφt_d2
    rw [hev, fderiv_comp_clm_orth (conjBilinCLM Q0) Q0 (hφ2.differentiable (by norm_num)) x]
    rfl
  have hT_norm : ‖conjTrilinCLM Q0‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hD3φt_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φt)) x‖ ≤ Mφ₃ := fun x hx => by
    rw [hφt_d3]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)).trans
        (by rw [one_mul]; exact hD3φ_bd (Q0 x) (hQ0_cl x hx)))
  have hD4φt_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φt))) x‖ ≤ Mφ₄ :=
    fun x hx => by
      have hev : _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φt)) = fun y =>
          conjTrilinCLM Q0 (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) (Q0 y)) :=
        funext hφt_d3
      rw [hev, fderiv_comp_clm_orth (conjTrilinCLM Q0) Q0 (hφ3.differentiable one_ne_zero) x]
      exact (opNorm_clm_comp_orth_le (conjTrilinCLM Q0) Q0 hT_norm _).trans
        (hD4φ_bd (Q0 x) (hQ0_cl x hx))
  exact ⟨hφt_c4, hDφt_bd, hD2φt_bd, hD3φt_bd, hD4φt_bd⟩

private lemma contDiff4_fderiv_jet {φ : E → ℝ} (hφ_c4 : ContDiff ℝ 4 φ) :
    (∀ x : E, HasFDerivAt φ (_root_.fderiv ℝ φ x) x) ∧
    (∀ x : E, HasFDerivAt (_root_.fderiv ℝ φ) (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x) x) ∧
    ContinuousOn (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) (closedBall (0 : E) 1) :=
  ⟨fun x => (hφ_c4.differentiable (by norm_num) x).hasFDerivAt,
   fun x =>
     ((hφ_c4.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt,
   ((hφ_c4.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
     (by norm_num)).continuous.continuousOn⟩

private lemma ball_kHessian_bdry_frame_bounds {k : ℕ} {K₀ M_mix Mφ₂ : ℝ}
    (hK0_nn : 0 ≤ K₀)
    {v φ : E → ℝ} {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin}
    (hv_cont : ContinuousOn v (closedBall (0 : E) 1))
    (hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1))
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hDv_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x)
    (hD2v_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dv (D2v x) x)
    (hφ_c4 : ContDiff ℝ 4 φ)
    (hD2φ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hcone_cl : ∀ p ∈ closedBall (0 : E) 1, D2v p ∈ kHessianCone (n := n) k)
    (hDv_diff : ∀ p ∈ sphere (0 : E) 1, ‖Dv p - _root_.fderiv ℝ φ p‖ ≤ 2 * K₀)
    (hmix : ∀ (i j : Fin (n + 1)) (p : E), p ∈ sphere (0 : E) 1 →
      |(D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) p (rotGen i j p)| ≤ M_mix)
    (hbdry : ∀ p ∈ sphere (0 : E) 1, v p = φ p)
    {p : E} (hp : p ∈ sphere (0 : E) 1) :
    let hp_n : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
    let Q : E ≃ₗᵢ[ℝ] E := rotateToE0 p hp_n
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := symMat (conjBilin Q (D2v p))
    IsStrictKAdmPV k M ∧
    M 0 0 = D2v p p p ∧
    (∀ α β : Fin n, |subMat0 M α β| ≤ Mφ₂ + 2 * K₀) ∧
    (∀ β : Fin n, |col0 M β| ≤ Mφ₂ + (n + 1 : ℝ) ^ 2 * M_mix) := by
  intro hp_n Q M
  obtain ⟨hDφ_eq, hD2φ_eq, hD2φ_cont⟩ := contDiff4_fderiv_jet hφ_c4
  have hD2v_sym := ball_jet_secondFDeriv_symm hD2v_cont hDv_eq hD2v_eq
    (sphere_subset_closedBall hp)
  have hM_adm : IsStrictKAdmPV k M :=
    conjBilin_mem_kHessianCone Q (hcone_cl p (sphere_subset_closedBall hp))
  have hM_sym : ∀ a b : E, conjBilin Q (D2v p) a b = conjBilin Q (D2v p) b a := fun a b =>
    hD2v_sym (Q a) (Q b)
  have hM00 : M 0 0 = D2v p p p := by
    simp only [M, Q, symMat_apply_of_symm hM_sym, conjBilin_apply, rotateToE0_apply_zero hp_n]
  have hsub_bd : ∀ α β : Fin n, |subMat0 M α β| ≤ Mφ₂ + 2 * K₀ := fun α β => by
    have hα_orth : ⟪p, Q (EuclideanSpace.single α.succ 1)⟫ = 0 := by
      rw [← rotateToE0_apply_zero hp_n, Q.inner_map_map, EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single, Fin.succ_ne_zero]
    have hβ_orth : ⟪p, Q (EuclideanSpace.single β.succ 1)⟫ = 0 := by
      rw [← rotateToE0_apply_zero hp_n, Q.inner_map_map, EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single, Fin.succ_ne_zero]
    have htan := ball_jet_tangential_secondFDeriv_bilin (h := v - φ)
      (Dh := Dv - _root_.fderiv ℝ φ) (D2h := D2v - _root_.fderiv ℝ (_root_.fderiv ℝ φ))
      (hv_cont.sub hφ_c4.continuous.continuousOn)
      (hDv_cont.sub (hφ_c4.continuous_fderiv (by norm_num)).continuousOn)
      (hD2v_cont.sub hD2φ_cont)
      (fun x hx => (hDv_eq x hx).sub (hDφ_eq x))
      (fun x hx => (hD2v_eq x hx).sub (hD2φ_eq x))
      (fun y hy => by simp [hbdry y hy]) hp hα_orth hβ_orth
    have hQ_inner : |⟪Q (EuclideanSpace.single α.succ 1),
        Q (EuclideanSpace.single β.succ 1)⟫| ≤ 1 := by
      calc |⟪Q (EuclideanSpace.single α.succ 1), Q (EuclideanSpace.single β.succ 1)⟫|
          ≤ ‖Q (EuclideanSpace.single α.succ 1)‖ * ‖Q (EuclideanSpace.single β.succ 1)‖ :=
            abs_real_inner_le_norm _ _
        _ = 1 := by simp [Q.norm_map, PiLp.norm_single]
    have hφ_t : |_root_.fderiv ℝ (_root_.fderiv ℝ φ) p (Q (EuclideanSpace.single α.succ 1))
        (Q (EuclideanSpace.single β.succ 1))| ≤ Mφ₂ := by
      have hβ1 : ‖Q (EuclideanSpace.single β.succ 1)‖ = 1 := by
        simp [Q.norm_map, PiLp.norm_single]
      have hα1 : ‖Q (EuclideanSpace.single α.succ 1)‖ = 1 := by
        simp [Q.norm_map, PiLp.norm_single]
      rw [← Real.norm_eq_abs]
      calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) p (Q (EuclideanSpace.single α.succ 1))
              (Q (EuclideanSpace.single β.succ 1))‖
          ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) p (Q (EuclideanSpace.single α.succ 1))‖ *
              ‖Q (EuclideanSpace.single β.succ 1)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) p‖ *
              ‖Q (EuclideanSpace.single α.succ 1)‖) * 1 := by
            rw [hβ1]
            exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
        _ ≤ Mφ₂ := by
            rw [hα1, mul_one, mul_one]
            exact hD2φ_bd p (sphere_subset_closedBall hp)
    have hDv_p : |(Dv p - _root_.fderiv ℝ φ p) p| ≤ 2 * K₀ := by
      rw [← Real.norm_eq_abs]
      calc ‖(Dv p - _root_.fderiv ℝ φ p) p‖ ≤ ‖Dv p - _root_.fderiv ℝ φ p‖ * ‖p‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * K₀ := by simpa [hp_n] using hDv_diff p hp
    simp only [subMat0_apply, M, symMat_apply_of_symm hM_sym, conjBilin_apply]
    simp only [Pi.sub_apply, sub_apply] at htan
    have heq : D2v p (Q (EuclideanSpace.single α.succ 1)) (Q (EuclideanSpace.single β.succ 1)) =
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) p (Q (EuclideanSpace.single α.succ 1))
          (Q (EuclideanSpace.single β.succ 1)) +
        (Dv p - _root_.fderiv ℝ φ p) p *
          ⟪Q (EuclideanSpace.single α.succ 1), Q (EuclideanSpace.single β.succ 1)⟫ := by
      simp only [sub_apply]
      linarith only [htan]
    rw [heq]
    calc |_root_.fderiv ℝ (_root_.fderiv ℝ φ) p (Q (EuclideanSpace.single α.succ 1))
            (Q (EuclideanSpace.single β.succ 1)) +
          (Dv p - _root_.fderiv ℝ φ p) p *
            ⟪Q (EuclideanSpace.single α.succ 1), Q (EuclideanSpace.single β.succ 1)⟫|
        ≤ |_root_.fderiv ℝ (_root_.fderiv ℝ φ) p (Q (EuclideanSpace.single α.succ 1))
            (Q (EuclideanSpace.single β.succ 1))| +
          |(Dv p - _root_.fderiv ℝ φ p) p| *
            |⟪Q (EuclideanSpace.single α.succ 1), Q (EuclideanSpace.single β.succ 1)⟫| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ Mφ₂ + 2 * K₀ * 1 :=
          add_le_add hφ_t (mul_le_mul hDv_p hQ_inner (abs_nonneg _) (by linarith only [hK0_nn]))
      _ = Mφ₂ + 2 * K₀ := by ring
  have hcol_bd : ∀ β : Fin n, |col0 M β| ≤ Mφ₂ + (n + 1 : ℝ) ^ 2 * M_mix := fun β => by
    set u : E := Q (EuclideanSpace.single β.succ 1)
    have hu_norm : ‖u‖ = 1 := by simp [u, Q.norm_map, PiLp.norm_single]
    have hu_orth : ⟪u, p⟫ = 0 := by
      rw [real_inner_comm, ← rotateToE0_apply_zero hp_n, Q.inner_map_map,
        EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single, Fin.succ_ne_zero]
    have hdecomp := bilin_normal_tangent_eq_sum_rotGen
      (D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) hp_n u
    rw [hu_orth, zero_smul, sub_zero] at hdecomp
    have hdiff_bd : |(D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) p u| ≤
        (n + 1 : ℝ) ^ 2 * M_mix := by
      rw [hdecomp]
      calc |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (p j * u i) *
              (D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) p (rotGen i j p)|
          ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |(p j * u i) *
              (D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) p (rotGen i j p)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), M_mix := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have hpj : |p j| ≤ 1 := by
              simpa [Real.norm_eq_abs, hp_n] using PiLp.norm_apply_le p j
            have hui : |u i| ≤ 1 := by
              simpa [Real.norm_eq_abs, hu_norm] using PiLp.norm_apply_le u i
            calc |p j| * |u i| *
                  |(D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) p (rotGen i j p)|
                ≤ (1 * 1) * M_mix :=
                  mul_le_mul (mul_le_mul hpj hui (abs_nonneg _) zero_le_one)
                    (hmix i j p hp) (abs_nonneg _) (by norm_num)
              _ = M_mix := by ring
        _ = (n + 1 : ℝ) ^ 2 * M_mix := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hφ_pu : |_root_.fderiv ℝ (_root_.fderiv ℝ φ) p p u| ≤ Mφ₂ := by
      rw [← Real.norm_eq_abs]
      calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) p p u‖
          ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) p p‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) p‖ * ‖p‖) * ‖u‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mφ₂ := by simpa [hp_n, hu_norm] using hD2φ_bd p (sphere_subset_closedBall hp)
    simp only [col0_apply, M, Q, symMat_apply_of_symm hM_sym, conjBilin_apply,
      rotateToE0_apply_zero hp_n]
    change |D2v p p u| ≤ Mφ₂ + (n + 1 : ℝ) ^ 2 * M_mix
    have hsplit : D2v p p u = (D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) p u +
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) p p u := by simp
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith only [hdiff_bd, hφ_pu])
  exact ⟨hM_adm, hM00, hsub_bd, hcol_bd⟩

private lemma ball_kHessian_bdry_normal_ge_two {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ n + 1)
    {c_g M_g₀ M_g₁ M₁ Mφ₁ Mφ₂ Mφ₃ Mφ₄ M_tan B_col C_F : ℝ}
    (hcg : 0 < c_g) (hMg0 : 0 ≤ M_g₀) (hMg1 : 0 ≤ M_g₁) (hM1_nn : 0 ≤ M₁)
    (hMφ1 : 0 ≤ Mφ₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃) (hMφ4 : 0 ≤ Mφ₄)
    (hMtan_nn : 0 ≤ M_tan) (hBcol_nn : 0 ≤ B_col) (hCF_nn : 0 ≤ C_F)
    (hCF_bd : ∀ (α : Fin n) (x : E),
      x ∈ closedBall (EuclideanSpace.single (0 : Fin (n + 1)) 1) (1 / 2) →
        ‖frameVec α x‖ ≤ C_F ∧
        ‖_root_.fderiv ℝ (frameVec α) x‖ ≤ C_F ∧
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ (frameVec α)) x‖ ≤ C_F) :
    ∃ M_upk : ℝ, 0 ≤ M_upk ∧
      ∀ ⦃v φ g : E → ℝ⦄ ⦃Dv : E → E →L[ℝ] ℝ⦄ ⦃D2v : E → Bilin⦄,
        ContinuousOn v (closedBall (0 : E) 1) →
        ContinuousOn Dv (closedBall (0 : E) 1) →
        ContinuousOn D2v (closedBall (0 : E) 1) →
        ContDiffOn ℝ 3 v (ball (0 : E) 1) →
        (∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x) →
        (∀ x ∈ ball (0 : E) 1, HasFDerivAt Dv (D2v x) x) →
        (∀ x ∈ closedBall (0 : E) 1, ‖Dv x‖ ≤ M₁) →
        ContDiff ℝ 4 φ →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁) →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ))) x‖ ≤ Mφ₄) →
        (∀ x ∈ closedBall (0 : E) 1,
          D2v x ∈ kHessianCone (n := n) k ∧ c_g ≤ kHessianRoot k (D2v x)) →
        (∀ x ∈ closedBall (0 : E) 1, kHessianRoot k (D2v x) ≤ M_g₀) →
        (∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x) →
        (∀ x ∈ ball (0 : E) 1, kHessianRoot k (D2v x) = g x) →
        (∀ x ∈ ball (0 : E) 1, |g x| ≤ M_g₀) →
        (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁) →
        (∀ p ∈ sphere (0 : E) 1, v p = φ p) →
        (∀ (p : E) (hp : p ∈ sphere (0 : E) 1),
          let hp_n : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
          let Q : E ≃ₗᵢ[ℝ] E := rotateToE0 p hp_n
          let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := symMat (conjBilin Q (D2v p))
          IsStrictKAdmPV k M ∧ M 0 0 = D2v p p p ∧
          (∀ α β : Fin n, |subMat0 M α β| ≤ M_tan) ∧
          (∀ β : Fin n, |col0 M β| ≤ B_col)) →
        ∀ q ∈ sphere (0 : E) 1, D2v q q q ≤ M_upk := by
  have hk1 : 1 ≤ k := by omega
  let CΦ0 : ℝ := (n : ℝ) ^ 2 * Mφ₂ * C_F ^ 2
  let CΦ1 : ℝ := (n : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂) * C_F ^ 2
  let CΦ2 : ℝ := (n : ℝ) ^ 2 * (Mφ₄ + 4 * Mφ₃ + 4 * Mφ₂) * C_F ^ 2
  let CW : ℝ := (M₁ + Mφ₁) + CΦ0 + (n : ℝ) ^ 2 * (Mφ₂ + M₁ + Mφ₁)
  let KW : ℝ := 2 * M_g₀ + M_g₁ + (n + 1 : ℝ) ^ 2 * (2 * Mφ₂ + Mφ₃ + CΦ2)
  let C_top : ℝ := (KW + 8 * CW) + Mφ₂ + (M₁ + Mφ₁) + CΦ1
  let D_den : ℝ := C_top + (n : ℝ) ^ 2 * M_tan + 1
  let c_star : ℝ := c_g ^ k / D_den
  let M_upk : ℝ := (M_g₀ ^ k + (Nat.choose n k : ℝ) * ((n : ℝ) * M_tan) ^ k +
    (n : ℝ) ^ 3 * B_col ^ 2 * ((Nat.choose n (k - 2) : ℝ) * ((n : ℝ) * M_tan) ^ (k - 2))) / c_star
  have hCΦ0_nn : 0 ≤ CΦ0 := mul_nonneg (mul_nonneg (sq_nonneg _) hMφ2) (sq_nonneg _)
  have hCΦ1_nn : 0 ≤ CΦ1 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hMφ3, hMφ2])) (sq_nonneg _)
  have hCΦ2_nn : 0 ≤ CΦ2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hMφ4, hMφ3, hMφ2])) (sq_nonneg _)
  have hCW_nn : 0 ≤ CW := by
    have h1 : 0 ≤ (n : ℝ) ^ 2 * (Mφ₂ + M₁ + Mφ₁) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hMφ2, hM1_nn, hMφ1])
    dsimp only [CW]; linarith only [hM1_nn, hMφ1, hCΦ0_nn, h1]
  have hKW_nn : 0 ≤ KW := by
    have h1 : 0 ≤ (n + 1 : ℝ) ^ 2 * (2 * Mφ₂ + Mφ₃ + CΦ2) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hMφ2, hMφ3, hCΦ2_nn])
    dsimp only [KW]; linarith only [hMg0, hMg1, h1]
  have hCtop_nn : 0 ≤ C_top := by
    dsimp only [C_top]; linarith only [hKW_nn, hCW_nn, hMφ2, hM1_nn, hMφ1, hCΦ1_nn]
  have hD_pos : 0 < D_den := by
    have h1 : 0 ≤ (n : ℝ) ^ 2 * M_tan := mul_nonneg (sq_nonneg _) hMtan_nn
    dsimp only [D_den]; linarith only [hCtop_nn, h1]
  have hc_star_pos : 0 < c_star := div_pos (pow_pos hcg k) hD_pos
  have hMupk_nn : 0 ≤ M_upk := by
    refine div_nonneg ?_ hc_star_pos.le
    have h1 : 0 ≤ M_g₀ ^ k := pow_nonneg hMg0 k
    have h2 : 0 ≤ (Nat.choose n k : ℝ) * ((n : ℝ) * M_tan) ^ k :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hMtan_nn) k)
    have h3 : 0 ≤ (n : ℝ) ^ 3 * B_col ^ 2 *
        ((Nat.choose n (k - 2) : ℝ) * ((n : ℝ) * M_tan) ^ (k - 2)) :=
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (sq_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hMtan_nn) (k - 2)))
    linarith only [h1, h2, h3]
  refine ⟨M_upk, hMupk_nn, ?_⟩
  intro v φ g Dv D2v hv_cont hDv_cont hD2v_cont hv_c3 hDv_eq hD2v_eq hDv_glob hφ_c4
    hDφ_bd hD2φ_bd hD3φ_bd hD4φ_bd hcone_cl hF_le_cl hg_diff hpde hg_bd hDg_bd hbdry hM_frame q hq
  let τ : E → ℝ := fun p => p.ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2v p)) *ᵥ p.ofLp)
  have hτ_cont : ContinuousOn τ (sphere (0 : E) 1) := by
    have hsym_cont : Continuous (symMat (n := n)) :=
      continuous_matrix fun i j => by
        have hev : ∀ a b : E, Continuous (fun B : Bilin => B a b) := fun a b =>
          (ContinuousLinearMap.apply ℝ ℝ b).continuous.comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).continuous
        have heq : (fun B : Bilin => symMat B i j) =
            (fun _ : Bilin => (2 : ℝ)⁻¹) *
              ((fun B : Bilin => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
                (fun B : Bilin => B (EuclideanSpace.single j 1)
                  (EuclideanSpace.single i 1))) := by
          ext B; simp [symMat_apply]
        rw [heq]
        exact continuous_const.mul ((hev _ _).add (hev _ _))
    have hT_cont : Continuous (newtonTensor (k - 1) (N := n + 1)) := by
      have heq : (newtonTensor (k - 1) (N := n + 1)) =
          fun A => ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r •
            (elemSymmMatrix (k - 1 - r) A • A ^ r) := by
        funext A
        simpa [Nat.sub_add_cancel hk1] using newtonTensor_eq_sum (k - 1) A
      rw [heq]
      refine Finset.induction_on (Finset.range k) continuous_const fun r s hr ih => ?_
      have hterm : Continuous (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ =>
          (-1 : ℝ) ^ r • (elemSymmMatrix (k - 1 - r) A • A ^ r)) := by
        have h1 : Continuous (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ =>
            elemSymmMatrix (k - 1 - r) A • A ^ r) :=
          ((cont_pvElemSymm (k - 1 - r)).smul (continuous_pow r)).congr
            (fun A => Pi.smul_apply _ _ A)
        exact h1.const_smul ((-1 : ℝ) ^ r)
      exact (hterm.add ih).congr fun A => by simp [Finset.sum_insert hr]
    have hmat : ContinuousOn (fun p => newtonTensor (k - 1) (symMat (D2v p)))
        (sphere (0 : E) 1) :=
      hT_cont.comp_continuousOn (hsym_cont.comp_continuousOn
        (hD2v_cont.mono sphere_subset_closedBall))
    have hsum_cont : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → E → ℝ),
        (∀ j ∈ s, ContinuousOn (f j) (sphere (0 : E) 1)) →
        ContinuousOn (fun p => ∑ j ∈ s, f j p) (sphere (0 : E) 1) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a t ha ih =>
        have h1 : ContinuousOn (f a) (sphere (0 : E) 1) := hf a (Finset.mem_insert_self a t)
        have h2 : ContinuousOn (fun p => ∑ j ∈ t, f j p) (sphere (0 : E) 1) :=
          ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
        exact (h1.add h2).congr fun p _ => by simp [Finset.sum_insert ha]
    change ContinuousOn (fun p : E => ∑ i : Fin (n + 1), p i *
      ∑ j : Fin (n + 1), newtonTensor (k - 1) (symMat (D2v p)) i j * p j) (sphere (0 : E) 1)
    refine hsum_cont Finset.univ _ fun i _ => ?_
    have hpi : ContinuousOn (fun p : E => (p i : ℝ)) (sphere (0 : E) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
    have hinner : ContinuousOn (fun p : E =>
        ∑ j : Fin (n + 1), newtonTensor (k - 1) (symMat (D2v p)) i j * p j) (sphere (0 : E) 1) := by
      refine hsum_cont Finset.univ _ fun j _ => ?_
      have hprojM : Continuous (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hij : ContinuousOn (fun p : E => newtonTensor (k - 1) (symMat (D2v p)) i j)
          (sphere (0 : E) 1) :=
        (hprojM.comp_continuousOn hmat).congr fun _ _ => rfl
      have hpj : ContinuousOn (fun p : E => (p j : ℝ)) (sphere (0 : E) 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn
      exact (hij.mul hpj).congr fun p _ => by simp
    exact (hpi.mul hinner).congr fun p _ => by simp
  have hsph_ne : (sphere (0 : E) 1).Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp [PiLp.norm_single]⟩
  obtain ⟨q0, hq0_sph, hq0_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hsph_ne hτ_cont
  have hq0_n : ‖q0‖ = 1 := mem_sphere_zero_iff_norm.1 hq0_sph
  set Q0 : E ≃ₗᵢ[ℝ] E := rotateToE0 q0 hq0_n
  let vt : E → ℝ := fun x => v (Q0 x)
  let gt : E → ℝ := fun x => g (Q0 x)
  let Dvt : E → E →L[ℝ] ℝ := fun x => (Dv (Q0 x)).comp Q0.toLinearIsometry.toContinuousLinearMap
  let D2vt : E → Bilin := fun x => conjBilin Q0 (D2v (Q0 x))
  have hQ0_ball : ∀ x ∈ ball (0 : E) 1, Q0 x ∈ ball (0 : E) 1 := fun x hx => by
    simpa [mem_ball_zero_iff, Q0.norm_map] using hx
  have hQ0_cl : ∀ x ∈ closedBall (0 : E) 1, Q0 x ∈ closedBall (0 : E) 1 := fun x hx => by
    simpa [mem_closedBall_zero_iff, Q0.norm_map] using hx
  have hQ0_sph : ∀ x ∈ sphere (0 : E) 1, Q0 x ∈ sphere (0 : E) 1 := fun x hx => by
    simpa [mem_sphere_zero_iff_norm, Q0.norm_map] using hx
  have hDvt_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt vt (Dvt x) x := fun x hx =>
    (hDv_eq (Q0 x) (hQ0_ball x hx)).comp x Q0.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  have hD2vt_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dvt (D2vt x) x := fun x hx => by
    have h1 := ((ContinuousLinearMap.compL ℝ E E ℝ).flip
      Q0.toLinearIsometry.toContinuousLinearMap).hasFDerivAt.comp x
      ((hD2v_eq (Q0 x) (hQ0_ball x hx)).comp x
        Q0.toLinearIsometry.toContinuousLinearMap.hasFDerivAt)
    exact h1.congr_fderiv (by ext a b; simp [D2vt, conjBilin_apply])
  have hQ0_op : ‖Q0.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [Q0.norm_map]
  obtain ⟨hφt_c4, hDφt_bd, hD2φt_bd, hD3φt_bd, hD4φt_bd⟩ :=
    contDiff_comp_orth_deriv_bounds Q0 hφ_c4 hDφ_bd hD2φ_bd hD3φ_bd hD4φ_bd
  have he0_min_t : ∀ p ∈ sphere (0 : E) 1,
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp ⬝ᵥ
        (newtonTensor (k - 1) (symMat (D2vt (EuclideanSpace.single 0 1))) *ᵥ
          (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp) ≤
      p.ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2vt p)) *ᵥ p.ofLp) := by
    intro p hp
    have hconj_quad : ∀ x : E,
        x.ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2vt x)) *ᵥ x.ofLp) =
          (Q0 x).ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2v (Q0 x))) *ᵥ (Q0 x).ofLp) := by
      intro x
      have hconj := newtonTensor_conj_orth (k - 1) (A := symMat (D2v (Q0 x)))
        (U := (frameOrthMat Q0)ᵀ)
        (by simpa [Matrix.transpose_transpose] using frameOrthMat_transpose_mul Q0)
      rw [Matrix.transpose_transpose] at hconj
      rw [show symMat (D2vt x) = (frameOrthMat Q0)ᵀ * symMat (D2v (Q0 x)) * frameOrthMat Q0 from
        symMat_conjBilin_eq Q0 (D2v (Q0 x)), hconj]
      have hQx : frameOrthMat Q0 *ᵥ x.ofLp = (Q0 x).ofLp := by
        ext i
        have hx_rep : x = ∑ j : Fin (n + 1), x j • EuclideanSpace.single j (1 : ℝ) := by
          ext r; simp [Pi.single_apply]
        have hproj : (Q0 x).ofLp i = ∑ j : Fin (n + 1),
            x.ofLp j * (Q0 (EuclideanSpace.single j 1)).ofLp i := by
          change (EuclideanSpace.proj (𝕜 := ℝ) i) (Q0 x) = _
          conv_lhs => rw [hx_rep, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [map_smul, smul_eq_mul]
        rw [hproj]
        simp only [Matrix.mulVec, dotProduct, frameOrthMat_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      calc x.ofLp ⬝ᵥ (((frameOrthMat Q0)ᵀ * newtonTensor (k - 1) (symMat (D2v (Q0 x))) *
              frameOrthMat Q0) *ᵥ x.ofLp)
          = x.ofLp ⬝ᵥ ((frameOrthMat Q0)ᵀ *ᵥ
              (newtonTensor (k - 1) (symMat (D2v (Q0 x))) *ᵥ (frameOrthMat Q0 *ᵥ x.ofLp))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (x.ofLp ᵥ* (frameOrthMat Q0)ᵀ) ⬝ᵥ
              (newtonTensor (k - 1) (symMat (D2v (Q0 x))) *ᵥ (Q0 x).ofLp) := by
            rw [hQx, Matrix.dotProduct_mulVec]
        _ = (Q0 x).ofLp ⬝ᵥ (newtonTensor (k - 1) (symMat (D2v (Q0 x))) *ᵥ (Q0 x).ofLp) := by
            rw [Matrix.vecMul_transpose, hQx]
    rw [hconj_quad (EuclideanSpace.single 0 1), hconj_quad p, rotateToE0_apply_zero hq0_n]
    exact hq0_min (hQ0_sph p hp)
  have hD2vt_cont : ContinuousOn D2vt (closedBall (0 : E) 1) :=
    (conjBilinCLM Q0).continuous.comp_continuousOn
      (hD2v_cont.comp Q0.continuous.continuousOn hQ0_cl)
  have hDvt_cont : ContinuousOn Dvt (closedBall (0 : E) 1) :=
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip
      Q0.toLinearIsometry.toContinuousLinearMap).continuous.comp_continuousOn
      (hDv_cont.comp Q0.continuous.continuousOn hQ0_cl)
  have htop := PaperLib.Analysis.NonlinearPotentialPDE.ball_kHessian_bdry_normal_at_e0_min
    hk2 hkN hMg0 hMg1 hM1_nn
    hMφ1 hMφ2 hMφ3 hMφ4 hCF_nn hCF_bd
    (hv_cont.comp Q0.continuous.continuousOn hQ0_cl) hDvt_cont hD2vt_cont
    (hv_c3.comp Q0.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffOn hQ0_ball)
    hDvt_eq hD2vt_eq
    (fun x hx => by
      calc ‖Dvt x‖ ≤ ‖Dv (Q0 x)‖ * ‖Q0.toLinearIsometry.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M₁ * 1 := mul_le_mul (hDv_glob (Q0 x) (hQ0_cl x hx)) hQ0_op (norm_nonneg _) hM1_nn
        _ = M₁ := mul_one _)
    hφt_c4 hDφt_bd hD2φt_bd hD3φt_bd hD4φt_bd
    (fun x hx => conjBilin_mem_kHessianCone Q0 (hcone_cl (Q0 x) (hQ0_cl x hx)).1)
    (fun x hx => (hg_diff (Q0 x) (hQ0_ball x hx)).comp x
      Q0.toLinearIsometry.toContinuousLinearMap.differentiableAt)
    (fun x hx => by
      simp only [D2vt, kHessianRoot_conjBilin]; exact hpde (Q0 x) (hQ0_ball x hx))
    (fun x hx => hg_bd (Q0 x) (hQ0_ball x hx))
    (fun x hx => by
      have hf : _root_.fderiv ℝ (fun y => g (Q0 y)) x =
          (_root_.fderiv ℝ g (Q0 x)).comp Q0.toLinearIsometry.toContinuousLinearMap :=
        ((hg_diff (Q0 x) (hQ0_ball x hx)).hasFDerivAt.comp x
          Q0.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv
      change ‖_root_.fderiv ℝ (fun y => g (Q0 y)) x‖ ≤ M_g₁
      rw [hf]
      calc ‖(_root_.fderiv ℝ g (Q0 x)).comp Q0.toLinearIsometry.toContinuousLinearMap‖
          ≤ ‖_root_.fderiv ℝ g (Q0 x)‖ * ‖Q0.toLinearIsometry.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M_g₁ * 1 := mul_le_mul (hDg_bd (Q0 x) (hQ0_ball x hx)) hQ0_op (norm_nonneg _) hMg1
        _ = M_g₁ := mul_one _)
    (fun p hp => hbdry (Q0 p) (hQ0_sph p hp)) he0_min_t
  have hq0_fr := hM_frame q0 hq0_sph
  set Mq0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := symMat (conjBilin Q0 (D2v q0))
  have hMq0_00 : Mq0 0 0 ≤ C_top := by
    have hEq : D2vt (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) = D2v q0 q0 q0 := by
      simp only [D2vt, conjBilin_apply, Q0, rotateToE0_apply_zero hq0_n]
    have hM00 : Mq0 0 0 = D2v q0 q0 q0 := hq0_fr.2.1
    rw [hM00, ← hEq]
    exact htop
  have hMq0_sub : IsStrictKAdmPV (k - 1) (subMat0 Mq0) :=
    isStrictKAdmissibleMatrix_subMat0 hk1 hkN hq0_fr.1
  have hSk_q0_ge : c_g ^ k ≤ elemSymmMatrix k Mq0 := by
    have h1 := (hcone_cl q0 (sphere_subset_closedBall hq0_sph)).2
    rw [← kHessianRoot_conjBilin k Q0 (D2v q0), kHessianRoot_apply] at h1
    have hSk_nn : 0 ≤ elemSymmMatrix k Mq0 := (hq0_fr.1.2 k hk1 le_rfl).le
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc c_g ^ k = (c_g ^ (k : ℝ)) := (Real.rpow_natCast c_g k).symm
      _ ≤ ((elemSymmMatrix k Mq0) ^ ((1 : ℝ) / k)) ^ (k : ℝ) :=
          Real.rpow_le_rpow hcg.le h1 (Nat.cast_nonneg k)
      _ = elemSymmMatrix k Mq0 := by
          rw [← Real.rpow_mul hSk_nn, one_div_mul_cancel hk_ne, Real.rpow_one]
  have hdecomp0 := elemSymmMatrix_block_decomp hk2 hkN hq0_fr.1.1
  have hquad0_nn : 0 ≤ col0 Mq0 ⬝ᵥ (newtonTensor (k - 2) (subMat0 Mq0) *ᵥ col0 Mq0) :=
    (newtonTensor_pred_posDef hk2 hkN hMq0_sub).posSemidef.dotProduct_mulVec_nonneg _
  have heig0 : ∀ i : Fin n, |hMq0_sub.1.eigenvalues i| ≤ (n : ℝ) * M_tan := fun i =>
    abs_eigenvalues_le_of_entry_le hMq0_sub.1 hMtan_nn hq0_fr.2.2.1 i
  have hdel0 := elemSymmMatrix_le_mul_pred hk2 (by omega) hMq0_sub
    (mul_nonneg (Nat.cast_nonneg n) hMtan_nn) heig0
  have hSk1_q0_pos : 0 < elemSymmMatrix (k - 1) (subMat0 Mq0) :=
    hMq0_sub.2 (k - 1) (by omega) le_rfl
  have hSk1_q0_ge : c_star ≤ elemSymmMatrix (k - 1) (subMat0 Mq0) := by
    dsimp only [c_star]
    rw [div_le_iff₀ hD_pos]
    have hbound : elemSymmMatrix k Mq0 ≤ (C_top + (n : ℝ) ^ 2 * M_tan) *
        elemSymmMatrix (k - 1) (subMat0 Mq0) := by
      have h1 : Mq0 0 0 * elemSymmMatrix (k - 1) (subMat0 Mq0) ≤
          C_top * elemSymmMatrix (k - 1) (subMat0 Mq0) :=
        mul_le_mul_of_nonneg_right hMq0_00 hSk1_q0_pos.le
      have h2 : elemSymmMatrix k (subMat0 Mq0) ≤
          (n : ℝ) ^ 2 * M_tan * elemSymmMatrix (k - 1) (subMat0 Mq0) := by
        simpa [mul_assoc, sq] using hdel0
      linarith only [hdecomp0, hquad0_nn, h1, h2]
    have hD_le : (C_top + (n : ℝ) ^ 2 * M_tan) * elemSymmMatrix (k - 1) (subMat0 Mq0) ≤
        elemSymmMatrix (k - 1) (subMat0 Mq0) * D_den := by
      rw [mul_comm (elemSymmMatrix (k - 1) (subMat0 Mq0)) D_den]
      exact mul_le_mul_of_nonneg_right (by dsimp only [D_den]; linarith) hSk1_q0_pos.le
    exact hSk_q0_ge.trans (hbound.trans hD_le)
  have hq_fr := hM_frame q hq
  have hq_n : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  set Qq : E ≃ₗᵢ[ℝ] E := rotateToE0 q hq_n
  set Mq : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := symMat (conjBilin Qq (D2v q))
  have hSk1_q_ge : c_star ≤ elemSymmMatrix (k - 1) (subMat0 Mq) := by
    have hL : elemSymmMatrix (k - 1) (subMat0 Mq0) = τ q0 := by
      rw [show Mq0 = (frameOrthMat Q0)ᵀ * symMat (D2v q0) * frameOrthMat Q0 from
        symMat_conjBilin_eq Q0 (D2v q0)]
      exact elemSymmMatrix_subMat0_conj_orth (m := k - 1) (by omega)
        (frameOrthMat_transpose_mul Q0) (fun i => by
          simp only [frameOrthMat_apply, Q0, rotateToE0_apply_zero hq0_n])
    have hR : elemSymmMatrix (k - 1) (subMat0 Mq) = τ q := by
      rw [show Mq = (frameOrthMat Qq)ᵀ * symMat (D2v q) * frameOrthMat Qq from
        symMat_conjBilin_eq Qq (D2v q)]
      exact elemSymmMatrix_subMat0_conj_orth (m := k - 1) (by omega)
        (frameOrthMat_transpose_mul Qq) (fun i => by
          simp only [frameOrthMat_apply, Qq, rotateToE0_apply_zero hq_n])
    exact hSk1_q0_ge.trans (by rw [hL, hR]; exact hq0_min hq)
  have hMq_sub : IsStrictKAdmPV (k - 1) (subMat0 Mq) :=
    isStrictKAdmissibleMatrix_subMat0 hk1 hkN hq_fr.1
  have hdecomp := elemSymmMatrix_block_decomp hk2 hkN hq_fr.1.1
  have hSk_q_le : elemSymmMatrix k Mq ≤ M_g₀ ^ k := by
    have h1 := hF_le_cl q (sphere_subset_closedBall hq)
    rw [← kHessianRoot_conjBilin k Qq (D2v q), kHessianRoot_apply] at h1
    have hSk_nn : 0 ≤ elemSymmMatrix k Mq := (hq_fr.1.2 k hk1 le_rfl).le
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc elemSymmMatrix k Mq = ((elemSymmMatrix k Mq) ^ ((1 : ℝ) / k)) ^ (k : ℝ) := by
          rw [← Real.rpow_mul hSk_nn, one_div_mul_cancel hk_ne, Real.rpow_one]
      _ ≤ M_g₀ ^ (k : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hSk_nn _) h1 (Nat.cast_nonneg k)
      _ = M_g₀ ^ k := Real.rpow_natCast M_g₀ k
  have hSk_sub_bd := abs_elemSymmMatrix_le_of_entry_le k hMq_sub.1 hMtan_nn hq_fr.2.2.1
  have hquad_bd := dotProduct_newtonTensor_pred_le hk2 hkN hMq_sub hMtan_nn hBcol_nn
    hq_fr.2.2.1 hq_fr.2.2.2
  rw [← hq_fr.2.1]
  by_cases hneg : Mq 0 0 ≤ 0
  · exact hneg.trans hMupk_nn
  · push Not at hneg
    dsimp only [M_upk]
    rw [le_div_iff₀ hc_star_pos]
    have h1 : Mq 0 0 * c_star ≤ Mq 0 0 * elemSymmMatrix (k - 1) (subMat0 Mq) :=
      mul_le_mul_of_nonneg_left hSk1_q_ge hneg.le
    linarith only [hdecomp, hSk_q_le, h1, (abs_le.1 hSk_sub_bd).1, hquad_bd]

/-- **Boundary pure normal $C^2$ a priori estimate**: on `∂B₁(0)`, `|D2v q q q|` is bounded by a
constant depending only on `n, k, c_g, M_g₀, M_g₁, Mφ₁, Mφ₂, Mφ₃, Mφ₄`. -/
theorem exists_ball_kHessian_bdry_normal_c2_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {c_g M_g₀ M_g₁ Mφ₁ Mφ₂ Mφ₃ Mφ₄ : ℝ}
    (hcg : 0 < c_g) (hMg0 : 0 ≤ M_g₀) (hMg1 : 0 ≤ M_g₁)
    (hMφ1 : 0 ≤ Mφ₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃) (hMφ4 : 0 ≤ Mφ₄) :
    ∃ M_norm : ℝ, 0 ≤ M_norm ∧
      ∀ ⦃v φ g : E → ℝ⦄ ⦃Dv : E → E →L[ℝ] ℝ⦄ ⦃D2v : E → Bilin⦄,
        ContinuousOn v (closedBall (0 : E) 1) →
        ContinuousOn Dv (closedBall (0 : E) 1) →
        ContinuousOn D2v (closedBall (0 : E) 1) →
        ContDiffOn ℝ 3 v (ball (0 : E) 1) →
        (∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x) →
        (∀ x ∈ ball (0 : E) 1, HasFDerivAt Dv (D2v x) x) →
        ContDiff ℝ 4 φ →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁) →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ))) x‖ ≤ Mφ₄) →
        (∀ x ∈ ball (0 : E) 1, D2v x ∈ kHessianCone (n := n) k) →
        (∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x) →
        (∀ x ∈ ball (0 : E) 1, kHessianRoot k (D2v x) = g x) →
        (∀ x ∈ ball (0 : E) 1, c_g ≤ g x) →
        (∀ x ∈ ball (0 : E) 1, |g x| ≤ M_g₀) →
        (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁) →
        (∀ q ∈ sphere (0 : E) 1, v q = φ q) →
        ∀ q ∈ sphere (0 : E) 1, |D2v q q q| ≤ M_norm := by
  obtain ⟨C_F, hCF_nn, hCF_bd⟩ := exists_frameVec_bounds n
  let K₀ : ℝ := (M_g₀ + (n + 1 : ℝ) ^ 2 * Mφ₂) / 2
  let M₁ : ℝ := (n + 1 : ℝ) * ((Mφ₁ + 2 * K₀) + M_g₁ / 2)
  let M_mix : ℝ := M_g₁ + (n + 1 : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂)
  let M_tan : ℝ := Mφ₂ + 2 * K₀
  let B_col : ℝ := Mφ₂ + (n + 1 : ℝ) ^ 2 * M_mix
  let M_low : ℝ := (n : ℝ) * M_tan
  let M_up1 : ℝ := M_g₀ + (n : ℝ) * M_tan
  have hK0_nn : 0 ≤ K₀ := by
    have h1 : 0 ≤ (n + 1 : ℝ) ^ 2 * Mφ₂ := mul_nonneg (sq_nonneg _) hMφ2
    dsimp only [K₀]; linarith only [hMg0, h1]
  have hM1_nn : 0 ≤ M₁ := mul_nonneg (by positivity) (by linarith only [hMφ1, hK0_nn, hMg1])
  have hMmix_nn : 0 ≤ M_mix := by
    have h1 : 0 ≤ (n + 1 : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hMφ3, hMφ2])
    dsimp only [M_mix]; linarith only [hMg1, h1]
  have hMtan_nn : 0 ≤ M_tan := by dsimp only [M_tan]; linarith only [hMφ2, hK0_nn]
  have hBcol_nn : 0 ≤ B_col := by
    have h1 : 0 ≤ (n + 1 : ℝ) ^ 2 * M_mix := mul_nonneg (sq_nonneg _) hMmix_nn
    dsimp only [B_col]; linarith only [hMφ2, h1]
  have hMlow_nn : 0 ≤ M_low := mul_nonneg (Nat.cast_nonneg n) hMtan_nn
  rcases eq_or_lt_of_le hk1 with rfl | hk2'
  · refine ⟨max M_low M_up1, le_trans hMlow_nn (le_max_left _ _), ?_⟩
    intro v φ g Dv D2v hv_cont hDv_cont hD2v_cont hv_c3 hDv_eq hD2v_eq hφ_c4
      hDφ_bd hD2φ_bd hD3φ_bd _ hv_cone hg_diff hpde hg_low hg_bd hDg_bd hbdry q hq
    have hD2v_eq_fd : ∀ x ∈ ball (0 : E) 1, D2v x = _root_.fderiv ℝ (_root_.fderiv ℝ v) x :=
      fun x hx => by
        have hev : Dv =ᶠ[𝓝 x] _root_.fderiv ℝ v := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (hDv_eq y hy).fderiv.symm
        exact ((hD2v_eq x hx).congr_of_eventuallyEq hev.symm).fderiv.symm
    have hcone_cl : ∀ p ∈ closedBall (0 : E) 1,
        D2v p ∈ kHessianCone (n := n) 1 ∧ c_g ≤ kHessianRoot 1 (D2v p) := fun p hp =>
      mem_kHessianCone_closedBall_of_ball le_rfl hkN hcg hD2v_cont hv_cone
        (fun x hx => by rw [hpde x hx]; exact hg_low x hx) hp
    have hF_le_cl : ∀ p ∈ closedBall (0 : E) 1, kHessianRoot 1 (D2v p) ≤ M_g₀ := fun p hp => by
      have hseq : ∀ m : ℕ, (1 - (1 : ℝ) / ((m : ℝ) + 2)) • p ∈ ball (0 : E) 1 := fun m => by
        have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hlt1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hm]; linarith
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [mem_closedBall_zero_iff.1 hp, norm_nonneg p, div_pos one_pos hm]
      have hrad : Tendsto (fun m : ℕ => (1 - (1 : ℝ) / ((m : ℝ) + 2)) • p) atTop
          (𝓝[closedBall (0 : E) 1] p) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun m => ball_subset_closedBall (hseq m))
        have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul_const p
      exact le_of_tendsto ((continuous_kHessianRoot 1).tendsto _ |>.comp
        ((hD2v_cont p hp).tendsto.comp hrad))
        (Eventually.of_forall fun m => by
          dsimp only [Function.comp_apply]
          rw [hpde _ (hseq m)]; exact (abs_le.1 (hg_bd _ (hseq m))).2)
    obtain ⟨hDφ_eq, hD2φ_eq, hD2φ_cont⟩ := contDiff4_fderiv_jet hφ_c4
    have hc01 := ball_kHessian_c0_bdry_c1_bound le_rfl hkN hMg0 hMφ2 hv_cont hDv_cont
      (hv_c3.of_le (by norm_num)) hDv_eq hφ_c4.continuous.continuousOn
      (hφ_c4.continuous_fderiv (by norm_num)).continuousOn
      (hφ_c4.of_le (by norm_num)).contDiffOn (fun x _ => hDφ_eq x)
      (fun x hx => hD2φ_bd x (ball_subset_closedBall hx))
      (fun x hx => hD2v_eq_fd x hx ▸ hv_cone x hx)
      (fun x hx => by rw [← hD2v_eq_fd x hx]; exact hpde x hx) hg_bd hbdry
    have hmix : ∀ (i j : Fin (n + 1)) (p : E), p ∈ sphere (0 : E) 1 →
        |(D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) p (rotGen i j p)| ≤ M_mix :=
      fun i j p hp =>
        ball_kHessian_bdry_mixed_c2_bound le_rfl hkN hMg1 hMφ2 hMφ3 hv_cont hDv_cont hD2v_cont
          hv_c3 hDv_eq hD2v_eq hφ_c4.continuous.continuousOn
          (hφ_c4.continuous_fderiv (by norm_num)).continuousOn hD2φ_cont
          (hφ_c4.of_le (by norm_num)).contDiffOn (fun x _ => hDφ_eq x) (fun x _ => hD2φ_eq x)
          (fun x hx => hD2φ_bd x (ball_subset_closedBall hx))
          (fun x hx => hD3φ_bd x (ball_subset_closedBall hx))
          (fun x hx => hD2v_eq_fd x hx ▸ hv_cone x hx) hg_diff
          (fun x hx => by rw [← hD2v_eq_fd x hx]; exact hpde x hx) hDg_bd hbdry i j hp
    have hq_fr := ball_kHessian_bdry_frame_bounds hK0_nn hv_cont hDv_cont hD2v_cont
      hDv_eq hD2v_eq hφ_c4 hD2φ_bd (fun p hp => (hcone_cl p hp).1) hc01.2 hmix hbdry hq
    have hq_n : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    set Qq : E ≃ₗᵢ[ℝ] E := rotateToE0 q hq_n
    set Mq : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := symMat (conjBilin Qq (D2v q))
    have hS1_eq : elemSymmMatrix 1 Mq = Mq 0 0 + ∑ α : Fin n, subMat0 Mq α α := by
      rw [elemSymmMatrix_one (Nat.succ_pos n), Matrix.trace, Fin.sum_univ_succ]; rfl
    have hS1_pos : 0 < elemSymmMatrix 1 Mq := hq_fr.1.2 1 le_rfl le_rfl
    have hsum_tan_le : |∑ α : Fin n, subMat0 Mq α α| ≤ (n : ℝ) * M_tan := by
      calc |∑ α : Fin n, subMat0 Mq α α| ≤ ∑ α : Fin n, |subMat0 Mq α α| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α : Fin n, M_tan := Finset.sum_le_sum fun α _ => hq_fr.2.2.1 α α
        _ = (n : ℝ) * M_tan := by simp [Finset.sum_const, nsmul_eq_mul]
    have hS1_le : elemSymmMatrix 1 Mq ≤ M_g₀ := by
      have h1 := hF_le_cl q (sphere_subset_closedBall hq)
      rw [← kHessianRoot_conjBilin 1 Qq (D2v q), kHessianRoot_apply] at h1
      change (elemSymmMatrix 1 Mq) ^ ((1 : ℝ) / (1 : ℕ)) ≤ M_g₀ at h1
      simpa only [Nat.cast_one, div_one, Real.rpow_one] using h1
    have hlow : -M_low ≤ D2v q q q := by
      rw [← hq_fr.2.1]; dsimp only [M_low]
      linarith only [hS1_eq, hS1_pos, (abs_le.1 hsum_tan_le).2]
    have hup : D2v q q q ≤ M_up1 := by
      rw [← hq_fr.2.1]; dsimp only [M_up1]
      linarith only [hS1_eq, hS1_le, (abs_le.1 hsum_tan_le).1]
    exact abs_le.2 ⟨by linarith only [hlow, le_max_left M_low M_up1],
      hup.trans (le_max_right _ _)⟩
  · have hk2 : 2 ≤ k := hk2'
    obtain ⟨M_upk, _, hupk⟩ := ball_kHessian_bdry_normal_ge_two (n := n) hk2 hkN hcg hMg0 hMg1
      hM1_nn hMφ1 hMφ2 hMφ3 hMφ4 hMtan_nn hBcol_nn hCF_nn hCF_bd
    refine ⟨max M_low M_upk, le_trans hMlow_nn (le_max_left _ _), ?_⟩
    intro v φ g Dv D2v hv_cont hDv_cont hD2v_cont hv_c3 hDv_eq hD2v_eq hφ_c4
      hDφ_bd hD2φ_bd hD3φ_bd hD4φ_bd hv_cone hg_diff hpde hg_low hg_bd hDg_bd hbdry q hq
    have hD2v_eq_fd : ∀ x ∈ ball (0 : E) 1, D2v x = _root_.fderiv ℝ (_root_.fderiv ℝ v) x :=
      fun x hx => by
        have hev : Dv =ᶠ[𝓝 x] _root_.fderiv ℝ v := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (hDv_eq y hy).fderiv.symm
        exact ((hD2v_eq x hx).congr_of_eventuallyEq hev.symm).fderiv.symm
    have hcone_cl : ∀ p ∈ closedBall (0 : E) 1,
        D2v p ∈ kHessianCone (n := n) k ∧ c_g ≤ kHessianRoot k (D2v p) := fun p hp =>
      mem_kHessianCone_closedBall_of_ball hk1 hkN hcg hD2v_cont hv_cone
        (fun x hx => by rw [hpde x hx]; exact hg_low x hx) hp
    have hF_le_cl : ∀ p ∈ closedBall (0 : E) 1, kHessianRoot k (D2v p) ≤ M_g₀ := fun p hp => by
      have hseq : ∀ m : ℕ, (1 - (1 : ℝ) / ((m : ℝ) + 2)) • p ∈ ball (0 : E) 1 := fun m => by
        have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hlt1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hm]; linarith
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [mem_closedBall_zero_iff.1 hp, norm_nonneg p, div_pos one_pos hm]
      have hrad : Tendsto (fun m : ℕ => (1 - (1 : ℝ) / ((m : ℝ) + 2)) • p) atTop
          (𝓝[closedBall (0 : E) 1] p) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun m => ball_subset_closedBall (hseq m))
        have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul_const p
      exact le_of_tendsto ((continuous_kHessianRoot k).tendsto _ |>.comp
        ((hD2v_cont p hp).tendsto.comp hrad))
        (Eventually.of_forall fun m => by
          dsimp only [Function.comp_apply]
          rw [hpde _ (hseq m)]; exact (abs_le.1 (hg_bd _ (hseq m))).2)
    obtain ⟨hDφ_eq, hD2φ_eq, hD2φ_cont⟩ := contDiff4_fderiv_jet hφ_c4
    have hc01 := ball_kHessian_c0_bdry_c1_bound hk1 hkN hMg0 hMφ2 hv_cont hDv_cont
      (hv_c3.of_le (by norm_num)) hDv_eq hφ_c4.continuous.continuousOn
      (hφ_c4.continuous_fderiv (by norm_num)).continuousOn
      (hφ_c4.of_le (by norm_num)).contDiffOn (fun x _ => hDφ_eq x)
      (fun x hx => hD2φ_bd x (ball_subset_closedBall hx))
      (fun x hx => hD2v_eq_fd x hx ▸ hv_cone x hx)
      (fun x hx => by rw [← hD2v_eq_fd x hx]; exact hpde x hx) hg_bd hbdry
    have hDv_bdry : ∀ p ∈ sphere (0 : E) 1, ‖Dv p‖ ≤ Mφ₁ + 2 * K₀ := fun p hp => by
      calc ‖Dv p‖ = ‖(Dv p - _root_.fderiv ℝ φ p) + _root_.fderiv ℝ φ p‖ := by simp
        _ ≤ ‖Dv p - _root_.fderiv ℝ φ p‖ + ‖_root_.fderiv ℝ φ p‖ := norm_add_le _ _
        _ ≤ 2 * K₀ + Mφ₁ := add_le_add (hc01.2 p hp) (hDφ_bd p (sphere_subset_closedBall hp))
        _ = Mφ₁ + 2 * K₀ := by ring
    have hDv_glob : ∀ x ∈ closedBall (0 : E) 1, ‖Dv x‖ ≤ M₁ :=
      ball_kHessian_global_c1_bound hk1 hkN (by linarith only [hMφ1, hK0_nn]) hMg1 hDv_cont hv_c3
        hDv_eq (fun x hx => hD2v_eq_fd x hx ▸ hv_cone x hx) hg_diff
        (fun x hx => by rw [← hD2v_eq_fd x hx]; exact hpde x hx) hDg_bd hDv_bdry
    have hmix : ∀ (i j : Fin (n + 1)) (p : E), p ∈ sphere (0 : E) 1 →
        |(D2v p - _root_.fderiv ℝ (_root_.fderiv ℝ φ) p) p (rotGen i j p)| ≤ M_mix :=
      fun i j p hp =>
        ball_kHessian_bdry_mixed_c2_bound hk1 hkN hMg1 hMφ2 hMφ3 hv_cont hDv_cont hD2v_cont
          hv_c3 hDv_eq hD2v_eq hφ_c4.continuous.continuousOn
          (hφ_c4.continuous_fderiv (by norm_num)).continuousOn hD2φ_cont
          (hφ_c4.of_le (by norm_num)).contDiffOn (fun x _ => hDφ_eq x) (fun x _ => hD2φ_eq x)
          (fun x hx => hD2φ_bd x (ball_subset_closedBall hx))
          (fun x hx => hD3φ_bd x (ball_subset_closedBall hx))
          (fun x hx => hD2v_eq_fd x hx ▸ hv_cone x hx) hg_diff
          (fun x hx => by rw [← hD2v_eq_fd x hx]; exact hpde x hx) hDg_bd hbdry i j hp
    have hM_frame : ∀ (p : E) (hp : p ∈ sphere (0 : E) 1),
        let hp_n : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
        let Q : E ≃ₗᵢ[ℝ] E := rotateToE0 p hp_n
        let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := symMat (conjBilin Q (D2v p))
        IsStrictKAdmPV k M ∧ M 0 0 = D2v p p p ∧
        (∀ α β : Fin n, |subMat0 M α β| ≤ M_tan) ∧
        (∀ β : Fin n, |col0 M β| ≤ B_col) := fun p hp =>
      ball_kHessian_bdry_frame_bounds hK0_nn hv_cont hDv_cont hD2v_cont
        hDv_eq hD2v_eq hφ_c4 hD2φ_bd (fun x hx => (hcone_cl x hx).1) hc01.2 hmix hbdry hp
    have hq_fr := hM_frame q hq
    have hq_n : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    set Qq : E ≃ₗᵢ[ℝ] E := rotateToE0 q hq_n
    set Mq : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := symMat (conjBilin Qq (D2v q))
    have hS1_eq : elemSymmMatrix 1 Mq = Mq 0 0 + ∑ α : Fin n, subMat0 Mq α α := by
      rw [elemSymmMatrix_one (Nat.succ_pos n), Matrix.trace, Fin.sum_univ_succ]; rfl
    have hS1_pos : 0 < elemSymmMatrix 1 Mq := hq_fr.1.2 1 le_rfl hk1
    have hsum_tan_le : |∑ α : Fin n, subMat0 Mq α α| ≤ (n : ℝ) * M_tan := by
      calc |∑ α : Fin n, subMat0 Mq α α| ≤ ∑ α : Fin n, |subMat0 Mq α α| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α : Fin n, M_tan := Finset.sum_le_sum fun α _ => hq_fr.2.2.1 α α
        _ = (n : ℝ) * M_tan := by simp [Finset.sum_const, nsmul_eq_mul]
    have hlow : -M_low ≤ D2v q q q := by
      rw [← hq_fr.2.1]; dsimp only [M_low]
      linarith only [hS1_eq, hS1_pos, (abs_le.1 hsum_tan_le).2]
    have hup : D2v q q q ≤ M_upk := hupk hv_cont hDv_cont hD2v_cont hv_c3 hDv_eq hD2v_eq
      hDv_glob hφ_c4 hDφ_bd hD2φ_bd hD3φ_bd hD4φ_bd hcone_cl hF_le_cl hg_diff hpde hg_bd hDg_bd
      hbdry hM_frame q hq
    exact abs_le.2 ⟨by linarith only [hlow, le_max_left M_low M_upk],
      hup.trans (le_max_right _ _)⟩

/-! ### Global $C^2$ A Priori Estimate on the Unit Ball -/

private lemma ball_kHessian_interior_dir_c2_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {M_g₂ M_bdry2 : ℝ} (hMg2 : 0 ≤ M_g₂)
    {v g : E → ℝ} {D2v : E → Bilin}
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hv_c4 : ContDiffOn ℝ 4 v (ball (0 : E) 1))
    (hD2v_eq_fd : ∀ x ∈ ball (0 : E) 1, D2v x = _root_.fderiv ℝ (_root_.fderiv ℝ v) x)
    (hv_cone : ∀ x ∈ ball (0 : E) 1, D2v x ∈ kHessianCone (n := n) k)
    (hg_c2 : ContDiffOn ℝ 2 g (ball (0 : E) 1))
    (hpde : ∀ x ∈ ball (0 : E) 1, kHessianRoot k (D2v x) = g x)
    (hD2g_bd : ∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ M_g₂)
    (hD2v_bdry : ∀ q ∈ sphere (0 : E) 1, ‖D2v q‖ ≤ M_bdry2)
    {γ : E} (hγ : ‖γ‖ = 1) {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    D2v x γ γ ≤ M_bdry2 + M_g₂ / 2 := by
  set a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun y => gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) y)
  have ha_psd : ∀ y ∈ ball (0 : E) 1, (a y).PosSemidef := fun y hy =>
    (gradMat_kHessianRoot_posDef hk1 hkN (hD2v_eq_fd y hy ▸ hv_cone y hy)).posSemidef
  have ha_tr1 : ∀ y ∈ ball (0 : E) 1, 1 ≤ (a y).trace := fun y hy =>
    trace_gradMat_kHessianRoot_ge_one hk1 hkN (hD2v_eq_fd y hy ▸ hv_cone y hy)
  let w : E → ℝ := fun y => D2v y γ γ + (M_g₂ / 2) * (‖y‖ ^ 2 - 1)
  have hcl : closure (ball (0 : E) 1) = closedBall (0 : E) 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
  have hw_le : ∀ y ∈ closure (ball (0 : E) 1), w y ≤ M_bdry2 := by
    refine le_of_sum_mul_fderiv_fderiv_nonneg_on_open isOpen_ball
      (by rw [hcl]; exact isCompact_closedBall 0 1) (a := a) (f := w) (m := M_bdry2)
      ha_psd (fun y hy => lt_of_lt_of_le zero_lt_one (ha_tr1 y hy)) ?_ ?_ ?_ ?_
    · rw [hcl]
      have h1 : ContinuousOn (fun y => D2v y γ γ) (closedBall (0 : E) 1) :=
        ((ContinuousLinearMap.apply ℝ ℝ γ).continuous.comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) γ).continuous).comp_continuousOn hD2v_cont
      exact h1.add (continuousOn_const.mul
        ((continuous_id.norm.pow 2).continuousOn.sub continuousOn_const))
    · intro y hy
      have hev : (fun z => D2v z γ γ) =ᶠ[𝓝 y]
          fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z γ γ := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz using by rw [hD2v_eq_fd z hz]
      have h1 : ContDiffAt ℝ 2 (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z γ γ) y :=
        ((((hv_c4.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right (m := 3)
          (by norm_num)).fderiv_right (m := 2) (by norm_num)).clm_apply
          contDiffAt_const).clm_apply contDiffAt_const
      have hbar : ContDiffAt ℝ 2 (fun z : E => ‖z‖ ^ 2 - 1) y :=
        ((contDiff_norm_sq ℝ).of_le (by norm_cast)).contDiffAt.sub contDiffAt_const
      exact (h1.congr_of_eventuallyEq hev).add (contDiffAt_const.mul hbar)
    · intro y hy
      have hev : (fun z => D2v z γ γ) =ᶠ[𝓝 y]
          fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z γ γ := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz using by rw [hD2v_eq_fd z hz]
      have h1 : ContDiffAt ℝ 2 (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z γ γ) y :=
        ((((hv_c4.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right (m := 3)
          (by norm_num)).fderiv_right (m := 2) (by norm_num)).clm_apply
          contDiffAt_const).clm_apply contDiffAt_const
      have hq_c2 : ContDiff ℝ 2 (fun t : E => ‖t - 0‖ ^ 2) :=
        ((contDiff_norm_sq ℝ).of_le (by norm_cast)).comp (contDiff_id.sub contDiff_const)
      have hbar0 : ContDiffAt ℝ 2 (fun z : E => ‖z - 0‖ ^ 2 - 1) y :=
        hq_c2.contDiffAt.sub contDiffAt_const
      have hD2w : ∀ i j : Fin (n + 1),
          _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) =
          _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z γ γ))
            y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          (M_g₂ / 2) * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z : E => ‖z - 0‖ ^ 2)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j => by
        have hev_w : w =ᶠ[𝓝 y] fun z =>
            _root_.fderiv ℝ (_root_.fderiv ℝ v) z γ γ + (M_g₂ / 2) * (‖z - 0‖ ^ 2 - 1) := by
          filter_upwards [hev] with z hz; simp [w, hz]
        rw [hev_w.fderiv.fderiv_eq]
        have hev1 : _root_.fderiv ℝ
            (fun t => _root_.fderiv ℝ (_root_.fderiv ℝ v) t γ γ +
              (M_g₂ / 2) * (‖t - 0‖ ^ 2 - 1)) =ᶠ[𝓝 y]
            fun z => _root_.fderiv ℝ (fun t => _root_.fderiv ℝ (_root_.fderiv ℝ v) t γ γ) z +
              (M_g₂ / 2) • _root_.fderiv ℝ (fun t : E => ‖t - 0‖ ^ 2) z := by
          filter_upwards [h1.eventually (by norm_num), hbar0.eventually (by norm_num)] with
            z hz1 _
          have hq : HasFDerivAt (fun t : E => ‖t - 0‖ ^ 2 - 1)
              (_root_.fderiv ℝ (fun t : E => ‖t - 0‖ ^ 2) z) z := by
            have hd := (hq_c2.differentiable (by norm_num) z).hasFDerivAt
            simpa using hd.sub_const (1 : ℝ)
          exact ((hz1.differentiableAt (by norm_num)).hasFDerivAt.add
            (hq.const_mul (M_g₂ / 2))).fderiv
        rw [hev1.fderiv_eq]
        have hd2 : HasFDerivAt
            (fun z => _root_.fderiv ℝ (fun t => _root_.fderiv ℝ (_root_.fderiv ℝ v) t γ γ) z +
              (M_g₂ / 2) • _root_.fderiv ℝ (fun t : E => ‖t - 0‖ ^ 2) z)
            (_root_.fderiv ℝ (_root_.fderiv ℝ
                (fun t => _root_.fderiv ℝ (_root_.fderiv ℝ v) t γ γ)) y +
              (M_g₂ / 2) • _root_.fderiv ℝ (_root_.fderiv ℝ (fun t : E => ‖t - 0‖ ^ 2)) y) y :=
          ((h1.fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero).hasFDerivAt.add
            (((hq_c2.fderiv_right (m := 1) (by norm_num)).differentiable
              one_ne_zero y).hasFDerivAt.const_smul (M_g₂ / 2))
        rw [hd2.fderiv]; simp [smul_eq_mul]
      have hconc := sum_mul_fderiv_fderiv_dirSecondDeriv_ge isOpen_ball
        (isOpen_kHessianCone k)
        ((contDiffOn_kHessianRoot hk1).differentiableOn (by norm_num))
        (concaveOn_kHessianRoot hk1 hkN) hv_c4 hg_c2
        (fun z hz => hD2v_eq_fd z hz ▸ hv_cone z hz)
        (fun z hz => by rw [← hD2v_eq_fd z hz]; exact hpde z hz) γ hy
      have hD2g_ge : -M_g₂ ≤ _root_.fderiv ℝ (_root_.fderiv ℝ g) y γ γ := by
        have habs : |_root_.fderiv ℝ (_root_.fderiv ℝ g) y γ γ| ≤ M_g₂ := by
          rw [← Real.norm_eq_abs]
          calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) y γ γ‖
              ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) y γ‖ * ‖γ‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ g) y‖ * ‖γ‖) * ‖γ‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_g₂ := by simpa [hγ] using hD2g_bd y hy
        exact (abs_le.1 habs).1
      have hquad := sum_mul_fderiv_fderiv_norm_sq_sub (a y) 0 y
      have hsum_w : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a y i j * _root_.fderiv ℝ (_root_.fderiv ℝ w) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a y i j * _root_.fderiv ℝ (_root_.fderiv ℝ
              (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z γ γ)) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          M_g₂ * (a y).trace := by
        simp_rw [hD2w, mul_add, Finset.sum_add_distrib]
        congr 1
        calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              a y i j * ((M_g₂ / 2) * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z : E => ‖z - 0‖ ^ 2))
                y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
            = (M_g₂ / 2) * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                a y i j * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z : E => ‖z - 0‖ ^ 2)) y
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = (M_g₂ / 2) * (2 * (a y).trace) := by rw [hquad]
          _ = M_g₂ * (a y).trace := by ring
      rw [hsum_w]
      have hMtr : M_g₂ ≤ M_g₂ * (a y).trace := le_mul_of_one_le_right hMg2 (ha_tr1 y hy)
      linarith only [hconc, hD2g_ge, hMtr]
    · intro q hq
      rw [hfr] at hq
      have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
      simp only [w, hqn, one_pow, sub_self, mul_zero, add_zero]
      have habs : |D2v q γ γ| ≤ M_bdry2 := by
        rw [← Real.norm_eq_abs]
        calc ‖D2v q γ γ‖ ≤ ‖D2v q γ‖ * ‖γ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖D2v q‖ * ‖γ‖) * ‖γ‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_bdry2 := by simpa [hγ] using hD2v_bdry q hq
      exact (abs_le.1 habs).2
  have hwx := hw_le x (by rwa [hcl])
  have h1 : 0 ≤ (M_g₂ / 2) * ‖x‖ ^ 2 := mul_nonneg (by linarith only [hMg2]) (sq_nonneg _)
  simp only [w] at hwx
  linarith only [hwx, h1]

private lemma ball_kHessian_bdry_full_c2_bound {K₀ M_mix M_norm Mφ₂ : ℝ}
    (hK0_nn : 0 ≤ K₀) (hMmix_nn : 0 ≤ M_mix) (hMnorm_nn : 0 ≤ M_norm) (hMφ2 : 0 ≤ Mφ₂)
    {v φ : E → ℝ} {Dv : E → E →L[ℝ] ℝ} {D2v : E → Bilin}
    (hv_cont : ContinuousOn v (closedBall (0 : E) 1))
    (hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1))
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hDv_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x)
    (hD2v_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dv (D2v x) x)
    (hφ_c4 : ContDiff ℝ 4 φ)
    (hD2φ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hDv_diff_bd : ∀ q ∈ sphere (0 : E) 1, ‖Dv q - _root_.fderiv ℝ φ q‖ ≤ 2 * K₀)
    (hmix : ∀ (i j : Fin (n + 1)) (q : E), q ∈ sphere (0 : E) 1 →
      |(D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)| ≤ M_mix)
    (hnorm_q : ∀ q ∈ sphere (0 : E) 1, |D2v q q q| ≤ M_norm)
    (hbdry : ∀ q ∈ sphere (0 : E) 1, v q = φ q)
    {q : E} (hq : q ∈ sphere (0 : E) 1) :
    ‖D2v q‖ ≤ Mφ₂ + 4 * K₀ + 2 * (n + 1 : ℝ) ^ 2 * M_mix + (M_norm + Mφ₂) := by
  obtain ⟨hDφ_eq, hD2φ_eq, hD2φ_cont⟩ := contDiff4_fderiv_jet hφ_c4
  have hdiff_nn : 0 ≤ 4 * K₀ + 2 * (n + 1 : ℝ) ^ 2 * M_mix + (M_norm + Mφ₂) := by
    have h1 : 0 ≤ 2 * (n + 1 : ℝ) ^ 2 * M_mix :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hMmix_nn
    linarith only [hK0_nn, h1, hMnorm_nn, hMφ2]
  have hq_n : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hdiff_le : ‖D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q‖ ≤
      4 * K₀ + 2 * (n + 1 : ℝ) ^ 2 * M_mix + (M_norm + Mφ₂) := by
    refine ContinuousLinearMap.opNorm_le_bound _ hdiff_nn fun a => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hdiff_nn (norm_nonneg a)) fun b => ?_
    rw [Real.norm_eq_abs]
    have hdec := ball_jet_secondFDeriv_decomp (h := v - φ) (Dh := Dv - _root_.fderiv ℝ φ)
      (D2h := D2v - _root_.fderiv ℝ (_root_.fderiv ℝ φ))
      (hv_cont.sub hφ_c4.continuous.continuousOn)
      (hDv_cont.sub (hφ_c4.continuous_fderiv (by norm_num)).continuousOn)
      (hD2v_cont.sub hD2φ_cont)
      (fun x hx => (hDv_eq x hx).sub (hDφ_eq x))
      (fun x hx => (hD2v_eq x hx).sub (hD2φ_eq x))
      (fun p hp => by simp [hbdry p hp]) hq a b
    simp only [Pi.sub_apply] at hdec
    rw [hdec]
    have haq : |⟪a, q⟫| ≤ ‖a‖ := by simpa [hq_n, mul_one] using abs_real_inner_le_norm a q
    have hbq : |⟪b, q⟫| ≤ ‖b‖ := by simpa [hq_n, mul_one] using abs_real_inner_le_norm b q
    have hab : |⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫| ≤ 2 * ‖a‖ * ‖b‖ := by
      calc |⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫| ≤ |⟪a, b⟫| + |⟪a, q⟫ * ⟪b, q⟫| := abs_sub _ _
        _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by
            rw [abs_mul]
            exact add_le_add (abs_real_inner_le_norm a b)
              (mul_le_mul haq hbq (abs_nonneg _) (norm_nonneg a))
        _ = 2 * ‖a‖ * ‖b‖ := by ring
    have hDvq : |(Dv q - _root_.fderiv ℝ φ q) q| ≤ 2 * K₀ := by
      rw [← Real.norm_eq_abs]
      calc ‖(Dv q - _root_.fderiv ℝ φ q) q‖ ≤ ‖Dv q - _root_.fderiv ℝ φ q‖ * ‖q‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * K₀ := by simpa [hq_n] using hDv_diff_bd q hq
    have hsum_bd : ∀ w : E, |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * w i) *
        (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)| ≤
        (n + 1 : ℝ) ^ 2 * M_mix * ‖w‖ := fun w => by
      calc |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * w i) *
              (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)|
          ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |(q j * w i) *
              (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), M_mix * ‖w‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have hqj : |q j| ≤ 1 := by simpa [Real.norm_eq_abs, hq_n] using PiLp.norm_apply_le q j
            have hwi : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
            calc |q j| * |w i| *
                  |(D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)|
                ≤ (1 * ‖w‖) * M_mix :=
                  mul_le_mul (mul_le_mul hqj hwi (abs_nonneg _) zero_le_one)
                    (hmix i j q hq) (abs_nonneg _) (mul_nonneg zero_le_one (norm_nonneg w))
              _ = M_mix * ‖w‖ := by ring
        _ = (n + 1 : ℝ) ^ 2 * M_mix * ‖w‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hqq : |(D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q q| ≤ M_norm + Mφ₂ := by
      simp only [sub_apply]
      have hφq : |_root_.fderiv ℝ (_root_.fderiv ℝ φ) q q q| ≤ Mφ₂ := by
        rw [← Real.norm_eq_abs]
        calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) q q q‖
            ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) q q‖ * ‖q‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) q‖ * ‖q‖) * ‖q‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mφ₂ := by simpa [hq_n] using hD2φ_bd q (sphere_subset_closedBall hq)
      exact (abs_sub _ _).trans (add_le_add (hnorm_q q hq) hφq)
    have ht1 : |(Dv q - _root_.fderiv ℝ φ q) q * (⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫)| ≤
        4 * K₀ * ‖a‖ * ‖b‖ := by
      rw [abs_mul]
      calc |(Dv q - _root_.fderiv ℝ φ q) q| * |⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫|
          ≤ (2 * K₀) * (2 * ‖a‖ * ‖b‖) :=
            mul_le_mul hDvq hab (abs_nonneg _) (by linarith only [hK0_nn])
        _ = 4 * K₀ * ‖a‖ * ‖b‖ := by ring
    have ht2 : |⟪a, q⟫ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * b i) *
        (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)| ≤
        (n + 1 : ℝ) ^ 2 * M_mix * ‖a‖ * ‖b‖ := by
      rw [abs_mul]
      calc |⟪a, q⟫| * |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * b i) *
            (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)|
          ≤ ‖a‖ * ((n + 1 : ℝ) ^ 2 * M_mix * ‖b‖) :=
            mul_le_mul haq (hsum_bd b) (abs_nonneg _) (norm_nonneg a)
        _ = (n + 1 : ℝ) ^ 2 * M_mix * ‖a‖ * ‖b‖ := by ring
    have ht3 : |⟪b, q⟫ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * a i) *
        (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)| ≤
        (n + 1 : ℝ) ^ 2 * M_mix * ‖a‖ * ‖b‖ := by
      rw [abs_mul]
      calc |⟪b, q⟫| * |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * a i) *
            (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)|
          ≤ ‖b‖ * ((n + 1 : ℝ) ^ 2 * M_mix * ‖a‖) :=
            mul_le_mul hbq (hsum_bd a) (abs_nonneg _) (norm_nonneg b)
        _ = (n + 1 : ℝ) ^ 2 * M_mix * ‖a‖ * ‖b‖ := by ring
    have ht4 : |(⟪a, q⟫ * ⟪b, q⟫) * (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q q| ≤
        (M_norm + Mφ₂) * ‖a‖ * ‖b‖ := by
      rw [abs_mul, abs_mul]
      calc |⟪a, q⟫| * |⟪b, q⟫| * |(D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q q|
          ≤ (‖a‖ * ‖b‖) * (M_norm + Mφ₂) :=
            mul_le_mul (mul_le_mul haq hbq (abs_nonneg _) (norm_nonneg a)) hqq (abs_nonneg _)
              (mul_nonneg (norm_nonneg a) (norm_nonneg b))
        _ = (M_norm + Mφ₂) * ‖a‖ * ‖b‖ := by ring
    have htri1 := abs_add_le
      ((Dv q - _root_.fderiv ℝ φ q) q * (⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫) +
        ⟪a, q⟫ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * b i) *
          (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q) +
        ⟪b, q⟫ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * a i) *
          (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q))
      ((⟪a, q⟫ * ⟪b, q⟫) * (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q q)
    have htri2 := abs_add_le
      ((Dv q - _root_.fderiv ℝ φ q) q * (⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫) +
        ⟪a, q⟫ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * b i) *
          (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q))
      (⟪b, q⟫ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * a i) *
        (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q))
    have htri3 := abs_add_le
      ((Dv q - _root_.fderiv ℝ φ q) q * (⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫))
      (⟪a, q⟫ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * b i) *
        (D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q))
    linarith only [ht1, ht2, ht3, ht4, htri1, htri2, htri3]
  calc ‖D2v q‖ = ‖(D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) +
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) q‖ := by simp
    _ ≤ ‖D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q‖ +
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) q‖ := norm_add_le _ _
    _ ≤ (4 * K₀ + 2 * (n + 1 : ℝ) ^ 2 * M_mix + (M_norm + Mφ₂)) + Mφ₂ :=
        add_le_add hdiff_le (hD2φ_bd q (sphere_subset_closedBall hq))
    _ = Mφ₂ + 4 * K₀ + 2 * (n + 1 : ℝ) ^ 2 * M_mix + (M_norm + Mφ₂) := by ring

/-- **Global $C^2(\overline{B_1})$ a priori estimate** for classical $k$-Hessian solutions
`kHessianRoot k (D2v x) = g x` on `B₁(0)` with smooth boundary data `v = φ` on `∂B₁(0)`. -/
theorem exists_ball_kHessian_apriori_c2 {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {c_g M_g₀ M_g₁ M_g₂ Mφ₀ Mφ₁ Mφ₂ Mφ₃ Mφ₄ : ℝ}
    (hcg : 0 < c_g) (hMg0 : 0 ≤ M_g₀) (hMg1 : 0 ≤ M_g₁) (hMg2 : 0 ≤ M_g₂)
    (hMφ0 : 0 ≤ Mφ₀) (hMφ1 : 0 ≤ Mφ₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃) (hMφ4 : 0 ≤ Mφ₄) :
    ∃ (M₀ M₁ M₂ : ℝ), 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ ⦃v φ g : E → ℝ⦄ ⦃Dv : E → E →L[ℝ] ℝ⦄ ⦃D2v : E → Bilin⦄,
        ContinuousOn v (closedBall (0 : E) 1) →
        ContinuousOn Dv (closedBall (0 : E) 1) →
        ContinuousOn D2v (closedBall (0 : E) 1) →
        ContDiffOn ℝ 4 v (ball (0 : E) 1) →
        (∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x) →
        (∀ x ∈ ball (0 : E) 1, HasFDerivAt Dv (D2v x) x) →
        ContDiff ℝ 4 φ →
        (∀ x ∈ closedBall (0 : E) 1, |φ x| ≤ Mφ₀) →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁) →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ))) x‖ ≤ Mφ₄) →
        (∀ x ∈ ball (0 : E) 1, D2v x ∈ kHessianCone (n := n) k) →
        ContDiffOn ℝ 2 g (ball (0 : E) 1) →
        (∀ x ∈ ball (0 : E) 1, kHessianRoot k (D2v x) = g x) →
        (∀ x ∈ ball (0 : E) 1, c_g ≤ g x) →
        (∀ x ∈ ball (0 : E) 1, |g x| ≤ M_g₀) →
        (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁) →
        (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ M_g₂) →
        (∀ q ∈ sphere (0 : E) 1, v q = φ q) →
        (∀ x ∈ closedBall (0 : E) 1, |v x| ≤ M₀) ∧
        (∀ x ∈ closedBall (0 : E) 1, ‖Dv x‖ ≤ M₁) ∧
        (∀ x ∈ closedBall (0 : E) 1, ‖D2v x‖ ≤ M₂) ∧
        (∀ x ∈ closedBall (0 : E) 1, D2v x ∈ kHessianCone (n := n) k) ∧
        (∀ x ∈ closedBall (0 : E) 1, c_g ≤ kHessianRoot k (D2v x)) := by
  obtain ⟨M_norm, hMnorm_nn, hnorm_bd⟩ := exists_ball_kHessian_bdry_normal_c2_bound (n := n)
    hk1 hkN hcg hMg0 hMg1 hMφ1 hMφ2 hMφ3 hMφ4
  let K₀ : ℝ := (M_g₀ + (n + 1 : ℝ) ^ 2 * Mφ₂) / 2
  let M₀ : ℝ := Mφ₀ + K₀
  let M₁ : ℝ := (n + 1 : ℝ) * ((Mφ₁ + 2 * K₀) + M_g₁ / 2)
  let M_mix : ℝ := M_g₁ + (n + 1 : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂)
  let M_bdry2 : ℝ := Mφ₂ + 4 * K₀ + 2 * (n + 1 : ℝ) ^ 2 * M_mix + (M_norm + Mφ₂)
  let M_up : ℝ := M_bdry2 + M_g₂ / 2
  let M₂ : ℝ := (n + 1 : ℝ) * M_up
  have hK0_nn : 0 ≤ K₀ := by
    have h1 : 0 ≤ (n + 1 : ℝ) ^ 2 * Mφ₂ := mul_nonneg (sq_nonneg _) hMφ2
    dsimp only [K₀]; linarith only [hMg0, h1]
  have hM0_nn : 0 ≤ M₀ := add_nonneg hMφ0 hK0_nn
  have hM1_nn : 0 ≤ M₁ := mul_nonneg (by positivity) (by linarith only [hMφ1, hK0_nn, hMg1])
  have hMmix_nn : 0 ≤ M_mix := by
    have h1 : 0 ≤ (n + 1 : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hMφ3, hMφ2])
    dsimp only [M_mix]; linarith only [hMg1, h1]
  have hMbdry2_nn : 0 ≤ M_bdry2 := by
    have h1 : 0 ≤ 2 * (n + 1 : ℝ) ^ 2 * M_mix :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hMmix_nn
    dsimp only [M_bdry2]; linarith only [hK0_nn, h1, hMnorm_nn, hMφ2]
  have hMup_nn : 0 ≤ M_up := by dsimp only [M_up]; linarith only [hMbdry2_nn, hMg2]
  have hM2_nn : 0 ≤ M₂ := mul_nonneg (by positivity) hMup_nn
  refine ⟨M₀, M₁, M₂, hM0_nn, hM1_nn, hM2_nn, ?_⟩
  intro v φ g Dv D2v hv_cont hDv_cont hD2v_cont hv_c4 hDv_eq hD2v_eq hφ_c4
    hφ_bd hDφ_bd hD2φ_bd hD3φ_bd hD4φ_bd hv_cone hg_c2 hpde hg_low hg_bd hDg_bd hD2g_bd hbdry
  have hv_c3 : ContDiffOn ℝ 3 v (ball (0 : E) 1) := hv_c4.of_le (by norm_num)
  have hg_diff : ∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x := fun x hx =>
    (hg_c2.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hD2v_eq_fd : ∀ x ∈ ball (0 : E) 1, D2v x = _root_.fderiv ℝ (_root_.fderiv ℝ v) x :=
    fun x hx => by
      have hev : Dv =ᶠ[𝓝 x] _root_.fderiv ℝ v := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (hDv_eq y hy).fderiv.symm
      exact ((hD2v_eq x hx).congr_of_eventuallyEq hev.symm).fderiv.symm
  obtain ⟨hDφ_eq, hD2φ_eq, hD2φ_cont⟩ := contDiff4_fderiv_jet hφ_c4
  have hc01 := ball_kHessian_c0_bdry_c1_bound hk1 hkN hMg0 hMφ2 hv_cont hDv_cont
    (hv_c3.of_le (by norm_num)) hDv_eq hφ_c4.continuous.continuousOn
    (hφ_c4.continuous_fderiv (by norm_num)).continuousOn
    (hφ_c4.of_le (by norm_num)).contDiffOn (fun x _ => hDφ_eq x)
    (fun x hx => hD2φ_bd x (ball_subset_closedBall hx))
    (fun x hx => hD2v_eq_fd x hx ▸ hv_cone x hx)
    (fun x hx => by rw [← hD2v_eq_fd x hx]; exact hpde x hx) hg_bd hbdry
  have hv_c0 : ∀ x ∈ closedBall (0 : E) 1, |v x| ≤ M₀ := fun x hx => by
    have h1 : 1 - ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    calc |v x| = |(v x - φ x) + φ x| := by ring_nf
      _ ≤ |v x - φ x| + |φ x| := abs_add_le _ _
      _ ≤ K₀ * (1 - ‖x‖ ^ 2) + Mφ₀ := add_le_add (hc01.1 x hx) (hφ_bd x hx)
      _ ≤ K₀ * 1 + Mφ₀ := by linarith only [mul_le_mul_of_nonneg_left h1 hK0_nn]
      _ = M₀ := by simp only [M₀]; ring
  have hDv_bdry : ∀ q ∈ sphere (0 : E) 1, ‖Dv q‖ ≤ Mφ₁ + 2 * K₀ := fun q hq => by
    calc ‖Dv q‖ = ‖(Dv q - _root_.fderiv ℝ φ q) + _root_.fderiv ℝ φ q‖ := by simp
      _ ≤ ‖Dv q - _root_.fderiv ℝ φ q‖ + ‖_root_.fderiv ℝ φ q‖ := norm_add_le _ _
      _ ≤ 2 * K₀ + Mφ₁ := add_le_add (hc01.2 q hq) (hDφ_bd q (sphere_subset_closedBall hq))
      _ = Mφ₁ + 2 * K₀ := by ring
  have hv_c1 : ∀ x ∈ closedBall (0 : E) 1, ‖Dv x‖ ≤ M₁ :=
    ball_kHessian_global_c1_bound hk1 hkN (by linarith only [hMφ1, hK0_nn]) hMg1 hDv_cont hv_c3
      hDv_eq (fun x hx => hD2v_eq_fd x hx ▸ hv_cone x hx) hg_diff
      (fun x hx => by rw [← hD2v_eq_fd x hx]; exact hpde x hx) hDg_bd hDv_bdry
  have hcone_cl : ∀ x ∈ closedBall (0 : E) 1,
      D2v x ∈ kHessianCone (n := n) k ∧ c_g ≤ kHessianRoot k (D2v x) := fun x hx =>
    mem_kHessianCone_closedBall_of_ball hk1 hkN hcg hD2v_cont hv_cone
      (fun y hy => by rw [hpde y hy]; exact hg_low y hy) hx
  have hmix : ∀ (i j : Fin (n + 1)) (q : E), q ∈ sphere (0 : E) 1 →
      |(D2v q - _root_.fderiv ℝ (_root_.fderiv ℝ φ) q) q (rotGen i j q)| ≤ M_mix := fun i j q hq =>
    ball_kHessian_bdry_mixed_c2_bound hk1 hkN hMg1 hMφ2 hMφ3 hv_cont hDv_cont hD2v_cont hv_c3
      hDv_eq hD2v_eq hφ_c4.continuous.continuousOn
      (hφ_c4.continuous_fderiv (by norm_num)).continuousOn hD2φ_cont
      (hφ_c4.of_le (by norm_num)).contDiffOn (fun x _ => hDφ_eq x) (fun x _ => hD2φ_eq x)
      (fun x hx => hD2φ_bd x (ball_subset_closedBall hx))
      (fun x hx => hD3φ_bd x (ball_subset_closedBall hx))
      (fun x hx => hD2v_eq_fd x hx ▸ hv_cone x hx) hg_diff
      (fun x hx => by rw [← hD2v_eq_fd x hx]; exact hpde x hx) hDg_bd hbdry i j hq
  have hnorm_q : ∀ q ∈ sphere (0 : E) 1, |D2v q q q| ≤ M_norm := fun q hq =>
    hnorm_bd hv_cont hDv_cont hD2v_cont hv_c3 hDv_eq hD2v_eq hφ_c4
      hDφ_bd hD2φ_bd hD3φ_bd hD4φ_bd hv_cone hg_diff hpde hg_low hg_bd hDg_bd hbdry q hq
  have hD2v_bdry : ∀ q ∈ sphere (0 : E) 1, ‖D2v q‖ ≤ M_bdry2 := fun q hq =>
    ball_kHessian_bdry_full_c2_bound hK0_nn hMmix_nn hMnorm_nn hMφ2 hv_cont hDv_cont hD2v_cont
      hDv_eq hD2v_eq hφ_c4 hD2φ_bd hc01.2 hmix hnorm_q hbdry hq
  have hdir_up : ∀ (γ : E), ‖γ‖ = 1 → ∀ x ∈ closedBall (0 : E) 1, D2v x γ γ ≤ M_up :=
    fun γ hγ x hx => ball_kHessian_interior_dir_c2_bound hk1 hkN hMg2 hD2v_cont hv_c4 hD2v_eq_fd
      hv_cone hg_c2 hpde hD2g_bd hD2v_bdry hγ hx
  have hv_c2 : ∀ x ∈ closedBall (0 : E) 1, ‖D2v x‖ ≤ M₂ := by
    intro x hx
    have hsym := ball_jet_secondFDeriv_symm hD2v_cont hDv_eq hD2v_eq hx
    refine opNorm_le_of_symm_quad_le hsym hM2_nn fun γ hγ => ?_
    set Qγ : E ≃ₗᵢ[ℝ] E := rotateToE0 γ hγ
    have hQ_adm : IsStrictKAdmPV k (symMat (conjBilin Qγ (D2v x))) :=
      conjBilin_mem_kHessianCone Qγ (hcone_cl x hx).1
    have hS1_pos : 0 < elemSymmMatrix 1 (symMat (conjBilin Qγ (D2v x))) :=
      hQ_adm.2 1 le_rfl hk1
    have hQ_sym : ∀ a b : E, conjBilin Qγ (D2v x) a b = conjBilin Qγ (D2v x) b a := fun a b =>
      hsym (Qγ a) (Qγ b)
    have htr_eq : elemSymmMatrix 1 (symMat (conjBilin Qγ (D2v x))) =
        D2v x γ γ + ∑ α : Fin n, D2v x (Qγ (EuclideanSpace.single α.succ 1))
          (Qγ (EuclideanSpace.single α.succ 1)) := by
      rw [elemSymmMatrix_one (Nat.succ_pos n), Matrix.trace, Fin.sum_univ_succ]
      simp only [Matrix.diag_apply, symMat_apply_of_symm hQ_sym, conjBilin_apply, Qγ,
        rotateToE0_apply_zero hγ]
    have hsum_le : ∑ α : Fin n, D2v x (Qγ (EuclideanSpace.single α.succ 1))
        (Qγ (EuclideanSpace.single α.succ 1)) ≤ (n : ℝ) * M_up := by
      calc ∑ α : Fin n, D2v x (Qγ (EuclideanSpace.single α.succ 1))
              (Qγ (EuclideanSpace.single α.succ 1))
          ≤ ∑ _α : Fin n, M_up := Finset.sum_le_sum fun α _ =>
            hdir_up (Qγ (EuclideanSpace.single α.succ 1))
              (by simp [Qγ.norm_map, PiLp.norm_single]) x hx
        _ = (n : ℝ) * M_up := by simp [Finset.sum_const, nsmul_eq_mul]
    have hup : D2v x γ γ ≤ M_up := hdir_up γ hγ x hx
    have hlow : -((n : ℝ) * M_up) ≤ D2v x γ γ := by linarith only [hS1_pos, htr_eq, hsum_le]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hMup_le : M_up ≤ M₂ := le_mul_of_one_le_left hMup_nn (by linarith only [hn_nn])
    have hlow_le : -M₂ ≤ -((n : ℝ) * M_up) :=
      neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only) hMup_nn)
    exact abs_le.2 ⟨hlow_le.trans hlow, hup.trans hMup_le⟩
  exact ⟨hv_c0, hv_c1, hv_c2, fun x hx => (hcone_cl x hx).1, fun x hx => (hcone_cl x hx).2⟩

end TauCeti.PDE
