/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Analysis.PDE.MongeAmpere.KorevaarEstimate

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.Analysis.PDE.MongeAmpere.KorevaarJacobi
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Euclidean-Ball Korevaar Dichotomy for Optimal-Transport Monge–Ampère Equations

Euclidean-ball Korevaar maximum-principle dichotomy for general optimal-transport Monge–Ampère
equations on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) over arbitrary Euclidean balls `closedBall x₀ r`
(`0 < r`) and gradient bounds `‖∇ u x‖ ≤ δ₀` (`0 < δ₀`), together with the local-maximizer
dichotomy (`maxRayleigh (W x₀) / δ₀² ≤ C₁ + C₂ * maxRayleigh (W x₀) ^ (3 * n - 1)`), proved
under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.MongeAmpere.ot_mongeAmpere_korevaar_ball_dichotomy`: interior
  maximum-principle dichotomy on `closedBall x₀ r` for arbitrary center `x₀`, radius `r > 0`, and
  gradient bound `δ₀ > 0`.
* `PaperLib.Analysis.PDE.MongeAmpere.ot_mongeAmpere_korevaar_ball_maximizer_dichotomy`:
  origin/center-maximizer form yielding a direct polynomial bound on `maxRayleigh (W x₀) / δ₀²`.

## References

* Nicholas J. Korevaar, *A priori interior gradient bounds for solutions to elliptic Weingarten
  equations*, Ann. Inst. H. Poincaré C Anal. Non Linéaire 4 (1987), no. 5, 405–421.
* Xi-Nan Ma, Neil S. Trudinger, and Xu-Jia Wang, *Regularity of potential functions of the optimal
  transportation problem*, Arch. Ration. Mech. Anal. 177 (2005), no. 2, 151–183.
* Young-Heon Kim and Robert J. McCann, *Continuity, curvature, and the general covariance of
  optimal transportation*, J. Eur. Math. Soc. (JEMS) 12 (2010), no. 4, 1009–1040.
* Cédric Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, AMS,
  2003.
-/

noncomputable section

namespace PaperLib.Analysis.PDE.MongeAmpere

open PaperLib.Analysis.PDE.MongeAmpere
open Filter InnerProductSpace Matrix Metric Set Topology
open TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Section 1: Reference-ball Korevaar dichotomy -/

section BallDichotomy

private abbrev eB {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

private abbrev cSlice {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x (eB i) (eB j)

private lemma norm_iteratedFDeriv_comp_lie_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E ≃ₗᵢ[ℝ] F) (φ : F → G) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (φ ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k φ (L x)‖ := by
  have hop : ‖(L.toContinuousLinearEquiv : E →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  calc ‖iteratedFDeriv ℝ k (φ ∘ L.toContinuousLinearEquiv) x‖
      ≤ ‖(L.toContinuousLinearEquiv : E →L[ℝ] F)‖ ^ k * ‖iteratedFDeriv ℝ k φ (L x)‖ :=
        L.toContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le φ x k
    _ ≤ 1 * ‖iteratedFDeriv ℝ k φ (L x)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hop) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k φ (L x)‖ := one_mul _

private lemma entry_abs_le_of_mulVec_norm_le' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hA : ∀ v : EuclideanSpace ℝ (Fin n), ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ M * ‖v‖)
    (i j : Fin n) : |A i j| ≤ M := by
  let e_j : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have he_j : ‖e_j‖ = 1 := by simp [e_j, PiLp.norm_single]
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ e_j.ofLp)
  have hcoord : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  have hwi : w i = A i j := by simp [w, e_j, Matrix.mulVec_single]
  exact (hwi ▸ hcoord).trans ((hA e_j).trans_eq (by rw [he_j, mul_one]))

private theorem korevaar_ref_ball_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {m_det M_mix_inv M_c2 M_c3 M_c4 M_f1 M_f2 M_g1 M_g2 : ℝ}
    (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c2 : 0 ≤ M_c2)
    (hM_c3 : 0 ≤ M_c3) (hM_c4 : 0 ≤ M_c4) (hM_f1 : 0 ≤ M_f1) (hM_f2 : 0 ≤ M_f2)
    (hM_g1 : 0 ≤ M_g1) (hM_g2 : 0 ≤ M_g2) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ {δ₀ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {u f g : EuclideanSpace ℝ (Fin n) → ℝ}
        {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      0 < δ₀ → IsOpen Ω → closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) ⊆ Ω →
      ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 T Ω →
      (∀ x ∈ Ω, ContDiffAt ℝ 4 c (x, T x)) →
      ContDiffOn ℝ 2 f Ω → (∀ x ∈ Ω, ContDiffAt ℝ 2 g (T x)) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4), ‖∇ u x‖ ≤ (11 / 10) * δ₀) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        (otKimMcCannHessian u c T x).PosDef ∧ m_det ≤ (otKimMcCannHessian u c T x).det) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        0 < (-otMixedHessian c x (T x)).det) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        ∀ v : EuclideanSpace ℝ (Fin n),
          ‖WithLp.toLp 2 ((-otMixedHessian c x (T x))⁻¹ *ᵥ v.ofLp)‖ ≤ M_mix_inv * ‖v‖) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        ‖iteratedFDeriv ℝ 2 c (x, T x)‖ ≤ M_c2) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        ‖iteratedFDeriv ℝ 3 c (x, T x)‖ ≤ M_c3) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        ‖iteratedFDeriv ℝ 4 c (x, T x)‖ ≤ M_c4) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        ‖iteratedFDeriv ℝ 1 f x‖ ≤ M_f1 ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ M_f2) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        ‖iteratedFDeriv ℝ 1 g (T x)‖ ≤ M_g1 ∧ ‖iteratedFDeriv ℝ 2 g (T x)‖ ≤ M_g2) →
      (∀ x ∈ Ω, otKimMcCannHessian u c T x = -(otMixedHessian c x (T x)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single j 1))) →
      (∀ x ∈ Ω, Real.log (otKimMcCannHessian u c T x).det =
        Real.log (-otMixedHessian c x (T x)).det + f x - g (T x)) →
      4 * (n : ℝ) * (23 / 10 : ℝ) ^ (11 * n) * M_c2 ≤ maxRayleigh (otKimMcCannHessian u c T 0) →
      ∃ x_max ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        ((221 / 100 : ℝ)⁻¹) ^ (11 * n) * maxRayleigh (otKimMcCannHessian u c T 0) ≤
          maxRayleigh (otKimMcCannHessian u c T x_max) ∧
        maxRayleigh (otKimMcCannHessian u c T x_max) / δ₀ ^ 2 ≤
          C₁ + C₂ * (maxRayleigh (otKimMcCannHessian u c T x_max)) ^ (3 * n - 1) := by
  classical
  obtain ⟨B_log0, hB_log0, B_log1, hB_log1, h_jet1⟩ :=
    ot_diagonal_first_order_jet hn hM_mix_inv hM_c3 hM_f1 hM_g1
  obtain ⟨K_quad, hK_quad, h_ell⟩ :=
    ot_diagonal_cutoff_elliptic_lower hn hm_det hM_mix_inv hM_c3 hB_log0 hB_log1
  obtain ⟨C_jac, hC_jac, h_jac_bd⟩ :=
    ot_diagonal_jacobi_lower_bound hn hm_det hM_mix_inv hM_c3 hM_c4 hM_f1 hM_f2 hM_g1 hM_g2
  let C₀ : ℝ := 2 * (K_quad + (221 / 100 : ℝ) * C_jac)
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀_nn, C₀, hC₀_nn, ?_⟩
  intro δ₀ Ω u f g c T hδ₀ hΩ hΩ_sub hu hT hc hf hg hgrad hW_hyp hM_det hM_inv
    hc2 hc3 hc4 hf_bd hg_bd h_jac h_mae hC3
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (5 / 4)
  let W : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := otKimMcCannHessian u c T
  have hW_cont : ContinuousOn W K := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    have hu_ij : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ u) x (eB i) (eB j)) K := fun x hx ↦ by
      have hu1 : ContDiffAt ℝ 3 (fderiv ℝ u) x :=
        (hu.contDiffAt (hΩ.mem_nhds (hΩ_sub hx))).fderiv_right (by norm_num)
      have hu2 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ u)) x :=
        hu1.fderiv_right (by norm_num)
      exact ((hu2.continuousAt.clm_apply continuousAt_const).clm_apply
        continuousAt_const).continuousWithinAt
    have hcxx_ij : ContinuousOn (fun x ↦ cSlice c T x i j) K := fun x hx ↦ by
      have hxΩ : x ∈ Ω := hΩ_sub hx
      have hB := ot_cost_graph_jet_formulas (hc x hxΩ) (hT.contDiffAt (hΩ.mem_nhds hxΩ))
      have hcont : ContinuousAt
          (fun y ↦ iteratedFDeriv ℝ 2 c (y, T y) ![(eB i, 0), (eB j, 0)]) x :=
        ((hB.2.2.2 (eB i, 0) (eB j, 0)).1.continuousAt).congr_of_eventuallyEq
          Filter.EventuallyEq.rfl
      exact (hcont.congr (hB.1 i j).symm).continuousWithinAt
    have heq : (fun x ↦ W x i j) =
        fun x ↦ fderiv ℝ (fderiv ℝ u) x (eB i) (eB j) + cSlice c T x i j :=
      funext fun x ↦ otKimMcCannHessian_apply u c T x i j
    rw [heq]; exact hu_ij.add hcxx_ij
  obtain ⟨x_max, hx_max_ball, _, hx_qpos, hrayleigh_ratio, hloc_max⟩ :=
    exists_korevaar_interior_maximizer hn (α := 2) (R := 5 / 4) (M := 11 / 10)
      (c := 1 / (11 * (n : ℝ))) (by norm_num) hδ₀ (by norm_num) (by positivity) (by norm_num)
      hΩ hΩ_sub (hu.of_le (by norm_num)) hW_cont (fun x hx ↦ (hW_hyp x hx).1) hgrad
  have hpow_eq : ((1 + (11 / 10 : ℝ) ^ 2)⁻¹) ^ (1 / (11 * (n : ℝ)))⁻¹ =
      ((221 / 100 : ℝ)⁻¹) ^ (11 * n) := by
    rw [show (1 + (11 / 10 : ℝ) ^ 2) = 221 / 100 by norm_num,
      show (1 / (11 * (n : ℝ)))⁻¹ = ((11 * n : ℕ) : ℝ) by push_cast; simp,
      Real.rpow_natCast]
  rw [hpow_eq] at hrayleigh_ratio
  have hx_max_K : x_max ∈ K := ball_subset_closedBall hx_max_ball
  have hx_max_Ω : x_max ∈ Ω := hΩ_sub hx_max_K
  obtain ⟨R, hMR_orth, hMR_apply, hWR_pd, hWR_det, _, hWR_diag, hWR_00, hWR_bounds,
      hWR_inv_diag, hWR_inv_bounds⟩ :=
    exists_orthogonal_diag_maxRayleigh_and_inv_bounds hn (hW_hyp x_max hx_max_K).1 hm_det
      (hW_hyp x_max hx_max_K).2
  let M_R : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis R.toLinearEquiv.toLinearMap
  let R₂ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    { toLinearEquiv := R.toLinearEquiv.prodCongr R.toLinearEquiv
      norm_map' := fun p ↦ by simp [Prod.norm_def] }
  let u_R : EuclideanSpace ℝ (Fin n) → ℝ := u ∘ R
  let c_R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ c (R p.1, R p.2)
  let T_R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := R.symm ∘ T ∘ R
  let f_R : EuclideanSpace ℝ (Fin n) → ℝ := f ∘ R
  let g_R : EuclideanSpace ℝ (Fin n) → ℝ := g ∘ R
  let y₀ : EuclideanSpace ℝ (Fin n) := R.symm x_max
  have hy₀_R : R y₀ = x_max := R.apply_symm_apply x_max
  have hy₀_ball : y₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) := by
    simpa [y₀, mem_ball_zero_iff, R.symm.norm_map] using hx_max_ball
  have hR_maps_ball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4), R y ∈ Ω := fun y hy ↦
    hΩ_sub (ball_subset_closedBall (by simpa [mem_ball_zero_iff, R.norm_map] using hy))
  have hR_open_nhds : ∀ᶠ y in 𝓝 y₀, R y ∈ Ω :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy₀_ball) hR_maps_ball
  have hu_R_c4 : ContDiffAt ℝ 4 u_R y₀ :=
    (hy₀_R ▸ hu.contDiffAt (hΩ.mem_nhds hx_max_Ω)).comp y₀
      R.toContinuousLinearEquiv.contDiff.contDiffAt
  have hT_R_c2 : ContDiffAt ℝ 2 T_R y₀ :=
    (R.symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp y₀
      ((hy₀_R ▸ hT.contDiffAt (hΩ.mem_nhds hx_max_Ω)).comp y₀
        R.toContinuousLinearEquiv.contDiff.contDiffAt)
  have hR₂_at : R₂ (y₀, T_R y₀) = (x_max, T x_max) := by
    ext <;> simp [R₂, T_R, hy₀_R]
  have hc_R_c4 : ContDiffAt ℝ 4 c_R (y₀, T_R y₀) :=
    (hR₂_at ▸ hc x_max hx_max_Ω).comp (y₀, T_R y₀)
      R₂.toContinuousLinearEquiv.contDiff.contDiffAt
  have hf_R_c2 : ContDiffAt ℝ 2 f_R y₀ :=
    (hy₀_R ▸ hf.contDiffAt (hΩ.mem_nhds hx_max_Ω)).comp y₀
      R.toContinuousLinearEquiv.contDiff.contDiffAt
  have hT_R_at : R (T_R y₀) = T x_max := by simp [T_R, hy₀_R]
  have hg_R_c2 : ContDiffAt ℝ 2 g_R (T_R y₀) :=
    (hT_R_at ▸ hg x_max hx_max_Ω).comp (T_R y₀)
      R.toContinuousLinearEquiv.contDiff.contDiffAt
  have hcR2 : ‖iteratedFDeriv ℝ 2 c_R (y₀, T_R y₀)‖ ≤ M_c2 :=
    (norm_iteratedFDeriv_comp_lie_le R₂ c (y₀, T_R y₀) 2).trans (by
      rw [hR₂_at]; exact hc2 x_max hx_max_K)
  have hcR3 : ‖iteratedFDeriv ℝ 3 c_R (y₀, T_R y₀)‖ ≤ M_c3 :=
    (norm_iteratedFDeriv_comp_lie_le R₂ c (y₀, T_R y₀) 3).trans (by
      rw [hR₂_at]; exact hc3 x_max hx_max_K)
  have hcR4 : ‖iteratedFDeriv ℝ 4 c_R (y₀, T_R y₀)‖ ≤ M_c4 :=
    (norm_iteratedFDeriv_comp_lie_le R₂ c (y₀, T_R y₀) 4).trans (by
      rw [hR₂_at]; exact hc4 x_max hx_max_K)
  have hfR1 : ‖iteratedFDeriv ℝ 1 f_R y₀‖ ≤ M_f1 :=
    (norm_iteratedFDeriv_comp_lie_le R f y₀ 1).trans (by
      rw [hy₀_R]; exact (hf_bd x_max hx_max_K).1)
  have hfR2 : ‖iteratedFDeriv ℝ 2 f_R y₀‖ ≤ M_f2 :=
    (norm_iteratedFDeriv_comp_lie_le R f y₀ 2).trans (by
      rw [hy₀_R]; exact (hf_bd x_max hx_max_K).2)
  have hgR1 : ‖iteratedFDeriv ℝ 1 g_R (T_R y₀)‖ ≤ M_g1 :=
    (norm_iteratedFDeriv_comp_lie_le R g (T_R y₀) 1).trans (by
      rw [show R (T_R y₀) = T x_max by simp [T_R, hy₀_R]]; exact (hg_bd x_max hx_max_K).1)
  have hgR2 : ‖iteratedFDeriv ℝ 2 g_R (T_R y₀)‖ ≤ M_g2 :=
    (norm_iteratedFDeriv_comp_lie_le R g (T_R y₀) 2).trans (by
      rw [show R (T_R y₀) = T x_max by simp [T_R, hy₀_R]]; exact (hg_bd x_max hx_max_K).2)
  have hWR_eq_at : otKimMcCannHessian u_R c_R T_R y₀ = M_Rᵀ * W x_max * M_R := by
    simpa [hy₀_R] using otKimMcCannHessian_comp_linearIsometryEquiv u c T R hMR_apply y₀
  have hMR_T_mul : M_Rᵀ * M_R = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hMR_orth
  have hMR_det_sq : M_R.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hMR_T_mul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
    exact h1
  have hMR_mul_T : M_R * M_Rᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp hMR_orth
  have h_jac_R : (fun y ↦ otKimMcCannHessian u_R c_R T_R y) =ᶠ[𝓝 y₀]
      fun y ↦ -(otMixedHessian c_R y (T_R y)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun z ↦ T_R z s) y (eB j)) := by
    filter_upwards [hR_open_nhds,
      Metric.isOpen_ball.mem_nhds hy₀_ball] with y hyΩ _
    have hc_y : ContDiffAt ℝ 2 c (R y, R (T_R y)) := by
      simpa [T_R] using (hc (R y) hyΩ).of_le (by norm_num)
    have hmix_y : otMixedHessian c_R y (T_R y) =
        M_Rᵀ * otMixedHessian c (R y) (T (R y)) * M_R := by
      simpa [T_R] using otMixedHessian_comp_linearIsometryEquiv c R hMR_apply
        (y := y) (w := T_R y) hc_y
    have hDT_R : Matrix.of (fun s j ↦ fderiv ℝ (fun z ↦ T_R z s) y (eB j)) =
        M_Rᵀ * Matrix.of (fun s j ↦ fderiv ℝ (fun z ↦ T z s) (R y) (eB j)) * M_R := by
      have hT_diff : DifferentiableAt ℝ T (R y) :=
        ((hT.contDiffAt (hΩ.mem_nhds hyΩ)).differentiableAt two_ne_zero)
      have hTR_diff : DifferentiableAt ℝ T_R y :=
        R.symm.differentiableAt.comp y (hT_diff.comp y R.differentiableAt)
      have hcol : ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (z : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ F z →
          ∀ v : EuclideanSpace ℝ (Fin n), (fderiv ℝ F z v).ofLp =
            (Matrix.of (fun s j ↦ fderiv ℝ (fun w ↦ F w s) z (eB j))) *ᵥ v.ofLp :=
        fun F z hFz v ↦ by
          ext s
          rw [(DifferentiableAt.fderiv_piLp_apply hFz s v).symm]
          have hv : v = ∑ j : Fin n, v.ofLp j • eB j := by
            ext k; simp [eB, Pi.single_apply]
          conv_lhs => rw [hv, map_sum]
          simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm]
      have hMR_symm_apply : ∀ v : EuclideanSpace ℝ (Fin n), (R.symm v).ofLp = M_Rᵀ *ᵥ v.ofLp :=
        fun v ↦ by
          have h1 := hMR_apply (R.symm v)
          rw [R.apply_symm_apply] at h1
          have h2 := congrArg (fun x ↦ M_Rᵀ *ᵥ x) h1
          rw [Matrix.mulVec_mulVec, hMR_T_mul, Matrix.one_mulVec] at h2
          exact h2.symm
      ext s j
      have h1 : fderiv ℝ (fun z ↦ T_R z s) y (eB j) = (fderiv ℝ T_R y (eB j)) s :=
        DifferentiableAt.fderiv_piLp_apply hTR_diff s (eB j)
      have hfd_comp : fderiv ℝ T_R y (eB j) = R.symm (fderiv ℝ T (R y) (R (eB j))) := by
        have hcomp : HasFDerivAt T_R
            (R.symm.toContinuousLinearMap.comp
              ((fderiv ℝ T (R y)).comp R.toContinuousLinearMap)) y :=
          R.symm.toContinuousLinearMap.hasFDerivAt.comp y
            (hT_diff.hasFDerivAt.comp y R.toContinuousLinearMap.hasFDerivAt)
        rw [hcomp.fderiv]; rfl
      rw [Matrix.of_apply, h1, hfd_comp]
      have hvec : (R.symm (fderiv ℝ T (R y) (R (eB j)))).ofLp =
          (M_Rᵀ * Matrix.of (fun s j ↦ fderiv ℝ (fun w ↦ T w s) (R y) (eB j)) * M_R) *ᵥ
            (eB j).ofLp := by
        rw [hMR_symm_apply, hcol T (R y) hT_diff (R (eB j)), hMR_apply (eB j),
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hLHS := congrFun hvec s
      simpa [eB, Matrix.mulVec_single_one] using hLHS
    rw [otKimMcCannHessian_comp_linearIsometryEquiv u c T R hMR_apply y, h_jac (R y) hyΩ,
      hmix_y, hDT_R]
    calc M_Rᵀ * (-otMixedHessian c (R y) (T (R y)) *
            Matrix.of (fun s j ↦ fderiv ℝ (fun w ↦ T w s) (R y) (eB j))) * M_R
        = M_Rᵀ * (-otMixedHessian c (R y) (T (R y))) * (M_R * M_Rᵀ) *
            Matrix.of (fun s j ↦ fderiv ℝ (fun w ↦ T w s) (R y) (eB j)) * M_R := by
          rw [hMR_mul_T]; simp [Matrix.mul_assoc]
      _ = -(M_Rᵀ * otMixedHessian c (R y) (T (R y)) * M_R) *
            (M_Rᵀ * Matrix.of (fun s j ↦ fderiv ℝ (fun w ↦ T w s) (R y) (eB j)) * M_R) := by
          simp [Matrix.mul_assoc]
  have h_mae_R : (fun y ↦ Real.log (otKimMcCannHessian u_R c_R T_R y).det) =ᶠ[𝓝 y₀]
      fun y ↦ Real.log (-otMixedHessian c_R y (T_R y)).det + f_R y - g_R (T_R y) := by
    filter_upwards [hR_open_nhds, Metric.isOpen_ball.mem_nhds hy₀_ball] with y hyΩ _
    have hc_y : ContDiffAt ℝ 2 c (R y, R (T_R y)) := by
      simpa [T_R] using (hc (R y) hyΩ).of_le (by norm_num)
    have hdet_conj : ∀ A : Matrix (Fin n) (Fin n) ℝ, (M_Rᵀ * A * M_R).det = A.det := fun A ↦ by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm M_R.det A.det,
        mul_assoc, ← sq, hMR_det_sq, mul_one]
    have hW_det_y : (otKimMcCannHessian u_R c_R T_R y).det = (W (R y)).det := by
      rw [otKimMcCannHessian_comp_linearIsometryEquiv u c T R hMR_apply y, hdet_conj]
    have hM_det_y : (-otMixedHessian c_R y (T_R y)).det =
        (-otMixedHessian c (R y) (T (R y))).det := by
      have hmix_y : otMixedHessian c_R y (T_R y) =
          M_Rᵀ * otMixedHessian c (R y) (T (R y)) * M_R := by
        simpa [T_R] using otMixedHessian_comp_linearIsometryEquiv c R hMR_apply
          (y := y) (w := T_R y) hc_y
      rw [hmix_y, show -(M_Rᵀ * otMixedHessian c (R y) (T (R y)) * M_R) =
        M_Rᵀ * (-otMixedHessian c (R y) (T (R y))) * M_R by simp, hdet_conj]
    rw [hW_det_y, hM_det_y]
    simp only [f_R, g_R, T_R, Function.comp_apply, R.apply_symm_apply]
    exact h_mae (R y) hyΩ
  have hM_R_det_pos : 0 < (-otMixedHessian c_R y₀ (T_R y₀)).det := by
    have hmix_y0 : otMixedHessian c_R y₀ (T_R y₀) =
        M_Rᵀ * otMixedHessian c x_max (T x_max) * M_R := by
      simpa [T_R, hy₀_R] using otMixedHessian_comp_linearIsometryEquiv c R hMR_apply
        (y := y₀) (w := T_R y₀)
        (by simpa [T_R, hy₀_R] using (hc x_max hx_max_Ω).of_le (by norm_num))
    rw [hmix_y0, show -(M_Rᵀ * otMixedHessian c x_max (T x_max) * M_R) =
        M_Rᵀ * (-otMixedHessian c x_max (T x_max)) * M_R by simp,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm M_R.det, mul_assoc,
      ← sq, hMR_det_sq, mul_one]
    exact hM_det x_max hx_max_K
  have hM_R_inv_bd : ∀ s i : Fin n,
      |(-otMixedHessian c_R y₀ (T_R y₀))⁻¹ s i| ≤ M_mix_inv := by
    have hmix_y0 : -otMixedHessian c_R y₀ (T_R y₀) =
        M_Rᵀ * (-otMixedHessian c x_max (T x_max)) * M_R := by
      have h1 := otMixedHessian_comp_linearIsometryEquiv c R hMR_apply
        (y := y₀) (w := T_R y₀)
        (by simpa [T_R, hy₀_R] using (hc x_max hx_max_Ω).of_le (by norm_num))
      simpa [T_R, hy₀_R, Matrix.neg_mul, Matrix.mul_neg] using congrArg Neg.neg h1
    have hinv_conj : (-otMixedHessian c_R y₀ (T_R y₀))⁻¹ =
        M_Rᵀ * (-otMixedHessian c x_max (T x_max))⁻¹ * M_R := by
      rw [hmix_y0]
      apply Matrix.inv_eq_right_inv
      calc M_Rᵀ * (-otMixedHessian c x_max (T x_max)) * M_R *
              (M_Rᵀ * (-otMixedHessian c x_max (T x_max))⁻¹ * M_R)
          = M_Rᵀ * (-otMixedHessian c x_max (T x_max)) * (M_R * M_Rᵀ) *
              (-otMixedHessian c x_max (T x_max))⁻¹ * M_R := by
            simp only [Matrix.mul_assoc]
        _ = M_Rᵀ * ((-otMixedHessian c x_max (T x_max)) *
              (-otMixedHessian c x_max (T x_max))⁻¹) * M_R := by
            rw [hMR_mul_T, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = M_Rᵀ * M_R := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hM_det x_max hx_max_K).ne'),
              Matrix.mul_one]
        _ = 1 := hMR_T_mul
    have hnorm_bd : ∀ v : EuclideanSpace ℝ (Fin n),
        ‖WithLp.toLp 2 ((-otMixedHessian c_R y₀ (T_R y₀))⁻¹ *ᵥ v.ofLp)‖ ≤ M_mix_inv * ‖v‖ :=
      fun v ↦ by
        rw [hinv_conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have h1 : ∀ w : EuclideanSpace ℝ (Fin n),
            ‖WithLp.toLp 2 (M_Rᵀ *ᵥ w.ofLp)‖ = ‖w‖ := fun w ↦ by
          have hw : (R.symm w).ofLp = M_Rᵀ *ᵥ w.ofLp := by
            have ha := hMR_apply (R.symm w)
            rw [R.apply_symm_apply] at ha
            have hb := congrArg (fun x ↦ M_Rᵀ *ᵥ x) ha
            rw [Matrix.mulVec_mulVec, hMR_T_mul, Matrix.one_mulVec] at hb
            exact hb.symm
          rw [← hw]; exact R.symm.norm_map w
        have h2 : ‖WithLp.toLp 2 (M_R *ᵥ v.ofLp)‖ = ‖v‖ := by
          rw [← hMR_apply v]; exact R.norm_map v
        have h3 := hM_inv x_max hx_max_K (WithLp.toLp 2 (M_R *ᵥ v.ofLp))
        have h1' := h1 (WithLp.toLp 2
          ((-otMixedHessian c x_max (T x_max))⁻¹ *ᵥ (WithLp.toLp 2 (M_R *ᵥ v.ofLp)).ofLp))
        refine h1'.trans_le (h3.trans_eq ?_)
        rw [h2]
    exact fun s i ↦ entry_abs_le_of_mulVec_norm_le' hnorm_bd s i
  have hWR_det_pos : 0 < (otKimMcCannHessian u_R c_R T_R y₀).det := by
    rw [hWR_eq_at, hWR_det]; exact lt_of_lt_of_le hm_det (hW_hyp x_max hx_max_K).2
  have hWR_le : ∀ i : Fin n,
      otKimMcCannHessian u_R c_R T_R y₀ i i ≤
        otKimMcCannHessian u_R c_R T_R y₀ ⟨0, hn⟩ ⟨0, hn⟩ := fun i ↦ by
    rw [hWR_eq_at, hWR_00]; exact (hWR_bounds i).2
  have hWR_inv_le : ∀ i : Fin n,
      (otKimMcCannHessian u_R c_R T_R y₀ i i)⁻¹ ≤
        (otKimMcCannHessian u_R c_R T_R y₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (n - 1) / m_det := fun i ↦ by
    rw [hWR_eq_at, hWR_00, ← (hWR_inv_bounds i).1]; exact (hWR_inv_bounds i).2
  have hWR_00_eq : otKimMcCannHessian u_R c_R T_R y₀ ⟨0, hn⟩ ⟨0, hn⟩ = maxRayleigh (W x_max) := by
    rw [hWR_eq_at, hWR_00]
  have hw11_ge : 4 * (n : ℝ) * M_c2 ≤ otKimMcCannHessian u_R c_R T_R y₀ ⟨0, hn⟩ ⟨0, hn⟩ := by
    rw [hWR_00_eq]
    exact (Real.korevaar_threshold_base_le n hM_c2).trans
      ((mul_le_mul_of_nonneg_left hC3 (by positivity)).trans hrayleigh_ratio)
  have hgrad_y0 : ‖∇ u_R y₀‖ ≤ (11 / 10) * δ₀ := by
    have hgrad_eq : ∇ u_R y₀ = R.symm (∇ u x_max) := by
      apply ext_inner_right ℝ; intro v
      have h := congrArg (fun M ↦ M ![v])
        (R.toContinuousLinearEquiv.iteratedFDeriv_comp_right u y₀ 1)
      have hfd : fderiv ℝ u_R y₀ v = fderiv ℝ u x_max (R v) := by
        simpa [u_R, hy₀_R, iteratedFDeriv_one_apply] using h
      rw [inner_gradient_left, hfd, ← inner_gradient_left,
        ← R.inner_map_map (R.symm (∇ u x_max)) v, R.apply_symm_apply]
    rw [hgrad_eq, R.symm.norm_map]
    exact hgrad x_max hx_max_K
  obtain ⟨hW_R_c2, _, _, _, hd1_Cxx_R, _, hlogW_R_abs⟩ :=
    h_jet1 hu_R_c4 hT_R_c2 hc_R_c4 hf_R_c2 hg_R_c2 hcR3 hfR1 hgR1 h_jac_R h_mae_R
      hM_R_det_pos hM_R_inv_bd (hWR_eq_at ▸ hWR_pd) hWR_det_pos
      (fun i j hij ↦ hWR_eq_at ▸ hWR_diag i j hij) hWR_le
  have h_ell_R := h_ell hδ₀ hu_R_c4 hT_R_c2 hc_R_c4 hcR2 (hWR_eq_at ▸ hWR_pd) hWR_det_pos
    (fun i j hij ↦ hWR_eq_at ▸ hWR_diag i j hij)
    (fun i j hij ↦ hWR_eq_at ▸ hWR_inv_diag i j hij)
    (fun i ↦ hWR_eq_at ▸ (hWR_inv_bounds i).1) hWR_inv_le hw11_ge hgrad_y0 hW_R_c2
    hd1_Cxx_R hlogW_R_abs
  have h_jac_R_bd := h_jac_bd hu_R_c4 hT_R_c2 hc_R_c4 hf_R_c2 hg_R_c2 hcR3 hcR4 hfR1 hfR2 hgR1 hgR2
    h_jac_R h_mae_R hM_R_det_pos hM_R_inv_bd (hWR_eq_at ▸ hWR_pd) hWR_det_pos
    (fun i j hij ↦ hWR_eq_at ▸ hWR_diag i j hij)
    (fun i j hij ↦ hWR_eq_at ▸ hWR_inv_diag i j hij)
    (fun i ↦ hWR_eq_at ▸ (hWR_inv_bounds i).1) hWR_le hWR_inv_le
  let e_max : EuclideanSpace ℝ (Fin n) := R (eB ⟨0, hn⟩)
  have he_max_norm : ‖e_max‖ = 1 := by simp [e_max, eB, R.norm_map, PiLp.norm_single]
  have he_max_ray : e_max.ofLp ⬝ᵥ ((W x_max).mulVec e_max.ofLp) = maxRayleigh (W x_max) := by
    have h1 : (eB ⟨0, hn⟩).ofLp ⬝ᵥ ((M_Rᵀ * W x_max * M_R).mulVec (eB ⟨0, hn⟩).ofLp) =
        maxRayleigh (W x_max) := by
      rw [show (eB ⟨0, hn⟩).ofLp = Pi.single ⟨0, hn⟩ 1 by simp [eB],
        Matrix.mulVec_single_one, single_dotProduct, one_mul]
      exact hWR_00
    rw [← h1]
    have he_eq : e_max.ofLp = M_R *ᵥ (eB ⟨0, hn⟩).ofLp := hMR_apply (eB ⟨0, hn⟩)
    rw [he_eq]
    change (M_R *ᵥ (eB ⟨0, hn⟩).ofLp) ⬝ᵥ (W x_max *ᵥ (M_R *ᵥ (eB ⟨0, hn⟩).ofLp)) =
      (eB ⟨0, hn⟩).ofLp ⬝ᵥ ((M_Rᵀ * W x_max * M_R) *ᵥ (eB ⟨0, hn⟩).ofLp)
    conv_rhs =>
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
  have hloc_R : IsLocalMax
      (fun y ↦ korevaarQuad 2 δ₀ u_R y *
        Real.exp ((1 / (11 * (n : ℝ))) *
          Real.log (otKimMcCannHessian u_R c_R T_R y ⟨0, hn⟩ ⟨0, hn⟩))) y₀ := by
    have hcomp := (hy₀_R ▸ hloc_max e_max he_max_norm he_max_ray).comp_of_tendsto
      R.continuous.continuousAt.tendsto
    have h_eq : ∀ y, korevaarQuad 2 δ₀ u (R y) *
          Real.exp ((1 / (11 * (n : ℝ))) *
            Real.log (e_max.ofLp ⬝ᵥ ((W (R y)).mulVec e_max.ofLp))) =
        korevaarQuad 2 δ₀ u_R y * Real.exp ((1 / (11 * (n : ℝ))) *
          Real.log (otKimMcCannHessian u_R c_R T_R y ⟨0, hn⟩ ⟨0, hn⟩)) := fun y ↦ by
      have hq_y : korevaarQuad 2 δ₀ u (R y) = korevaarQuad 2 δ₀ u_R y :=
        (korevaarQuad_comp_linearIsometryEquiv 2 δ₀ u R y).symm
      have hw_y : e_max.ofLp ⬝ᵥ ((W (R y)).mulVec e_max.ofLp) =
          otKimMcCannHessian u_R c_R T_R y ⟨0, hn⟩ ⟨0, hn⟩ := by
        have h_orth := otKimMcCannHessian_comp_linearIsometryEquiv u c T R hMR_apply y
        have h1 : otKimMcCannHessian u_R c_R T_R y ⟨0, hn⟩ ⟨0, hn⟩ =
            (eB ⟨0, hn⟩).ofLp ⬝ᵥ ((M_Rᵀ * W (R y) * M_R).mulVec (eB ⟨0, hn⟩).ofLp) := by
          rw [← h_orth, show (eB ⟨0, hn⟩).ofLp = Pi.single ⟨0, hn⟩ 1 by simp [eB],
            Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
        rw [h1, hMR_apply (eB ⟨0, hn⟩)]
        change (M_R *ᵥ (eB ⟨0, hn⟩).ofLp) ⬝ᵥ (W (R y) *ᵥ (M_R *ᵥ (eB ⟨0, hn⟩).ofLp)) =
          (eB ⟨0, hn⟩).ofLp ⬝ᵥ ((M_Rᵀ * W (R y) * M_R) *ᵥ (eB ⟨0, hn⟩).ofLp)
        conv_rhs =>
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose]
      rw [hq_y, hw_y]
    exact hcomp.mono fun y hy ↦ by simpa only [Function.comp_apply, h_eq] using hy
  have hquad_pos : 0 < korevaarQuad 2 δ₀ u_R y₀ := by
    rwa [korevaarQuad_comp_linearIsometryEquiv, hy₀_R]
  have hquad_upper : korevaarQuad 2 δ₀ u_R y₀ ≤ 221 / 100 := by
    rw [korevaarQuad_comp_linearIsometryEquiv, hy₀_R]
    have hcut_bd := (korevaarCutoff_sphere_and_closedBall_bounds (α := 2) (R := 5 / 4)
      (M := 11 / 10) (by norm_num) hδ₀ (by norm_num) hgrad).2 x_max hx_max_K
    rw [korevaarCutoff_apply, max_eq_left hx_qpos.le] at hcut_bd
    exact hcut_bd.trans (by norm_num)
  let A_mat : Matrix (Fin n) (Fin n) ℝ := (otKimMcCannHessian u_R c_R T_R y₀)⁻¹
  have hA_pd : A_mat.PosDef := by
    rw [show A_mat = (M_Rᵀ * W x_max * M_R)⁻¹ from congrArg Inv.inv hWR_eq_at]
    have hinv_diag : (M_Rᵀ * W x_max * M_R)⁻¹ =
        Matrix.diagonal (fun i ↦ ((M_Rᵀ * W x_max * M_R) i i)⁻¹) := by
      ext i j
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq]; exact hWR_inv_bounds i |>.1
      · rw [Matrix.diagonal_apply_ne _ hij]; exact hWR_inv_diag i j hij
    rw [hinv_diag, Matrix.posDef_diagonal_iff]
    intro i
    have hi_pos : 0 < (M_Rᵀ * W x_max * M_R) i i := by
      have hp := hWR_pd.re_dotProduct_pos (Pi.single_ne_zero_iff.mpr (one_ne_zero : (1 : ℝ) ≠ 0) :
        (Pi.single i 1 : Fin n → ℝ) ≠ 0)
      rwa [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hp
    exact inv_pos.mpr hi_pos
  have hfermat := (fermat_hessian_product_inequality (M_η := 221 / 100)
    (K := C_jac * (1 + (maxRayleigh (W x_max)) ^ (3 * n - 1)))
    hA_pd.posSemidef h_ell_R.1 h_jac_R_bd.1 hloc_R hquad_pos hquad_upper h_jac_R_bd.2.1).2
    (mul_nonneg hC_jac (add_nonneg zero_le_one
      (pow_nonneg (maxRayleigh_pos hn (hW_hyp x_max hx_max_K).1).le _))) (by
      have h1 := h_jac_R_bd.2.2
      rwa [hWR_00_eq] at h1)
  have h_ell_sum : otKimMcCannHessian u_R c_R T_R y₀ ⟨0, hn⟩ ⟨0, hn⟩ / (2 * δ₀ ^ 2) -
      K_quad * (1 + (otKimMcCannHessian u_R c_R T_R y₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (3 * n - 1)) ≤
      ∑ i : Fin n, ∑ j : Fin n, A_mat i j *
        fderiv ℝ (fderiv ℝ (korevaarQuad 2 δ₀ u_R)) y₀ (eB i) (eB j) := by
    refine h_ell_R.2.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [show A_mat i j = 0 from by
        dsimp only [A_mat]; rw [hWR_eq_at]; exact hWR_inv_diag i j hji.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [show A_mat i i = (otKimMcCannHessian u_R c_R T_R y₀ i i)⁻¹ from by
      dsimp only [A_mat]; rw [hWR_eq_at]; exact (hWR_inv_bounds i).1]
  have hfinal : maxRayleigh (W x_max) / (2 * δ₀ ^ 2) ≤
      (K_quad + (221 / 100 : ℝ) * C_jac) * (1 + (maxRayleigh (W x_max)) ^ (3 * n - 1)) := by
    have hcomb : otKimMcCannHessian u_R c_R T_R y₀ ⟨0, hn⟩ ⟨0, hn⟩ / (2 * δ₀ ^ 2) -
        K_quad * (1 + (otKimMcCannHessian u_R c_R T_R y₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (3 * n - 1)) ≤
        (221 / 100 : ℝ) * (C_jac * (1 + (maxRayleigh (W x_max)) ^ (3 * n - 1))) :=
      h_ell_sum.trans hfermat
    rw [hWR_00_eq] at hcomb
    linarith
  refine ⟨x_max, hx_max_ball, hrayleigh_ratio, ?_⟩
  have hmul2 := mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 2)
  have hlhs : 2 * (maxRayleigh (W x_max) / (2 * δ₀ ^ 2)) = maxRayleigh (W x_max) / δ₀ ^ 2 := by
    ring
  rw [hlhs] at hmul2
  refine hmul2.trans_eq ?_
  dsimp only [C₀]; ring

end BallDichotomy

/-! ### Section 2: General ball rescaling and Korevaar dichotomies -/

section GeneralBall

private lemma norm_iteratedFDeriv_const_smul_comp_add_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {lam α : ℝ} (hlam : 0 < lam)
    {φ : E → ℝ} {y : E} {k : ℕ} (hφ : ContDiffAt ℝ k φ (a + lam • y)) :
    ‖iteratedFDeriv ℝ k (fun z ↦ α * φ (a + lam • z)) y‖ ≤
      |α| * lam ^ k * ‖iteratedFDeriv ℝ k φ (a + lam • y)‖ := by
  let S : E ≃L[ℝ] E :=
    { toFun := fun z ↦ lam • z
      invFun := fun z ↦ lam⁻¹ • z
      map_add' := fun x z ↦ smul_add lam x z
      map_smul' := fun c x ↦ smul_comm lam c x
      left_inv := fun x ↦ by simp [smul_smul, hlam.ne']
      right_inv := fun x ↦ by simp [smul_smul, hlam.ne']
      continuous_toFun := continuous_const_smul lam
      continuous_invFun := continuous_const_smul lam⁻¹ }
  have hS_norm : ‖(S : E →L[ℝ] E)‖ ≤ lam :=
    ContinuousLinearMap.opNorm_le_bound _ hlam.le fun v ↦ by
      simp [S, norm_smul, abs_of_pos hlam]
  have h_cd : ContDiffAt ℝ k ((fun w ↦ φ (a + w)) ∘ S) y :=
    (hφ.comp (S y) (contDiff_const.add contDiff_id).contDiffAt).comp y S.contDiff.contDiffAt
  have h_smul : ‖iteratedFDeriv ℝ k (fun z ↦ α • ((fun w ↦ φ (a + w)) ∘ S) z) y‖ =
      |α| * ‖iteratedFDeriv ℝ k ((fun w ↦ φ (a + w)) ∘ S) y‖ := by
    change ‖iteratedFDeriv ℝ k (α • ((fun w ↦ φ (a + w)) ∘ S)) y‖ = _
    rw [iteratedFDeriv_const_smul_apply h_cd, norm_smul, Real.norm_eq_abs]
  have h_comp := S.norm_iteratedFDeriv_comp_right_le (fun w ↦ φ (a + w)) y k
  have h_add : iteratedFDeriv ℝ k (fun w ↦ φ (a + w)) (S y) =
      iteratedFDeriv ℝ k φ (a + S y) := by
    rw [iteratedFDeriv_comp_add_left]
  calc ‖iteratedFDeriv ℝ k (fun z ↦ α * φ (a + lam • z)) y‖
      = |α| * ‖iteratedFDeriv ℝ k ((fun w ↦ φ (a + w)) ∘ S) y‖ := h_smul
    _ ≤ |α| * (‖(S : E →L[ℝ] E)‖ ^ k * ‖iteratedFDeriv ℝ k (fun w ↦ φ (a + w)) (S y)‖) :=
        mul_le_mul_of_nonneg_left h_comp (abs_nonneg α)
    _ ≤ |α| * (lam ^ k * ‖iteratedFDeriv ℝ k φ (a + lam • y)‖) := by
        rw [h_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hS_norm k)
            (norm_nonneg _)) (abs_nonneg α)
    _ = |α| * lam ^ k * ‖iteratedFDeriv ℝ k φ (a + lam • y)‖ := by ring

/-- **Euclidean-Ball Korevaar Dichotomy (Interior Maximizer Form)**: for any `C⁴` solution `u` of
the optimal-transport Monge–Ampère equation
`log det (D²u + D_{xx}² c(x, T x)) = log det(-D_{xy}² c) + f - g ∘ T` on `Ω ⊇ closedBall x₀ r`
(`r > 0`) with gradient bound `‖∇ u‖ ≤ δ₀` (`δ₀ > 0`), uniformly positive-definite Kim–McCann
Hessian `W = otKimMcCannHessian u c T` satisfying `m_det ≤ W.det`, nondegenerate mixed Hessian
inverse operator norm `≤ M_mix_inv`, and `C⁴` cost / `C²` density bounds, there exist constants
`K_thr > 0`, `θ ∈ (0, 1]`, and `C₁, C₂ ≥ 0` independent of `u`, `T`, `Ω`, `x₀`, and `δ₀` such
that whenever `K_thr * M_c2 ≤ maxRayleigh (W x₀)`, there exists an interior point
`x_max ∈ ball x₀ r` satisfying `θ * maxRayleigh (W x₀) ≤ maxRayleigh (W x_max)` and
`maxRayleigh (W x_max) / δ₀ ^ 2 ≤ C₁ + C₂ * (maxRayleigh (W x_max)) ^ (3 * n - 1)`. -/
public theorem ot_mongeAmpere_korevaar_ball_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {r m_det M_mix_inv M_c2 M_c3 M_c4 M_f1 M_f2 M_g1 M_g2 : ℝ}
    (hr : 0 < r) (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c2 : 0 ≤ M_c2)
    (hM_c3 : 0 ≤ M_c3) (hM_c4 : 0 ≤ M_c4) (hM_f1 : 0 ≤ M_f1) (hM_f2 : 0 ≤ M_f2)
    (hM_g1 : 0 ≤ M_g1) (hM_g2 : 0 ≤ M_g2) :
    ∃ K_thr > 0, ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ {δ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {u f g : EuclideanSpace ℝ (Fin n) → ℝ}
        {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      0 < δ₀ → IsOpen Ω → closedBall x₀ r ⊆ Ω →
      ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 T Ω →
      (∀ x ∈ Ω, ContDiffAt ℝ 4 c (x, T x)) →
      ContDiffOn ℝ 2 f Ω → (∀ x ∈ Ω, ContDiffAt ℝ 2 g (T x)) →
      (∀ x ∈ closedBall x₀ r, ‖∇ u x‖ ≤ δ₀) →
      (∀ x ∈ closedBall x₀ r,
        (otKimMcCannHessian u c T x).PosDef ∧ m_det ≤ (otKimMcCannHessian u c T x).det) →
      (∀ x ∈ closedBall x₀ r,
        0 < (-otMixedHessian c x (T x)).det) →
      (∀ x ∈ closedBall x₀ r,
        ∀ v : EuclideanSpace ℝ (Fin n),
          ‖WithLp.toLp 2 ((-otMixedHessian c x (T x))⁻¹ *ᵥ v.ofLp)‖ ≤ M_mix_inv * ‖v‖) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 2 c (x, T x)‖ ≤ M_c2) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 3 c (x, T x)‖ ≤ M_c3) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 4 c (x, T x)‖ ≤ M_c4) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 1 f x‖ ≤ M_f1 ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ M_f2) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 1 g (T x)‖ ≤ M_g1 ∧ ‖iteratedFDeriv ℝ 2 g (T x)‖ ≤ M_g2) →
      (∀ x ∈ Ω, otKimMcCannHessian u c T x = -(otMixedHessian c x (T x)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single j 1))) →
      (∀ x ∈ Ω, Real.log (otKimMcCannHessian u c T x).det =
        Real.log (-otMixedHessian c x (T x)).det + f x - g (T x)) →
      K_thr * M_c2 ≤ maxRayleigh (otKimMcCannHessian u c T x₀) →
      ∃ x_max ∈ ball x₀ r,
        θ * maxRayleigh (otKimMcCannHessian u c T x₀) ≤
          maxRayleigh (otKimMcCannHessian u c T x_max) ∧
        maxRayleigh (otKimMcCannHessian u c T x_max) / δ₀ ^ 2 ≤
          C₁ + C₂ * (maxRayleigh (otKimMcCannHessian u c T x_max)) ^ (3 * n - 1) := by
  let lam : ℝ := (4 / 5 : ℝ) * r
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  obtain ⟨C₁', hC₁', C₂', hC₂', href⟩ := korevaar_ref_ball_dichotomy hn hm_det hM_mix_inv hM_c2
    (mul_nonneg hlam.le hM_c3) (mul_nonneg (sq_nonneg lam) hM_c4)
    (mul_nonneg hlam.le hM_f1) (mul_nonneg (sq_nonneg lam) hM_f2)
    (mul_nonneg hlam.le hM_g1) (mul_nonneg (sq_nonneg lam) hM_g2)
  let K_thr : ℝ := 4 * (n : ℝ) * (23 / 10 : ℝ) ^ (11 * n)
  let θ : ℝ := ((221 / 100 : ℝ)⁻¹) ^ (11 * n)
  have hK_thr_pos : 0 < K_thr := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [K_thr]; positivity
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let C₁ : ℝ := lam⁻¹ ^ 2 * C₁'
  let C₂ : ℝ := lam⁻¹ ^ 2 * C₂'
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (sq_nonneg _) hC₁'
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (sq_nonneg _) hC₂'
  refine ⟨K_thr, hK_thr_pos, θ, hθ_pos, hθ_le, C₁, hC₁_nn, C₂, hC₂_nn, ?_⟩
  intro δ₀ x₀ Ω u f g c T hδ₀ hΩ hΩ_sub hu hT hc hf hg hgrad hW_hyp hM_det hM_inv
    hc2 hc3 hc4 hf_bd hg_bd h_jac h_mae hC3
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ x₀ + lam • y
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.const_smul lam)
  have hφ_cd : ContDiff ℝ ⊤ φ := contDiff_const.add (contDiff_id.const_smul lam)
  have hφ_mem_closed : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      φ y ∈ closedBall x₀ r := fun y hy ↦ by
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_closedBall, dist_eq_norm, show φ y - x₀ = lam • y by simp [φ],
      norm_smul, Real.norm_of_nonneg hlam.le]
    nlinarith [show lam * (5 / 4 : ℝ) = r by dsimp only [lam]; ring]
  have hφ_mem_ball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      φ y ∈ ball x₀ r := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm, show φ y - x₀ = lam • y by simp [φ],
      norm_smul, Real.norm_of_nonneg hlam.le]
    nlinarith [show lam * (5 / 4 : ℝ) = r by dsimp only [lam]; ring]
  let Ω_ref : Set (EuclideanSpace ℝ (Fin n)) := φ ⁻¹' Ω
  have hΩ_ref : IsOpen Ω_ref := hΩ.preimage hφ_cont
  have hΩ_ref_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) ⊆ Ω_ref :=
    fun y hy ↦ hΩ_sub (hφ_mem_closed y hy)
  let δ_ref : ℝ := lam⁻¹ * δ₀
  have hδ_ref : 0 < δ_ref := mul_pos (inv_pos.mpr hlam) hδ₀
  let u_ref : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ lam⁻¹ ^ 2 * u (φ y)
  let c_ref : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ lam⁻¹ ^ 2 * c (x₀ + lam • p.1, lam • p.2)
  let T_ref : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ lam⁻¹ • T (φ y)
  let f_ref : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (φ y)
  let g_ref : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ g (lam • w)
  have hφ_mapsTo : MapsTo φ Ω_ref Ω := fun _ hy ↦ hy
  have hu_ref : ContDiffOn ℝ 4 u_ref Ω_ref :=
    contDiffOn_const.mul (hu.comp (hφ_cd.of_le le_top).contDiffOn hφ_mapsTo)
  have hT_ref : ContDiffOn ℝ 2 T_ref Ω_ref :=
    (hT.comp (hφ_cd.of_le le_top).contDiffOn hφ_mapsTo).const_smul lam⁻¹
  have hc_ref : ∀ y ∈ Ω_ref, ContDiffAt ℝ 4 c_ref (y, T_ref y) := fun y hy ↦ by
    have hp_cd : ContDiffAt ℝ 4
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (x₀ + lam • p.1, lam • p.2)) (y, T_ref y) :=
      (((contDiff_const.add (contDiff_fst.const_smul lam)).prodMk
        (contDiff_snd.const_smul lam)).of_le le_top).contDiffAt
    have hc_at : ContDiffAt ℝ 4 c (x₀ + lam • y, lam • T_ref y) := by
      have hlam_T : lam • T_ref y = T (φ y) := by
        simp [T_ref, smul_smul, hlam.ne']
      rw [hlam_T]
      exact hc (φ y) hy
    exact contDiffAt_const.mul (hc_at.comp (y, T_ref y) hp_cd)
  have hf_ref : ContDiffOn ℝ 2 f_ref Ω_ref :=
    hf.comp (hφ_cd.of_le le_top).contDiffOn hφ_mapsTo
  have hg_ref : ∀ y ∈ Ω_ref, ContDiffAt ℝ 2 g_ref (T_ref y) := fun y hy ↦ by
    have hlam_T : lam • T_ref y = T (φ y) := by simp [T_ref, smul_smul, hlam.ne']
    have hg_at : ContDiffAt ℝ 2 g (lam • T_ref y) := hlam_T ▸ hg (φ y) hy
    exact hg_at.comp (T_ref y) (((contDiff_id.const_smul lam).of_le le_top).contDiffAt)
  let S_id : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hφ_has : ∀ y, HasFDerivAt φ S_id y := fun y ↦
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul lam).const_add x₀
  have hgrad_ref : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      ‖∇ u_ref y‖ ≤ (11 / 10) * δ_ref := fun y hy ↦ by
    have hu_diff : DifferentiableAt ℝ u (φ y) :=
      (hu.contDiffAt (hΩ.mem_nhds (hΩ_sub (hφ_mem_closed y hy)))).differentiableAt
        (by norm_num)
    have hgrad_eq : ∇ u_ref y = lam⁻¹ • ∇ u (φ y) := by
      apply ext_inner_right ℝ; intro v
      have hu_ref_has : HasFDerivAt u_ref
          (lam⁻¹ ^ 2 • ((fderiv ℝ u (φ y)).comp S_id)) y :=
        (hu_diff.hasFDerivAt.comp y (hφ_has y)).const_smul (lam⁻¹ ^ 2)
      rw [inner_gradient_left, hu_ref_has.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, real_inner_smul_left,
        real_inner_smul_right, ← inner_gradient_left, S_id]
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp [hlam_ne]
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
    have hb := mul_le_mul_of_nonneg_left (hgrad (φ y) (hφ_mem_closed y hy))
      (inv_nonneg.mpr hlam.le)
    dsimp only [δ_ref]
    linarith
  have hfderiv_u_ref : ∀ y ∈ Ω_ref, ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ u_ref) y v₁ v₂ = fderiv ℝ (fderiv ℝ u) (φ y) v₁ v₂ :=
    fun y hy v₁ v₂ ↦ by
      have hev : fderiv ℝ u_ref =ᶠ[𝓝 y] fun z ↦ lam⁻¹ • fderiv ℝ u (φ z) := by
        filter_upwards [hΩ_ref.mem_nhds hy] with z hz
        have hu_d : DifferentiableAt ℝ u (φ z) :=
          (hu.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
        have hu_ref_has : HasFDerivAt u_ref
            (lam⁻¹ ^ 2 • ((fderiv ℝ u (φ z)).comp S_id)) z :=
          (hu_d.hasFDerivAt.comp z (hφ_has z)).const_smul (lam⁻¹ ^ 2)
        rw [hu_ref_has.fderiv]
        ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
          id_eq, map_smul, smul_eq_mul, S_id]
        field_simp [hlam.ne']
      rw [hev.fderiv_eq]
      have hu1_d : DifferentiableAt ℝ (fderiv ℝ u) (φ y) :=
        ((hu.contDiffAt (hΩ.mem_nhds hy)).fderiv_right (m := 3) (by norm_num)).differentiableAt
          (by norm_num)
      have h2 : HasFDerivAt (fun z ↦ lam⁻¹ • fderiv ℝ u (φ z))
          (lam⁻¹ • ((fderiv ℝ (fderiv ℝ u) (φ y)).comp S_id)) y :=
        (hu1_d.hasFDerivAt.comp y (hφ_has y)).const_smul lam⁻¹
      rw [h2.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
        id_eq, map_smul, smul_eq_mul, S_id]
      field_simp [hlam.ne']
  have hfderiv_c_ref_xx : ∀ y ∈ Ω_ref, ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ (fun z ↦ c_ref (z, T_ref y))) y (eB i) (eB j) =
        fderiv ℝ (fderiv ℝ (fun w ↦ c (w, T (φ y)))) (φ y) (eB i) (eB j) :=
    fun y hy i j ↦ by
      have hlam_T : lam • T_ref y = T (φ y) := by simp [T_ref, smul_smul, hlam.ne']
      have hc_at : ContDiffAt ℝ 4 (fun w ↦ c (w, T (φ y))) (φ y) :=
        (hc (φ y) hy).comp (φ y) ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffAt
      have hev : fderiv ℝ (fun z ↦ c_ref (z, T_ref y)) =ᶠ[𝓝 y]
          fun z ↦ lam⁻¹ • fderiv ℝ (fun w ↦ c (w, T (φ y))) (φ z) := by
        filter_upwards [hφ_cont.continuousAt.eventually (hc_at.eventually (by norm_num))]
          with z hz
        have hc_d : DifferentiableAt ℝ (fun w ↦ c (w, T (φ y))) (φ z) :=
          hz.differentiableAt (by norm_num)
        have hc_ref_has : HasFDerivAt (fun z' ↦ c_ref (z', T_ref y))
            (lam⁻¹ ^ 2 • ((fderiv ℝ (fun w ↦ c (w, T (φ y))) (φ z)).comp S_id)) z := by
          have h0 := (hc_d.hasFDerivAt.comp z (hφ_has z)).const_smul (lam⁻¹ ^ 2)
          convert h0 using 1
          funext z'; simp [c_ref, φ, hlam_T]
        rw [hc_ref_has.fderiv]
        ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
          id_eq, map_smul, smul_eq_mul, S_id]
        field_simp [hlam.ne']
      rw [hev.fderiv_eq]
      have hc1_d : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ c (w, T (φ y)))) (φ y) :=
        (hc_at.fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num)
      have h2 : HasFDerivAt (fun z ↦ lam⁻¹ • fderiv ℝ (fun w ↦ c (w, T (φ y))) (φ z))
          (lam⁻¹ • ((fderiv ℝ (fderiv ℝ (fun w ↦ c (w, T (φ y)))) (φ y)).comp S_id)) y :=
        (hc1_d.hasFDerivAt.comp y (hφ_has y)).const_smul lam⁻¹
      rw [h2.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
        id_eq, map_smul, smul_eq_mul, S_id]
      field_simp [hlam.ne']
  have hW_ref_eq : ∀ y ∈ Ω_ref,
      otKimMcCannHessian u_ref c_ref T_ref y = otKimMcCannHessian u c T (φ y) :=
    fun y hy ↦ by
      ext i j
      rw [otKimMcCannHessian_apply, otKimMcCannHessian_apply, hfderiv_u_ref y hy,
        hfderiv_c_ref_xx y hy]
  have hM_ref_eq : ∀ y ∈ Ω_ref,
      otMixedHessian c_ref y (T_ref y) = otMixedHessian c (φ y) (T (φ y)) :=
    fun y hy ↦ by
      have hc_at : ContDiffAt ℝ 4 c (φ y, T (φ y)) := hc (φ y) hy
      have hlam_T : lam • T_ref y = T (φ y) := by simp [T_ref, smul_smul, hlam.ne']
      ext i s
      rw [otMixedHessian_apply, otMixedHessian_apply]
      have hev : (fun w ↦ fderiv ℝ (fun z ↦ c_ref (z, w)) y (eB i)) =ᶠ[𝓝 (T_ref y)]
          fun w ↦ lam⁻¹ * fderiv ℝ (fun z' ↦ c (z', lam • w)) (φ y) (eB i) := by
        have hcont_p : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (φ y, lam • w))
            (T_ref y) :=
          continuousAt_const.prodMk (continuous_id.continuousAt.const_smul lam)
        have hev_c : ∀ᶠ w in 𝓝 (T_ref y),
            DifferentiableAt ℝ (fun z' ↦ c (z', lam • w)) (φ y) := by
          have hev4 := hcont_p.eventually ((hlam_T ▸ hc_at).eventually (by norm_num))
          filter_upwards [hev4] with w hw
          have hw' : ContDiffAt ℝ 4 c (φ y, lam • w) := hw
          exact (hw'.comp (φ y)
            ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffAt).differentiableAt
            (by norm_num)
        filter_upwards [hev_c] with w hw
        have hc_ref_has : HasFDerivAt (fun z ↦ c_ref (z, w))
            (lam⁻¹ ^ 2 • ((fderiv ℝ (fun z' ↦ c (z', lam • w)) (φ y)).comp S_id)) y :=
          (hw.hasFDerivAt.comp y (hφ_has y)).const_smul (lam⁻¹ ^ 2)
        rw [hc_ref_has.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
          id_eq, map_smul, smul_eq_mul, S_id]
        field_simp [hlam.ne']
      rw [hev.fderiv_eq]
      have h_in_c : DifferentiableAt ℝ (fun w' ↦ fderiv ℝ (fun z' ↦ c (z', w')) (φ y) (eB i))
          (T (φ y)) := by
        have h1 : (fun w' ↦ fderiv ℝ (fun z' ↦ c (z', w')) (φ y) (eB i)) =ᶠ[𝓝 (T (φ y))]
            fun w' ↦ fderiv ℝ c (φ y, w') (eB i, 0) := by
          have hev_w : ∀ᶠ w' in 𝓝 (T (φ y)), ContDiffAt ℝ 4 c (φ y, w') :=
            (continuousAt_const.prodMk continuousAt_id).eventually
              (hc_at.eventually (by norm_num))
          filter_upwards [hev_w] with w' hw'
          have hd := (hw'.differentiableAt (by norm_num)).hasFDerivAt
          have hpair : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, w'))
              ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) (φ y) :=
            (hasFDerivAt_id (𝕜 := ℝ) (φ y)).prodMk (hasFDerivAt_const w' (φ y))
          have hcomp := hd.comp (φ y) hpair
          have hfd : fderiv ℝ (fun z' ↦ c (z', w')) (φ y) =
              (fderiv ℝ c (φ y, w')).comp
                ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) :=
            hcomp.fderiv
          rw [hfd]; rfl
        rw [h1.differentiableAt_iff]
        have hd_c : ContDiffAt ℝ 3 (fderiv ℝ c) (φ y, T (φ y)) :=
          hc_at.fderiv_right (m := 3) (by norm_num)
        exact ((hd_c.comp (T (φ y))
          ((contDiff_const.prodMk contDiff_id).of_le le_top).contDiffAt).clm_apply
          contDiffAt_const).differentiableAt (by norm_num)
      have h_smul_has : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ lam • w)
          S_id (T_ref y) :=
        (hasFDerivAt_id (𝕜 := ℝ) (T_ref y)).const_smul lam
      have h_diff_w : HasFDerivAt
          (fun w ↦ lam⁻¹ * fderiv ℝ (fun z' ↦ c (z', lam • w)) (φ y) (eB i))
          (lam⁻¹ • ((fderiv ℝ (fun w' ↦ fderiv ℝ (fun z' ↦ c (z', w')) (φ y) (eB i))
            (T (φ y))).comp S_id)) (T_ref y) := by
        have h0 : HasFDerivAt (fun w' ↦ fderiv ℝ (fun z' ↦ c (z', w')) (φ y) (eB i))
            (fderiv ℝ (fun w' ↦ fderiv ℝ (fun z' ↦ c (z', w')) (φ y) (eB i)) (T (φ y)))
            (lam • T_ref y) := hlam_T ▸ h_in_c.hasFDerivAt
        exact (h0.comp (T_ref y) h_smul_has).const_smul lam⁻¹
      rw [h_diff_w.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
        id_eq, map_smul, smul_eq_mul, S_id]
      field_simp [hlam.ne']
  have hDT_ref_eq : ∀ y ∈ Ω_ref,
      Matrix.of (fun s j ↦ fderiv ℝ (fun z ↦ T_ref z s) y (eB j)) =
        Matrix.of (fun s j ↦ fderiv ℝ (fun w ↦ T w s) (φ y) (eB j)) := fun y hy ↦ by
    have hT_d : DifferentiableAt ℝ T (φ y) :=
      (hT.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
    have hT_ref_has : HasFDerivAt T_ref
        (lam⁻¹ • ((fderiv ℝ T (φ y)).comp S_id)) y :=
      (hT_d.hasFDerivAt.comp y (hφ_has y)).const_smul lam⁻¹
    ext s j
    rw [Matrix.of_apply, Matrix.of_apply]
    have h1 : fderiv ℝ (fun z ↦ T_ref z s) y (eB j) = (fderiv ℝ T_ref y (eB j)) s :=
      DifferentiableAt.fderiv_piLp_apply hT_ref_has.differentiableAt s (eB j)
    have h2 : fderiv ℝ (fun w ↦ T w s) (φ y) (eB j) = (fderiv ℝ T (φ y) (eB j)) s :=
      DifferentiableAt.fderiv_piLp_apply hT_d s (eB j)
    rw [h1, h2, hT_ref_has.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
      id_eq, map_smul, PiLp.smul_apply, smul_eq_mul, S_id]
    field_simp [hlam.ne']
  have hW_ref_hyp : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      (otKimMcCannHessian u_ref c_ref T_ref y).PosDef ∧
        m_det ≤ (otKimMcCannHessian u_ref c_ref T_ref y).det :=
    fun y hy ↦ by rw [hW_ref_eq y (hΩ_ref_sub hy)]; exact hW_hyp (φ y) (hφ_mem_closed y hy)
  have hM_ref_det : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      0 < (-otMixedHessian c_ref y (T_ref y)).det := fun y hy ↦ by
    rw [hM_ref_eq y (hΩ_ref_sub hy)]; exact hM_det (φ y) (hφ_mem_closed y hy)
  have hM_ref_inv : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      ∀ v : EuclideanSpace ℝ (Fin n),
        ‖WithLp.toLp 2 ((-otMixedHessian c_ref y (T_ref y))⁻¹ *ᵥ v.ofLp)‖ ≤ M_mix_inv * ‖v‖ :=
    fun y hy v ↦ by rw [hM_ref_eq y (hΩ_ref_sub hy)]; exact hM_inv (φ y) (hφ_mem_closed y hy) v
  have hc_ref_bd : ∀ (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 4) (M : ℝ),
      (∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ k c (x, T x)‖ ≤ M) →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
        ‖iteratedFDeriv ℝ k c_ref (y, T_ref y)‖ ≤ lam⁻¹ ^ 2 * lam ^ k * M :=
    fun k hk M hM y hy ↦ by
      have hlam_T : lam • T_ref y = T (φ y) := by simp [T_ref, smul_smul, hlam.ne']
      have hc_ref_fun : c_ref = fun p ↦ (lam⁻¹ ^ 2) * c ((x₀, 0) + lam • p) :=
        funext fun p ↦ by dsimp only [c_ref]; congr 2; ext <;> simp
      rw [hc_ref_fun]
      have hpt : (x₀, (0 : EuclideanSpace ℝ (Fin n))) + lam • (y, T_ref y) =
          (φ y, T (φ y)) := by
        ext <;> simp [φ, hlam_T]
      have hc_at : ContDiffAt ℝ k c
          ((x₀, (0 : EuclideanSpace ℝ (Fin n))) + lam • (y, T_ref y)) := by
        rw [hpt]
        exact (hc (φ y) (hΩ_sub (hφ_mem_closed y hy))).of_le hk
      have hbd := norm_iteratedFDeriv_const_smul_comp_add_smul
        (x₀, (0 : EuclideanSpace ℝ (Fin n))) (α := lam⁻¹ ^ 2) hlam hc_at
      rw [hpt, abs_of_nonneg (sq_nonneg _)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left (hM (φ y) (hφ_mem_closed y hy)) (by positivity))
  have hc_ref2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      ‖iteratedFDeriv ℝ 2 c_ref (y, T_ref y)‖ ≤ M_c2 := fun y hy ↦
    (hc_ref_bd 2 (by norm_num) M_c2 hc2 y hy).trans_eq (by field_simp [hlam.ne'])
  have hc_ref3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      ‖iteratedFDeriv ℝ 3 c_ref (y, T_ref y)‖ ≤ lam * M_c3 := fun y hy ↦
    (hc_ref_bd 3 (by norm_num) M_c3 hc3 y hy).trans_eq (by field_simp [hlam.ne'])
  have hc_ref4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      ‖iteratedFDeriv ℝ 4 c_ref (y, T_ref y)‖ ≤ lam ^ 2 * M_c4 := fun y hy ↦
    (hc_ref_bd 4 le_rfl M_c4 hc4 y hy).trans_eq (by field_simp [hlam.ne'])
  have hf_ref_bd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      ‖iteratedFDeriv ℝ 1 f_ref y‖ ≤ lam * M_f1 ∧
        ‖iteratedFDeriv ℝ 2 f_ref y‖ ≤ lam ^ 2 * M_f2 := fun y hy ↦ by
    have hf_ref_eq : f_ref = fun z ↦ (1 : ℝ) * f (x₀ + lam • z) :=
      funext fun _ ↦ (one_mul _).symm
    have hf_at : ContDiffAt ℝ 2 f (x₀ + lam • y) :=
      hf.contDiffAt (hΩ.mem_nhds (hΩ_sub (hφ_mem_closed y hy)))
    refine ⟨?_, ?_⟩
    · have h1 := norm_iteratedFDeriv_const_smul_comp_add_smul x₀ hlam (α := (1 : ℝ)) (k := 1)
        (hf_at.of_le (by norm_num))
      rw [← hf_ref_eq, abs_one, one_mul, pow_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hf_bd (φ y) (hφ_mem_closed y hy)).1 hlam.le)
    · have h2 := norm_iteratedFDeriv_const_smul_comp_add_smul x₀ hlam (α := (1 : ℝ)) (k := 2)
        hf_at
      rw [← hf_ref_eq, abs_one, one_mul] at h2
      exact h2.trans
        (mul_le_mul_of_nonneg_left (hf_bd (φ y) (hφ_mem_closed y hy)).2 (sq_nonneg _))
  have hg_ref_bd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4),
      ‖iteratedFDeriv ℝ 1 g_ref (T_ref y)‖ ≤ lam * M_g1 ∧
        ‖iteratedFDeriv ℝ 2 g_ref (T_ref y)‖ ≤ lam ^ 2 * M_g2 := fun y hy ↦ by
    have hlam_T : lam • T_ref y = T (φ y) := by simp [T_ref, smul_smul, hlam.ne']
    have hg_ref_eq : g_ref = fun w ↦ (1 : ℝ) * g (0 + lam • w) := by
      funext w; simp [g_ref]
    have hg_at : ContDiffAt ℝ 2 g ((0 : EuclideanSpace ℝ (Fin n)) + lam • T_ref y) := by
      rw [zero_add, hlam_T]
      exact hg (φ y) (hΩ_sub (hφ_mem_closed y hy))
    refine ⟨?_, ?_⟩
    · have h1 := norm_iteratedFDeriv_const_smul_comp_add_smul (0 : EuclideanSpace ℝ (Fin n))
        hlam (α := (1 : ℝ)) (k := 1) (hg_at.of_le (by norm_num))
      rw [← hg_ref_eq, zero_add, hlam_T, abs_one, one_mul, pow_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hg_bd (φ y) (hφ_mem_closed y hy)).1 hlam.le)
    · have h2 := norm_iteratedFDeriv_const_smul_comp_add_smul (0 : EuclideanSpace ℝ (Fin n))
        hlam (α := (1 : ℝ)) (k := 2) hg_at
      rw [← hg_ref_eq, zero_add, hlam_T, abs_one, one_mul] at h2
      exact h2.trans
        (mul_le_mul_of_nonneg_left (hg_bd (φ y) (hφ_mem_closed y hy)).2 (sq_nonneg _))
  have h_jac_ref : ∀ y ∈ Ω_ref,
      otKimMcCannHessian u_ref c_ref T_ref y = -(otMixedHessian c_ref y (T_ref y)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun z ↦ T_ref z s) y (EuclideanSpace.single j 1)) :=
    fun y hy ↦ by
      rw [hW_ref_eq y hy, hM_ref_eq y hy, hDT_ref_eq y hy]
      exact h_jac (φ y) hy
  have h_mae_ref : ∀ y ∈ Ω_ref, Real.log (otKimMcCannHessian u_ref c_ref T_ref y).det =
      Real.log (-otMixedHessian c_ref y (T_ref y)).det + f_ref y - g_ref (T_ref y) :=
    fun y hy ↦ by
      have hlam_T : lam • T_ref y = T (φ y) := by simp [T_ref, smul_smul, hlam.ne']
      rw [hW_ref_eq y hy, hM_ref_eq y hy]
      change Real.log (otKimMcCannHessian u c T (φ y)).det =
        Real.log (-otMixedHessian c (φ y) (T (φ y))).det + f (φ y) - g (lam • T_ref y)
      rw [hlam_T]
      exact h_mae (φ y) hy
  have hC3_ref : 4 * (n : ℝ) * (23 / 10 : ℝ) ^ (11 * n) * M_c2 ≤
      maxRayleigh (otKimMcCannHessian u_ref c_ref T_ref 0) := by
    have h0 : φ 0 = x₀ := by simp [φ]
    rw [hW_ref_eq 0 (hΩ_ref_sub (mem_closedBall_self (by norm_num))), h0]
    exact hC3
  obtain ⟨y_max, hy_max_ball, hratio, hstep⟩ := href hδ_ref hΩ_ref hΩ_ref_sub hu_ref hT_ref
    hc_ref hf_ref hg_ref hgrad_ref hW_ref_hyp hM_ref_det hM_ref_inv hc_ref2 hc_ref3 hc_ref4
    hf_ref_bd hg_ref_bd h_jac_ref h_mae_ref hC3_ref
  have hW_ref_0 : otKimMcCannHessian u_ref c_ref T_ref 0 = otKimMcCannHessian u c T x₀ := by
    have h0 : φ 0 = x₀ := by simp [φ]
    rw [hW_ref_eq 0 (hΩ_ref_sub (mem_closedBall_self (by norm_num))), h0]
  have hW_ref_max :
      otKimMcCannHessian u_ref c_ref T_ref y_max = otKimMcCannHessian u c T (φ y_max) :=
    hW_ref_eq y_max (hΩ_ref_sub (ball_subset_closedBall hy_max_ball))
  rw [hW_ref_0, hW_ref_max] at hratio
  rw [hW_ref_max] at hstep
  refine ⟨φ y_max, hφ_mem_ball y_max hy_max_ball, hratio, ?_⟩
  have hdiv : maxRayleigh (otKimMcCannHessian u c T (φ y_max)) / δ_ref ^ 2 =
      lam ^ 2 * (maxRayleigh (otKimMcCannHessian u c T (φ y_max)) / δ₀ ^ 2) := by
    dsimp only [δ_ref]; rw [mul_pow, inv_pow]; field_simp [hlam.ne']
  rw [hdiv] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg lam⁻¹)
  have hlhs : lam⁻¹ ^ 2 *
      (lam ^ 2 * (maxRayleigh (otKimMcCannHessian u c T (φ y_max)) / δ₀ ^ 2)) =
      maxRayleigh (otKimMcCannHessian u c T (φ y_max)) / δ₀ ^ 2 := by
    field_simp [hlam.ne']
  rw [hlhs] at hmul
  refine hmul.trans_eq ?_
  dsimp only [C₁, C₂]; ring

/-- **Euclidean-Ball Korevaar Dichotomy (Center-Maximizer Form)**: if in addition
`maxRayleigh (W x)` attains its maximum on `closedBall x₀ r` at the center `x₀`, then
`maxRayleigh (W x₀) / δ₀ ^ 2 ≤ C₁ + C₂ * (maxRayleigh (W x₀)) ^ (3 * n - 1)` for constants
`K_thr > 0` and `C₁, C₂ ≥ 0` independent of `u`, `T`, `Ω`, `x₀`, and `δ₀`. -/
public theorem ot_mongeAmpere_korevaar_ball_maximizer_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {r m_det M_mix_inv M_c2 M_c3 M_c4 M_f1 M_f2 M_g1 M_g2 : ℝ}
    (hr : 0 < r) (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c2 : 0 ≤ M_c2)
    (hM_c3 : 0 ≤ M_c3) (hM_c4 : 0 ≤ M_c4) (hM_f1 : 0 ≤ M_f1) (hM_f2 : 0 ≤ M_f2)
    (hM_g1 : 0 ≤ M_g1) (hM_g2 : 0 ≤ M_g2) :
    ∃ K_thr > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ {δ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {u f g : EuclideanSpace ℝ (Fin n) → ℝ}
        {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      0 < δ₀ → IsOpen Ω → closedBall x₀ r ⊆ Ω →
      ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 T Ω →
      (∀ x ∈ Ω, ContDiffAt ℝ 4 c (x, T x)) →
      ContDiffOn ℝ 2 f Ω → (∀ x ∈ Ω, ContDiffAt ℝ 2 g (T x)) →
      (∀ x ∈ closedBall x₀ r, ‖∇ u x‖ ≤ δ₀) →
      (∀ x ∈ closedBall x₀ r,
        (otKimMcCannHessian u c T x).PosDef ∧ m_det ≤ (otKimMcCannHessian u c T x).det) →
      (∀ x ∈ closedBall x₀ r,
        0 < (-otMixedHessian c x (T x)).det) →
      (∀ x ∈ closedBall x₀ r,
        ∀ v : EuclideanSpace ℝ (Fin n),
          ‖WithLp.toLp 2 ((-otMixedHessian c x (T x))⁻¹ *ᵥ v.ofLp)‖ ≤ M_mix_inv * ‖v‖) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 2 c (x, T x)‖ ≤ M_c2) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 3 c (x, T x)‖ ≤ M_c3) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 4 c (x, T x)‖ ≤ M_c4) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 1 f x‖ ≤ M_f1 ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ M_f2) →
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 1 g (T x)‖ ≤ M_g1 ∧ ‖iteratedFDeriv ℝ 2 g (T x)‖ ≤ M_g2) →
      (∀ x ∈ Ω, otKimMcCannHessian u c T x = -(otMixedHessian c x (T x)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single j 1))) →
      (∀ x ∈ Ω, Real.log (otKimMcCannHessian u c T x).det =
        Real.log (-otMixedHessian c x (T x)).det + f x - g (T x)) →
      K_thr * M_c2 ≤ maxRayleigh (otKimMcCannHessian u c T x₀) →
      (∀ x ∈ closedBall x₀ r,
        maxRayleigh (otKimMcCannHessian u c T x) ≤
          maxRayleigh (otKimMcCannHessian u c T x₀)) →
      maxRayleigh (otKimMcCannHessian u c T x₀) / δ₀ ^ 2 ≤
        C₁ + C₂ * (maxRayleigh (otKimMcCannHessian u c T x₀)) ^ (3 * n - 1) := by
  obtain ⟨K_thr, hK_thr, θ, hθ_pos, _, C₁', hC₁', C₂', hC₂', hdich⟩ :=
    ot_mongeAmpere_korevaar_ball_dichotomy hn hr hm_det hM_mix_inv hM_c2 hM_c3 hM_c4
      hM_f1 hM_f2 hM_g1 hM_g2
  refine ⟨K_thr, hK_thr, θ⁻¹ * C₁', mul_nonneg (inv_nonneg.mpr hθ_pos.le) hC₁',
    θ⁻¹ * C₂', mul_nonneg (inv_nonneg.mpr hθ_pos.le) hC₂', ?_⟩
  intro δ₀ x₀ Ω u f g c T hδ₀ hΩ hΩ_sub hu hT hc hf hg hgrad hW_hyp hM_det hM_inv
    hc2 hc3 hc4 hf_bd hg_bd h_jac h_mae hC3 hmax0
  obtain ⟨x_max, hx_ball, hratio, hstep⟩ := hdich hδ₀ hΩ hΩ_sub hu hT hc hf hg hgrad hW_hyp
    hM_det hM_inv hc2 hc3 hc4 hf_bd hg_bd h_jac h_mae hC3
  have hx_K : x_max ∈ closedBall x₀ r := ball_subset_closedBall hx_ball
  have hW_max_nn : 0 ≤ maxRayleigh (otKimMcCannHessian u c T x_max) :=
    (maxRayleigh_pos hn (hW_hyp x_max hx_K).1).le
  have hΛ0_le : maxRayleigh (otKimMcCannHessian u c T x₀) ≤
      θ⁻¹ * maxRayleigh (otKimMcCannHessian u c T x_max) := by
    have hm := mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hθ_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul] at hm
  have hdiv : maxRayleigh (otKimMcCannHessian u c T x₀) / δ₀ ^ 2 ≤
      θ⁻¹ * (maxRayleigh (otKimMcCannHessian u c T x_max) / δ₀ ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hΛ0_le (sq_nonneg δ₀)
  have hpow : (maxRayleigh (otKimMcCannHessian u c T x_max)) ^ (3 * n - 1) ≤
      (maxRayleigh (otKimMcCannHessian u c T x₀)) ^ (3 * n - 1) :=
    pow_le_pow_left₀ hW_max_nn (hmax0 x_max hx_K) (3 * n - 1)
  have h1 := hdiv.trans (mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hθ_pos.le))
  have h2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (inv_nonneg.mpr hθ_pos.le) hC₂')
  nlinarith

end GeneralBall

section NonVacuityAndSharpness

private lemma quad_cost_inner_fderiv {n : ℕ} (x y v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ -⟪z, y⟫_ℝ) x v = -⟪v, y⟫_ℝ := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ -⟪z, y⟫_ℝ) (-(innerSL ℝ y)) x := by
    have hd := ((innerSL ℝ y).hasFDerivAt (x := x)).neg
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [real_inner_comm]
  rw [h1.fderiv]; simp [innerSL_apply_apply, real_inner_comm]

private lemma quad_cost_mixed_hessian {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    otMixedHessian (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ -⟪p.1, p.2⟫_ℝ)
      x y = (-1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i s
  rw [otMixedHessian_apply]
  have h1 : (fun w : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (fun z ↦ -⟪z, w⟫_ℝ) x (EuclideanSpace.single i 1)) =
      fun w ↦ -⟪EuclideanSpace.single i 1, w⟫_ℝ :=
    funext fun w ↦ quad_cost_inner_fderiv x w (EuclideanSpace.single i 1)
  rw [h1]
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -⟪EuclideanSpace.single i 1, w⟫_ℝ)
      (-(innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))) y :=
    ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt (x := y)).neg
  rw [hd.fderiv]
  simp only [neg_apply, innerSL_apply_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [EuclideanSpace.inner_single_left]; simp

private lemma quad_potential_grad {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left]
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _))) x :=
    ((hasFDerivAt_id x).norm_sq).const_smul (1 / 2 : ℝ)
  rw [hd.fderiv]
  simp

private lemma quad_potential_hessian {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
  have hev : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
      fun z ↦ innerSL ℝ z := funext fun z ↦ by
    ext v
    have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
        ((1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ _))) z :=
      ((hasFDerivAt_id z).norm_sq).const_smul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp
  rw [hev]
  have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ z)
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))) x :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt
  rw [hd2.fderiv]
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
    if i = j then 1 else 0
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]

/-- Non-vacuity and gradient-bound sharpness sanity check in arbitrary dimension `n ≥ 1` and
radius `r > 0`: the quadratic model `u x = (α / 2) * ‖x‖ ^ 2`, `c (x, y) = -⟪x, y⟫_ℝ`,
`T x = α • x`, `f = 0`, `g y = -(n : ℝ) * Real.log α` with `α ≥ max 1 (2 * K_thr)` satisfies
every hypothesis of `ot_mongeAmpere_korevaar_ball_maximizer_dichotomy`, while omitting the
gradient bound `‖∇ u x‖ ≤ δ₀` allows arbitrarily small `δ₀ > 0` breaking the polynomial bound. -/
example {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ K_thr > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∃ (δ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (u f g : EuclideanSpace ℝ (Fin n) → ℝ)
        (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
        (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < δ₀ ∧ IsOpen Ω ∧ closedBall x₀ r ⊆ Ω ∧
      ContDiffOn ℝ 4 u Ω ∧ ContDiffOn ℝ 2 T Ω ∧
      (∀ x ∈ Ω, ContDiffAt ℝ 4 c (x, T x)) ∧
      ContDiffOn ℝ 2 f Ω ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 g (T x)) ∧
      (∀ x ∈ closedBall x₀ r, ‖∇ u x‖ ≤ δ₀) ∧
      (∀ x ∈ closedBall x₀ r,
        (otKimMcCannHessian u c T x).PosDef ∧ 1 ≤ (otKimMcCannHessian u c T x).det) ∧
      (∀ x ∈ closedBall x₀ r, 0 < (-otMixedHessian c x (T x)).det) ∧
      (∀ x ∈ closedBall x₀ r, ∀ v : EuclideanSpace ℝ (Fin n),
        ‖WithLp.toLp 2 ((-otMixedHessian c x (T x))⁻¹ *ᵥ v.ofLp)‖ ≤ 1 * ‖v‖) ∧
      (∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ 2 c (x, T x)‖ ≤ 2) ∧
      (∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ 3 c (x, T x)‖ ≤ 0) ∧
      (∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ 4 c (x, T x)‖ ≤ 0) ∧
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 1 f x‖ ≤ 0 ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ 0) ∧
      (∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 1 g (T x)‖ ≤ 0 ∧ ‖iteratedFDeriv ℝ 2 g (T x)‖ ≤ 0) ∧
      (∀ x ∈ Ω, otKimMcCannHessian u c T x = -(otMixedHessian c x (T x)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single j 1))) ∧
      (∀ x ∈ Ω, Real.log (otKimMcCannHessian u c T x).det =
        Real.log (-otMixedHessian c x (T x)).det + f x - g (T x)) ∧
      K_thr * 2 ≤ maxRayleigh (otKimMcCannHessian u c T x₀) ∧
      (∀ x ∈ closedBall x₀ r,
        maxRayleigh (otKimMcCannHessian u c T x) ≤
          maxRayleigh (otKimMcCannHessian u c T x₀)) ∧
      (maxRayleigh (otKimMcCannHessian u c T x₀) / δ₀ ^ 2 ≤
        C₁ + C₂ * (maxRayleigh (otKimMcCannHessian u c T x₀)) ^ (3 * n - 1)) ∧
      (∃ δ_bad : ℝ, 0 < δ_bad ∧
        ¬ (maxRayleigh (otKimMcCannHessian u c T x₀) / δ_bad ^ 2 ≤
          C₁ + C₂ * (maxRayleigh (otKimMcCannHessian u c T x₀)) ^ (3 * n - 1))) := by
  obtain ⟨K_thr, hK_thr, C₁, hC₁, C₂, hC₂, hdich⟩ :=
    ot_mongeAmpere_korevaar_ball_maximizer_dichotomy (n := n) hn (r := r) (m_det := 1)
      (M_mix_inv := 1) (M_c2 := 2) (M_c3 := 0) (M_c4 := 0) (M_f1 := 0) (M_f2 := 0)
      (M_g1 := 0) (M_g2 := 0) hr zero_lt_one zero_le_one (by norm_num) le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl
  let α : ℝ := max 1 (2 * K_thr)
  have hα_ge1 : 1 ≤ α := le_max_left _ _
  have hα_geK : K_thr * 2 ≤ α := by
    have := le_max_right 1 (2 * K_thr)
    linarith
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ α * ((1 / 2 : ℝ) * ‖x‖ ^ 2)
  let c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ -⟪p.1, p.2⟫_ℝ
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ α • x
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ -(n : ℝ) * Real.log α
  let δ₀ : ℝ := α * r
  have hδ₀ : 0 < δ₀ := mul_pos hα_pos hr
  have hu_cd : ContDiffOn ℝ 4 u Set.univ :=
    (contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffOn
  have hT_cd : ContDiffOn ℝ 2 T Set.univ := (contDiff_id.const_smul α).contDiffOn
  have hc_cd : ContDiff ℝ ⊤ c :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).contDiff.neg
  have hf_cd : ContDiffOn ℝ 2 f Set.univ := contDiff_const.contDiffOn
  have hg_cd : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), ContDiffAt ℝ 2 g (T x) :=
    fun _ _ ↦ contDiffAt_const
  have hgrad : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ‖∇ u x‖ ≤ δ₀ := fun x hx ↦ by
    have hgrad_eq : ∇ u x = α • x := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left]
      have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
          ((1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _))) x :=
        ((hasFDerivAt_id x).norm_sq).const_smul (1 / 2 : ℝ)
      change (fderiv ℝ (α • fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x) v = _
      rw [(hd.const_smul α).fderiv]
      simp [real_inner_smul_left]
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg hα_pos.le]
    have hx_le : ‖x‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hx
    exact mul_le_mul_of_nonneg_left hx_le hα_pos.le
  have hW_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      otKimMcCannHessian u c T x = α • (1 : Matrix (Fin n) (Fin n) ℝ) := fun x ↦ by
    ext i j
    rw [otKimMcCannHessian_apply]
    have hcz : fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ -⟪z, T x⟫_ℝ)) x = 0 := by
      have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ -⟪z, T x⟫_ℝ) =
          fun _ ↦ -(innerSL ℝ (T x)) := funext fun z ↦ by
        have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -⟪w, T x⟫_ℝ)
            (-(innerSL ℝ (T x))) z := by
          have hd0 := ((innerSL ℝ (T x)).hasFDerivAt (x := z)).neg
          refine hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
          simp [real_inner_comm]
        exact hd.fderiv
      rw [h1]
      change fderiv ℝ (Function.const _ (-(innerSL ℝ (T x)))) x = 0
      rw [fderiv_const]; rfl
    have hu_d2 : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = if i = j then α else 0 := by
      have hq_cd : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) :=
        (contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top
      have hev : fderiv ℝ u = fun z ↦ α • fderiv ℝ
          (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z := funext fun z ↦ by
        have hd0 : DifferentiableAt ℝ
            (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z :=
          hq_cd.contDiffAt.differentiableAt (by norm_num)
        change fderiv ℝ (α • fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = _
        exact (hd0.hasFDerivAt.const_smul α).fderiv
      rw [hev]
      have hd1 : DifferentiableAt ℝ
          (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)) x :=
        (hq_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      change (fderiv ℝ (α • fderiv ℝ
        (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)) x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
      rw [(hd1.hasFDerivAt.const_smul α).fderiv]
      simp only [smul_apply, smul_eq_mul, quad_potential_hessian x i j]
      split_ifs <;> ring
    rw [hu_d2, hcz]
    by_cases hij : i = j <;> simp [hij]
  have hW_pd : ∀ x : EuclideanSpace ℝ (Fin n),
      (otKimMcCannHessian u c T x).PosDef ∧ 1 ≤ (otKimMcCannHessian u c T x).det := fun x ↦ by
    rw [hW_eq x]
    have hpd : (α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
      rw [show α • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ α) by
        ext i j; simp [Matrix.diagonal, Matrix.one_apply], Matrix.posDef_diagonal_iff]
      intro; exact hα_pos
    have hdet : (1 : ℝ) ≤ (α • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact one_le_pow₀ hα_ge1
    exact ⟨hpd, hdet⟩
  have hM_det : ∀ x : EuclideanSpace ℝ (Fin n), 0 < (-otMixedHessian c x (T x)).det := fun x ↦ by
    rw [quad_cost_mixed_hessian x (T x), neg_neg, Matrix.det_one]; exact zero_lt_one
  have hM_inv : ∀ x : EuclideanSpace ℝ (Fin n), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 ((-otMixedHessian c x (T x))⁻¹ *ᵥ v.ofLp)‖ ≤ 1 * ‖v‖ := fun x v ↦ by
    rw [quad_cost_mixed_hessian x (T x), neg_neg, inv_one, Matrix.one_mulVec, one_mul]
  have hc_fderiv : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      fderiv ℝ c p =
        -((innerSL ℝ p.1).comp (ContinuousLinearMap.snd ℝ _ _) +
          (innerSL ℝ p.2).comp (ContinuousLinearMap.fst ℝ _ _)) := fun p ↦ by
    have hb := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt p
    have hfd : fderiv ℝ c p =
        -((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).deriv p) :=
      hb.neg.fderiv
    rw [hfd]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [IsBoundedBilinearMap.deriv, real_inner_comm]
  let B₀ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun p ↦
          -((innerSL ℝ p.1).comp (ContinuousLinearMap.snd ℝ _ _) +
            (innerSL ℝ p.2).comp (ContinuousLinearMap.fst ℝ _ _))
        map_add' := fun p q ↦ ContinuousLinearMap.ext fun v ↦ by
          simp only [Prod.fst_add, Prod.snd_add, neg_apply, add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', innerSL_apply_apply, inner_add_left]
          ring
        map_smul' := fun a p ↦ ContinuousLinearMap.ext fun v ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, neg_apply, add_apply, smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', innerSL_apply_apply, real_inner_smul_left,
            smul_eq_mul, RingHom.id_apply]
          ring }
      2
      (fun p ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        simp only [Real.norm_eq_abs, LinearMap.coe_mk, AddHom.coe_mk, neg_apply,
          add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', innerSL_apply_apply, abs_neg]
        have h1 : |⟪p.1, v.2⟫_ℝ| ≤ ‖p‖ * ‖v‖ :=
          (abs_real_inner_le_norm p.1 v.2).trans
            (mul_le_mul (norm_fst_le p) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
        have h2 : |⟪p.2, v.1⟫_ℝ| ≤ ‖p‖ * ‖v‖ :=
          (abs_real_inner_le_norm p.2 v.1).trans
            (mul_le_mul (norm_snd_le p) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
        calc |⟪p.1, v.2⟫_ℝ + ⟪p.2, v.1⟫_ℝ|
            ≤ |⟪p.1, v.2⟫_ℝ| + |⟪p.2, v.1⟫_ℝ| := abs_add_le _ _
          _ ≤ ‖p‖ * ‖v‖ + ‖p‖ * ‖v‖ := add_le_add h1 h2
          _ = 2 * ‖p‖ * ‖v‖ := by ring)
  have hfc_eq : fderiv ℝ c = fun p ↦ B₀ p := funext hc_fderiv
  have hc2_eq : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∀ m : Fin 2 → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ 2 c q m = B₀ (m 0) (m 1) := fun q m ↦ by
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
    have hfd2 : fderiv ℝ (fderiv ℝ c) q = B₀ := by
      rw [hfc_eq]; exact B₀.hasFDerivAt.fderiv
    rw [hfd2]
    rfl
  have hc2 : ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 c (x, T x)‖ ≤ 2 := fun x ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 2) fun m ↦ ?_
    rw [hc2_eq (x, T x) m]
    have hnorm : ‖B₀ (m 0) (m 1)‖ ≤ ‖B₀‖ * ‖m 0‖ * ‖m 1‖ :=
      (B₀ (m 0)).le_opNorm (m 1) |>.trans
        (mul_le_mul_of_nonneg_right (B₀.le_opNorm (m 0)) (norm_nonneg _))
    have hB0 : ‖B₀‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
    calc ‖B₀ (m 0) (m 1)‖
        ≤ ‖B₀‖ * ‖m 0‖ * ‖m 1‖ := hnorm
      _ ≤ 2 * ‖m 0‖ * ‖m 1‖ := by gcongr
      _ = 2 * ∏ i : Fin 2, ‖m i‖ := by simp [Fin.prod_univ_two, mul_assoc]
  have hc3_zero : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ 3 c p = 0 := fun p ↦ by
    have h3 : fderiv ℝ (fun q ↦ iteratedFDeriv ℝ 2 c q) p = 0 := by
      have heq : (fun q ↦ iteratedFDeriv ℝ 2 c q) =
          Function.const _ (iteratedFDeriv ℝ 2 c 0) := by
        funext q; ext m
        dsimp only [Function.const_apply]
        rw [hc2_eq q m, hc2_eq 0 m]
      rw [heq, fderiv_const]; simp
    ext m
    rw [iteratedFDeriv_succ_apply_left, h3]
    simp
  have hc4_zero : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ 4 c p = 0 := fun p ↦ by
    have heq : iteratedFDeriv ℝ 3 c = Function.const _ 0 := funext hc3_zero
    ext m
    rw [iteratedFDeriv_succ_apply_left, heq, fderiv_const]
    simp
  have hc3 : ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 3 c (x, T x)‖ ≤ 0 := fun x ↦ by
    rw [hc3_zero, norm_zero]
  have hc4 : ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 4 c (x, T x)‖ ≤ 0 := fun x ↦ by
    rw [hc4_zero, norm_zero]
  have hf_bd : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ 1 f x‖ ≤ 0 ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ 0 := fun x ↦ by
    simp [f]
  have hg_bd : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ 1 g (T x)‖ ≤ 0 ∧ ‖iteratedFDeriv ℝ 2 g (T x)‖ ≤ 0 := fun x ↦ by
    have hg1 : iteratedFDeriv ℝ 1 g (T x) = 0 :=
      congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) one_ne_zero (-(n : ℝ) * Real.log α)) (T x)
    have hg2 : iteratedFDeriv ℝ 2 g (T x) = 0 :=
      congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (by norm_num : (2 : ℕ) ≠ 0)
        (-(n : ℝ) * Real.log α)) (T x)
    simp only [hg1, hg2, norm_zero, le_refl, and_self]
  have hDT_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      Matrix.of (fun s j ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single j 1)) =
        α • (1 : Matrix (Fin n) (Fin n) ℝ) := fun x ↦ by
    ext s j
    have hT_d : DifferentiableAt ℝ T x :=
      (hT_cd.contDiffAt (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt (by norm_num)
    rw [Matrix.of_apply, DifferentiableAt.fderiv_piLp_apply hT_d s (EuclideanSpace.single j 1)]
    have hT_fderiv : fderiv ℝ T x = α • ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id x).const_smul α).fderiv
    rw [hT_fderiv]
    simp [Matrix.smul_apply, Matrix.one_apply, PiLp.single_apply]
  have h_jac : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      otKimMcCannHessian u c T x = -(otMixedHessian c x (T x)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single j 1)) :=
    fun x _ ↦ by
      rw [hW_eq x, quad_cost_mixed_hessian x (T x), neg_neg, hDT_eq x, one_mul]
  have h_mae : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      Real.log (otKimMcCannHessian u c T x).det =
        Real.log (-otMixedHessian c x (T x)).det + f x - g (T x) := fun x _ ↦ by
    rw [hW_eq x, quad_cost_mixed_hessian x (T x), neg_neg, Matrix.det_one, Real.log_one,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      Real.log_pow]
    simp [f, g]
  have hC3 : K_thr * 2 ≤ maxRayleigh (otKimMcCannHessian u c T 0) := by
    rw [hW_eq 0]
    calc K_thr * 2 ≤ α := hα_geK
      _ = (α • (1 : Matrix (Fin n) (Fin n) ℝ)) ⟨0, hn⟩ ⟨0, hn⟩ := by simp
      _ ≤ maxRayleigh (α • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
        apply_diag_le_maxRayleigh _ ⟨0, hn⟩
  have hmax0 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      maxRayleigh (otKimMcCannHessian u c T x) ≤
        maxRayleigh (otKimMcCannHessian u c T 0) := fun x _ ↦ by
    rw [hW_eq x, hW_eq 0]
  have hbound := hdich (x₀ := (0 : EuclideanSpace ℝ (Fin n))) hδ₀ isOpen_univ (subset_univ _)
    hu_cd hT_cd (fun x _ ↦ (hc_cd.of_le le_top).contDiffAt) hf_cd hg_cd hgrad (fun x _ ↦ hW_pd x)
    (fun x _ ↦ hM_det x) (fun x _ v ↦ hM_inv x v) (fun x _ ↦ hc2 x) (fun x _ ↦ hc3 x)
    (fun x _ ↦ hc4 x) (fun x _ ↦ hf_bd x) (fun x _ ↦ hg_bd x) h_jac h_mae hC3 hmax0
  let M : ℝ := C₁ + C₂ * (maxRayleigh (otKimMcCannHessian u c T 0)) ^ (3 * n - 1) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ maxRayleigh (otKimMcCannHessian u c T 0) :=
      (maxRayleigh_pos hn (hW_pd 0).1).le
    dsimp only [M]; positivity
  let δ_bad : ℝ :=
    Real.sqrt (maxRayleigh (otKimMcCannHessian u c T 0) / (2 * M))
  have hW0_pos : 0 < maxRayleigh (otKimMcCannHessian u c T 0) :=
    maxRayleigh_pos hn (hW_pd 0).1
  have hδ_bad_pos : 0 < δ_bad := by dsimp only [δ_bad]; positivity
  have hδ_bad_sq : δ_bad ^ 2 = maxRayleigh (otKimMcCannHessian u c T 0) / (2 * M) :=
    Real.sq_sqrt (by positivity)
  refine ⟨K_thr, hK_thr, C₁, hC₁, C₂, hC₂, δ₀, 0, Set.univ, u, f, g, c, T,
    hδ₀, isOpen_univ, subset_univ _, hu_cd, hT_cd, (fun x _ ↦ (hc_cd.of_le le_top).contDiffAt),
    hf_cd, hg_cd, hgrad, (fun x _ ↦ hW_pd x), (fun x _ ↦ hM_det x),
    (fun x _ v ↦ hM_inv x v), (fun x _ ↦ hc2 x), (fun x _ ↦ hc3 x), (fun x _ ↦ hc4 x),
    (fun x _ ↦ hf_bd x), (fun x _ ↦ hg_bd x), h_jac, h_mae, hC3, hmax0, hbound,
    ⟨δ_bad, hδ_bad_pos, ?_⟩⟩
  rw [hδ_bad_sq, div_div_cancel₀ hW0_pos.ne']
  dsimp only [M]; linarith

end NonVacuityAndSharpness

end PaperLib.Analysis.PDE.MongeAmpere
