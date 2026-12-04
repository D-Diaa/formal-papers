/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianPotential

import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianApprox
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianBarrier
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianCompactness
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMollify
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianPerron
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianRegularize
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianSubharmonic
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianVague
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianWolff
import PaperLib.Analysis.NonlinearPotentialPDE.PerronSubadditivity

/-!
# $k$-Hessian Dirichlet Existence for Collar-Bounded and Compactly Supported Measures

Establishes existence of weak $k$-Hessian Dirichlet solutions (`TauCeti.PDE.IsKHessianDirichletSol`)
on bounded uniformly $(k - 1)$-convex $C^2$ domains $\Omega \subseteq \mathbb{R}^N$
($1 \le k \le N$) for every finite Borel measure $\nu$ whose restriction to a boundary collar
$\Omega \setminus K$ ($K \subseteq \Omega$ compact) is dominated by a constant multiple of
Lebesgue measure, and in particular for every finite Borel measure compactly supported in $\Omega$.

The proof combines radial mollification (`PaperLib.Analysis.NonlinearPotentialPDE.measureMollify`),
global Perron solving, the Labutin–Phuc–Verbitsky truncated Wolff potential upper bound
(`TauCeti.PDE.le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky`) together with the
Wolff estimates in `PaperLib.Analysis.NonlinearPotentialPDE.KHessianWolff`,
the uniform linear collar barrier (`TauCeti.PDE.perronSol_ge_collar_barrier`), Hörmander
$L^1_{\mathrm{loc}}$ compactness, Trudinger interior Lipschitz equicontinuity with Arzelà–Ascoli
extraction on the collar, mollifier-based collar identification, and Trudinger–Wang measure-limit
transfer.

## Main declarations

* `TauCeti.PDE.exists_kHessianDirichletSol_of_collar_le_smul_volume`
  (`@[megatheorem_corollary]`): Dirichlet existence for finite Borel measures dominated by
  $C_0\,dx$ outside a compact subset $K \subseteq \Omega$.
* `TauCeti.PDE.exists_kHessianDirichletSol_of_compact_support`
  (`@[megatheorem_corollary]`): Dirichlet existence for finite Borel measures compactly supported
  in $\Omega$.
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE

section KHessianCollar

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. standard Lean axioms Collar Equicontinuity and Viscosity Identification Helpers -/

private lemma equicontinuous_on_collar_of_barrier {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {Ψ : E → ℝ} (hΨ_c2 : ContDiff ℝ 2 Ψ)
    (hΨ_zero : ∀ x ∈ frontier Ω, Ψ x = 0)
    (hΨ_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian Ψ x))
    {c_col A : ℝ} (hc_col : 0 < c_col) (hA : 0 < A)
    {hSeq WSeq : ℕ → E → ℝ}
    (hh_nn : ∀ m, ∀ x ∈ Ω, 0 ≤ hSeq m x)
    (hh_le : ∀ m, ∀ x ∈ Ω, -c_col < Ψ x → hSeq m x ≤ kHessianOp k (fun y ↦ A * Ψ y) x)
    (hW_cont : ∀ m, ContinuousOn (WSeq m) (closure Ω))
    (hW_nonpos : ∀ m, ∀ x ∈ closure Ω, WSeq m x ≤ 0)
    (hW_fr : ∀ m, ∀ x ∈ frontier Ω, WSeq m x = 0)
    (hW_lo : ∀ m, ∀ x ∈ closure Ω, -c_col ≤ Ψ x → A * Ψ x ≤ WSeq m x)
    (hW_ball : ∀ m, ∀ x₀ : E, ∀ R : ℝ, 0 < R → closedBall x₀ R ⊆ Ω →
      IsBallKHessianSol k x₀ R (WSeq m) (hSeq m) (WSeq m)) :
    (∃ M : ℝ, ∀ m, ∀ x ∈ {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}, |WSeq m x| ≤ M) ∧
    (∀ x ∈ {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}, ∀ ε > 0, ∃ δ > 0,
      ∀ m, ∀ y ∈ {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}, ‖y - x‖ < δ →
        |WSeq m y - WSeq m x| < ε) := by
  let φ : E → ℝ := fun x ↦ A * Ψ x
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_const.mul hΨ_c2
  have hφ_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian φ x) := fun x hx ↦ by
    rw [hessianMatrix_const_mul_on hΩ.isOpen hx hΨ_c2.contDiffOn A]
    exact (hΨ_adm x hx).smulPV hA.le
  let K_col : Set E := {x ∈ closure Ω | -c_col ≤ Ψ x}
  let K_col' : Set E := {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}
  have hK_col_comp : IsCompact K_col :=
    hΩ.isBounded.isCompact_closure.inter_right (isClosed_le continuous_const hΨ_c2.continuous)
  have hK_col'_sub : K_col' ⊆ K_col := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨B₀, hB₀⟩ := hK_col_comp.exists_bound_of_continuousOn hφ_c2.continuous.continuousOn
  let B : ℝ := max B₀ 0
  have hW_bdd : ∀ m, ∀ x ∈ K_col, |WSeq m x| ≤ B := fun m x hx ↦ by
    have h0 : |φ x| ≤ B₀ := by simpa only [Real.norm_eq_abs] using hB₀ x hx
    have h1 : |φ x| ≤ B := h0.trans (le_max_left B₀ 0)
    rw [abs_of_nonpos (hW_nonpos m x hx.1)]
    linarith [(abs_le.mp h1).1, hW_lo m x hx.1 hx.2]
  have hzero_hess : ∀ x : E, euclidHessian (fun _ : E ↦ (0 : ℝ)) x = 0 := fun x ↦ by
    have h1 := hessianMatrix_quad_sub (n := n) 0 0 0 x
    simp only [zero_div, zero_mul, add_zero, zero_smul] at h1
    exact h1
  have hzero_op : ∀ x : E, kHessianOp k (fun _ : E ↦ (0 : ℝ)) x = 0 := fun x ↦ by
    rw [kHessianOp_def, hzero_hess x]
    have h1 := pvElemSymm_smul k (0 : ℝ) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    rw [zero_smul, zero_pow (by omega)] at h1; simpa using h1
  refine ⟨⟨B, fun m x hx ↦ hW_bdd m x (hK_col'_sub hx)⟩, fun x₀ hx₀ ε hε ↦ ?_⟩
  by_cases hfr : x₀ ∈ frontier Ω
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_c2.continuous.continuousAt ε hε
    refine ⟨δ, hδ_pos, fun m y hy hdist ↦ ?_⟩
    have h1 : |φ y| < ε := by
      have h2 := hδ (by simpa only [dist_eq_norm] using hdist)
      rwa [Real.dist_eq, show φ x₀ = 0 by simp [φ, hΨ_zero x₀ hfr], sub_zero] at h2
    rw [hW_fr m x₀ hfr, sub_zero, abs_of_nonpos (hW_nonpos m y hy.1)]
    linarith [(abs_lt.mp h1).1, hW_lo m y hy.1 (hK_col'_sub hy).2]
  · have hx₀_Ω : x₀ ∈ Ω := by
      by_contra hnot
      exact hfr ⟨hx₀.1, by rwa [hΩ.isOpen.interior_eq]⟩
    have hx₀_open : x₀ ∈ Ω ∩ {y : E | -c_col < Ψ y} :=
      ⟨hx₀_Ω, by change -c_col < Ψ x₀; linarith [hx₀.2, hc_col]⟩
    have hU_open : IsOpen (Ω ∩ {y : E | -c_col < Ψ y}) :=
      hΩ.isOpen.inter (isOpen_lt continuous_const hΨ_c2.continuous)
    obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_open
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousAt_iff.mp hφ_c2.continuous.continuousAt (ε / 12) (by positivity)
    let R : ℝ := min (R₁ / 2) (δ₁ / 2)
    have hR_pos : 0 < R := lt_min (half_pos hR₁_pos) (half_pos hδ₁_pos)
    have hcl_sub_U : closedBall x₀ R ⊆ Ω ∩ {y : E | -c_col < Ψ y} :=
      (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hR₁_pos))).trans hR₁_sub
    have hcl_sub_Ω : closedBall x₀ R ⊆ Ω := hcl_sub_U.trans inter_subset_left
    have hcl_sub_K : closedBall x₀ R ⊆ K_col := fun q hq ↦
      ⟨subset_closure (hcl_sub_Ω hq), (hcl_sub_U hq).2.le⟩
    let L : ℝ := 128 * Real.sqrt ((n : ℝ) + 1) * (0 - (-B)) / R
    have hL_nn : 0 ≤ L := by
      dsimp only [L]; rw [sub_neg_eq_add, zero_add]
      have hB_nn : 0 ≤ B := le_max_right B₀ 0
      positivity
    let δ : ℝ := min (R / 2) (ε / (3 * (L + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hR_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun m y hy hdist ↦ ?_⟩
    have hy_ball : y ∈ ball x₀ (R / 2) := by
      rw [mem_ball, dist_eq_norm]
      exact hdist.trans_le (min_le_left _ _)
    have hx₀_ball : x₀ ∈ ball x₀ (R / 2) := mem_ball_self (half_pos hR_pos)
    let h₀ : E → ℝ := ballKHessianSol k x₀ R (WSeq m) 0
    have hh₀ : IsBallKHessianSol k x₀ R (WSeq m) 0 h₀ :=
      isBallKHessianSol_ballKHessianSol hk1 hkN hR_pos
        ((hW_cont m).mono (hcl_sub_Ω.trans subset_closure)) continuousOn_const
        (fun _ _ ↦ le_rfl)
    have hφ_close : ∀ q ∈ closedBall x₀ R, |φ q - φ x₀| < ε / 12 := fun q hq ↦ by
      have hqd : dist q x₀ < δ₁ := by
        have h1 : dist q x₀ ≤ R := mem_closedBall.mp hq
        have h2 : R ≤ δ₁ / 2 := min_le_right _ _
        linarith
      simpa only [Real.dist_eq] using hδ₁ hqd
    have hsub := isBallKHessianSol_subadd_lower_bound hk1 hkN hR_pos
      (hW_ball m x₀ R hR_pos hcl_sub_Ω) hh₀
      (fun q hq ↦ hh_nn m q (hcl_sub_Ω (ball_subset_closedBall hq)))
      hφ_c2.contDiffOn hφ_c2.continuous.continuousOn
      (fun q hq ↦ hφ_adm q (hcl_sub_Ω (ball_subset_closedBall hq)))
      (φ₂ := fun _ ↦ 0) contDiffOn_const continuousOn_const
      (fun q _ ↦ by rw [hzero_hess q]; exact isKAdmissibleMatrix_zero k)
      (fun q hq ↦ by
        rw [hzero_op q, add_zero]
        exact hh_le m q (hcl_sub_Ω (ball_subset_closedBall hq))
          (hcl_sub_U (ball_subset_closedBall hq)).2)
      (M₁ := φ x₀ + ε / 12) (M₂ := 0)
      (fun q hq ↦ by linarith [(abs_lt.mp (hφ_close q (sphere_subset_closedBall hq))).2])
      (fun _ _ ↦ le_rfl)
    have hclose : ∀ q ∈ closedBall x₀ R, |WSeq m q - h₀ q| < ε / 3 := fun q hq ↦ by
      have h1 := (abs_lt.mp (hφ_close q hq)).1
      have h3 := hsub q hq
      rw [abs_of_nonpos (by linarith [h3.2])]
      linarith
    have hlip := (isBallKHessianSol_zero_lipschitz hk1 hkN hR_pos
      ((hW_cont m).mono (hcl_sub_Ω.trans subset_closure)) hh₀
      (m := -B) (M := 0) (fun q hq ↦ by
        have hq_cl : q ∈ closedBall x₀ R := sphere_subset_closedBall hq
        exact ⟨(abs_le.mp (hW_bdd m q (hcl_sub_K hq_cl))).1,
          hW_nonpos m q (subset_closure (hcl_sub_Ω hq_cl))⟩)).2
      y hy_ball x₀ hx₀_ball
    have hlip_lt : |h₀ y - h₀ x₀| < ε / 3 := by
      have hdist_lt : ‖y - x₀‖ < ε / (3 * (L + 1)) := hdist.trans_le (min_le_right _ _)
      have hmul : L * ‖y - x₀‖ ≤ L * (ε / (3 * (L + 1))) :=
        mul_le_mul_of_nonneg_left hdist_lt.le hL_nn
      have hfrac : L * (ε / (3 * (L + 1))) < ε / 3 := by
        rw [show L * (ε / (3 * (L + 1))) = (ε / 3) * (L / (L + 1)) by field_simp]
        have hlt1 : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith
      exact (hlip.trans hmul).trans_lt hfrac
    have hy_cl : y ∈ closedBall x₀ R :=
      ball_subset_closedBall (ball_subset_ball (half_lt_self hR_pos).le hy_ball)
    have hc1 := hclose y hy_cl
    have hc2 := hclose x₀ (mem_closedBall_self hR_pos.le)
    have t1 := abs_sub_le (WSeq m y) (h₀ y) (WSeq m x₀)
    have t2 := abs_sub_le (h₀ y) (h₀ x₀) (WSeq m x₀)
    rw [abs_sub_comm (h₀ x₀) (WSeq m x₀)] at t2
    linarith

private lemma ereal_coe_max' (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma eq_of_ae_eq_continuousOn_kSubharmonic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U) (hU_sub : U ⊆ Ω)
    {W : E → EReal} (hW_sub : IsKSubharmonicOn k Ω W) (hW_nonpos : ∀ x ∈ Ω, W x ≤ 0)
    {f : E → ℝ} (hf_cont : ContinuousOn f U)
    (hae : ∀ᵐ x ∂(volume.restrict U), W x = (f x : EReal)) :
    ∀ x ∈ U, W x = (f x : EReal) := by
  intro x₀ hx₀
  obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let R : ℝ := R₁ / 2
  have hR_pos : 0 < R := half_pos hR₁_pos
  have hcl_sub_U : closedBall x₀ R ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR₁_pos)).trans hR₁_sub
  have hball_sub_U : ball x₀ R ⊆ U := ball_subset_closedBall.trans hcl_sub_U
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hf_cont.mono hcl_sub_U)
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right M₀ 0]
  have hf_bound : ∀ x ∈ closedBall x₀ R, |f x| ≤ M - 1 := fun x hx ↦ by
    have h1 : |f x| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ x hx
    dsimp only [M]; linarith [le_max_left M₀ 0]
  let W_M : E → EReal := fun x ↦ max (W x) ((-M : ℝ) : EReal)
  let W_MR : E → ℝ := fun x ↦ (W_M x).toReal
  have hW_M_sub : IsKSubharmonicOn k Ω W_M := isKSubharmonicOn_max_const hkN hW_sub (-M)
  have hW_M_eq : ∀ x ∈ Ω, W_M x = (W_MR x : EReal) := fun x hx ↦ by
    have hlo : ((-M : ℝ) : EReal) ≤ W_M x := le_max_right _ _
    have hhi : W_M x ≤ (0 : EReal) := max_le (hW_nonpos x hx)
      (EReal.coe_le_coe_iff.mpr (by linarith))
    exact (EReal.coe_toReal (hhi.trans_lt (EReal.coe_lt_top 0)).ne
      ((EReal.bot_lt_coe (-M)).trans_le hlo).ne').symm
  have hW_MR_bdd : ∀ x ∈ ball x₀ R, |W_MR x| ≤ M := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hU_sub (hball_sub_U hx)
    have hlo : -M ≤ W_MR x := EReal.coe_le_coe_iff.mp
      ((le_max_right (W x) ((-M : ℝ) : EReal)).trans_eq (hW_M_eq x hxΩ))
    have hhi : W_MR x ≤ 0 := EReal.coe_le_coe_iff.mp
      ((hW_M_eq x hxΩ).symm.trans_le
        (max_le (hW_nonpos x hxΩ) (EReal.coe_le_coe_iff.mpr (by linarith))))
    rw [abs_of_nonpos hhi]; linarith
  have hlim_W : Tendsto (fun ε : ℝ ↦ pvMoll (n := n) ε W_MR x₀) (𝓝[>] 0) (𝓝 (W_MR x₀)) :=
    tendsto_mollify_of_isKSubharmonicOn hk1 hkN hΩ hW_M_sub hR_pos (hball_sub_U.trans hU_sub)
      (fun x hx ↦ hW_M_eq x (hU_sub (hball_sub_U hx))) hW_MR_bdd
  let f_ind : E → ℝ := (ball x₀ R).indicator f
  have hf_ind_cont : ContinuousAt f_ind x₀ := by
    have hev : f_ind =ᶠ[𝓝 x₀] f := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR_pos)] with y hy
      exact indicator_of_mem hy f
    exact (hf_cont.continuousAt (hU.mem_nhds hx₀)).congr hev.symm
  have hf_ind_int : ∀ ε ∈ Ioo 0 R,
      Integrable (fun y : E ↦ radMollifier (n := n) ε y * f_ind (x₀ - y)) := fun ε hε ↦ by
    have hr_int : Integrable (radMollifier (n := n) ε) volume :=
      (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier hε.1)
    have hf_aesm : AEStronglyMeasurable f_ind volume :=
      ((((hf_cont.mono hcl_sub_U).integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set
          ball_subset_closedBall).integrable_indicator
            measurableSet_ball).aestronglyMeasurable
    refine (hr_int.norm.const_mul M).mono'
      ((contDiff_radMollifier ε).continuous.aestronglyMeasurable.mul
        (hf_aesm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x₀).quasiMeasurePreserving))
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, mul_comm M, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    dsimp only [f_ind]
    by_cases hy : x₀ - y ∈ ball x₀ R
    · rw [indicator_of_mem hy]; linarith [hf_bound (x₀ - y) (ball_subset_closedBall hy)]
    · rw [indicator_of_notMem hy, abs_zero]; exact hM_pos.le
  have hlim_f : Tendsto (fun ε : ℝ ↦ pvMoll (n := n) ε f_ind x₀) (𝓝[>] 0) (𝓝 (f x₀)) := by
    have h1 := tendsto_mollify_of_continuousAt hR_pos hf_ind_int hf_ind_cont
    dsimp only [f_ind] at h1
    rwa [indicator_of_mem (mem_ball_self hR_pos)] at h1
  have hmoll_eq : ∀ ε ∈ Ioo 0 R, pvMoll (n := n) ε W_MR x₀ = pvMoll (n := n) ε f_ind x₀ :=
    fun ε hε ↦ by
      rw [mollify_apply, mollify_apply]
      have hae_ball : ∀ᵐ z ∂volume, z ∈ ball x₀ R → W z = (f z : EReal) :=
        (ae_restrict_iff' measurableSet_ball).mp
          (ae_restrict_of_ae_restrict_of_subset hball_sub_U hae)
      have hshift := (Measure.measurePreserving_sub_left volume x₀).quasiMeasurePreserving.ae
        hae_ball
      refine integral_congr_ae (hshift.mono fun y hy ↦ ?_)
      dsimp only at hy ⊢
      by_cases hyε : ‖y‖ < ε
      · have hmem : x₀ - y ∈ ball x₀ R := by
          rw [mem_ball, dist_eq_norm, show x₀ - y - x₀ = -y by abel, norm_neg]
          exact hyε.trans hε.2
        have hle_f : -M ≤ f (x₀ - y) := by
          linarith [(abs_le.mp (hf_bound (x₀ - y) (ball_subset_closedBall hmem))).1]
        have hWM : W_MR (x₀ - y) = f (x₀ - y) := by
          dsimp only [W_MR, W_M]
          rw [hy hmem, ← ereal_coe_max', EReal.toReal_coe, max_eq_left hle_f]
        dsimp only [f_ind]
        rw [hWM, indicator_of_mem hmem]
      · push Not at hyε
        rw [radMollifier_eq_zero_of_le_norm hε.1 hyε, zero_mul, zero_mul]
  have hW_MR_eq_f : W_MR x₀ = f x₀ :=
    tendsto_nhds_unique
      (hlim_W.congr' (eventually_of_mem (Ioo_mem_nhdsGT hR_pos) hmoll_eq)) hlim_f
  have hmax_eq : max (W x₀) ((-M : ℝ) : EReal) = (f x₀ : EReal) := by
    change W_M x₀ = (f x₀ : EReal)
    rw [hW_M_eq x₀ (hU_sub hx₀), hW_MR_eq_f]
  have hM_lt : ((-M : ℝ) : EReal) < (f x₀ : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    linarith [(abs_le.mp (hf_bound x₀ (mem_closedBall_self hR_pos.le))).1]
  rcases lt_trichotomy (W x₀) (f x₀ : EReal) with hlt | heq | hgt
  · exact absurd (max_lt hlt hM_lt) (by rw [hmax_eq]; exact lt_irrefl _)
  · exact heq
  · exact absurd (lt_max_of_lt_left hgt) (by rw [hmax_eq]; exact lt_irrefl _)

private lemma tendstoVaguelyOn_comp_strictMono' {Ω : Set E}
    {μSeq : ℕ → Measure E} {μ : Measure E} {τ : ℕ → ℕ}
    (hτ : StrictMono τ) (h : TendstoVaguelyOn Ω μSeq μ) :
    TendstoVaguelyOn Ω (fun m ↦ μSeq (τ m)) μ := by
  rw [tendstoVaguelyOn_iff] at h ⊢
  intro φ hφ
  exact (h φ hφ).comp hτ.tendsto_atTop

/-! ### 2. Main Collar-Bounded and Compact-Support Dirichlet Existence Theorems -/

private lemma exists_kHessianDirichletSol_of_collar_aux {k : ℕ}
    {Ω : Set E} {μOp : (E → EReal) → Measure E} {ν : Measure E}
    (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hν : ν Ω < ⊤)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcollar : ν.restrict (Ω \ K) ≤ ENNReal.ofReal C₀ • volume.restrict (Ω \ K)) :
    ∃ v : E → EReal, IsKHessianDirichletSol k Ω μOp ν v := by
  classical
  -- Step 1: Global strict defining function `Ψ` and nested collar separation
  obtain ⟨W₀, Ψ, hW₀_open, hW₀_sub, hΨ_c2, hΨ_neg, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  have hΨ_kadm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian Ψ x) := fun x hx ↦
    (hΨ_adm x (hW₀_sub (subset_closure hx))).isKAdmissible
  have hcl_comp : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hFΨ_cont : ContinuousOn (kHessianOp k Ψ) (closure Ω) :=
    (((cont_pvElemSymm k).comp_continuousOn
      (continuousOn_hessianMatrix_of_contDiffOn hW₀_open hΨ_c2.contDiffOn)).mono hW₀_sub).congr
      fun _ _ ↦ kHessianOp_def k Ψ _
  obtain ⟨x_min, hx_min, hx_min_le⟩ :=
    hcl_comp.exists_isMinOn (hΩ.nonempty.mono subset_closure) hFΨ_cont
  set c₀ : ℝ := kHessianOp k Ψ x_min
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; rw [kHessianOp_def]
    exact ((pv_isStrictKAdm_iff k _).mp (hΨ_adm x_min (hW₀_sub hx_min))).2 k hk1 le_rfl
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ :=
    exists_sublevel_le_of_compact hK hKΩ hΨ_c2.continuous hΨ_neg
  let c₂ : ℝ := c₁ / 2
  let c₃ : ℝ := c₁ / 4
  have hc₃_pos : 0 < c₃ := by dsimp only [c₃]; linarith
  let S₁ : Set E := {y ∈ closure Ω | Ψ y ≤ -c₁}
  have hS₁_comp : IsCompact S₁ :=
    hcl_comp.inter_right (isClosed_le hΨ_c2.continuous continuous_const)
  have hS₁_sub : S₁ ⊆ {z : E | Ψ z < -c₂} := fun y hy ↦ by
    change Ψ y < -c₂; dsimp only [c₂]; linarith [hy.2, hc₁_pos]
  obtain ⟨δ₁₂, hδ₁₂_pos, hδ₁₂_sub⟩ :=
    hS₁_comp.exists_thickening_subset_open (isOpen_lt hΨ_c2.continuous continuous_const) hS₁_sub
  let S₂ : Set E := {y ∈ closure Ω | Ψ y ≤ -c₂}
  have hS₂_comp : IsCompact S₂ :=
    hcl_comp.inter_right (isClosed_le hΨ_c2.continuous continuous_const)
  have hS₂_sub : S₂ ⊆ {z : E | Ψ z < -c₃} := fun y hy ↦ by
    have hy2 : Ψ y ≤ -c₂ := hy.2
    change Ψ y < -c₃; dsimp only [c₂, c₃] at hy2 ⊢; linarith [hc₁_pos]
  obtain ⟨δ₂₃, hδ₂₃_pos, hδ₂₃_sub⟩ :=
    hS₂_comp.exists_thickening_subset_open (isOpen_lt hΨ_c2.continuous continuous_const) hS₂_sub
  -- Step 2: Mollified densities `hSeq` and global Perron solutions `WSeq`
  let εSeq : ℕ → ℝ := fun m ↦ (δ₁₂ / 2) / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < εSeq m := fun m ↦ div_pos (half_pos hδ₁₂_pos) (by positivity)
  have hε_lt : ∀ m, εSeq m < δ₁₂ := fun m ↦ by
    dsimp only [εSeq]
    have h1 : (δ₁₂ / 2) / ((m : ℝ) + 1) ≤ δ₁₂ / 2 :=
      div_le_self (half_pos hδ₁₂_pos).le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hε_lim : Tendsto εSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [εSeq, div_eq_mul_inv, mul_zero] using h1.const_mul (δ₁₂ / 2)
  let hSeq : ℕ → E → ℝ := fun m ↦ measureMollify Ω ν (εSeq m)
  have hh_cont : ∀ m, ContinuousOn (hSeq m) (closure Ω) := fun m ↦
    (continuous_measureMollify hν (hε_pos m)).continuousOn
  have hh_nn : ∀ m x, 0 ≤ hSeq m x := fun m x ↦ measureMollify_nonneg (hε_pos m) x
  have hh_collar : ∀ m, ∀ x ∈ Ω, -c₂ < Ψ x → hSeq m x ≤ C₀ := fun m x _ hΨx ↦ by
    refine measureMollify_le_of_collar hΩ.isOpen hK hν hC₀ (hε_pos m) hcollar fun y hyΩ hxy ↦ ?_
    refine ⟨hyΩ, fun hyK ↦ ?_⟩
    have hyS₁ : y ∈ S₁ := ⟨subset_closure hyΩ, hc₁_le y hyK⟩
    have hx_th : x ∈ Metric.thickening δ₁₂ S₁ :=
      Metric.mem_thickening_iff.mpr ⟨y, hyS₁, by rw [dist_eq_norm]; exact hxy.trans (hε_lt m)⟩
    have hlt : Ψ x < -c₂ := hδ₁₂_sub hx_th
    linarith
  let νSeq : ℕ → Measure E := fun m ↦
    (volume.withDensity fun x ↦ ENNReal.ofReal (hSeq m x)).restrict Ω
  have hνSeq_mass : ∀ m, νSeq m univ ≤ ν Ω := fun m ↦
    withDensity_measureMollify_mass_le hν (hε_pos m)
  have hνSeq_lt : ∀ m, νSeq m Ω < ⊤ := fun m ↦
    ((measure_mono (subset_univ Ω)).trans (hνSeq_mass m)).trans_lt hν
  have hνSeq_vague : TendstoVaguelyOn Ω νSeq ν :=
    tendstoVaguelyOn_measureMollify hΩ.isOpen hν hε_pos hε_lim
  let WSeq : ℕ → E → ℝ := fun m ↦ perronSol k Ω (hSeq m)
  have hW_cont : ∀ m, ContinuousOn (WSeq m) (closure Ω) := fun m ↦
    continuousOn_perronSol hk1 hkN hΩ (hh_cont m) (fun x _ ↦ hh_nn m x)
  have hW_nonpos : ∀ m, ∀ x ∈ closure Ω, WSeq m x ≤ 0 := fun m _ hx ↦
    perronSol_nonpos hk1 hkN hΩ (hh_cont m) (fun x _ ↦ hh_nn m x) hx
  have hW_fr : ∀ m, ∀ x ∈ frontier Ω, WSeq m x = 0 := fun m _ hx ↦
    perronSol_eq_zero_frontier hk1 hkN hΩ (hh_cont m) (fun x _ ↦ hh_nn m x) hx
  have hW_phi : ∀ m, (fun x ↦ (WSeq m x : EReal)) ∈ PhiKSubharmonic k Ω := fun m ↦
    perronSol_mem_phiKSubharmonic hk1 hkN hΩ (hh_cont m) (fun x _ ↦ hh_nn m x)
  have hW_meas : ∀ m, (μOp (fun x ↦ (WSeq m x : EReal))).restrict Ω = (νSeq m).restrict Ω :=
    fun m ↦ by
      rw [hTW.restrict_perronSol_eq hk1 hkN hΩ (hh_cont m) (fun x _ ↦ hh_nn m x),
        Measure.restrict_restrict_of_subset le_rfl]
  have hW_dir : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (-(fun x ↦ (WSeq m x : EReal))) :=
    fun m ↦ by
      refine (isKHessianDirichletSol_iff ..).mpr ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
      · change (0 : EReal) ≤ -(WSeq m x : EReal)
        simpa using EReal.neg_le_neg_iff.mpr
          (EReal.coe_le_coe_iff.mpr (hW_nonpos m x (subset_closure hx)))
      · rw [neg_neg]; exact hW_phi m
      · exact continuousNearBoundaryZero_neg_perronSol hk1 hkN hΩ (hh_cont m) (fun x _ ↦ hh_nn m x)
      · rw [neg_neg]; exact hW_meas m
  -- Step 3: Uniform collar `L^∞` bound via Labutin–Phuc–Verbitsky Wolff potential estimate
  let K_lpv : ℝ := labutinPhucVerbitskyConstOf (n + 1) k hk1 hkN
  have hK_lpv_nn : 0 ≤ K_lpv := labutinPhucVerbitskyConstOf_nonneg (n + 1) k hk1 hkN
  let Mtot : ℝ := (ν Ω).toReal
  have hMtot_nn : 0 ≤ Mtot := ENNReal.toReal_nonneg
  have hνSeq_tot : ∀ m, νSeq m univ ≤ ENNReal.ofReal Mtot := fun m ↦ by
    rw [ENNReal.ofReal_toReal hν.ne]; exact hνSeq_mass m
  let B_wolff : ℝ :=
    (C₀ * volume.real (ball (0 : E) 1)) ^ ((1 : ℝ) / k) * ((k : ℝ) / (2 * (k : ℝ))) *
      δ₂₃ ^ ((2 * (k : ℝ)) / k) +
    (Mtot * max (δ₂₃ ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)))
      ((max (2 * Metric.diam Ω) δ₂₃) ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / k) /
      δ₂₃ * (max (2 * Metric.diam Ω) δ₂₃ - δ₂₃)
  have hB_wolff_nn : 0 ≤ B_wolff := by
    dsimp only [B_wolff]
    have hω : 0 ≤ volume.real (ball (0 : E) 1) := measureReal_nonneg
    have hP_nn : 0 ≤ max (δ₂₃ ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)))
        ((max (2 * Metric.diam Ω) δ₂₃) ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ))) :=
      le_trans (Real.rpow_nonneg hδ₂₃_pos.le _) (le_max_left _ _)
    have h1 : 0 ≤ (C₀ * volume.real (ball (0 : E) 1)) ^ ((1 : ℝ) / k) *
        ((k : ℝ) / (2 * (k : ℝ))) * δ₂₃ ^ ((2 * (k : ℝ)) / k) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hC₀ hω) _) (by positivity))
        (Real.rpow_nonneg hδ₂₃_pos.le _)
    exact add_nonneg h1
      (mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_nonneg hMtot_nn hP_nn) _) hδ₂₃_pos.le)
        (sub_nonneg.mpr (le_max_right _ _)))
  let M₁ : ℝ := K_lpv * B_wolff
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg hK_lpv_nn hB_wolff_nn
  have hW_collar_lo : ∀ m, ∀ x ∈ Ω, -c₃ ≤ Ψ x → -M₁ ≤ WSeq m x := fun m x hx hΨx ↦ by
    have hwolff_sol := le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky
      hk1 hkN hΩ hTW (hνSeq_lt m) (hW_dir m) hx
    have hloc : ∀ r ∈ Ioc 0 δ₂₃,
        (νSeq m).restrict Ω (ball x r) ≤ ENNReal.ofReal C₀ * volume (ball x r) := fun r hr ↦ by
      rw [Measure.restrict_restrict_of_subset le_rfl,
        Measure.restrict_apply measurableSet_ball,
        withDensity_apply _ (measurableSet_ball.inter hΩ.isOpen.measurableSet)]
      calc ∫⁻ y in ball x r ∩ Ω, ENNReal.ofReal (hSeq m y) ∂volume
          ≤ ∫⁻ _ in ball x r ∩ Ω, ENNReal.ofReal C₀ ∂volume := by
            refine setLIntegral_mono' (measurableSet_ball.inter hΩ.isOpen.measurableSet)
              fun y hy ↦ ENNReal.ofReal_le_ofReal (hh_collar m y hy.2 ?_)
            by_contra hle; push Not at hle
            have hyS₂ : y ∈ S₂ := ⟨subset_closure hy.2, hle⟩
            have hx_th : x ∈ Metric.thickening δ₂₃ S₂ :=
              Metric.mem_thickening_iff.mpr ⟨y, hyS₂, by
                rw [dist_comm]; exact (mem_ball.mp hy.1).trans_le hr.2⟩
            have hlt : Ψ x < -c₃ := hδ₂₃_sub hx_th
            linarith
        _ = ENNReal.ofReal C₀ * volume (ball x r ∩ Ω) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal C₀ * volume (ball x r) :=
            mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le
    have htot' : (νSeq m).restrict Ω univ ≤ ENNReal.ofReal Mtot := by
      rw [Measure.restrict_restrict_of_subset le_rfl]; exact hνSeq_tot m
    have hw_le := truncatedWolffPotential_le_of_local_le_smul hk1 hC₀ hδ₂₃_pos hMtot_nn
      (R := 2 * Metric.diam Ω) hloc htot'
    rw [finrank_euclideanSpace_fin] at hw_le
    have h1 : ((-(WSeq m x) : ℝ) : EReal) ≤
        ((ENNReal.ofReal K_lpv * ENNReal.ofReal B_wolff : ℝ≥0∞) : EReal) := by
      have h0 : (-(WSeq m x : EReal)) ≤
          ((ENNReal.ofReal K_lpv * ENNReal.ofReal B_wolff : ℝ≥0∞) : EReal) :=
        hwolff_sol.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (mul_le_mul_of_nonneg_left hw_le zero_le))
      rwa [← EReal.coe_neg] at h0
    rw [← ENNReal.ofReal_mul hK_lpv_nn, EReal.coe_ennreal_ofReal, max_eq_left hM₁_nn,
      EReal.coe_le_coe_iff] at h1
    linarith
  -- Step 4: Uniform linear collar barrier `A * Ψ ≤ WSeq m` on `{-c₃ ≤ Ψ}`
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A : ℝ := max (((C₀ / c₀) ^ ((1 : ℝ) / k)) + 1) ((M₁ + 1) / c₃)
  have hA_pos : 0 < A :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (C₀ / c₀) ^ ((1 : ℝ) / k) + 1) (le_max_left _ _)
  have hA_deep : M₁ ≤ A * c₃ := by
    have h1 : (M₁ + 1) / c₃ ≤ A := le_max_right _ _
    have h2 : M₁ + 1 ≤ A * c₃ := (div_le_iff₀ hc₃_pos).mp h1
    linarith
  have hA_op : ∀ m, ∀ x ∈ Ω, -c₃ < Ψ x → hSeq m x ≤ kHessianOp k (fun y ↦ A * Ψ y) x :=
    fun m x hx hΨx ↦ by
      rw [kHessianOp_def, hessianMatrix_const_mul_on hΩ.isOpen hx hΨ_c2.contDiffOn A,
        pvElemSymm_smul, ← kHessianOp_def]
      have hC_le : C₀ ≤ A ^ k * c₀ := by
        set t : ℝ := (C₀ / c₀) ^ ((1 : ℝ) / k)
        have ht_nn : 0 ≤ t := Real.rpow_nonneg (div_nonneg hC₀ hc₀_pos.le) _
        have ht_pow : t ^ k = C₀ / c₀ := by
          dsimp only [t]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hC₀ hc₀_pos.le),
            one_div_mul_cancel hk_ne, Real.rpow_one]
        have hA_ge : t ≤ A := le_trans (by linarith) (le_max_left _ _)
        have hpow : C₀ / c₀ ≤ A ^ k := ht_pow.symm.le.trans (pow_le_pow_left₀ ht_nn hA_ge k)
        exact (div_le_iff₀ hc₀_pos).mp hpow
      have hFge : c₀ ≤ kHessianOp k Ψ x := hx_min_le (subset_closure hx)
      have hhx : hSeq m x ≤ C₀ := hh_collar m x hx (by dsimp only [c₂, c₃] at hΨx ⊢; linarith)
      nlinarith [pow_nonneg hA_pos.le k]
  have hW_bar : ∀ m, ∀ x ∈ closure Ω, -c₃ ≤ Ψ x → A * Ψ x ≤ WSeq m x := fun m ↦
    perronSol_ge_collar_barrier hk1 hkN hΩ hΨ_c2 hΨ_zero hΨ_kadm hA_pos hM₁_nn
      (hh_cont m) (fun x _ ↦ hh_nn m x) (hW_collar_lo m) hA_deep (hA_op m)
  -- Step 5: Uniform local `L^1` bound via Tonelli + Hölder on Wolff potentials
  have hW_l1 : ∀ K' : Set E, IsCompact K' → K' ⊆ Ω → ∃ C : ℝ, ∀ m, ∫ x in K', |WSeq m x| ≤ C := by
    intro K' hK' hK'Ω
    let R_diam : ℝ := 2 * Metric.diam Ω
    have hR_nn : 0 ≤ R_diam := mul_nonneg (by norm_num) Metric.diam_nonneg
    let C_enn : ℝ≥0∞ := ENNReal.ofReal K_lpv *
      ((volume K') ^ (1 - (1 : ℝ) / k) *
        (volume (ball (0 : E) 1) * ν Ω) ^ ((1 : ℝ) / k) *
        ENNReal.ofReal (R_diam ^ 2 / 2))
    have hC_lt : C_enn < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) ENNReal.ofReal_lt_top)
      · exact ENNReal.rpow_lt_top_of_nonneg (by
          have : (1 : ℝ) / k ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hk1) (by positivity)
          linarith) hK'.measure_lt_top.ne
      · exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (ENNReal.mul_lt_top isBounded_ball.measure_lt_top hν).ne
    refine ⟨C_enn.toReal, fun m ↦ ?_⟩
    have _ : IsFiniteMeasure ((νSeq m).restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hνSeq_lt m⟩
    have hW_int : IntegrableOn (fun x ↦ |WSeq m x|) K' volume :=
      ((hW_cont m).mono (hK'Ω.trans subset_closure)).abs.integrableOn_compact hK'
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC_lt.ne,
      ofReal_integral_eq_lintegral_ofReal hW_int (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    have hpt : ∀ x ∈ K', ENNReal.ofReal |WSeq m x| ≤
        ENNReal.ofReal K_lpv *
          TauCeti.truncatedWolffPotential ((νSeq m).restrict Ω)
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) R_diam x :=
      fun x hx ↦ by
        have hxΩ : x ∈ Ω := hK'Ω hx
        have h1 := le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky
          hk1 hkN hΩ hTW (hνSeq_lt m) (hW_dir m) hxΩ
        rw [abs_of_nonpos (hW_nonpos m x (subset_closure hxΩ))]
        have hnn_neg : 0 ≤ -WSeq m x := neg_nonneg.mpr (hW_nonpos m x (subset_closure hxΩ))
        have h2 : ((ENNReal.ofReal (-WSeq m x) : ℝ≥0∞) : EReal) = (-(WSeq m x : EReal)) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hnn_neg, EReal.coe_neg]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (h2.symm ▸ h1)
    calc ∫⁻ x in K', ENNReal.ofReal |WSeq m x| ∂volume
        ≤ ∫⁻ x in K', ENNReal.ofReal K_lpv *
            TauCeti.truncatedWolffPotential ((νSeq m).restrict Ω)
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) R_diam x ∂volume :=
          setLIntegral_mono' hK'.measurableSet hpt
      _ = ENNReal.ofReal K_lpv *
            ∫⁻ x in K',
              TauCeti.truncatedWolffPotential ((νSeq m).restrict Ω)
                (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) R_diam x ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K_lpv *
            ((volume K') ^ (1 - (1 : ℝ) / k) *
              (volume (ball (0 : E) 1) * ((νSeq m).restrict Ω univ)) ^ ((1 : ℝ) / k) *
              ENNReal.ofReal (R_diam ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (by
              simpa only [finrank_euclideanSpace_fin] using
                lintegral_truncatedWolffPotential_le (η := (νSeq m).restrict Ω) (K := K')
                  hk1 hR_nn)
            zero_le
      _ ≤ C_enn := by
          have hmass : (νSeq m).restrict Ω univ ≤ ν Ω := by
            rw [Measure.restrict_restrict_of_subset le_rfl]; exact hνSeq_mass m
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hmass zero_le) (by positivity))
                zero_le)
              zero_le)
            zero_le
  -- Step 6: Hörmander compactness, collar Arzelà–Ascoli, identification, and measure-limit transfer
  obtain ⟨φ₁, W, hφ₁_mono, hW_lim_phi, hW_lim_nonpos, hW_ae_tendsto⟩ :=
    exists_subseq_ae_tendsto_of_isKSubharmonicOn hk1 hkN hΩ.isOpen hΩ.nonempty
      (fun m ↦ (hW_cont m).mono subset_closure)
      (fun m ↦ ((mem_phiKSubharmonic_iff _).mp (hW_phi m)).1)
      (fun m x hx ↦ hW_nonpos m x (subset_closure hx)) hW_l1
  have hW_lim_sub : IsKSubharmonicOn k Ω W := ((mem_phiKSubharmonic_iff W).mp hW_lim_phi).1
  let K_col' : Set E := {x ∈ closure Ω | -(c₃ / 2) ≤ Ψ x}
  have hK_col'_comp : IsCompact K_col' :=
    hcl_comp.inter_right (isClosed_le continuous_const hΨ_c2.continuous)
  obtain ⟨hcol_bdd, hcol_equi⟩ := equicontinuous_on_collar_of_barrier hk1 hkN hΩ hΨ_c2 hΨ_zero
    hΨ_kadm hc₃_pos hA_pos
    (hSeq := fun m ↦ hSeq (φ₁ m)) (WSeq := fun m ↦ WSeq (φ₁ m))
    (fun m x _ ↦ hh_nn _ x) (fun m ↦ hA_op _)
    (fun m ↦ hW_cont _) (fun m ↦ hW_nonpos _) (fun m ↦ hW_fr _) (fun m ↦ hW_bar _)
    (fun m x₀ R hR hball ↦
      isBallKHessianSol_perronSol hk1 hkN hΩ (hh_cont _) (fun y _ ↦ hh_nn _ y) hR hball)
  obtain ⟨φ₂, W_bdry, hφ₂_mono, hW_bdry_cont, hW_bdry_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_of_equicontinuous hK_col'_comp hcol_bdd hcol_equi
  have hW_bdry_fr : ∀ x ∈ frontier Ω, W_bdry x = 0 := fun x hx ↦ by
    have hxK : x ∈ K_col' := ⟨frontier_subset_closure hx, by rw [hΨ_zero x hx]; linarith⟩
    exact tendsto_nhds_unique (hW_bdry_unif.tendsto_at hxK)
      (tendsto_const_nhds.congr fun m ↦ (hW_fr (φ₁ (φ₂ m)) x hx).symm)
  let V' : Set E := {x : E | -(c₃ / 2) < Ψ x}
  have hV'_open : IsOpen V' := isOpen_lt continuous_const hΨ_c2.continuous
  have hfr_sub_V' : frontier Ω ⊆ V' := fun x hx ↦ by
    change -(c₃ / 2) < Ψ x; rw [hΨ_zero x hx]; linarith
  have hV'_cl_sub : V' ∩ closure Ω ⊆ K_col' := fun x hx ↦ ⟨hx.2, hx.1.le⟩
  have hW_eq_bdry : ∀ x ∈ V' ∩ Ω, W x = (W_bdry x : EReal) := by
    refine eq_of_ae_eq_continuousOn_kSubharmonic hk1 hkN hΩ.isOpen
      (hV'_open.inter hΩ.isOpen) inter_subset_right hW_lim_sub hW_lim_nonpos
      (hW_bdry_cont.mono fun x hx ↦ hV'_cl_sub ⟨hx.1, subset_closure hx.2⟩) ?_
    have hae_sub := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right : V' ∩ Ω ⊆ Ω) hW_ae_tendsto
    filter_upwards [ae_restrict_mem (hV'_open.inter hΩ.isOpen).measurableSet, hae_sub] with
      x hx hlim
    exact tendsto_nhds_unique (hlim.comp hφ₂_mono.tendsto_atTop)
      ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        (hW_bdry_unif.tendsto_at (hV'_cl_sub ⟨hx.1, subset_closure hx.2⟩)))
  let v : E → EReal := fun x ↦ if x ∈ Ω then -(W x) else 0
  have hv_nonneg : ∀ x ∈ Ω, (0 : EReal) ≤ v x := fun x hx ↦ by
    dsimp only [v]; simp only [hx, ↓reduceIte]
    simpa using EReal.neg_le_neg_iff.mpr (hW_lim_nonpos x hx)
  have hnegv_eq_W : EqOn (-v) W Ω := fun x hx ↦ by
    change -(v x) = W x; dsimp only [v]; simp only [hx, ↓reduceIte, neg_neg]
  have hnegv_phi : (-v) ∈ PhiKSubharmonic k Ω := by
    refine (mem_phiKSubharmonic_iff (-v)).mpr ⟨?_, ?_⟩
    · exact (isKSubharmonicOn_congr fun x hx ↦ (hnegv_eq_W hx).symm).mp hW_lim_sub
    · obtain ⟨x₀, hx₀, hne⟩ := ((mem_phiKSubharmonic_iff W).mp hW_lim_phi).2
      exact ⟨x₀, hx₀, (hnegv_eq_W hx₀).symm ▸ hne⟩
  have hv_bdry : ContinuousNearBoundaryZero Ω v := by
    rw [continuousNearBoundaryZero_iff]
    have hv_eq_neg : ∀ x ∈ V' ∩ closure Ω, v x = ((-(W_bdry x) : ℝ) : EReal) := fun x hx ↦ by
      by_cases hxΩ : x ∈ Ω
      · dsimp only [v]; simp only [hxΩ, ↓reduceIte]
        rw [hW_eq_bdry x ⟨hx.1, hxΩ⟩, EReal.coe_neg]
      · have hxfr : x ∈ frontier Ω := ⟨hx.2, by rwa [hΩ.isOpen.interior_eq]⟩
        dsimp only [v]; simp only [hxΩ, ↓reduceIte]
        rw [hW_bdry_fr x hxfr, neg_zero, EReal.coe_zero]
    refine ⟨V', hV'_open, hfr_sub_V', fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
    · rw [hv_eq_neg x hx]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    · exact ((EReal.continuous_coe_iff.mpr continuous_id).comp_continuousOn
        ((hW_bdry_cont.mono hV'_cl_sub).neg)).congr fun x hx ↦ hv_eq_neg x hx
    · have hxnot : x ∉ Ω := by
        have h := hx.2; rwa [hΩ.isOpen.interior_eq] at h
      dsimp only [v]; simp only [hxnot, ↓reduceIte]
  have hnegv_meas : (μOp (-v)).restrict Ω = ν.restrict Ω := by
    rw [hTW.restrict_congr_of_eqOn hΩ.isOpen hnegv_phi hW_lim_phi hnegv_eq_W]
    exact hTW.restrict_eq_of_ae_tendsto hΩ.isOpen
      (fun K' _ hK'Ω ↦ (measure_mono hK'Ω).trans_lt hν)
      (fun m ↦ hW_phi (φ₁ m)) hW_lim_phi
      (fun K' _ hK'Ω ↦ ⟨0, fun m x hx ↦
        EReal.coe_le_coe_iff.mpr (hW_nonpos (φ₁ m) x (subset_closure (hK'Ω hx)))⟩)
      hW_ae_tendsto (fun m ↦ hW_meas (φ₁ m))
      (tendstoVaguelyOn_comp_strictMono' hφ₁_mono hνSeq_vague)
  exact ⟨v, (isKHessianDirichletSol_iff ..).mpr ⟨hv_nonneg, hnegv_phi, hv_bdry, hnegv_meas⟩⟩

public section

/-- **Collar-bounded $k$-Hessian Dirichlet existence**: on a bounded uniformly $(k - 1)$-convex
$C^2$ domain $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$) with Trudinger–Wang measure
operator $\mu_{\mathrm{op}}$, every finite Borel measure $\nu$ ($\nu(\Omega) < \infty$) whose
restriction to $\Omega \setminus K$ (for a compact subset $K \subseteq \Omega$) satisfies
$\nu|_{\Omega \setminus K} \le C_0\,dx|_{\Omega \setminus K}$ ($C_0 \ge 0$) admits a weak
$k$-Hessian Dirichlet solution $v$ of $F_k[-v] = \nu$ in $\Omega$. -/
theorem exists_kHessianDirichletSol_of_collar_le_smul_volume
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hν : ν Ω < ⊤)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcollar : ν.restrict (Ω \ K) ≤ ENNReal.ofReal C₀ • volume.restrict (Ω \ K)) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal, IsKHessianDirichletSol k Ω μOp ν v := by
  cases N with
  | zero => omega
  | succ n =>
    exact exists_kHessianDirichletSol_of_collar_aux hk1 hkN hΩ hTW hν hK hKΩ hC₀ hcollar

/-- **Compact-support $k$-Hessian Dirichlet existence**: on a bounded uniformly $(k - 1)$-convex
$C^2$ domain $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$) with Trudinger–Wang measure
operator $\mu_{\mathrm{op}}$, every finite Borel measure $\nu$ ($\nu(\Omega) < \infty$) supported
in a compact subset $K \subseteq \Omega$ ($\nu(\Omega \setminus K) = 0$) admits a weak
$k$-Hessian Dirichlet solution $v$ of $F_k[-v] = \nu$ in $\Omega$. -/
theorem exists_kHessianDirichletSol_of_compact_support
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hν : ν Ω < ⊤)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsupp : ν (Ω \ K) = 0) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal, IsKHessianDirichletSol k Ω μOp ν v := by
  refine exists_kHessianDirichletSol_of_collar_le_smul_volume hk1 hkN hΩ hTW hν hK hKΩ
    (C₀ := 0) le_rfl ?_
  intro s
  have hzero : ν.restrict (Ω \ K) s = 0 := by
    have h1 : ν.restrict (Ω \ K) s ≤ ν.restrict (Ω \ K) univ := measure_mono (subset_univ s)
    rw [Measure.restrict_apply_univ, hsupp] at h1
    exact nonpos_iff_eq_zero.mp h1
  rw [hzero]
  exact zero_le

end

end KHessianCollar

end TauCeti.PDE
