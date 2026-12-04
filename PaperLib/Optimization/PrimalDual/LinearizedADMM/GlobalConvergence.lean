/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.PrimalDual.LinearizedADMM.LyapunovRegularity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Global KKT Convergence and Semi-Linearized Identity-Block Splitting

This module proves global single-point KKT convergence and primal constrained optimality for
two-block Gauss-Seidel linearized alternating direction methods with adaptive penalty on
finite-dimensional real Hilbert spaces, together with unconditional KKT existence under
real-valued coercivity:

- subdifferential demi-closedness (`PaperLib.Optimization.mem_subdifferential_of_tendsto`) and KKT
  optimality of every primal-dual cluster point
  (`PaperLib.Optimization.ladmap_cluster_isTwoBlockKKT`);
- full-sequence global KKT convergence in the fully linearized regime
  `‖A‖ ^ 2 < ηA, ‖B‖ ^ 2 < ηB` (`PaperLib.Optimization.ladmap_tendsto_kkt` and its real-valued
  convex specialization `PaperLib.Optimization.ladmap_tendsto_kkt_real`);
- full-sequence global KKT convergence in the semi-linearized identity-block regime
  `A = id_W, 1 ≤ ηA, ‖B‖ ^ 2 < ηB` (`PaperLib.Optimization.ladmap_semilinear_tendsto_kkt`);
- unconditional KKT existence via open geometric Hahn-Banach separation under coercive real-valued
  convex objectives (`PaperLib.Optimization.exists_semilinear_kkt_of_coercive`) and unconditional
  global convergence (`PaperLib.Optimization.ladmap_semilinear_tendsto_kkt_of_coercive`).

## Main definitions

This module introduces no new definitions and operates on `PaperLib.Optimization.IsTwoBlockKKT`,
`PaperLib.Optimization.IsTwoBlockOpt`, and `PaperLib.Optimization.ladmapTrajectory`.

## Main results

- `PaperLib.Optimization.continuous_of_convexOn_univ`,
  `PaperLib.Optimization.lowerSemicontinuous_coe_of_convexOn_univ`: automatic continuity and lower
  semicontinuity of finite-dimensional real-valued convex functions.
- `PaperLib.Optimization.mem_subdifferential_of_tendsto`,
  `PaperLib.Optimization.ladmap_cluster_isTwoBlockKKT`: subdifferential demi-closedness and
  cluster-point KKT optimality.
- `PaperLib.Optimization.ladmap_tendsto_kkt`, `PaperLib.Optimization.ladmap_tendsto_kkt_real`:
  global single-point KKT convergence for fully linearized ADMM with adaptive penalty.
- `PaperLib.Optimization.ladmap_semilinear_tendsto_kkt`,
  `PaperLib.Optimization.exists_semilinear_kkt_of_coercive`,
  `PaperLib.Optimization.ladmap_semilinear_tendsto_kkt_of_coercive`: semi-linearized identity-block
  global convergence and unconditional KKT existence under coercivity.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
- Z. Lin, R. Liu, and H. Li, *Linearized alternating direction method with parallel splitting and
  adaptive penalty for separable convex programs in machine learning*, Machine Learning **99**
  (2015), 287–325, doi:10.1007/s10994-014-5469-5.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace InnerProduct

namespace PaperLib.Optimization

/-! ### 1. Finite-dimensional convex continuity and subdifferential demi-closedness -/

section ConvexRegularityAndClusterKKT

/-- Real-valued convexity on `Set.univ` implies convexity of the `EReal` epigraph. -/
private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  convert hf.convex_epigraph using 1
  ext ⟨x, r⟩
  simp [EReal.coe_le_coe_iff]

/-- Every real-valued convex function on `Set.univ` over a finite-dimensional real normed space is
continuous. -/
theorem continuous_of_convexOn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Continuous f := by
  simpa only [interior_univ, continuousOn_univ] using hf.continuousOn_interior

/-- Coercing a real-valued convex function on a finite-dimensional real normed space to `EReal`
produces a lower semicontinuous functional. -/
theorem lowerSemicontinuous_coe_of_convexOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_of_convexOn_univ hf)).lowerSemicontinuous

/-- **Demi-closedness of the Hilbert subdifferential**: if `φ : H → EReal` is proper and lower
semicontinuous, `x_j → xInf`, `u_j → uInf`, and `u_j ∈ ∂φ(x_j)` for all `j`, then
`uInf ∈ ∂φ(xInf)`. -/
theorem mem_subdifferential_of_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    {x u : ℕ → H} {xInf uInf : H}
    (hx : Tendsto x atTop (𝓝 xInf)) (hu : Tendsto u atTop (𝓝 uInf))
    (hsub : ∀ j, u j ∈ TauCeti.subdifferential (innerₗ H) φ (x j)) :
    uInf ∈ TauCeti.subdifferential (innerₗ H) φ xInf := by
  have hx_top (j : ℕ) : φ (x j) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hsub j)
  have hxInf_top : φ xInf ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
    set M₀ : ℝ := (φ z₀).toReal - ⟪z₀ - xInf, uInf⟫_ℝ
    have hlim : Tendsto (fun j ↦ (φ z₀).toReal - ⟪z₀ - x j, u j⟫_ℝ) atTop (𝓝 M₀) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.sub hx).inner hu)
    intro htop
    have hev₁ : ∀ᶠ j in atTop, ((M₀ + 1 : ℝ) : EReal) < φ (x j) :=
      hx.eventually ((hlsc.isOpen_preimage ((M₀ + 1 : ℝ) : EReal)).mem_nhds
        (by rw [mem_preimage, mem_Ioi, htop]; exact EReal.coe_lt_top (M₀ + 1)))
    have hev₂ : ∀ᶠ j in atTop, (φ z₀).toReal - ⟪z₀ - x j, u j⟫_ℝ < M₀ + 1 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨j, hj₁, hj₂⟩ := (hev₁.and hev₂).exists
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hsub j) hz₀
    rw [innerₗ_apply_apply] at hineq
    rw [← EReal.coe_toReal (hx_top j) (hφ.ne_bot (x j)), EReal.coe_lt_coe_iff] at hj₁
    linarith
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ.ne_bot hxInf_top).mpr
    fun z hz ↦ ?_
  rw [innerₗ_apply_apply]
  by_contra! hgt
  set δ := (φ xInf).toReal + ⟪z - xInf, uInf⟫_ℝ - (φ z).toReal
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hlt_φ : (((φ xInf).toReal - δ / 2 : ℝ) : EReal) < φ xInf := by
    have hlt_real : (φ xInf).toReal - δ / 2 < (φ xInf).toReal := by linarith [hδ]
    exact (EReal.coe_lt_coe_iff.mpr hlt_real).trans_eq
      (EReal.coe_toReal hxInf_top (hφ.ne_bot xInf))
  have hev_φ : ∀ᶠ j in atTop, (((φ xInf).toReal - δ / 2 : ℝ) : EReal) < φ (x j) :=
    hx.eventually ((hlsc.isOpen_preimage (((φ xInf).toReal - δ / 2 : ℝ) : EReal)).mem_nhds hlt_φ)
  have hpair_lim : Tendsto (fun j ↦ ⟪z - x j, u j⟫_ℝ) atTop (𝓝 ⟪z - xInf, uInf⟫_ℝ) :=
    (tendsto_const_nhds.sub hx).inner hu
  have hev_pair : ∀ᶠ j in atTop, ⟪z - xInf, uInf⟫_ℝ - δ / 2 < ⟪z - x j, u j⟫_ℝ :=
    hpair_lim.eventually (lt_mem_nhds (by linarith [hδ]))
  obtain ⟨j, hj₁, hj₂⟩ := (hev_φ.and hev_pair).exists
  rw [← EReal.coe_toReal (hx_top j) (hφ.ne_bot (x j)), EReal.coe_lt_coe_iff] at hj₁
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hsub j) hz
  rw [innerₗ_apply_apply] at hineq
  dsimp only [δ] at hj₁ hj₂
  linarith

/-- **Cluster-point KKT optimality**: if `ladmapTrajectory` satisfies asymptotic primal-dual
regularity under `0 < β k ≤ βMax` and `w (φ j) → wInf` along a strictly increasing index sequence
`φ`, then `wInf` is a KKT point. -/
theorem ladmap_cluster_isTwoBlockKKT {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA : 0 < ηA) (hηB : 0 < ηB)
    {β : ℕ → ℝ} {βMax : ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : X₁ × X₂ × W)
    (hdx : Tendsto (fun k ↦
      ‖(ladmapTrajectory f g A B c ηA ηB β w₀ (k + 1)).1 -
        (ladmapTrajectory f g A B c ηA ηB β w₀ k).1‖) atTop (𝓝 0))
    (hdy : Tendsto (fun k ↦
      ‖(ladmapTrajectory f g A B c ηA ηB β w₀ (k + 1)).2.1 -
        (ladmapTrajectory f g A B c ηA ηB β w₀ k).2.1‖) atTop (𝓝 0))
    (hdlam : Tendsto (fun k ↦
      ‖(ladmapTrajectory f g A B c ηA ηB β w₀ (k + 1)).2.2 -
        (ladmapTrajectory f g A B c ηA ηB β w₀ k).2.2‖) atTop (𝓝 0))
    (hfeas : Tendsto (fun k ↦
      ‖A (ladmapTrajectory f g A B c ηA ηB β w₀ (k + 1)).1 +
        B (ladmapTrajectory f g A B c ηA ηB β w₀ (k + 1)).2.1 - c‖) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {wInf : X₁ × X₂ × W}
    (hlim : Tendsto (fun j ↦ ladmapTrajectory f g A B c ηA ηB β w₀ (φ j)) atTop (𝓝 wInf)) :
    IsTwoBlockKKT f g A B c wInf := by
  set w := ladmapTrajectory f g A B c ηA ηB β w₀
  have hdx_sub : Tendsto (fun j ↦ (w (φ j + 1)).1 - (w (φ j)).1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hdx.comp hφ.tendsto_atTop)
  have hdy_sub : Tendsto (fun j ↦ (w (φ j + 1)).2.1 - (w (φ j)).2.1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hdy.comp hφ.tendsto_atTop)
  have hdlam_sub : Tendsto (fun j ↦ (w (φ j + 1)).2.2 - (w (φ j)).2.2) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hdlam.comp hφ.tendsto_atTop)
  have hx1 : Tendsto (fun j ↦ (w (φ j + 1)).1) atTop (𝓝 wInf.1) := by
    have h0 : Tendsto (fun j ↦ (w (φ j)).1) atTop (𝓝 wInf.1) :=
      (continuous_fst.tendsto wInf).comp hlim
    simpa only [Function.comp_def, add_zero, add_sub_cancel] using h0.add hdx_sub
  have hy1 : Tendsto (fun j ↦ (w (φ j + 1)).2.1) atTop (𝓝 wInf.2.1) := by
    have h0 : Tendsto (fun j ↦ (w (φ j)).2.1) atTop (𝓝 wInf.2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto wInf).comp hlim
    simpa only [Function.comp_def, add_zero, add_sub_cancel] using h0.add hdy_sub
  have hlam1 : Tendsto (fun j ↦ (w (φ j + 1)).2.2) atTop (𝓝 wInf.2.2) := by
    have h0 : Tendsto (fun j ↦ (w (φ j)).2.2) atTop (𝓝 wInf.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto wInf).comp hlim
    simpa only [Function.comp_def, add_zero, add_sub_cancel] using h0.add hdlam_sub
  have hfeas_lim : A wInf.1 + B wInf.2.1 = c := by
    have hcont : Tendsto (fun j ↦ ‖A (w (φ j + 1)).1 + B (w (φ j + 1)).2.1 - c‖)
        atTop (𝓝 ‖A wInf.1 + B wInf.2.1 - c‖) :=
      (((A.continuous.tendsto wInf.1).comp hx1).add
        ((B.continuous.tendsto wInf.2.1).comp hy1) |>.sub tendsto_const_nhds).norm
    have hzero := tendsto_nhds_unique hcont (hfeas.comp hφ.tendsto_atTop)
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hpert_x : Tendsto (fun j ↦
      β (φ j) • (A.adjoint (A ((w (φ j + 1)).1 - (w (φ j)).1) +
        B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) -
          ηA • ((w (φ j + 1)).1 - (w (φ j)).1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hA_dx : Tendsto (fun j ↦ A ((w (φ j + 1)).1 - (w (φ j)).1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (A.continuous.tendsto 0).comp hdx_sub
    have hB_dy : Tendsto (fun j ↦ B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (B.continuous.tendsto 0).comp hdy_sub
    have hAB : Tendsto (fun j ↦
        A ((w (φ j + 1)).1 - (w (φ j)).1) + B ((w (φ j + 1)).2.1 - (w (φ j)).2.1))
        atTop (𝓝 0) := by
      simpa only [add_zero] using hA_dx.add hB_dy
    have hsum : Tendsto (fun j ↦
        A.adjoint (A ((w (φ j + 1)).1 - (w (φ j)).1) +
          B ((w (φ j + 1)).2.1 - (w (φ j)).2.1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((A.adjoint : W →L[ℝ] X₁).continuous.tendsto 0).comp hAB
    have hinner_zero : Tendsto (fun j ↦
        A.adjoint (A ((w (φ j + 1)).1 - (w (φ j)).1) + B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) -
          ηA • ((w (φ j + 1)).1 - (w (φ j)).1)) atTop (𝓝 0) := by
      simpa only [smul_zero, sub_zero] using hsum.sub (hdx_sub.const_smul ηA)
    have hcap : Tendsto (fun j ↦
        βMax * ‖A.adjoint (A ((w (φ j + 1)).1 - (w (φ j)).1) +
          B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) - ηA • ((w (φ j + 1)).1 - (w (φ j)).1)‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hinner_zero.norm.const_mul βMax
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hcap
    rw [norm_smul, Real.norm_of_nonneg (hβ_pos (φ j)).le]
    exact mul_le_mul_of_nonneg_right (hβ_max (φ j)) (norm_nonneg _)
  have hpert_y : Tendsto (fun j ↦
      β (φ j) • (B.adjoint (B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) -
        ηB • ((w (φ j + 1)).2.1 - (w (φ j)).2.1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hB_dy : Tendsto (fun j ↦ B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (B.continuous.tendsto 0).comp hdy_sub
    have hB_adj : Tendsto (fun j ↦
        B.adjoint (B ((w (φ j + 1)).2.1 - (w (φ j)).2.1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((B.adjoint : W →L[ℝ] X₂).continuous.tendsto 0).comp hB_dy
    have hinner_zero : Tendsto (fun j ↦
        B.adjoint (B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) -
          ηB • ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) atTop (𝓝 0) := by
      simpa only [smul_zero, sub_zero] using hB_adj.sub (hdy_sub.const_smul ηB)
    have hcap : Tendsto (fun j ↦
        βMax * ‖B.adjoint (B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) -
          ηB • ((w (φ j + 1)).2.1 - (w (φ j)).2.1)‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hinner_zero.norm.const_mul βMax
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hcap
    rw [norm_smul, Real.norm_of_nonneg (hβ_pos (φ j)).le]
    exact mul_le_mul_of_nonneg_right (hβ_max (φ j)) (norm_nonneg _)
  rw [isTwoBlockKKT_def]
  refine ⟨hfeas_lim, ?_, ?_⟩
  · have hux_lim : Tendsto (fun j ↦
        -(A.adjoint (w (φ j + 1)).2.2) +
          β (φ j) • (A.adjoint (A ((w (φ j + 1)).1 - (w (φ j)).1) +
            B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) - ηA • ((w (φ j + 1)).1 - (w (φ j)).1)))
        atTop (𝓝 (-(A.adjoint wInf.2.2))) := by
      have hmain : Tendsto (fun j ↦ -(A.adjoint (w (φ j + 1)).2.2))
          atTop (𝓝 (-(A.adjoint wInf.2.2))) :=
        (((A.adjoint : W →L[ℝ] X₁).continuous.tendsto wInf.2.2).comp hlam1).neg
      simpa only [add_zero] using hmain.add hpert_x
    refine mem_subdifferential_of_tendsto hf hf_lsc hx1 hux_lim (fun j ↦ ?_)
    · have hmem := ladmapStepX_subgrad_stepLam_mem hf hf_conv hf_lsc A B c hηA (hβ_pos (φ j))
        (w (φ j)).1 (w (φ j)).2.1 (w (φ j + 1)).2.1 (w (φ j)).2.2
      dsimp only at hmem
      have hx_eq : ladmapStepX f A B c ηA (β (φ j)) (w (φ j)).1 (w (φ j)).2.1 (w (φ j)).2.2 =
          (w (φ j + 1)).1 := by
        dsimp only [w]; rw [ladmapTrajectory_succ, ladmapStep_fst]
      have hlam_eq : ladmapStepLam A B c (β (φ j)) (w (φ j + 1)).1 (w (φ j + 1)).2.1
          (w (φ j)).2.2 = (w (φ j + 1)).2.2 := by
        dsimp only [w]
        rw [ladmapTrajectory_succ, ladmapStep_snd_snd, ladmapStep_fst, ladmapStep_snd_fst]
      rwa [hx_eq, hlam_eq] at hmem
  · have huy_lim : Tendsto (fun j ↦
        -(B.adjoint (w (φ j + 1)).2.2) +
          β (φ j) • (B.adjoint (B ((w (φ j + 1)).2.1 - (w (φ j)).2.1)) -
            ηB • ((w (φ j + 1)).2.1 - (w (φ j)).2.1)))
        atTop (𝓝 (-(B.adjoint wInf.2.2))) := by
      have hmain : Tendsto (fun j ↦ -(B.adjoint (w (φ j + 1)).2.2))
          atTop (𝓝 (-(B.adjoint wInf.2.2))) :=
        (((B.adjoint : W →L[ℝ] X₂).continuous.tendsto wInf.2.2).comp hlam1).neg
      simpa only [add_zero] using hmain.add hpert_y
    refine mem_subdifferential_of_tendsto hg hg_lsc hy1 huy_lim (fun j ↦ ?_)
    · have hmem := ladmapStepY_subgrad_stepLam_mem hg hg_conv hg_lsc A B c hηB (hβ_pos (φ j))
        (w (φ j + 1)).1 (w (φ j)).2.1 (w (φ j)).2.2
      dsimp only at hmem
      have hy_eq : ladmapStepY g A B c ηB (β (φ j)) (w (φ j + 1)).1 (w (φ j)).2.1 (w (φ j)).2.2 =
          (w (φ j + 1)).2.1 := by
        dsimp only [w]; rw [ladmapTrajectory_succ, ladmapStep_snd_fst, ladmapStep_fst]
      have hlam_eq : ladmapStepLam A B c (β (φ j)) (w (φ j + 1)).1 (w (φ j + 1)).2.1
          (w (φ j)).2.2 = (w (φ j + 1)).2.2 := by
        dsimp only [w]
        rw [ladmapTrajectory_succ, ladmapStep_snd_snd, ladmapStep_fst, ladmapStep_snd_fst]
      rwa [hy_eq, hlam_eq] at hmem

end ConvexRegularityAndClusterKKT

/-! ### 2. Full-sequence global convergence on finite-dimensional Hilbert spaces -/

section GlobalConvergence

private lemma tendsto_zero_of_antitone_subseq {V : ℕ → ℝ} (hnn : ∀ k, 0 ≤ V k) (hanti : Antitone V)
    {φ : ℕ → ℕ} (hsub : Tendsto (V ∘ φ) atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε
  obtain ⟨J, hJ⟩ := hsub ε hε
  refine ⟨φ J, fun k hk ↦ ?_⟩
  have hle : V k ≤ V (φ J) := hanti hk
  have hlt : |V (φ J) - 0| < ε := by simpa [Real.dist_eq] using hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)]
  rw [sub_zero, abs_of_nonneg (hnn (φ J))] at hlt
  exact hle.trans_lt hlt

private lemma tendsto_lyapunov_subseq_zero {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : X₁ →L[ℝ] W) {ηA ηB : ℝ} (hηA : 0 ≤ ηA) (hηB : 0 ≤ ηB)
    {β : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ_lo : ∀ k, β₀ ≤ β k)
    {w : ℕ → X₁ × X₂ × W} {wInf : X₁ × X₂ × W} {φ : ℕ → ℕ}
    (hlim : Tendsto (w ∘ φ) atTop (𝓝 wInf)) :
    Tendsto (fun j ↦ ladmapLyapunov A ηA ηB (β (φ j)) (w (φ j)) wInf) atTop (𝓝 0) := by
  have hx_sub : Tendsto (fun j ↦ (w (φ j)).1 - wInf.1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ (w (φ j)).1) atTop (𝓝 wInf.1) :=
      (continuous_fst.tendsto wInf).comp hlim
    simpa only [Function.comp_def, sub_self] using h0.sub (tendsto_const_nhds (x := wInf.1))
  have hy_sub : Tendsto (fun j ↦ (w (φ j)).2.1 - wInf.2.1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ (w (φ j)).2.1) atTop (𝓝 wInf.2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto wInf).comp hlim
    simpa only [Function.comp_def, sub_self] using h0.sub (tendsto_const_nhds (x := wInf.2.1))
  have hlam_sub : Tendsto (fun j ↦ (w (φ j)).2.2 - wInf.2.2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ (w (φ j)).2.2) atTop (𝓝 wInf.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto wInf).comp hlim
    simpa only [Function.comp_def, sub_self] using h0.sub (tendsto_const_nhds (x := wInf.2.2))
  have hx : Tendsto (fun j ↦ ‖(w (φ j)).1 - wInf.1‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_zero, sq, mul_zero] using hx_sub.norm.pow 2
  have hy : Tendsto (fun j ↦ ‖(w (φ j)).2.1 - wInf.2.1‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_zero, sq, mul_zero] using hy_sub.norm.pow 2
  have hlam : Tendsto (fun j ↦ ‖(w (φ j)).2.2 - wInf.2.2‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_zero, sq, mul_zero] using hlam_sub.norm.pow 2
  have hupper : Tendsto (fun j ↦
      ηA * ‖(w (φ j)).1 - wInf.1‖ ^ 2 + ηB * ‖(w (φ j)).2.1 - wInf.2.1‖ ^ 2 +
        β₀⁻¹ ^ 2 * ‖(w (φ j)).2.2 - wInf.2.2‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hx.const_mul ηA).add (hy.const_mul ηB)).add (hlam.const_mul (β₀⁻¹ ^ 2))
  have hlower : Tendsto (fun j ↦ -‖A ((w (φ j)).1 - wInf.1)‖ ^ 2) atTop (𝓝 0) := by
    have hAx_vec : Tendsto (fun j ↦ A ((w (φ j)).1 - wInf.1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (A.continuous.tendsto 0).comp hx_sub
    have hAx : Tendsto (fun j ↦ ‖A ((w (φ j)).1 - wInf.1)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, sq, mul_zero] using hAx_vec.norm.pow 2
    simpa only [neg_zero] using hAx.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [ladmapLyapunov_def]
    have h1 : 0 ≤ ηA * ‖(w (φ j)).1 - wInf.1‖ ^ 2 := mul_nonneg hηA (sq_nonneg _)
    have h2 : 0 ≤ ηB * ‖(w (φ j)).2.1 - wInf.2.1‖ ^ 2 := mul_nonneg hηB (sq_nonneg _)
    have h3 : 0 ≤ (β (φ j))⁻¹ ^ 2 * ‖(w (φ j)).2.2 - wInf.2.2‖ ^ 2 := by positivity
    linarith
  · rw [ladmapLyapunov_def]
    have hinv : (β (φ j))⁻¹ ≤ β₀⁻¹ := inv_anti₀ hβ₀ (hβ_lo (φ j))
    have hinv_sq : (β (φ j))⁻¹ ^ 2 ≤ β₀⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hβ₀.le.trans (hβ_lo (φ j)))) hinv 2
    have hmul := mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg ‖(w (φ j)).2.2 - wInf.2.2‖)
    linarith [sq_nonneg ‖A ((w (φ j)).1 - wInf.1)‖]

/-- **Global single-point KKT convergence of fully linearized ADMM** (`‖A‖ ^ 2 < ηA`,
`‖B‖ ^ 2 < ηB`) for proper convex lower semicontinuous potentials on finite-dimensional real
Hilbert spaces. -/
theorem ladmap_tendsto_kkt {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA : ‖A‖ ^ 2 < ηA) (hηB : ‖B‖ ^ 2 < ηB)
    {β : ℕ → ℝ} {β₀ βMax : ℝ} (hβ₀ : 0 < β₀) (hβ_lo : ∀ k, β₀ ≤ β k)
    (hβ_mono : ∀ k, β k ≤ β (k + 1)) (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : X₁ × X₂ × W) (hex_kkt : ∃ wStar, IsTwoBlockKKT f g A B c wStar) :
    ∃ wInf : X₁ × X₂ × W,
      IsTwoBlockKKT f g A B c wInf ∧
      IsTwoBlockOpt f g A B c wInf.1 wInf.2.1 ∧
      Tendsto (ladmapTrajectory f g A B c ηA ηB β w₀) atTop (𝓝 wInf) := by
  obtain ⟨wStar, hwStar⟩ := hex_kkt
  have hηA_pos : 0 < ηA := (sq_nonneg ‖A‖).trans_lt hηA
  have hηB_pos : 0 < ηB := (sq_nonneg ‖B‖).trans_lt hηB
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ hβ₀.trans_le (hβ_lo k)
  have hβMax_pos : 0 < βMax := (hβ_pos 0).trans_le (hβ_max 0)
  set w := ladmapTrajectory f g A B c ηA ηB β w₀
  obtain ⟨Mx, hMx⟩ := ladmapTrajectory_bounded_x hf hf_conv hf_lsc hg hg_conv hg_lsc
    A B c hηA hηB_pos hηB.le hβ_pos hβ_mono w₀ hwStar
  obtain ⟨My, Mlam, hMyMlam⟩ := ladmapTrajectory_bounded_y_lam hf hf_conv hf_lsc hg hg_conv hg_lsc
    A B c hηA_pos hηB_pos hηA.le hηB.le hβ_pos hβ_mono hβ_max w₀ hwStar
  set R : ℝ := max Mx (max My Mlam)
  have hmem : ∀ k, w k ∈ Metric.closedBall (0 : X₁ × X₂ × W) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    have h2 : max ‖(w k).2.1‖ ‖(w k).2.2‖ ≤ max My Mlam :=
      max_le ((hMyMlam k).1.trans (le_max_left My Mlam))
        ((hMyMlam k).2.trans (le_max_right My Mlam))
    exact max_le ((hMx k).trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
  obtain ⟨wInf, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : X₁ × X₂ × W) R).isSeqCompact hmem
  obtain ⟨hdy, hfeas, hdlam, _, _⟩ := ladmapTrajectory_tendsto_regularity_base
    hf hf_conv hf_lsc hg hg_conv hg_lsc A B c hηA_pos hηA.le hηB hβ_pos hβ_mono hβ_max w₀ hwStar
  have hdx := ladmapTrajectory_tendsto_dx_zero
    hf hf_conv hf_lsc hg hg_conv hg_lsc A B c hηA hηB_pos hηB.le hβ_pos hβ_mono hβ_max w₀ hwStar
  have hwInf : IsTwoBlockKKT f g A B c wInf :=
    ladmap_cluster_isTwoBlockKKT hf hf_conv hf_lsc hg hg_conv hg_lsc A B c hηA_pos hηB_pos
      hβ_pos hβ_max w₀ hdx hdy hdlam hfeas hφ_mono hφ_lim
  have hV_anti := antitone_ladmapLyapunov_trajectory hf hf_conv hf_lsc hg hg_conv hg_lsc
    A B c hηA_pos hηB_pos hηA.le hηB.le hβ_pos hβ_mono w₀ hwInf
  have hV_zero : Tendsto (fun k ↦ ladmapLyapunov A ηA ηB (β k) (w k) wInf) atTop (𝓝 0) :=
    tendsto_zero_of_antitone_subseq
      (fun k ↦ ladmapLyapunov_nonneg A hηA.le hηB_pos.le (β k) (w k) wInf) hV_anti
      (tendsto_lyapunov_subseq_zero A hηA_pos.le hηB_pos.le hβ₀ hβ_lo hφ_lim)
  have hx_lim : Tendsto (fun k ↦ (w k).1) atTop (𝓝 wInf.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgap : 0 < ηA - ‖A‖ ^ 2 := sub_pos.mpr hηA
    have hsq : Tendsto (fun k ↦ ‖(w k).1 - wInf.1‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hV_zero.div_const (ηA - ‖A‖ ^ 2))
      rw [le_div_iff₀ hgap, mul_comm]
      have hlow := ladmapLyapunov_lower_bound A ηA ηB (β k) (w k) wInf
      have h2 : 0 ≤ ηB * ‖(w k).2.1 - wInf.2.1‖ ^ 2 := mul_nonneg hηB_pos.le (sq_nonneg _)
      have h3 : 0 ≤ (β k)⁻¹ ^ 2 * ‖(w k).2.2 - wInf.2.2‖ ^ 2 := by positivity
      linarith
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hy_lim : Tendsto (fun k ↦ (w k).2.1) atTop (𝓝 wInf.2.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖(w k).2.1 - wInf.2.1‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hV_zero.div_const ηB)
      rw [le_div_iff₀ hηB_pos, mul_comm]
      have hlow := ladmapLyapunov_lower_bound A ηA ηB (β k) (w k) wInf
      have h1 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(w k).1 - wInf.1‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hηA.le) (sq_nonneg _)
      have h3 : 0 ≤ (β k)⁻¹ ^ 2 * ‖(w k).2.2 - wInf.2.2‖ ^ 2 := by positivity
      linarith
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hlam_lim : Tendsto (fun k ↦ (w k).2.2) atTop (𝓝 wInf.2.2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖(w k).2.2 - wInf.2.2‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hV_zero.const_mul (βMax ^ 2))
      have hlow := ladmapLyapunov_lower_bound A ηA ηB (β k) (w k) wInf
      have h1 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(w k).1 - wInf.1‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hηA.le) (sq_nonneg _)
      have h2 : 0 ≤ ηB * ‖(w k).2.1 - wInf.2.1‖ ^ 2 := mul_nonneg hηB_pos.le (sq_nonneg _)
      have hinv : βMax⁻¹ ≤ (β k)⁻¹ := inv_anti₀ (hβ_pos k) (hβ_max k)
      have hinv_sq : βMax⁻¹ ^ 2 ≤ (β k)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hβMax_pos.le) hinv 2
      have hmul : βMax⁻¹ ^ 2 * ‖(w k).2.2 - wInf.2.2‖ ^ 2 ≤
          ladmapLyapunov A ηA ηB (β k) (w k) wInf := by
        have := mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg ‖(w k).2.2 - wInf.2.2‖)
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg βMax)
      have hne : βMax ≠ 0 := hβMax_pos.ne'
      have hsimp : βMax ^ 2 * (βMax⁻¹ ^ 2 * ‖(w k).2.2 - wInf.2.2‖ ^ 2) =
          ‖(w k).2.2 - wInf.2.2‖ ^ 2 := by field_simp [hne]
      linarith
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  refine ⟨wInf, hwInf, hwInf.isTwoBlockOpt hf.ne_bot hg.ne_bot, ?_⟩
  simpa only [Prod.mk.eta] using hx_lim.prodMk_nhds (hy_lim.prodMk_nhds hlam_lim)

/-- **Global single-point KKT convergence for real-valued convex functions** on finite-dimensional
real Hilbert spaces (`ConvexOn ℝ Set.univ f` and `ConvexOn ℝ Set.univ g` supply properness and
lower semicontinuity automatically). -/
theorem ladmap_tendsto_kkt_real {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : X₁ → ℝ} {g : X₂ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA : ‖A‖ ^ 2 < ηA) (hηB : ‖B‖ ^ 2 < ηB)
    {β : ℕ → ℝ} {β₀ βMax : ℝ} (hβ₀ : 0 < β₀) (hβ_lo : ∀ k, β₀ ≤ β k)
    (hβ_mono : ∀ k, β k ≤ β (k + 1)) (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : X₁ × X₂ × W)
    (hex_kkt : ∃ wStar, IsTwoBlockKKT (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A B c
      wStar) :
    ∃ wInf : X₁ × X₂ × W,
      IsTwoBlockKKT (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A B c wInf ∧
      IsTwoBlockOpt (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A B c wInf.1 wInf.2.1 ∧
      Tendsto (ladmapTrajectory (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A B c ηA ηB β w₀)
        atTop (𝓝 wInf) :=
  ladmap_tendsto_kkt (TauCeti.isProper_coe f) (convex_epigraph_coe_of_convexOn hf)
    (lowerSemicontinuous_coe_of_convexOn_univ hf) (TauCeti.isProper_coe g)
    (convex_epigraph_coe_of_convexOn hg) (lowerSemicontinuous_coe_of_convexOn_univ hg)
    A B c hηA hηB hβ₀ hβ_lo hβ_mono hβ_max w₀ hex_kkt

/-! ### 3. Semi-linearized identity-block convergence and open Hahn-Banach KKT existence -/

/-- **Global single-point KKT convergence in the semi-linearized identity-block regime**
(`A = id_W`, `1 ≤ ηA`, `‖B‖ ^ 2 < ηB`), covering exact first-block proximal updates (`ηA = 1`). -/
theorem ladmap_semilinear_tendsto_kkt {X₂ W : Type*}
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : W → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : W × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA : 1 ≤ ηA) (hηB : ‖B‖ ^ 2 < ηB)
    {β : ℕ → ℝ} {β₀ βMax : ℝ} (hβ₀ : 0 < β₀) (hβ_lo : ∀ k, β₀ ≤ β k)
    (hβ_mono : ∀ k, β k ≤ β (k + 1)) (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : W × X₂ × W)
    (hex_kkt : ∃ wStar, IsTwoBlockKKT f g (ContinuousLinearMap.id ℝ W) B c wStar) :
    ∃ wInf : W × X₂ × W,
      IsTwoBlockKKT f g (ContinuousLinearMap.id ℝ W) B c wInf ∧
      IsTwoBlockOpt f g (ContinuousLinearMap.id ℝ W) B c wInf.1 wInf.2.1 ∧
      Tendsto (ladmapTrajectory f g (ContinuousLinearMap.id ℝ W) B c ηA ηB β w₀)
        atTop (𝓝 wInf) := by
  obtain ⟨wStar, hwStar⟩ := hex_kkt
  let A : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
  have hA_norm : ‖A‖ ^ 2 ≤ ηA := by
    have hid_le : ‖A‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hid_le 2
    linarith
  have hηA_pos : 0 < ηA := zero_lt_one.trans_le hηA
  have hηB_pos : 0 < ηB := (sq_nonneg ‖B‖).trans_lt hηB
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ hβ₀.trans_le (hβ_lo k)
  have hβMax_pos : 0 < βMax := (hβ_pos 0).trans_le (hβ_max 0)
  set w := ladmapTrajectory f g A B c ηA ηB β w₀
  obtain ⟨Mx, hMx⟩ := ladmapTrajectory_bounded_x_of_id hf hf_conv hf_lsc hg hg_conv hg_lsc
    B c hηA hηB_pos hηB.le hβ₀ hβ_lo hβ_mono hβ_max w₀ hwStar
  obtain ⟨My, Mlam, hMyMlam⟩ := ladmapTrajectory_bounded_y_lam hf hf_conv hf_lsc hg hg_conv hg_lsc
    A B c hηA_pos hηB_pos hA_norm hηB.le hβ_pos hβ_mono hβ_max w₀ hwStar
  set R : ℝ := max Mx (max My Mlam)
  have hmem : ∀ k, w k ∈ Metric.closedBall (0 : W × X₂ × W) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    have h2 : max ‖(w k).2.1‖ ‖(w k).2.2‖ ≤ max My Mlam :=
      max_le ((hMyMlam k).1.trans (le_max_left My Mlam))
        ((hMyMlam k).2.trans (le_max_right My Mlam))
    exact max_le ((hMx k).trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
  obtain ⟨wInf, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : W × X₂ × W) R).isSeqCompact hmem
  obtain ⟨hdy, hfeas, hdlam, _, _⟩ := ladmapTrajectory_tendsto_regularity_base
    hf hf_conv hf_lsc hg hg_conv hg_lsc A B c hηA_pos hA_norm hηB hβ_pos hβ_mono hβ_max w₀ hwStar
  have hdx := ladmapTrajectory_tendsto_dx_zero_of_id
    hf hf_conv hf_lsc hg hg_conv hg_lsc B c hηA hηB hβ_pos hβ_mono hβ_max w₀ hwStar
  have hwInf : IsTwoBlockKKT f g A B c wInf :=
    ladmap_cluster_isTwoBlockKKT hf hf_conv hf_lsc hg hg_conv hg_lsc A B c hηA_pos hηB_pos
      hβ_pos hβ_max w₀ hdx hdy hdlam hfeas hφ_mono hφ_lim
  have hV_anti := antitone_ladmapLyapunov_trajectory hf hf_conv hf_lsc hg hg_conv hg_lsc
    A B c hηA_pos hηB_pos hA_norm hηB.le hβ_pos hβ_mono w₀ hwInf
  have hV_zero : Tendsto (fun k ↦ ladmapLyapunov A ηA ηB (β k) (w k) wInf) atTop (𝓝 0) :=
    tendsto_zero_of_antitone_subseq
      (fun k ↦ ladmapLyapunov_nonneg A hA_norm hηB_pos.le (β k) (w k) wInf) hV_anti
      (tendsto_lyapunov_subseq_zero A hηA_pos.le hηB_pos.le hβ₀ hβ_lo hφ_lim)
  have hy_lim : Tendsto (fun k ↦ (w k).2.1) atTop (𝓝 wInf.2.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖(w k).2.1 - wInf.2.1‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hV_zero.div_const ηB)
      rw [le_div_iff₀ hηB_pos, mul_comm]
      have hlow := ladmapLyapunov_lower_bound A ηA ηB (β k) (w k) wInf
      have h1 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(w k).1 - wInf.1‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hA_norm) (sq_nonneg _)
      have h3 : 0 ≤ (β k)⁻¹ ^ 2 * ‖(w k).2.2 - wInf.2.2‖ ^ 2 := by positivity
      linarith
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hlam_lim : Tendsto (fun k ↦ (w k).2.2) atTop (𝓝 wInf.2.2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖(w k).2.2 - wInf.2.2‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hV_zero.const_mul (βMax ^ 2))
      have hlow := ladmapLyapunov_lower_bound A ηA ηB (β k) (w k) wInf
      have h1 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(w k).1 - wInf.1‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hA_norm) (sq_nonneg _)
      have h2 : 0 ≤ ηB * ‖(w k).2.1 - wInf.2.1‖ ^ 2 := mul_nonneg hηB_pos.le (sq_nonneg _)
      have hinv : βMax⁻¹ ≤ (β k)⁻¹ := inv_anti₀ (hβ_pos k) (hβ_max k)
      have hinv_sq : βMax⁻¹ ^ 2 ≤ (β k)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hβMax_pos.le) hinv 2
      have hmul : βMax⁻¹ ^ 2 * ‖(w k).2.2 - wInf.2.2‖ ^ 2 ≤
          ladmapLyapunov A ηA ηB (β k) (w k) wInf := by
        have := mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg ‖(w k).2.2 - wInf.2.2‖)
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg βMax)
      have hne : βMax ≠ 0 := hβMax_pos.ne'
      have hsimp : βMax ^ 2 * (βMax⁻¹ ^ 2 * ‖(w k).2.2 - wInf.2.2‖ ^ 2) =
          ‖(w k).2.2 - wInf.2.2‖ ^ 2 := by field_simp [hne]
      linarith
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hx_lim : Tendsto (fun k ↦ (w k).1) atTop (𝓝 wInf.1) := by
    have hres_vec : Tendsto (fun k ↦ (w (k + 1)).1 + B (w (k + 1)).2.1 - c) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hfeas
    have hBy_lim : Tendsto (fun k ↦ B (w (k + 1)).2.1) atTop (𝓝 (B wInf.2.1)) :=
      (B.continuous.tendsto wInf.2.1).comp (hy_lim.comp (tendsto_add_atTop_nat 1))
    have hx_succ : Tendsto (fun k ↦ (w (k + 1)).1) atTop (𝓝 wInf.1) := by
      have hc_eq : wInf.1 = 0 - B wInf.2.1 + c := by
        have hf_eq : wInf.1 + B wInf.2.1 = c := hwInf.feasible
        rw [← hf_eq]; abel
      have hcomb := (hres_vec.sub hBy_lim).add (tendsto_const_nhds (x := c))
      rw [← hc_eq] at hcomb
      refine hcomb.congr fun k ↦ ?_
      abel
    exact (tendsto_add_atTop_iff_nat 1).mp hx_succ
  refine ⟨wInf, hwInf, hwInf.isTwoBlockOpt hf.ne_bot hg.ne_bot, ?_⟩
  simpa only [Prod.mk.eta] using hx_lim.prodMk_nhds (hy_lim.prodMk_nhds hlam_lim)

/-- **Unconditional KKT existence via open Hahn-Banach separation**: if `f : W → ℝ` and
`g : X₂ → ℝ` are convex on `Set.univ` over finite-dimensional real Hilbert spaces and
`y ↦ f (c - B y) + g y` is coercive (`∀ M, ∃ R, ∀ y, R < ‖y‖ → M < f (c - B y) + g y`), then
`min_{x + B y = c} f(x) + g(y)` admits a KKT triple `(xStar, yStar, lamStar)`. -/
theorem exists_semilinear_kkt_of_coercive {X₂ W : Type*}
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : W → ℝ} {g : X₂ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (B : X₂ →L[ℝ] W) (c : W)
    (hcoercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y : X₂, R < ‖y‖ → M < f (c - B y) + g y) :
    ∃ wStar : W × X₂ × W,
      IsTwoBlockKKT (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal))
        (ContinuousLinearMap.id ℝ W) B c wStar := by
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf
  have hg_cont : Continuous g := continuous_of_convexOn_univ hg
  let obj : X₂ → ℝ := fun y ↦ f (c - B y) + g y
  have hobj_cont : Continuous obj :=
    (hf_cont.comp (continuous_const.sub B.continuous)).add hg_cont
  obtain ⟨R₀, hR₀⟩ := hcoercive (obj 0)
  set R := max R₀ 0
  have h0_mem : (0 : X₂) ∈ Metric.closedBall (0 : X₂) R := by simp [R]
  obtain ⟨yStar, _, hy_ball⟩ :=
    (isCompact_closedBall (0 : X₂) R).exists_isMinOn ⟨0, h0_mem⟩ hobj_cont.continuousOn
  have hy_global (y : X₂) : obj yStar ≤ obj y := by
    by_cases hy : y ∈ Metric.closedBall (0 : X₂) R
    · exact hy_ball hy
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have h0 : obj yStar ≤ obj 0 := hy_ball h0_mem
      have hgt : obj 0 < obj y := hR₀ y ((le_max_left R₀ 0).trans_lt hy)
      linarith
  set xStar : W := c - B yStar
  let S : Set (W × ℝ) := {p | f p.1 < p.2}
  let T : Set (W × ℝ) := {p | ∃ y : X₂, p.1 = c - B y ∧ p.2 ≤ f xStar + g yStar - g y}
  have hS_open : IsOpen S := isOpen_lt (hf_cont.comp continuous_fst) continuous_snd
  have hS_conv : Convex ℝ S := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change f (a • p₁.1 + b • p₂.1) < a * p₁.2 + b * p₂.2
    have hcvx := hf.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
    simp only [smul_eq_mul] at hcvx
    have hp₁' : f p₁.1 < p₁.2 := hp₁
    have hp₂' : f p₂.1 < p₂.2 := hp₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab hcvx ⊢; subst hab; linarith
    · nlinarith
  have hT_conv : Convex ℝ T := by
    rintro ⟨x₁, s₁⟩ ⟨y₁, hx₁, hs₁⟩ ⟨x₂, s₂⟩ ⟨y₂, hx₂, hs₂⟩ a b ha hb hab
    dsimp only at hx₁ hx₂ hs₁ hs₂
    subst hx₁; subst hx₂
    refine ⟨a • y₁ + b • y₂, ?_, ?_⟩
    · change a • (c - B y₁) + b • (c - B y₂) = c - B (a • y₁ + b • y₂)
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      calc a • c - a • B y₁ + (b • c - b • B y₂)
          = (a + b) • c - (a • B y₁ + b • B y₂) := by module
        _ = c - (a • B y₁ + b • B y₂) := by rw [hab, one_smul]
    · change a * s₁ + b * s₂ ≤ f xStar + g yStar - g (a • y₁ + b • y₂)
      have hg_cvx := hg.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
      simp only [smul_eq_mul] at hg_cvx
      have h1 := mul_le_mul_of_nonneg_left hs₁ ha
      have h2 := mul_le_mul_of_nonneg_left hs₂ hb
      have hab_eq : (a + b) * (f xStar + g yStar) = f xStar + g yStar := by rw [hab, one_mul]
      linarith
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro ⟨x, t⟩ hS ⟨y, hx, ht⟩
    dsimp only at hx ht
    subst hx
    have hlt : f (c - B y) < t := hS
    have hmin := hy_global y
    dsimp only [obj, xStar] at hmin ht
    linarith
  obtain ⟨L, u, hLS, hLT⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hdisj
  have hdecomp (x : W) (t : ℝ) : L (x, t) = L (x, 0) + t * L (0, 1) := by
    have hsplit : ((x, t) : W × ℝ) = (x, 0) + t • (0, 1) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hu_le : u ≤ L (xStar, f xStar) :=
    hLT (xStar, f xStar) ⟨yStar, rfl, by linarith⟩
  have hα_neg : L (0, 1) < 0 := by
    have h1 := hLS (xStar, f xStar + 1) (by change f xStar < f xStar + 1; linarith)
    have h2 := hu_le
    rw [hdecomp xStar (f xStar + 1)] at h1
    rw [hdecomp xStar (f xStar)] at h2
    linarith
  set γ : ℝ := -L (0, 1)
  have hγ_pos : 0 < γ := neg_pos.mpr hα_neg
  have hu_eq : L (xStar, f xStar) = u := by
    refine le_antisymm ?_ hu_le
    by_contra! hgt
    set ε : ℝ := (L (xStar, f xStar) - u) / (2 * γ)
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
    have hS_ε := hLS (xStar, f xStar + ε) (by change f xStar < f xStar + ε; linarith)
    rw [hdecomp xStar (f xStar + ε)] at hS_ε
    have hL01 : L (0, 1) = -γ := by dsimp only [γ]; ring
    have hcalc : ε * L (0, 1) = -(L (xStar, f xStar) - u) / 2 := by
      rw [hL01]; dsimp only [ε]; field_simp [hγ_pos.ne']
    have hbase := hdecomp xStar (f xStar)
    linarith
  let ℓ : StrongDual ℝ W := -(γ⁻¹ • (L.comp (ContinuousLinearMap.inl ℝ W ℝ)))
  let lamStar : W := (InnerProductSpace.toDual ℝ W).symm ℓ
  have hlam_inner (w : W) : ⟪lamStar, w⟫_ℝ = -(γ⁻¹ * L (w, 0)) := by
    change ((InnerProductSpace.toDual ℝ W) lamStar) w = _
    simp [lamStar, ℓ]
  have hL_sub (w₁ w₂ : W) : L (w₁ - w₂, 0) = L (w₁, 0) - L (w₂, 0) := by
    rw [show ((w₁ - w₂, (0 : ℝ)) : W × ℝ) = (w₁, 0) - (w₂, 0) by ext <;> simp, map_sub]
  refine ⟨(xStar, yStar, lamStar), isTwoBlockKKT_coe_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · dsimp only [ContinuousLinearMap.id_apply, xStar]; abel
  · intro x
    dsimp only
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.id_apply,
      real_inner_comm, hlam_inner, hL_sub]
    have hle_L : L (x, 0) - L (xStar, 0) ≤ γ * (f x - f xStar) := by
      by_contra! hgt
      set ε : ℝ := (L (x, 0) - L (xStar, 0) - γ * (f x - f xStar)) / (2 * γ)
      have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
      have hS_x := hLS (x, f x + ε) (by change f x < f x + ε; linarith)
      rw [← hu_eq, hdecomp x (f x + ε), hdecomp xStar (f xStar)] at hS_x
      have hL01 : L (0, 1) = -γ := by dsimp only [γ]; ring
      have hcalc : (f x + ε) * L (0, 1) - f xStar * L (0, 1) =
          -γ * (f x - f xStar) - (L (x, 0) - L (xStar, 0) - γ * (f x - f xStar)) / 2 := by
        rw [hL01]; dsimp only [ε]; field_simp [hγ_pos.ne']; ring
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hle_L (inv_nonneg.mpr hγ_pos.le)
    rw [inv_mul_cancel_left₀ hγ_pos.ne'] at hdiv
    linarith [hdiv]
  · intro y
    dsimp only
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, hlam_inner]
    have hT_y := hLT (c - B y, f xStar + g yStar - g y) ⟨y, rfl, le_rfl⟩
    rw [← hu_eq, hdecomp xStar (f xStar), hdecomp (c - B y) (f xStar + g yStar - g y)] at hT_y
    have hL_diff : L (c - B y, 0) - L (xStar, 0) = -L (B (y - yStar), 0) := by
      rw [← hL_sub, show c - B y - xStar = -B (y - yStar) by dsimp only [xStar]; rw [map_sub]; abel,
        show ((-B (y - yStar), (0 : ℝ)) : W × ℝ) = -(B (y - yStar), 0) by ext <;> simp, map_neg]
    have hle_B : γ * (g yStar - g y) ≤ -L (B (y - yStar), 0) := by
      dsimp only [γ]; linarith
    have hdiv := mul_le_mul_of_nonneg_left hle_B (inv_nonneg.mpr hγ_pos.le)
    rw [inv_mul_cancel_left₀ hγ_pos.ne', mul_neg] at hdiv
    linarith [hdiv]

/-- **Unconditional semi-linearized ADMM global convergence under real-valued coercivity**:
requires zero external KKT-existence assumptions. -/
theorem ladmap_semilinear_tendsto_kkt_of_coercive {X₂ W : Type*}
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : W → ℝ} {g : X₂ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (B : X₂ →L[ℝ] W) (c : W)
    (hcoercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y : X₂, R < ‖y‖ → M < f (c - B y) + g y)
    {ηA ηB : ℝ} (hηA : 1 ≤ ηA) (hηB : ‖B‖ ^ 2 < ηB)
    {β : ℕ → ℝ} {β₀ βMax : ℝ} (hβ₀ : 0 < β₀) (hβ_lo : ∀ k, β₀ ≤ β k)
    (hβ_mono : ∀ k, β k ≤ β (k + 1)) (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : W × X₂ × W) :
    ∃ wInf : W × X₂ × W,
      IsTwoBlockKKT (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal))
        (ContinuousLinearMap.id ℝ W) B c wInf ∧
      IsTwoBlockOpt (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal))
        (ContinuousLinearMap.id ℝ W) B c wInf.1 wInf.2.1 ∧
      Tendsto (ladmapTrajectory (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal))
        (ContinuousLinearMap.id ℝ W) B c ηA ηB β w₀) atTop (𝓝 wInf) :=
  ladmap_semilinear_tendsto_kkt (TauCeti.isProper_coe f) (convex_epigraph_coe_of_convexOn hf)
    (lowerSemicontinuous_coe_of_convexOn_univ hf) (TauCeti.isProper_coe g)
    (convex_epigraph_coe_of_convexOn hg) (lowerSemicontinuous_coe_of_convexOn_univ hg)
    B c hηA hηB hβ₀ hβ_lo hβ_mono hβ_max w₀
    (exists_semilinear_kkt_of_coercive hf hg B c hcoercive)

/-- Non-vacuity witness for `ladmap_semilinear_tendsto_kkt_of_coercive` on `ℝ`: the quadratic
splitting problem `min_{x + y = 1} x^2 + y^2` satisfies all hypotheses and converges globally from
`(0, 0, 0)`. -/
theorem exists_nontrivial_ladmap_tendsto_kkt :
    Nontrivial ℝ ∧
      ∃ wInf : ℝ × ℝ × ℝ,
        IsTwoBlockKKT (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal))
          (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) wInf ∧
        Tendsto (ladmapTrajectory (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal))
          (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal))
          (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) 1 2
          (fun _ ↦ 1) (0, 0, 0)) atTop (𝓝 wInf) := by
  have hsq_cvx : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      linear_combination (a * x ^ 2 + b * y ^ 2) * hab.symm
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have hcoercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y : ℝ, R < ‖y‖ → M < (1 - y) ^ 2 + y ^ 2 := fun M ↦ by
    refine ⟨max (|M| + 1) 1, fun y hy ↦ ?_⟩
    rw [Real.norm_eq_abs, max_lt_iff] at hy
    obtain ⟨h1, h2⟩ := hy
    have hy2 : |M| + 1 < y ^ 2 := by nlinarith [sq_abs y]
    nlinarith [le_abs_self M, sq_nonneg (1 - y)]
  have hηB : ‖ContinuousLinearMap.id ℝ ℝ‖ ^ 2 < (2 : ℝ) := by
    have hle : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  obtain ⟨wInf, hkkt, _, hlim⟩ := ladmap_semilinear_tendsto_kkt_of_coercive
    hsq_cvx hsq_cvx (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) hcoercive le_rfl hηB
    zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (0, 0, 0)
  exact ⟨inferInstance, wInf, hkkt, hlim⟩

end GlobalConvergence

end PaperLib.Optimization
