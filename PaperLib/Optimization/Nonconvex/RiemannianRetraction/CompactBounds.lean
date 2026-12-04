/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Nonconvex.RiemannianRetraction.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Global Lipschitz and Quadratic Deviation Bounds for Retractions on Compact Submanifolds

Existence of global first- and second-order ambient deviation bounds
`HasRetractionLipschitzBounds R φ α β` for any `C²` retraction `R` on any finite-dimensional
compact `C²` boundaryless Riemannian manifold `M` along any `C²` isometric immersion `φ : M → F`
into a real inner product space `F` (Boumal–Absil–Cartis 2019, Appendix B), proved directly from
chart mean-value estimates on the tangent bundle and compactness of `M`, together with `C^m`
total-space smoothness and compact-manifold instantiation for `sphereRadialRetraction` on the
round unit sphere `Sⁿ`.

## Main declarations

- `exists_hasRetractionLipschitzBounds_of_continuousMetric`: existence of `(α, β)` ambient
  Lipschitz and quadratic deviation bounds assuming a continuous Riemannian metric.
- `exists_hasRetractionLipschitzBounds_of_compactSpace`: existence of `(α, β)` ambient Lipschitz
  and quadratic deviation bounds for a `C^k` Riemannian metric (`IsContMDiffRiemannianBundle`).
- `contMDiff_sphereRadialRetraction_tangentBundle`: `C^m` smoothness of the total-space map
  `fun z : TangentBundle (𝓡 n) (Metric.sphere (0 : F) 1) ↦ sphereRadialRetraction n z.proj z.2`.
- `exists_hasRetractionLipschitzBounds_sphereRadialRetraction`: instantiation of
  `exists_hasRetractionLipschitzBounds_of_compactSpace` on `Metric.sphere (0 : F) 1`.
-/

public section

open Bundle Filter Function Manifold Metric Set TauCeti TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace PaperLib.Optimization.RiemannianRetraction

/-! ### 1. Local Chart Bounds and Global Compact Submanifold Theorem -/

section CompactManifoldBounds

private lemma exists_local_retraction_bounds_at_zeroSection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (R : PaperLib.Optimization.RiemannianRetraction I M)
    (hR : ContMDiff I.tangent I 2 (fun z : TangentBundle I M ↦ R z.proj z.2))
    {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) 2 φ) (p : M) :
    ∃ (W : Set M) (δ : ℝ), IsOpen W ∧ p ∈ W ∧ 0 < δ ∧
      ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
        ∀ x ∈ W, ∀ u : TangentSpace I x, ‖u‖ ≤ δ →
          ‖φ (R x u) - φ x‖ ≤ K₁ * ‖u‖ ∧
          ‖φ (R x u) - φ x - mvfderiv I φ x u‖ ≤ K₂ * ‖u‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  let z₀ : TangentBundle I M := zeroSection E (TangentSpace I) p
  let e := extChartAt I p
  let tr := trivializationAt E (TangentSpace I) p
  let eT := extChartAt I.tangent z₀
  let Φ : TangentBundle I M → F := fun z ↦ φ (R z.proj z.2)
  have hΦ : ContMDiff I.tangent 𝓘(ℝ, F) 2 Φ := hφ.comp hR
  let ψ : E × E → F := Φ ∘ eT.symm
  have hrange : Set.range I.tangent = Set.univ := by
    change Set.range (I.prod 𝓘(ℝ, E)) = Set.univ
    exact ModelWithCorners.range_eq_univ (I.prod 𝓘(ℝ, E))
  have heT_z₀ : eT z₀ = (e p, 0) := by
    have hp_base : p ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
    change extChartAt (I.prod 𝓘(ℝ, E)) z₀ z₀ = (e p, 0)
    rw [FiberBundle.extChartAt]
    simp only [z₀, zeroSection_proj, PartialEquiv.coe_trans, PartialEquiv.prod_coe,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq]
    have htr0 : tr.toPartialEquiv (zeroSection E (TangentSpace I) p) = (p, 0) :=
      tr.zeroSection ℝ hp_base
    rw [show (trivializationAt E (TangentSpace I) p).toPartialEquiv
      (zeroSection E (TangentSpace I) p) = (p, 0) from htr0]
  have hψ_at : ContDiffAt ℝ 2 ψ (e p, 0) := by
    have h1 := (contMDiffAt_iff.mp (hΦ z₀)).2
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, hrange,
      contDiffWithinAt_univ, heT_z₀] at h1
    exact h1
  obtain ⟨U₀, hU₀_mem, hψ_cd0⟩ := hψ_at.contDiffOn le_rfl (by simp)
  have htgt_mem : eT.target ∈ 𝓝 (e p, (0 : E)) := by
    rw [← heT_z₀]
    exact extChartAt_target_mem_nhds z₀
  obtain ⟨r, hr_pos, hball_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hU₀_mem htgt_mem)
  let r₂ : ℝ := r / 2
  have hr₂_pos : 0 < r₂ := half_pos hr_pos
  let B_open : Set (E × E) := Metric.ball (e p, 0) r
  let K_prod : Set (E × E) := Metric.closedBall (e p, 0) r₂
  have hB_sub_U₀ : B_open ⊆ U₀ := fun q hq ↦ (hball_sub hq).1
  have hB_sub_tgt : B_open ⊆ eT.target := fun q hq ↦ (hball_sub hq).2
  have hK_sub_B : K_prod ⊆ B_open := Metric.closedBall_subset_ball (half_lt_self hr_pos)
  have hψ_B : ContDiffOn ℝ 2 ψ B_open := hψ_cd0.mono hB_sub_U₀
  have hψ'_B : ContDiffOn ℝ 1 (fderiv ℝ ψ) B_open :=
    hψ_B.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hψ''_cont : ContinuousOn (fun q ↦ ‖fderiv ℝ (fderiv ℝ ψ) q‖) B_open :=
    continuous_norm.comp_continuousOn
      (hψ'_B.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  have hψ'_cont : ContinuousOn (fun q ↦ ‖fderiv ℝ ψ q‖) B_open :=
    continuous_norm.comp_continuousOn hψ'_B.continuousOn
  have hK_comp : IsCompact K_prod := isCompact_closedBall (e p, 0) r₂
  have hK_ne : K_prod.Nonempty := ⟨(e p, 0), Metric.mem_closedBall_self hr₂_pos.le⟩
  obtain ⟨q₁, _, hq₁⟩ := hK_comp.exists_isMaxOn hK_ne (hψ'_cont.mono hK_sub_B)
  obtain ⟨q₂, _, hq₂⟩ := hK_comp.exists_isMaxOn hK_ne (hψ''_cont.mono hK_sub_B)
  let M₁ : ℝ := ‖fderiv ℝ ψ q₁‖
  let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ ψ) q₂‖
  have hM₁_nn : 0 ≤ M₁ := norm_nonneg (fderiv ℝ ψ q₁)
  have hM₂_nn : 0 ≤ M₂ := norm_nonneg (fderiv ℝ (fderiv ℝ ψ) q₂)
  obtain ⟨C_tr, hCtr_pos, hCtr_ev⟩ :=
    eventually_norm_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) p
  obtain ⟨U_tr, hUtr_sub, hUtr_open, hp_Utr⟩ := mem_nhds_iff.mp hCtr_ev
  let W : Set M := (e.source ∩ tr.baseSet ∩ U_tr) ∩ e ⁻¹' Metric.ball (e p) r₂
  have hW_open : IsOpen W := by
    refine ((continuousOn_extChartAt p).mono ?_).isOpen_inter_preimage ?_ Metric.isOpen_ball
    · exact fun x hx ↦ hx.1.1
    · exact ((isOpen_extChartAt_source p).inter tr.open_baseSet).inter hUtr_open
  have hp_W : p ∈ W :=
    ⟨⟨⟨mem_extChartAt_source p, FiberBundle.mem_baseSet_trivializationAt' p⟩, hp_Utr⟩,
      Metric.mem_ball_self hr₂_pos⟩
  let δ : ℝ := r₂ / C_tr
  have hδ_pos : 0 < δ := div_pos hr₂_pos hCtr_pos
  refine ⟨W, δ, hW_open, hp_W, hδ_pos, M₁ * C_tr, M₂ * C_tr ^ 2,
    by positivity, by positivity, fun x hx u hu ↦ ?_⟩
  have hx_src : x ∈ e.source := hx.1.1.1
  have hx_base : x ∈ tr.baseSet := hx.1.1.2
  have hx_Ctr : ‖tr.continuousLinearMapAt ℝ x‖ < C_tr := hUtr_sub hx.1.2
  have hx_ball : e x ∈ Metric.ball (e p) r₂ := hx.2
  let w : E := tr.continuousLinearMapAt ℝ x u
  have hw_norm : ‖w‖ ≤ C_tr * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hx_Ctr.le (norm_nonneg u))
  have hw_r₂ : ‖w‖ ≤ r₂ := by
    calc ‖w‖ ≤ C_tr * ‖u‖ := hw_norm
      _ ≤ C_tr * δ := mul_le_mul_of_nonneg_left hu hCtr_pos.le
      _ = r₂ := mul_div_cancel₀ r₂ hCtr_pos.ne'
  let V_slice : Set E := Metric.closedBall 0 r₂
  let U_slice : Set E := {v : E | (e x, v) ∈ B_open}
  have hU_slice_open : IsOpen U_slice :=
    Metric.isOpen_ball.preimage (continuous_const.prodMk continuous_id)
  have hV_sub_K : ∀ v ∈ V_slice, (e x, v) ∈ K_prod := fun v hv ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (Metric.mem_ball.mp hx_ball).le (Metric.mem_closedBall.mp hv)
  let ins : E → E × E := fun v ↦ (e x, v)
  let L_inr : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  have hins_fd : ∀ v : E, HasFDerivAt ins L_inr v := fun v ↦
    (hasFDerivAt_const (e x) v).prodMk (hasFDerivAt_id v)
  let g : E → F := ψ ∘ ins
  have hg_cd : ContDiffOn ℝ 2 g U_slice :=
    hψ_B.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun v hv ↦ hv
  have hg_fderiv : ∀ v ∈ U_slice, fderiv ℝ g v = (fderiv ℝ ψ (e x, v)).comp L_inr := fun v hv ↦ by
    have hd : DifferentiableAt ℝ ψ (e x, v) :=
      ((hψ_B (e x, v) hv).contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt
        (by norm_num)
    exact (hd.hasFDerivAt.comp v (hins_fd v)).fderiv
  have hg_fderiv2 : ∀ v ∈ U_slice, ∀ ξ η : E,
      fderiv ℝ (fderiv ℝ g) v ξ η = fderiv ℝ (fderiv ℝ ψ) (e x, v) (0, ξ) (0, η) := by
    intro v hv ξ η
    have h_eq_ev : fderiv ℝ g =ᶠ[𝓝 v]
        (ContinuousLinearMap.compSL E (E × E) F (RingHom.id ℝ) (RingHom.id ℝ)).flip L_inr ∘
          fderiv ℝ ψ ∘ ins := by
      filter_upwards [hU_slice_open.mem_nhds hv] with v' hv'
      exact hg_fderiv v' hv'
    have hd2 : DifferentiableAt ℝ (fderiv ℝ ψ) (e x, v) :=
      ((hψ'_B (e x, v) hv).contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt one_ne_zero
    let post : ((E × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
      (ContinuousLinearMap.compSL E (E × E) F (RingHom.id ℝ) (RingHom.id ℝ)).flip L_inr
    have hfd := (post.hasFDerivAt.comp v (hd2.hasFDerivAt.comp v (hins_fd v))).congr_of_eventuallyEq
      h_eq_ev
    rw [hfd.fderiv]; rfl
  have heT_symm_apply : ∀ v : E, (e x, v) ∈ eT.target →
      g v = φ (R x (tr.symmL ℝ x v)) := by
    intro v _
    change Φ (eT.symm (e x, v)) = φ (R x (tr.symmL ℝ x v))
    have hsymm : eT.symm (e x, v) = ⟨x, tr.symmL ℝ x v⟩ := by
      change (extChartAt (I.prod 𝓘(ℝ, E)) z₀).symm (e x, v) = ⟨x, tr.symmL ℝ x v⟩
      rw [FiberBundle.extChartAt]
      simp only [z₀, zeroSection_proj, PartialEquiv.trans_symm_eq_symm_trans_symm,
        PartialEquiv.coe_trans, PartialEquiv.prod_symm, PartialEquiv.refl_symm,
        PartialEquiv.prod_coe, PartialEquiv.refl_coe, Function.comp_apply, id_eq]
      rw [show (extChartAt I p).symm (e x) = x from e.left_inv hx_src,
        OpenPartialHomeomorph.coe_toPartialEquiv_symm,
        (trivializationAt E (TangentSpace I) p).symm_apply_eq_mk_continuousLinearEquivAt_symm
          (R := ℝ) x hx_base v,
        ← (trivializationAt E (TangentSpace I) p).symm_continuousLinearEquivAt_eq'
          (R := ℝ) hx_base]
      rfl
    rw [hsymm]
  have htw_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, (e x, t • w) ∈ K_prod := fun t ht ↦ by
    refine hV_sub_K (t • w) ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * r₂ := mul_le_mul ht.2 hw_r₂ (norm_nonneg w) zero_le_one
      _ = r₂ := one_mul r₂
  have htw_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • w ∈ U_slice := fun t ht ↦ hK_sub_B (htw_K t ht)
  have hw_K : (e x, w) ∈ K_prod := by simpa only [one_smul] using htw_K 1 ⟨zero_le_one, le_rfl⟩
  have h0_K : (e x, (0 : E)) ∈ K_prod := by
    simpa only [zero_smul] using htw_K 0 ⟨le_rfl, zero_le_one⟩
  have h0_U : (0 : E) ∈ U_slice := hK_sub_B h0_K
  have hg_w : g w = φ (R x u) := by
    rw [heT_symm_apply w (hB_sub_tgt (hK_sub_B hw_K)), tr.symmL_continuousLinearMapAt hx_base u]
  have hg_0 : g 0 = φ x := by
    rw [heT_symm_apply 0 (hB_sub_tgt h0_U), _root_.map_zero, R.apply_zero]
  have hfderiv_g_0 : fderiv ℝ g 0 w = mvfderiv I φ x u := by
    have h_eq : g =ᶠ[𝓝 0] (φ ∘ R x) ∘ (tr.symmL ℝ x) := by
      filter_upwards [hU_slice_open.mem_nhds h0_U] with v hv
      exact heT_symm_apply v (hB_sub_tgt hv)
    have hφR_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, F) (φ ∘ R x) 0 :=
      (hφ (R x 0)).mdifferentiableAt (by norm_num) |>.comp 0
        ((R.contMDiff_apply x).mdifferentiable one_ne_zero 0)
    have hφR_diff : DifferentiableAt ℝ (φ ∘ R x) 0 := by
      rwa [← mdifferentiableAt_iff_differentiableAt]
    have hsymmL_0 : (tr.symmL ℝ x) 0 = 0 := _root_.map_zero _
    have hφR_fd : HasFDerivAt (φ ∘ R x) (fderiv ℝ (φ ∘ R x) 0) ((tr.symmL ℝ x) 0) := by
      rw [hsymmL_0]
      exact hφR_diff.hasFDerivAt
    have hchain : HasFDerivAt ((φ ∘ R x) ∘ (tr.symmL ℝ x))
        ((fderiv ℝ (φ ∘ R x) 0).comp (tr.symmL ℝ x)) 0 :=
      hφR_fd.comp (0 : E) (tr.symmL ℝ x).hasFDerivAt
    rw [(hchain.congr_of_eventuallyEq h_eq).fderiv, ContinuousLinearMap.comp_apply,
      tr.symmL_continuousLinearMapAt hx_base u]
    have hmvf := R.mvfderiv_comp_zero (hφ.mdifferentiable (by norm_num)) x u
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hmvf
    exact hmvf
  let γ : ℝ → F := fun t ↦ g (t • w)
  let γ' : ℝ → F := fun t ↦ fderiv ℝ g (t • w) w
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • w) w t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const w
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := fun t ht ↦ by
    have hd : DifferentiableAt ℝ g (t • w) :=
      ((hg_cd (t • w) (htw_U t ht)).contDiffAt
        (hU_slice_open.mem_nhds (htw_U t ht))).differentiableAt (by norm_num)
    simpa [γ, γ', Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t (hline t)
  have hγ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt γ' (fderiv ℝ (fderiv ℝ g) (t • w) w w) t := fun t ht ↦ by
    have hg'_cd : ContDiffOn ℝ 1 (fderiv ℝ g) U_slice :=
      hg_cd.fderiv_of_isOpen hU_slice_open (by norm_num)
    have hd' : DifferentiableAt ℝ (fderiv ℝ g) (t • w) :=
      ((hg'_cd (t • w) (htw_U t ht)).contDiffAt
        (hU_slice_open.mem_nhds (htw_U t ht))).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (s • w))
        (fderiv ℝ (fderiv ℝ g) (t • w) w) t := by
      simpa [Function.comp_def] using hd'.hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa [γ', Function.comp_def] using
      (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp_hasDerivAt t hcomp
  have hγ1 : γ 1 = φ (R x u) := by simp [γ, hg_w]
  have hγ0 : γ 0 = φ x := by simp [γ, hg_0]
  have hγ'0 : γ' 0 = mvfderiv I φ x u := by
    change fderiv ℝ g ((0 : ℝ) • w) w = mvfderiv I φ x u
    rw [zero_smul, hfderiv_g_0]
  constructor
  · have hbound1 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖γ' t‖ ≤ M₁ * C_tr * ‖u‖ := fun t ht ↦ by
      have ht_icc := Set.Ico_subset_Icc_self ht
      have hM1_le : ‖fderiv ℝ ψ (e x, t • w)‖ ≤ M₁ := hq₁ (htw_K t ht_icc)
      calc ‖γ' t‖ = ‖fderiv ℝ ψ (e x, t • w) (0, w)‖ := by
            simp [γ', hg_fderiv (t • w) (htw_U t ht_icc), L_inr]
        _ ≤ ‖fderiv ℝ ψ (e x, t • w)‖ * ‖((0 : E), w)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ ψ (e x, t • w)‖ * ‖w‖ := by simp
        _ ≤ M₁ * (C_tr * ‖u‖) := mul_le_mul hM1_le hw_norm (norm_nonneg w) hM₁_nn
        _ = M₁ * C_tr * ‖u‖ := by ring
    have hmvt1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt) hbound1
    rwa [hγ1, hγ0] at hmvt1
  · have hγ'_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ' t - γ' 0‖ ≤ M₂ * C_tr ^ 2 * ‖u‖ ^ 2 :=
      fun t ht ↦ by
        have hsub_t : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
        have hbound2 : ∀ s ∈ Set.Ico 0 t,
            ‖fderiv ℝ (fderiv ℝ g) (s • w) w w‖ ≤ M₂ * C_tr ^ 2 * ‖u‖ ^ 2 := fun s hs ↦ by
          have hs_mem := hsub_t (Set.Ico_subset_Icc_self hs)
          have hM2_le : ‖fderiv ℝ (fderiv ℝ ψ) (e x, s • w)‖ ≤ M₂ := hq₂ (htw_K s hs_mem)
          have hw2 : ‖w‖ * ‖w‖ ≤ (C_tr * ‖u‖) * (C_tr * ‖u‖) :=
            mul_le_mul hw_norm hw_norm (norm_nonneg w) (by positivity)
          calc ‖fderiv ℝ (fderiv ℝ g) (s • w) w w‖
              = ‖fderiv ℝ (fderiv ℝ ψ) (e x, s • w) (0, w) (0, w)‖ := by
                rw [hg_fderiv2 (s • w) (htw_U s hs_mem)]
            _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) (e x, s • w) (0, w)‖ * ‖((0 : E), w)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) (e x, s • w)‖ * ‖((0 : E), w)‖) * ‖((0 : E), w)‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖fderiv ℝ (fderiv ℝ ψ) (e x, s • w)‖ * (‖w‖ * ‖w‖) := by simp [mul_assoc]
            _ ≤ M₂ * ((C_tr * ‖u‖) * (C_tr * ‖u‖)) :=
                mul_le_mul hM2_le hw2 (by positivity) hM₂_nn
            _ = M₂ * C_tr ^ 2 * ‖u‖ ^ 2 := by ring
        have hmvt_t := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs ↦ (hγ'_deriv s (hsub_t hs)).hasDerivWithinAt) hbound2 t
          (Set.right_mem_Icc.mpr ht.1)
        rw [sub_zero] at hmvt_t
        exact hmvt_t.trans (mul_le_of_le_one_right (by positivity) ht.2)
    let h : ℝ → F := fun t ↦ γ t - γ 0 - t • γ' 0
    have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (γ' t - γ' 0) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s • γ' 0) (γ' 0) t := by
        simpa using (hasDerivAt_id t).smul_const (γ' 0)
      exact ((hγ_deriv t ht).sub_const (γ 0)).sub hlin
    have hmvt2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht ↦ (hh_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ hγ'_sub t (Set.Ico_subset_Icc_self ht))
    have hh_diff : h 1 - h 0 = φ (R x u) - φ x - mvfderiv I φ x u := by
      simp only [h, hγ1, hγ0, hγ'0, one_smul, zero_smul, sub_self, sub_zero]
    rwa [hh_diff] at hmvt2

/-- **Global Lipschitz and quadratic deviation bounds on compact Riemannian manifolds**
(with a continuous Riemannian metric): for any finite-dimensional compact `C²` boundaryless
Riemannian manifold `M`, any `C²` isometric immersion `φ : M → F` into a real inner product space
`F`, and any retraction `R` whose total-space map `z ↦ R z.proj z.2` is `C²`, there exist
`α, β > 0` satisfying `HasRetractionLipschitzBounds R φ α β`. -/
theorem exists_hasRetractionLipschitzBounds_of_continuousMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (R : PaperLib.Optimization.RiemannianRetraction I M)
    (hR : ContMDiff I.tangent I 2 (fun z : TangentBundle I M ↦ R z.proj z.2))
    {φ : M → F} (hφ : IsIsometricImmersion I 𝓘(ℝ, F) 2 φ) :
    ∃ α β : ℝ, HasRetractionLipschitzBounds R φ α β := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, ‖φ x‖ ≤ B := by
    by_cases hne : (Set.univ : Set M).Nonempty
    · obtain ⟨x₀, -, hx₀⟩ :=
        isCompact_univ.exists_isMaxOn hne hφ.contMDiff.continuous.norm.continuousOn
      exact ⟨‖φ x₀‖, norm_nonneg _, fun x ↦ hx₀ (Set.mem_univ x)⟩
    · exact ⟨0, le_rfl, fun x ↦ False.elim (hne ⟨x, Set.mem_univ x⟩)⟩
  let D : ℝ := 2 * B
  have hD0 : 0 ≤ D := by positivity
  have hdiam : ∀ x y : M, ‖φ x - φ y‖ ≤ D := fun x y ↦
    (norm_sub_le _ _).trans (by linarith [hB x, hB y])
  choose W δ hW_open hp_W hδ_pos K₁ K₂ hK₁_nn hK₂_nn hloc using fun p : M ↦
    exists_local_retraction_bounds_at_zeroSection R hR hφ.contMDiff p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hp_W x⟩
  by_cases ht_ne : t.Nonempty
  · let δ_min : ℝ := t.inf' ht_ne δ
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ hδ_pos i
    let K₁_max : ℝ := ∑ i ∈ t, K₁ i
    let K₂_max : ℝ := ∑ i ∈ t, K₂ i
    have hK₁_max_nn : 0 ≤ K₁_max := Finset.sum_nonneg fun i _ ↦ hK₁_nn i
    have hK₂_max_nn : 0 ≤ K₂_max := Finset.sum_nonneg fun i _ ↦ hK₂_nn i
    let α : ℝ := max K₁_max (D / δ_min) + 1
    let β : ℝ := max K₂_max (D / δ_min ^ 2 + δ_min⁻¹) + 1
    refine ⟨α, β, by linarith [le_max_left K₁_max (D / δ_min), hK₁_max_nn],
      by linarith [le_max_left K₂_max (D / δ_min ^ 2 + δ_min⁻¹), hK₂_max_nn], fun x u ↦ ?_⟩
    by_cases hu : ‖u‖ ≤ δ_min
    · obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      have hu_i : ‖u‖ ≤ δ i := hu.trans (Finset.inf'_le δ hit)
      obtain ⟨hb1, hb2⟩ := hloc i x hxi u hu_i
      have hK1_le : K₁ i ≤ α :=
        (Finset.single_le_sum (fun j _ ↦ hK₁_nn j) hit).trans
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      have hK2_le : K₂ i ≤ β :=
        (Finset.single_le_sum (fun j _ ↦ hK₂_nn j) hit).trans
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      exact ⟨hb1.trans (mul_le_mul_of_nonneg_right hK1_le (norm_nonneg u)),
        hb2.trans (mul_le_mul_of_nonneg_right hK2_le (sq_nonneg ‖u‖))⟩
    · push Not at hu
      have hratio1 : 1 ≤ ‖u‖ / δ_min := (one_le_div hδ_min_pos).mpr hu.le
      have hratio2 : 1 ≤ ‖u‖ ^ 2 / δ_min ^ 2 :=
        (one_le_div (sq_pos_of_pos hδ_min_pos)).mpr
          (pow_le_pow_left₀ hδ_min_pos.le hu.le 2)
      have hnorm_mvf : ‖mvfderiv I φ x u‖ = ‖u‖ := by
        rw [← norm_mfderiv_eq_norm_mvfderiv, hφ.norm_mfderiv]
      constructor
      · have h1 : ‖φ (R x u) - φ x‖ ≤ (D / δ_min) * ‖u‖ := by
          calc ‖φ (R x u) - φ x‖ ≤ D := hdiam (R x u) x
            _ ≤ D * (‖u‖ / δ_min) := le_mul_of_one_le_right hD0 hratio1
            _ = (D / δ_min) * ‖u‖ := by ring
        have hle_α : D / δ_min ≤ α :=
          (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
        exact h1.trans (mul_le_mul_of_nonneg_right hle_α (norm_nonneg u))
      · have h2 : ‖φ (R x u) - φ x - mvfderiv I φ x u‖ ≤
            (D / δ_min ^ 2 + δ_min⁻¹) * ‖u‖ ^ 2 := by
          calc ‖φ (R x u) - φ x - mvfderiv I φ x u‖
              ≤ ‖φ (R x u) - φ x‖ + ‖mvfderiv I φ x u‖ := norm_sub_le _ _
            _ ≤ D + ‖u‖ := add_le_add (hdiam (R x u) x) hnorm_mvf.le
            _ ≤ D * (‖u‖ ^ 2 / δ_min ^ 2) + ‖u‖ * (‖u‖ / δ_min) :=
                add_le_add (le_mul_of_one_le_right hD0 hratio2)
                  (le_mul_of_one_le_right (norm_nonneg u) hratio1)
            _ = (D / δ_min ^ 2 + δ_min⁻¹) * ‖u‖ ^ 2 := by ring
        have hle_β : D / δ_min ^ 2 + δ_min⁻¹ ≤ β :=
          (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
        exact h2.trans (mul_le_mul_of_nonneg_right hle_β (sq_nonneg ‖u‖))
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x _ ↦ ?_⟩
    obtain ⟨i, hit, -⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact False.elim (ht_ne ⟨i, hit⟩)

/-- **Proposition 2.2 (Boumal–Absil–Cartis 2019, Appendix B)**: for any finite-dimensional compact
`C²` boundaryless Riemannian manifold `M` with a `C^k` Riemannian metric, any `C²` isometric
immersion `φ : M → F` into a real inner product space `F`, and any retraction `R` whose total-space
map `fun z : TangentBundle I M ↦ R z.proj z.2` is `C²`, there exist `α, β > 0` satisfying
`HasRetractionLipschitzBounds R φ α β`. -/
theorem exists_hasRetractionLipschitzBounds_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {k : ℕ∞ω} [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (R : PaperLib.Optimization.RiemannianRetraction I M)
    (hR : ContMDiff I.tangent I 2 (fun z : TangentBundle I M ↦ R z.proj z.2))
    {φ : M → F} (hφ : IsIsometricImmersion I 𝓘(ℝ, F) 2 φ) :
    ∃ α β : ℝ, HasRetractionLipschitzBounds R φ α β := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := k) (F := E)
  exact exists_hasRetractionLipschitzBounds_of_continuousMetric R hR hφ

end CompactManifoldBounds

/-! ### 2. Round Unit Sphere Smoothness and Compact-Manifold Instantiation -/

section SphereCompactBounds

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (n : ℕ) [Fact (Module.finrank ℝ F = n + 1)]

/-- Total-space `C^m` smoothness (`m : ℕ∞`) of `sphereRadialRetraction` on the tangent bundle
`TangentBundle (𝓡 n) (Metric.sphere (0 : F) 1)`. -/
theorem contMDiff_sphereRadialRetraction_tangentBundle (m : ℕ∞) :
    ContMDiff (𝓡 n).tangent (𝓡 n) m
      (fun z : TangentBundle (𝓡 n) (Metric.sphere (0 : F) 1) ↦
        sphereRadialRetraction n z.proj z.2) := by
  let ι : Metric.sphere (0 : F) 1 → F := Subtype.val
  have hι_proj : ContMDiff (𝓡 n).tangent 𝓘(ℝ, F) m
      (fun z : TangentBundle (𝓡 n) (Metric.sphere (0 : F) 1) ↦ (z.proj : F)) :=
    (contMDiff_coe_sphere (m := m)).comp
      (Bundle.contMDiff_proj (fun x : Metric.sphere (0 : F) 1 ↦ TangentSpace (𝓡 n) x))
  have hmvf : ContMDiff (𝓡 n).tangent 𝓘(ℝ, F) m
      (fun z : TangentBundle (𝓡 n) (Metric.sphere (0 : F) 1) ↦ mvfderiv (𝓡 n) ι z.proj z.2) :=
    (contMDiff_coe_sphere (m := ω)).contMDiff_mvfderiv_apply le_top
  let g : TangentBundle (𝓡 n) (Metric.sphere (0 : F) 1) → F :=
    fun z ↦ (z.proj : F) + mvfderiv (𝓡 n) ι z.proj z.2
  have hg : ContMDiff (𝓡 n).tangent 𝓘(ℝ, F) m g := hι_proj.add hmvf
  have hg_ne : ∀ z : TangentBundle (𝓡 n) (Metric.sphere (0 : F) 1), g z ≠ 0 := fun z h0 ↦ by
    have hsq : ‖g z‖ ^ 2 = 1 + ‖z.2‖ ^ 2 := by
      rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp z.proj.2, one_pow,
        inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero, ← norm_tangentSpace_sphere]
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    nlinarith [sq_nonneg ‖z.2‖]
  have hnorm_inv : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) m (fun z ↦ ‖g z‖⁻¹) := fun z ↦
    (((contDiffAt_norm ℝ (hg_ne z)).inv
      (norm_ne_zero_iff.mpr (hg_ne z))).contMDiffAt).comp z (hg z)
  have hfun : (fun z : TangentBundle (𝓡 n) (Metric.sphere (0 : F) 1) ↦
        sphereRadialRetraction n z.proj z.2) =
      fun z ↦ ⟨‖g z‖⁻¹ • g z, sphere_radial_mem_sphere n z.proj z.2⟩ :=
    funext fun z ↦ Subtype.ext (coe_sphereRadialRetraction_apply n z.proj z.2)
  rw [hfun]
  exact (hnorm_inv.smul hg).codRestrict_sphere fun z ↦ sphere_radial_mem_sphere n z.proj z.2

/-- Compact-submanifold instantiation: applying
`exists_hasRetractionLipschitzBounds_of_compactSpace` to `sphereRadialRetraction` on the round
unit sphere `Metric.sphere (0 : F) 1`. -/
theorem exists_hasRetractionLipschitzBounds_sphereRadialRetraction :
    ∃ α β : ℝ, HasRetractionLipschitzBounds
      (sphereRadialRetraction (F := F) n) ((↑) : Metric.sphere (0 : F) 1 → F) α β := by
  have hdim : Module.finrank ℝ F = n + 1 := Fact.out
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have : CompactSpace (Metric.sphere (0 : F) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact exists_hasRetractionLipschitzBounds_of_compactSpace
    (k := ω)
    (sphereRadialRetraction (F := F) n)
    (contMDiff_sphereRadialRetraction_tangentBundle n 2)
    ((isIsometricEmbedding_coe_sphere (E := F) (n := n)).isIsometricImmersion.of_le le_top)

end SphereCompactBounds

end PaperLib.Optimization.RiemannianRetraction

end

