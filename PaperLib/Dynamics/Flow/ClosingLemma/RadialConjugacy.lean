/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.OrbitBoxes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smooth Radial-Push Manifold Conjugacy

This module constructs a $C^\infty$ self-diffeomorphism of a manifold $M$ supported inside a small
chart ball around a reference point $p$, pushing a nearby point $q_0$ onto $p$, and establishes
$C^1$-closeness and completeness of the pushed-forward vector field.

## Main declarations

* `Dynamics.ClosingLemma.exists_conjVectorField_by_radialPush`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Dynamics.ClosingLemma

section RadialConjugacy

private lemma isOpen_extend_target_rc {E' H : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] (I : ModelWithCorners ℝ E' H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M H) :
    IsOpen (e.extend I).target := by
  rw [e.extend_target, I.range_eq_univ, inter_univ]
  exact e.open_target.preimage I.continuous_symm

private lemma extend_target_eq_image_rc {E' H : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] (I : ModelWithCorners ℝ E' H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M H) :
    (e.extend I).target = I '' e.target := by
  rw [e.extend_target, I.image_eq, I.range_eq_univ, inter_univ]

private lemma comp_of_eventually_eq_id_deriv_rc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → E} {x₀ : E}
    (hf : DifferentiableAt ℝ f (g x₀)) (hg : DifferentiableAt ℝ g x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, f (g x) = x) :
    (fderiv ℝ f (g x₀)).comp (fderiv ℝ g x₀) = ContinuousLinearMap.id ℝ E := by
  have h1 :
      HasFDerivAt (fun x ↦ f (g x)) ((fderiv ℝ f (g x₀)).comp (fderiv ℝ g x₀)) x₀ :=
    hf.hasFDerivAt.comp x₀ hg.hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ x) (ContinuousLinearMap.id ℝ E) x₀ := hasFDerivAt_id x₀
  exact (h1.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).unique h2

private lemma isC1CloseOnChart_radialConj
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {p : M} (r_χ : ℝ) (hr_χ : 0 < r_χ)
    (hball_tgt : closedBall (e.extend I p) r_χ ⊆ (e.extend I).target)
    (f : (x : M) → TangentSpace I x)
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (g : (x : M) → TangentSpace I x)
    (h_agree : ∀ y ∈ (e.extend I).symm '' closedBall (e.extend I p) r_χ, g y = f y)
    (C_χ δ : ℝ) (hC_χ_pos : 0 < C_χ) (hδ : 0 < δ)
    (M_V M_DV M_DDV M_G : ℝ)
    (hM_V_nn : 0 ≤ M_V) (hM_DV_nn : 0 ≤ M_DV) (hM_DDV_nn : 0 ≤ M_DDV) (hM_G_nn : 0 ≤ M_G)
    (hM_V_bd : ∀ w ∈ closedBall (e.extend I p) r_χ, ‖chartVecField e f w‖ ≤ M_V)
    (hM_DV_bd : ∀ w ∈ closedBall (e.extend I p) r_χ,
      ‖fderiv ℝ (chartVecField e f) w‖ ≤ M_DV)
    (hM_DDV_bd : ∀ w ∈ closedBall (e.extend I p) r_χ,
      ‖fderiv ℝ (fderiv ℝ (chartVecField e f)) w‖ ≤ M_DDV)
    (hM_G_bd : ∀ u : E', ‖fderiv ℝ (fun u : E' ↦
      deriv (fun s : ℝ ↦ radialBump s) (‖u‖ ^ 2 / (r_χ / 2) ^ 2) •
        ((2 / (r_χ / 2) ^ 2 : ℝ) • innerSL ℝ u)) u‖ ≤ M_G)
    (z_q : E')
    (hv_small : ‖e.extend I p - z_q‖ < r_χ / 8)
    (hκ_lt : pushConst * ‖e.extend I p - z_q‖ / (r_χ / 2) < 1 / 4)
    (hv_c0 :
      ‖e.extend I p - z_q‖ < δ / (2 * C_χ * ((pushConst / (r_χ / 2) * M_V + M_DV) + 1)))
    (hv_c1 : ‖e.extend I p - z_q‖ <
      δ / (2 * C_χ * ((2 * M_G * M_V + 4 * (pushConst / (r_χ / 2)) * M_DV + 2 * M_DDV) + 1)))
    (h_equiv : E' ≃ E')
    (hh_eq : (h_equiv : E' → E') = radialPush z_q (r_χ / 2) (e.extend I p - z_q))
    (hh_cinf : ContDiff ℝ ∞ (radialPush z_q (r_χ / 2) (e.extend I p - z_q)))
    (hh_inv_cinf : ContDiff ℝ ∞ h_equiv.symm)
    (hh_inv_maps_ball : ∀ w : E', w ∈ closedBall (e.extend I p) r_χ ↔
      h_equiv.symm w ∈ closedBall (e.extend I p) r_χ)
    (χ χ_inv : M → M)
    (hχ_def : ∀ x ∈ e.source, χ x =
      (e.extend I).symm (radialPush z_q (r_χ / 2) (e.extend I p - z_q) (e.extend I x)))
    (hχ_inv_def : ∀ x ∈ e.source, χ_inv x =
      (e.extend I).symm (h_equiv.symm (e.extend I x)))
    (hχ_in_tgt : ∀ x ∈ e.source,
      radialPush z_q (r_χ / 2) (e.extend I p - z_q) (e.extend I x) ∈ (e.extend I).target)
    (hχ_right : ∀ x : M, χ (χ_inv x) = x)
    (hχ_md : MDifferentiable I I χ)
    (g' : (x : M) → TangentSpace I x)
    (hg'_def : ∀ y, g' y = mfderiv I I χ (χ_inv y) (g (χ_inv y))) :
    IsC1CloseOnChart I e ((e.extend I).symm '' closedBall (e.extend I p) r_χ)
      (δ / (2 * C_χ)) g g' := by
  let z_p : E' := e.extend I p
  let r₀ : ℝ := r_χ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_χ
  let v : E' := z_p - z_q
  let h_rad : E' → E' := radialPush z_q r₀ v
  let h_rad_inv : E' → E' := h_equiv.symm
  let V : E' → E' := chartVecField e f
  let G_rad : E' → (E' →L[ℝ] ℝ) := fun u ↦
    deriv (fun s : ℝ ↦ radialBump s) (‖u‖ ^ 2 / r₀ ^ 2) •
      ((2 / r₀ ^ 2 : ℝ) • innerSL ℝ u)
  let K_χ : Set M := (e.extend I).symm '' closedBall z_p r_χ
  let K_c0 : ℝ := pushConst / r₀ * M_V + M_DV
  let K_c1 : ℝ := 2 * M_G * M_V + 4 * (pushConst / r₀) * M_DV + 2 * M_DDV
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have h2inf : (2 : ℕ∞ω) ≤ ∞ := by simp
  have h3inf : (3 : ℕ∞ω) ≤ ∞ := by simp
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  have : IsManifold I 2 M := IsManifold.of_le h2inf
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le h1inf he
  have he3 : e ∈ IsManifold.maximalAtlas I 3 M := IsManifold.maximalAtlas_subset_of_le h3inf he
  have hV_c2 : ContDiffOn ℝ 2 V (e.extend I).target :=
    contDiffOn_chartVecField (m := 2) (n := (3 : ℕ∞ω)) (by norm_cast) (by norm_cast) he3
      (hf.of_le (by simp))
  have hV_c1_tgt : ContDiffOn ℝ 1 V (e.extend I).target := hV_c2.of_le (by norm_cast)
  have hG_rad_cinf : ContDiff ℝ ∞ G_rad := by
    have h1 : ContDiff ℝ ∞
        (fun u : E' ↦ deriv (fun s : ℝ ↦ radialBump s) (‖u‖ ^ 2 / r₀ ^ 2)) :=
      (((contDiff_infty_iff_deriv.mp (radialBump.contDiff (n := (⊤ : ℕ∞)))).2).of_le
        (mod_cast le_top)).comp ((contDiff_id.norm_sq ℝ).div_const (r₀ ^ 2))
    have h2 : ContDiff ℝ ∞ (fun u : E' ↦ (2 / r₀ ^ 2 : ℝ) • innerSL ℝ u) :=
      ((2 / r₀ ^ 2 : ℝ) • (innerSL ℝ : E' →L[ℝ] E' →L[ℝ] ℝ)).contDiff
    exact h1.smul h2
  have hδ_chart_pos : 0 < δ / (2 * C_χ) := by positivity
  rw [isC1CloseOnChart_def]
  refine ⟨hδ_chart_pos.le, fun z hz ↦ ?_⟩
  obtain ⟨y, hyK, rfl⟩ := hz
  set w := e.extend I y
  have hw_ball : w ∈ closedBall z_p r_χ := by
    obtain ⟨w₀, hw₀, hyw⟩ := hyK
    dsimp only [w]
    rwa [← hyw, (e.extend I).right_inv (hball_tgt hw₀)]
  by_cases hw_inner : ‖w - z_p‖ ≤ 5 * r_χ / 8
  · have hw_open_ball : w ∈ ball z_p r_χ := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hev_g : chartVecField e g =ᶠ[𝓝 w] V := by
      filter_upwards [isOpen_ball.mem_nhds hw_open_ball] with u hu
      have hu_ball : u ∈ closedBall z_p r_χ := ball_subset_closedBall hu
      have hu_tgt : u ∈ (e.extend I).target := hball_tgt hu_ball
      have hu_K : (e.extend I).symm u ∈ K_χ := ⟨u, hu_ball, rfl⟩
      dsimp only [V]
      rw [chartVecField_eq_mfderiv he1 _ hu_tgt, chartVecField_eq_mfderiv he1 _ hu_tgt,
        h_agree _ hu_K]
    have hev_g' : chartVecField e g' =ᶠ[𝓝 w]
        fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u) (V (h_rad_inv u)) := by
      filter_upwards [isOpen_ball.mem_nhds hw_open_ball] with u hu
      have hu_ball : u ∈ closedBall z_p r_χ := ball_subset_closedBall hu
      have hu_tgt : u ∈ (e.extend I).target := hball_tgt hu_ball
      have hu_inv_ball : h_rad_inv u ∈ closedBall z_p r_χ := (hh_inv_maps_ball u).1 hu_ball
      have hu_inv_tgt : h_rad_inv u ∈ (e.extend I).target := hball_tgt hu_inv_ball
      have hz_src : (e.extend I).symm u ∈ e.source := by
        rw [← e.extend_source (I := I)]; exact (e.extend I).map_target hu_tgt
      have hz_inv_src : (e.extend I).symm (h_rad_inv u) ∈ e.source := by
        rw [← e.extend_source (I := I)]; exact (e.extend I).map_target hu_inv_tgt
      have hz_inv_K : (e.extend I).symm (h_rad_inv u) ∈ K_χ :=
        ⟨h_rad_inv u, hu_inv_ball, rfl⟩
      have hχ_inv_u : χ_inv ((e.extend I).symm u) = (e.extend I).symm (h_rad_inv u) := by
        rw [hχ_inv_def _ hz_src, (e.extend I).right_inv hu_tgt]
      have h_comp_ev : (e.extend I ∘ χ) =ᶠ[𝓝 ((e.extend I).symm (h_rad_inv u))]
          (h_rad ∘ e.extend I) := by
        filter_upwards [e.open_source.mem_nhds hz_inv_src] with x hx
        simp only [Function.comp_apply, hχ_def x hx,
          (e.extend I).right_inv (hχ_in_tgt x hx)]
        rfl
      have h_e_md : MDifferentiableAt I 𝓘(ℝ, E') (e.extend I)
          (χ ((e.extend I).symm (h_rad_inv u))) := by
        have heq_x : χ ((e.extend I).symm (h_rad_inv u)) = (e.extend I).symm u := by
          rw [← hχ_inv_u, hχ_right]
        rw [heq_x]
        exact ((e.contMDiffOn_extend (I := I) he1).mdifferentiableOn one_ne_zero _
          hz_src).mdifferentiableAt (e.open_source.mem_nhds hz_src)
      have h_comp_mfd := mfderiv_comp ((e.extend I).symm (h_rad_inv u)) h_e_md
        (hχ_md ((e.extend I).symm (h_rad_inv u)))
      have h_e_md2 : MDifferentiableAt I 𝓘(ℝ, E') (e.extend I)
          ((e.extend I).symm (h_rad_inv u)) :=
        ((e.contMDiffOn_extend (I := I) he1).mdifferentiableOn one_ne_zero _
          hz_inv_src).mdifferentiableAt (e.open_source.mem_nhds hz_inv_src)
      have h_rad_md : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') h_rad
          ((e.extend I) ((e.extend I).symm (h_rad_inv u))) := by
        rw [(e.extend I).right_inv hu_inv_tgt]
        exact (hh_cinf.differentiable (by simp)).differentiableAt.mdifferentiableAt
      have h_comp_mfd2 := mfderiv_comp ((e.extend I).symm (h_rad_inv u)) h_rad_md h_e_md2
      rw [chartVecField_eq_mfderiv he1 _ hu_tgt, hg'_def]
      change mfderiv I 𝓘(ℝ, E') (e.extend I) ((e.extend I).symm u)
        (mfderiv I I χ (χ_inv ((e.extend I).symm u))
          (g (χ_inv ((e.extend I).symm u)))) = _
      rw [hχ_inv_u, h_agree _ hz_inv_K]
      have heq_χ_inv : χ ((e.extend I).symm (h_rad_inv u)) = (e.extend I).symm u := by
        rw [← hχ_inv_u, hχ_right]
      have h_step1 : mfderiv I 𝓘(ℝ, E') (e.extend I) ((e.extend I).symm u)
          (mfderiv I I χ ((e.extend I).symm (h_rad_inv u))
            (f ((e.extend I).symm (h_rad_inv u)))) =
          mfderiv I 𝓘(ℝ, E') (e.extend I ∘ χ) ((e.extend I).symm (h_rad_inv u))
            (f ((e.extend I).symm (h_rad_inv u))) := by
        rw [← heq_χ_inv] at *
        exact (DFunLike.congr_fun h_comp_mfd (f ((e.extend I).symm (h_rad_inv u)))).symm
      have h_step2 : (mfderiv I 𝓘(ℝ, E') (e.extend I ∘ χ) ((e.extend I).symm (h_rad_inv u)))
          (f ((e.extend I).symm (h_rad_inv u))) =
          (mfderiv I 𝓘(ℝ, E') (h_rad ∘ e.extend I) ((e.extend I).symm (h_rad_inv u)))
            (f ((e.extend I).symm (h_rad_inv u))) := by
        have h_m1 :
            HasMFDerivAt I 𝓘(ℝ, E') (e.extend I ∘ χ) ((e.extend I).symm (h_rad_inv u))
              (mfderiv I 𝓘(ℝ, E') (h_rad ∘ e.extend I)
                ((e.extend I).symm (h_rad_inv u))) := by
          have h_c := (h_rad_md.comp ((e.extend I).symm (h_rad_inv u)) h_e_md2).hasMFDerivAt
          exact h_c.congr_of_eventuallyEq h_comp_ev
        exact congrArg (fun T : TangentSpace I ((e.extend I).symm (h_rad_inv u)) →L[ℝ] E' ↦
          T (f ((e.extend I).symm (h_rad_inv u)))) h_m1.mfderiv
      rw [h_step1, h_step2, DFunLike.congr_fun h_comp_mfd2 (f ((e.extend I).symm (h_rad_inv u)))]
      simp only [ContinuousLinearMap.comp_apply, (e.extend I).right_inv hu_inv_tgt,
        mfderiv_eq_fderiv]
      dsimp only [V]
      rw [chartVecField_eq_mfderiv he1 _ hu_inv_tgt]
      rfl
    have hw_inv_ball : h_rad_inv w ∈ closedBall z_p r_χ := (hh_inv_maps_ball w).1 hw_ball
    have hw_inv_disp : ‖h_rad_inv w - w‖ ≤ ‖v‖ := by
      have h_eq : h_rad (h_rad_inv w) = w := by
        change radialPush z_q r₀ v (h_equiv.symm w) = w
        rw [← hh_eq]
        exact h_equiv.apply_symm_apply w
      calc ‖h_rad_inv w - w‖ = ‖h_rad (h_rad_inv w) - h_rad_inv w‖ := by
            rw [h_eq, norm_sub_rev]
        _ ≤ ‖v‖ := radialPush_norm_sub_le z_q r₀ v (h_rad_inv w)
    let A : E' →L[ℝ] E' := fderiv ℝ h_rad (h_rad_inv w)
    let B : E' →L[ℝ] E' := fderiv ℝ h_rad_inv w
    have hA_sub : ‖A - ContinuousLinearMap.id ℝ E'‖ ≤ pushConst * ‖v‖ / r₀ :=
      radialPush_fderiv_sub_id_norm_le z_q hr₀_pos v (h_rad_inv w)
    have hA_diff : DifferentiableAt ℝ h_rad (h_rad_inv w) :=
      ((hh_cinf.of_le (by simp)).differentiable one_ne_zero).differentiableAt
    have hB_diff : DifferentiableAt ℝ h_rad_inv w :=
      ((hh_inv_cinf.of_le (by simp)).differentiable one_ne_zero).differentiableAt
    have hAB_comp : A.comp B = ContinuousLinearMap.id ℝ E' :=
      comp_of_eventually_eq_id_deriv_rc hA_diff hB_diff
        (Filter.Eventually.of_forall fun u ↦ by
          change radialPush z_q r₀ v (h_equiv.symm u) = u
          rw [← hh_eq]
          exact h_equiv.apply_symm_apply u)
    have hB_norm : ‖B‖ ≤ 2 := by
      have h_eq : B = ContinuousLinearMap.id ℝ E' -
          (A - ContinuousLinearMap.id ℝ E').comp B := by
        ext u
        have := congrArg (fun T : E' →L[ℝ] E' ↦ T u) hAB_comp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
        simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply]
        calc B u = B u + u - A (B u) := by rw [this]; abel
          _ = u - (A (B u) - B u) := by abel
      have h_le : ‖B‖ ≤ 1 + (1 / 4) * ‖B‖ := by
        calc ‖B‖ = ‖ContinuousLinearMap.id ℝ E' -
              (A - ContinuousLinearMap.id ℝ E').comp B‖ := by rw [← h_eq]
          _ ≤ ‖ContinuousLinearMap.id ℝ E'‖ +
              ‖(A - ContinuousLinearMap.id ℝ E').comp B‖ := norm_sub_le _ _
          _ ≤ 1 + ‖A - ContinuousLinearMap.id ℝ E'‖ * ‖B‖ := by
              gcongr
              · exact ContinuousLinearMap.norm_id_le
              · exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 + (1 / 4) * ‖B‖ := by gcongr; exact (hA_sub.trans hκ_lt.le)
      linarith
    have hB_sub : ‖B - ContinuousLinearMap.id ℝ E'‖ ≤ 2 * (pushConst * ‖v‖ / r₀) := by
      have h_eq : B - ContinuousLinearMap.id ℝ E' =
          -(A - ContinuousLinearMap.id ℝ E').comp B := by
        ext u
        have := congrArg (fun T : E' →L[ℝ] E' ↦ T u) hAB_comp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
        simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
          neg_apply, ContinuousLinearMap.comp_apply]
        calc B u - u = B u - A (B u) := by rw [this]
          _ = -(A (B u) - B u) := by abel
      rw [h_eq, norm_neg]
      calc ‖(A - ContinuousLinearMap.id ℝ E').comp B‖
          ≤ ‖A - ContinuousLinearMap.id ℝ E'‖ * ‖B‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (pushConst * ‖v‖ / r₀) * 2 := mul_le_mul hA_sub hB_norm (norm_nonneg _)
            (div_nonneg (mul_nonneg pushConst_pos.le (norm_nonneg _)) hr₀_pos.le)
        _ = 2 * (pushConst * ‖v‖ / r₀) := by ring
    have hV_lip : ‖V (h_rad_inv w) - V w‖ ≤ M_DV * ‖v‖ := by
      have hmv := (convex_closedBall z_p r_χ).norm_image_sub_le_of_norm_fderiv_le
        (fun u hu ↦ ((hV_c1_tgt.differentiableOn one_ne_zero u (hball_tgt hu)).differentiableAt
          ((isOpen_extend_target_rc I e).mem_nhds (hball_tgt hu))))
        hM_DV_bd hw_ball hw_inv_ball
      exact hmv.trans (mul_le_mul_of_nonneg_left hw_inv_disp hM_DV_nn)
    have hDV_lip : ‖fderiv ℝ V (h_rad_inv w) - fderiv ℝ V w‖ ≤ M_DDV * ‖v‖ := by
      have hDV_c1 : ContDiffOn ℝ 1 (fderiv ℝ V) (e.extend I).target :=
        hV_c2.fderiv_of_isOpen (isOpen_extend_target_rc I e) le_rfl
      have hmv := (convex_closedBall z_p r_χ).norm_image_sub_le_of_norm_fderiv_le
        (fun u hu ↦ ((hDV_c1.differentiableOn one_ne_zero u (hball_tgt hu)).differentiableAt
          ((isOpen_extend_target_rc I e).mem_nhds (hball_tgt hu))))
        hM_DDV_bd hw_ball hw_inv_ball
      exact hmv.trans (mul_le_mul_of_nonneg_left hw_inv_disp hM_DDV_nn)
    have hc0_bd : ‖chartVecField e g' w - chartVecField e g w‖ ≤ δ / (2 * C_χ) := by
      rw [hev_g'.eq_of_nhds, hev_g.eq_of_nhds]
      have h_eq : A (V (h_rad_inv w)) - V w =
          (A - ContinuousLinearMap.id ℝ E') (V (h_rad_inv w)) + (V (h_rad_inv w) - V w) := by
        simp
      rw [h_eq]
      have h1 : ‖(A - ContinuousLinearMap.id ℝ E') (V (h_rad_inv w))‖ ≤
          (pushConst * ‖v‖ / r₀) * M_V :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hA_sub (hM_V_bd _ hw_inv_ball) (norm_nonneg _)
            (div_nonneg (mul_nonneg pushConst_pos.le (norm_nonneg _)) hr₀_pos.le))
      have h_sum : ‖(A - ContinuousLinearMap.id ℝ E') (V (h_rad_inv w)) +
          (V (h_rad_inv w) - V w)‖ ≤ K_c0 * ‖v‖ := by
        refine (norm_add_le _ _).trans ?_
        have h_eq_rhs : (pushConst * ‖v‖ / r₀) * M_V + M_DV * ‖v‖ = K_c0 * ‖v‖ := by
          dsimp [K_c0]; ring
        linarith
      have hv_c0' : ‖v‖ < δ / (2 * C_χ * (K_c0 + 1)) := hv_c0
      have hK0_nn : 0 ≤ K_c0 := add_nonneg (mul_nonneg (div_nonneg pushConst_pos.le hr₀_pos.le)
        hM_V_nn) hM_DV_nn
      have hK0_ne : K_c0 + 1 ≠ 0 := ne_of_gt (by linarith)
      calc ‖(A - ContinuousLinearMap.id ℝ E') (V (h_rad_inv w)) + (V (h_rad_inv w) - V w)‖
          ≤ K_c0 * ‖v‖ := h_sum
        _ ≤ (K_c0 + 1) * ‖v‖ := by nlinarith [norm_nonneg v]
        _ ≤ (K_c0 + 1) * (δ / (2 * C_χ * (K_c0 + 1))) :=
            mul_le_mul_of_nonneg_left hv_c0'.le (by linarith)
        _ = δ / (2 * C_χ) := by
            have hC_ne : C_χ ≠ 0 := hC_χ_pos.ne'
            field_simp
    have hc1_bd : ‖fderiv ℝ (fun u : E' ↦ chartVecField e g' u - chartVecField e g u) w‖ ≤
        δ / (2 * C_χ) := by
      have hev_diff : (fun u : E' ↦ chartVecField e g' u - chartVecField e g u) =ᶠ[𝓝 w]
          fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u) (V (h_rad_inv u)) - V u := by
        filter_upwards [hev_g', hev_g] with u hu1 hu2
        rw [hu1, hu2]
      rw [hev_diff.fderiv_eq]
      have h_compA_diff : DifferentiableAt ℝ (fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u)) w :=
        (((hh_cinf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_right
          (by norm_cast)).differentiable one_ne_zero _).comp w hB_diff
      have h_compV_diff : DifferentiableAt ℝ (fun u : E' ↦ V (h_rad_inv u)) w := by
        have hV_diff : DifferentiableAt ℝ V (h_rad_inv w) :=
          ((hV_c1_tgt.differentiableOn one_ne_zero _ (hball_tgt hw_inv_ball)).differentiableAt
            ((isOpen_extend_target_rc I e).mem_nhds (hball_tgt hw_inv_ball)))
        exact hV_diff.comp w hB_diff
      have hV_diff_w : DifferentiableAt ℝ V w :=
        ((hV_c1_tgt.differentiableOn one_ne_zero _ (hball_tgt hw_ball)).differentiableAt
          ((isOpen_extend_target_rc I e).mem_nhds (hball_tgt hw_ball)))
      have h_fd :
          fderiv ℝ (fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u) (V (h_rad_inv u)) - V u) w =
          ((fderiv ℝ (fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u)) w).flip (V (h_rad_inv w))) +
          A.comp (fderiv ℝ (fun u : E' ↦ V (h_rad_inv u)) w) - fderiv ℝ V w := by
        rw [fderiv_fun_sub (h_compA_diff.clm_apply h_compV_diff) hV_diff_w,
          (h_compA_diff.hasFDerivAt.clm_apply h_compV_diff.hasFDerivAt).fderiv,
          add_comm ((fderiv ℝ h_rad (h_rad_inv w)).comp _) _]
      rw [h_fd]
      have h_fd_rad_inv : fderiv ℝ (fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u)) w =
          (fderiv ℝ (fderiv ℝ h_rad) (h_rad_inv w)).comp B := by
        have h_rad2 : DifferentiableAt ℝ (fderiv ℝ h_rad) (h_rad_inv w) :=
          ((hh_cinf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_right
            (by norm_cast)).differentiable one_ne_zero _
        exact (h_rad2.hasFDerivAt.comp w hB_diff.hasFDerivAt).fderiv
      have h_fd_V_inv : fderiv ℝ (fun u : E' ↦ V (h_rad_inv u)) w =
          (fderiv ℝ V (h_rad_inv w)).comp B := by
        have hV_diff : DifferentiableAt ℝ V (h_rad_inv w) :=
          ((hV_c1_tgt.differentiableOn one_ne_zero _ (hball_tgt hw_inv_ball)).differentiableAt
            ((isOpen_extend_target_rc I e).mem_nhds (hball_tgt hw_inv_ball)))
        exact (hV_diff.hasFDerivAt.comp w hB_diff.hasFDerivAt).fderiv
      have h_D2_rad : ‖fderiv ℝ (fderiv ℝ h_rad) (h_rad_inv w)‖ ≤ M_G * ‖v‖ := by
        have heq_rad : fderiv ℝ h_rad = fun u : E' ↦
            ContinuousLinearMap.id ℝ E' + (G_rad (u - z_q)).smulRight v := by
          ext1 u
          have h_fd_u : HasFDerivAt (fun y : E' ↦ radialPush z_q r₀ v y - y)
              ((G_rad (u - z_q)).smulRight v) u := by
            have h_norm : HasFDerivAt (fun y : E' ↦ ‖y - z_q‖ ^ 2)
                (2 • innerSL ℝ (u - z_q)) u := by
              simpa using ((hasFDerivAt_id u).sub_const z_q).norm_sq
            have h_g : HasFDerivAt (fun y : E' ↦ ‖y - z_q‖ ^ 2 / r₀ ^ 2)
                ((2 / r₀ ^ 2 : ℝ) • innerSL ℝ (u - z_q)) u := by
              have h1 : (r₀ ^ 2)⁻¹ • (2 • innerSL ℝ (u - z_q)) =
                  (2 / r₀ ^ 2 : ℝ) • innerSL ℝ (u - z_q) := by
                ext z; simp [div_eq_inv_mul]; ring
              rw [← h1]
              simpa only [div_eq_inv_mul, smul_eq_mul] using h_norm.const_mul (r₀ ^ 2)⁻¹
            have hb_d : HasDerivAt (fun s : ℝ ↦ radialBump s)
                (deriv (fun s : ℝ ↦ radialBump s) (‖u - z_q‖ ^ 2 / r₀ ^ 2))
                (‖u - z_q‖ ^ 2 / r₀ ^ 2) :=
              ((radialBump.contDiff (n := (1 : ℕ∞))).differentiable
                (by simp)).differentiableAt.hasDerivAt
            have h_sub_eq : (fun y : E' ↦ radialPush z_q r₀ v y - y) =
                fun y ↦ radialBump (‖y - z_q‖ ^ 2 / r₀ ^ 2) • v := by
              ext y; simp [radialPush_def]
            rw [h_sub_eq]
            exact (hb_d.comp_hasFDerivAt u h_g).smul_const v
          have h1 : DifferentiableAt ℝ h_rad u :=
            ((hh_cinf.of_le (by simp)).differentiable one_ne_zero).differentiableAt
          have hid_eq : fderiv ℝ (id : E' → E') u = ContinuousLinearMap.id ℝ E' := fderiv_id
          have hsub := fderiv_fun_sub h1 (differentiableAt_id (x := u))
          rw [hid_eq] at hsub
          have h_fd_u' : HasFDerivAt (fun y : E' ↦ h_rad y - id y)
              ((G_rad (u - z_q)).smulRight v) u := h_fd_u
          rw [← sub_add_cancel (fderiv ℝ h_rad u) (ContinuousLinearMap.id ℝ E'), ← hsub,
            h_fd_u'.fderiv, add_comm]
        let S_v_lin : (E' →L[ℝ] ℝ) →ₗ[ℝ] (E' →L[ℝ] E') :=
          { toFun := fun φ ↦ φ.smulRight v
            map_add' := fun φ₁ φ₂ ↦ by ext z; simp [add_smul]
            map_smul' := fun c φ ↦ by ext z; simp [smul_smul] }
        let S_v : (E' →L[ℝ] ℝ) →L[ℝ] (E' →L[ℝ] E') :=
          LinearMap.mkContinuous S_v_lin ‖v‖ fun φ ↦
            ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg v) (norm_nonneg φ))
              fun z ↦ by
                change ‖φ z • v‖ ≤ ‖v‖ * ‖φ‖ * ‖z‖
                rw [norm_smul]
                calc ‖φ z‖ * ‖v‖ ≤ (‖φ‖ * ‖z‖) * ‖v‖ :=
                      mul_le_mul_of_nonneg_right (φ.le_opNorm z) (norm_nonneg v)
                  _ = ‖v‖ * ‖φ‖ * ‖z‖ := by ring
        have hS_v_norm : ‖S_v‖ ≤ ‖v‖ :=
          LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _
        have h_fderiv_eq : fderiv ℝ (fderiv ℝ h_rad) (h_rad_inv w) =
            S_v.comp (fderiv ℝ G_rad (h_rad_inv w - z_q)) := by
          have h_eq_fn : fderiv ℝ h_rad = fun u : E' ↦
              ContinuousLinearMap.id ℝ E' + S_v (G_rad (u - z_q)) := heq_rad
          rw [h_eq_fn]
          have h_G_diff : DifferentiableAt ℝ G_rad (h_rad_inv w - z_q) :=
            ((hG_rad_cinf.of_le (by simp)).differentiable one_ne_zero).differentiableAt
          have h_sub_diff : HasFDerivAt (fun u : E' ↦ u - z_q)
              (ContinuousLinearMap.id ℝ E') (h_rad_inv w) :=
            (hasFDerivAt_id (h_rad_inv w)).sub_const z_q
          have h_comp_G : HasFDerivAt (fun u : E' ↦ G_rad (u - z_q))
              (fderiv ℝ G_rad (h_rad_inv w - z_q)) (h_rad_inv w) := by
            have h1 := h_G_diff.hasFDerivAt.comp (h_rad_inv w) h_sub_diff
            rw [ContinuousLinearMap.comp_id] at h1
            exact h1
          have h_add_fd := ((hasFDerivAt_const (ContinuousLinearMap.id ℝ E') (h_rad_inv w)).add
            (S_v.hasFDerivAt.comp (h_rad_inv w) h_comp_G)).fderiv
          rw [zero_add] at h_add_fd
          exact h_add_fd
        rw [h_fderiv_eq]
        calc ‖S_v.comp (fderiv ℝ G_rad (h_rad_inv w - z_q))‖
            ≤ ‖S_v‖ * ‖fderiv ℝ G_rad (h_rad_inv w - z_q)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖v‖ * M_G := mul_le_mul hS_v_norm (hM_G_bd _) (norm_nonneg _) (norm_nonneg v)
          _ = M_G * ‖v‖ := mul_comm _ _
      have h_term1 : ‖(fderiv ℝ (fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u)) w).flip
          (V (h_rad_inv w))‖ ≤ 2 * M_G * M_V * ‖v‖ := by
        rw [h_fd_rad_inv]
        calc ‖((fderiv ℝ (fderiv ℝ h_rad) (h_rad_inv w)).comp B).flip (V (h_rad_inv w))‖
            ≤ ‖((fderiv ℝ (fderiv ℝ h_rad) (h_rad_inv w)).comp B).flip‖ *
                ‖V (h_rad_inv w)‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖(fderiv ℝ (fderiv ℝ h_rad) (h_rad_inv w)).comp B‖ *
                ‖V (h_rad_inv w)‖ := by
                rw [ContinuousLinearMap.opNorm_flip]
          _ ≤ (‖fderiv ℝ (fderiv ℝ h_rad) (h_rad_inv w)‖ * ‖B‖) *
                ‖V (h_rad_inv w)‖ := by
                gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (M_G * ‖v‖ * 2) * M_V := by
                gcongr; exact hM_V_bd _ hw_inv_ball
          _ = 2 * M_G * M_V * ‖v‖ := by ring
      have h_term2 :
          ‖A.comp (fderiv ℝ (fun u : E' ↦ V (h_rad_inv u)) w) - fderiv ℝ V w‖ ≤
            (4 * (pushConst / r₀) * M_DV + 2 * M_DDV) * ‖v‖ := by
        rw [h_fd_V_inv]
        have h_split : A.comp ((fderiv ℝ V (h_rad_inv w)).comp B) - fderiv ℝ V w =
            (A - ContinuousLinearMap.id ℝ E').comp ((fderiv ℝ V (h_rad_inv w)).comp B) +
            (fderiv ℝ V (h_rad_inv w) - fderiv ℝ V w).comp B +
            (fderiv ℝ V w).comp (B - ContinuousLinearMap.id ℝ E') := by
          ext z; simp
        rw [h_split]
        have hs1 : ‖(A - ContinuousLinearMap.id ℝ E').comp
            ((fderiv ℝ V (h_rad_inv w)).comp B)‖ ≤
              2 * (pushConst / r₀) * M_DV * ‖v‖ := by
          calc _ ≤ ‖A - ContinuousLinearMap.id ℝ E'‖ *
                  ‖(fderiv ℝ V (h_rad_inv w)).comp B‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖A - ContinuousLinearMap.id ℝ E'‖ *
                  (‖fderiv ℝ V (h_rad_inv w)‖ * ‖B‖) := by
                gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (pushConst * ‖v‖ / r₀) * (M_DV * 2) := by
                refine mul_le_mul hA_sub (mul_le_mul (hM_DV_bd _ hw_inv_ball) hB_norm
                  (norm_nonneg B) hM_DV_nn)
                  (mul_nonneg (norm_nonneg (fderiv ℝ V (h_rad_inv w))) (norm_nonneg B))
                  (div_nonneg (mul_nonneg pushConst_pos.le (norm_nonneg v)) hr₀_pos.le)
            _ = 2 * (pushConst / r₀) * M_DV * ‖v‖ := by ring
        have hs2 :
            ‖(fderiv ℝ V (h_rad_inv w) - fderiv ℝ V w).comp B‖ ≤ 2 * M_DDV * ‖v‖ := by
          calc _ ≤ ‖fderiv ℝ V (h_rad_inv w) - fderiv ℝ V w‖ * ‖B‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (M_DDV * ‖v‖) * 2 := by gcongr
            _ = 2 * M_DDV * ‖v‖ := by ring
        have hs3 : ‖(fderiv ℝ V w).comp (B - ContinuousLinearMap.id ℝ E')‖ ≤
            2 * (pushConst / r₀) * M_DV * ‖v‖ := by
          calc _ ≤ ‖fderiv ℝ V w‖ * ‖B - ContinuousLinearMap.id ℝ E'‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ M_DV * (2 * (pushConst * ‖v‖ / r₀)) := by gcongr; exact hM_DV_bd _ hw_ball
            _ = 2 * (pushConst / r₀) * M_DV * ‖v‖ := by ring
        have htri := (norm_add_le
          ((A - ContinuousLinearMap.id ℝ E').comp ((fderiv ℝ V (h_rad_inv w)).comp B) +
            (fderiv ℝ V (h_rad_inv w) - fderiv ℝ V w).comp B)
          ((fderiv ℝ V w).comp (B - ContinuousLinearMap.id ℝ E'))).trans
          (add_le_add (norm_add_le
            ((A - ContinuousLinearMap.id ℝ E').comp ((fderiv ℝ V (h_rad_inv w)).comp B))
            ((fderiv ℝ V (h_rad_inv w) - fderiv ℝ V w).comp B)) le_rfl)
        linarith
      have h_sum : ‖((fderiv ℝ (fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u)) w).flip
          (V (h_rad_inv w))) +
          A.comp (fderiv ℝ (fun u : E' ↦ V (h_rad_inv u)) w) - fderiv ℝ V w‖ ≤
            K_c1 * ‖v‖ := by
        have h_add_sub : ∀ (X Y Z : E' →L[ℝ] E'), ‖X + Y - Z‖ ≤ ‖X‖ + ‖Y - Z‖ :=
          fun X Y Z ↦ by rw [add_sub_assoc]; exact norm_add_le _ _
        have h1 := (h_add_sub
          ((fderiv ℝ (fun u : E' ↦ fderiv ℝ h_rad (h_rad_inv u)) w).flip (V (h_rad_inv w)))
          (A.comp (fderiv ℝ (fun u : E' ↦ V (h_rad_inv u)) w))
          (fderiv ℝ V w)).trans (add_le_add h_term1 h_term2)
        have h_eq_rhs :
            2 * M_G * M_V * ‖v‖ + (4 * (pushConst / r₀) * M_DV + 2 * M_DDV) * ‖v‖ =
              K_c1 * ‖v‖ := by
          dsimp [K_c1]; ring
        linarith
      have hv_c1' : ‖v‖ < δ / (2 * C_χ * (K_c1 + 1)) := hv_c1
      have hK1_nn : 0 ≤ K_c1 := by
        have hp := pushConst_pos
        dsimp only [K_c1]
        positivity
      have hK1_ne : K_c1 + 1 ≠ 0 := ne_of_gt (by linarith)
      calc _ ≤ K_c1 * ‖v‖ := h_sum
        _ ≤ (K_c1 + 1) * ‖v‖ := by nlinarith [norm_nonneg v]
        _ ≤ (K_c1 + 1) * (δ / (2 * C_χ * (K_c1 + 1))) :=
            mul_le_mul_of_nonneg_left hv_c1'.le (by linarith)
        _ = δ / (2 * C_χ) := by
            have hC_ne : C_χ ≠ 0 := hC_χ_pos.ne'
            field_simp
    exact ⟨hc0_bd, hc1_bd⟩
  · have hw_out : 5 * r_χ / 8 < ‖w - z_p‖ := not_le.1 hw_inner
    have hU_out_open : IsOpen ((e.extend I).target ∩ {u : E' | 5 * r_χ / 8 < ‖u - z_p‖}) :=
      (isOpen_extend_target_rc I e).inter
        (isOpen_Ioi.preimage (continuous_norm.comp (continuous_id.sub continuous_const)))
    have hw_tgt : w ∈ (e.extend I).target := hball_tgt hw_ball
    have hev_out : (fun u : E' ↦ chartVecField e g' u - chartVecField e g u) =ᶠ[𝓝 w] 0 := by
      filter_upwards [hU_out_open.mem_nhds ⟨hw_tgt, hw_out⟩] with u hu
      have hu_far : r₀ < ‖u - z_q‖ := by
        have htri : ‖u - z_p‖ ≤ ‖u - z_q‖ + ‖z_q - z_p‖ := by
          simpa using norm_add_le (u - z_q) (z_q - z_p)
        rw [norm_sub_rev z_q z_p] at htri
        have hu2 : 5 * r_χ / 8 < ‖u - z_p‖ := hu.2
        dsimp only [r₀]
        linarith
      have hh_u : h_rad u = u := radialPush_eq_self hr₀_pos hu_far.le
      have hh_inv_u : h_rad_inv u = u := by
        change h_equiv.symm u = u
        rw [h_equiv.symm_apply_eq, hh_eq]
        exact hh_u.symm
      have hx_src : (e.extend I).symm u ∈ e.source := by
        rw [← e.extend_source (I := I)]; exact (e.extend I).map_target hu.1
      have hx_inv : χ_inv ((e.extend I).symm u) = (e.extend I).symm u := by
        rw [hχ_inv_def _ hx_src, (e.extend I).right_inv hu.1]
        change (e.extend I).symm (h_rad_inv u) = (e.extend I).symm u
        rw [hh_inv_u]
      have h_cont_ext : ContinuousOn (e.extend I) e.source := by
        simpa only [e.extend_source] using (e.contMDiffOn_extend (I := I) he1).continuousOn
      have h_open_x :
          IsOpen (e.source ∩ (e.extend I) ⁻¹' {z : E' | 5 * r_χ / 8 < ‖z - z_p‖}) :=
        h_cont_ext.isOpen_inter_preimage e.open_source
          (isOpen_Ioi.preimage (continuous_norm.comp (continuous_id.sub continuous_const)))
      have hx_mem : (e.extend I).symm u ∈
          e.source ∩ (e.extend I) ⁻¹' {z : E' | 5 * r_χ / 8 < ‖z - z_p‖} := by
        refine ⟨hx_src, ?_⟩
        change 5 * r_χ / 8 < ‖e.extend I ((e.extend I).symm u) - z_p‖
        rw [(e.extend I).right_inv hu.1]
        exact hu.2
      have hev_χ : χ =ᶠ[𝓝 ((e.extend I).symm u)] id := by
        filter_upwards [h_open_x.mem_nhds hx_mem] with x hx
        have hx_far : r₀ < ‖e.extend I x - z_q‖ := by
          have htri : ‖e.extend I x - z_p‖ ≤ ‖e.extend I x - z_q‖ + ‖z_q - z_p‖ := by
            simpa using norm_add_le (e.extend I x - z_q) (z_q - z_p)
          rw [norm_sub_rev z_q z_p] at htri
          have hx2 : 5 * r_χ / 8 < ‖e.extend I x - z_p‖ := hx.2
          dsimp only [r₀]
          linarith
        rw [hχ_def x hx.1, radialPush_eq_self hr₀_pos hx_far.le]
        exact (e.extend I).left_inv (by rw [e.extend_source]; exact hx.1)
      have hg'_eq_g : g' ((e.extend I).symm u) = g ((e.extend I).symm u) := by
        have hmfd : mfderiv I I χ ((e.extend I).symm u) =
            ContinuousLinearMap.id ℝ (TangentSpace I ((e.extend I).symm u)) :=
          hev_χ.mfderiv_eq.trans mfderiv_id
        have h_dep : ∀ z, z = (e.extend I).symm u →
            mfderiv I I χ z (g z) =
              mfderiv I I χ ((e.extend I).symm u) (g ((e.extend I).symm u)) := by
          rintro _ rfl; rfl
        rw [hg'_def]
        change mfderiv I I χ (χ_inv ((e.extend I).symm u))
          (g (χ_inv ((e.extend I).symm u))) = g ((e.extend I).symm u)
        rw [h_dep _ hx_inv, hmfd]
        rfl
      change chartVecField e g' u - chartVecField e g u = 0
      suffices chartVecField e g' u = chartVecField e g u by rw [this, sub_self]
      rw [chartVecField_eq_mfderiv he1 _ hu.1, chartVecField_eq_mfderiv he1 _ hu.1, hg'_eq_g]
    have h0_val : chartVecField e g' w - chartVecField e g w = 0 := hev_out.eq_of_nhds
    have h0_fd : fderiv ℝ (fun u : E' ↦ chartVecField e g' u - chartVecField e g u) w = 0 := by
      rw [hev_out.fderiv_eq]
      exact fderiv_const_apply (0 : E')
    change ‖chartVecField e g' w - chartVecField e g w‖ ≤ δ / (2 * C_χ) ∧
      ‖fderiv ℝ (fun u : E' ↦ chartVecField e g' u - chartVecField e g u) w‖ ≤
        δ / (2 * C_χ)
    rw [h0_val, h0_fd, norm_zero, norm_zero]
    exact ⟨hδ_chart_pos.le, hδ_chart_pos.le⟩

/-- **Smooth radial-push manifold conjugacy**: given a `C^\infty` chart `e` around `p`,
a radius `r_χ > 0` with `closedBall (e.extend I p) r_χ ⊆ (e.extend I).target`, a `C^\infty`
reference vector field `f`, a finite `C^2` chart family `(Ψ, K_Ψ)`, and `δ > 0`, there is a
radius `r_push ∈ (0, r_χ / 4)` such that for any complete `C^\infty` vector field `g` agreeing
with `f` on `K_χ := (e.extend I).symm '' closedBall (e.extend I p) r_χ`, any `q₀ ∈ e.source`
with `‖e.extend I p - e.extend I q₀‖ < r_push`, and any period `P > 0` of `q₀` under `g`,
pushing `g` forward by a `C^\infty` self-diffeomorphism supported inside `K_χ` produces a
complete `C^\infty` vector field `g'` satisfying `IsC1Close I Ψ K_Ψ δ g g'`, `g' = g` outside
`K_χ`, and having a closed periodic orbit of period `P` passing through `p`. -/
theorem exists_conjVectorField_by_radialPush
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {p : M} (hp : p ∈ e.source)
    {r_χ : ℝ} (hr_χ : 0 < r_χ)
    (hball_tgt : closedBall (e.extend I p) r_χ ⊆ (e.extend I).target)
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    {κ : Type*} [Finite κ]
    (Ψ : κ → OpenPartialHomeomorph M H) (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_Ψ_comp : ∀ j, IsCompact (K_Ψ j))
    (hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source)
    {δ : ℝ} (hδ : 0 < δ) :
    let h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    let K_χ : Set M := (e.extend I).symm '' closedBall (e.extend I p) r_χ
    ∃ r_push > (0 : ℝ), r_push < r_χ / 4 ∧
      ∀ {g : (x : M) → TangentSpace I x}
        (hg : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, g x⟩ : TangentBundle I M)))
        (hgc : TauCeti.IsCompleteVectorField g),
        (∀ y ∈ K_χ, g y = f y) →
        ∀ {q₀ : M}, q₀ ∈ e.source → ‖e.extend I p - e.extend I q₀‖ < r_push →
        ∀ {P : ℝ},
        (∀ t : ℝ, TauCeti.globalFlow g (hg.of_le h1inf) hgc (t + P) q₀ =
          TauCeti.globalFlow g (hg.of_le h1inf) hgc t q₀) →
        ∃ (g' : (x : M) → TangentSpace I x)
          (hg' : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, g' x⟩ : TangentBundle I M)))
          (hgc' : TauCeti.IsCompleteVectorField g'),
          IsC1Close I Ψ K_Ψ δ g g' ∧
          (∀ y ∉ K_χ, g' y = g y) ∧
          (∀ t : ℝ, TauCeti.globalFlow g' (hg'.of_le h1inf) hgc' (t + P) p =
            TauCeti.globalFlow g' (hg'.of_le h1inf) hgc' t p) ∧
          TauCeti.globalFlow g' (hg'.of_le h1inf) hgc' P p = p := by
  classical
  intro h1inf K_χ
  have h2inf : (2 : ℕ∞ω) ≤ ∞ := by simp
  have h3inf : (3 : ℕ∞ω) ≤ ∞ := by simp
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  have : IsManifold I 2 M := IsManifold.of_le h2inf
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le h1inf he
  have he2 : e ∈ IsManifold.maximalAtlas I 2 M := IsManifold.maximalAtlas_subset_of_le h2inf he
  have he3 : e ∈ IsManifold.maximalAtlas I 3 M := IsManifold.maximalAtlas_subset_of_le h3inf he
  have hcont_symm : ContinuousOn (e.extend I).symm (e.extend I).target := by
    rw [extend_target_eq_image_rc I e]
    exact (contMDiffOn_extend_symm he1).continuousOn
  have hK_χ_comp : IsCompact K_χ :=
    (isCompact_closedBall _ _).image_of_continuousOn (hcont_symm.mono hball_tgt)
  have hK_χ_sub : K_χ ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← e.extend_source (I := I)]
    exact (e.extend I).map_target (hball_tgt hw)
  obtain ⟨C_χ, hC_χ_pos, hC_χ_bound⟩ :=
    exists_c1Close_of_isC1CloseOnChart he2 hK_χ_comp hK_χ_sub Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub
  set z_p : E' := e.extend I p
  let r₀ : ℝ := r_χ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_χ
  -- Bounds on `V := chartVecField e f` on the compact convex ball `closedBall z_p r_χ`
  let V : E' → E' := chartVecField e f
  have hV_c2 : ContDiffOn ℝ 2 V (e.extend I).target :=
    contDiffOn_chartVecField (m := 2) (n := (3 : ℕ∞ω)) (by norm_cast) (by norm_cast) he3
      (hf.of_le (by simp))
  have hV_c2_ball : ContDiffOn ℝ 2 V (closedBall z_p r_χ) := hV_c2.mono hball_tgt
  have hV_c1_tgt : ContDiffOn ℝ 1 V (e.extend I).target := hV_c2.of_le (by norm_cast)
  have hV_cont : ContinuousOn (fun w ↦ ‖V w‖) (closedBall z_p r_χ) :=
    hV_c2_ball.continuousOn.norm
  have hDV_cont : ContinuousOn (fun w ↦ ‖fderiv ℝ V w‖) (closedBall z_p r_χ) :=
    (hV_c1_tgt.continuousOn_fderiv_of_isOpen (isOpen_extend_target_rc I e) le_rfl).mono
      hball_tgt |>.norm
  have hDDV_cont :
      ContinuousOn (fun w ↦ ‖fderiv ℝ (fderiv ℝ V) w‖) (closedBall z_p r_χ) :=
    ((hV_c2.fderiv_of_isOpen (isOpen_extend_target_rc I e) le_rfl).continuousOn_fderiv_of_isOpen
      (isOpen_extend_target_rc I e) le_rfl).mono hball_tgt |>.norm
  obtain ⟨M_V0, hM_V0⟩ := (isCompact_closedBall z_p r_χ).bddAbove_image hV_cont
  obtain ⟨M_DV0, hM_DV0⟩ := (isCompact_closedBall z_p r_χ).bddAbove_image hDV_cont
  obtain ⟨M_DDV0, hM_DDV0⟩ := (isCompact_closedBall z_p r_χ).bddAbove_image hDDV_cont
  let M_V : ℝ := max M_V0 0
  let M_DV : ℝ := max M_DV0 0
  let M_DDV : ℝ := max M_DDV0 0
  have hM_V_nn : 0 ≤ M_V := le_max_right _ _
  have hM_DV_nn : 0 ≤ M_DV := le_max_right _ _
  have hM_DDV_nn : 0 ≤ M_DDV := le_max_right _ _
  have hM_V_bd : ∀ w ∈ closedBall z_p r_χ, ‖V w‖ ≤ M_V :=
    fun w hw ↦ (hM_V0 ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  have hM_DV_bd : ∀ w ∈ closedBall z_p r_χ, ‖fderiv ℝ V w‖ ≤ M_DV :=
    fun w hw ↦ (hM_DV0 ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  have hM_DDV_bd : ∀ w ∈ closedBall z_p r_χ, ‖fderiv ℝ (fderiv ℝ V) w‖ ≤ M_DDV :=
    fun w hw ↦ (hM_DDV0 ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  -- Uniform 2nd-derivative bound for `radialPush` with fixed radius `r₀ = r_χ / 2`
  let G_rad : E' → (E' →L[ℝ] ℝ) := fun u ↦
    deriv (fun s : ℝ ↦ radialBump s) (‖u‖ ^ 2 / r₀ ^ 2) •
      ((2 / r₀ ^ 2 : ℝ) • innerSL ℝ u)
  have hG_rad_cinf : ContDiff ℝ ∞ G_rad := by
    have h1 : ContDiff ℝ ∞
        (fun u : E' ↦ deriv (fun s : ℝ ↦ radialBump s) (‖u‖ ^ 2 / r₀ ^ 2)) :=
      (((contDiff_infty_iff_deriv.mp (radialBump.contDiff (n := (⊤ : ℕ∞)))).2).of_le
        (mod_cast le_top)).comp ((contDiff_id.norm_sq ℝ).div_const (r₀ ^ 2))
    have h2 : ContDiff ℝ ∞ (fun u : E' ↦ (2 / r₀ ^ 2 : ℝ) • innerSL ℝ u) :=
      ((2 / r₀ ^ 2 : ℝ) • (innerSL ℝ : E' →L[ℝ] E' →L[ℝ] ℝ)).contDiff
    exact h1.smul h2
  have hG_rad_zero : ∀ u : E', r₀ ≤ ‖u‖ → G_rad u = 0 := fun u hu ↦ by
    have h1 : 1 ≤ ‖u‖ ^ 2 / r₀ ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hr₀_pos)]
      exact sq_le_sq' (by linarith [norm_nonneg u]) hu
    have hderiv0 : deriv (fun s : ℝ ↦ radialBump s) (‖u‖ ^ 2 / r₀ ^ 2) = 0 := by
      have hwithin : HasDerivWithinAt (fun s : ℝ ↦ radialBump s) 0
          (Set.Ici (‖u‖ ^ 2 / r₀ ^ 2)) (‖u‖ ^ 2 / r₀ ^ 2) := by
        refine (hasDerivWithinAt_const _ _ 0).congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact radialBump_eq_zero_of_one_le (h1.trans hs)
      have hdiff : HasDerivAt (fun s : ℝ ↦ radialBump s)
          (deriv (fun s : ℝ ↦ radialBump s) (‖u‖ ^ 2 / r₀ ^ 2))
          (‖u‖ ^ 2 / r₀ ^ 2) :=
        ((radialBump.contDiff (n := (1 : ℕ∞))).differentiable
          (by simp)).differentiableAt.hasDerivAt
      simpa using congrArg (fun φ : ℝ →L[ℝ] ℝ ↦ φ 1)
        ((uniqueDiffWithinAt_Ici _).eq hdiff.hasDerivWithinAt hwithin)
    simp [G_rad, hderiv0]
  obtain ⟨M_G0, hM_G0⟩ := (isCompact_closedBall (0 : E') r₀).bddAbove_image
    (hG_rad_cinf.continuous_fderiv (by simp)).norm.continuousOn
  let M_G : ℝ := max M_G0 0
  have hM_G_nn : 0 ≤ M_G := le_max_right _ _
  have hM_G_bd : ∀ u : E', ‖fderiv ℝ G_rad u‖ ≤ M_G := fun u ↦ by
    by_cases hu : ‖u‖ ≤ r₀
    · exact (hM_G0 ⟨u, by simpa [mem_closedBall, dist_zero_right] using hu, rfl⟩).trans
        (le_max_left _ _)
    · have hu_gt : r₀ < ‖u‖ := not_le.1 hu
      have hev : G_rad =ᶠ[𝓝 u] fun _ ↦ (0 : E' →L[ℝ] ℝ) := by
        have hopen : IsOpen {w : E' | r₀ < ‖w‖} := isOpen_Ioi.preimage continuous_norm
        filter_upwards [hopen.mem_nhds hu_gt] with w hw
        exact hG_rad_zero w hw.le
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hM_G_nn
  let K_c0 : ℝ := (pushConst / r₀) * M_V + M_DV
  let K_c1 : ℝ := 2 * M_G * M_V + 4 * (pushConst / r₀) * M_DV + 2 * M_DDV
  have hK0_nn : 0 ≤ K_c0 := add_nonneg (mul_nonneg (div_nonneg pushConst_pos.le hr₀_pos.le)
    hM_V_nn) hM_DV_nn
  have hK1_nn : 0 ≤ K_c1 := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_G_nn)
    hM_V_nn) (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg pushConst_pos.le hr₀_pos.le))
    hM_DV_nn)) (mul_nonneg (by norm_num) hM_DDV_nn)
  let r_push : ℝ := min (r_χ / 8) (min (r₀ / (4 * pushConst + 1))
    (min (δ / (2 * C_χ * (K_c0 + 1))) (δ / (2 * C_χ * (K_c1 + 1)))))
  have hr_push_pos : 0 < r_push := by
    refine lt_min (by positivity)
      (lt_min (div_pos hr₀_pos (by linarith [pushConst_pos])) (lt_min ?_ ?_))
    · exact div_pos hδ (mul_pos (mul_pos (by norm_num) hC_χ_pos) (by linarith))
    · exact div_pos hδ (mul_pos (mul_pos (by norm_num) hC_χ_pos) (by linarith))
  have hr_push_lt : r_push < r_χ / 4 := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨r_push, hr_push_pos, hr_push_lt, ?_⟩
  intro g hg hgc h_agree q₀ hq₀ hq₀_dist P hP_per
  have hg1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, g x⟩ : TangentBundle I M)) :=
    hg.of_le h1inf
  set z_q : E' := e.extend I q₀
  set v : E' := z_p - z_q
  have hv_lt : ‖v‖ < r_push := hq₀_dist
  have hκ_lt : pushConst * ‖v‖ / r₀ < 1 / 4 := by
    have h1 : ‖v‖ < r₀ / (4 * pushConst + 1) :=
      hv_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpos : 0 < 4 * pushConst + 1 := by linarith [pushConst_pos]
    have h2 : pushConst * ‖v‖ < r₀ / 4 := by
      calc pushConst * ‖v‖ ≤ pushConst * (r₀ / (4 * pushConst + 1)) :=
            mul_le_mul_of_nonneg_left h1.le pushConst_pos.le
        _ < r₀ / 4 := by
            rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num)]
            nlinarith [pushConst_pos]
    rwa [div_lt_iff₀ hr₀_pos, mul_comm (1 / 4 : ℝ) r₀, ← div_eq_mul_one_div]
  let h_rad : E' → E' := radialPush z_q r₀ v
  have hh_bij : Bijective h_rad := radialPush_bijective hr₀_pos (hκ_lt.trans (by norm_num))
  let h_equiv := Equiv.ofBijective h_rad hh_bij
  let h_rad_inv : E' → E' := h_equiv.symm
  have hh_cinf : ContDiff ℝ ∞ h_rad := radialPush_contDiff z_q r₀ v
  have hh_inv_cinf : ContDiff ℝ ∞ h_rad_inv :=
    radialPush_contDiff_symm hr₀_pos (hκ_lt.trans (by norm_num))
  have hh_eq_id_out : ∀ w : E', w ∉ closedBall z_p r_χ → h_rad w = w := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm, not_le] at hw
    apply radialPush_eq_self hr₀_pos
    have hv_small : ‖z_p - z_q‖ < r_χ / 8 := hv_lt.trans_le (min_le_left _ _)
    have htri : ‖w - z_p‖ ≤ ‖w - z_q‖ + ‖z_q - z_p‖ := by
      simpa using norm_add_le (w - z_q) (z_q - z_p)
    rw [norm_sub_rev z_q z_p] at htri
    have hr0_eq : r₀ = r_χ / 2 := rfl
    linarith [hr0_eq]
  have hh_inv_eq_id_out :
      ∀ w : E', w ∉ closedBall z_p r_χ → h_rad_inv w = w := fun w hw ↦ by
    have h1 : h_rad w = w := hh_eq_id_out w hw
    exact (h_equiv.symm_apply_eq).2 h1.symm
  have hh_maps_ball :
      ∀ w : E', w ∈ closedBall z_p r_χ ↔ h_rad w ∈ closedBall z_p r_χ := by
    intro w
    by_cases hw : w ∈ closedBall z_p r_χ
    · refine ⟨fun _ ↦ ?_, fun _ ↦ hw⟩
      rw [mem_closedBall, dist_eq_norm]
      by_cases h_in : ‖w - z_q‖ < r₀
      · have hv_small : ‖v‖ < r_χ / 8 := hv_lt.trans_le (min_le_left _ _)
        have h_w_p : ‖w - z_p‖ ≤ ‖w - z_q‖ + ‖z_q - z_p‖ := by
          simpa using norm_add_le (w - z_q) (z_q - z_p)
        rw [norm_sub_rev z_q z_p] at h_w_p
        have h_disp : ‖h_rad w - w‖ ≤ ‖v‖ := radialPush_norm_sub_le z_q r₀ v w
        have h_tri : ‖h_rad w - z_p‖ ≤ ‖h_rad w - w‖ + ‖w - z_p‖ := by
          simpa using norm_add_le (h_rad w - w) (w - z_p)
        have hr0_eq : r₀ = r_χ / 2 := rfl
        change ‖h_rad w - z_p‖ ≤ r_χ
        linarith
      · change ‖radialPush z_q r₀ v w - z_p‖ ≤ r_χ
        rw [radialPush_eq_self hr₀_pos (not_lt.1 h_in)]
        simpa [mem_closedBall, dist_eq_norm] using hw
    · rw [hh_eq_id_out w hw]
  have hh_inv_maps_ball :
      ∀ w : E', w ∈ closedBall z_p r_χ ↔ h_rad_inv w ∈ closedBall z_p r_χ :=
    fun w ↦ by
      have h1 := hh_maps_ball (h_rad_inv w)
      have h_app : h_rad (h_rad_inv w) = w := h_equiv.apply_symm_apply w
      rw [h_app] at h1
      exact h1.symm
  let χ : M → M :=
    fun x ↦ if x ∈ e.source then (e.extend I).symm (h_rad (e.extend I x)) else x
  let χ_inv : M → M :=
    fun x ↦ if x ∈ e.source then (e.extend I).symm (h_rad_inv (e.extend I x)) else x
  have hχ_out : ∀ x ∉ K_χ, χ x = x := fun x hx ↦ by
    by_cases hxs : x ∈ e.source
    · have hxw : e.extend I x ∉ closedBall z_p r_χ := fun hmem ↦ by
        apply hx
        exact ⟨e.extend I x, hmem, (e.extend I).left_inv (by rwa [e.extend_source])⟩
      simp only [χ, hxs, ↓reduceIte, hh_eq_id_out _ hxw,
        (e.extend I).left_inv (by rwa [e.extend_source])]
    · simp [χ, hxs]
  have hχ_inv_out : ∀ x ∉ K_χ, χ_inv x = x := fun x hx ↦ by
    by_cases hxs : x ∈ e.source
    · have hxw : e.extend I x ∉ closedBall z_p r_χ := fun hmem ↦ by
        apply hx
        exact ⟨e.extend I x, hmem, (e.extend I).left_inv (by rwa [e.extend_source])⟩
      simp only [χ_inv, hxs, ↓reduceIte, hh_inv_eq_id_out _ hxw,
        (e.extend I).left_inv (by rwa [e.extend_source])]
    · simp [χ_inv, hxs]
  have hχ_in_tgt :
      ∀ x ∈ e.source, h_rad (e.extend I x) ∈ (e.extend I).target := fun x hx ↦ by
    by_cases hxw : e.extend I x ∈ closedBall z_p r_χ
    · exact hball_tgt ((hh_maps_ball _).1 hxw)
    · rw [hh_eq_id_out _ hxw]
      exact (e.extend I).map_source (by rwa [e.extend_source])
  have hχ_inv_in_tgt : ∀ x ∈ e.source, h_rad_inv (e.extend I x) ∈ (e.extend I).target :=
    fun x hx ↦ by
      by_cases hxw : e.extend I x ∈ closedBall z_p r_χ
      · exact hball_tgt ((hh_inv_maps_ball _).1 hxw)
      · rw [hh_inv_eq_id_out _ hxw]
        exact (e.extend I).map_source (by rwa [e.extend_source])
  have hχ_left : ∀ x : M, χ_inv (χ x) = x := fun x ↦ by
    by_cases hxK : x ∈ K_χ
    · have hxs : x ∈ e.source := hK_χ_sub hxK
      have h_tgt := hχ_in_tgt x hxs
      have h_symm_src : (e.extend I).symm (h_rad (e.extend I x)) ∈ e.source := by
        rw [← e.extend_source (I := I)]; exact (e.extend I).map_target h_tgt
      simp only [χ, χ_inv, hxs, h_symm_src, ↓reduceIte, (e.extend I).right_inv h_tgt]
      rw [show h_rad_inv (h_rad (e.extend I x)) = e.extend I x from h_equiv.symm_apply_apply _,
        (e.extend I).left_inv (by rwa [e.extend_source])]
    · rw [hχ_out x hxK, hχ_inv_out x hxK]
  have hχ_right : ∀ x : M, χ (χ_inv x) = x := fun x ↦ by
    by_cases hxK : x ∈ K_χ
    · have hxs : x ∈ e.source := hK_χ_sub hxK
      have h_tgt := hχ_inv_in_tgt x hxs
      have h_symm_src : (e.extend I).symm (h_rad_inv (e.extend I x)) ∈ e.source := by
        rw [← e.extend_source (I := I)]; exact (e.extend I).map_target h_tgt
      simp only [χ, χ_inv, hxs, h_symm_src, ↓reduceIte, (e.extend I).right_inv h_tgt]
      rw [show h_rad (h_rad_inv (e.extend I x)) = e.extend I x from h_equiv.apply_symm_apply _,
        (e.extend I).left_inv (by rwa [e.extend_source])]
    · rw [hχ_inv_out x hxK, hχ_out x hxK]
  have hχ_cd : ContMDiff I I ∞ χ := by
    intro x
    by_cases hxs : x ∈ e.source
    · have h_ext : ContMDiffAt I 𝓘(ℝ, E') ∞ (e.extend I) x :=
        ((e.contMDiffOn_extend (I := I) he) x hxs).contMDiffAt (e.open_source.mem_nhds hxs)
      have h_symm : ContMDiffAt 𝓘(ℝ, E') I ∞ (e.extend I).symm (h_rad (e.extend I x)) := by
        have h_mem : I '' e.target ∈ 𝓝 (h_rad (e.extend I x)) := by
          rw [← extend_target_eq_image_rc I e]
          exact (isOpen_extend_target_rc I e).mem_nhds (hχ_in_tgt x hxs)
        exact ((contMDiffOn_extend_symm he) (h_rad (e.extend I x))
          (by rw [← extend_target_eq_image_rc I e]; exact hχ_in_tgt x hxs)).contMDiffAt h_mem
      have h_comp := (h_symm.comp x (hh_cinf.contDiffAt.contMDiffAt.comp x h_ext))
      refine h_comp.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hxs] with y hy
      simp [χ, hy]
    · have hxK : x ∉ K_χ := fun h ↦ hxs (hK_χ_sub h)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_χ_comp.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hχ_out y hy
  have hχ_inv_cd : ContMDiff I I ∞ χ_inv := by
    intro x
    by_cases hxs : x ∈ e.source
    · have h_ext : ContMDiffAt I 𝓘(ℝ, E') ∞ (e.extend I) x :=
        ((e.contMDiffOn_extend (I := I) he) x hxs).contMDiffAt (e.open_source.mem_nhds hxs)
      have h_symm :
          ContMDiffAt 𝓘(ℝ, E') I ∞ (e.extend I).symm (h_rad_inv (e.extend I x)) := by
        have h_mem : I '' e.target ∈ 𝓝 (h_rad_inv (e.extend I x)) := by
          rw [← extend_target_eq_image_rc I e]
          exact (isOpen_extend_target_rc I e).mem_nhds (hχ_inv_in_tgt x hxs)
        exact ((contMDiffOn_extend_symm he) (h_rad_inv (e.extend I x))
          (by rw [← extend_target_eq_image_rc I e]; exact hχ_inv_in_tgt x hxs)).contMDiffAt h_mem
      have h_comp := (h_symm.comp x (hh_inv_cinf.contDiffAt.contMDiffAt.comp x h_ext))
      refine h_comp.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hxs] with y hy
      simp [χ_inv, hy]
    · have hxK : x ∉ K_χ := fun h ↦ hxs (hK_χ_sub h)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_χ_comp.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hχ_inv_out y hy
  have hχ_md : MDifferentiable I I χ := fun x ↦ (hχ_cd x).mdifferentiableAt (by simp)
  have hχ_inv_md : MDifferentiable I I χ_inv :=
    fun x ↦ (hχ_inv_cd x).mdifferentiableAt (by simp)
  let g' : (x : M) → TangentSpace I x := fun y ↦ mfderiv I I χ (χ_inv y) (g (χ_inv y))
  have hg'_related : ∀ x, mfderiv I I χ x (g x) = g' (χ x) := fun x ↦ by
    have h_dep : ∀ z, z = x → mfderiv I I χ z (g z) = mfderiv I I χ x (g x) := by
      rintro _ rfl; rfl
    exact (h_dep _ (hχ_left x)).symm
  have h_equiv_y : ∀ y : M, ∃ E_y : TangentSpace I (χ_inv y) ≃L[ℝ] TangentSpace I y,
      (E_y : TangentSpace I (χ_inv y) →L[ℝ] TangentSpace I y) = mfderiv I I χ (χ_inv y) ∧
      (E_y.symm : TangentSpace I y →L[ℝ] TangentSpace I (χ_inv y)) = mfderiv I I χ_inv y := by
    intro y
    have hcomp_1 := mfderiv_comp y (hχ_md (χ_inv y)) (hχ_inv_md y)
    have hev_1 : χ ∘ χ_inv = id := funext hχ_right
    have hid_1 : (mfderiv I I χ (χ_inv y)).comp (mfderiv I I χ_inv y) =
        ContinuousLinearMap.id ℝ (TangentSpace I y) := by
      rw [← hcomp_1, hev_1, mfderiv_id]
    have hcomp_2 := mfderiv_comp (χ_inv y) (hχ_right y ▸ hχ_inv_md y) (hχ_md (χ_inv y))
    have hev_2 : χ_inv ∘ χ = id := funext hχ_left
    have hid_2 : (mfderiv I I χ_inv y).comp (mfderiv I I χ (χ_inv y)) =
        ContinuousLinearMap.id ℝ (TangentSpace I (χ_inv y)) := by
      have h_eq : (mfderiv I I χ_inv (χ (χ_inv y))).comp (mfderiv I I χ (χ_inv y)) =
          ContinuousLinearMap.id ℝ (TangentSpace I (χ_inv y)) := by
        rw [← hcomp_2, hev_2, mfderiv_id]
      rwa [hχ_right y] at h_eq
    let L_equiv : TangentSpace I (χ_inv y) ≃ₗ[ℝ] TangentSpace I y :=
      { toFun := mfderiv I I χ (χ_inv y)
        map_add' := map_add _
        map_smul' := map_smul _
        invFun := mfderiv I I χ_inv y
        left_inv := fun v ↦
          congrArg
            (fun A : TangentSpace I (χ_inv y) →L[ℝ] TangentSpace I (χ_inv y) ↦ A v) hid_2
        right_inv := fun v ↦
          congrArg (fun A : TangentSpace I y →L[ℝ] TangentSpace I y ↦ A v) hid_1 }
    exact ⟨⟨L_equiv, (mfderiv I I χ (χ_inv y)).continuous,
      (mfderiv I I χ_inv y).continuous⟩, rfl, rfl⟩
  have hg'_eq_pb : g' = VectorField.mpullbackWithin I I χ_inv g univ := by
    ext1 y
    obtain ⟨E_y, hE_fwd, hE_symm⟩ := h_equiv_y y
    have h_inv_clm : (mfderivWithin I I χ_inv univ y).inverse =
        (E_y : TangentSpace I (χ_inv y) →L[ℝ] TangentSpace I y) := by
      rw [mfderivWithin_univ, ← hE_symm, ContinuousLinearMap.inverse_equiv]
      rfl
    change mfderiv I I χ (χ_inv y) (g (χ_inv y)) =
      (mfderivWithin I I χ_inv univ y).inverse (g (χ_inv y))
    rw [h_inv_clm]
    exact (congrArg (fun T : TangentSpace I (χ_inv y) →L[ℝ] TangentSpace I y ↦
      T (g (χ_inv y))) hE_fwd).symm
  have hg'_cd : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, g' x⟩ : TangentBundle I M)) := by
    intro y
    obtain ⟨E_y, _, hE_symm⟩ := h_equiv_y y
    have h_mfd_inv : (mfderivWithin I I χ_inv univ y).IsInvertible := by
      rw [mfderivWithin_univ]
      exact ⟨E_y.symm, hE_symm⟩
    have hpb := (ContMDiffWithinAt.mpullbackWithin_vectorField (m := ∞) (n := ∞)
      (t := univ) (s := univ) (V := g) (f := χ_inv) (hg (χ_inv y)).contMDiffWithinAt
      (hχ_inv_cd y).contMDiffWithinAt h_mfd_inv (mem_univ y) uniqueMDiffOn_univ le_rfl
      (fun _ _ ↦ mem_univ _)).contMDiffAt univ_mem
    simpa only [← hg'_eq_pb] using hpb
  have hg'_comp : TauCeti.IsCompleteVectorField g' :=
    hχ_md.isCompleteVectorField_of_surjective
      (fun y ↦ ⟨χ_inv y, hχ_right y⟩) hg'_related hgc
  have hg'_out : ∀ y ∉ K_χ, g' y = g y := fun y hy ↦ by
    have hev : χ =ᶠ[𝓝 y] id := by
      filter_upwards [hK_χ_comp.isClosed.isOpen_compl.mem_nhds hy] with x hx
      exact hχ_out x hx
    have h_inv_y : χ_inv y = y := hχ_inv_out y hy
    change mfderiv I I χ (χ_inv y) (g (χ_inv y)) = g y
    rw [h_inv_y, hev.mfderiv_eq, mfderiv_id]
    rfl
  have hg'_close_chart : IsC1CloseOnChart I e K_χ (δ / (2 * C_χ)) g g' :=
    isC1CloseOnChart_radialConj he r_χ hr_χ hball_tgt f hf g h_agree C_χ δ hC_χ_pos hδ
      M_V M_DV M_DDV M_G hM_V_nn hM_DV_nn hM_DDV_nn hM_G_nn hM_V_bd hM_DV_bd hM_DDV_bd
      hM_G_bd z_q (hv_lt.trans_le (min_le_left _ _)) hκ_lt
      (hv_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hv_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      h_equiv rfl hh_cinf hh_inv_cinf hh_inv_maps_ball χ χ_inv
      (fun x hx ↦ by simp only [χ, hx, ↓reduceIte]; rfl)
      (fun x hx ↦ by simp only [χ_inv, hx, ↓reduceIte]; rfl)
      hχ_in_tgt hχ_right hχ_md g' (fun _ ↦ rfl)
  have h_le_δ : C_χ * (δ / (2 * C_χ)) ≤ δ := by
    have hC_ne : C_χ ≠ 0 := hC_χ_pos.ne'
    field_simp
    linarith
  have hχq₀ : χ q₀ = p := by
    simp only [χ, hq₀, ↓reduceIte]
    dsimp only [h_rad, z_q, v]
    rw [radialPush_center, add_sub_cancel]
    exact (e.extend I).left_inv (by rwa [e.extend_source])
  refine ⟨g', hg'_cd, hg'_comp, (hC_χ_bound g g' hg1 (hg'_cd.of_le h1inf) hg'_out
    hg'_close_chart).mono h_le_δ, hg'_out, ?_, ?_⟩
  · intro t
    have h1 := hχ_md.apply_flowOf (hg'_cd.of_le h1inf) hg'_related
      (hgc.mem_flowDomain (t + P) q₀)
    have h2 := hχ_md.apply_flowOf (hg'_cd.of_le h1inf) hg'_related
      (hgc.mem_flowDomain t q₀)
    rw [TauCeti.flowOf_eq_globalFlow hg1 hgc,
      TauCeti.flowOf_eq_globalFlow (hg'_cd.of_le h1inf) hg'_comp, hχq₀] at h1 h2
    rw [← h1, ← h2, hP_per t]
  · have h1 := hχ_md.apply_flowOf (hg'_cd.of_le h1inf) hg'_related
      (hgc.mem_flowDomain P q₀)
    have h2 : TauCeti.globalFlow g hg1 hgc P q₀ = q₀ := by
      simpa using hP_per 0
    rw [TauCeti.flowOf_eq_globalFlow hg1 hgc,
      TauCeti.flowOf_eq_globalFlow (hg'_cd.of_le h1inf) hg'_comp, hχq₀, h2, hχq₀] at h1
    exact h1.symm

end RadialConjugacy

end Dynamics.ClosingLemma
