module

public import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryStraighten

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Regularity and Extensions of Reflected Boundary Metric Data

This module proves uniform positivity, ellipticity, symmetry, Lipschitz continuity, Lipschitz
tangential derivatives, and `C^{1,1}` Hestenes extensions for the reflected straightened volume
density `reflectedDensity` and inverse metric operator `reflectedMetricOp` constructed in
`BoundaryStraighten`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.Manifold

section ReflectedMetricData

variable {n : ℕ}

/-- Reflection regularity lemma on a half-space: if `h₁` is `C²` on `{0 ≤ z 0} ∩ ball 0 R₀` and
satisfies `T (h₁ z) = h₁ z` on `{z 0 = 0} ∩ ball 0 R₀` for a continuous linear operator `T`, then
the reflected map `hRef z = if 0 ≤ z 0 then h₁ z else T (h₁ (R_ref z))` is Lipschitz on `ball 0 r`
(`0 < r < R₀`) and has Lipschitz tangential partial derivatives `∂_k hRef` (`k ≠ 0`) on
`ball 0 r`. -/
theorem exists_reflected_regularity_halfSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R₀ r : ℝ} (hrR : r < R₀)
    {h₁ : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hh₁ : ContDiffOn ℝ 2 h₁ ({z | 0 ≤ z 0} ∩ ball 0 R₀))
    (T : F →L[ℝ] F)
    (hT_match : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀, z 0 = 0 → T (h₁ z) = h₁ z) :
    let hRef : EuclideanSpace ℝ (Fin (n + 1)) → F :=
      fun z ↦ if 0 ≤ z 0 then h₁ z else T (h₁ (reflectHalfSpaceCLM z))
    ∃ (L : ℝ) (dh : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F) (K : ℝ≥0),
      0 ≤ L ∧
      (∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
        ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
          ‖hRef z₁ - hRef z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
      (∀ k : Fin (n + 1), k ≠ 0 →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
          HasDerivAt (fun t : ℝ ↦ hRef (z + t • EuclideanSpace.single k 1)) (dh k z) 0) ∧
        LipschitzOnWith K (dh k) (ball 0 r)) := by
  intro hRef
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | 0 ≤ z 0} ∩ ball 0 R₀
  have hU_ud : UniqueDiffOn ℝ U := by
    have hH : UniqueDiffOn ℝ ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0}) := by
      rw [← range_euclideanHalfSpace (n + 1)]
      exact (𝓡∂ (n + 1)).uniqueDiffOn
    exact hH.inter isOpen_ball
  let Df : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] F) :=
    fun z ↦ fderivWithin ℝ h₁ U z
  have hh₁_d : ∀ z ∈ U, HasFDerivWithinAt h₁ (Df z) U z := fun z hz ↦
    (hh₁.differentiableOn (by norm_num) z hz).hasFDerivWithinAt
  have hDf_cd1 : ContDiffOn ℝ 1 Df U := by
    have h1 := hh₁
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hU_ud] at h1
    exact h1.2.2
  have hD2_cont : ContinuousOn (fderivWithin ℝ Df U) U := by
    have h1 := hDf_cd1
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hU_ud] at h1
    exact h1.2.2.continuousOn
  let Kset : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | 0 ≤ z 0} ∩ closedBall 0 r
  have hK_sub : Kset ⊆ U := inter_subset_inter_right _ (closedBall_subset_ball hrR)
  have hK_comp : IsCompact Kset :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r).inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  have hK_conv : Convex ℝ Kset := by
    refine Convex.inter ?_ (convex_closedBall 0 r)
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x + b • y) 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith [show 0 ≤ x 0 from hx, show 0 ≤ y 0 from hy]
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hDf_cd1.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hD2_cont.mono hK_sub)
  let B₁ : ℝ := max M₁ 0
  let B₂ : ℝ := max M₂ 0
  have hB₁0 : 0 ≤ B₁ := le_max_right _ _
  have hB₂0 : 0 ≤ B₂ := le_max_right _ _
  have hh₁_lip : ∀ x ∈ Kset, ∀ y ∈ Kset, ‖h₁ x - h₁ y‖ ≤ B₁ * ‖x - y‖ := fun x hx y hy ↦
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hh₁_d z (hK_sub hz)).mono hK_sub)
      (fun z hz ↦ (hM₁ z hz).trans (le_max_left _ _)) hK_conv hy hx
  have hDf_lip : ∀ x ∈ Kset, ∀ y ∈ Kset, ‖Df x - Df y‖ ≤ B₂ * ‖x - y‖ := fun x hx y hy ↦
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hDf_cd1.differentiableOn one_ne_zero z (hK_sub hz)).hasFDerivWithinAt).mono
        hK_sub)
      (fun z hz ↦ (hM₂ z hz).trans (le_max_left _ _)) hK_conv hy hx
  have hK_neg : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      z 0 ≤ 0 → reflectHalfSpaceCLM z ∈ Kset := fun z hz hz0 ↦
    ⟨by change 0 ≤ reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]; linarith,
     by rw [mem_closedBall_zero_iff, norm_reflectHalfSpaceCLM]; exact (mem_ball_zero_iff.mp hz).le⟩
  have hRef_neg : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      z 0 ≤ 0 → hRef z = T (h₁ (reflectHalfSpaceCLM z)) := fun z hz hz0 ↦ by
    rcases lt_or_eq_of_le hz0 with hlt | heq
    · exact ite_eq_right hlt.not_ge
    · rw [show hRef z = h₁ z from ite_eq_left heq.symm.le, reflectHalfSpaceCLM_of_zero heq]
      exact (hT_match z (ball_subset_ball hrR.le hz) heq).symm
  let L : ℝ := max B₁ (‖T‖ * B₁)
  let L₂ : ℝ := max B₂ (‖T‖ * B₂)
  have hL0 : 0 ≤ L := hB₁0.trans (le_max_left _ _)
  have hL₂0 : 0 ≤ L₂ := hB₂0.trans (le_max_left _ _)
  have hRef_lip : ∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, ‖hRef z₁ - hRef z₂‖ ≤ L * ‖z₁ - z₂‖ := by
    refine norm_sub_le_of_piecewise_halfSpace (fun x hx hx0 y hy hy0 ↦ ?_)
      (fun x hx hx0 y hy hy0 ↦ ?_)
    · rw [show hRef x = h₁ x from ite_eq_left hx0, show hRef y = h₁ y from ite_eq_left hy0]
      exact (hh₁_lip x ⟨hx0, ball_subset_closedBall hx⟩ y ⟨hy0, ball_subset_closedBall hy⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [hRef_neg x hx hx0, hRef_neg y hy hy0, ← map_sub]
      calc ‖T (h₁ (reflectHalfSpaceCLM x) - h₁ (reflectHalfSpaceCLM y))‖
          ≤ ‖T‖ * ‖h₁ (reflectHalfSpaceCLM x) - h₁ (reflectHalfSpaceCLM y)‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (B₁ * ‖reflectHalfSpaceCLM x - reflectHalfSpaceCLM y‖) :=
            mul_le_mul_of_nonneg_left (hh₁_lip _ (hK_neg x hx hx0) _ (hK_neg y hy hy0))
              (norm_nonneg T)
        _ = (‖T‖ * B₁) * ‖x - y‖ := by
            rw [← map_sub, norm_reflectHalfSpaceCLM]; ring
        _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  let dh : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F := fun k z ↦
    if 0 ≤ z 0 then Df z (EuclideanSpace.single k 1)
    else T (Df (reflectHalfSpaceCLM z) (EuclideanSpace.single k 1))
  refine ⟨L, dh, L₂.toNNReal, hL0, hRef_lip, fun k hk ↦ ?_⟩
  let ek : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 := by simp [ek]
  have hek0 : ek 0 = 0 := by simp [ek, hk.symm]
  have hRek : reflectHalfSpaceCLM ek = ek := reflectHalfSpaceCLM_of_zero hek0
  have hline_deriv : ∀ z ∈ U, HasDerivAt (fun t : ℝ ↦ h₁ (z + t • ek)) (Df z ek) 0 := fun z hz ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ z + t • ek
    have hγd : HasDerivAt γ ek 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add z
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_mem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), γ t ∈ U := by
      have hopen : γ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀ ∈ 𝓝 (0 : ℝ) :=
        (hγd.continuousAt).preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hγ0]; exact hz.2))
      have hz0 : 0 ≤ z 0 := hz.1
      exact Filter.mem_of_superset hopen fun t ht ↦
        ⟨by change 0 ≤ (z + t • ek) 0; simp [hek0, hz0], ht⟩
    have h1 : HasFDerivWithinAt h₁ (Df z) U (γ 0) := by rw [hγ0]; exact hh₁_d z hz
    have hcomp := h1.comp_hasDerivWithinAt (0 : ℝ) hγd.hasDerivWithinAt
      (s := {t : ℝ | γ t ∈ U}) (fun _ ht ↦ ht)
    exact hcomp.hasDerivAt hγ_mem
  have hT_deriv : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      z 0 = 0 → T (Df z ek) = Df z ek := fun z hz hz0 ↦ by
    have hzU : z ∈ U := ⟨hz0.symm.le, ball_subset_ball hrR.le hz⟩
    have hR := hline_deriv z hzU
    have hL := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hR
    have hev : (fun t : ℝ ↦ T (h₁ (z + t • ek))) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ h₁ (z + t • ek) := by
      have hopen : (fun t : ℝ ↦ z + t • ek) ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀ ∈
          𝓝 (0 : ℝ) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by simpa using ball_subset_ball hrR.le hz))
      exact Filter.mem_of_superset hopen fun t ht ↦
        hT_match (z + t • ek) ht (by simp [hz0, hek0])
    exact (hL.congr_of_eventuallyEq hev.symm).unique hR
  have hdh_neg : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      z 0 ≤ 0 → dh k z = T (Df (reflectHalfSpaceCLM z) ek) := fun z hz hz0 ↦ by
    rcases lt_or_eq_of_le hz0 with hlt | heq
    · exact ite_eq_right hlt.not_ge
    · rw [show dh k z = Df z ek from ite_eq_left heq.symm.le, reflectHalfSpaceCLM_of_zero heq]
      exact (hT_deriv z hz heq).symm
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · by_cases hz0 : 0 ≤ z 0
    · rw [show dh k z = Df z ek from ite_eq_left hz0]
      have hzU : z ∈ U := ⟨hz0, ball_subset_ball hrR.le hz⟩
      refine (hline_deriv z hzU).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      exact ite_eq_left (by change 0 ≤ (z + t • ek) 0; simp [hek0, hz0])
    · push Not at hz0
      rw [show dh k z = T (Df (reflectHalfSpaceCLM z) ek) from ite_eq_right hz0.not_ge]
      have hRzU : reflectHalfSpaceCLM z ∈ U := hK_sub (hK_neg z hz hz0.le)
      have hcomp := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline_deriv (reflectHalfSpaceCLM z) hRzU)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      have ht0 : ¬0 ≤ (z + t • ek) 0 := by simp [hek0, hz0]
      change hRef (z + t • ek) = T (h₁ (reflectHalfSpaceCLM z + t • ek))
      rw [show hRef (z + t • ek) = T (h₁ (reflectHalfSpaceCLM (z + t • ek))) from ite_eq_right ht0,
        map_add, map_smul, hRek]
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal L₂ hL₂0, dist_eq_norm, dist_eq_norm]
    revert x hx y hy
    refine norm_sub_le_of_piecewise_halfSpace (fun x hx hx0 y hy hy0 ↦ ?_)
      (fun x hx hx0 y hy hy0 ↦ ?_)
    · rw [show dh k x = Df x ek from ite_eq_left hx0, show dh k y = Df y ek from ite_eq_left hy0]
      calc ‖Df x ek - Df y ek‖ = ‖(Df x - Df y) ek‖ := rfl
        _ ≤ ‖Df x - Df y‖ * ‖ek‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ B₂ * ‖x - y‖ := by
            rw [hek_norm, mul_one]
            exact hDf_lip x ⟨hx0, ball_subset_closedBall hx⟩ y ⟨hy0, ball_subset_closedBall hy⟩
        _ ≤ L₂ * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [hdh_neg x hx hx0, hdh_neg y hy hy0, ← map_sub]
      calc ‖T (Df (reflectHalfSpaceCLM x) ek - Df (reflectHalfSpaceCLM y) ek)‖
          ≤ ‖T‖ * ‖(Df (reflectHalfSpaceCLM x) - Df (reflectHalfSpaceCLM y)) ek‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (‖Df (reflectHalfSpaceCLM x) - Df (reflectHalfSpaceCLM y)‖ * ‖ek‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg T)
        _ ≤ ‖T‖ * (B₂ * ‖reflectHalfSpaceCLM x - reflectHalfSpaceCLM y‖) := by
            rw [hek_norm, mul_one]
            exact mul_le_mul_of_nonneg_left
              (hDf_lip _ (hK_neg x hx hx0) _ (hK_neg y hy hy0)) (norm_nonneg T)
        _ = (‖T‖ * B₂) * ‖x - y‖ := by rw [← map_sub, norm_reflectHalfSpaceCLM]; ring
        _ ≤ L₂ * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem contDiff_clm_det (n : ℕ) :
    ContDiff ℝ ∞ (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) ↦
      LinearMap.det L.toLinearMap) := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have heq : (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) ↦
      LinearMap.det L.toLinearMap) =
      fun L ↦ ∑ σ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (n + 1), L (b i) (σ i) := by
    ext L
    rw [← LinearMap.det_toMatrix b L.toLinearMap, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply]
    exact EuclideanSpace.basisFun_repr (Fin (n + 1)) ℝ (L (b i)) (σ i)
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  let ev : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (σ i)).comp (ContinuousLinearMap.apply ℝ _ (b i))
  exact ev.contDiff

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem_BoundaryMetric :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

private theorem contDiffOn_straightened_data (p₀ : M)
    {H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    {R : ℝ}
    (hH_src : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) ⊆ H.source)
    (hH_tgt : H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) ⊆
        (extChartAt (𝓡∂ (n + 1)) p₀).target)
    (hH_cd : ContDiffOn ℝ 3 H (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)))
    (hHsymm_cd : ContDiffOn ℝ 3 H.symm (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)))
    (hdet : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      LinearMap.det (fderiv ℝ H z).toLinearMap ≠ 0) :
    ContDiffOn ℝ 2 (straightenedDensity (n := n) (M := M) p₀ H)
        ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩ ball 0 (2 * R)) ∧
      ContDiffOn ℝ 2 (straightenedMetricOp (n := n) (M := M) p₀ H)
        ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩ ball 0 (2 * R)) := by
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | 0 ≤ z 0} ∩ ball 0 (2 * R)
  have hH_maps : MapsTo H U (extChartAt (𝓡∂ (n + 1)) p₀).target := fun z hz ↦
    hH_tgt ⟨z, ⟨hz.1, ball_subset_closedBall hz.2⟩, rfl⟩
  have hH_open_img : IsOpen (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) :=
    H.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hH_src)
  have hDH_cd2 : ContDiffOn ℝ 2 (fderiv ℝ H) (ball 0 (2 * R)) := by
    have h1 := hH_cd
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at h1
    exact h1.2.2
  have hDΨ_cd2 : ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ H.symm (H z)) (ball 0 (2 * R)) := by
    have h1 := hHsymm_cd
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hH_open_img] at h1
    exact h1.2.2.comp (hH_cd.of_le (by norm_num)) (mapsTo_image H _)
  have hdet_cd2 : ContDiffOn ℝ 2
      (fun z ↦ LinearMap.det (fderiv ℝ H z).toLinearMap) (ball 0 (2 * R)) :=
    ((contDiff_clm_det n).of_le (by simp)).comp_contDiffOn hDH_cd2
  have habs_det_cd2 : ContDiffOn ℝ 2
      (fun z ↦ |LinearMap.det (fderiv ℝ H z).toLinearMap|) (ball 0 (2 * R)) := fun z hz ↦ by
    have hat : ContDiffAt ℝ 2 (fun w ↦ LinearMap.det (fderiv ℝ H w).toLinearMap) z :=
      hdet_cd2.contDiffAt (isOpen_ball.mem_nhds hz)
    have hne : LinearMap.det (fderiv ℝ H z).toLinearMap ≠ 0 := hdet z (ball_subset_closedBall hz)
    rcases hne.lt_or_gt with hlt | hgt
    · have hev : (fun w ↦ |LinearMap.det (fderiv ℝ H w).toLinearMap|) =ᶠ[𝓝 z]
          fun w ↦ -LinearMap.det (fderiv ℝ H w).toLinearMap :=
        Filter.mem_of_superset (hat.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
          fun w hw ↦ abs_of_neg hw
      exact (hat.neg.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : (fun w ↦ |LinearMap.det (fderiv ℝ H w).toLinearMap|) =ᶠ[𝓝 z]
          fun w ↦ LinearMap.det (fderiv ℝ H w).toLinearMap :=
        Filter.mem_of_superset (hat.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
          fun w hw ↦ abs_of_pos hw
      exact (hat.congr_of_eventuallyEq hev).contDiffWithinAt
  have hρ_cd2 : ContDiffOn ℝ 2 (straightenedDensity (n := n) (M := M) p₀ H) U := by
    have h1 : ContDiffOn ℝ 2 ((fun y ↦ chartVolumeDensity (I := 𝓡∂ (n + 1)) p₀
        ((extChartAt (𝓡∂ (n + 1)) p₀).symm y)) ∘ H) U :=
      ((contDiffOn_chartVolumeDensity_comp_symm (n := n) (M := M) p₀).of_le
        (by simp)).comp ((hH_cd.of_le (by norm_num)).mono inter_subset_right) hH_maps
    have hEq : EqOn (straightenedDensity (n := n) (M := M) p₀ H)
        (fun z ↦ chartVolumeDensity (I := 𝓡∂ (n + 1)) p₀
          ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H z)) *
          |LinearMap.det (fderiv ℝ H z).toLinearMap|) U :=
      fun z _ ↦ straightenedDensity_apply p₀ H z
    exact (h1.mul (habs_det_cd2.mono inter_subset_right)).congr hEq
  have hG_cd2 : ContDiffOn ℝ 2 (straightenedMetricOp (n := n) (M := M) p₀ H) U := by
    have hG0 : ContDiffOn ℝ 2 ((chartMetricOp (n := n) (M := M) p₀) ∘ H) U :=
      ((contDiffOn_chartMetricOp (n := n) (M := M) p₀).of_le (by simp)).comp
        ((hH_cd.of_le (by norm_num)).mono inter_subset_right) hH_maps
    let adjCLM : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
      LinearMap.mkContinuous
        { toFun := fun A ↦ A.adjoint
          map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
          map_smul' := fun c A ↦ by simp }
        1 fun A ↦ by simp
    have hadj_cd2 : ContDiffOn ℝ 2 (fun z ↦ (fderiv ℝ H.symm (H z)).adjoint) (ball 0 (2 * R)) :=
      (adjCLM.contDiff (n := (2 : WithTop ℕ∞))).comp_contDiffOn hDΨ_cd2
    have hEq : EqOn (straightenedMetricOp (n := n) (M := M) p₀ H)
        (fun z ↦ (fderiv ℝ H.symm (H z)).comp
          ((chartMetricOp (n := n) (M := M) p₀ (H z)).comp (fderiv ℝ H.symm (H z)).adjoint)) U :=
      fun z _ ↦ ContinuousLinearMap.ext fun ξ ↦ straightenedMetricOp_apply p₀ H z ξ
    exact ((hDΨ_cd2.mono inter_subset_right).clm_comp
      (hG0.clm_comp (hadj_cd2.mono inter_subset_right))).congr hEq
  exact ⟨hρ_cd2, hG_cd2⟩

/-- **Complete reflected boundary metric package**: for a boundary straightening diffeomorphism
`(H, R)` at `p₀ ∈ ∂M`, the reflected density `ρRef` and reflected inverse metric operator `GRef`
satisfy uniform positivity, ellipticity, symmetry, Lipschitz continuity, and Lipschitz tangential
derivatives on `ball 0 R`, and admit `C^{1,1}` Hestenes extensions `ρExt, GExt` on `ball 0 (R / 2)`
matching `ρRef, GRef` on `{0 ≤ z 0} ∩ ball 0 (R / 2)`. -/
theorem exists_reflected_straightened_data (p₀ : M)
    {H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    {R : ℝ} (hR : 0 < R)
    (hH_src : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) ⊆ H.source)
    (hH_tgt : H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) ⊆
        (extChartAt (𝓡∂ (n + 1)) p₀).target)
    (hH_cd : ContDiffOn ℝ 3 H (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)))
    (hHsymm_cd : ContDiffOn ℝ 3 H.symm (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)))
    (hdet : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      LinearMap.det (fderiv ℝ H z).toLinearMap ≠ 0)
    (hcomp_l : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      (fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hadj : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      (fderiv ℝ H.symm (H z)).adjoint (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1)
    (heig : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R), z 0 = 0 →
      fderiv ℝ H.symm (H z) (chartMetricOp (n := n) (M := M) p₀ (H z) (EuclideanSpace.single 0 1)) =
        ⟪chartMetricOp (n := n) (M := M) p₀ (H z) (EuclideanSpace.single 0 1),
          EuclideanSpace.single 0 1⟫_ℝ • EuclideanSpace.single 0 1) :
    let ρRef := reflectedDensity (n := n) (M := M) p₀ H
    let GRef := reflectedMetricOp (n := n) (M := M) p₀ H
    ∃ (m_ρ M_ρ L_ρ m_G M_G L_G : ℝ)
      (dρ : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (dG : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
      (ρExt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (GExt : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
      (K_dρ K_dG K_ρExt K_GExt : ℝ≥0),
      0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 ≤ L_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧ 0 ≤ L_G ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, m_ρ ≤ ρRef z ∧ ρRef z ≤ M_ρ) ∧
      (∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
        ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          |ρRef z₁ - ρRef z₂| ≤ L_ρ * ‖z₁ - z₂‖) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, (GRef z).toLinearMap.IsSymmetric) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, ∀ ξ,
        m_G * ‖ξ‖ ^ 2 ≤ ⟪GRef z ξ, ξ⟫_ℝ ∧ ⟪GRef z ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) ∧
      (∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
        ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          ‖GRef z₁ - GRef z₂‖ ≤ L_G * ‖z₁ - z₂‖) ∧
      (∀ k : Fin (n + 1), k ≠ 0 →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          HasDerivAt (fun t : ℝ ↦ ρRef (z + t • EuclideanSpace.single k 1)) (dρ k z) 0) ∧
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          HasDerivAt (fun t : ℝ ↦ GRef (z + t • EuclideanSpace.single k 1)) (dG k z) 0) ∧
        LipschitzOnWith K_dρ (dρ k) (ball 0 R) ∧
        LipschitzOnWith K_dG (dG k) (ball 0 R)) ∧
      ContDiffOn ℝ 1 ρExt (ball 0 (R / 2)) ∧
      ContDiffOn ℝ 1 GExt (ball 0 (R / 2)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R / 2), ‖fderiv ℝ ρExt z‖ ≤ L_ρ) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R / 2), ‖fderiv ℝ GExt z‖ ≤ L_G) ∧
      LipschitzOnWith K_ρExt (fderiv ℝ ρExt) (ball 0 (R / 2)) ∧
      LipschitzOnWith K_GExt (fderiv ℝ GExt) (ball 0 (R / 2)) ∧
      EqOn ρExt ρRef (ball 0 (R / 2) ∩ {z | 0 ≤ z 0}) ∧
      EqOn GExt GRef (ball 0 (R / 2) ∩ {z | 0 ≤ z 0}) := by
  intro ρRef GRef
  obtain ⟨hρ₁_cd2, hG₁_cd2⟩ :=
    contDiffOn_straightened_data p₀ hH_src hH_tgt hH_cd hHsymm_cd hdet
  let K_pos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | 0 ≤ z 0} ∩ closedBall 0 R
  have hK_pos_comp : IsCompact K_pos :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ ball 0 (2 * R) :=
    closedBall_subset_ball (by linarith)
  have hHK_comp : IsCompact (H '' K_pos) :=
    hK_pos_comp.image_of_continuousOn
      (hH_cd.continuousOn.mono (inter_subset_right.trans hcb_sub))
  have hHK_sub : H '' K_pos ⊆ (extChartAt (𝓡∂ (n + 1)) p₀).target :=
    (image_mono (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith)))).trans
      hH_tgt
  obtain ⟨m_ρ0, M_ρ0, m_G0, M_G0, hmρ0, hMρ0, hmG0, hMG0, hρ0_b, hG0_b⟩ :=
    exists_uniformBounds_chartMetric (n := n) (M := M) p₀ hHK_comp hHK_sub
  have hDH_cont : ContinuousOn (fderiv ℝ H) (ball 0 (2 * R)) :=
    hH_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hH_open_img : IsOpen (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) :=
    H.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hH_src)
  have hDΨ_cont : ContinuousOn (fun z ↦ fderiv ℝ H.symm (H z)) (ball 0 (2 * R)) :=
    (hHsymm_cd.continuousOn_fderiv_of_isOpen hH_open_img (by norm_num)).comp hH_cd.continuousOn
      (mapsTo_image H _)
  have hJ_cont : ContinuousOn (fun z ↦ |LinearMap.det (fderiv ℝ H z).toLinearMap|)
      (closedBall 0 R) :=
    (ContinuousLinearMap.continuous_det.abs).comp_continuousOn (hDH_cont.mono hcb_sub)
  have hcb_ne : (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).Nonempty :=
    ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨z_min, hz_min, hJ_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).exists_isMinOn hcb_ne hJ_cont
  obtain ⟨z_max, hz_max, hJ_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).exists_isMaxOn hcb_ne hJ_cont
  let m_J : ℝ := |LinearMap.det (fderiv ℝ H z_min).toLinearMap|
  let M_J : ℝ := |LinearMap.det (fderiv ℝ H z_max).toLinearMap|
  have hmJ : 0 < m_J :=
    abs_pos.mpr (hdet z_min (closedBall_subset_closedBall (by linarith) hz_min))
  have hmMJ : m_J ≤ M_J := hJ_min hz_max
  obtain ⟨C_H0, hC_H0⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).exists_bound_of_continuousOn
      (hDH_cont.mono hcb_sub)
  obtain ⟨C_inv0, hC_inv0⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).exists_bound_of_continuousOn
      (hDΨ_cont.mono hcb_sub)
  let C_H : ℝ := max C_H0 1
  let C_inv : ℝ := max C_inv0 1
  have hCH_pos : 0 < C_H := by dsimp only [C_H]; positivity
  have hCinv_pos : 0 < C_inv := by dsimp only [C_inv]; positivity
  have hρ1_b : ∀ z ∈ K_pos, m_ρ0 * m_J ≤ straightenedDensity (n := n) (M := M) p₀ H z ∧
      straightenedDensity (n := n) (M := M) p₀ H z ≤ M_ρ0 * M_J := fun z hz ↦ by
    rw [straightenedDensity_apply]
    obtain ⟨h1, h2⟩ := hρ0_b (H z) ⟨z, hz, rfl⟩
    exact ⟨mul_le_mul h1 (hJ_min hz.2) hmJ.le (hmρ0.le.trans h1),
      mul_le_mul h2 (hJ_max hz.2) (abs_nonneg _) (hmρ0.le.trans hMρ0)⟩
  have hG1_b : ∀ z ∈ K_pos, ∀ ξ,
      (m_G0 / C_H ^ 2) * ‖ξ‖ ^ 2 ≤ ⟪straightenedMetricOp (n := n) (M := M) p₀ H z ξ, ξ⟫_ℝ ∧
      ⟪straightenedMetricOp (n := n) (M := M) p₀ H z ξ, ξ⟫_ℝ ≤ (M_G0 * C_inv ^ 2) * ‖ξ‖ ^ 2 := by
    intro z hz ξ
    let η := (fderiv ℝ H.symm (H z)).adjoint ξ
    have hinner : ⟪straightenedMetricOp (n := n) (M := M) p₀ H z ξ, ξ⟫_ℝ =
        ⟪chartMetricOp (n := n) (M := M) p₀ (H z) η, η⟫_ℝ := by
      rw [straightenedMetricOp_apply, ← ContinuousLinearMap.adjoint_inner_right]
    rw [hinner]
    obtain ⟨hl, hu⟩ := hG0_b (H z) ⟨z, hz, rfl⟩ η
    have hη_le : ‖η‖ ≤ C_inv * ‖ξ‖ := by
      calc ‖η‖ ≤ ‖(fderiv ℝ H.symm (H z)).adjoint‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ H.symm (H z)‖ * ‖ξ‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ C_inv * ‖ξ‖ := mul_le_mul_of_nonneg_right
            ((hC_inv0 z hz.2).trans (le_max_left _ _)) (norm_nonneg ξ)
    have hξ_le : ‖ξ‖ ≤ C_H * ‖η‖ := by
      have hid : (fderiv ℝ H z).adjoint η = ξ := by
        have hadj_c : ((fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z)).adjoint =
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
          rw [hcomp_l z (hcb_sub hz.2), ContinuousLinearMap.adjoint_id]
        have hev := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)) ↦ L ξ) hadj_c
        simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply] using hev
      rw [← hid]
      calc ‖(fderiv ℝ H z).adjoint η‖ ≤ ‖(fderiv ℝ H z).adjoint‖ * ‖η‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ H z‖ * ‖η‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ C_H * ‖η‖ := mul_le_mul_of_nonneg_right
            ((hC_H0 z hz.2).trans (le_max_left _ _)) (norm_nonneg η)
    have hsq_low : ‖ξ‖ ^ 2 / C_H ^ 2 ≤ ‖η‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hCH_pos)]
      have hsq : ‖ξ‖ ^ 2 ≤ (C_H * ‖η‖) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg ξ),
          abs_of_nonneg (mul_nonneg hCH_pos.le (norm_nonneg η))]; exact hξ_le)
      linarith [mul_pow C_H ‖η‖ 2]
    have hsq_up : ‖η‖ ^ 2 ≤ C_inv ^ 2 * ‖ξ‖ ^ 2 := by
      have hsq : ‖η‖ ^ 2 ≤ (C_inv * ‖ξ‖) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg η),
          abs_of_nonneg (mul_nonneg hCinv_pos.le (norm_nonneg ξ))]; exact hη_le)
      linarith [mul_pow C_inv ‖ξ‖ 2]
    constructor
    · calc (m_G0 / C_H ^ 2) * ‖ξ‖ ^ 2 = m_G0 * (‖ξ‖ ^ 2 / C_H ^ 2) := by ring
        _ ≤ m_G0 * ‖η‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_low hmG0.le
        _ ≤ ⟪chartMetricOp (n := n) (M := M) p₀ (H z) η, η⟫_ℝ := hl
    · calc ⟪chartMetricOp (n := n) (M := M) p₀ (H z) η, η⟫_ℝ ≤ M_G0 * ‖η‖ ^ 2 := hu
        _ ≤ M_G0 * (C_inv ^ 2 * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_up (hmG0.le.trans hMG0)
        _ = (M_G0 * C_inv ^ 2) * ‖ξ‖ ^ 2 := by ring
  let conjRef : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ reflectHalfSpaceCLM.comp (A.comp reflectHalfSpaceCLM)
        map_add' := fun A B ↦ by ext x; simp
        map_smul' := fun c A ↦ by ext x; simp }
      1 fun A ↦ by
        calc ‖reflectHalfSpaceCLM.comp (A.comp reflectHalfSpaceCLM)‖
            ≤ ‖reflectHalfSpaceCLM (n := n)‖ * ‖A.comp reflectHalfSpaceCLM‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖A‖ * 1) := by
              rw [norm_reflectHalfSpaceCLM_op]
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le A reflectHalfSpaceCLM).trans
                (by rw [norm_reflectHalfSpaceCLM_op])
          _ = 1 * ‖A‖ := by ring
  obtain ⟨L_ρ0, dρ, K_dρ, hLρ0, hρ_lip0, hρ_tang⟩ :=
    exists_reflected_regularity_halfSpace (by linarith : R < 2 * R) hρ₁_cd2
      (ContinuousLinearMap.id ℝ ℝ) (fun _ _ _ ↦ rfl)
  obtain ⟨L_G0, dG, K_dG, hLG0, hG_lip0, hG_tang⟩ :=
    exists_reflected_regularity_halfSpace (by linarith : R < 2 * R) hG₁_cd2 conjRef
      (fun z hz hz0 ↦ reflect_comp_straightenedMetricOp_eq p₀ H (hadj z hz) (heig z hz hz0))
  obtain ⟨ρExt, L_ρ1, K_ρExt, hLρ1, hρExt_cd, hρExt_db, hρExt_lip, hρExt_eq⟩ :=
    exists_contDiffOn_one_lip_fderiv_ext_halfSpace (half_pos hR) (by linarith) hρ₁_cd2
  obtain ⟨GExt, L_G1, K_GExt, hLG1, hGExt_cd, hGExt_db, hGExt_lip, hGExt_eq⟩ :=
    exists_contDiffOn_one_lip_fderiv_ext_halfSpace (half_pos hR) (by linarith) hG₁_cd2
  have hρRef_eq : ∀ z, ρRef z =
      if 0 ≤ z 0 then straightenedDensity (n := n) (M := M) p₀ H z
      else straightenedDensity (n := n) (M := M) p₀ H (reflectHalfSpaceCLM z) := fun z ↦ by
    dsimp only [ρRef]
    by_cases hz : 0 ≤ z 0
    · rw [reflectedDensity_of_nonneg p₀ H hz, ite_eq_left hz]
    · push Not at hz
      rw [reflectedDensity_of_neg p₀ H hz, ite_eq_right hz.not_ge]
  have hGRef_eq : ∀ z, GRef z =
      if 0 ≤ z 0 then straightenedMetricOp (n := n) (M := M) p₀ H z
      else conjRef (straightenedMetricOp (n := n) (M := M) p₀ H (reflectHalfSpaceCLM z)) :=
    fun z ↦ by
      dsimp only [GRef]
      by_cases hz : 0 ≤ z 0
      · rw [reflectedMetricOp_of_nonneg p₀ H hz, ite_eq_left hz]
      · push Not at hz
        rw [reflectedMetricOp_of_neg p₀ H hz, ite_eq_right hz.not_ge]
        rfl
  refine ⟨m_ρ0 * m_J, M_ρ0 * M_J, max L_ρ0 L_ρ1, m_G0 / C_H ^ 2, M_G0 * C_inv ^ 2,
    max L_G0 L_G1, dρ, dG, ρExt, GExt, K_dρ, K_dG, K_ρExt, K_GExt,
    mul_pos hmρ0 hmJ, mul_le_mul hMρ0 hmMJ hmJ.le (hmρ0.le.trans hMρ0),
    hLρ0.trans (le_max_left _ _), div_pos hmG0 (sq_pos_of_pos hCH_pos), ?_,
    hLG0.trans (le_max_left _ _), ?_, ?_,
    fun z _ ↦ reflectedMetricOp_isSymmetric p₀ H z, ?_, ?_, ?_,
    hρExt_cd, hGExt_cd,
    fun z hz ↦ (hρExt_db z hz).trans (le_max_right _ _),
    fun z hz ↦ (hGExt_db z hz).trans (le_max_right _ _),
    hρExt_lip, hGExt_lip,
    fun z hz ↦ (hρExt_eq hz).trans (reflectedDensity_of_nonneg p₀ H hz.2).symm,
    fun z hz ↦ (hGExt_eq hz).trans (reflectedMetricOp_of_nonneg p₀ H hz.2).symm⟩
  · have h1 : (1 : ℝ) ≤ C_H ^ 2 := one_le_pow₀ (le_max_right _ _)
    have h2 : (1 : ℝ) ≤ C_inv ^ 2 := one_le_pow₀ (le_max_right _ _)
    calc m_G0 / C_H ^ 2 ≤ m_G0 := div_le_self hmG0.le h1
      _ ≤ M_G0 := hMG0
      _ ≤ M_G0 * C_inv ^ 2 := le_mul_of_one_le_right (hmG0.le.trans hMG0) h2
  · intro z hz
    dsimp only [ρRef]
    rw [reflectedDensity_apply]
    have hfold : foldHalfSpace z ∈ K_pos :=
      ⟨by change 0 ≤ foldHalfSpace z 0; rw [foldHalfSpace_apply_zero]; exact abs_nonneg _, by
        rw [mem_closedBall_zero_iff, norm_foldHalfSpace]; exact (mem_ball_zero_iff.mp hz).le⟩
    exact hρ1_b _ hfold
  · intro z₁ hz₁ z₂ hz₂
    rw [hρRef_eq z₁, hρRef_eq z₂]
    exact (hρ_lip0 z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro z hz ξ
    dsimp only [GRef]
    by_cases hz0 : 0 ≤ z 0
    · rw [reflectedMetricOp_of_nonneg p₀ H hz0]
      exact hG1_b z ⟨hz0, ball_subset_closedBall hz⟩ ξ
    · push Not at hz0
      rw [reflectedMetricOp_of_neg p₀ H hz0]
      have hRz : reflectHalfSpaceCLM z ∈ K_pos :=
        ⟨by change 0 ≤ reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]; linarith,
         by rw [mem_closedBall_zero_iff, norm_reflectHalfSpaceCLM]
            exact (mem_ball_zero_iff.mp hz).le⟩
      have hinner : ⟪(reflectHalfSpaceCLM.comp
          ((straightenedMetricOp (n := n) (M := M) p₀ H (reflectHalfSpaceCLM z)).comp
            reflectHalfSpaceCLM)) ξ, ξ⟫_ℝ =
          ⟪straightenedMetricOp (n := n) (M := M) p₀ H (reflectHalfSpaceCLM z)
            (reflectHalfSpaceCLM ξ), reflectHalfSpaceCLM ξ⟫_ℝ := by
        simp only [ContinuousLinearMap.comp_apply]
        exact isSymmetric_reflectHalfSpaceCLM _ _
      rw [hinner, ← norm_reflectHalfSpaceCLM ξ]
      exact hG1_b _ hRz (reflectHalfSpaceCLM ξ)
  · intro z₁ hz₁ z₂ hz₂
    rw [hGRef_eq z₁, hGRef_eq z₂]
    exact (hG_lip0 z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro k hk
    obtain ⟨hdρ, hlip_ρ⟩ := hρ_tang k hk
    obtain ⟨hdG, hlip_G⟩ := hG_tang k hk
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, hlip_ρ, hlip_G⟩
    · exact (hdρ z hz).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hρRef_eq _)
    · exact (hdG z hz).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hGRef_eq _)

end ReflectedMetricData

end TauCeti.Manifold
