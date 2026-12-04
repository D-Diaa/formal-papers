module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelPotential
public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelSlobodeckij
public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelStarDomain
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelDirichlet
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Local Chart Step Estimates for Costabel $H^{1/2}$ Regularity

This module provides the two per-step estimates for smooth star-domain approximants `(D, w, W)`
inside a local Lipschitz boundary chart:
1. **`local_chart_step_hessian`**: combines the dome Markov bound and exterior $H^1 \to L^2$ trace
   estimate to bound the weighted Hessian integral of `w` on `D`.
2. **`local_chart_step_dirichlet`**: bounds the Dirichlet $L^2$ error
   $\int_D \|\nabla w - \nabla h_0\|^2$ in terms of the $L^2$ approximation error and $L^2$
   translation modulus.
-/

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

public section

/-- Weighted Hessian bound for a single smooth star-domain approximant `(D, w, W)` in a boundary
chart, combining the dome Markov inequality and exterior $H^1 \to L^2$ trace estimate. -/
lemma local_chart_step_hessian {Ω : Set Euclid3}
    {r₁ M R₀ C_dec rMax_c C_dome a h C_wh C_tr N sn δ : ℝ}
    (hr₁_pos : 0 < r₁) (hM : 0 < M) (hC_dec : 0 ≤ C_dec) (hCdome_pos : 0 < C_dome)
    (ha_pos : 0 < a) (hh_pos : 0 < h) (hsum_lt : h + rMax_c + a / 2 < r₁)
    (hCwh_pos : 0 < C_wh) (hCtr_pos : 0 < C_tr)
    (hN : 0 ≤ N) (hsn_pos : 0 < sn) (hsn_le : sn ≤ a / 4) (hδ_le : δ ≤ sn / (4 * (M + 1)))
    (C : BoundaryGraphChart 3)
    (hC_lip : ∀ x y, |C.profile x - C.profile y| ≤ M * ‖x - y‖)
    (hfrom_in_B : ∀ y : Euclid3, ‖y‖ < r₁ → C.fromCoord y ∈ ball (0 : Euclid3) (R₀ + 2))
    (hfrom_mem_Ω_iff : ∀ y ∈ boundaryCylinder 3 r₁ M,
      C.fromCoord y ∈ Ω ↔ C.profile (tangentialCoord y) < verticalCoord y)
    {r_k : Euclid3 → Euclid3} {φ_k : Euclid3 → ℝ}
    (hr_cd : ContDiff ℝ ∞ r_k) (hφ_cd : ContDiff ℝ ∞ φ_k)
    (hr_bd : eLpNorm r_k 2 (volume.restrict (ball (0 : Euclid3) (R₀ + 2))) ≤
      ENNReal.ofReal (C_dec * N))
    (hdr_bd : eLpNorm (fderiv ℝ r_k) 2 (volume.restrict (ball (0 : Euclid3) (R₀ + 2))) ≤
      ENNReal.ofReal (C_dec * N))
    (hgradφ_bd : eLpNorm (gradReal φ_k) 2 (volume.restrict (ball (0 : Euclid3) (R₀ + 2))) ≤
      ENNReal.ofReal (C_dec * N))
    (hext : ∀ x : Euclid3, Disjoint (closedBall x δ) Ω → gradReal φ_k x = -r_k x)
    (D : SmoothStarDomain) (hDmax : D.rMax = rMax_c)
    (hD_dome : ∫ Q in {Q : Euclid3 |
        C.profile (tangentialCoord (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + Q)) +
          sn / 2 ≤
        verticalCoord (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + Q)},
        ‖gradReal φ_k (C.fromCoord
          (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + Q - sn • unitVert3))‖ ^ 2
        ∂D.surfaceMeasure ≤
      C_dome * ∫ y in ball (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h) rMax_c,
        ‖gradReal φ_k (C.fromCoord (y - sn • unitVert3))‖ ^ 2)
    (htr_D : ∀ {u : Euclid3 → Euclid3}, ContDiff ℝ 1 u →
      ∫ Q, ‖u Q‖ ^ 2 ∂D.surfaceMeasure ≤
        C_tr * ((∫ q in D.openSet, ‖u q‖ ^ 2) + ∫ q in D.openSet, ‖fderiv ℝ u q‖ ^ 2))
    {w : Euclid3 → ℝ} {W : Euclid3 → Euclid3}
    (hw_harm : HarmonicOnNhd w D.openSet)
    (hw_cont : ContinuousOn w (closure D.openSet))
    (hw_fr : EqOn w (fun q ↦ φ_k (C.fromCoord
      (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + q - sn • unitVert3)))
      (frontier D.openSet))
    (hW_cont : ContinuousOn W (closure D.openSet))
    (hW_eq : EqOn (gradReal w) W D.openSet)
    (hwh_D : ∫⁻ q in D.openSet,
        ENNReal.ofReal (Metric.infDist q D.openSetᶜ * ‖fderiv ℝ (gradReal w) q‖ ^ 2) ≤
      ENNReal.ofReal C_wh * ∫⁻ Q, ENNReal.ofReal
        (‖W Q - ⟪W Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) ∂D.surfaceMeasure) :
    ∫⁻ q in D.openSet,
        ENNReal.ofReal (Metric.infDist q D.openSetᶜ * ‖fderiv ℝ (gradReal w) q‖ ^ 2) ≤
      ENNReal.ofReal (C_wh * (C_dome + 2 * C_tr) * C_dec ^ 2 * N ^ 2) := by
  set B : Set Euclid3 := ball (0 : Euclid3) (R₀ + 2)
  set p_c : Euclid3 := euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h
  set ψ := C.profile
  have hpc_norm : ‖p_c‖ = h := by
    have hsq : ‖p_c‖ ^ 2 = h ^ 2 := by
      rw [norm_sq_euclideanSplitJoin (by norm_num)]; simp
    nlinarith [norm_nonneg p_c, hh_pos]
  let Fn : Euclid3 → ℝ := fun y ↦ ‖gradReal φ_k (C.fromCoord (y - sn • unitVert3))‖ ^ 2
  have hFn_cont : Continuous Fn := by
    have hfc : Continuous C.fromCoord := by
      have h1 : C.fromCoord = fun z ↦ C.center + C.rotation.symm z :=
        funext fun z ↦ BoundaryGraphChart.fromCoord_apply C z
      rw [h1]
      exact continuous_const.add C.rotation.symm.continuous
    exact ((contDiff_gradReal hφ_cd).continuous.comp
      (hfc.comp (continuous_id.sub continuous_const))).norm.pow 2
  let gn : Euclid3 → ℝ := fun q ↦ φ_k (C.fromCoord (p_c + q - sn • unitVert3))
  have hgn_rigid : gn = fun q ↦
      φ_k ((C.center + C.rotation.symm (p_c - sn • unitVert3)) + C.rotation.symm q) := by
    ext q
    have harg : p_c + q - sn • unitVert3 = (p_c - sn • unitVert3) + q := by abel
    simp only [gn, BoundaryGraphChart.fromCoord_apply, harg, map_add, add_assoc]
  have hgn_cd : ContDiff ℝ ∞ gn := by
    rw [hgn_rigid]
    exact hφ_cd.comp (contDiff_const.add C.rotation.symm.toContinuousLinearEquiv.contDiff)
  have hgrad_gn : ∀ q, gradReal gn q =
      C.rotation (gradReal φ_k (C.fromCoord (p_c + q - sn • unitVert3))) := fun q ↦ by
    rw [hgn_rigid, gradReal_comp_rigid _ C.rotation (hφ_cd.differentiable (by simp) _)]
    congr 2
    have harg : p_c + q - sn • unitVert3 = (p_c - sn • unitVert3) + q := by abel
    simp only [BoundaryGraphChart.fromCoord_apply, harg, map_add, add_assoc]
  set Dome : Set Euclid3 :=
    {Q : Euclid3 | ψ (tangentialCoord (p_c + Q)) + sn / 2 ≤ verticalCoord (p_c + Q)}
  have hψ_cont : Continuous ψ := by
    refine Metric.continuous_iff.mpr fun x η hη ↦ ⟨η / (M + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hy
    calc |ψ y - ψ x| ≤ M * ‖y - x‖ := hC_lip y x
      _ ≤ (M + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * (η / (M + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = η := mul_div_cancel₀ _ (by positivity)
  have hDome_meas : MeasurableSet Dome := by
    have htc : Continuous (@tangentialCoord 3) :=
      LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        have hsub : tangentialCoord x - tangentialCoord y = tangentialCoord (x - y) := by
          ext i; simp
        simpa [dist_eq_norm, hsub] using norm_tangentialCoord_le (x - y))
    exact (isClosed_le ((hψ_cont.comp (htc.comp (continuous_const.add continuous_id))).add
      continuous_const) ((continuous_verticalCoord 3).comp
      (continuous_const.add continuous_id))).measurableSet
  have hbdry_in_B : ∀ y ∈ ball p_c rMax_c, C.fromCoord (y - sn • unitVert3) ∈ B := fun y hy ↦ by
    refine hfrom_in_B _ ?_
    rw [mem_ball, dist_eq_norm] at hy
    have hyn : ‖y‖ < h + rMax_c := by
      have h1 := norm_sub_norm_le y p_c
      linarith [hpc_norm]
    calc ‖y - sn • unitVert3‖ ≤ ‖y‖ + ‖sn • unitVert3‖ := norm_sub_le _ _
      _ = ‖y‖ + sn := by
          rw [norm_smul, Real.norm_of_nonneg hsn_pos.le, norm_unitVert3, mul_one]
      _ < r₁ := by linarith [hsn_le, hsum_lt]
  have hDome_bd : ∫ Q in Dome, Fn (p_c + Q) ∂D.surfaceMeasure ≤
      C_dome * (C_dec * N) ^ 2 := by
    obtain ⟨hgrad_int, hgrad_sq⟩ := integral_norm_sq_le_of_eLpNorm_le (mul_nonneg hC_dec hN)
      (contDiff_gradReal hφ_cd).continuous.aestronglyMeasurable hgradφ_bd
    have hvol_le : ∫ y in ball p_c rMax_c, Fn y ≤ (C_dec * N) ^ 2 := by
      let e : Euclid3 → Euclid3 :=
        fun y ↦ (C.center - C.rotation.symm (sn • unitVert3)) + C.rotation.symm y
      have he_eq : ∀ y, e y = C.fromCoord (y - sn • unitVert3) := fun y ↦ by
        simp [e, BoundaryGraphChart.fromCoord_apply, map_sub]; abel
      have he_mp : MeasurePreserving e volume volume := measurePreserving_rigid _ C.rotation
      have hsub : e '' ball p_c rMax_c ⊆ B := by
        rintro _ ⟨y, hy, rfl⟩; rw [he_eq]; exact hbdry_in_B y hy
      have hch : ∫ y in ball p_c rMax_c, Fn y =
          ∫ x in e '' ball p_c rMax_c, ‖gradReal φ_k x‖ ^ 2 := by
        have hemb : MeasurableEmbedding e :=
          (Homeomorph.addLeft _).measurableEmbedding.comp
            C.rotation.symm.toHomeomorph.measurableEmbedding
        have h1 := he_mp.setIntegral_image_emb hemb (fun x ↦ ‖gradReal φ_k x‖ ^ 2)
          (ball p_c rMax_c)
        simpa [Fn, he_eq] using h1.symm
      rw [hch]
      exact (setIntegral_mono_set hgrad_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        hsub.eventuallySubset).trans hgrad_sq
    exact hD_dome.trans (mul_le_mul_of_nonneg_left hvol_le hCdome_pos.le)
  let Rn : Euclid3 → Euclid3 := fun q ↦ r_k (C.fromCoord (p_c + q - sn • unitVert3))
  have hRn_rigid : Rn = fun q ↦
      r_k ((C.center + C.rotation.symm (p_c - sn • unitVert3)) + C.rotation.symm q) := by
    ext q
    have harg : p_c + q - sn • unitVert3 = (p_c - sn • unitVert3) + q := by abel
    simp only [Rn, BoundaryGraphChart.fromCoord_apply, harg, map_add, add_assoc]
  have hRn_cd : ContDiff ℝ 1 Rn := by
    rw [hRn_rigid]
    exact (hr_cd.of_le (by simp)).comp
      (contDiff_const.add C.rotation.symm.toContinuousLinearEquiv.contDiff)
  have hFn_eq_Rn : ∀ Q ∈ frontier D.openSet, Q ∉ Dome → Fn (p_c + Q) = ‖Rn Q‖ ^ 2 := by
    intro Q hQ_fr hQ_not
    have hQ_lt : verticalCoord (p_c + Q) < ψ (tangentialCoord (p_c + Q)) + sn / 2 :=
      not_le.mp hQ_not
    set w₀ : Euclid3 := p_c + Q - sn • unitVert3
    set x₀ : Euclid3 := C.fromCoord w₀
    have hdisj : Disjoint (closedBall x₀ δ) Ω := by
      rw [Set.disjoint_left]
      intro z hz hzΩ
      rw [mem_closedBall, dist_eq_norm] at hz
      set w_z : Euclid3 := C.toCoord z
      have hdw : ‖w_z - w₀‖ ≤ sn / (4 * (M + 1)) := by
        have h1 : w_z - w₀ = C.rotation (z - x₀) := by
          simp only [w_z, x₀, BoundaryGraphChart.toCoord_apply,
            BoundaryGraphChart.fromCoord_apply, map_sub]
          simp; abel
        rw [h1, C.rotation.norm_map]
        exact hz.trans hδ_le
      have hQ_le : ‖Q‖ ≤ rMax_c := hDmax ▸ D.norm_le_rMax_of_mem_frontier hQ_fr
      have hwz_norm : ‖w_z‖ < r₁ := by
        have hsn4 : sn / (4 * (M + 1)) ≤ a / 16 := by
          have h1 : sn / (4 * (M + 1)) ≤ (a / 4) / 4 :=
            div_le_div₀ (by positivity) hsn_le (by norm_num) (by linarith)
          linarith
        calc ‖w_z‖ ≤ ‖w_z - w₀‖ + ‖w₀‖ := by
              have := norm_add_le (w_z - w₀) w₀; rwa [sub_add_cancel] at this
          _ ≤ a / 16 + (‖p_c + Q‖ + ‖sn • unitVert3‖) := by
              linarith [norm_sub_le (p_c + Q) (sn • unitVert3)]
          _ ≤ a / 16 + (‖p_c‖ + ‖Q‖ + sn) := by
              rw [norm_smul, Real.norm_of_nonneg hsn_pos.le, norm_unitVert3, mul_one]
              linarith [norm_add_le p_c Q]
          _ < r₁ := by linarith [hpc_norm, hQ_le, hsn_le, hsum_lt, ha_pos]
      have hz_cyl : w_z ∈ boundaryCylinder 3 r₁ M := by
        have hzb : z ∈ ball C.center r₁ := by
          rw [mem_ball, dist_eq_norm]
          have h1 : ‖C.toCoord z‖ = ‖z - C.center‖ := by
            rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map]
          rwa [← h1]
        exact C.toCoord_mem_boundaryCylinder_of_mem_ball hr₁_pos hM.le hzb
      have hψ_w : ψ (tangentialCoord w_z) < verticalCoord w_z :=
        (hfrom_mem_Ω_iff w_z hz_cyl).mp (by rwa [C.fromCoord_toCoord])
      have ht_w0 : tangentialCoord w₀ = tangentialCoord (p_c + Q) := by
        dsimp only [w₀]; rw [sub_eq_add_neg, ← neg_smul, tangentialCoord_add_smul_unitVert3]
      have hv_w0 : verticalCoord w₀ = verticalCoord (p_c + Q) - sn := by
        dsimp only [w₀]
        rw [sub_eq_add_neg, ← neg_smul, verticalCoord_add_smul_unitVert3]; ring
      have hv_diff : verticalCoord w_z - verticalCoord w₀ ≤ ‖w_z - w₀‖ := by
        have h1 : verticalCoord w_z - verticalCoord w₀ = verticalCoord (w_z - w₀) := by
          simp [verticalCoord_apply_of_pos]
        rw [h1]
        exact (le_abs_self _).trans <| by
          simpa [verticalCoord_apply_of_pos, Real.norm_eq_abs] using
            PiLp.norm_apply_le (w_z - w₀) ⟨2, by omega⟩
      have hψ_diff : ψ (tangentialCoord w₀) - ψ (tangentialCoord w_z) ≤ M * ‖w_z - w₀‖ := by
        have h1 := (le_abs_self _).trans (hC_lip (tangentialCoord w₀) (tangentialCoord w_z))
        have h2 : ‖tangentialCoord w₀ - tangentialCoord w_z‖ ≤ ‖w_z - w₀‖ := by
          have hsub : tangentialCoord w₀ - tangentialCoord w_z =
              tangentialCoord (w₀ - w_z) := by ext i; simp
          rw [hsub, norm_sub_rev]; exact norm_tangentialCoord_le _
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hM.le)
      have hMdw : (M + 1) * ‖w_z - w₀‖ ≤ sn / 4 := by
        calc (M + 1) * ‖w_z - w₀‖
            ≤ (M + 1) * (sn / (4 * (M + 1))) :=
              mul_le_mul_of_nonneg_left hdw (by linarith)
          _ = sn / 4 := by field_simp [show M + 1 ≠ 0 by linarith]
      rw [ht_w0] at hψ_diff
      nlinarith [hsn_pos]
    have hmatch := hext x₀ hdisj
    dsimp only [Fn, Rn]
    rw [hmatch, norm_neg]
  have hCompl_bd : ∫ Q in Domeᶜ, Fn (p_c + Q) ∂D.surfaceMeasure ≤
      C_tr * (2 * (C_dec * N) ^ 2) := by
    have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
    have hRn_int : Integrable (fun Q ↦ ‖Rn Q‖ ^ 2) D.surfaceMeasure :=
      D.integrable_surfaceMeasure_of_continuousOn (hRn_cd.continuous.norm.pow 2).continuousOn
    have hle1 : ∫ Q in Domeᶜ, Fn (p_c + Q) ∂D.surfaceMeasure ≤
        ∫ Q, ‖Rn Q‖ ^ 2 ∂D.surfaceMeasure := by
      calc ∫ Q in Domeᶜ, Fn (p_c + Q) ∂D.surfaceMeasure
          = ∫ Q in Domeᶜ, ‖Rn Q‖ ^ 2 ∂D.surfaceMeasure := by
            refine setIntegral_congr_ae hDome_meas.compl ?_
            filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with Q hQ hQnot
            exact hFn_eq_Rn Q hQ hQnot
        _ ≤ ∫ Q, ‖Rn Q‖ ^ 2 ∂D.surfaceMeasure :=
            setIntegral_le_integral hRn_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    let eD : Euclid3 → Euclid3 :=
      fun q ↦ (C.center + C.rotation.symm (p_c - sn • unitVert3)) + C.rotation.symm q
    have heD_eq : ∀ q, eD q = C.fromCoord (p_c + q - sn • unitVert3) := fun q ↦ by
      have harg : p_c + q - sn • unitVert3 = (p_c - sn • unitVert3) + q := by abel
      simp only [eD, BoundaryGraphChart.fromCoord_apply, harg, map_add, add_assoc]
    have heD_mp : MeasurePreserving eD volume volume := measurePreserving_rigid _ C.rotation
    have heD_emb : MeasurableEmbedding eD :=
      (Homeomorph.addLeft _).measurableEmbedding.comp
        C.rotation.symm.toHomeomorph.measurableEmbedding
    have heD_sub : eD '' D.openSet ⊆ B := by
      rintro _ ⟨q, hq, rfl⟩
      rw [heD_eq]
      have hqb : p_c + q ∈ ball p_c rMax_c := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hDmax ▸ (mem_ball_zero_iff.mp (D.openSet_subset_ball_rMax hq))
      exact hbdry_in_B _ hqb
    obtain ⟨hr_int, hr_sq⟩ := integral_norm_sq_le_of_eLpNorm_le (mul_nonneg hC_dec hN)
      hr_cd.continuous.aestronglyMeasurable hr_bd
    obtain ⟨hdr_int, hdr_sq⟩ := integral_norm_sq_le_of_eLpNorm_le (mul_nonneg hC_dec hN)
      (hr_cd.continuous_fderiv (by simp)).aestronglyMeasurable hdr_bd
    have hI_R : ∫ q in D.openSet, ‖Rn q‖ ^ 2 ≤ (C_dec * N) ^ 2 := by
      have hch := heD_mp.setIntegral_image_emb heD_emb (fun x ↦ ‖r_k x‖ ^ 2) D.openSet
      have hch' : ∫ q in D.openSet, ‖Rn q‖ ^ 2 = ∫ x in eD '' D.openSet, ‖r_k x‖ ^ 2 := by
        simpa [Rn, heD_eq] using hch.symm
      rw [hch']
      exact (setIntegral_mono_set hr_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        heD_sub.eventuallySubset).trans hr_sq
    have hI_dR : ∫ q in D.openSet, ‖fderiv ℝ Rn q‖ ^ 2 ≤ (C_dec * N) ^ 2 := by
      have hnorm_eq : ∀ q, ‖fderiv ℝ Rn q‖ = ‖fderiv ℝ r_k (eD q)‖ := fun q ↦ by
        have haff : HasFDerivAt eD
            C.rotation.symm.toContinuousLinearEquiv.toContinuousLinearMap q :=
          (C.rotation.symm.toContinuousLinearEquiv.hasFDerivAt (x := q)).const_add _
        have hcomp : HasFDerivAt Rn
            ((fderiv ℝ r_k (eD q)).comp
              C.rotation.symm.toContinuousLinearEquiv.toContinuousLinearMap) q := by
          have h1 := (hr_cd.differentiable (by simp) (eD q)).hasFDerivAt.comp q haff
          have hRn_eq : Rn = r_k ∘ eD := funext fun z ↦ by simp [Rn, heD_eq]
          rw [hRn_eq]; exact h1
        rw [hcomp.fderiv]
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
          simp only [ContinuousLinearMap.comp_apply,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
          calc ‖fderiv ℝ r_k (eD q) (C.rotation.symm v)‖
              ≤ ‖fderiv ℝ r_k (eD q)‖ * ‖C.rotation.symm v‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ r_k (eD q)‖ * ‖v‖ := by rw [C.rotation.symm.norm_map]
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
          have h1 := ContinuousLinearMap.le_opNorm
            ((fderiv ℝ r_k (eD q)).comp
              C.rotation.symm.toContinuousLinearEquiv.toContinuousLinearMap) (C.rotation v)
          simp only [ContinuousLinearMap.comp_apply,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
            C.rotation.norm_map, C.rotation.symm_apply_apply] at h1
          exact h1
      have hch := heD_mp.setIntegral_image_emb heD_emb
        (fun x ↦ ‖fderiv ℝ r_k x‖ ^ 2) D.openSet
      have hch' : ∫ q in D.openSet, ‖fderiv ℝ Rn q‖ ^ 2 =
          ∫ x in eD '' D.openSet, ‖fderiv ℝ r_k x‖ ^ 2 := by
        simpa [hnorm_eq] using hch.symm
      rw [hch']
      exact (setIntegral_mono_set hdr_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        heD_sub.eventuallySubset).trans hdr_sq
    calc ∫ Q in Domeᶜ, Fn (p_c + Q) ∂D.surfaceMeasure
        ≤ ∫ Q, ‖Rn Q‖ ^ 2 ∂D.surfaceMeasure := hle1
      _ ≤ C_tr * ((∫ q in D.openSet, ‖Rn q‖ ^ 2) + ∫ q in D.openSet, ‖fderiv ℝ Rn q‖ ^ 2) :=
          htr_D hRn_cd
      _ ≤ C_tr * (2 * (C_dec * N) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hCtr_pos.le
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  have hFn_int : Integrable (fun Q ↦ Fn (p_c + Q)) D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn
      (hFn_cont.comp (continuous_const.add continuous_id)).continuousOn
  have htan_le : ∀ Q ∈ frontier D.openSet,
      ‖W Q - ⟪W Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 ≤ Fn (p_c + Q) := fun Q hQ ↦ by
    have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
    have hν1 : ‖D.outwardNormal Q‖ = 1 := D.norm_outwardNormal hQ0
    have hw_diff : ∀ y ∈ D.openSet, DifferentiableAt ℝ w y := fun y hy ↦
      (hw_harm y hy).1.differentiableAt (by norm_num)
    rw [tangentialGrad_eq_of_eqOn_frontier D (hgn_cd.of_le (by simp)) hw_diff hw_cont hW_cont
      hw_fr hW_eq hQ]
    have hproj :
        ‖gradReal gn Q - ⟪gradReal gn Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 ≤
          ‖gradReal gn Q‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hν1, mul_one, sq_abs]
      nlinarith [sq_nonneg ⟪gradReal gn Q, D.outwardNormal Q⟫_ℝ]
    refine hproj.trans_eq ?_
    rw [hgrad_gn Q, C.rotation.norm_map]
  have hsurf_lint :
      ∫⁻ Q, ENNReal.ofReal
          (‖W Q - ⟪W Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) ∂D.surfaceMeasure ≤
        ENNReal.ofReal ((C_dome + 2 * C_tr) * (C_dec * N) ^ 2) := by
    calc ∫⁻ Q, ENNReal.ofReal
            (‖W Q - ⟪W Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) ∂D.surfaceMeasure
        ≤ ∫⁻ Q, ENNReal.ofReal (Fn (p_c + Q)) ∂D.surfaceMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with Q hQ
          exact ENNReal.ofReal_le_ofReal (htan_le Q hQ)
      _ = ENNReal.ofReal (∫ Q, Fn (p_c + Q) ∂D.surfaceMeasure) :=
          (ofReal_integral_eq_lintegral_ofReal hFn_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal ((C_dome + 2 * C_tr) * (C_dec * N) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsplit := integral_add_compl hDome_meas hFn_int
          linarith
  calc ∫⁻ q in D.openSet,
          ENNReal.ofReal (Metric.infDist q D.openSetᶜ * ‖fderiv ℝ (gradReal w) q‖ ^ 2)
      ≤ ENNReal.ofReal C_wh *
          ∫⁻ Q, ENNReal.ofReal
            (‖W Q - ⟪W Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) ∂D.surfaceMeasure :=
        hwh_D
    _ ≤ ENNReal.ofReal C_wh * ENNReal.ofReal ((C_dome + 2 * C_tr) * (C_dec * N) ^ 2) :=
        mul_le_mul_right hsurf_lint _
    _ = ENNReal.ofReal (C_wh * (C_dome + 2 * C_tr) * C_dec ^ 2 * N ^ 2) := by
        rw [← ENNReal.ofReal_mul hCwh_pos.le]
        congr 1; ring

/-- Dirichlet-energy $L^2$ error estimate for a single smooth star-domain approximant `(D, w, W)`
in a boundary chart. -/
lemma local_chart_step_dirichlet {Ω : Set Euclid3}
    {r₁ R₀ rMax_c a h sn ε : ℝ}
    (hr₁_le_1 : r₁ ≤ 1) (ha_lt : a < r₁ / 4) (hh_pos : 0 < h)
    (hsum_lt : h + rMax_c + a / 2 < r₁)
    (hsn_pos : 0 < sn) (hsn_le : sn ≤ a / 4) (hε_nn : 0 ≤ ε)
    (C : BoundaryGraphChart 3) (hcenter_le : ‖C.center‖ ≤ R₀)
    {h_harm : Euclid3 → ℝ} {gradφ_lim : Euclid3 → Euclid3} {φ_k : Euclid3 → ℝ}
    (hgradφ_lp : MemLp gradφ_lim 2 (volume.restrict (ball (0 : Euclid3) (R₀ + 2))))
    (hh_harm : HarmonicOnNhd h_harm Ω)
    (hgrad_ae : gradφ_lim =ᵐ[volume.restrict Ω] gradReal h_harm)
    (hφ_cd : ContDiff ℝ ∞ φ_k)
    (hφ_diff_lp : eLpNorm (gradReal φ_k - gradφ_lim) 2
      (volume.restrict (ball (0 : Euclid3) (R₀ + 2))) ≤ ENNReal.ofReal ε)
    (D : SmoothStarDomain) (hDmax : D.rMax = rMax_c)
    (hD_in_Ω : ∀ q ∈ closure D.openSet,
      C.fromCoord (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + q) ∈ Ω)
    {w : Euclid3 → ℝ} {W : Euclid3 → Euclid3}
    (hw_harm : HarmonicOnNhd w D.openSet)
    (hw_cont : ContinuousOn w (closure D.openSet))
    (hw_fr : EqOn w (fun q ↦ φ_k (C.fromCoord
      (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + q - sn • unitVert3)))
      (frontier D.openSet))
    (hW_cont : ContinuousOn W (closure D.openSet))
    (hW_eq : EqOn (gradReal w) W D.openSet) :
    let p_c : Euclid3 := euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h
    let h₀ : Euclid3 → ℝ := fun q ↦ h_harm (C.fromCoord (p_c + q))
    IntegrableOn (fun q ↦ ‖gradReal w q - gradReal h₀ q‖ ^ 2) D.openSet volume ∧
    ∫ q in D.openSet, ‖gradReal w q - gradReal h₀ q‖ ^ 2 ≤
      2 * ε ^ 2 +
        2 * ∫ x in ball (0 : Euclid3) (R₀ + 1),
          ‖gradφ_lim (x - C.rotation.symm (sn • unitVert3)) - gradφ_lim x‖ ^ 2 := by
  set B : Set Euclid3 := ball (0 : Euclid3) (R₀ + 2)
  set p_c : Euclid3 := euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h
  set vn : Euclid3 := C.rotation.symm (sn • unitVert3)
  let h₀ : Euclid3 → ℝ := fun q ↦ h_harm (C.fromCoord (p_c + q))
  have hpc_norm : ‖p_c‖ = h := by
    have hsq : ‖p_c‖ ^ 2 = h ^ 2 := by
      rw [norm_sq_euclideanSplitJoin (by norm_num)]; simp
    nlinarith [norm_nonneg p_c, hh_pos]
  have hvn_norm : ‖vn‖ = sn := by
    dsimp only [vn]
    rw [C.rotation.symm.norm_map, norm_smul, Real.norm_of_nonneg hsn_pos.le,
      norm_unitVert3, mul_one]
  have hh₀_eq : h₀ = fun q ↦ h_harm ((C.center + C.rotation.symm p_c) + C.rotation.symm q) := by
    ext q; simp [h₀, BoundaryGraphChart.fromCoord_apply, map_add, add_assoc]
  let gn : Euclid3 → ℝ := fun q ↦ φ_k (C.fromCoord (p_c + q - sn • unitVert3))
  have hgn_rigid : gn = fun q ↦
      φ_k ((C.center + C.rotation.symm (p_c - sn • unitVert3)) + C.rotation.symm q) := by
    ext q
    have harg : p_c + q - sn • unitVert3 = (p_c - sn • unitVert3) + q := by abel
    simp only [gn, BoundaryGraphChart.fromCoord_apply, harg, map_add, add_assoc]
  have hgn_cd : ContDiff ℝ ∞ gn := by
    rw [hgn_rigid]
    exact hφ_cd.comp (contDiff_const.add C.rotation.symm.toContinuousLinearEquiv.contDiff)
  have hgrad_gn : ∀ q, gradReal gn q =
      C.rotation (gradReal φ_k (C.fromCoord (p_c + q - sn • unitVert3))) := fun q ↦ by
    rw [hgn_rigid, gradReal_comp_rigid _ C.rotation (hφ_cd.differentiable (by simp) _)]
    congr 2
    have harg : p_c + q - sn • unitVert3 = (p_c - sn • unitVert3) + q := by abel
    simp only [BoundaryGraphChart.fromCoord_apply, harg, map_add, add_assoc]
  have hh₀_cl : ∀ q ∈ closure D.openSet, HarmonicAt h₀ q := fun q hq ↦ by
    rw [hh₀_eq, harmonicAt_comp_rigid]
    have harg : C.center + C.rotation.symm p_c + C.rotation.symm q = C.fromCoord (p_c + q) := by
      simp [BoundaryGraphChart.fromCoord_apply, map_add, add_assoc]
    rw [harg]
    exact hh_harm _ (hD_in_Ω q hq)
  have hdir := dirichlet_principle_smoothStarDomain D hgn_cd hw_harm hw_cont hW_cont hw_fr hW_eq
    hh₀_cl
  have hw_sq_int : IntegrableOn
      (fun q ↦ ‖gradReal w q - gradReal h₀ q‖ ^ 2) D.openSet volume := by
    have hU_open : IsOpen {q : Euclid3 | HarmonicAt h₀ q} := isOpen_setOfPred_harmonicAt h₀
    have hgh₀_cont : ContinuousOn (gradReal h₀) (closure D.openSet) :=
      (contDiffOn_gradReal (m := 0) (n := ∞) hU_open
        (fun q hq ↦ hq.analyticAt.contDiffAt.contDiffWithinAt) (by simp)).continuousOn.mono hh₀_cl
    have hsq_W : IntegrableOn (fun q ↦ ‖W q - gradReal h₀ q‖ ^ 2) D.openSet volume :=
      (((hW_cont.sub hgh₀_cont).norm.pow 2).integrableOn_compact
        D.isCompact_closure_openSet).mono_set subset_closure
    exact hsq_W.congr_fun (fun q hq ↦ by dsimp only; rw [← hW_eq hq]) D.isOpen_openSet.measurableSet
  refine ⟨hw_sq_int, ?_⟩
  let e0 : Euclid3 → Euclid3 := fun q ↦ (C.center + C.rotation.symm p_c) + C.rotation.symm q
  have he0_eq : ∀ q, e0 q = C.fromCoord (p_c + q) := fun q ↦ by
    simp [e0, BoundaryGraphChart.fromCoord_apply, map_add, add_assoc]
  have he0_mp : MeasurePreserving e0 volume volume := measurePreserving_rigid _ C.rotation
  have he0_emb : MeasurableEmbedding e0 :=
    (Homeomorph.addLeft _).measurableEmbedding.comp
      C.rotation.symm.toHomeomorph.measurableEmbedding
  have hU_sub_Ω : e0 '' D.openSet ⊆ Ω := by
    rintro _ ⟨q, hq, rfl⟩; rw [he0_eq]; exact hD_in_Ω q (subset_closure hq)
  have hU_sub_B1 : e0 '' D.openSet ⊆ ball (0 : Euclid3) (R₀ + 1) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [he0_eq, mem_ball_zero_iff, BoundaryGraphChart.fromCoord_apply]
    have hqn : ‖q‖ < rMax_c := hDmax ▸ mem_ball_zero_iff.mp (D.openSet_subset_ball_rMax hq)
    calc ‖C.center + C.rotation.symm (p_c + q)‖
        ≤ ‖C.center‖ + ‖C.rotation.symm (p_c + q)‖ := norm_add_le _ _
      _ = ‖C.center‖ + ‖p_c + q‖ := by rw [C.rotation.symm.norm_map]
      _ ≤ R₀ + (‖p_c‖ + ‖q‖) := by linarith [hcenter_le, norm_add_le p_c q]
      _ < R₀ + 1 := by linarith [hpc_norm, hsum_lt, hr₁_le_1, hsn_pos, hsn_le]
  have hgrad_diff_eq : ∀ q ∈ D.openSet,
      ‖gradReal gn q - gradReal h₀ q‖ ^ 2 =
        ‖gradReal φ_k (e0 q - vn) - gradReal h_harm (e0 q)‖ ^ 2 := fun q hq ↦ by
    have h1 : gradReal h₀ q = C.rotation (gradReal h_harm (e0 q)) := by
      rw [hh₀_eq]
      exact gradReal_comp_rigid _ C.rotation
        ((hh_harm (e0 q) (hU_sub_Ω ⟨q, hq, rfl⟩)).1.differentiableAt (by norm_num))
    have h2 : C.fromCoord (p_c + q - sn • unitVert3) = e0 q - vn := by
      simp [e0, vn, BoundaryGraphChart.fromCoord_apply, map_add, map_sub]; abel
    rw [hgrad_gn q, h1, h2, ← map_sub, C.rotation.norm_map]
  have hch : ∫ q in D.openSet, ‖gradReal gn q - gradReal h₀ q‖ ^ 2 =
      ∫ x in e0 '' D.openSet, ‖gradReal φ_k (x - vn) - gradReal h_harm x‖ ^ 2 := by
    rw [setIntegral_congr_fun D.isOpen_openSet.measurableSet hgrad_diff_eq]
    exact (he0_mp.setIntegral_image_emb he0_emb
      (fun x ↦ ‖gradReal φ_k (x - vn) - gradReal h_harm x‖ ^ 2) D.openSet).symm
  have hU_meas : MeasurableSet (e0 '' D.openSet) :=
    he0_emb.measurableSet_image.mpr D.isOpen_openSet.measurableSet
  have hae_U : gradφ_lim =ᵐ[volume.restrict (e0 '' D.openSet)] gradReal h_harm :=
    ae_restrict_of_ae_restrict_of_subset hU_sub_Ω hgrad_ae
  have hch2 : ∫ x in e0 '' D.openSet, ‖gradReal φ_k (x - vn) - gradReal h_harm x‖ ^ 2 =
      ∫ x in e0 '' D.openSet, ‖gradReal φ_k (x - vn) - gradφ_lim x‖ ^ 2 := by
    refine setIntegral_congr_ae hU_meas ?_
    filter_upwards [ae_imp_of_ae_restrict hae_U] with x hx hxU
    rw [hx hxU]
  obtain ⟨hdiff_int, hdiff_sq⟩ := integral_norm_sq_le_of_eLpNorm_le hε_nn
    (((contDiff_gradReal hφ_cd).continuous.aestronglyMeasurable).sub
      hgradφ_lp.aestronglyMeasurable) hφ_diff_lp
  have hsub_shift : (fun x ↦ x - vn) '' (e0 '' D.openSet) ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 := mem_ball_zero_iff.mp (hU_sub_B1 hx)
    rw [mem_ball_zero_iff]
    calc ‖x - vn‖ ≤ ‖x‖ + ‖vn‖ := norm_sub_le _ _
      _ < R₀ + 1 + sn := by linarith [hvn_norm]
      _ < R₀ + 2 := by linarith [hsn_le, ha_lt, hr₁_le_1]
  have hT1_int : IntegrableOn (fun x ↦ ‖gradReal φ_k (x - vn) - gradφ_lim (x - vn)‖ ^ 2)
      (e0 '' D.openSet) volume := by
    have h1 : IntegrableOn (fun z ↦ ‖gradReal φ_k z - gradφ_lim z‖ ^ 2)
        ((fun x ↦ x - vn) '' (e0 '' D.openSet)) volume :=
      IntegrableOn.mono_set hdiff_int hsub_shift
    exact ((measurePreserving_sub_right volume vn).integrableOn_image
      (Homeomorph.subRight vn).measurableEmbedding).mp h1
  have hT1_le : ∫ x in e0 '' D.openSet, ‖gradReal φ_k (x - vn) - gradφ_lim (x - vn)‖ ^ 2 ≤
      ε ^ 2 := by
    have h1 := (measurePreserving_sub_right volume vn).setIntegral_image_emb
      (Homeomorph.subRight vn).measurableEmbedding
      (fun z ↦ ‖gradReal φ_k z - gradφ_lim z‖ ^ 2) (e0 '' D.openSet)
    rw [← h1]
    exact (setIntegral_mono_set hdiff_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsub_shift.eventuallySubset).trans hdiff_sq
  have hB1_shift : (fun x ↦ x - vn) '' ball (0 : Euclid3) (R₀ + 1) ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖x - vn‖ ≤ ‖x‖ + ‖vn‖ := norm_sub_le _ _
      _ < R₀ + 1 + sn := by linarith [hvn_norm]
      _ < R₀ + 2 := by linarith [hsn_le, ha_lt, hr₁_le_1]
  have hT2_B1_int : IntegrableOn (fun x ↦ ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2)
      (ball (0 : Euclid3) (R₀ + 1)) volume := by
    have h1 : MemLp (fun x ↦ gradφ_lim (x - vn)) 2
        (volume.restrict (ball (0 : Euclid3) (R₀ + 1))) := by
      have hm : MemLp gradφ_lim 2
          (volume.restrict ((fun x ↦ x - vn) '' ball (0 : Euclid3) (R₀ + 1))) :=
        hgradφ_lp.mono_measure (Measure.restrict_mono hB1_shift le_rfl)
      have hmp : MeasurePreserving (fun x ↦ x - vn)
          (volume.restrict (ball (0 : Euclid3) (R₀ + 1)))
          (volume.restrict ((fun x ↦ x - vn) '' ball (0 : Euclid3) (R₀ + 1))) :=
        (measurePreserving_sub_right volume vn).restrict_image_emb
          (Homeomorph.subRight vn).measurableEmbedding _
      exact hm.comp_measurePreserving hmp
    have h2 : MemLp gradφ_lim 2 (volume.restrict (ball (0 : Euclid3) (R₀ + 1))) :=
      hgradφ_lp.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)
    exact (h1.sub h2).norm.integrable_sq
  have hT2_on : IntegrableOn (fun x ↦ ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2)
      (e0 '' D.openSet) volume := IntegrableOn.mono_set hT2_B1_int hU_sub_B1
  have hT2_le : ∫ x in e0 '' D.openSet, ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2 ≤
      ∫ x in ball (0 : Euclid3) (R₀ + 1), ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2 :=
    setIntegral_mono_set hT2_B1_int (ae_of_all _ fun _ ↦ sq_nonneg _) hU_sub_B1.eventuallySubset
  have hpt2 : ∀ x, ‖gradReal φ_k (x - vn) - gradφ_lim x‖ ^ 2 ≤
      2 * ‖gradReal φ_k (x - vn) - gradφ_lim (x - vn)‖ ^ 2 +
        2 * ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2 := fun x ↦ by
    have h1 : ‖gradReal φ_k (x - vn) - gradφ_lim x‖ ≤
        ‖gradReal φ_k (x - vn) - gradφ_lim (x - vn)‖ +
          ‖gradφ_lim (x - vn) - gradφ_lim x‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub
        (gradReal φ_k (x - vn)) (gradφ_lim (x - vn)) (gradφ_lim x)
    nlinarith [sq_nonneg (‖gradReal φ_k (x - vn) - gradφ_lim (x - vn)‖ -
      ‖gradφ_lim (x - vn) - gradφ_lim x‖),
      norm_nonneg (gradReal φ_k (x - vn) - gradφ_lim x)]
  have hlhs_int2 : IntegrableOn (fun x ↦ ‖gradReal φ_k (x - vn) - gradφ_lim x‖ ^ 2)
      (e0 '' D.openSet) volume := by
    have h1 := (hT1_int.const_mul 2).add (hT2_on.const_mul 2)
    have hmeas_g : AEStronglyMeasurable
        (fun x ↦ gradReal φ_k (x - vn) - gradφ_lim x)
        (volume.restrict (e0 '' D.openSet)) :=
      ((contDiff_gradReal hφ_cd).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable.sub
        (hgradφ_lp.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (hU_sub_B1.trans (ball_subset_ball (by linarith))) le_rfl))
    exact h1.mono' (hmeas_g.norm.pow 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt2 x)
  have hsum_int : IntegrableOn (fun x ↦
      2 * ‖gradReal φ_k (x - vn) - gradφ_lim (x - vn)‖ ^ 2 +
        2 * ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2) (e0 '' D.openSet) volume :=
    ((hT1_int.const_mul 2).add (hT2_on.const_mul 2)).congr (ae_of_all _ fun _ ↦ rfl)
  calc ∫ q in D.openSet, ‖gradReal w q - gradReal h₀ q‖ ^ 2
      ≤ ∫ q in D.openSet, ‖gradReal gn q - gradReal h₀ q‖ ^ 2 := hdir
    _ = ∫ x in e0 '' D.openSet, ‖gradReal φ_k (x - vn) - gradφ_lim x‖ ^ 2 := by
        rw [hch, hch2]
    _ ≤ ∫ x in e0 '' D.openSet,
          (2 * ‖gradReal φ_k (x - vn) - gradφ_lim (x - vn)‖ ^ 2 +
            2 * ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2) :=
        setIntegral_mono_on hlhs_int2 hsum_int hU_meas fun x _ ↦ hpt2 x
    _ = (2 * ∫ x in e0 '' D.openSet,
            ‖gradReal φ_k (x - vn) - gradφ_lim (x - vn)‖ ^ 2) +
          2 * ∫ x in e0 '' D.openSet, ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2 := by
        rw [integral_add (hT1_int.const_mul 2) (hT2_on.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * ε ^ 2 +
          2 * ∫ x in ball (0 : Euclid3) (R₀ + 1), ‖gradφ_lim (x - vn) - gradφ_lim x‖ ^ 2 := by
        linarith

end

end MeasureTheory

end
