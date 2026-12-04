/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.LandauDiffusion.KernelDivergence
public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Macroscopic Divergence Identities and Non-Divergence Landau Equivalence

Macroscopic regularity, divergence identities, and non-divergence equivalence for
`PDE.landauMatrix` and the canonical Newtonian force field `KineticTransport.newtonianField` on
`EuclideanSpace ℝ (Fin d)` ($d \ge 3$) in Lean under standard Lean axioms:

1. **Continuous integrable convolution regularity & macroscopic divergence**
   (`u ∈ C¹(ℝ^d) ∩ L¹(ℝ^d)`, without global `L^∞` hypotheses):
   * `PDE.integrable_mul_landauKernel_of_continuous` and
     `PDE.integrable_mul_newtonianForceKernel_of_continuous`: convolution integrability.
   * `PDE.hasFDerivAt_landauMatrix_apply`,
     `PDE.differentiableAt_landauMatrix_apply`,
     and `PDE.contDiff_one_landauMatrix_apply`: each entry `A_{ij}[u]` is `C¹(ℝ^d)`.
   * `PDE.integral_landauKernel_mul_fderiv_eq_neg_fderiv_mul`: integration by parts of
     `landauKernel` against compactly supported `C¹` functions.
   * `PDE.sum_fderiv_landauMatrix_eq_neg_newtonianField`,
     `PDE.landauDivMatrixVec`, and
     `PDE.landauDivMatrixVec_eq_neg_newtonianField`:
     `∑ i, ∂_{x_i} A_{ij}[u](x) = -E_{d,j}[u](x)`.
   * `PDE.hasFDerivAt_newtonianField`, `PDE.differentiableAt_newtonianField`,
     `PDE.contDiff_one_newtonianField`, `PDE.pointwiseDiv_newtonianField`,
     and `PDE.pointwiseDiv_neg_newtonianField`:
     `E_d[u] ∈ C¹(ℝ^d)`, `div(E_d[u])(x) = u(x)`, and `div(-E_d[u])(x) = -u(x)`.
2. **Non-divergence equivalence** (`u ∈ C²(ℝ^d) ∩ L¹(ℝ^d)`):
   * `PDE.pointwiseDiv_landau_flux_add_newtonianField_eq` and
     `PDE.pointwiseDiv_landau_flux_sub_eq`:
     `div(A[u] ∇u - u div A[u])(x) = ∑ i j, A_{ij}[u](x) ∂_i ∂_j u(x) + u(x)^2`.
3. **Non-vacuity witness**:
   * `PDE.landauDivergence_wholeSpaceGaussian_witness` on `wholeSpaceGaussian 1 1`.

## Main declarations

* `PDE.integrable_mul_landauKernel_of_continuous`,
  `PDE.integrable_mul_newtonianForceKernel_of_continuous`
* `PDE.hasFDerivAt_landauMatrix_apply`, `PDE.differentiableAt_landauMatrix_apply`,
  `PDE.contDiff_one_landauMatrix_apply`,
  `PDE.integral_landauKernel_mul_fderiv_eq_neg_fderiv_mul`,
  `PDE.sum_fderiv_landauMatrix_eq_neg_newtonianField`,
  `PDE.landauDivMatrixVec`, `PDE.landauDivMatrixVec_def`,
  `PDE.landauDivMatrixVec_apply`,
  `PDE.landauDivMatrixVec_eq_neg_newtonianField`
* `PDE.hasFDerivAt_newtonianField`, `PDE.differentiableAt_newtonianField`,
  `PDE.contDiff_one_newtonianField`, `PDE.pointwiseDiv_newtonianField`,
  `PDE.pointwiseDiv_neg_newtonianField`
* `PDE.pointwiseDiv_landau_flux_add_newtonianField_eq`,
  `PDE.pointwiseDiv_landau_flux_sub_eq`
* `PDE.landauDivergence_wholeSpaceGaussian_witness`
-/

@[expose] public section

noncomputable section

namespace PDE

open Filter KineticTransport MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Convolution Integrability and Bump-Split Differentiability -/

section ConvolutionRegularity

private lemma integrable_smul_kernel_of_norm_le_rpow {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {K : E d → F} {C s : ℝ}
    (hC : 0 ≤ C) (hs_gt : -(d : ℝ) < s) (hs_le : s ≤ 0) (hK_meas : Measurable K)
    (hK_bd : ∀ z, ‖K z‖ ≤ C * ‖z‖ ^ s) {u : E d → ℝ} (hu : Continuous u) (hu_int : Integrable u)
    (x : E d) :
    Integrable (fun y ↦ u y • K (x - y)) volume := by
  have hpm : AEStronglyMeasurable (fun y ↦ u y • K (x - y)) volume :=
    hu.aestronglyMeasurable.smul
      (hK_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hu.continuousOn
  have hrpow := TauCeti.integrableOn_norm_sub_rpow_ball (E := E d) (mu := volume)
    (by rw [finrank_euclideanSpace_fin]; exact hs_gt) x (R := 2)
  have h_in : IntegrableOn (fun y ↦ u y • K (x - y)) (closedBall x 1) volume := by
    refine ((hrpow.mono_set (closedBall_subset_ball one_lt_two)).const_mul
      (max M 0 * C)).mono' hpm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    have hyM : |u y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hyM.trans (le_max_left _ _)) (hK_bd (x - y)) (norm_nonneg _)
      (le_max_right _ _)).trans_eq (by ring)
  have h_out : IntegrableOn (fun y ↦ u y • K (x - y)) (closedBall x 1)ᶜ volume := by
    refine (hu_int.norm.const_mul C).integrableOn.mono' hpm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
    have hgt : 1 < ‖x - y‖ := by
      simpa [mem_compl_iff, mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
    have hrpow1 : ‖x - y‖ ^ s ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hgt.le hs_le
    rw [norm_smul, Real.norm_eq_abs]
    calc |u y| * ‖K (x - y)‖ ≤ |u y| * (C * ‖x - y‖ ^ s) :=
          mul_le_mul_of_nonneg_left (hK_bd (x - y)) (abs_nonneg _)
      _ ≤ |u y| * (C * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow1 hC) (abs_nonneg _)
      _ = C * ‖u y‖ := by rw [mul_one, mul_comm, Real.norm_eq_abs]
  rw [← integrableOn_univ, ← union_compl_self (closedBall x 1)]
  exact h_in.union h_out

/-- Every continuous integrable density `u` makes `y ↦ u y * landauKernel d (x - y) i j`
integrable in dimension `d ≥ 3` (no global `L^∞` bound needed). -/
theorem integrable_mul_landauKernel_of_continuous {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable (fun y ↦ u y * landauKernel d (x - y) i j) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact integrable_smul_kernel_of_norm_le_rpow (d := d) (C := landauConst d) (s := 2 - (d : ℝ))
    (landauConst_nonneg (by omega)) (by linarith) (by linarith)
    ((measurable_landauKernel d).eval_matrix)
    (fun z ↦ by simpa [Real.norm_eq_abs] using abs_landauKernel_apply_le (by omega) z i j)
    hu hu_int x

/-- Every continuous integrable density `u` makes
`y ↦ u y • KineticTransport.newtonianForceKernel d (x - y)` integrable in dimension `d ≥ 3`
(no global `L^∞` bound needed). -/
theorem integrable_mul_newtonianForceKernel_of_continuous {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ u y • newtonianForceKernel d (x - y)) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact integrable_smul_kernel_of_norm_le_rpow (d := d)
    (C := ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹) (s := 1 - (d : ℝ))
    (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg d) (TauCeti.volume_real_unitBall_pos d).le))
    (by linarith) (by linarith) (measurable_newtonianForceKernel d)
    (fun z ↦ (norm_newtonianForceKernel (by omega) z).le) hu hu_int x

private lemma newtonianField_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ u y • newtonianForceKernel d (x - y))) (i : Fin d) :
    newtonianField d u x i = ∫ y, u y * newtonianForceKernel d (x - y) i := by
  rw [newtonianField_def]
  change EuclideanSpace.proj i (∫ y, u y • newtonianForceKernel d (x - y)) = _
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp)

private lemma contDiff_one_sub_bump_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (χ : ContDiffBump (0 : E d)) {K : E d → F}
    (hK : ∀ z ≠ 0, ContDiffAt ℝ ∞ K z) :
    ContDiff ℝ ∞ (fun z : E d ↦ (1 - χ z) • K z) := by
  rw [contDiff_iff_contDiffAt]; intro z
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [χ.eventuallyEq_one] with w hw; simp [hw]
  · exact (contDiffAt_const (c := (1 : ℝ)).sub χ.contDiff.contDiffAt).smul (hK z hz)

private lemma norm_one_sub_bump_smul_bdd {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (χ : ContDiffBump (0 : E d)) {K : E d → F} {C s : ℝ}
    (hC : 0 ≤ C) (hs : s ≤ 0) (hK_cd : ContDiff ℝ ∞ (fun z : E d ↦ (1 - χ z) • K z))
    (hK_bd : ∀ z, ‖K z‖ ≤ C * ‖z‖ ^ s) :
    ∃ K₀ ≥ 0, ∀ z : E d, ‖(1 - χ z) • K z‖ ≤ K₀ := by
  have hrOut : 0 < χ.rOut := χ.rOut_pos
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) χ.rOut).exists_bound_of_continuousOn
    hK_cd.continuous.continuousOn
  refine ⟨max M (C * χ.rOut ^ s), le_max_of_le_right (mul_nonneg hC (Real.rpow_nonneg hrOut.le _)),
    fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : E d) χ.rOut
  · exact (hM z hz).trans (le_max_left _ _)
  · have hgt : χ.rOut < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    rw [χ.zero_of_le_dist (by simpa [dist_zero_right] using hgt.le), sub_zero, one_smul]
    exact ((hK_bd z).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hrOut hgt.le hs) hC)).trans (le_max_right _ _)

private lemma norm_fderiv_one_sub_bump_smul_bdd {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (χ : ContDiffBump (0 : E d)) {K : E d → F} {C s : ℝ}
    (hC : 0 ≤ C) (hs : s ≤ 0) (hK_cd : ContDiff ℝ ∞ (fun z : E d ↦ (1 - χ z) • K z))
    (hK_fd : ∀ z ≠ 0, ‖fderiv ℝ K z‖ ≤ C * ‖z‖ ^ s) :
    ∃ K₁ ≥ 0, ∀ z : E d, ‖fderiv ℝ (fun w ↦ (1 - χ w) • K w) z‖ ≤ K₁ := by
  have hrOut : 0 < χ.rOut := χ.rOut_pos
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) χ.rOut).exists_bound_of_continuousOn
    (hK_cd.continuous_fderiv (by simp)).continuousOn
  refine ⟨max M (C * χ.rOut ^ s), le_max_of_le_right (mul_nonneg hC (Real.rpow_nonneg hrOut.le _)),
    fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : E d) χ.rOut
  · exact (hM z hz).trans (le_max_left _ _)
  · have hgt : χ.rOut < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hrOut.trans hgt)
    have hz_ts : z ∉ tsupport (χ : E d → ℝ) := by rwa [χ.tsupport_eq]
    have hnhds : (fun w ↦ (1 - χ w) • K w) =ᶠ[𝓝 z] K :=
      Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hz_ts) fun w hw ↦ by
        simp [image_eq_zero_of_notMem_tsupport hw]
    rw [hnhds.fderiv_eq]
    exact ((hK_fd z hz0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hrOut hgt.le hs) hC)).trans (le_max_right _ _)

private lemma integrable_bump_kernel_smulRight_fderiv {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (χ : ContDiffBump (0 : E d)) {K : E d → F}
    (hK_near : Integrable (fun z ↦ χ z • K z)) {u : E d → ℝ} (hu : ContDiff ℝ 1 u) (x : E d) :
    Integrable (fun z : E d ↦ (fderiv ℝ u (x - z)).smulRight (χ z • K z)) volume := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall x (χ.rOut + 1)).exists_bound_of_continuousOn
    (hu.continuous_fderiv one_ne_zero).continuousOn
  refine (hK_near.norm.const_mul (max L 0)).mono'
    ((ContinuousLinearMap.smulRightL ℝ (E d) F).aestronglyMeasurable_comp₂
      ((hu.continuous_fderiv one_ne_zero).comp (continuous_sub_left x)).aestronglyMeasurable
      hK_near.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ ball (0 : E d) χ.rOut
  · have hxz : x - z ∈ closedBall x (χ.rOut + 1) := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (by simpa [mem_ball] using hz : ‖z‖ < χ.rOut).le.trans (by linarith)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right ((hL _ hxz).trans (le_max_left _ _)) (norm_nonneg _)
  · simp [χ.zero_of_le_dist (by simpa [mem_ball] using hz)]

private lemma integrable_u_smul_fderiv_far {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (χ : ContDiffBump (0 : E d)) {K : E d → F}
    (hK_cd : ContDiff ℝ ∞ (fun z : E d ↦ (1 - χ z) • K z))
    {K₁ : ℝ} (hK₁ : ∀ z, ‖fderiv ℝ (fun w ↦ (1 - χ w) • K w) z‖ ≤ K₁)
    {u : E d → ℝ} (hu_int : Integrable u) (x : E d) :
    Integrable (fun y : E d ↦ u y • fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x - y)) volume :=
  (hu_int.norm.const_mul K₁).mono'
    (hu_int.aestronglyMeasurable.smul
      ((hK_cd.continuous_fderiv (by simp)).comp (continuous_sub_left x)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm K₁]
      exact mul_le_mul_of_nonneg_left (hK₁ (x - y)) (abs_nonneg _))

private lemma hasFDerivAt_and_contDiff_one_conv_split {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : ContDiffBump (0 : E d)) {K : E d → F} {u : E d → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (hK_int : ∀ x, Integrable (fun y ↦ u y • K (x - y)))
    (hK_near : Integrable (fun z ↦ χ z • K z))
    (hK_far_cd : ContDiff ℝ ∞ (fun z ↦ (1 - χ z) • K z))
    (hK_far_bdd : ∃ K₀ ≥ 0, ∀ z, ‖(1 - χ z) • K z‖ ≤ K₀)
    (hK_far_fd : ∃ K₁ ≥ 0, ∀ z, ‖fderiv ℝ (fun w ↦ (1 - χ w) • K w) z‖ ≤ K₁) :
    (∀ x, HasFDerivAt (fun x' ↦ ∫ y, u y • K (x' - y))
      ((∫ z, (fderiv ℝ u (x - z)).smulRight (χ z • K z)) +
        ∫ y, u y • fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x - y)) x) ∧
      ContDiff ℝ 1 (fun x ↦ ∫ y, u y • K (x - y)) := by
  obtain ⟨K₀, _, hK₀⟩ := hK_far_bdd; obtain ⟨K₁, _, hK₁⟩ := hK_far_fd
  have hfar_cont := hK_far_cd.continuous
  have hfar_diff := hK_far_cd.differentiable (by simp)
  have hfar_fd_cont := hK_far_cd.continuous_fderiv (by simp)
  have hsplit (x' : E d) :
      (∫ y, u y • K (x' - y)) = (∫ z, u (x' - z) • (χ z • K z)) +
        ∫ y, u y • ((1 - χ (x' - y)) • K (x' - y)) := by
    have hfar_i : Integrable (fun y ↦ u y • ((1 - χ (x' - y)) • K (x' - y))) :=
      (hu_int.norm.const_mul K₀).mono'
        (hu_int.aestronglyMeasurable.smul
          (hfar_cont.comp (continuous_sub_left x')).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm K₀]
          exact mul_le_mul_of_nonneg_left (hK₀ (x' - y)) (abs_nonneg _))
    have hnear_y : Integrable (fun y ↦ u y • (χ (x' - y) • K (x' - y))) := by
      rw [show (fun y ↦ u y • (χ (x' - y) • K (x' - y))) =
          fun y ↦ u y • K (x' - y) - u y • ((1 - χ (x' - y)) • K (x' - y)) from funext fun y ↦ by
        rw [sub_smul, one_smul, smul_sub, sub_sub_cancel]]
      exact (hK_int x').sub hfar_i
    have hch : ∫ z : E d, u (x' - z) • (χ z • K z) =
        ∫ y : E d, u y • (χ (x' - y) • K (x' - y)) := by
      rw [← integral_sub_left_eq_self (fun y : E d ↦ u y • (χ (x' - y) • K (x' - y))) volume x']
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [sub_sub_cancel])
    rw [hch, ← integral_add hnear_y hfar_i]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [sub_smul, one_smul, smul_sub, add_sub_cancel])
  have hmem (x x' z : E d) (hx' : x' ∈ ball x 1) (hz : z ∈ ball (0 : E d) χ.rOut) :
      x' - z ∈ closedBall x (χ.rOut + 1) := by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖x' - x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx'
    have h2 : ‖z‖ < χ.rOut := by simpa [mem_ball] using hz
    calc ‖x' - z - x‖ = ‖(x' - x) - z‖ := by rw [sub_right_comm]
      _ ≤ ‖x' - x‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ χ.rOut + 1 := by linarith
  have hfd (x : E d) : HasFDerivAt (fun x' ↦ ∫ y, u y • K (x' - y))
      ((∫ z, (fderiv ℝ u (x - z)).smulRight (χ z • K z)) +
        ∫ y, u y • fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x - y)) x := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x (χ.rOut + 1)).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    obtain ⟨L, hL⟩ := (isCompact_closedBall x (χ.rOut + 1)).exists_bound_of_continuousOn
      (hu.continuous_fderiv one_ne_zero).continuousOn
    have hnear_meas (x' : E d) : AEStronglyMeasurable (fun z ↦ u (x' - z) • (χ z • K z)) volume :=
      (hu.continuous.comp (continuous_sub_left x')).aestronglyMeasurable.smul
        hK_near.aestronglyMeasurable
    have hnear : HasFDerivAt (fun x' ↦ ∫ z, u (x' - z) • (χ z • K z))
        (∫ z, (fderiv ℝ u (x - z)).smulRight (χ z • K z)) x :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
        (F := fun x' z ↦ u (x' - z) • (χ z • K z))
        (F' := fun x' z ↦ (fderiv ℝ u (x' - z)).smulRight (χ z • K z))
        (bound := fun z ↦ max L 0 * ‖χ z • K z‖) (ball_mem_nhds x one_pos)
        (Eventually.of_forall hnear_meas)
        ((hK_near.norm.const_mul (max M 0)).mono' (hnear_meas x) (ae_of_all _ fun z ↦ by
          by_cases hz : z ∈ ball (0 : E d) χ.rOut
          · have hxz : |u (x - z)| ≤ M := by
              simpa [Real.norm_eq_abs] using hM (x - z) (hmem x x z (mem_ball_self one_pos) hz)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hxz.trans (le_max_left _ _)) (norm_nonneg _)
          · simp [χ.zero_of_le_dist (by simpa [mem_ball] using hz)]))
        (integrable_bump_kernel_smulRight_fderiv χ hK_near hu x).aestronglyMeasurable
        (ae_of_all _ fun z x' hx' ↦ by
          by_cases hz : z ∈ ball (0 : E d) χ.rOut
          · rw [ContinuousLinearMap.norm_smulRight_apply]
            exact mul_le_mul_of_nonneg_right
              ((hL (x' - z) (hmem x x' z hx' hz)).trans (le_max_left _ _)) (norm_nonneg _)
          · simp [χ.zero_of_le_dist (by simpa [mem_ball] using hz)])
        (hK_near.norm.const_mul (max L 0))
        (ae_of_all _ fun z x' _ ↦ by
          have hd1 : HasFDerivAt (fun w : E d ↦ u (w - z)) (fderiv ℝ u (x' - z)) x' := by
            simpa [Function.comp_def] using
              ((hu.differentiable one_ne_zero (x' - z)).hasFDerivAt.comp x'
                ((hasFDerivAt_id x').sub_const z))
          exact hd1.smul_const (χ z • K z))
    have hfar : HasFDerivAt (fun x' : E d ↦ ∫ y, u y • ((1 - χ (x' - y)) • K (x' - y)))
        (∫ y, u y • fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x - y)) x :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
        (F := fun x' y ↦ u y • ((1 - χ (x' - y)) • K (x' - y)))
        (F' := fun x' y ↦ u y • fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x' - y))
        (bound := fun y ↦ K₁ * |u y|) Filter.univ_mem
        (Eventually.of_forall fun x' ↦
          hu_int.aestronglyMeasurable.smul
            (hfar_cont.comp (continuous_sub_left x')).aestronglyMeasurable)
        ((hu_int.norm.const_mul K₀).mono'
          (hu_int.aestronglyMeasurable.smul
            (hfar_cont.comp (continuous_sub_left x)).aestronglyMeasurable)
          (ae_of_all _ fun y ↦ by
            rw [norm_smul, Real.norm_eq_abs, mul_comm K₀]
            exact mul_le_mul_of_nonneg_left (hK₀ (x - y)) (abs_nonneg _)))
        (integrable_u_smul_fderiv_far χ hK_far_cd hK₁ hu_int x).aestronglyMeasurable
        (ae_of_all _ fun y x' _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm K₁]
          exact mul_le_mul_of_nonneg_left (hK₁ (x' - y)) (abs_nonneg _))
        (hu_int.norm.const_mul K₁)
        (ae_of_all _ fun y x' _ ↦ by
          have hd1 : HasFDerivAt (fun w : E d ↦ (1 - χ (w - y)) • K (w - y))
              (fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x' - y)) x' := by
            simpa [Function.comp_def] using
              ((hfar_diff (x' - y)).hasFDerivAt.comp x' ((hasFDerivAt_id x').sub_const y))
          exact hd1.const_smul (u y))
    rw [funext hsplit]; exact hnear.add hfar
  refine ⟨hfd, contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hfd x).differentiableAt,
    continuous_iff_continuousAt.mpr fun x₀ ↦ ?_⟩⟩
  rw [show fderiv ℝ (fun x ↦ ∫ y, u y • K (x - y)) =
      fun x ↦ (∫ z, (fderiv ℝ u (x - z)).smulRight (χ z • K z)) +
        ∫ y, u y • fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x - y) from funext fun x ↦ (hfd x).fderiv]
  obtain ⟨L, hL⟩ := (isCompact_closedBall x₀ (χ.rOut + 1)).exists_bound_of_continuousOn
    (hu.continuous_fderiv one_ne_zero).continuousOn
  have hcont_near : ContinuousAt
      (fun x : E d ↦ ∫ z, (fderiv ℝ u (x - z)).smulRight (χ z • K z)) x₀ :=
    continuousAt_of_dominated (μ := volume) (bound := fun z ↦ max L 0 * ‖χ z • K z‖)
      (Eventually.of_forall fun x ↦
        (integrable_bump_kernel_smulRight_fderiv χ hK_near hu x).aestronglyMeasurable)
      (Filter.mem_of_superset (ball_mem_nhds x₀ one_pos) fun x hx ↦ ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ ball (0 : E d) χ.rOut
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_right
            ((hL (x - z) (hmem x₀ x z hx hz)).trans (le_max_left _ _)) (norm_nonneg _)
        · simp [χ.zero_of_le_dist (by simpa [mem_ball] using hz)])
      (hK_near.norm.const_mul (max L 0))
      (ae_of_all _ fun z ↦ ((ContinuousLinearMap.smulRightL ℝ (E d) F).continuous₂.comp
        (((hu.continuous_fderiv one_ne_zero).comp
          ((continuous_id : Continuous (fun x : E d ↦ x)).sub continuous_const)).prodMk
          continuous_const)).continuousAt)
  have hcont_far : ContinuousAt
      (fun x : E d ↦ ∫ y, u y • fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x - y)) x₀ :=
    continuousAt_of_dominated (μ := volume) (bound := fun y ↦ K₁ * |u y|)
      (Eventually.of_forall fun x ↦
        (integrable_u_smul_fderiv_far χ hK_far_cd hK₁ hu_int x).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_comm K₁]
        exact mul_le_mul_of_nonneg_left (hK₁ (x - y)) (abs_nonneg _))
      (hu_int.norm.const_mul K₁)
      (ae_of_all _ fun y ↦
        ((by fun_prop : Continuous fun x : E d ↦
          u y • fderiv ℝ (fun w ↦ (1 - χ w) • K w) (x - y)).continuousAt))
  exact hcont_near.add hcont_far

end ConvolutionRegularity

/-! ### 2. Macroscopic Divergence Identities (`thm:ld-divergence-identities` (b)) -/

section MacroscopicDivergence

private lemma landauMatrix_split_data {d : ℕ} (hd : 3 ≤ d)
    (χ : ContDiffBump (0 : E d)) {u : E d → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (i j : Fin d) :
    (∀ x, Integrable (fun y ↦ u y • landauKernel d (x - y) i j)) ∧
      Integrable (fun z ↦ χ z • landauKernel d z i j) ∧
      ContDiff ℝ ∞ (fun z ↦ (1 - χ z) • landauKernel d z i j) ∧
      (∃ K₀ ≥ 0, ∀ z, ‖(1 - χ z) • landauKernel d z i j‖ ≤ K₀) ∧
      (∃ K₁ ≥ 0, ∀ z, ‖fderiv ℝ (fun w ↦ (1 - χ w) • landauKernel d w i j) z‖ ≤ K₁) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 ≤ landauConst d := landauConst_nonneg (by omega)
  have hfar_cd := contDiff_one_sub_bump_smul χ fun z hz ↦ contDiffAt_landauKernel_apply d hz i j
  refine ⟨fun x ↦ integrable_mul_landauKernel_of_continuous hd hu.continuous hu_int x i j,
    (locallyIntegrable_landauKernel hd i j).integrable_smul_left_of_hasCompactSupport
      χ.continuous χ.hasCompactSupport, hfar_cd,
    norm_one_sub_bump_smul_bdd χ (C := landauConst d) (s := 2 - (d : ℝ)) hc0 (by linarith)
      hfar_cd (fun z ↦ by
        simpa [Real.norm_eq_abs] using abs_landauKernel_apply_le (by omega) z i j),
    norm_fderiv_one_sub_bump_smul_bdd χ (C := 2 * (d : ℝ) * landauConst d) (s := 1 - (d : ℝ))
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) hc0) (by linarith) hfar_cd
      (fun _ hz ↦ norm_fderiv_landauKernel_apply_le hd hz i j)⟩

private lemma newtonianField_split_data {d : ℕ} (hd : 3 ≤ d)
    (χ : ContDiffBump (0 : E d)) {u : E d → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u) :
    (∀ x, Integrable (fun y ↦ u y • newtonianForceKernel d (x - y))) ∧
      Integrable (fun z ↦ χ z • newtonianForceKernel d z) ∧
      ContDiff ℝ ∞ (fun z ↦ (1 - χ z) • newtonianForceKernel d z) ∧
      (∃ K₀ ≥ 0, ∀ z, ‖(1 - χ z) • newtonianForceKernel d z‖ ≤ K₀) ∧
      (∃ K₁ ≥ 0, ∀ z, ‖fderiv ℝ (fun w ↦ (1 - χ w) • newtonianForceKernel d w) z‖ ≤ K₁) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set cf : ℝ := ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹
  have hcf0 : 0 ≤ cf := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg d)
    (TauCeti.volume_real_unitBall_pos d).le)
  have hfar_cd := contDiff_one_sub_bump_smul χ fun z hz ↦ contDiffAt_newtonianForceKernel d hz
  have hnear : Integrable (fun z : E d ↦ χ z • newtonianForceKernel d z) volume := by
    have hrpow : Integrable ((ball (0 : E d) χ.rOut).indicator
        (fun z : E d ↦ cf * ‖z‖ ^ (1 - (d : ℝ)))) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        ((TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith)
          ).const_mul cf)
    refine hrpow.mono' (χ.continuous.aestronglyMeasurable.smul
      (measurable_newtonianForceKernel d).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : E d) χ.rOut
    · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact (mul_le_mul_of_nonneg_left (norm_newtonianForceKernel (by omega) z).le χ.nonneg).trans
        (mul_le_of_le_one_left (mul_nonneg hcf0 (Real.rpow_nonneg (norm_nonneg _) _)) χ.le_one)
    · simp [χ.zero_of_le_dist (by simpa [mem_ball] using hz), Set.indicator_of_notMem hz]
  refine ⟨fun x ↦ integrable_mul_newtonianForceKernel_of_continuous hd hu.continuous hu_int x,
    hnear, hfar_cd,
    norm_one_sub_bump_smul_bdd χ (C := cf) (s := 1 - (d : ℝ)) hcf0 (by linarith) hfar_cd
      (fun z ↦ (norm_newtonianForceKernel (by omega) z).le),
    norm_fderiv_one_sub_bump_smul_bdd χ (C := ((d : ℝ) + 1) * cf) (s := -(d : ℝ))
      (mul_nonneg (by positivity) hcf0) (by linarith) hfar_cd
      (fun _ hz ↦ norm_fderiv_newtonianForceKernel_le hz)⟩

/-- Fréchet derivative of `y ↦ landauMatrix d u y i j` via bump-cutoff splitting for `d ≥ 3` and
`u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` (no global `L^∞` hypotheses needed). -/
theorem hasFDerivAt_landauMatrix_apply {d : ℕ} (hd : 3 ≤ d)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    HasFDerivAt (fun y ↦ landauMatrix d u y i j)
      ((∫ z, (χ z * landauKernel d z i j) • fderiv ℝ u (x - z)) +
        ∫ y, u y • fderiv ℝ (fun w ↦ (1 - χ w) * landauKernel d w i j) (x - y)) x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := landauMatrix_split_data hd χ hu hu_int i j
  refine ((hasFDerivAt_and_contDiff_one_conv_split χ hu hu_int h1 h2 h3 h4 h5).1 x).congr_fderiv ?_
  congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ by ext v; simp [smul_eq_mul, mul_comm])

/-- Pointwise differentiability of `y ↦ landauMatrix d u y i j` for `d ≥ 3` and
`u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)`. -/
theorem differentiableAt_landauMatrix_apply {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ landauMatrix d u y i j) x :=
  (hasFDerivAt_landauMatrix_apply hd ⟨1, 2, zero_lt_one, one_lt_two⟩ hu hu_int x i
    j).differentiableAt

/-- Continuous differentiability (`ContDiff ℝ 1`) of `y ↦ landauMatrix d u y i j` for `d ≥ 3`
and `u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` (without global `L^∞` bounds). -/
theorem contDiff_one_landauMatrix_apply {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (i j : Fin d) :
    ContDiff ℝ 1 (fun y ↦ landauMatrix d u y i j) := by
  let χ : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := landauMatrix_split_data hd χ hu hu_int i j
  exact (hasFDerivAt_and_contDiff_one_conv_split χ hu hu_int h1 h2 h3 h4 h5).2

private lemma locallyIntegrable_norm_rpow_zero {d : ℕ} {s : ℝ} (hs : -(d : ℝ) < s) :
    LocallyIntegrable (fun z : E d ↦ ‖z‖ ^ s) volume :=
  (TauCeti.locallyIntegrable_norm_sub_rpow (E := E d) (mu := volume) (s := s)
    (by rw [finrank_euclideanSpace_fin]; exact hs) 0).congr (ae_of_all _ fun z ↦ by simp)

private lemma integrable_fderiv_landauKernel_mul {d : ℕ} (hd : 3 ≤ d)
    {g : E d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (i j : Fin d) (v : E d) :
    Integrable (fun z : E d ↦ fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hsing : LocallyIntegrable (fun z : E d ↦ 2 * (d : ℝ) * landauConst d *
      ‖v‖ * ‖z‖ ^ (1 - (d : ℝ))) volume :=
    ((locallyIntegrable_norm_rpow_zero (d := d) (s := 1 - (d : ℝ)) (by linarith)).smul
      (2 * (d : ℝ) * landauConst d * ‖v‖)).congr (ae_of_all _ fun z ↦ by
      rw [Pi.smul_apply, smul_eq_mul])
  have hm : AEStronglyMeasurable
      (fun z : E d ↦ fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z) volume :=
    (((ContinuousLinearMap.apply ℝ ℝ v).measurable.comp
      (measurable_fderiv ℝ (fun w ↦ landauKernel d w i j))).mul hg.measurable).aestronglyMeasurable
  refine (hsing.integrable_smul_right_of_hasCompactSupport hg.abs hc.norm).mono' hm ?_
  filter_upwards [volume.ae_ne (0 : E d)] with z hz
  rw [Real.norm_eq_abs, abs_mul, smul_eq_mul]
  have hle : |fderiv ℝ (fun w ↦ landauKernel d w i j) z v| ≤
      2 * (d : ℝ) * landauConst d * ‖v‖ * ‖z‖ ^ (1 - (d : ℝ)) :=
    ((fderiv ℝ (fun w ↦ landauKernel d w i j) z).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right (norm_fderiv_landauKernel_apply_le hd hz i j)
        (norm_nonneg _)).trans_eq (by ring))
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma eventuallyEq_one_scaled_bump {d : ℕ} (χ : ContDiffBump (0 : E d)) {r : ℝ}
    (hr : 0 < r) {z : E d} (hz : ‖z‖ < r * χ.rIn) :
    (fun w : E d ↦ χ (r⁻¹ • w)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  refine χ.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_le_iff₀ hr]
  exact (mem_ball_zero_iff.mp hw).le

private lemma fderiv_one_sub_bump_smul_eq {d : ℕ} (χ : ContDiffBump (0 : E d)) {K : E d → ℝ}
    (hK : ∀ z ≠ 0, DifferentiableAt ℝ K z) (z v : E d) :
    fderiv ℝ (fun w ↦ (1 - χ w) * K w) z v =
      -(fderiv ℝ χ z v * K z) + (1 - χ z) * fderiv ℝ K z v := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : (fun w : E d ↦ (1 - χ w) * K w) =ᶠ[𝓝 0] 0 :=
      χ.eventuallyEq_one.mono fun w hw ↦ by simp [hw]
    have hχfd : fderiv ℝ χ (0 : E d) = 0 := by rw [χ.eventuallyEq_one.fderiv_eq]; simp
    simp [h0.fderiv_eq, hχfd, χ.eventuallyEq_one.eq_of_nhds]
  · have h1 : HasFDerivAt (fun w : E d ↦ 1 - χ w) (-(fderiv ℝ χ z)) z :=
      ((hasFDerivAt_const (1 : ℝ) z).sub
        ((χ.contDiff (n := 1)).differentiable one_ne_zero z).hasFDerivAt).congr_fderiv
        (by ext w; simp)
    rw [show (fun w ↦ (1 - χ w) * K w) = (fun w ↦ 1 - χ w) * K from rfl,
      (h1.mul (hK z hz).hasFDerivAt).fderiv]
    simp [add_apply, neg_apply, smul_apply, smul_eq_mul]
    ring

private lemma bump_split_fderiv_ibp_cancel {d : ℕ} (χ : ContDiffBump (0 : E d))
    {K : E d → ℝ} (hK_loc : LocallyIntegrable K volume)
    (hK_diff : ∀ z ≠ 0, DifferentiableAt ℝ K z)
    (hK_near : Integrable (fun z ↦ χ z * K z))
    (hK_far_cd : ContDiff ℝ ∞ (fun z ↦ (1 - χ z) * K z))
    {K₁ : ℝ} (hK₁ : ∀ z, ‖fderiv ℝ (fun w ↦ (1 - χ w) * K w) z‖ ≤ K₁)
    {u : E d → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u) (x v : E d) :
    Integrable (fun z : E d ↦ fderiv ℝ (fun w ↦ χ w * u (x - w)) z v * K z) volume ∧
      Integrable (fun z : E d ↦ u (x - z) * ((1 - χ z) * fderiv ℝ K z v)) volume ∧
      ((∫ z, (χ z * K z) • fderiv ℝ u (x - z)) v +
        (∫ y, u y • fderiv ℝ (fun w ↦ (1 - χ w) * K w) (x - y)) v =
        -(∫ z, fderiv ℝ (fun w ↦ χ w * u (x - w)) z v * K z) +
          ∫ z, u (x - z) * ((1 - χ z) * fderiv ℝ K z v)) := by
  let g : E d → ℝ := fun z ↦ χ z * u (x - z)
  have hg_cd : ContDiff ℝ 1 g :=
    (χ.contDiff (n := 1)).mul (hu.comp (contDiff_const.sub contDiff_id))
  have hg_supp : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hnear_v : Integrable (fun z : E d ↦ (χ z * K z) • fderiv ℝ u (x - z)) :=
    (integrable_bump_kernel_smulRight_fderiv χ hK_near hu x).congr
      (ae_of_all _ fun z ↦ by ext w; simp [smul_eq_mul, mul_comm])
  have hfar_v : Integrable (fun y : E d ↦ u y • fderiv ℝ (fun w ↦ (1 - χ w) * K w) (x - y)) :=
    (integrable_u_smul_fderiv_far χ hK_far_cd hK₁ hu_int x).congr
      (ae_of_all _ fun y ↦ by simp only [smul_eq_mul])
  have hfar_int_z : Integrable
      (fun z : E d ↦ u (x - z) * fderiv ℝ (fun w ↦ (1 - χ w) * K w) z v) volume := by
    simpa only [smul_apply, smul_eq_mul, sub_sub_cancel] using
      (hfar_v.apply_continuousLinearMap v).comp_sub_left x
  have hχ'_int : Integrable (fun z : E d ↦ K z * (fderiv ℝ χ z v * u (x - z))) volume :=
    hK_loc.integrable_smul_right_of_hasCompactSupport
      ((((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (hu.continuous.comp (continuous_sub_left x)))
      (((χ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E d →L[ℝ] ℝ ↦ L v) rfl).mul_right)
  have hg'_int : Integrable (fun z : E d ↦ fderiv ℝ g z v * K z) volume :=
    (hK_loc.integrable_smul_right_of_hasCompactSupport
      ((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hg_supp.fderiv_apply (𝕜 := ℝ) v)).congr (ae_of_all _ fun z ↦ mul_comm _ _)
  have hfar_bd (z : E d) :
      fderiv ℝ (fun w ↦ (1 - χ w) * K w) z v =
        -fderiv ℝ χ z v * K z + (1 - χ z) * fderiv ℝ K z v := by
    simpa only [neg_mul] using fderiv_one_sub_bump_smul_eq χ hK_diff z v
  have hfar1_int : Integrable (fun z : E d ↦ u (x - z) * (-fderiv ℝ χ z v * K z)) volume := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hχ'_int.neg
  have hfar2_int : Integrable (fun z : E d ↦ u (x - z) * ((1 - χ z) * fderiv ℝ K z v)) volume :=
    (hfar_int_z.sub hfar1_int).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply, hfar_bd]; ring)
  refine ⟨hg'_int, hfar2_int, ?_⟩
  rw [ContinuousLinearMap.integral_apply hnear_v v, ContinuousLinearMap.integral_apply hfar_v v]
  have hch : (∫ y : E d, (u y • fderiv ℝ (fun w ↦ (1 - χ w) * K w) (x - y)) v) =
      ∫ z : E d, u (x - z) * fderiv ℝ (fun w ↦ (1 - χ w) * K w) z v := by
    rw [← integral_sub_left_eq_self
      (fun y : E d ↦ (u y • fderiv ℝ (fun w ↦ (1 - χ w) * K w) (x - y)) v) volume x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [smul_apply, smul_eq_mul, sub_sub_cancel])
  have hg_fd (z : E d) :
      fderiv ℝ g z v = fderiv ℝ χ z v * u (x - z) - χ z * fderiv ℝ u (x - z) v := by
    have hd1 := (((χ.contDiff (n := 1)).differentiable one_ne_zero z).hasFDerivAt.mul
      (((hu.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))))).fderiv
    change fderiv ℝ g z = _ at hd1; rw [hd1]
    simp [add_apply, smul_apply, neg_apply, smul_eq_mul]; ring
  have hnear_eq : (∫ z : E d, ((χ z * K z) • fderiv ℝ u (x - z)) v) =
      (∫ z : E d, K z * (fderiv ℝ χ z v * u (x - z))) - ∫ z : E d, fderiv ℝ g z v * K z := by
    rw [← integral_sub hχ'_int hg'_int]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [smul_apply, smul_eq_mul, hg_fd z]; ring)
  have hfar_eq : (∫ z : E d, u (x - z) * fderiv ℝ (fun w ↦ (1 - χ w) * K w) z v) =
      -(∫ z : E d, K z * (fderiv ℝ χ z v * u (x - z))) +
        ∫ z : E d, u (x - z) * ((1 - χ z) * fderiv ℝ K z v) := by
    have hneg : (∫ z : E d, u (x - z) * (-fderiv ℝ χ z v * K z)) =
        -∫ z : E d, K z * (fderiv ℝ χ z v * u (x - z)) :=
      (integral_congr_ae (ae_of_all _ fun z ↦ by ring)).trans (integral_neg _)
    rw [← hneg, ← integral_add hfar1_int hfar2_int]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [hfar_bd z]; ring)
  linarith [hch, hnear_eq, hfar_eq]

/-- Integration by parts of `landauKernel d · i j` against a compactly supported `C^1` function
`g` in dimension `3 ≤ d`: `∫ K_{d,ij}(z) ∂_v g(z) dz = -∫ ∂_v K_{d,ij}(z) g(z) dz`. -/
theorem integral_landauKernel_mul_fderiv_eq_neg_fderiv_mul {d : ℕ} (hd : 3 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z, landauKernel d z i j * fderiv ℝ g z v =
      -∫ z, fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 ≤ landauConst d := landauConst_nonneg (by omega)
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let χ : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ψ : ℕ → E d → ℝ := fun n z ↦ 1 - χ ((ε n)⁻¹ • z)
  let k : ℕ → E d → ℝ := fun n z ↦ ψ n z * landauKernel d z i j
  let k' : ℕ → E d → E d →L[ℝ] ℝ := fun n z ↦
    (-landauKernel d z i j * (ε n)⁻¹) • fderiv ℝ χ ((ε n)⁻¹ • z) +
      ψ n z • fderiv ℝ (fun w ↦ landauKernel d w i j) z
  have hk_hfd_ball (n : ℕ) {z : E d} (hz : ‖z‖ < ε n) :
      k n =ᶠ[𝓝 z] 0 ∧ k' n z = 0 := by
    have hχ1 := eventuallyEq_one_scaled_bump χ (hε_pos n) (by simpa [χ] using hz)
    have hcomp : fderiv ℝ (fun w : E d ↦ χ ((ε n)⁻¹ • w)) z =
        (ε n)⁻¹ • fderiv ℝ χ ((ε n)⁻¹ • z) := by
      simpa [Function.comp_def] using
        (((χ.contDiff (n := 1)).differentiable one_ne_zero ((ε n)⁻¹ • z)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul (ε n)⁻¹)).fderiv
    rw [hχ1.fderiv_eq, fderiv_const_apply] at hcomp
    have hχfd := (smul_eq_zero.mp hcomp.symm).resolve_left (inv_ne_zero (hε_pos n).ne')
    exact ⟨hχ1.mono fun w hw ↦ by simp [k, ψ, hw], by simp [k', ψ, hχfd, hχ1.eq_of_nhds]⟩
  have hk_hfd (n : ℕ) (z : E d) : HasFDerivAt (k n) (k' n z) z := by
    rcases lt_or_ge ‖z‖ (ε n) with hz | hz
    · obtain ⟨hk0, hk'0⟩ := hk_hfd_ball n hz
      rw [hk'0]; exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hk0
    · have hz0 : z ≠ 0 := norm_pos_iff.mp ((hε_pos n).trans_le hz)
      have hψ_fd : HasFDerivAt (ψ n) (-((ε n)⁻¹ • fderiv ℝ χ ((ε n)⁻¹ • z))) z := by
        refine ((((χ.contDiff (n := 1)).differentiable one_ne_zero ((ε n)⁻¹ • z)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul (ε n)⁻¹)).const_sub 1).congr_fderiv ?_
        ext w; simp [smul_apply]
      have hK_fd := ((contDiffAt_landauKernel_apply d hz0 i j).differentiableAt
        (by simp)).hasFDerivAt
      refine (hψ_fd.mul hK_fd).congr_fderiv ?_
      ext w; simp [k', ψ, smul_apply, add_apply, neg_apply, smul_eq_mul]; ring
  have hk_cont (n : ℕ) : Continuous (k n) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hk_hfd n z).continuousAt
  have hk'_cont (n : ℕ) : Continuous (fun z ↦ k' n z v) := by
    rw [continuous_iff_continuousAt]; intro z
    rcases lt_or_ge ‖z‖ (ε n) with hz | hz
    · have h0 : (fun w ↦ k' n w v) =ᶠ[𝓝 z] 0 :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)) fun w hw ↦ by
          simp [(hk_hfd_ball n (by simpa [mem_ball] using hw)).2]
      exact continuousAt_const.congr h0.symm
    · have hz0 : z ≠ 0 := norm_pos_iff.mp ((hε_pos n).trans_le hz)
      have h1 : ContinuousAt (fun w ↦ (-landauKernel d w i j * (ε n)⁻¹) *
          fderiv ℝ χ ((ε n)⁻¹ • w) v) z :=
        (((contDiffAt_landauKernel_apply d hz0 i j).continuousAt.neg.mul continuousAt_const).mul
          ((((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply
            continuous_const).continuousAt.comp (continuous_const_smul (ε n)⁻¹).continuousAt))
      have h2 : ContinuousAt (fun w ↦ ψ n w * fderiv ℝ (fun u ↦ landauKernel d u i j) w v) z := by
        have hψ_c : ContinuousAt (ψ n) z :=
          continuousAt_const.sub
            (χ.continuous.continuousAt.comp (continuous_const_smul (ε n)⁻¹).continuousAt)
        have hK_c : ContinuousAt (fun w ↦ fderiv ℝ (fun u ↦ landauKernel d u i j) w v) z :=
          (((contDiffAt_landauKernel_apply d hz0 i j).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := (0 : ℕ∞))
            (by simp)).continuousAt.clm_apply continuousAt_const
        exact hψ_c.mul hK_c
      exact h1.add h2
  have hfg'_int : Integrable (fun z ↦ landauKernel d z i j * fderiv ℝ g z v) volume :=
    (locallyIntegrable_landauKernel hd i j).integrable_smul_right_of_hasCompactSupport
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply (𝕜 := ℝ) v)
  have hf'g_int := integrable_fderiv_landauKernel_mul hd hg.continuous hc i j v
  have hψ_bdd (n : ℕ) (z : E d) : |ψ n z| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr χ.le_one)]; linarith [χ.nonneg (x := (ε n)⁻¹ • z)]
  have hibp (n : ℕ) :
      ∫ z, k n z * fderiv ℝ g z v =
        (∫ z, (ε n)⁻¹ * fderiv ℝ χ ((ε n)⁻¹ • z) v * landauKernel d z i j * g z) -
          ∫ z, ψ n z * fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z := by
    have h1 : Integrable (fun z : E d ↦ k' n z v * g z) volume :=
      ((hk'_cont n).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
    have h2 : Integrable (fun z : E d ↦ k n z * fderiv ℝ g z v) volume :=
      ((hk_cont n).mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        ).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_left
    have h3 : Integrable (fun z : E d ↦ k n z * g z) volume :=
      ((hk_cont n).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
    have hibp0 := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) h1 h2 h3
      (fun z _ ↦ hk_hfd n z) (fun z _ ↦ (hg.differentiable one_ne_zero z).hasFDerivAt)
    have hint2 : Integrable
        (fun z : E d ↦ ψ n z * fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z) volume :=
      hf'g_int.norm.mono'
        ((((continuous_const.sub (χ.continuous.comp (continuous_const_smul (ε n)⁻¹))).measurable.mul
          ((ContinuousLinearMap.apply ℝ ℝ v).measurable.comp
            (measurable_fderiv ℝ (fun w ↦ landauKernel d w i j)))).mul
          hg.continuous.measurable).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bdd n z))
    have hint1 : Integrable
        (fun z : E d ↦ (ε n)⁻¹ * fderiv ℝ χ ((ε n)⁻¹ • z) v * landauKernel d z i j * g z)
        volume := by
      rw [show (fun z : E d ↦ (ε n)⁻¹ * fderiv ℝ χ ((ε n)⁻¹ • z) v * landauKernel d z i j * g z) =
          fun z ↦ -(k' n z v * g z -
            ψ n z * fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z) from funext fun z ↦ by
        simp only [k', add_apply, smul_apply, smul_eq_mul]; ring]
      exact (h1.sub hint2).neg
    have hsum : (∫ z, k' n z v * g z) =
        -(∫ z, (ε n)⁻¹ * fderiv ℝ χ ((ε n)⁻¹ • z) v * landauKernel d z i j * g z) +
          ∫ z, ψ n z * fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z := by
      have hint1_neg : Integrable (fun z : E d ↦
          -((ε n)⁻¹ * fderiv ℝ χ ((ε n)⁻¹ • z) v * landauKernel d z i j * g z)) volume :=
        hint1.neg
      rw [← integral_neg, ← integral_add hint1_neg hint2]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        simp only [k', add_apply, smul_apply, smul_eq_mul]; ring)
    simp only [ContinuousLinearMap.mul_apply'] at hibp0
    linarith [hibp0, hsum]
  have hψ_lim : ∀ᵐ z : E d ∂volume, Tendsto (fun n ↦ ψ n z) atTop (𝓝 1) := by
    filter_upwards [volume.ae_ne (0 : E d)] with z hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε_lim.eventually (gt_mem_nhds (by positivity : 0 < ‖z‖ / 2))] with n hn
    have hgt : 2 < ‖(ε n)⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hε_pos n), lt_inv_mul_iff₀ (hε_pos n)]
      linarith
    simp [ψ, χ.zero_of_le_dist (by simpa [χ] using hgt.le)]
  have hL_lim : Tendsto (fun n ↦ ∫ z, k n z * fderiv ℝ g z v) atTop
      (𝓝 (∫ z, landauKernel d z i j * fderiv ℝ g z v)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ ‖landauKernel d z i j * fderiv ℝ g z v‖)
      (Eventually.of_forall fun n ↦
        ((hk_cont n).mul ((hg.continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, show k n z * fderiv ℝ g z v =
          ψ n z * (landauKernel d z i j * fderiv ℝ g z v) from by simp [k]; ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bdd n z))
      hfg'_int.norm (hψ_lim.mono fun z hz ↦ by
        simp only [k]
        simpa only [one_mul, mul_assoc] using
          (hz.mul_const (landauKernel d z i j * fderiv ℝ g z v)))
  have hR_main : Tendsto
      (fun n ↦ ∫ z, ψ n z * fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z) atTop
      (𝓝 (∫ z, fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ ‖fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z‖)
      (Eventually.of_forall fun n ↦
        (((continuous_const.sub (χ.continuous.comp (continuous_const_smul (ε n)⁻¹))).measurable.mul
          ((ContinuousLinearMap.apply ℝ ℝ v).measurable.comp
            (measurable_fderiv ℝ (fun w ↦ landauKernel d w i j)))).mul
          hg.continuous.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bdd n z))
      hf'g_int.norm (hψ_lim.mono fun z hz ↦ by
        simpa only [one_mul, mul_assoc] using
          (hz.mul_const (fderiv ℝ (fun w ↦ landauKernel d w i j) z v * g z)))
  obtain ⟨Cχ, hCχ⟩ := ((χ.contDiff.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ))
  obtain ⟨Mg, hMg⟩ := hg.continuous.bounded_above_of_compact_support hc
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  let C_bd : ℝ := Cχ * ‖v‖ * landauConst d * Mg *
    ((d : ℝ) * volume.real (ball (0 : E d) 1) * (9 / 2 : ℝ))
  have hR_bd : Tendsto
      (fun n ↦ ∫ z, (ε n)⁻¹ * fderiv ℝ χ ((ε n)⁻¹ • z) v * landauKernel d z i j * g z) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa [mul_zero] using hε_lim.const_mul C_bd)
    have hball_int : Integrable ((ball (0 : E d) (3 * ε n)).indicator
        (fun z ↦ (ε n)⁻¹ * Cχ * ‖v‖ * landauConst d * Mg * ‖z‖ ^ (2 - (d : ℝ)))) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        ((TauCeti.integrableOn_norm_rpow_ball (E := E d) (mu := volume) (s := 2 - (d : ℝ))
          (by rw [finrank_euclideanSpace_fin]; linarith) (R := 3 * ε n)).const_mul _)
    refine (norm_integral_le_of_norm_le hball_int (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
    · by_cases hz : z ∈ ball (0 : E d) (3 * ε n)
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr (hε_pos n))]
        have h1 : |fderiv ℝ χ ((ε n)⁻¹ • z) v| ≤ Cχ * ‖v‖ :=
          ((fderiv ℝ χ ((ε n)⁻¹ • z)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hCχ _) (norm_nonneg _))
        have h2 : |landauKernel d z i j| ≤ landauConst d * ‖z‖ ^ (2 - (d : ℝ)) :=
          abs_landauKernel_apply_le (by omega) z i j
        have h3 : |g z| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg z
        calc (ε n)⁻¹ * |fderiv ℝ χ ((ε n)⁻¹ • z) v| * |landauKernel d z i j| * |g z|
            ≤ (ε n)⁻¹ * (Cχ * ‖v‖) * (landauConst d * ‖z‖ ^ (2 - (d : ℝ))) * Mg :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
                (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)
          _ = (ε n)⁻¹ * Cχ * ‖v‖ * landauConst d * Mg * ‖z‖ ^ (2 - (d : ℝ)) := by ring
      · have hnot : (ε n)⁻¹ • z ∉ tsupport (χ : E d → ℝ) := by
          rw [χ.tsupport_eq, mem_closedBall_zero_iff, not_le]
          have hz' : 3 * ε n ≤ ‖z‖ := by simpa [mem_ball] using hz
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hε_pos n),
            lt_inv_mul_iff₀ (hε_pos n)]
          change (ε n) * χ.rOut < ‖z‖
          linarith [show χ.rOut = 2 from rfl, hε_pos n]
        have hχ0 : (χ : E d → ℝ) =ᶠ[𝓝 ((ε n)⁻¹ • z)] 0 :=
          Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun w hw ↦
            image_eq_zero_of_notMem_tsupport hw
        rw [Set.indicator_of_notMem hz, hχ0.fderiv_eq, fderiv_zero]; simp
    · rw [integral_indicator measurableSet_ball, integral_const_mul, TauCeti.integral_norm_rpow_ball
        (by rw [finrank_euclideanSpace_fin]; linarith) (by positivity), finrank_euclideanSpace_fin,
        show (d : ℝ) + (2 - (d : ℝ)) = 2 by ring, Real.rpow_two,
        show (3 * ε n) ^ 2 = 9 * (ε n * ε n) by ring]
      dsimp [C_bd]; field_simp [(hε_pos n).ne']
  exact tendsto_nhds_unique hL_lim (by simpa [hibp, zero_sub] using hR_bd.sub hR_main)

/-- **Column-sum divergence of `landauMatrix`** (`\label{thm:ld-divergence-macro}`(c), part 1):
for `3 ≤ d`, `u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)`, and every `x : ℝ^d`, `j : Fin d`,
`∑ i : Fin d, ∂_{x_i} A_{ij}[u](x) = -E_{d,j}[u](x)`. -/
theorem sum_fderiv_landauMatrix_eq_neg_newtonianField {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∑ i : Fin d, fderiv ℝ (fun y ↦ landauMatrix d u y i j) x (EuclideanSpace.single i 1) =
      -newtonianField d u x j := by
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let χ : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : E d → ℝ := fun z ↦ χ z * u (x - z)
  have hg_cd : ContDiff ℝ 1 g :=
    (χ.contDiff (n := 1)).mul (hu.comp (contDiff_const.sub contDiff_id))
  have hg_supp : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hterm (i : Fin d) :
      Integrable (fun z : E d ↦ u (x - z) * fderiv ℝ (fun w ↦ landauKernel d w i j) z
        (EuclideanSpace.single i 1)) volume ∧
      fderiv ℝ (fun y ↦ landauMatrix d u y i j) x (EuclideanSpace.single i 1) =
        ∫ z, u (x - z) * fderiv ℝ (fun w ↦ landauKernel d w i j) z (EuclideanSpace.single i 1) := by
    let ei : E d := EuclideanSpace.single i 1
    obtain ⟨_, h2, h3, _, ⟨K₁, _, hK₁⟩⟩ := landauMatrix_split_data hd χ hu hu_int i j
    obtain ⟨_, hfar2_int, hcancel⟩ := bump_split_fderiv_ibp_cancel χ
      (locallyIntegrable_landauKernel hd i j)
      (fun w hw ↦ (contDiffAt_landauKernel_apply d hw i j).differentiableAt (by simp))
      h2 h3 hK₁ hu hu_int x ei
    have hnear2_int : Integrable (fun z : E d ↦
        u (x - z) * (χ z * fderiv ℝ (fun w ↦ landauKernel d w i j) z ei)) volume :=
      (integrable_fderiv_landauKernel_mul hd hg_cd.continuous hg_supp i j ei).congr
        (ae_of_all _ fun z ↦ by dsimp only [g]; ring)
    refine ⟨(hnear2_int.add hfar2_int).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring), ?_⟩
    have hibp := integral_landauKernel_mul_fderiv_eq_neg_fderiv_mul hd hg_cd hg_supp i j ei
    have hcomm : (∫ z : E d, fderiv ℝ (fun w ↦ χ w * u (x - w)) z ei * landauKernel d z i j) =
        ∫ z : E d, landauKernel d z i j * fderiv ℝ g z ei :=
      integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
    have hneg_ibp : -(∫ z : E d, fderiv ℝ (fun w ↦ χ w * u (x - w)) z ei * landauKernel d z i j) =
        ∫ z : E d, u (x - z) * (χ z * fderiv ℝ (fun w ↦ landauKernel d w i j) z ei) := by
      rw [hcomm, hibp, neg_neg]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [g]; ring)
    rw [(hasFDerivAt_landauMatrix_apply hd χ hu hu_int x i j).fderiv, add_apply, hcancel, hneg_ibp,
      ← integral_add hnear2_int hfar2_int]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  simp_rw [fun i ↦ (hterm i).2]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1]
  have hae : (fun z : E d ↦ ∑ i : Fin d, u (x - z) *
        fderiv ℝ (fun w ↦ landauKernel d w i j) z (EuclideanSpace.single i 1)) =ᵐ[volume]
      fun z ↦ -(u (x - z) * newtonianForceKernel d z j) := by
    filter_upwards [volume.ae_ne (0 : E d)] with z hz
    rw [← Finset.mul_sum, sum_fderiv_landauKernel_eq_neg_newtonianForceKernel hd hz j, mul_neg]
  have hnewt := integrable_mul_newtonianForceKernel_of_continuous hd hu.continuous hu_int x
  rw [integral_congr_ae hae, integral_neg, newtonianField_apply hnewt j,
    ← integral_sub_left_eq_self (fun y : E d ↦ u y * newtonianForceKernel d (x - y) j) volume x]
  congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [sub_sub_cancel])

/-- Column-divergence vector field `div A[u](x)` whose `j`-th coordinate is
`∑ i : Fin d, ∂_{x_i} A_{ij}[u](x)`. -/
def landauDivMatrixVec (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    ∑ i : Fin d, fderiv ℝ (fun y ↦ landauMatrix d u y i j) x (EuclideanSpace.single i 1)

/-- Defining formula for `landauDivMatrixVec d u x`. -/
theorem landauDivMatrixVec_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    landauDivMatrixVec d u x = WithLp.toLp 2 fun j ↦
      ∑ i : Fin d, fderiv ℝ (fun y ↦ landauMatrix d u y i j) x (EuclideanSpace.single i 1) :=
  rfl

@[simp, grind =]
theorem landauDivMatrixVec_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    landauDivMatrixVec d u x j =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ landauMatrix d u y i j) x (EuclideanSpace.single i 1) :=
  rfl

/-- Identity `div A[u](x) = -E_d[u](x)` for `d ≥ 3` and `u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)`. -/
theorem landauDivMatrixVec_eq_neg_newtonianField {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    landauDivMatrixVec d u x = -newtonianField d u x := by
  ext j; simp only [landauDivMatrixVec_apply, PiLp.neg_apply]
  exact sum_fderiv_landauMatrix_eq_neg_newtonianField hd hu hu_int x j

/-- Fréchet derivative of `KineticTransport.newtonianField d u` via bump-cutoff splitting for
`d ≥ 3` and `u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` (no global `L^∞` hypotheses needed). -/
theorem hasFDerivAt_newtonianField {d : ℕ} (hd : 3 ≤ d)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (newtonianField d u)
      ((∫ z, (fderiv ℝ u (x - z)).smulRight (χ z • newtonianForceKernel d z)) +
        ∫ y, u y • fderiv ℝ (fun w ↦ (1 - χ w) • newtonianForceKernel d w) (x - y)) x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := newtonianField_split_data hd χ hu hu_int
  exact (hasFDerivAt_and_contDiff_one_conv_split χ hu hu_int h1 h2 h3 h4 h5).1 x

/-- Pointwise differentiability of `KineticTransport.newtonianField d u` for `d ≥ 3` and
`u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` (without global `L^∞` bounds). -/
theorem differentiableAt_newtonianField {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (newtonianField d u) x :=
  (hasFDerivAt_newtonianField hd ⟨1, 2, zero_lt_one, one_lt_two⟩ hu hu_int x).differentiableAt

/-- Continuous differentiability (`ContDiff ℝ 1`) of `KineticTransport.newtonianField d u` for
`d ≥ 3` and `u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` (without global `L^∞` bounds). -/
theorem contDiff_one_newtonianField {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u) :
    ContDiff ℝ 1 (newtonianField d u) := by
  let χ : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := newtonianField_split_data hd χ hu hu_int
  exact (hasFDerivAt_and_contDiff_one_conv_split χ hu hu_int h1 h2 h3 h4 h5).2

/-- **Divergence of the Newtonian force field** (`\label{thm:ld-divergence-macro}`(c), part 2):
for `3 ≤ d`, `u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` (without global `L^∞` bounds), and every `x : ℝ^d`,
`pointwiseDiv (KineticTransport.newtonianField d u) x = u x`. -/
theorem pointwiseDiv_newtonianField {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (newtonianField d u) x = u x := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hdiff := differentiableAt_newtonianField hd hu hu_int x
  rw [pointwiseDiv_eq_sum hdiff]
  let χ : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨h1, h2, h3, _, ⟨K₁, _, hK₁⟩⟩ := newtonianField_split_data hd χ hu hu_int
  let g : E d → ℝ := fun z ↦ χ z * u (x - z)
  have hg_cd : ContDiff ℝ 1 g :=
    (χ.contDiff (n := 1)).mul (hu.comp (contDiff_const.sub contDiff_id))
  have hg_supp : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hnewt_loc := locallyIntegrable_newtonianForceKernel hd
  have hterm (i : Fin d) :
      Integrable (fun z : E d ↦ fderiv ℝ g z (EuclideanSpace.single i 1) *
        newtonianForceKernel d z i) volume ∧
      Integrable (fun z : E d ↦ u (x - z) * ((1 - χ z) *
        fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1) i)) volume ∧
      fderiv ℝ (fun w ↦ newtonianField d u w i) x (EuclideanSpace.single i 1) =
        -(∫ z, fderiv ℝ g z (EuclideanSpace.single i 1) * newtonianForceKernel d z i) +
          ∫ z, u (x - z) * ((1 - χ z) *
            fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1) i) := by
    let ei : E d := EuclideanSpace.single i 1
    let pi := EuclideanSpace.proj (𝕜 := ℝ) i
    let Ki : E d → ℝ := fun z ↦ newtonianForceKernel d z i
    have hKi_loc : LocallyIntegrable Ki volume :=
      hnewt_loc.mono (pi.continuous.comp_aestronglyMeasurable
        (measurable_newtonianForceKernel d).aestronglyMeasurable) (ae_of_all _ fun z ↦ by
        simpa only [Ki, Real.norm_eq_abs] using
          PiLp.norm_apply_le (newtonianForceKernel d z) i)
    have hKi_int (x' : E d) : Integrable (fun y ↦ u y * Ki (x' - y)) volume :=
      (h1 x').norm.mono'
        ((pi.continuous.comp_aestronglyMeasurable (h1 x').aestronglyMeasurable).congr
          (ae_of_all _ fun y ↦ by simp [pi, Ki, smul_eq_mul]))
        (ae_of_all _ fun y ↦ by
          simpa only [Ki, Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul] using
            PiLp.norm_apply_le (u y • newtonianForceKernel d (x' - y)) i)
    have hKi_near : Integrable (fun z ↦ χ z * Ki z) volume :=
      h2.norm.mono'
        ((pi.continuous.comp_aestronglyMeasurable h2.aestronglyMeasurable).congr
          (ae_of_all _ fun z ↦ by simp [pi, Ki, smul_eq_mul]))
        (ae_of_all _ fun z ↦ by
          simpa only [Ki, Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul] using
            PiLp.norm_apply_le (χ z • newtonianForceKernel d z) i)
    have hKi_far_cd : ContDiff ℝ ∞ (fun z ↦ (1 - χ z) * Ki z) := pi.contDiff.comp h3
    have hKi_far_bdd : ∃ K₀ ≥ 0, ∀ z : E d, ‖(1 - χ z) * Ki z‖ ≤ K₀ := by
      obtain ⟨K₀, hK₀0, hK₀⟩ := newtonianField_split_data hd χ hu hu_int |>.2.2.2.1
      exact ⟨K₀, hK₀0, fun z ↦ by
        simpa only [Ki, Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul] using
          (PiLp.norm_apply_le ((1 - χ z) • newtonianForceKernel d z) i).trans (hK₀ z)⟩
    have hKi_far_fd : ∀ z : E d, ‖fderiv ℝ (fun w ↦ (1 - χ w) * Ki w) z‖ ≤ K₁ := fun z ↦ by
      have hd1 : HasFDerivAt (fun w ↦ (1 - χ w) * Ki w)
          (pi.comp (fderiv ℝ (fun w ↦ (1 - χ w) • newtonianForceKernel d w) z)) z :=
        pi.hasFDerivAt.comp z ((h3.differentiable (by simp) z).hasFDerivAt)
      rw [hd1.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      simpa only [one_mul] using mul_le_mul
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
          simpa only [pi, one_mul, PiLp.proj_apply] using PiLp.norm_apply_le w i)
        (hK₁ z) (norm_nonneg _) zero_le_one
    have hKi_hfd := (hasFDerivAt_and_contDiff_one_conv_split χ hu hu_int hKi_int hKi_near hKi_far_cd
      hKi_far_bdd ⟨K₁, (norm_nonneg _).trans (hK₁ 0), hKi_far_fd⟩).1 x
    simp only [smul_eq_mul] at hKi_hfd
    have hcoul_eq : (fun w ↦ newtonianField d u w i) = fun w ↦ ∫ y, u y * Ki (w - y) :=
      funext fun w ↦ newtonianField_apply (h1 w) i
    obtain ⟨hg'_i, hfar2_i, hcancel⟩ := bump_split_fderiv_ibp_cancel χ hKi_loc
      (fun w hw ↦ pi.differentiableAt.comp w
        ((contDiffAt_newtonianForceKernel d hw).differentiableAt (by simp)))
      hKi_near hKi_far_cd hKi_far_fd hu hu_int x ei
    have hfar_ae : (fun z : E d ↦ u (x - z) * ((1 - χ z) * fderiv ℝ Ki z ei)) =ᵐ[volume]
        fun z ↦ u (x - z) * ((1 - χ z) * fderiv ℝ (newtonianForceKernel d) z ei i) := by
      filter_upwards [volume.ae_ne (0 : E d)] with z hz
      have hcd := (pi.hasFDerivAt.comp z ((contDiffAt_newtonianForceKernel d hz).differentiableAt
        (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ Ki z = _ at hcd
      rw [hcd]; rfl
    have hsmul_eq : (∫ z : E d, (fderiv ℝ u (x - z)).smulRight (χ z * Ki z)) =
        ∫ z : E d, (χ z * Ki z) • fderiv ℝ u (x - z) :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        ext v; simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm])
    refine ⟨hg'_i, hfar2_i.congr hfar_ae, ?_⟩
    rw [hcoul_eq, hKi_hfd.fderiv, add_apply, hsmul_eq, hcancel, integral_congr_ae hfar_ae]
  simp_rw [fun i ↦ (hterm i).2.2, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1,
    ← integral_finsetSum Finset.univ fun i _ ↦ (hterm i).2.1]
  have hfar_zero : (∫ z : E d, ∑ i : Fin d, u (x - z) * ((1 - χ z) *
      fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1) i)) = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hfac : (∑ i : Fin d, u (x - z) * ((1 - χ z) *
        fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1) i)) =
        u (x - z) * (1 - χ z) * ∑ i : Fin d,
          fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1) i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac]
    rcases eq_or_ne z 0 with rfl | hz
    · simp [χ.eventuallyEq_one.eq_of_nhds]
    · rw [sum_fderiv_newtonianForceKernel_eq_zero hz, mul_zero]; rfl
  have hnear_val : -(∫ z : E d, ∑ i : Fin d,
      fderiv ℝ g z (EuclideanSpace.single i 1) * newtonianForceKernel d z i) = u x := by
    have hω := TauCeti.volume_real_unitBall_pos d
    have hden : (d : ℝ) * volume.real (ball (0 : E d) 1) ≠ 0 := by positivity
    have hsum_z (z : E d) : ∑ i : Fin d, fderiv ℝ g z (EuclideanSpace.single i 1) *
        newtonianForceKernel d z i =
        ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ * (‖z‖ ^ (-(d : ℝ)) * fderiv ℝ g z z) := by
      have hz_repr : z = ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      have hfdz : fderiv ℝ g z z = ∑ i : Fin d, z i * fderiv ℝ g z (EuclideanSpace.single i 1) := by
        have h := congrArg (fderiv ℝ g z) hz_repr
        simpa only [map_sum, map_smul, smul_eq_mul] using h
      rw [hfdz, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [newtonianForceKernel_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
    simp_rw [hsum_z, integral_const_mul]
    have hrad := TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self
      (μ := (volume : Measure (E d))) hg_cd hg_supp
    rw [finrank_euclideanSpace_fin] at hrad
    rw [hrad, show g 0 = u x from by simp [g, χ.eventuallyEq_one.eq_of_nhds]]
    field_simp [hden]
  rw [hnear_val, hfar_zero, add_zero]

/-- **Divergence of `-E_d[u]`** (`\label{thm:ld-divergence-macro}`(c), part 2 negated):
for `3 ≤ d`, `u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)`, and every `x : ℝ^d`,
`pointwiseDiv (fun y ↦ -KineticTransport.newtonianField d u y) x = -u x`. -/
theorem pointwiseDiv_neg_newtonianField {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (fun y ↦ -newtonianField d u y) x = -u x := by
  have hneg : fderiv ℝ (fun y ↦ -newtonianField d u y) x = -fderiv ℝ (newtonianField d u) x :=
    fderiv_neg
  rw [pointwiseDiv_apply, hneg]
  change LinearMap.trace ℝ (E d) (-(fderiv ℝ (newtonianField d u) x : E d →ₗ[ℝ] E d)) = -u x
  rw [LinearMap.map_neg, ← pointwiseDiv_apply, pointwiseDiv_newtonianField hd hu hu_int x]

end MacroscopicDivergence

/-! ### 3. Non-Divergence Equivalence (`thm:ld-divergence-nondiv`) -/

section NonDivergenceEquivalence

private lemma toEuclideanLin_apply_coord {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    M.toEuclideanLin v i = ∑ j : Fin d, M i j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma gradient_coord_eq_fderiv_single {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    gradient u x j = fderiv ℝ u x (EuclideanSpace.single j 1) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E d) (y := fderiv ℝ u x)
    (x := EuclideanSpace.single j 1)
  rw [gradient]
  simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using h

/-- **Non-divergence equivalence (Newtonian field form)** (`\label{thm:ld-divergence-nondiv}`):
for `3 ≤ d`, `u ∈ C^2(ℝ^d) ∩ L^1(ℝ^d)`, and all `x : ℝ^d`,
`div (A[u] ∇u + u E_d[u])(x) = ∑ i j, A_{ij}[u](x) ∂_i ∂_j u(x) + u(x)^2`. -/
theorem pointwiseDiv_landau_flux_add_newtonianField_eq {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (fun w ↦
      (landauMatrix d u w).toEuclideanLin (gradient u w) + u w • newtonianField d u w) x =
      (∑ i : Fin d, ∑ j : Fin d,
        landauMatrix d u x i j *
          fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)) + u x ^ 2 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hA_diff (i j : Fin d) : Differentiable ℝ (fun w ↦ landauMatrix d u w i j) :=
    (contDiff_one_landauMatrix_apply hd hu1 hu_int i j).differentiable one_ne_zero
  have hE_diff : Differentiable ℝ (newtonianField d u) :=
    (contDiff_one_newtonianField hd hu1 hu_int).differentiable one_ne_zero
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu_diff (j : Fin d) : Differentiable ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  let F : E d → E d := fun w ↦
    (landauMatrix d u w).toEuclideanLin (gradient u w) + u w • newtonianField d u w
  have hF_coord (w : E d) (i : Fin d) : F w i =
      (∑ j : Fin d, landauMatrix d u w i j * fderiv ℝ u w (EuclideanSpace.single j 1)) +
        u w * newtonianField d u w i := by
    simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord,
      gradient_coord_eq_fderiv_single]
  have hF_coord_fd (i : Fin d) : HasFDerivAt (fun w ↦ F w i)
      ((∑ j : Fin d, (landauMatrix d u x i j •
          fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) x +
          fderiv ℝ u x (EuclideanSpace.single j 1) •
            fderiv ℝ (fun y ↦ landauMatrix d u y i j) x)) +
        (u x • fderiv ℝ (fun w ↦ newtonianField d u w i) x +
          newtonianField d u x i • fderiv ℝ u x)) x := by
    rw [show (fun w ↦ F w i) = fun w ↦
        (∑ j : Fin d, landauMatrix d u w i j * fderiv ℝ u w (EuclideanSpace.single j 1)) +
          u w * newtonianField d u w i from funext fun w ↦ hF_coord w i]
    have hsum_fd := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hA_diff i j x).hasFDerivAt.mul (hdu_diff j x).hasFDerivAt
    have hEi : HasFDerivAt (fun w ↦ newtonianField d u w i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (newtonianField d u) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hE_diff x).hasFDerivAt
    have hprod_fd := (hu_diff x).hasFDerivAt.mul
      (show HasFDerivAt (fun w ↦ newtonianField d u w i)
        (fderiv ℝ (fun w ↦ newtonianField d u w i) x) x from by rw [hEi.fderiv]; exact hEi)
    exact hsum_fd.add hprod_fd
  have hF_diff : DifferentiableAt ℝ F x := by
    have hF_eq : F = fun w ↦ ∑ i : Fin d, F w i • EuclideanSpace.single i (1 : ℝ) := by
      ext w i; simp [Pi.single_apply]
    rw [hF_eq]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hF_coord_fd i).differentiableAt.smul_const _
  rw [show (fun w ↦ (landauMatrix d u w).toEuclideanLin (gradient u w) +
      u w • newtonianField d u w) = F from rfl, pointwiseDiv_eq_sum hF_diff]
  have hterm (i : Fin d) :
      fderiv ℝ (fun w ↦ F w i) x (EuclideanSpace.single i 1) =
        (∑ j : Fin d, landauMatrix d u x i j *
          fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)) +
        (∑ j : Fin d, fderiv ℝ (fun y ↦ landauMatrix d u y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single j 1)) +
        u x * fderiv ℝ (fun w ↦ newtonianField d u w i) x (EuclideanSpace.single i 1) +
        fderiv ℝ u x (EuclideanSpace.single i 1) * newtonianField d u x i := by
    rw [(hF_coord_fd i).fderiv]
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    simp_rw [mul_comm (fderiv ℝ u x _)]
    abel
  simp_rw [hterm, Finset.sum_add_distrib]
  have hcancel :
      (∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun y ↦ landauMatrix d u y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single j 1)) +
      (∑ i : Fin d, fderiv ℝ u x (EuclideanSpace.single i 1) * newtonianField d u x i) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_fderiv_landauMatrix_eq_neg_newtonianField hd hu1 hu_int x]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by ring
  have hdivE : (∑ i : Fin d, u x *
      fderiv ℝ (fun w ↦ newtonianField d u w i) x (EuclideanSpace.single i 1)) = u x ^ 2 := by
    rw [← Finset.mul_sum, ← pointwiseDiv_eq_sum (hE_diff x),
      pointwiseDiv_newtonianField hd hu1 hu_int x, sq]
  linarith [hcancel, hdivE]

/-- **Non-divergence equivalence** (`\label{thm:ld-divergence-nondiv}`):
for `3 ≤ d`, `u ∈ C^2(ℝ^d) ∩ L^1(ℝ^d)`, and all `x : ℝ^d`,
`div (A[u] ∇u - u div A[u])(x) = ∑ i j, A_{ij}[u](x) ∂_i ∂_j u(x) + u(x)^2`. -/
theorem pointwiseDiv_landau_flux_sub_eq {d : ℕ} (hd : 3 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hu_int : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (fun w ↦
      (landauMatrix d u w).toEuclideanLin (gradient u w) - u w • landauDivMatrixVec d u w) x =
      (∑ i : Fin d, ∑ j : Fin d,
        landauMatrix d u x i j *
          fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)) + u x ^ 2 := by
  have heq : (fun w ↦ (landauMatrix d u w).toEuclideanLin (gradient u w) -
        u w • landauDivMatrixVec d u w) =
      fun w ↦ (landauMatrix d u w).toEuclideanLin (gradient u w) +
        u w • newtonianField d u w := funext fun w ↦ by
    rw [landauDivMatrixVec_eq_neg_newtonianField hd (hu.of_le one_le_two) hu_int w,
      smul_neg, sub_neg_eq_add]
  rw [heq]
  exact pointwiseDiv_landau_flux_add_newtonianField_eq hd hu hu_int x

end NonDivergenceEquivalence

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- **Non-vacuity witness on the radial Gaussian**: for `d ≥ 3`, `u = wholeSpaceGaussian 1 1`
belongs to `C^2(ℝ^d) ∩ L^1(ℝ^d)`, has nonzero pointwise kernel divergence at `e₀ = single 0 1`,
and satisfies all three divergence identities at `x = 0` (`div E_d[u](0) = 1`,
`div (-E_d[u])(0) = -1`, and non-divergence Landau flux divergence with `u(0)^2 = 1`). -/
theorem landauDivergence_wholeSpaceGaussian_witness {d : ℕ} (hd : 3 ≤ d) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := wholeSpaceGaussian 1 1
    let i₀ : Fin d := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    ContDiff ℝ 2 u ∧ Integrable u volume ∧
      (∑ i : Fin d, fderiv ℝ (fun w ↦ landauKernel d w i i₀) e₀ (EuclideanSpace.single i 1) =
        -newtonianForceKernel d e₀ i₀ ∧ newtonianForceKernel d e₀ i₀ ≠ 0) ∧
      (∑ i : Fin d, fderiv ℝ (fun y ↦ landauMatrix d u y i i₀) 0 (EuclideanSpace.single i 1) =
        -newtonianField d u 0 i₀) ∧
      pointwiseDiv (newtonianField d u) 0 = 1 ∧
      pointwiseDiv (fun y ↦ -newtonianField d u y) 0 = -1 ∧
      pointwiseDiv (fun w ↦
        (landauMatrix d u w).toEuclideanLin (gradient u w) -
          u w • landauDivMatrixVec d u w) 0 =
        (∑ i : Fin d, ∑ j : Fin d,
          landauMatrix d u 0 i j *
            fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) 0
              (EuclideanSpace.single i 1)) + 1 := by
  intro u i₀ e₀
  have hu2 : ContDiff ℝ 2 u := (contDiff_wholeSpaceGaussian 1 1).of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu2.of_le one_le_two
  have hu_int : Integrable u volume :=
    (memWeightedL1_wholeSpaceGaussian 0 1 zero_lt_one).integrable le_rfl
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun v : E d ↦ v i₀) h
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hnewt_ne : newtonianForceKernel d e₀ i₀ ≠ 0 := by
    have hω := TauCeti.volume_real_unitBall_pos d
    rw [newtonianForceKernel_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      he₀_norm, Real.one_rpow, one_mul]
    simp only [e₀, PiLp.single_apply, ↓reduceIte, mul_one, ne_eq, inv_eq_zero]
    positivity
  have hu0 : u 0 = 1 := by simp [u, wholeSpaceGaussian_apply]
  refine ⟨hu2, hu_int,
    ⟨sum_fderiv_landauKernel_eq_neg_newtonianForceKernel hd he₀_ne i₀, hnewt_ne⟩,
    sum_fderiv_landauMatrix_eq_neg_newtonianField hd hu1 hu_int 0 i₀, ?_, ?_, ?_⟩
  · simpa [hu0] using pointwiseDiv_newtonianField hd hu1 hu_int 0
  · simpa [hu0] using pointwiseDiv_neg_newtonianField hd hu1 hu_int 0
  · simpa [hu0] using pointwiseDiv_landau_flux_sub_eq hd hu2 hu_int 0

end Witness

end PDE
