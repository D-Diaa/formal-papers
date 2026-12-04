/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.QuasilinearParabolic.BochnerSobolev
import PaperLib.Analysis.PDE.QuasilinearParabolic.BochnerWeakTrace
import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.CartesianGrid
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.DiamondGradient
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.Mesh
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.MeshCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# TPFA Discrete-to-Continuous IBP Defect and Weak $L^2 \to H^1$ / $V$ Identification

Companion module to `PaperLib.NumericalAnalysis.FiniteVolume.TPFA.DiamondGradient` establishing:

1. **Cellwise discrete-to-continuous IBP defect estimates** (Eymard--Gallouët /
   Chainais-Hillairet--Liu--Peng):
   `AdmissibleMesh.abs_integral_cellRecon_div_add_diamondGrad_le` (global mixed-BC domain) and
   `AdmissibleMesh.abs_integral_cellRecon_div_add_diamondGradOn_sub_le` (adapted subdomains).
2. **Space-time weak $L^2 \to H^1$ and mixed-Dirichlet $L^2 \to V$ limit identification**:
   `hasSpaceTimeWeakGrad_of_tendsto_diamondGrad`,
   `hasSpaceTimeWeakGrad_of_tendsto_diamondGradOn_sub`, and
   `memBochnerL2V_of_tendsto_diamondGrad_zeroDir`.

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.abs_integral_cellRecon_div_add_diamondGrad_le`,
  `AdmissibleMesh.abs_integral_cellRecon_div_add_diamondGradOn_sub_le`
* `PaperLib.NumericalAnalysis.TPFA.hasSpaceTimeWeakGrad_of_tendsto_diamondGrad`,
  `PaperLib.NumericalAnalysis.TPFA.hasSpaceTimeWeakGrad_of_tendsto_diamondGradOn_sub`,
  `PaperLib.NumericalAnalysis.TPFA.memBochnerL2V_of_tendsto_diamondGrad_zeroDir`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.NumericalAnalysis.TPFA

open PaperLib.PDE

/-! ### Private Measure and Regularity Helpers -/

section PrivateHelpers

private lemma integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))

private lemma integrable_norm_sq_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private lemma memLp_of_continuous_on_subset_compact {d : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    {K U : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hUK : U ⊆ K)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono hC)).mono_measure (Measure.restrict_mono hUK le_rfl)

private lemma continuous_trace_fderiv {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have heq : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
      fun x ↦ ∑ i, ⟪b i, fderiv ℝ Φ x (b i)⟫ := by
    funext x; rw [LinearMap.trace_eq_sum_inner _ b]; rfl
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.inner ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

end PrivateHelpers

/-! ### 1. Cellwise Discrete-to-Continuous IBP Defect Estimates -/

namespace AdmissibleMesh

section DiscreteIBPDefect

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

private lemma abs_diamond_face_avg_sub_le {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖Φ x - Φ y‖ ≤ L * dist x y) (σ : M.Face) :
    |((volume.real (M.diamond σ))⁻¹ *
          ∫ x in M.diamond σ, ⟪Φ x, M.outNormal (M.faceCell σ) σ⟫) -
      (M.faceMeasure σ)⁻¹ *
        ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1]| ≤
      2 * L * M.meshSize := by
  set n := M.outNormal (M.faceCell σ) σ
  have hn : ‖n‖ = 1 := M.outNormal_norm _ _ (M.mem_cellFaces_faceCell σ)
  have hvol_pos : 0 < volume.real (M.diamond σ) := M.volume_real_diamond_pos σ
  have hm_pos : 0 < M.faceMeasure σ := M.faceMeasure_pos σ
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ⟪Φ z, n⟫
  have hf_cont : Continuous f := hΦ.continuous.inner continuous_const
  have hf_int_D : IntegrableOn f (M.diamond σ) volume :=
    hf_cont.continuousOn.integrableOn_compact (M.isCompact_diamond σ)
  have hf_int_F : IntegrableOn f (M.face σ) μHE[d - 1] :=
    let ⟨_, hC⟩ := (M.isCompact_face σ).exists_bound_of_continuousOn hf_cont.continuousOn
    Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top σ).ne
      hf_cont.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face σ)).mono hC)
  set avgF : ℝ := (M.faceMeasure σ)⁻¹ * ∫ y in M.face σ, f y ∂μHE[d - 1]
  have hpoint : ∀ x ∈ M.diamond σ, |f x - avgF| ≤ 2 * L * M.meshSize := fun x hx ↦ by
    have hsub : f x - avgF = (M.faceMeasure σ)⁻¹ * ∫ y in M.face σ, (f x - f y) ∂μHE[d - 1] := by
      rw [integral_sub (integrableOn_const (M.euclideanHausdorffMeasure_face_lt_top σ).ne) hf_int_F,
        setIntegral_const, smul_eq_mul, ← M.faceMeasure_def σ, mul_sub,
        inv_mul_cancel_left₀ hm_pos.ne']
    rw [hsub, abs_mul, abs_of_pos (inv_pos.2 hm_pos)]
    have hbd : |∫ y in M.face σ, (f x - f y) ∂μHE[d - 1]| ≤
        M.faceMeasure σ * (2 * L * M.meshSize) :=
      calc |∫ y in M.face σ, (f x - f y) ∂μHE[d - 1]|
          ≤ ∫ y in M.face σ, |f x - f y| ∂μHE[d - 1] := abs_integral_le_integral_abs
        _ ≤ ∫ _y in M.face σ, (2 * L * M.meshSize) ∂μHE[d - 1] := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrableOn_const (M.euclideanHausdorffMeasure_face_lt_top σ).ne)
              ((ae_restrict_mem (M.measurableSet_face σ)).mono fun y hy ↦ ?_)
            have hinner : |f x - f y| ≤ ‖Φ x - Φ y‖ := by
              simpa [f, inner_sub_left, hn] using abs_real_inner_le_norm (Φ x - Φ y) n
            have hd := M.dist_le_two_mul_meshSize_of_mem_diamond hx (M.face_subset_diamond σ hy)
            exact hinner.trans ((hLip x y).trans (by nlinarith))
        _ = M.faceMeasure σ * (2 * L * M.meshSize) := by
            rw [setIntegral_const, smul_eq_mul, M.faceMeasure_def σ]
    exact (mul_le_mul_of_nonneg_left hbd (inv_pos.2 hm_pos).le).trans_eq
      (inv_mul_cancel_left₀ hm_pos.ne' _)
  have hsub_D : ((volume.real (M.diamond σ))⁻¹ * ∫ x in M.diamond σ, f x) - avgF =
      (volume.real (M.diamond σ))⁻¹ * ∫ x in M.diamond σ, (f x - avgF) := by
    rw [integral_sub hf_int_D (integrableOn_const (M.isCompact_diamond σ).measure_lt_top.ne),
      setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hvol_pos.ne']
  rw [hsub_D, abs_mul, abs_of_pos (inv_pos.2 hvol_pos)]
  have hbd_D : |∫ x in M.diamond σ, (f x - avgF)| ≤
      volume.real (M.diamond σ) * (2 * L * M.meshSize) :=
    calc |∫ x in M.diamond σ, (f x - avgF)|
        ≤ ∫ x in M.diamond σ, |f x - avgF| := abs_integral_le_integral_abs
      _ ≤ ∫ _x in M.diamond σ, (2 * L * M.meshSize) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrableOn_const (M.isCompact_diamond σ).measure_lt_top.ne)
            ((ae_restrict_mem (M.measurableSet_diamond σ)).mono hpoint)
      _ = volume.real (M.diamond σ) * (2 * L * M.meshSize) := by rw [setIntegral_const, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hbd_D (inv_pos.2 hvol_pos).le).trans_eq
    (inv_mul_cancel_left₀ hvol_pos.ne' _)

private lemma abs_sum_face_defect_le (S : Finset M.Face) (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖Φ x - Φ y‖ ≤ L * dist x y) :
    |∑ σ ∈ S,
      (((d : ℝ) * (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) / M.distFace σ *
          ∫ x in M.diamond σ, ⟪Φ x, M.outNormal (M.faceCell σ) σ⟫) -
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
          ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1])| ≤
      2 * L * M.meshSize * Real.sqrt (∑ σ ∈ S, volume.real (M.diamond σ)) *
        Real.sqrt (∫ x in Ω, ‖M.diamondGradOn S uCell uDir x‖ ^ 2) := by
  have hrewrite : ∀ σ ∈ S,
      (((d : ℝ) * (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) / M.distFace σ *
          ∫ x in M.diamond σ, ⟪Φ x, M.outNormal (M.faceCell σ) σ⟫) -
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
          ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1]) =
      (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) * M.faceMeasure σ *
        (((volume.real (M.diamond σ))⁻¹ *
            ∫ x in M.diamond σ, ⟪Φ x, M.outNormal (M.faceCell σ) σ⟫) -
          (M.faceMeasure σ)⁻¹ *
            ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1]) := fun σ _ ↦ by
    have hm : M.faceMeasure σ ≠ 0 := (M.faceMeasure_pos σ).ne'
    have hdist : M.distFace σ ≠ 0 := (M.distFace_pos σ).ne'
    rw [M.volume_real_diamond σ]; field_simp
  have h1 : |∑ σ ∈ S,
      (((d : ℝ) * (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) / M.distFace σ *
          ∫ x in M.diamond σ, ⟪Φ x, M.outNormal (M.faceCell σ) σ⟫) -
        (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
          ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1])| ≤
      2 * L * M.meshSize *
        ∑ σ ∈ S, |M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)| *
          M.faceMeasure σ := by
    rw [Finset.sum_congr rfl hrewrite]
    calc |∑ σ ∈ S, _| ≤ ∑ σ ∈ S, |(M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
            M.faceMeasure σ *
            (((volume.real (M.diamond σ))⁻¹ *
                ∫ x in M.diamond σ, ⟪Φ x, M.outNormal (M.faceCell σ) σ⟫) -
              (M.faceMeasure σ)⁻¹ *
                ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1])| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ ∈ S, |M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)| *
            M.faceMeasure σ * (2 * L * M.meshSize) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos (M.faceMeasure_pos σ)]
          exact mul_le_mul_of_nonneg_left (M.abs_diamond_face_avg_sub_le hΦ hL hLip σ)
            (mul_nonneg (abs_nonneg _) (M.faceMeasure_pos σ).le)
      _ = 2 * L * M.meshSize *
            ∑ σ ∈ S, |M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)| *
              M.faceMeasure σ := by rw [← Finset.sum_mul, mul_comm]
  have hcs : ∑ σ ∈ S, |M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)| *
        M.faceMeasure σ ≤
      Real.sqrt (∑ σ ∈ S, volume.real (M.diamond σ)) *
        Real.sqrt (∫ x in Ω, ‖M.diamondGradOn S uCell uDir x‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)]
    refine Real.le_sqrt_of_sq_le ?_
    have hfac : ∀ σ ∈ S,
        |M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)| * M.faceMeasure σ =
          Real.sqrt (volume.real (M.diamond σ)) *
            (Real.sqrt ((d : ℝ) * M.transmissivity σ) *
              |M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)|) := fun σ _ ↦ by
      have hprod : volume.real (M.diamond σ) * ((d : ℝ) * M.transmissivity σ) =
          (M.faceMeasure σ) ^ 2 := by
        rw [M.volume_real_diamond σ, M.transmissivity_def σ]
        have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.dim_pos.ne'
        have hdist : M.distFace σ ≠ 0 := (M.distFace_pos σ).ne'
        field_simp
      rw [← mul_assoc, ← Real.sqrt_mul measureReal_nonneg, hprod,
        Real.sqrt_sq (M.faceMeasure_pos σ).le, mul_comm]
    rw [Finset.sum_congr rfl hfac]
    refine (Finset.sum_mul_sq_le_sq_mul_sq S
      (fun σ ↦ Real.sqrt (volume.real (M.diamond σ)))
      (fun σ ↦ Real.sqrt ((d : ℝ) * M.transmissivity σ) *
        |M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)|)).trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt measureReal_nonneg
    · rw [M.setIntegral_norm_sq_diamondGradOn S uCell uDir, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (M.transmissivity_pos σ).le),
        sq_abs, mul_assoc]
  have h2L : 0 ≤ 2 * L * M.meshSize := mul_nonneg (mul_nonneg zero_le_two hL) M.meshSize_pos.le
  calc |∑ σ ∈ S, _| ≤ 2 * L * M.meshSize *
          ∑ σ ∈ S, |M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)| *
            M.faceMeasure σ := h1
    _ ≤ 2 * L * M.meshSize *
          (Real.sqrt (∑ σ ∈ S, volume.real (M.diamond σ)) *
            Real.sqrt (∫ x in Ω, ‖M.diamondGradOn S uCell uDir x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs h2L
    _ = 2 * L * M.meshSize * Real.sqrt (∑ σ ∈ S, volume.real (M.diamond σ)) *
          Real.sqrt (∫ x in Ω, ‖M.diamondGradOn S uCell uDir x‖ ^ 2) := by ring

private lemma setIntegral_diamondGradOn_inner_eq_sum (S : Finset M.Face) (uCell : M.Cell → ℝ)
    (uDir : M.Face → ℝ) {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in Ω, ⟪M.diamondGradOn S uCell uDir x, Φ x⟫ =
      ∑ σ ∈ S, (d : ℝ) * (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) /
          M.distFace σ * ∫ x in M.diamond σ, ⟪Φ x, M.outNormal (M.faceCell σ) σ⟫ := by
  classical
  have hint : IntegrableOn (fun x ↦ ⟪M.diamondGradOn S uCell uDir x, Φ x⟫) Ω volume :=
    integrable_inner_of_memLp (M.memLp_diamondGradOn S uCell uDir M.volume_domain_lt_top)
      (memLp_of_continuous_on_subset_compact M.isCompact_closure_domain
        subset_closure hΦ.continuous)
  rw [M.setIntegral_domain_eq_sum_diamond hint]
  have hterm : ∀ σ : M.Face, ∫ x in M.diamond σ, ⟪M.diamondGradOn S uCell uDir x, Φ x⟫ =
      if σ ∈ S then (d : ℝ) * (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) /
        M.distFace σ * ∫ x in M.diamond σ, ⟪Φ x, M.outNormal (M.faceCell σ) σ⟫ else 0 := fun σ ↦ by
    rw [integral_congr_ae ((M.diamondGradOn_ae_eq_diamondGradVec S uCell uDir σ).mono
      fun x hx ↦ by rw [hx])]
    split_ifs
    · rw [diamondGradVec_def]
      simp_rw [real_inner_smul_left, real_inner_comm (M.outNormal _ _), integral_const_mul]
    · simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

private lemma setIntegral_cell_recon_div_eq_sum (uCell : M.Cell → ℝ) (K : M.Cell)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in M.cell K, M.cellRecon uCell x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∑ σ ∈ M.cellFaces K, uCell K *
        ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
  rw [setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by
      rw [M.cellRecon_of_mem_cell uCell hx],
    integral_const_mul, M.setIntegral_cell_trace_fderiv K hΦ, Finset.mul_sum]

private lemma sum_incidentCells_face_flux_int (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : M.Face} (hσ : σ ∈ M.intFaces) :
    ∑ K ∈ M.incidentCells σ, uCell K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] =
      -((M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
        ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1]) := by
  classical
  have hK := M.mem_cellFaces_faceCell σ
  obtain ⟨L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ hK
  rw [M.incidentCells_int hKL hK hL hσ, Finset.sum_pair hKL,
    M.mirror_int uCell uDir hσ hKL hK hL, M.outNormal_int_neg hKL hK hL]
  simp_rw [inner_neg_right, integral_neg]; ring

/-- **Spatial discrete-to-continuous IBP defect estimate** (Eymard--Gallouët /
Chainais-Hillairet--Liu--Peng): for any `Φ ∈ C¹(ℝ^d; ℝ^d)` that is globally `L`-Lipschitz,
vanishes on every Neumann face, and satisfies on each Dirichlet face either `uDir σ = 0` or
`Φ = 0` on `M.face σ`,
$$\left|\int_\Omega \bigl(u_{\mathcal{T}}(x)\,\mathrm{div}\,\Phi(x)
    + \langle G_{\mathcal{E}}(u)(x), \Phi(x) \rangle\bigr)\,\mathrm{d}x\right|
  \le 2 L \, \mathrm{size}_{\mathcal{T}} \, \sqrt{\mathrm{vol}(\Omega)} \,
      \left(\int_\Omega \|G_{\mathcal{E}}(u)(x)\|^2\,\mathrm{d}x\right)^{1/2}.$$ -/
theorem abs_integral_cellRecon_div_add_diamondGrad_le
    (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖Φ x - Φ y‖ ≤ L * dist x y)
    (hΦ_neu : ∀ σ ∈ M.neuFaces, ∀ y ∈ M.face σ, Φ y = 0)
    (hdir : ∀ σ ∈ M.dirFaces, uDir σ = 0 ∨ ∀ y ∈ M.face σ, Φ y = 0) :
    |∫ x in Ω, (M.cellRecon uCell x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) +
        ⟪M.diamondGrad uCell uDir x, Φ x⟫)| ≤
      2 * L * M.meshSize * Real.sqrt (volume.real Ω) *
        Real.sqrt (∫ x in Ω, ‖M.diamondGrad uCell uDir x‖ ^ 2) := by
  have hint_div : IntegrableOn (fun x ↦ M.cellRecon uCell x *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) Ω volume :=
    ((continuous_trace_fderiv hΦ).continuousOn.integrableOn_compact M.isCompact_closure_domain
        |>.mono_set subset_closure).bdd_mul
      (M.measurable_cellRecon uCell).aestronglyMeasurable
      (Eventually.of_forall (M.norm_cellRecon_le uCell))
  have hint_grad : IntegrableOn (fun x ↦ ⟪M.diamondGrad uCell uDir x, Φ x⟫) Ω volume :=
    integrable_inner_of_memLp (M.memLp_diamondGradOn Finset.univ uCell uDir M.volume_domain_lt_top)
      (memLp_of_continuous_on_subset_compact M.isCompact_closure_domain
        subset_closure hΦ.continuous)
  rw [integral_add hint_div hint_grad, M.setIntegral_domain_eq_sum_cell hint_div]
  simp_rw [M.setIntegral_cell_recon_div_eq_sum uCell _ hΦ, diamondGrad_def]
  rw [M.sum_cell_face_comm, M.setIntegral_diamondGradOn_inner_eq_sum Finset.univ uCell uDir hΦ]
  have hcell_eq : ∑ σ : M.Face, ∑ K ∈ M.incidentCells σ,
        uCell K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] =
      -∑ σ : M.Face, (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
        ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hK := M.mem_cellFaces_faceCell σ
    rcases M.mem_int_or_dir_or_neu σ with hσ | hσ | hσ
    · exact M.sum_incidentCells_face_flux_int uCell uDir hσ
    · rw [M.incidentCells_ext (M.not_mem_intFaces_of_dir_or_neu (Or.inl hσ)) hK,
        Finset.sum_singleton, M.mirror_dir uCell uDir _ hσ]
      rcases hdir σ hσ with hu0 | hΦ0
      · rw [hu0]; ring
      · rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hΦ0 y hy, inner_zero_left]]
        ring
    · rw [M.incidentCells_ext (M.not_mem_intFaces_of_dir_or_neu (Or.inr hσ)) hK,
        Finset.sum_singleton, M.mirror_neu uCell uDir hσ hK,
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hΦ_neu σ hσ y hy, inner_zero_left]]
      ring
  rw [hcell_eq, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  simpa only [M.sum_volume_real_diamond_eq_volume_real] using
    M.abs_sum_face_defect_le Finset.univ uCell uDir hΦ hL hLip

/-- **Subdomain spatial discrete-to-continuous IBP defect estimate**: for an adapted mesh
`hadapt : M.IsAdaptedToSubdomains Ωsub` and an open subdomain `Ωi ⊆ Ω` matching `Ωsub i`
(disjoint from `Ωsub j` for `j ≠ i`), for any face set `S : Finset M.Face` containing precisely
the faces whose incident cells all belong to subdomain `i` (such as `M.subFaces hadapt i`), and
any globally `L`-Lipschitz `Φ ∈ C¹(ℝ^d; ℝ^d)` vanishing outside `Ωi`,
$$\left|\int_{\Omega_i} \bigl(u_{\mathcal{T}}(x)\,\mathrm{div}\,\Phi(x)
    + \langle G_{\mathcal{E}, S}(u)(x), \Phi(x) \rangle\bigr)\,\mathrm{d}x\right|
  \le 2 L \, \mathrm{size}_{\mathcal{T}} \, \sqrt{\mathrm{vol}(\Omega)} \,
      \left(\int_{\Omega_i} \|G_{\mathcal{E}, S}(u)(x)\|^2\,\mathrm{d}x\right)^{1/2}.$$ -/
theorem abs_integral_cellRecon_div_add_diamondGradOn_sub_le
    {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) {i : ι} {Ωi : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩi_eq : (Ωi : Set (EuclideanSpace ℝ (Fin d))) = Ωsub i)
    (hΩi_sub : (Ωi : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hdisj : ∀ j ≠ i, Disjoint (Ωsub j) (Ωsub i))
    {S : Finset M.Face}
    (hS_sub : ∀ σ ∈ S, ∀ K ∈ M.incidentCells σ, M.subIdx hadapt K = i)
    (hS_cover : ∀ σ : M.Face, (∀ K ∈ M.incidentCells σ, M.subIdx hadapt K = i) → σ ∈ S)
    (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖Φ x - Φ y‖ ≤ L * dist x y)
    (hΦ_out : ∀ x, x ∉ (Ωi : Set (EuclideanSpace ℝ (Fin d))) → Φ x = 0) :
    |∫ x in (Ωi : Set (EuclideanSpace ℝ (Fin d))),
        (M.cellRecon uCell x *
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
              (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) +
          ⟪M.diamondGradOn S uCell uDir x, Φ x⟫)| ≤
      2 * L * M.meshSize * Real.sqrt (volume.real Ω) *
        Real.sqrt (∫ x in (Ωi : Set (EuclideanSpace ℝ (Fin d))),
          ‖M.diamondGradOn S uCell uDir x‖ ^ 2) := by
  classical
  have hvol_Ωi : volume (Ωi : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (measure_mono hΩi_sub).trans_lt M.volume_domain_lt_top
  have hint_div : IntegrableOn (fun x ↦ M.cellRecon uCell x *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
      (Ωi : Set _) volume :=
    ((continuous_trace_fderiv hΦ).continuousOn.integrableOn_compact M.isCompact_closure_domain
        |>.mono_set (hΩi_sub.trans subset_closure)).bdd_mul
      (M.measurable_cellRecon uCell).aestronglyMeasurable
      (Eventually.of_forall (M.norm_cellRecon_le uCell))
  have hint_grad : IntegrableOn
      (fun x ↦ ⟪M.diamondGradOn S uCell uDir x, Φ x⟫) (Ωi : Set _) volume :=
    integrable_inner_of_memLp (M.memLp_diamondGradOn S uCell uDir hvol_Ωi)
      (memLp_of_continuous_on_subset_compact M.isCompact_closure_domain
        (hΩi_sub.trans subset_closure) hΦ.continuous)
  have hΩi_ae_cells : (Ωi : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      ⋃ K ∈ M.subCells hadapt i, M.cell K := by
    refine ae_eq_set.2 ⟨measure_mono_null (t := closure Ω \ ⋃ K : M.Cell, M.cell K)
        (fun x hx ↦ ⟨subset_closure (hΩi_sub hx.1), fun hmem ↦ ?_⟩)
        M.volume_closure_sdiff_iUnion_cell_eq_zero,
      by rw [sdiff_eq_empty.2 (iUnion₂_subset fun K hK ↦
        hΩi_eq.symm ▸ (M.mem_subCells_iff hadapt).1 hK ▸ M.cell_subset_subIdx hadapt K),
        measure_empty]⟩
    obtain ⟨K, hxK⟩ := mem_iUnion.1 hmem
    have hKi : M.subIdx hadapt K = i := by_contra fun hne ↦
      (hdisj _ hne).le_bot ⟨M.cell_subset_subIdx hadapt K hxK, hΩi_eq ▸ hx.1⟩
    exact hx.2 (mem_biUnion ((M.mem_subCells_iff hadapt).2 hKi) hxK)
  have hface_out_zero : ∀ σ ∉ S, ∀ y ∈ M.face σ, Φ y = 0 := fun σ hσnot y hy ↦
    hΦ_out y fun hyi ↦ by
      obtain ⟨C, hC, hCi⟩ : ∃ C ∈ M.incidentCells σ, M.subIdx hadapt C ≠ i := by
        by_contra hall; push Not at hall; exact hσnot (hS_cover σ hall)
      have hcl_sub : closure (M.cell C) ⊆ (Ωi : Set _)ᶜ :=
        closure_minimal (fun z hz hzi ↦ (hdisj _ hCi).le_bot
          ⟨M.cell_subset_subIdx hadapt C hz, hΩi_eq ▸ hzi⟩) Ωi.isOpen.isClosed_compl
      exact hcl_sub (frontier_subset_closure
        (M.frontier_cell_eq C ▸ mem_biUnion (M.mem_incidentCells_iff.1 hC) hy)) hyi
  have hcell_sum : ∫ x in (Ωi : Set _), M.cellRecon uCell x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      -∑ σ ∈ S, (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) *
        ∫ y in M.face σ, ⟪Φ y, M.outNormal (M.faceCell σ) σ⟫ ∂μHE[d - 1] := by
    rw [setIntegral_congr_set hΩi_ae_cells,
      integral_biUnion_finset (M.subCells hadapt i) (fun K _ ↦ M.measurableSet_cell K)
        (fun K _ L _ hKL ↦ M.cell_pairwise_disjoint hKL)
        (fun K hK ↦ hint_div.mono_set (hΩi_eq.symm ▸ (M.mem_subCells_iff hadapt).1 hK ▸
          M.cell_subset_subIdx hadapt K))]
    simp_rw [M.setIntegral_cell_recon_div_eq_sum uCell _ hΦ]
    have hcomm : ∑ K ∈ M.subCells hadapt i, ∑ σ ∈ M.cellFaces K,
          uCell K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] =
        ∑ σ ∈ S, ∑ K ∈ M.incidentCells σ,
          uCell K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
      calc ∑ K ∈ M.subCells hadapt i, ∑ σ ∈ M.cellFaces K,
              uCell K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1]
          = ∑ K : M.Cell, ∑ σ : M.Face,
              if K ∈ M.subCells hadapt i ∧ σ ∈ M.cellFaces K then
                uCell K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] else 0 := by
            rw [← Finset.sum_subset (Finset.subset_univ (M.subCells hadapt i))]
            · refine Finset.sum_congr rfl fun K hK ↦ ?_
              rw [← Finset.sum_filter (s := Finset.univ)]
              exact Finset.sum_congr (by ext σ; simp [hK]) fun _ _ ↦ rfl
            · intro K _ hKnot
              exact Finset.sum_eq_zero fun σ _ ↦ by simp [hKnot]
        _ = ∑ σ : M.Face, ∑ K ∈ (M.incidentCells σ).filter (fun K ↦ K ∈ M.subCells hadapt i),
              uCell K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [← Finset.sum_filter (s := Finset.univ)]
            exact Finset.sum_congr (by ext K; simp [M.mem_incidentCells_iff, and_comm])
              fun _ _ ↦ rfl
        _ = ∑ σ ∈ S, ∑ K ∈ M.incidentCells σ,
              uCell K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr (by
                ext K; simp only [Finset.mem_filter, and_iff_left_iff_imp, mem_subCells_iff]
                exact hS_sub σ hσ K) fun _ _ ↦ rfl
            · intro σ _ hσnot
              exact Finset.sum_eq_zero fun K _ ↦ by
                rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
                  rw [hface_out_zero σ hσnot y hy, inner_zero_left], mul_zero]
    rw [hcomm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases M.mem_int_or_dir_or_neu σ with hσ | hσ
    · exact M.sum_incidentCells_face_flux_int uCell uDir hσ
    · rw [M.incidentCells_ext (M.not_mem_intFaces_of_dir_or_neu hσ) (M.mem_cellFaces_faceCell σ),
        Finset.sum_singleton, setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
          have h0 : Φ y = 0 := hΦ_out y fun hyi ↦
            (hσ.elim (fun h ↦ (M.dirFaces_spec σ h).2.1 hy)
              (fun h ↦ (M.neuFaces_spec σ h).2.1 hy)).2
              (mem_interior.2 ⟨Ωi, hΩi_sub, Ωi.isOpen, hyi⟩)
          rw [h0, inner_zero_left]]
      ring
  have hG_ae_zero_out : ∀ᵐ x ∂volume, x ∉ (Ωi : Set _) →
      M.diamondGradOn S uCell uDir x = 0 := by
    have hdiam_sub : ∀ σ ∈ S, ∀ᵐ x ∂volume, x ∈ M.diamond σ → x ∈ (Ωi : Set _) := fun σ hσ ↦ by
      rw [ae_iff]
      refine measure_mono_null (t := ⋃ K ∈ M.incidentCells σ, frontier (M.cell K)) (fun x hx ↦ ?_)
        ((measure_biUnion_null_iff (M.incidentCells σ).countable_toSet).2
          fun K _ ↦ M.volume_frontier_cell_eq_zero K)
      push Not at hx; rw [M.diamond_def] at hx
      obtain ⟨K, hK, hxK⟩ := mem_iUnion₂.1 hx.1
      have hcell_sub : M.cell K ⊆ (Ωi : Set _) :=
        hΩi_eq.symm ▸ hS_sub σ hσ K hK ▸ M.cell_subset_subIdx hadapt K
      exact mem_biUnion hK ⟨M.halfDiamond_subset_closure_cell (M.mem_incidentCells_iff.1 hK) hxK,
        fun hi ↦ hx.2 (hcell_sub (interior_subset hi))⟩
    filter_upwards [(ae_ball_iff S.countable_toSet).2 hdiam_sub] with x hx hxnot
    exact Finset.sum_eq_zero fun σ hσ ↦ indicator_of_notMem (fun hmem ↦ hxnot (hx σ hσ hmem)) _
  have hΩ_meas : NullMeasurableSet Ω volume :=
    (MeasurableSet.iUnion M.measurableSet_cell).nullMeasurableSet.congr
      M.domain_ae_eq_iUnion_cell.symm
  have hrestrict_eq : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ᵐ x ∂volume, x ∉ (Ωi : Set _) → f x = 0) → ∫ x in (Ωi : Set _), f x = ∫ x in Ω, f x := by
    intro f hf
    rw [← integral_indicator Ωi.isOpen.measurableSet, ← integral_indicator₀ hΩ_meas]
    refine integral_congr_ae (hf.mono fun x hx ↦ ?_)
    by_cases hxi : x ∈ (Ωi : Set _)
    · rw [indicator_of_mem hxi, indicator_of_mem (hΩi_sub hxi)]
    · rw [indicator_of_notMem hxi]; by_cases hxΩ : x ∈ Ω <;> simp [hxΩ, hx hxi]
  have hgrad_Ω_eq_Ωi := hrestrict_eq (fun x ↦ ⟪M.diamondGradOn S uCell uDir x, Φ x⟫)
    (hG_ae_zero_out.mono fun x hx hxi ↦ by rw [hx hxi, inner_zero_left])
  have hnorm_Ω_eq_Ωi := hrestrict_eq (fun x ↦ ‖M.diamondGradOn S uCell uDir x‖ ^ 2)
    (hG_ae_zero_out.mono fun x hx hxi ↦ by rw [hx hxi]; simp)
  rw [integral_add hint_div hint_grad, hcell_sum, hgrad_Ω_eq_Ωi,
    M.setIntegral_diamondGradOn_inner_eq_sum S uCell uDir hΦ, neg_add_eq_sub,
    ← Finset.sum_sub_distrib, hnorm_Ω_eq_Ωi]
  refine (M.abs_sum_face_defect_le S uCell uDir hΦ hL hLip).trans ?_
  have hvol_le : ∑ σ ∈ S, volume.real (M.diamond σ) ≤ volume.real Ω := by
    rw [← M.sum_volume_real_diamond_eq_volume_real]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
  have h2L : 0 ≤ 2 * L * M.meshSize := mul_nonneg (mul_nonneg zero_le_two hL) M.meshSize_pos.le
  gcongr

end DiscreteIBPDefect

end AdmissibleMesh

/-! ### 2. Space-Time Weak $L^2 \to H^1$ and $L^2 \to V$ Limit Identification -/

section SpaceTimeWeakLimit

variable {d : ℕ}

private lemma exists_spatial_lipschitz_of_contDiff_compact
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖Φ (t, x) - Φ (t, y)‖ ≤ L * dist x y := by
  have hcont : Continuous (fun p ↦ ‖fderiv ℝ Φ p‖) := (hΦ.continuous_fderiv (by simp)).norm
  obtain ⟨L, hL⟩ := hcont.bounded_above_of_compact_support (hΦc.fderiv ℝ).norm
  refine ⟨max L 0, le_max_right _ _, fun t x y ↦ ?_⟩
  have hL' : ∀ p, ‖fderiv ℝ Φ p‖ ≤ max L 0 := fun p ↦
    (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hL p : ‖fderiv ℝ Φ p‖ ≤ L).trans
      (le_max_left L 0)
  have hbound := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun p _ ↦ hΦ.differentiable (by simp) p) (fun p _ ↦ hL' p)
    convex_univ (mem_univ (t, y)) (mem_univ (t, x))
  have hnorm_sub : ‖((t, x) : ℝ × EuclideanSpace ℝ (Fin d)) - (t, y)‖ = dist x y := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      max_eq_right (norm_nonneg _), dist_eq_norm]
  rwa [hnorm_sub] at hbound

private lemma memLp_spaceTime_div_restrict {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) :
    MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _))
      2 (volume.restrict (Ioo 0 T ×ˢ U)) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _)) =
      fun p ↦ ∑ i, ⟪b i, fderiv ℝ Φ p (0, b i)⟫ := by
    funext p
    have hcomp : HasFDerivAt (fun x ↦ Φ (p.1, x))
        ((fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ ℝ _)) p.2 :=
      (hΦ.differentiable (by simp) p).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    rw [hcomp.fderiv, LinearMap.trace_eq_sum_inner _ b]; rfl
  rw [heq]
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ i, ⟪b i, fderiv ℝ Φ p (0, b i)⟫) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.inner ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcpt : HasCompactSupport (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ i, ⟪b i, fderiv ℝ Φ p (0, b i)⟫) :=
    HasCompactSupport.of_support_subset_isCompact hΦc.isCompact fun p hp ↦ by
      by_contra hnot
      exact hp (by simp [fderiv_of_notMem_tsupport ℝ hnot])
  exact (hcont.memLp_of_hasCompactSupport (p := 2) hcpt).restrict _

private lemma tendsto_spaceTime_div_ibp_zero {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {c_vol : ℝ} (hc_vol : 0 ≤ c_vol)
    {hsize : ℕ → ℝ} (hsize_nn : ∀ m, 0 ≤ hsize m) (hsize_lim : Tendsto hsize atTop (𝓝 0))
    {u_seq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g_seq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_m : ∀ m, MemLp (u_seq m) 2 (volume.restrict (Ioo 0 T ×ˢ U)))
    (hg_m : ∀ m, MemLp (g_seq m) 2 (volume.restrict (Ioo 0 T ×ˢ U)))
    {C : ℝ} (hg_bdd : ∀ m, ∫ p in Ioo 0 T ×ˢ U, ‖g_seq m p‖ ^ 2 ≤ C)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hslice : ∀ (L : ℝ), 0 ≤ L → (∀ t x y, ‖Φ (t, x) - Φ (t, y)‖ ≤ L * dist x y) →
      ∀ m, ∀ t ∈ Ioo 0 T,
        |∫ x in U, (u_seq m (t, x) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            ((fderiv ℝ (fun y ↦ Φ (t, y)) x : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
          ⟪g_seq m (t, x), Φ (t, x)⟫)| ≤
        2 * L * hsize m * c_vol * Real.sqrt (∫ x in U, ‖g_seq m (t, x)‖ ^ 2)) :
    Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ U,
        (u_seq m p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            ((fderiv ℝ (fun y ↦ Φ (p.1, y)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
          ⟪g_seq m p, Φ p⟫)) atTop (𝓝 0) := by
  obtain ⟨L, hL, hLip⟩ := exists_spatial_lipschitz_of_contDiff_compact hΦ hΦc
  have hprod : (volume.restrict (Ioo 0 T ×ˢ U)) =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict U) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hdiv_Lp := memLp_spaceTime_div_restrict (T := T) (U := U) hΦ hΦc
  have hΦ_Lp : MemLp Φ 2 (volume.restrict (Ioo 0 T ×ˢ U)) :=
    (hΦ.continuous.memLp_of_hasCompactSupport (p := 2) hΦc).restrict _
  have hbound : ∀ m, |∫ p in Ioo 0 T ×ˢ U,
      (u_seq m p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          ((fderiv ℝ (fun y ↦ Φ (p.1, y)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
        ⟪g_seq m p, Φ p⟫)| ≤
      2 * L * hsize m * c_vol * (volume.real (Ioo 0 T) + C) := fun m ↦ by
    have hint_sum : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        u_seq m p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          ((fderiv ℝ (fun y ↦ Φ (p.1, y)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
        ⟪g_seq m p, Φ p⟫) ((volume.restrict (Ioo 0 T)).prod (volume.restrict U)) :=
      hprod ▸ ((hu_m m).integrable_mul hdiv_Lp).add (integrable_inner_of_memLp (hg_m m) hΦ_Lp)
    have hsq_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖g_seq m p‖ ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict U)) :=
      hprod ▸ integrable_norm_sq_of_memLp (hg_m m)
    have hdom_int : Integrable (fun t : ℝ ↦
        2 * L * hsize m * c_vol * (1 + ∫ x in U, ‖g_seq m (t, x)‖ ^ 2))
        (volume.restrict (Ioo 0 T)) :=
      ((integrableOn_const measure_Ioo_lt_top.ne).add hsq_int.integral_prod_left).const_mul _
    rw [hprod, integral_prod _ hint_sum]
    calc |∫ t in Ioo 0 T, ∫ x in U, _|
        ≤ ∫ t in Ioo 0 T, |∫ x in U, _| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioo 0 T, 2 * L * hsize m * c_vol * (1 + ∫ x in U, ‖g_seq m (t, x)‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hdom_int
            ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun t ht ↦ ?_)
          have hsqrt_le : Real.sqrt (∫ x in U, ‖g_seq m (t, x)‖ ^ 2) ≤
              1 + ∫ x in U, ‖g_seq m (t, x)‖ ^ 2 := by
            set a := ∫ x in U, ‖g_seq m (t, x)‖ ^ 2
            have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
            rcases le_total a 1 with hle | hge
            · linarith [Real.sqrt_le_one.2 hle]
            · calc Real.sqrt a ≤ Real.sqrt (a * a) := Real.sqrt_le_sqrt (by nlinarith)
                _ = a := Real.sqrt_mul_self ha
                _ ≤ 1 + a := by linarith
          exact (hslice L hL hLip m t ht).trans
            (mul_le_mul_of_nonneg_left hsqrt_le (by have := hsize_nn m; positivity))
      _ = 2 * L * hsize m * c_vol *
            (volume.real (Ioo 0 T) + ∫ p in Ioo 0 T ×ˢ U, ‖g_seq m p‖ ^ 2) := by
          rw [integral_const_mul,
            integral_add (integrableOn_const measure_Ioo_lt_top.ne) hsq_int.integral_prod_left,
            setIntegral_const, smul_eq_mul, mul_one, ← integral_prod _ hsq_int, ← hprod]
      _ ≤ 2 * L * hsize m * c_vol * (volume.real (Ioo 0 T) + C) := by
          have := hsize_nn m; gcongr; exact hg_bdd m
  have hlim : Tendsto (fun m ↦ 2 * L * hsize m * c_vol * (volume.real (Ioo 0 T) + C))
      atTop (𝓝 0) := by
    simpa [mul_zero, zero_mul] using
      (((hsize_lim.const_mul (2 * L)).mul_const c_vol).mul_const (volume.real (Ioo 0 T) + C))
  exact squeeze_zero_norm' (Eventually.of_forall fun m ↦ by
    simpa [Real.norm_eq_abs] using hbound m) hlim

private lemma lineDeriv_eq_trace_smul_const {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (v : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((fderiv ℝ (fun x ↦ φ (p.1, x) • v) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) =
      lineDeriv ℝ φ p (0, v) := by
  have hfd : HasFDerivAt (fun x ↦ φ (p.1, x))
      ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ _)) p.2 :=
    (hφ.differentiable (by simp) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  rw [TauCeti.trace_fderiv_smul_const hfd.differentiableAt v, hfd.fderiv,
    (hφ.differentiable (by simp) p).lineDeriv_eq_fderiv]; rfl

/-- **Global weak $L^2 \to H^1$ identification for TPFA diamond gradients**:
given a sequence of admissible meshes `M m` on `(Ω, ΓD, ΓN)` with `(M m).meshSize → 0` and
time-dependent discrete fields `(uCell m, uDir m)` whose cell reconstructions converge weakly in
`L²(Q_T)` to `u` and whose diamond gradients are uniformly bounded in `L²(Q_T)^d` and converge
weakly in `L²(Q_T)^d` to `g`, the limit pair satisfies `HasSpaceTimeWeakGrad T Ω u g`. -/
theorem hasSpaceTimeWeakGrad_of_tendsto_diamondGrad {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {M : ℕ → AdmissibleMesh d (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN}
    (hsize : Tendsto (fun m ↦ (M m).meshSize) atTop (𝓝 0))
    {uCell : ∀ m, ℝ → (M m).Cell → ℝ} {uDir : ∀ m, ℝ → (M m).Face → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hu_m : ∀ m, MemLp (fun p ↦ (M m).cellRecon (uCell m p.1) p.2) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hg_m : ∀ m, MemLp (fun p ↦ (M m).diamondGrad (uCell m p.1) (uDir m p.1) p.2) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {C : ℝ} (hg_bdd : ∀ m, ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖(M m).diamondGrad (uCell m p.1) (uDir m p.1) p.2‖ ^ 2 ≤ C)
    (hu_weak : ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ψ p * (M m).cellRecon (uCell m p.1) p.2) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ p * u p)))
    (hg_weak : ∀ (Ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemLp Ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(M m).diamondGrad (uCell m p.1) (uDir m p.1) p.2, Ψ p⟫) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪g p, Ψ p⟫))) :
    HasSpaceTimeWeakGrad T Ω u g := by
  refine hasSpaceTimeWeakGrad_of_tendsto_weak hu hg hu_m hg_m hu_weak hg_weak
    fun φ hφ hφc hφs v ↦ ?_
  let Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun p ↦ φ p • v
  have hΦ : ContDiff ℝ ∞ Φ := hφ.smul contDiff_const
  have hΦc : HasCompactSupport Φ := hφc.smul_right
  have hΦ_fr : ∀ t x, x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → Φ (t, x) = 0 :=
    fun t x hfr ↦ by
      have hnot : (t, x) ∉ tsupport φ := fun hts ↦
        hfr.2 (mem_interior_iff_mem_nhds.2 (Ω.isOpen.mem_nhds (hφs hts).2))
      simp [Φ, image_eq_zero_of_notMem_tsupport hnot]
  have hlim := tendsto_spaceTime_div_ibp_zero (U := (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Real.sqrt_nonneg (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (fun m ↦ (M m).meshSize_pos.le) hsize hu_m hg_m hg_bdd hΦ hΦc
    fun L hL hLip m t _ ↦ by
      have hΦt : ContDiff ℝ 1 (fun y ↦ Φ (t, y)) :=
        (hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      exact (M m).abs_integral_cellRecon_div_add_diamondGrad_le (uCell m t) (uDir m t)
        hΦt hL (hLip t)
        (fun σ hσ y hy ↦ hΦ_fr t y (((M m).neuFaces_spec σ hσ).2.1 hy))
        (fun σ hσ ↦ Or.inr fun y hy ↦ hΦ_fr t y (((M m).dirFaces_spec σ hσ).2.1 hy))
  refine hlim.congr fun m ↦ ?_
  congr 1; funext p; dsimp only [Φ]
  rw [lineDeriv_eq_trace_smul_const hφ v p, real_inner_smul_right]; ring

/-- **Subdomain weak $L^2 \to H^1$ identification for TPFA diamond gradients**:
for a sequence of adapted meshes `(M m, hadapt m)` with `(M m).meshSize → 0`, an open subdomain
`Ωi ⊆ Ω` matching `Ωsub i` (disjoint from `Ωsub j` for `j ≠ i`), and face sets `S m` containing
precisely the faces whose incident cells all lie in subdomain `i`, if cell reconstructions
converge weakly in `L²((0, T) × Ωi)` to `u` and the diamond gradients `diamondGradOn (S m)` are
uniformly bounded and converge weakly in `L²((0, T) × Ωi)^d` to `g`, then
`HasSpaceTimeWeakGrad T Ωi u g`. -/
theorem hasSpaceTimeWeakGrad_of_tendsto_diamondGradOn_sub {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    {i : ι} {Ωi : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩi_eq : (Ωi : Set (EuclideanSpace ℝ (Fin d))) = Ωsub i)
    (hΩi_sub : (Ωi : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hdisj : ∀ j ≠ i, Disjoint (Ωsub j) (Ωsub i))
    {M : ℕ → AdmissibleMesh d Ω ΓD ΓN}
    (hadapt : ∀ m, (M m).IsAdaptedToSubdomains Ωsub)
    {S : ∀ m, Finset (M m).Face}
    (hS_sub : ∀ m, ∀ σ ∈ S m, ∀ K ∈ (M m).incidentCells σ, (M m).subIdx (hadapt m) K = i)
    (hS_cover : ∀ m (σ : (M m).Face),
      (∀ K ∈ (M m).incidentCells σ, (M m).subIdx (hadapt m) K = i) → σ ∈ S m)
    (hsize : Tendsto (fun m ↦ (M m).meshSize) atTop (𝓝 0))
    {uCell : ∀ m, ℝ → (M m).Cell → ℝ} {uDir : ∀ m, ℝ → (M m).Face → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))))))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))))))
    (hu_m : ∀ m, MemLp (fun p ↦ (M m).cellRecon (uCell m p.1) p.2) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))))))
    (hg_m : ∀ m, MemLp (fun p ↦ (M m).diamondGradOn (S m) (uCell m p.1) (uDir m p.1) p.2) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))))))
    {C : ℝ} (hg_bdd : ∀ m, ∫ p in Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))),
      ‖(M m).diamondGradOn (S m) (uCell m p.1) (uDir m p.1) p.2‖ ^ 2 ≤ C)
    (hu_weak : ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))),
          ψ p * (M m).cellRecon (uCell m p.1) p.2) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))), ψ p * u p)))
    (hg_weak : ∀ (Ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemLp Ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(M m).diamondGradOn (S m) (uCell m p.1) (uDir m p.1) p.2, Ψ p⟫) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ωi : Set (EuclideanSpace ℝ (Fin d))), ⟪g p, Ψ p⟫))) :
    HasSpaceTimeWeakGrad T Ωi u g := by
  refine hasSpaceTimeWeakGrad_of_tendsto_weak hu hg hu_m hg_m hu_weak hg_weak
    fun φ hφ hφc hφs v ↦ ?_
  let Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun p ↦ φ p • v
  have hΦ : ContDiff ℝ ∞ Φ := hφ.smul contDiff_const
  have hΦc : HasCompactSupport Φ := hφc.smul_right
  have hΦ_out : ∀ t x, x ∉ (Ωi : Set (EuclideanSpace ℝ (Fin d))) → Φ (t, x) = 0 :=
    fun t x hnot ↦ by
      have hnot' : (t, x) ∉ tsupport φ := fun hts ↦ hnot (hφs hts).2
      simp [Φ, image_eq_zero_of_notMem_tsupport hnot']
  have hlim := tendsto_spaceTime_div_ibp_zero (U := (Ωi : Set (EuclideanSpace ℝ (Fin d))))
    (Real.sqrt_nonneg (volume.real Ω))
    (fun m ↦ (M m).meshSize_pos.le) hsize hu_m hg_m hg_bdd hΦ hΦc
    fun L hL hLip m t _ ↦ by
      have hΦt : ContDiff ℝ 1 (fun y ↦ Φ (t, y)) :=
        (hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      exact (M m).abs_integral_cellRecon_div_add_diamondGradOn_sub_le (hadapt m) hΩi_eq hΩi_sub
        hdisj (hS_sub m) (hS_cover m) (uCell m t) (uDir m t) hΦt hL (hLip t) (hΦ_out t)
  refine hlim.congr fun m ↦ ?_
  congr 1; funext p; dsimp only [Φ]
  rw [lineDeriv_eq_trace_smul_const hφ v p, real_inner_smul_right]; ring

/-- **Mixed-Dirichlet boundary-trace weak $L^2 \to V$ identification**:
on a bounded Lipschitz domain `Ω` with open neighborhood `U` satisfying `Ω ≤ U`, `ΓD ⊆ U`, and
`Disjoint U (closure ΓN)`, if a sequence of admissible TPFA meshes `M m` has
`(M m).meshSize → 0`, homogeneous Dirichlet traces `uDir m t σ = 0` on `(M m).dirFaces`,
cell reconstructions converging weakly in `L²(Q_T)` to `u`, and diamond gradients uniformly
bounded and converging weakly in `L²(Q_T)^d` to `g`, then `MemBochnerL2V hd hΩ ΓD T u`. -/
theorem memBochnerL2V_of_tendsto_diamondGrad_zeroDir {hd : 0 < d} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩU : Ω ≤ U) (hΓU : ΓD ⊆ U) (hU_neu : Disjoint (U : Set _) (closure ΓN))
    {M : ℕ → AdmissibleMesh d (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN}
    (hsize : Tendsto (fun m ↦ (M m).meshSize) atTop (𝓝 0))
    {uCell : ∀ m, ℝ → (M m).Cell → ℝ} {uDir : ∀ m, ℝ → (M m).Face → ℝ}
    (huDir : ∀ m t, ∀ σ ∈ (M m).dirFaces, uDir m t σ = 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hu_m : ∀ m, MemLp (fun p ↦ (M m).cellRecon (uCell m p.1) p.2) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hg_m : ∀ m, MemLp (fun p ↦ (M m).diamondGrad (uCell m p.1) (uDir m p.1) p.2) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {C : ℝ} (hg_bdd : ∀ m, ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖(M m).diamondGrad (uCell m p.1) (uDir m p.1) p.2‖ ^ 2 ≤ C)
    (hu_weak : ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ψ p * (M m).cellRecon (uCell m p.1) p.2) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ p * u p)))
    (hg_weak : ∀ (Ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemLp Ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪(M m).diamondGrad (uCell m p.1) (uDir m p.1) p.2, Ψ p⟫) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪g p, Ψ p⟫))) :
    MemBochnerL2V hd hΩ ΓD T u := by
  have hgrad : HasSpaceTimeWeakGrad T Ω u g :=
    hasSpaceTimeWeakGrad_of_tendsto_diamondGrad hsize hu hg hu_m hg_m hg_bdd hu_weak hg_weak
  refine memBochnerL2V_of_div_ibp hΩ hΩU hΓU hgrad fun Φ hΦ hΦc hΦs ↦ ?_
  have hdiv_Lp := memLp_spaceTime_div_restrict (T := T) (U := (Ω : Set _)) hΦ hΦc
  have hΦ_Lp : MemLp Φ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    (hΦ.continuous.memLp_of_hasCompactSupport (p := 2) hΦc).restrict _
  have hlim_zero := tendsto_spaceTime_div_ibp_zero (U := (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Real.sqrt_nonneg (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (fun m ↦ (M m).meshSize_pos.le) hsize hu_m hg_m hg_bdd hΦ hΦc
    fun L hL hLip m t _ ↦ by
      have hΦt : ContDiff ℝ 1 (fun y ↦ Φ (t, y)) :=
        (hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      refine (M m).abs_integral_cellRecon_div_add_diamondGrad_le (uCell m t) (uDir m t)
        hΦt hL (hLip t) (fun σ hσ y hy ↦ ?_) (fun σ hσ ↦ Or.inl (huDir m t σ hσ))
      have hnot : (t, y) ∉ tsupport Φ := fun hts ↦
        hU_neu.le_bot ⟨(hΦs hts).2, ((M m).neuFaces_spec σ hσ).2.2 hy⟩
      exact image_eq_zero_of_notMem_tsupport hnot
  have hlim_weak : Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((M m).cellRecon (uCell m p.1) p.2 *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
        ⟪(M m).diamondGrad (uCell m p.1) (uDir m p.1) p.2, Φ p⟫)) atTop
      (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (u p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
          ⟪g p, Φ p⟫))) := by
    have hadd := (hu_weak _ hdiv_Lp).add (hg_weak Φ hΦ_Lp)
    have hsum_int : ∀ {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
        {G : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        MemLp w 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
        MemLp G 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
        (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
              ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) * w p) +
          (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪G p, Φ p⟫) =
        ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (w p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
              ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
            ⟪G p, Φ p⟫) := fun {w G} hw hG ↦ by
      have hi1 : Integrable (fun p ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) * w p)
          (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
        hdiv_Lp.integrable_mul hw
      rw [← integral_add hi1 (integrable_inner_of_memLp hG hΦ_Lp)]
      congr 1; funext p; ring
    rw [hsum_int hu hg] at hadd
    exact hadd.congr fun m ↦ hsum_int (hu_m m) (hg_m m)
  exact tendsto_nhds_unique hlim_weak hlim_zero

end SpaceTimeWeakLimit

/-! ### 3. Concrete 2D Cartesian Grid Nontrivial Witnesses -/

section Witnesses

/-- **Positive `[Nontrivial]` witness**: on the 2D non-uniform mixed-boundary mesh
`cartesianWitness2D.toAdmissibleMesh`, a non-constant discrete cell field with zero Dirichlet
trace has strictly positive diamond-gradient `L²` norm squared. -/
private theorem diamondGrad_cartesianWitness2D_norm_sq_pos :
    let M := cartesianWitness2D.toAdmissibleMesh
    ∃ (uCell : M.Cell → ℝ) (uDir : M.Face → ℝ),
      0 < ∫ x in cartesianWitness2D.domain, ‖M.diamondGrad uCell uDir x‖ ^ 2 := by
  let M := cartesianWitness2D.toAdmissibleMesh
  let uCell : M.Cell → ℝ := fun _ ↦ 1
  let uDir : M.Face → ℝ := fun _ ↦ 0
  refine ⟨uCell, uDir, ?_⟩
  rw [M.setIntegral_norm_sq_diamondGrad uCell uDir]
  refine mul_pos (by norm_num) ?_
  let σ₀ : M.Face := ⟨0, ⟨0, by decide⟩, fun _ _ ↦ (0 : Fin 2)⟩
  have hσ₀_dir : σ₀ ∈ M.dirFaces :=
    (@Finset.mem_filter _ _ cartesianWitness2D.instDecidablePredIsDirFace _ _).2
      ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  have hterm_pos : 0 < M.transmissivity σ₀ *
      (M.mirror uCell uDir (M.faceCell σ₀) σ₀ - uCell (M.faceCell σ₀)) ^ 2 := by
    rw [M.mirror_dir uCell uDir _ hσ₀_dir]
    simpa [uDir, uCell] using M.transmissivity_pos σ₀
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
    (f := fun σ : M.Face ↦ M.transmissivity σ *
      (M.mirror uCell uDir (M.faceCell σ) σ - uCell (M.faceCell σ)) ^ 2)
    (fun σ _ ↦ mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _)) (Finset.mem_univ σ₀))

/-- **Zero-constant witness**: on `cartesianWitness2D.toAdmissibleMesh`, every constant field
`(fun _ ↦ c, fun _ ↦ c)` has identically zero diamond gradient and zero `L²` norm squared. -/
private theorem diamondGrad_cartesianWitness2D_const_zero (c : ℝ) :
    let M := cartesianWitness2D.toAdmissibleMesh
    (∀ x, M.diamondGrad (fun _ ↦ c) (fun _ ↦ c) x = 0) ∧
    ∫ x in cartesianWitness2D.domain, ‖M.diamondGrad (fun _ ↦ c) (fun _ ↦ c) x‖ ^ 2 = 0 := by
  intro M
  have hzero : ∀ x, M.diamondGrad (fun _ ↦ c) (fun _ ↦ c) x = 0 := fun x ↦ by
    rw [M.diamondGrad_def, M.diamondGradOn_const]
  exact ⟨hzero, by simp_rw [hzero, norm_zero, zero_pow two_ne_zero, integral_zero]⟩

/-- **Affine exactness witness**: on `cartesianWitness2D.toAdmissibleMesh`, the Droniou--Eymard
rank-1 gradient reconstruction of the coordinate function `φ(x) = x 0` reproduces the exact
constant unit vector `EuclideanSpace.single 0 1` on every face. -/
private theorem rankOneGrad_cartesianWitness2D_coord_exact :
    let M := cartesianWitness2D.toAdmissibleMesh
    ∀ σ : M.Face, M.rankOneGradVec (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) σ =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  intro M σ
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
      fun x ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫ + 0 := by
    funext x; simp [EuclideanSpace.inner_single_left]
  rw [hfun]
  exact M.rankOneGradVec_affine (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 σ

end Witnesses

end PaperLib.NumericalAnalysis.TPFA
