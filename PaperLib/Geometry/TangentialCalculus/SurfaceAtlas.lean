/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.TangentialCalculus.SurfacePatch
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Finite `C²` Oriented Surface Atlases and Unconditional Surface Divergence Theorem

This module builds finite `C²` oriented surface atlases (`C2SurfaceAtlas` and the mixin predicate
`IsCompactOrientedC2Surface`) over `Fin 3 → ℝ` equipped with `euclideanSurfaceMeasure` (`μHE[2]`)
and `euclideanCurveMeasure` (`μHE[1]`), proves the single-box parameter-flux divergence identity,
provides canonical single-patch and periodic-seam (cylindrical/annular) atlas constructors, and
establishes the unconditional curved surface divergence theorem for ambient vector fields, general
second-order tensor fields, and in-plane tensor fields.

## Main declarations

* `TangentialCalculus.patch_div_integral_eq_curv_add_side_integrals`: curved surface patch
  divergence identity reducing the `μHE[2]` integral of `div_Γ q` to the mean-curvature normal
  integral plus the four 1D parameter-side conormal flux integrals.
* `TangentialCalculus.C2SurfaceAtlas`, `TangentialCalculus.IsCompactOrientedC2Surface`:
  finite regular `C²` rectangular patch atlas with paired internal seams and injective outward-
  oriented boundary sides, and its `Prop`-valued mixin carrier.
* `TangentialCalculus.C2SurfaceAtlas.singlePatch`,
  `TangentialCalculus.isCompactOrientedC2Surface_singlePatch`: single embedded `C²` patch with four
  boundary edges (smooth graphs, open cylinder/sphere patches).
* `TangentialCalculus.C2SurfaceAtlas.periodic0Patch`,
  `TangentialCalculus.isCompactOrientedC2Surface_periodic0Patch`: `ξ₀`-periodic `C²` patch whose
  seam `ξ₀ = a 0` and `ξ₀ = b 0` cancels and whose boundary consists of `ξ₁ = a 1` and `ξ₁ = b 1`
  (closed circular cylinders, flower-shaped shells).
* `TangentialCalculus.surfaceDivTheorem_vec`,
  `TangentialCalculus.surfaceDivTheorem_tensor`,
  `TangentialCalculus.surfaceDivTheorem_inPlaneTensor`: unconditional curved surface divergence
  theorems with respect to `euclideanSurfaceMeasure` and `euclideanCurveMeasure`.
-/

@[expose] public section

open Function Matrix MeasureTheory Measure Set WithLp
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace TangentialCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Single-patch parameter-flux divergence identity -/

section SinglePatchDivergence

private def ofLp3CLM' : ℝ³ →L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private def toLp2CLM' : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma box_face_integrals_eq_side_conormal_flux
    {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ} {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hle : a ≤ b) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ1 : ContDiffOn ℝ 1 σ U) (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0) :
    (∑ α : Fin 2,
      ((∫ x in Icc (a ∘ α.succAbove) (b ∘ α.succAbove),
          pullbackAreaFlux σ q (toLp 2 (α.insertNth (b α) x)) α) -
        ∫ x in Icc (a ∘ α.succAbove) (b ∘ α.succAbove),
          pullbackAreaFlux σ q (toLp 2 (α.insertNth (a α) x)) α)) =
    ∑ s : Fin 4,
      ∫ t in Ioo (boxSideLower a s) (boxSideUpper b s),
        dotProduct (q (σ (boxSideParam a b s t)).ofLp)
          (boxSideConormal σ s (boxSideParam a b s t)) *
        ‖deriv (fun τ ↦ σ (boxSideParam a b s τ)) t‖ := by
  let F : Fin 2 → (Fin 2 → ℝ) → ℝ := fun α r ↦ pullbackAreaFlux σ q (toLp 2 r) α
  have hface1 : ∀ (c₀ d₀ : Fin 1 → ℝ) (g : (Fin 1 → ℝ) → ℝ),
      (∫ x in Icc c₀ d₀, g x) = ∫ t in Ioo (c₀ 0) (d₀ 0), g (fun _ ↦ t) := fun c₀ d₀ g ↦ by
    have h1 : (∫ x in Icc c₀ d₀, g x) = ∫ t in Icc (c₀ 0) (d₀ 0), g (fun _ ↦ t) := by
      convert! (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) g (Icc c₀ d₀)).symm
      exact ((OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc c₀ d₀).symm
    rw [h1, setIntegral_congr_set Ioo_ae_eq_Icc]
  have hs0 : (∫ t in Ioo (a 1) (b 1), F 0 (Fin.insertNth 0 (b 0) fun _ ↦ t)) =
      ∫ t in Ioo (boxSideLower a 0) (boxSideUpper b 0),
        dotProduct (q (σ (boxSideParam a b 0 t)).ofLp)
          (boxSideConormal σ 0 (boxSideParam a b 0 t)) *
        ‖deriv (fun τ ↦ σ (boxSideParam a b 0 τ)) t‖ := by
    rw [boxSideLower_zero, boxSideUpper_zero]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hξ_mem : boxSideParam a b 0 t ∈ U :=
      hsub (boxSideParam_mem_closedParamBox hle 0 (Ioo_subset_Icc_self ht))
    have hd_σ := (hσ1.contDiffAt (hU.mem_nhds hξ_mem)).differentiableAt one_ne_zero
    have hpt : toLp 2 (Fin.insertNth 0 (b 0) fun _ : Fin 1 ↦ t) = boxSideParam a b 0 t := by
      ext k; fin_cases k <;> rfl
    change pullbackAreaFlux σ q (toLp 2 (Fin.insertNth 0 (b 0) fun _ : Fin 1 ↦ t)) 0 = _
    rw [hpt]; exact (boxSide_conormal_flux_eq 0 hd_σ (hnc _ hξ_mem) q).symm
  have hs1 : -(∫ t in Ioo (a 1) (b 1), F 0 (Fin.insertNth 0 (a 0) fun _ ↦ t)) =
      ∫ t in Ioo (boxSideLower a 1) (boxSideUpper b 1),
        dotProduct (q (σ (boxSideParam a b 1 t)).ofLp)
          (boxSideConormal σ 1 (boxSideParam a b 1 t)) *
        ‖deriv (fun τ ↦ σ (boxSideParam a b 1 τ)) t‖ := by
    rw [boxSideLower_one, boxSideUpper_one, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hξ_mem : boxSideParam a b 1 t ∈ U :=
      hsub (boxSideParam_mem_closedParamBox hle 1 (Ioo_subset_Icc_self ht))
    have hd_σ := (hσ1.contDiffAt (hU.mem_nhds hξ_mem)).differentiableAt one_ne_zero
    have hpt : toLp 2 (Fin.insertNth 0 (a 0) fun _ : Fin 1 ↦ t) = boxSideParam a b 1 t := by
      ext k; fin_cases k <;> rfl
    change -(pullbackAreaFlux σ q (toLp 2 (Fin.insertNth 0 (a 0) fun _ : Fin 1 ↦ t)) 0) = _
    rw [hpt]; exact (boxSide_conormal_flux_eq 1 hd_σ (hnc _ hξ_mem) q).symm
  have hs2 : (∫ t in Ioo (a 0) (b 0), F 1 (Fin.insertNth 1 (b 1) fun _ ↦ t)) =
      ∫ t in Ioo (boxSideLower a 2) (boxSideUpper b 2),
        dotProduct (q (σ (boxSideParam a b 2 t)).ofLp)
          (boxSideConormal σ 2 (boxSideParam a b 2 t)) *
        ‖deriv (fun τ ↦ σ (boxSideParam a b 2 τ)) t‖ := by
    rw [boxSideLower_two, boxSideUpper_two]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hξ_mem : boxSideParam a b 2 t ∈ U :=
      hsub (boxSideParam_mem_closedParamBox hle 2 (Ioo_subset_Icc_self ht))
    have hd_σ := (hσ1.contDiffAt (hU.mem_nhds hξ_mem)).differentiableAt one_ne_zero
    have hpt : toLp 2 (Fin.insertNth 1 (b 1) fun _ : Fin 1 ↦ t) = boxSideParam a b 2 t := by
      ext k; fin_cases k <;> rfl
    change pullbackAreaFlux σ q (toLp 2 (Fin.insertNth 1 (b 1) fun _ : Fin 1 ↦ t)) 1 = _
    rw [hpt]; exact (boxSide_conormal_flux_eq 2 hd_σ (hnc _ hξ_mem) q).symm
  have hs3 : -(∫ t in Ioo (a 0) (b 0), F 1 (Fin.insertNth 1 (a 1) fun _ ↦ t)) =
      ∫ t in Ioo (boxSideLower a 3) (boxSideUpper b 3),
        dotProduct (q (σ (boxSideParam a b 3 t)).ofLp)
          (boxSideConormal σ 3 (boxSideParam a b 3 t)) *
        ‖deriv (fun τ ↦ σ (boxSideParam a b 3 τ)) t‖ := by
    rw [boxSideLower_three, boxSideUpper_three, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hξ_mem : boxSideParam a b 3 t ∈ U :=
      hsub (boxSideParam_mem_closedParamBox hle 3 (Ioo_subset_Icc_self ht))
    have hd_σ := (hσ1.contDiffAt (hU.mem_nhds hξ_mem)).differentiableAt one_ne_zero
    have hpt : toLp 2 (Fin.insertNth 1 (a 1) fun _ : Fin 1 ↦ t) = boxSideParam a b 3 t := by
      ext k; fin_cases k <;> rfl
    change -(pullbackAreaFlux σ q (toLp 2 (Fin.insertNth 1 (a 1) fun _ : Fin 1 ↦ t)) 1) = _
    rw [hpt]; exact (boxSide_conormal_flux_eq 3 hd_σ (hnc _ hξ_mem) q).symm
  have hsucc10 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
  have hsucc00 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_four]
  simp only [hface1, Function.comp_apply, hsucc00, hsucc10, sub_eq_add_neg, F] at hs0 hs1 hs2 hs3 ⊢
  rw [hs0, hs1, hs2, hs3]; ring

/-- **Curved surface patch parameter-flux divergence identity**: on a `C²` regular patch
`σ : ℝ² → ℝ³` over `U ⊇ closedParamBox a b` that is injective on `openParamBox a b`, the `μHE[2]`
surface integral of `div_Γ q` over `σ '' closedParamBox a b` equals the mean-curvature normal
integral plus the sum of the four 1D parameter-side conormal flux integrals. -/
theorem patch_div_integral_eq_curv_add_side_integrals
    {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hle : a ≤ b) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj : InjOn σ (openParamBox a b))
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp)
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hq_cont : ContinuousOn q (WithLp.ofLp '' (σ '' closedParamBox a b)))
    (hq_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ q (σ ξ).ofLp)
    (hint_div : IntegrableOn (fun y : ℝ³ ↦ vecSurfaceDiv (nField y.ofLp) q y.ofLp)
      (σ '' closedParamBox a b) μHE[2])
    (hint_curv : IntegrableOn
      (fun y : ℝ³ ↦ meanCurvature nField y.ofLp * dotProduct (q y.ofLp) (nField y.ofLp))
      (σ '' closedParamBox a b) μHE[2]) :
    (∫ y in σ '' closedParamBox a b,
        vecSurfaceDiv (nField y.ofLp) q y.ofLp ∂(μHE[2] : Measure ℝ³)) =
      (∫ y in σ '' closedParamBox a b,
          meanCurvature nField y.ofLp * dotProduct (q y.ofLp) (nField y.ofLp)
          ∂(μHE[2] : Measure ℝ³)) +
        ∑ s : Fin 4,
          ∫ t in Ioo (boxSideLower a s) (boxSideUpper b s),
            dotProduct (q (σ (boxSideParam a b s t)).ofLp)
              (boxSideConormal σ s (boxSideParam a b s t)) *
            ‖deriv (fun τ ↦ σ (boxSideParam a b s τ)) t‖ := by
  have hσ1 : ContDiffOn ℝ 1 σ U := hσ.of_le (by norm_num)
  have hae : (σ '' openParamBox a b : Set ℝ³) =ᵐ[μHE[2]] (σ '' closedParamBox a b : Set ℝ³) :=
    image_openParamBox_ae_eq_closedParamBox hU hsub hσ1 hle
  have hdiff_open : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ σ ξ := fun ξ hξ ↦
    (hσ1.contDiffAt (hU.mem_nhds
      (hsub (openParamBox_subset_closedParamBox a b hξ)))).differentiableAt one_ne_zero
  have hreg_open : ∀ ξ ∈ openParamBox a b, ParametricSurface.surfaceAreaElement σ ξ ≠ 0 :=
    fun ξ hξ ↦ (ParametricSurface.surfaceAreaElement_ne_zero_iff σ ξ).mpr
      (hnc ξ (hsub (openParamBox_subset_closedParamBox a b hξ)))
  have hlhs :
      (∫ y in σ '' closedParamBox a b,
          vecSurfaceDiv (nField y.ofLp) q y.ofLp ∂(μHE[2] : Measure ℝ³)) =
        ∫ ξ in openParamBox a b,
          vecSurfaceDiv (nField (σ ξ).ofLp) q (σ ξ).ofLp *
            ParametricSurface.surfaceAreaElement σ ξ := by
    rw [← setIntegral_congr_set hae,
      ParametricSurface.integral_image_eq_integral_mul_surfaceAreaElement
        (measurableSet_openParamBox a b) hdiff_open hreg_open hinj]
  have hcurv :
      (∫ y in σ '' closedParamBox a b,
          meanCurvature nField y.ofLp * dotProduct (q y.ofLp) (nField y.ofLp)
          ∂(μHE[2] : Measure ℝ³)) =
        ∫ ξ in openParamBox a b,
          (meanCurvature nField (σ ξ).ofLp * dotProduct (q (σ ξ).ofLp) (nField (σ ξ).ofLp)) *
            ParametricSurface.surfaceAreaElement σ ξ := by
    rw [← setIntegral_congr_set hae,
      ParametricSurface.integral_image_eq_integral_mul_surfaceAreaElement
        (measurableSet_openParamBox a b) hdiff_open hreg_open hinj]
  have hint_div_pull : IntegrableOn
      (fun ξ ↦ vecSurfaceDiv (nField (σ ξ).ofLp) q (σ ξ).ofLp *
        ParametricSurface.surfaceAreaElement σ ξ) (openParamBox a b) :=
    (ParametricSurface.integrableOn_image_iff_integrableOn_mul_surfaceAreaElement
      (measurableSet_openParamBox a b) hdiff_open hreg_open hinj
      (fun y : ℝ³ ↦ vecSurfaceDiv (nField y.ofLp) q y.ofLp)).mp (hint_div.congr_set_ae hae)
  have hint_curv_pull : IntegrableOn
      (fun ξ ↦ (meanCurvature nField (σ ξ).ofLp * dotProduct (q (σ ξ).ofLp) (nField (σ ξ).ofLp)) *
        ParametricSurface.surfaceAreaElement σ ξ) (openParamBox a b) :=
    (ParametricSurface.integrableOn_image_iff_integrableOn_mul_surfaceAreaElement
      (measurableSet_openParamBox a b) hdiff_open hreg_open hinj
      (fun y : ℝ³ ↦ meanCurvature nField y.ofLp * dotProduct (q y.ofLp) (nField y.ofLp))).mp
      (hint_curv.congr_set_ae hae)
  let eL : (Fin 2 → ℝ) → ℝ² := WithLp.toLp 2
  have heL_mp : MeasurePreserving eL volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have heL_emb : MeasurableEmbedding eL :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
      |>.toHomeomorph.measurableEmbedding
  have hpre_open : eL ⁻¹' openParamBox a b = Set.pi univ fun α : Fin 2 ↦ Ioo (a α) (b α) := by
    ext r; simp [eL, openParamBox_def, Fin.forall_fin_two]
  have hpre_closed : eL ⁻¹' closedParamBox a b = Icc a b := by
    ext r; simp only [mem_preimage, eL, closedParamBox_def, mem_ofPred_eq, mem_Icc, Pi.le_def,
      Fin.forall_fin_two]; tauto
  have hIoo_ae_Icc : (Set.pi univ fun α : Fin 2 ↦ Ioo (a α) (b α)) =ᵐ[volume] Icc a b := by
    rw [volume_pi]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  let F : Fin 2 → (Fin 2 → ℝ) → ℝ := fun α r ↦ pullbackAreaFlux σ q (toLp 2 r) α
  let F' : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun α r ↦ fderiv ℝ (F α) r
  have hF_cont : ∀ α : Fin 2, ContinuousOn (F α) (Icc a b) := fun α ↦
    (continuousOn_pullbackAreaFlux hU hsub hσ1 hnc hq_cont α).comp
      toLp2CLM'.continuous.continuousOn fun r hr ↦ by rw [← hpre_closed] at hr; exact hr
  have hF_diff : ∀ r ∈ (Set.pi univ fun α : Fin 2 ↦ Ioo (a α) (b α)) \ (∅ : Set (Fin 2 → ℝ)),
      ∀ α : Fin 2, HasFDerivAt (F α) (F' α r) r := by
    rintro r ⟨hr, -⟩ α
    have hξ : toLp 2 r ∈ openParamBox a b := by rwa [← hpre_open] at hr
    have hσ_at := hσ.contDiffAt (hU.mem_nhds (hsub (openParamBox_subset_closedParamBox a b hξ)))
    have hnc_at := hnc (toLp 2 r) (hsub (openParamBox_subset_closedParamBox a b hξ))
    exact (differentiableAt_pi.mp
      (differentiableAt_pullbackAreaFlux_comp_toLp hσ_at hnc_at (hq_diff _ hξ)) α).hasFDerivAt
  have hvoss : ∀ ξ ∈ openParamBox a b,
      ∑ α : Fin 2, F' α ξ.ofLp (Pi.single α 1) =
        vecSurfaceDiv (nField (σ ξ).ofLp) q (σ ξ).ofLp *
            ParametricSurface.surfaceAreaElement σ ξ -
          (meanCurvature nField (σ ξ).ofLp * dotProduct (q (σ ξ).ofLp) (nField (σ ξ).ofLp)) *
            ParametricSurface.surfaceAreaElement σ ξ := fun ξ hξ ↦ by
    have hξ_U : ξ ∈ U := hsub (openParamBox_subset_closedParamBox a b hξ)
    have hn_ev : (fun r ↦ nField (σ r).ofLp) =ᶠ[𝓝 ξ]
        fun r ↦ (ParametricSurface.unitNormal σ r).ofLp :=
      Filter.eventually_of_mem (hU.mem_nhds hξ_U) fun r hr ↦ hn_eq r hr
    linarith [vecSurfaceDiv_mul_surfaceAreaElement (hσ.contDiffAt (hU.mem_nhds hξ_U)) (hnc ξ hξ_U)
      (hn_diff ξ hξ) hn_ev (hq_diff ξ hξ)]
  let gVoss : ℝ² → ℝ := fun ξ ↦ ∑ α : Fin 2, F' α ξ.ofLp (Pi.single α 1)
  have hgVoss_int : IntegrableOn gVoss (openParamBox a b) :=
    (hint_div_pull.sub hint_curv_pull).congr_fun (fun ξ hξ ↦ (hvoss ξ hξ).symm)
      (measurableSet_openParamBox a b)
  have hint_F' : IntegrableOn (fun r ↦ ∑ α : Fin 2, F' α r (Pi.single α 1)) (Icc a b) := by
    rw [← integrableOn_congr_set_ae hIoo_ae_Icc, ← hpre_open]
    exact (heL_mp.integrableOn_comp_preimage heL_emb).mpr hgVoss_int
  have hdiv_box := integral_divergence_of_hasFDerivAt_off_countable' a b hle F F' ∅
    countable_empty hF_cont hF_diff hint_F'
  have hint_eq :
      (∫ r in Icc a b, ∑ α : Fin 2, F' α r (Pi.single α 1)) =
        (∫ ξ in openParamBox a b,
            vecSurfaceDiv (nField (σ ξ).ofLp) q (σ ξ).ofLp *
              ParametricSurface.surfaceAreaElement σ ξ) -
          (∫ ξ in openParamBox a b,
            (meanCurvature nField (σ ξ).ofLp * dotProduct (q (σ ξ).ofLp) (nField (σ ξ).ofLp)) *
              ParametricSurface.surfaceAreaElement σ ξ) := by
    rw [← setIntegral_congr_set hIoo_ae_Icc, ← hpre_open]
    have hcomp_eq : (∫ r in eL ⁻¹' openParamBox a b, gVoss (eL r)) =
        ∫ ξ in openParamBox a b, gVoss ξ :=
      heL_mp.setIntegral_preimage_emb heL_emb gVoss (openParamBox a b)
    change (∫ r in eL ⁻¹' openParamBox a b, gVoss (eL r)) = _
    rw [hcomp_eq, ← integral_sub hint_div_pull hint_curv_pull]
    exact setIntegral_congr_fun (measurableSet_openParamBox a b) fun ξ hξ ↦ hvoss ξ hξ
  have hrhs_sides := box_face_integrals_eq_side_conormal_flux (q := q) hle hU hsub hσ1 hnc
  rw [hlhs, hcurv]
  linarith [hint_eq, hdiv_box, hrhs_sides]

end SinglePatchDivergence

/-! ### 2. Finite `C²` Oriented Surface Atlas and `IsCompactOrientedC2Surface` -/

section AtlasAndCarrier

/-- A finite `C²` oriented rectangular-patch atlas for a compact oriented surface `Γ ⊆ Fin 3 → ℝ`
with piecewise-`C²` boundary `dΓ ⊆ Fin 3 → ℝ`, ambient unit normal field `nField`, and outward
boundary unit conormal field `nBdry`.

Each patch `i : ι` (`[Fintype ι]`) is a `C²` regular parametrization `chart i : ℝ² → ℝ³` on an open
neighborhood `openDom i ⊇ closedParamBox (lower i) (upper i)`, injective on
`openParamBox (lower i) (upper i)`, with pairwise disjoint open patch images covering `Γ` on
closed boxes and oriented by `nField`. Each side `(i, s) : ι × Fin 4` is classified by `isBdry`:
* Boundary sides (`isBdry (i, s) = true`) are injectively parametrized on open intervals, pairwise
  disjoint across distinct boundary sides, agree `euclideanCurveMeasure`-almost everywhere with `dΓ`
  (covering `dΓ` up to a `euclideanCurveMeasure`-null corner set), and match `nBdry`.
* Internal seam sides (`isBdry (i, s) = false`) are paired by a fixed-point-free involution
  `seamInv : ι × Fin 4 → ι × Fin 4` with common parameter intervals and opposite conormal-weighted
  arc-length elements, so internal seam fluxes cancel identically. -/
structure C2SurfaceAtlas (Γ dΓ : Set (Fin 3 → ℝ))
    (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)) where
  /-- Nonempty finite index type of rectangular patches. -/
  ι : Type
  /-- Finiteness instance on `ι`. -/
  instFintype : Fintype ι
  /-- Decidable equality instance on `ι`. -/
  instDecidableEq : DecidableEq ι
  /-- Nonemptiness of `ι` (every compact surface in the atlas has at least one patch). -/
  nonempty_ι : Nonempty ι
  /-- Lower parameter corner of patch `i`. -/
  lower : ι → (Fin 2 → ℝ)
  /-- Upper parameter corner of patch `i`. -/
  upper : ι → (Fin 2 → ℝ)
  /-- Open neighborhood in `ℝ²` containing `closedParamBox (lower i) (upper i)`. -/
  openDom : ι → Set ℝ²
  /-- `C²` surface patch parametrization `ℝ² → ℝ³`. -/
  chart : ι → ℝ² → ℝ³
  /-- Strict coordinatewise bounds `lower i α < upper i α` ensuring nondegenerate interiors. -/
  lower_lt_upper : ∀ (i : ι) (α : Fin 2), lower i α < upper i α
  /-- Openness of each chart domain `openDom i`. -/
  isOpen_openDom : ∀ i, IsOpen (openDom i)
  /-- Inclusion of `closedParamBox (lower i) (upper i)` inside `openDom i`. -/
  closedBox_subset : ∀ i, closedParamBox (lower i) (upper i) ⊆ openDom i
  /-- `C²` regularity of `chart i` on `openDom i`. -/
  contDiffOn_chart : ∀ i, ContDiffOn ℝ 2 (chart i) (openDom i)
  /-- Nonvanishing fundamental cross product (`∂₀σ × ∂₁σ ≠ 0`) across `openDom i`. -/
  normalCross_ne_zero : ∀ i, ∀ ξ ∈ openDom i, ParametricSurface.normalCross (chart i) ξ ≠ 0
  /-- Injectivity of `chart i` on the open parameter box. -/
  injOn_openBox : ∀ i, InjOn (chart i) (openParamBox (lower i) (upper i))
  /-- Pairwise disjointness of open patch images across distinct patches. -/
  pairwise_disjoint_openImage :
    Pairwise fun i j ↦
      Disjoint (chart i '' openParamBox (lower i) (upper i))
        (chart j '' openParamBox (lower j) (upper j))
  /-- Closed patch images cover `Γ`. -/
  cover_surface :
    Γ = ⋃ i : ι, WithLp.ofLp '' (chart i '' closedParamBox (lower i) (upper i))
  /-- Compatibility of the ambient normal `nField` with the oriented unit normal of each chart. -/
  nField_eq_unitNormal :
    ∀ i, ∀ ξ ∈ openDom i,
      nField (chart i ξ).ofLp = (ParametricSurface.unitNormal (chart i) ξ).ofLp
  /-- Ambient Fréchet differentiability of `nField` along each open patch image. -/
  differentiableAt_nField :
    ∀ i, ∀ ξ ∈ openParamBox (lower i) (upper i),
      DifferentiableAt ℝ nField (chart i ξ).ofLp
  /-- Side classifier: `true` for exterior boundary sides, `false` for internal seam sides. -/
  isBdry : ι × Fin 4 → Bool
  /-- Injectivity of each exterior boundary side parametrization on its open parameter interval. -/
  injOn_bdrySide :
    ∀ p : ι × Fin 4, isBdry p = true →
      InjOn (fun t ↦ chart p.1 (boxSideParam (lower p.1) (upper p.1) p.2 t))
        (Ioo (boxSideLower (lower p.1) p.2) (boxSideUpper (upper p.1) p.2))
  /-- Pairwise disjointness of distinct open exterior boundary side images. -/
  pairwise_disjoint_bdrySide :
    ∀ p q : ι × Fin 4, p ≠ q → isBdry p = true → isBdry q = true →
      Disjoint
        ((fun t ↦ chart p.1 (boxSideParam (lower p.1) (upper p.1) p.2 t)) ''
          Ioo (boxSideLower (lower p.1) p.2) (boxSideUpper (upper p.1) p.2))
        ((fun t ↦ chart q.1 (boxSideParam (lower q.1) (upper q.1) q.2 t)) ''
          Ioo (boxSideLower (lower q.1) q.2) (boxSideUpper (upper q.1) q.2))
  /-- Inclusion of all open exterior boundary side images into `dΓ`. -/
  bdry_subset :
    (⋃ p ∈ {p : ι × Fin 4 | isBdry p = true},
      WithLp.ofLp '' ((fun t ↦ chart p.1 (boxSideParam (lower p.1) (upper p.1) p.2 t)) ''
        Ioo (boxSideLower (lower p.1) p.2) (boxSideUpper (upper p.1) p.2))) ⊆ dΓ
  /-- Inclusion of the boundary `dΓ` into the surface `Γ`. -/
  bdry_subset_surface : dΓ ⊆ Γ
  /-- Borel measurability of `dΓ`. -/
  measurableSet_bdry : MeasurableSet dΓ
  /-- The corner/junction complement of the open boundary sides in `dΓ` is `μHE[1]`-null. -/
  bdry_diff_null :
    euclideanCurveMeasure
      (dΓ \ ⋃ p ∈ {p : ι × Fin 4 | isBdry p = true},
        WithLp.ofLp '' ((fun t ↦ chart p.1 (boxSideParam (lower p.1) (upper p.1) p.2 t)) ''
          Ioo (boxSideLower (lower p.1) p.2) (boxSideUpper (upper p.1) p.2))) = 0
  /-- Compatibility of `nBdry` with `boxSideConormal` along every open exterior boundary side. -/
  nBdry_eq_conormal :
    ∀ p : ι × Fin 4, isBdry p = true →
      ∀ t ∈ Ioo (boxSideLower (lower p.1) p.2) (boxSideUpper (upper p.1) p.2),
        nBdry (chart p.1 (boxSideParam (lower p.1) (upper p.1) p.2 t)).ofLp =
          boxSideConormal (chart p.1) p.2 (boxSideParam (lower p.1) (upper p.1) p.2 t)
  /-- Involution pairing internal seam sides (`isBdry p = false`). -/
  seamInv : ι × Fin 4 → ι × Fin 4
  /-- `seamInv` is an involution on internal seam sides. -/
  seamInv_involutive : ∀ p, isBdry p = false → seamInv (seamInv p) = p
  /-- `seamInv` preserves internal seam sides. -/
  seamInv_isBdry : ∀ p, isBdry p = false → isBdry (seamInv p) = false
  /-- `seamInv` has no fixed points among internal seam sides. -/
  seamInv_ne_self : ∀ p, isBdry p = false → seamInv p ≠ p
  /-- Paired internal seam sides share a common lower parameter endpoint. -/
  seam_lower_eq :
    ∀ p, isBdry p = false → boxSideLower (lower (seamInv p).1) (seamInv p).2 =
      boxSideLower (lower p.1) p.2
  /-- Paired internal seam sides share a common upper parameter endpoint. -/
  seam_upper_eq :
    ∀ p, isBdry p = false → boxSideUpper (upper (seamInv p).1) (seamInv p).2 =
      boxSideUpper (upper p.1) p.2
  /-- Paired internal seam sides trace the same spatial curve at matching parameter values. -/
  seam_point_eq :
    ∀ p, isBdry p = false →
      ∀ t ∈ Ioo (boxSideLower (lower p.1) p.2) (boxSideUpper (upper p.1) p.2),
        chart (seamInv p).1
          (boxSideParam (lower (seamInv p).1) (upper (seamInv p).1) (seamInv p).2 t) =
        chart p.1 (boxSideParam (lower p.1) (upper p.1) p.2 t)
  /-- Paired internal seam sides carry opposite speed-weighted outward conormals. -/
  seam_conormal_cancel :
    ∀ p, isBdry p = false →
      ∀ t ∈ Ioo (boxSideLower (lower p.1) p.2) (boxSideUpper (upper p.1) p.2),
        ‖deriv (fun τ ↦ chart (seamInv p).1
            (boxSideParam (lower (seamInv p).1) (upper (seamInv p).1) (seamInv p).2 τ)) t‖ •
          boxSideConormal (chart (seamInv p).1) (seamInv p).2
            (boxSideParam (lower (seamInv p).1) (upper (seamInv p).1) (seamInv p).2 t) =
        -(‖deriv (fun τ ↦ chart p.1 (boxSideParam (lower p.1) (upper p.1) p.2 τ)) t‖ •
          boxSideConormal (chart p.1) p.2 (boxSideParam (lower p.1) (upper p.1) p.2 t))

attribute [ext] C2SurfaceAtlas
attribute [instance] C2SurfaceAtlas.instFintype C2SurfaceAtlas.instDecidableEq
  C2SurfaceAtlas.nonempty_ι

/-- Weakened coordinatewise inequality `A.lower i ≤ A.upper i` derived from `A.lower_lt_upper`. -/
theorem C2SurfaceAtlas.lower_le_upper {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (A : C2SurfaceAtlas Γ dΓ nField nBdry) (i : A.ι) :
    A.lower i ≤ A.upper i :=
  fun α ↦ (A.lower_lt_upper i α).le

/-- `Prop`-valued mixin predicate asserting that `(Γ, dΓ, nField, nBdry)` admits a finite `C²`
oriented surface atlas (`C2SurfaceAtlas`). -/
class IsCompactOrientedC2Surface (Γ dΓ : Set (Fin 3 → ℝ))
    (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop where
  /-- Existence of a finite `C²` oriented surface atlas. -/
  nonempty_atlas : Nonempty (C2SurfaceAtlas Γ dΓ nField nBdry)

/-- Unfolding characterization of `IsCompactOrientedC2Surface`. -/
theorem isCompactOrientedC2Surface_def (Γ dΓ : Set (Fin 3 → ℝ))
    (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsCompactOrientedC2Surface Γ dΓ nField nBdry ↔
      Nonempty (C2SurfaceAtlas Γ dΓ nField nBdry) :=
  ⟨fun h ↦ h.nonempty_atlas, fun h ↦ ⟨h⟩⟩

/-- `(Γ, dΓ, nField, nBdry)` is a compact oriented `C²` surface iff `C2SurfaceAtlas` is nonempty. -/
@[simp, grind =]
theorem isCompactOrientedC2Surface_iff (Γ dΓ : Set (Fin 3 → ℝ))
    (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsCompactOrientedC2Surface Γ dΓ nField nBdry ↔
      Nonempty (C2SurfaceAtlas Γ dΓ nField nBdry) :=
  isCompactOrientedC2Surface_def Γ dΓ nField nBdry

/-- Build `IsCompactOrientedC2Surface` from an explicit `C2SurfaceAtlas`. -/
theorem IsCompactOrientedC2Surface.of_atlas {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (A : C2SurfaceAtlas Γ dΓ nField nBdry) :
    IsCompactOrientedC2Surface Γ dΓ nField nBdry :=
  ⟨⟨A⟩⟩

/-- Every surface `Γ` admitting a `C2SurfaceAtlas` is compact in `Fin 3 → ℝ`. -/
theorem C2SurfaceAtlas.isCompact_surface {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (A : C2SurfaceAtlas Γ dΓ nField nBdry) : IsCompact Γ := by
  have hcov := A.cover_surface
  have hcomp_union : IsCompact
      (⋃ i : A.ι, WithLp.ofLp '' (A.chart i '' closedParamBox (A.lower i) (A.upper i))) := by
    refine isCompact_iUnion fun i ↦ ?_
    have hσ1 : ContDiffOn ℝ 1 (A.chart i) (A.openDom i) :=
      (A.contDiffOn_chart i).of_le (by norm_num)
    have hσ_cont : ContinuousOn (A.chart i) (closedParamBox (A.lower i) (A.upper i)) :=
      hσ1.continuousOn.mono (A.closedBox_subset i)
    exact ((isCompact_closedParamBox (A.lower i) (A.upper i)).image_of_continuousOn hσ_cont).image
      ofLp3CLM'.continuous
  exact hcov ▸ hcomp_union

/-- Every surface `Γ` admitting a `C2SurfaceAtlas` is Borel measurable. -/
theorem C2SurfaceAtlas.measurableSet_surface {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (A : C2SurfaceAtlas Γ dΓ nField nBdry) : MeasurableSet Γ :=
  A.isCompact_surface.isClosed.measurableSet

/-- Compactness of `Γ` under `[IsCompactOrientedC2Surface Γ dΓ nField nBdry]`. -/
theorem IsCompactOrientedC2Surface.isCompact_surface {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [h : IsCompactOrientedC2Surface Γ dΓ nField nBdry] : IsCompact Γ :=
  let ⟨A⟩ := h.nonempty_atlas; A.isCompact_surface

/-- Borel measurability of `Γ` under `[IsCompactOrientedC2Surface Γ dΓ nField nBdry]`. -/
theorem IsCompactOrientedC2Surface.measurableSet_surface {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [h : IsCompactOrientedC2Surface Γ dΓ nField nBdry] : MeasurableSet Γ :=
  let ⟨A⟩ := h.nonempty_atlas; A.measurableSet_surface

/-- Borel measurability of `dΓ` under `[IsCompactOrientedC2Surface Γ dΓ nField nBdry]`. -/
theorem IsCompactOrientedC2Surface.measurableSet_bdry {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [h : IsCompactOrientedC2Surface Γ dΓ nField nBdry] : MeasurableSet dΓ :=
  let ⟨A⟩ := h.nonempty_atlas; A.measurableSet_bdry

/-- At every point `x ∈ Γ`, `nField x` is a unit vector (`IsUnitNormal (nField x)`). -/
theorem IsCompactOrientedC2Surface.isUnitNormal_on_surface {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [h : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    ∀ x ∈ Γ, IsUnitNormal (nField x) := by
  obtain ⟨A⟩ := h.nonempty_atlas
  intro x hx
  have hx' : x ∈ ⋃ i : A.ι, WithLp.ofLp '' (A.chart i '' closedParamBox (A.lower i) (A.upper i)) :=
    A.cover_surface ▸ hx
  rw [mem_iUnion] at hx'
  rcases hx' with ⟨i, _, ⟨ξ, hξ, rfl⟩, rfl⟩
  have hξU := A.closedBox_subset i hξ
  rw [A.nField_eq_unitNormal i ξ hξU]
  have hnorm : ‖ParametricSurface.unitNormal (A.chart i) ξ‖ = 1 :=
    ParametricSurface.norm_unitNormal_of_ne_zero (A.normalCross_ne_zero i ξ hξU)
  rw [isUnitNormal_def]
  have hsq : dotProduct (ParametricSurface.unitNormal (A.chart i) ξ).ofLp
      (ParametricSurface.unitNormal (A.chart i) ξ).ofLp =
      ‖ParametricSurface.unitNormal (A.chart i) ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hsq, hnorm, one_pow]

/-! ### 3. Unconditional Curved Surface Divergence Theorems -/

private lemma deriv_boxSideParam_ne_zero {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    (hle : a ≤ b) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ1 : ContDiffOn ℝ 1 σ U) (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (s : Fin 4) {t : ℝ} (ht : t ∈ Ioo (boxSideLower a s) (boxSideUpper b s)) :
    deriv (fun τ ↦ σ (boxSideParam a b s τ)) t ≠ 0 := by
  have hξ_cl : boxSideParam a b s t ∈ closedParamBox a b :=
    boxSideParam_mem_closedParamBox hle s (Ioo_subset_Icc_self ht)
  have hξ_U : boxSideParam a b s t ∈ U := hsub hξ_cl
  have hd_σ : DifferentiableAt ℝ σ (boxSideParam a b s t) :=
    (hσ1.contDiffAt (hU.mem_nhds hξ_U)).differentiableAt one_ne_zero
  have hpt_ne : ∀ α : Fin 2, ParametricSurface.paramTangent σ (boxSideParam a b s t) α ≠ 0 := by
    intro α
    refine Fin.cases ?_ (fun j ↦ ?_) α
    · intro h0; apply hnc _ hξ_U
      change toLp 2 (crossProduct (ParametricSurface.paramTangent σ _ 0).ofLp _) = 0
      rw [h0]; simp
    · rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]
      intro h0; apply hnc _ hξ_U
      change toLp 2 (crossProduct _ (ParametricSurface.paramTangent σ _ 1).ofLp) = 0
      rw [h0]; simp
  rw [deriv_comp_boxSideParam s hd_σ]
  fin_cases s
  · exact hpt_ne 1
  · exact hpt_ne 1
  · exact hpt_ne 0
  · exact hpt_ne 0

private def atlasSideFlux {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (A : C2SurfaceAtlas Γ dΓ nField nBdry) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (p : A.ι × Fin 4) : ℝ :=
  ∫ t in Ioo (boxSideLower (A.lower p.1) p.2) (boxSideUpper (A.upper p.1) p.2),
    dotProduct (q (A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)).ofLp)
      (boxSideConormal (A.chart p.1) p.2 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)) *
    ‖deriv (fun τ ↦ A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 τ)) t‖

private lemma sum_seam_atlasSideFlux_eq_zero {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry q : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (A : C2SurfaceAtlas Γ dΓ nField nBdry) :
    ∑ p ∈ Finset.univ.filter (fun p ↦ A.isBdry p = false), atlasSideFlux A q p = 0 := by
  let seamSet : Finset (A.ι × Fin 4) := Finset.univ.filter fun p ↦ A.isBdry p = false
  have hinv_sum : ∑ p ∈ seamSet, atlasSideFlux A q p =
      ∑ p ∈ seamSet, atlasSideFlux A q (A.seamInv p) := by
    refine Finset.sum_nbij' A.seamInv A.seamInv
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact A.seamInv_isBdry p hp
    · simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact A.seamInv_isBdry p hp
    · simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact A.seamInv_involutive p hp
    · simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact A.seamInv_involutive p hp
    · simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [A.seamInv_involutive p hp]
  have hneg_each : ∀ p ∈ seamSet, atlasSideFlux A q (A.seamInv p) = -atlasSideFlux A q p := by
    intro p hp
    simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [atlasSideFlux]
    rw [A.seam_lower_eq p hp, A.seam_upper_eq p hp, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpt := A.seam_point_eq p hp t ht
    have hcon := A.seam_conormal_cancel p hp t ht
    have h1 : dotProduct
        (q (A.chart (A.seamInv p).1
          (boxSideParam (A.lower (A.seamInv p).1) (A.upper (A.seamInv p).1)
            (A.seamInv p).2 t)).ofLp)
        (‖deriv (fun τ ↦ A.chart (A.seamInv p).1
            (boxSideParam (A.lower (A.seamInv p).1) (A.upper (A.seamInv p).1)
              (A.seamInv p).2 τ)) t‖ •
          boxSideConormal (A.chart (A.seamInv p).1) (A.seamInv p).2
            (boxSideParam (A.lower (A.seamInv p).1) (A.upper (A.seamInv p).1)
              (A.seamInv p).2 t)) =
      -(dotProduct (q (A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)).ofLp)
        (‖deriv (fun τ ↦ A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 τ)) t‖ •
          boxSideConormal (A.chart p.1) p.2
            (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t))) := by
      rw [hpt, hcon, dotProduct_neg]
    simp only [dotProduct_smul, smul_eq_mul] at h1
    linarith
  have h2 : ∑ p ∈ seamSet, atlasSideFlux A q (A.seamInv p) =
      -(∑ p ∈ seamSet, atlasSideFlux A q p) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hneg_each
  change ∑ p ∈ seamSet, atlasSideFlux A q p = 0
  linarith

private lemma sum_bdry_atlasSideFlux_eq_curveIntegral {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry q : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (A : C2SurfaceAtlas Γ dΓ nField nBdry)
    (hint_bdry : IntegrableOn (fun x ↦ dotProduct (q x) (nBdry x)) dΓ euclideanCurveMeasure) :
    (∑ p ∈ Finset.univ.filter (fun p ↦ A.isBdry p = true), atlasSideFlux A q p) =
      ∫ x in dΓ, dotProduct (q x) (nBdry x) ∂euclideanCurveMeasure := by
  let bdrySet : Finset (A.ι × Fin 4) := Finset.univ.filter fun p ↦ A.isBdry p = true
  let γ : A.ι × Fin 4 → ℝ → ℝ³ :=
    fun p t ↦ A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)
  let I_side : A.ι × Fin 4 → Set ℝ :=
    fun p ↦ Ioo (boxSideLower (A.lower p.1) p.2) (boxSideUpper (A.upper p.1) p.2)
  let E_side : A.ι × Fin 4 → Set ℝ³ := fun p ↦ γ p '' I_side p
  have hξ_mem_dom : ∀ (p : A.ι × Fin 4) {t : ℝ}, t ∈ I_side p →
      boxSideParam (A.lower p.1) (A.upper p.1) p.2 t ∈ A.openDom p.1 := by
    rintro ⟨i, s⟩ t ht
    apply A.closedBox_subset i
    fin_cases s
    · exact ⟨⟨A.lower_le_upper i 0, le_rfl⟩, Ioo_subset_Icc_self ht⟩
    · exact ⟨⟨le_rfl, A.lower_le_upper i 0⟩, Ioo_subset_Icc_self ht⟩
    · exact ⟨Ioo_subset_Icc_self ht, ⟨A.lower_le_upper i 1, le_rfl⟩⟩
    · exact ⟨Ioo_subset_Icc_self ht, ⟨le_rfl, A.lower_le_upper i 1⟩⟩
  have hE_meas : ∀ p ∈ bdrySet, MeasurableSet (E_side p) := by
    intro p hp
    simp only [bdrySet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hσ1 : ContDiffOn ℝ 1 (A.chart p.1) (A.openDom p.1) :=
      (A.contDiffOn_chart p.1).of_le (by norm_num)
    have hγ_cont : ContinuousOn (γ p) (I_side p) := fun t ht ↦
      (((hσ1.contDiffAt ((A.isOpen_openDom p.1).mem_nhds (hξ_mem_dom p ht))).continuousAt).comp
        (continuous_boxSideParam _ _ p.2).continuousAt).continuousWithinAt
    have hemb := hγ_cont.measurableEmbedding measurableSet_Ioo (A.injOn_bdrySide p hp)
    have himg : (I_side p).domRestrict (γ p) '' univ = E_side p := by ext y; simp [E_side]
    rw [← himg]
    exact hemb.measurableSet_image.mpr MeasurableSet.univ
  have hside_curve : ∀ p ∈ bdrySet,
      atlasSideFlux A q p =
        ∫ y in E_side p, dotProduct (q y.ofLp) (nBdry y.ofLp) ∂(μHE[1] : Measure ℝ³) := by
    intro p hp
    simp only [bdrySet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hσ1 : ContDiffOn ℝ 1 (A.chart p.1) (A.openDom p.1) :=
      (A.contDiffOn_chart p.1).of_le (by norm_num)
    have hd_γ : ∀ t ∈ I_side p, DifferentiableAt ℝ (γ p) t := fun t ht ↦
      ((hσ1.contDiffAt ((A.isOpen_openDom p.1).mem_nhds
        (hξ_mem_dom p ht))).differentiableAt one_ne_zero).comp t
        (differentiableAt_boxSideParam _ _ p.2 t)
    have hreg_γ : ∀ t ∈ I_side p, deriv (γ p) t ≠ 0 := fun t ht ↦
      deriv_boxSideParam_ne_zero (A.lower_le_upper p.1) (A.isOpen_openDom p.1)
        (A.closedBox_subset p.1) hσ1 (A.normalCross_ne_zero p.1) p.2 ht
    dsimp only [atlasSideFlux]
    rw [integral_curve_image_eq_integral_mul_norm_deriv measurableSet_Ioo hd_γ hreg_γ
      (A.injOn_bdrySide p hp) (fun y ↦ dotProduct (q y.ofLp) (nBdry y.ofLp))]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [A.nBdry_eq_conormal p hp t ht]
  let U_bdry3 : Set ℝ³ := ⋃ p ∈ bdrySet, E_side p
  have hU_sub : U_bdry3 ⊆ WithLp.ofLp ⁻¹' dΓ := by
    rintro y hy; rw [mem_iUnion₂] at hy; rcases hy with ⟨p, hp, hyE⟩
    simp only [bdrySet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    apply A.bdry_subset; rw [mem_iUnion₂]; exact ⟨p, hp, y, hyE, rfl⟩
  have hU_ae : U_bdry3 =ᵐ[μHE[1]] (WithLp.ofLp ⁻¹' dΓ : Set ℝ³) := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]
    · have hdiff_eq :
          WithLp.ofLp ⁻¹' (dΓ \ ⋃ p ∈ {p : A.ι × Fin 4 | A.isBdry p = true},
            WithLp.ofLp '' E_side p) = (WithLp.ofLp ⁻¹' dΓ) \ U_bdry3 := by
        ext y
        simp only [mem_preimage, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, bdrySet,
          Finset.mem_filter, Finset.mem_univ, true_and, U_bdry3]
        refine ⟨fun ⟨hyd, hnot⟩ ↦ ⟨hyd, fun ⟨p, hp, hyE⟩ ↦ hnot ⟨p, hp, y, hyE, rfl⟩⟩, ?_⟩
        rintro ⟨hyd, hnot⟩
        refine ⟨hyd, fun ⟨p, hp, z, hzE, hzy⟩ ↦ hnot ⟨p, hp, WithLp.ofLp_injective 2 hzy ▸ hzE⟩⟩
      have hnull := A.bdry_diff_null
      rw [euclideanCurveMeasure_apply, hdiff_eq] at hnull
      exact hnull
  have hint_bdry3 : IntegrableOn (fun y : ℝ³ ↦ dotProduct (q y.ofLp) (nBdry y.ofLp))
      (WithLp.ofLp ⁻¹' dΓ) μHE[1] :=
    integrableOn_euclideanCurveMeasure_iff.mp hint_bdry
  have hint_U : IntegrableOn (fun y : ℝ³ ↦ dotProduct (q y.ofLp) (nBdry y.ofLp))
      U_bdry3 μHE[1] := hint_bdry3.mono_set hU_sub
  change ∑ p ∈ bdrySet, atlasSideFlux A q p = _
  rw [Finset.sum_congr rfl hside_curve,
    ← integral_biUnion_finset bdrySet hE_meas
      (fun p hp q' hq' hpq ↦ A.pairwise_disjoint_bdrySide p q' hpq
        (by simpa [bdrySet] using hp) (by simpa [bdrySet] using hq'))
      (fun p hp ↦ hint_U.mono_set (subset_biUnion_of_mem hp)),
    setIntegral_euclideanCurveMeasure, setIntegral_congr_set hU_ae]

/-- **Unconditional curved surface divergence theorem for ambient vector fields**:
on any compact oriented `C²` surface `(Γ, dΓ, nField, nBdry)` (`[IsCompactOrientedC2Surface ...]`),
for every ambient vector field `q : (Fin 3 → ℝ) → (Fin 3 → ℝ)` continuous on `Γ`, differentiable
at interior points of `Γ`, with `euclideanSurfaceMeasure`-integrable surface divergence and
mean-curvature normal term, and `euclideanCurveMeasure`-integrable boundary conormal flux,
`∫_Γ div_Γ q ∂μ_Γ = ∫_Γ κ (q ⬝ᵥ n) ∂μ_Γ + ∫_{∂Γ} (q ⬝ᵥ n_∂Γ) ∂μ_{∂Γ}`. -/
theorem surfaceDivTheorem_vec {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    (hq_cont : ContinuousOn q Γ)
    (hq_diff : ∀ x ∈ Γ, DifferentiableAt ℝ q x)
    (hint_div : IntegrableOn (fun x ↦ vecSurfaceDiv (nField x) q x) Γ euclideanSurfaceMeasure)
    (hint_curv : IntegrableOn
      (fun x ↦ meanCurvature nField x * dotProduct (q x) (nField x)) Γ euclideanSurfaceMeasure)
    (hint_bdry : IntegrableOn (fun x ↦ dotProduct (q x) (nBdry x)) dΓ euclideanCurveMeasure) :
    (∫ x in Γ, vecSurfaceDiv (nField x) q x ∂euclideanSurfaceMeasure) =
      (∫ x in Γ, meanCurvature nField x * dotProduct (q x) (nField x) ∂euclideanSurfaceMeasure) +
        ∫ x in dΓ, dotProduct (q x) (nBdry x) ∂euclideanCurveMeasure := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  let S_open : A.ι → Set ℝ³ := fun i ↦ A.chart i '' openParamBox (A.lower i) (A.upper i)
  let S_closed : A.ι → Set ℝ³ := fun i ↦ A.chart i '' closedParamBox (A.lower i) (A.upper i)
  have hS_ae : ∀ i, S_open i =ᵐ[μHE[2]] S_closed i := fun i ↦
    image_openParamBox_ae_eq_closedParamBox (A.isOpen_openDom i) (A.closedBox_subset i)
      ((A.contDiffOn_chart i).of_le (by norm_num)) (A.lower_le_upper i)
  have hS_open_meas : ∀ i, MeasurableSet (S_open i) := fun i ↦ by
    have hσ1 : ContDiffOn ℝ 1 (A.chart i) (A.openDom i) :=
      (A.contDiffOn_chart i).of_le (by norm_num)
    have hcont : ContinuousOn (A.chart i) (openParamBox (A.lower i) (A.upper i)) :=
      hσ1.continuousOn.mono ((openParamBox_subset_closedParamBox _ _).trans (A.closedBox_subset i))
    have hemb := hcont.measurableEmbedding (measurableSet_openParamBox _ _) (A.injOn_openBox i)
    have himg : (openParamBox (A.lower i) (A.upper i)).domRestrict (A.chart i) '' univ =
        S_open i := by ext y; simp [S_open]
    rw [← himg]
    exact hemb.measurableSet_image.mpr MeasurableSet.univ
  have hpre_Γ : (WithLp.ofLp ⁻¹' Γ : Set ℝ³) = ⋃ i : A.ι, S_closed i := by
    have h1 := congrArg (fun E : Set (Fin 3 → ℝ) ↦ (WithLp.ofLp ⁻¹' E : Set ℝ³)) A.cover_surface
    rw [h1, preimage_iUnion]
    exact iUnion_congr fun i ↦ preimage_image_eq _ (WithLp.ofLp_injective 2)
  have hunion_ae : (⋃ i : A.ι, S_open i : Set ℝ³) =ᵐ[μHE[2]] (WithLp.ofLp ⁻¹' Γ : Set ℝ³) := by
    rw [hpre_Γ]
    exact Filter.EventuallyEqSet.countable_iUnion fun i ↦ hS_ae i
  have hsum_surf : ∀ (G : (Fin 3 → ℝ) → ℝ),
      IntegrableOn G Γ euclideanSurfaceMeasure →
      (∫ x in Γ, G x ∂euclideanSurfaceMeasure) =
        ∑ i : A.ι, ∫ y in S_closed i, G y.ofLp ∂(μHE[2] : Measure ℝ³) := by
    intro G hG
    have hG3 : IntegrableOn (fun y : ℝ³ ↦ G y.ofLp) (WithLp.ofLp ⁻¹' Γ) μHE[2] :=
      integrableOn_euclideanSurfaceMeasure_iff.mp hG
    have hG_open : IntegrableOn (fun y : ℝ³ ↦ G y.ofLp) (⋃ i : A.ι, S_open i) μHE[2] :=
      hG3.congr_set_ae hunion_ae
    rw [setIntegral_euclideanSurfaceMeasure, ← setIntegral_congr_set hunion_ae]
    have hfin_eq : (⋃ i : A.ι, S_open i) = ⋃ i ∈ (Finset.univ : Finset A.ι), S_open i := by simp
    rw [hfin_eq, integral_biUnion_finset Finset.univ (fun i _ ↦ hS_open_meas i)
      (fun i _ j _ hij ↦ A.pairwise_disjoint_openImage hij)
      (fun i _ ↦ hG_open.mono_set (subset_iUnion S_open i))]
    exact Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_set (hS_ae i)
  have hpatch : ∀ i : A.ι,
      (∫ y in S_closed i, vecSurfaceDiv (nField y.ofLp) q y.ofLp ∂(μHE[2] : Measure ℝ³)) =
        (∫ y in S_closed i,
            meanCurvature nField y.ofLp * dotProduct (q y.ofLp) (nField y.ofLp)
            ∂(μHE[2] : Measure ℝ³)) +
          ∑ s : Fin 4, atlasSideFlux A q (i, s) := by
    intro i
    have hsub_Γ : WithLp.ofLp '' (S_closed i) ⊆ Γ := fun x hx ↦ by
      rw [A.cover_surface, mem_iUnion]; exact ⟨i, hx⟩
    have hint_div_i : IntegrableOn (fun y : ℝ³ ↦ vecSurfaceDiv (nField y.ofLp) q y.ofLp)
        (S_closed i) μHE[2] :=
      (integrableOn_euclideanSurfaceMeasure_iff.mp hint_div).mono_set
        (by rw [hpre_Γ]; exact subset_iUnion S_closed i)
    have hint_curv_i : IntegrableOn
        (fun y : ℝ³ ↦ meanCurvature nField y.ofLp * dotProduct (q y.ofLp) (nField y.ofLp))
        (S_closed i) μHE[2] :=
      (integrableOn_euclideanSurfaceMeasure_iff.mp hint_curv).mono_set
        (by rw [hpre_Γ]; exact subset_iUnion S_closed i)
    exact patch_div_integral_eq_curv_add_side_integrals (A.lower_le_upper i)
      (A.isOpen_openDom i) (A.closedBox_subset i) (A.contDiffOn_chart i)
      (A.normalCross_ne_zero i) (A.injOn_openBox i) (A.differentiableAt_nField i)
      (A.nField_eq_unitNormal i) (hq_cont.mono hsub_Γ)
      (fun ξ hξ ↦ hq_diff _ (hsub_Γ ⟨_, ⟨ξ, openParamBox_subset_closedParamBox _ _ hξ, rfl⟩, rfl⟩))
      hint_div_i hint_curv_i
  have htotal_sides :
      (∫ x in Γ, vecSurfaceDiv (nField x) q x ∂euclideanSurfaceMeasure) =
        (∫ x in Γ, meanCurvature nField x * dotProduct (q x) (nField x)
          ∂euclideanSurfaceMeasure) +
          ∑ p : A.ι × Fin 4, atlasSideFlux A q p := by
    rw [hsum_surf _ hint_div, hsum_surf _ hint_curv]
    simp_rw [hpatch, Finset.sum_add_distrib]
    congr 1; rw [← Fintype.sum_prod_type']
  let seamSet : Finset (A.ι × Fin 4) := Finset.univ.filter fun p ↦ A.isBdry p = false
  let bdrySet : Finset (A.ι × Fin 4) := Finset.univ.filter fun p ↦ A.isBdry p = true
  have hsplit_filter : (∑ p : A.ι × Fin 4, atlasSideFlux A q p) =
      (∑ p ∈ bdrySet, atlasSideFlux A q p) + (∑ p ∈ seamSet, atlasSideFlux A q p) := by
    have hunion : (Finset.univ : Finset (A.ι × Fin 4)) = bdrySet ∪ seamSet := by
      ext p; simp only [Finset.mem_univ, Finset.mem_union, bdrySet, seamSet, Finset.mem_filter,
        true_and, true_iff]
      cases A.isBdry p <;> simp
    have hdisj : Disjoint bdrySet seamSet := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1] at h2; cases h2
    rw [hunion, Finset.sum_union hdisj]
  rw [htotal_sides, hsplit_filter, sum_seam_atlasSideFlux_eq_zero A, add_zero,
    sum_bdry_atlasSideFlux_eq_curveIntegral A hint_bdry]

private lemma dotProduct_transpose_mulVec_eq' (M : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ) :
    dotProduct (Mᵀ *ᵥ v) w = dotProduct (M *ᵥ w) v := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

/-- **Unconditional curved tensor surface divergence theorem**:
on any compact oriented `C²` surface `(Γ, dΓ, nField, nBdry)` (`[IsCompactOrientedC2Surface ...]`),
combining `surfaceDivTheorem_vec` applied to `q(y) = (A y)ᵀ *ᵥ v y` with the pointwise contraction
identity yields
`∫_Γ (div_Γ A) ⬝ᵥ v ∂μ_Γ + ∫_Γ ⟪A, ∇_Γ^{dir} v⟫_ℝ ∂μ_Γ =
  ∫_Γ κ ((Aᵀ v) ⬝ᵥ n) ∂μ_Γ + ∫_{∂Γ} (A n_∂Γ) ⬝ᵥ v ∂μ_{∂Γ}`. -/
theorem surfaceDivTheorem_tensor {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    (hA_cont : ContinuousOn A Γ) (hv_cont : ContinuousOn v Γ)
    (hA_diff : ∀ x ∈ Γ, DifferentiableAt ℝ A x) (hv_diff : ∀ x ∈ Γ, DifferentiableAt ℝ v x)
    (hint₁ : IntegrableOn (fun x ↦ dotProduct (tensorSurfaceDiv (nField x) A x) (v x))
      Γ euclideanSurfaceMeasure)
    (hint₂ : IntegrableOn (fun x ↦ ⟪A x, dirVecSurfaceGrad (nField x) v x⟫_ℝ)
      Γ euclideanSurfaceMeasure)
    (hint_curv : IntegrableOn
      (fun x ↦ meanCurvature nField x * dotProduct ((A x)ᵀ *ᵥ v x) (nField x))
      Γ euclideanSurfaceMeasure)
    (hint_bdry : IntegrableOn (fun x ↦ dotProduct (A x *ᵥ nBdry x) (v x))
      dΓ euclideanCurveMeasure) :
    (∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) A x) (v x) ∂euclideanSurfaceMeasure) +
        (∫ x in Γ, ⟪A x, dirVecSurfaceGrad (nField x) v x⟫_ℝ ∂euclideanSurfaceMeasure) =
      (∫ x in Γ, meanCurvature nField x * dotProduct ((A x)ᵀ *ᵥ v x) (nField x)
          ∂euclideanSurfaceMeasure) +
        ∫ x in dΓ, dotProduct (A x *ᵥ nBdry x) (v x) ∂euclideanCurveMeasure := by
  let q : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ (A y)ᵀ *ᵥ v y
  have hΓ_meas : MeasurableSet Γ := hS.measurableSet_surface
  have hq_cont : ContinuousOn q Γ := by
    rw [continuousOn_pi]; intro k
    have hfn : (fun y ↦ q y k) = fun y ↦
        A y 0 k * v y 0 + A y 1 k * v y 1 + A y 2 k * v y 2 := by
      funext y; simp [q, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hfn]
    have hAik : ∀ i : Fin 3, ContinuousOn (fun y ↦ A y i k) Γ := fun i ↦ by
      let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ M i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i k)
      exact L.continuous.comp_continuousOn hA_cont
    exact (((hAik 0).mul (continuousOn_pi.mp hv_cont 0)).add
      ((hAik 1).mul (continuousOn_pi.mp hv_cont 1))).add
      ((hAik 2).mul (continuousOn_pi.mp hv_cont 2))
  have hq_diff : ∀ x ∈ Γ, DifferentiableAt ℝ q x := by
    intro x hx; rw [differentiableAt_pi]; intro k
    have hfn : (fun y ↦ q y k) = fun y ↦ ∑ i : Fin 3, A y i k * v y i := by
      funext y; simp [q, mulVec, dotProduct]
    rw [hfn]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i k)
    exact (L.differentiableAt.comp x (hA_diff x hx)).fun_mul
      (differentiableAt_pi.mp (hv_diff x hx) i)
  have hpt : ∀ x ∈ Γ,
      vecSurfaceDiv (nField x) q x =
        dotProduct (tensorSurfaceDiv (nField x) A x) (v x) +
          ⟪A x, dirVecSurfaceGrad (nField x) v x⟫_ℝ := fun x hx ↦ by
    rw [vecSurfaceDiv_transpose_mulVec (nField x) (hA_diff x hx) (hv_diff x hx), add_comm]
  have hint_div : IntegrableOn (fun x ↦ vecSurfaceDiv (nField x) q x) Γ euclideanSurfaceMeasure :=
    (hint₁.add hint₂).congr_fun (fun x hx ↦ (hpt x hx).symm) hΓ_meas
  have hint_bdry_q : IntegrableOn (fun x ↦ dotProduct (q x) (nBdry x)) dΓ euclideanCurveMeasure :=
    hint_bdry.congr_fun (fun x _ ↦ (dotProduct_transpose_mulVec_eq' (A x) (v x) (nBdry x)).symm)
      hS.measurableSet_bdry
  have hsum :
      (∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) A x) (v x) ∂euclideanSurfaceMeasure) +
          (∫ x in Γ, ⟪A x, dirVecSurfaceGrad (nField x) v x⟫_ℝ ∂euclideanSurfaceMeasure) =
        ∫ x in Γ, vecSurfaceDiv (nField x) q x ∂euclideanSurfaceMeasure := by
    rw [← integral_add hint₁ hint₂]
    exact setIntegral_congr_fun hΓ_meas fun x hx ↦ (hpt x hx).symm
  rw [hsum, surfaceDivTheorem_vec hq_cont hq_diff hint_div hint_curv hint_bdry_q]
  congr 1
  exact integral_congr_ae <| Filter.Eventually.of_forall fun x ↦
    dotProduct_transpose_mulVec_eq' (A x) (v x) (nBdry x)

/-- **Unconditional curved in-plane tensor surface divergence theorem**:
when `A` is in-plane on `Γ`, the mean-curvature integral vanishes identically and `∇_Γ^{dir} v`
may be replaced by `∇_Γ^{cov} v`, yielding
`∫_Γ (div_Γ A) ⬝ᵥ v ∂μ_Γ + ∫_Γ ⟪A, ∇_Γ^{cov} v⟫_ℝ ∂μ_Γ = ∫_{∂Γ} (A n_∂Γ) ⬝ᵥ v ∂μ_{∂Γ}`. -/
theorem surfaceDivTheorem_inPlaneTensor {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    (hA_cont : ContinuousOn A Γ) (hv_cont : ContinuousOn v Γ)
    (hA_diff : ∀ x ∈ Γ, DifferentiableAt ℝ A x) (hv_diff : ∀ x ∈ Γ, DifferentiableAt ℝ v x)
    (hinPlane : ∀ x ∈ Γ, IsInPlaneTensor (nField x) (A x))
    (hint₁ : IntegrableOn (fun x ↦ dotProduct (tensorSurfaceDiv (nField x) A x) (v x))
      Γ euclideanSurfaceMeasure)
    (hint₂ : IntegrableOn (fun x ↦ ⟪A x, dirVecSurfaceGrad (nField x) v x⟫_ℝ)
      Γ euclideanSurfaceMeasure)
    (hint_bdry : IntegrableOn (fun x ↦ dotProduct (A x *ᵥ nBdry x) (v x))
      dΓ euclideanCurveMeasure) :
    (∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) A x) (v x) ∂euclideanSurfaceMeasure) +
        (∫ x in Γ, ⟪A x, covVecSurfaceGrad (nField x) v x⟫_ℝ ∂euclideanSurfaceMeasure) =
      ∫ x in dΓ, dotProduct (A x *ᵥ nBdry x) (v x) ∂euclideanCurveMeasure := by
  have hΓ_meas : MeasurableSet Γ := hS.measurableSet_surface
  have hcurv_zero_fn : ∀ x ∈ Γ,
      meanCurvature nField x * dotProduct ((A x)ᵀ *ᵥ v x) (nField x) = 0 := fun x hx ↦ by
    rw [dotProduct_transpose_mulVec_eq', (hinPlane x hx).1, zero_dotProduct, mul_zero]
  have hint_curv : IntegrableOn
      (fun x ↦ meanCurvature nField x * dotProduct ((A x)ᵀ *ᵥ v x) (nField x))
      Γ euclideanSurfaceMeasure :=
    (integrableOn_zero (s := Γ) (μ := euclideanSurfaceMeasure)).congr_fun
      (fun x hx ↦ (hcurv_zero_fn x hx).symm) hΓ_meas
  have hcov :
      (∫ x in Γ, ⟪A x, covVecSurfaceGrad (nField x) v x⟫_ℝ ∂euclideanSurfaceMeasure) =
        ∫ x in Γ, ⟪A x, dirVecSurfaceGrad (nField x) v x⟫_ℝ ∂euclideanSurfaceMeasure :=
    setIntegral_congr_fun hΓ_meas fun x hx ↦
      frobenius_inner_covVecSurfaceGrad_eq (hinPlane x hx) v x
  have hcurv :
      (∫ x in Γ, meanCurvature nField x * dotProduct ((A x)ᵀ *ᵥ v x) (nField x)
        ∂euclideanSurfaceMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hcurv_zero_fn
  rw [hcov, surfaceDivTheorem_tensor hA_cont hv_cont hA_diff hv_diff hint₁ hint₂ hint_curv
    hint_bdry, hcurv, zero_add]

/-! ### 4. Canonical Single-Patch and Periodic-Patch Atlas Constructors -/

/-- The closed boundary `∂([a 0, b 0] × [a 1, b 1])` in `ℝ²`, as the union of the four closed
sides. -/
def closedParamBoxBdry (a b : Fin 2 → ℝ) : Set ℝ² :=
  ⋃ s : Fin 4, boxSideParam a b s '' Icc (boxSideLower a s) (boxSideUpper b s)

/-- Unfolding characterization of `closedParamBoxBdry`. -/
theorem closedParamBoxBdry_def (a b : Fin 2 → ℝ) :
    closedParamBoxBdry a b =
      ⋃ s : Fin 4, boxSideParam a b s '' Icc (boxSideLower a s) (boxSideUpper b s) :=
  rfl

/-- Membership in `closedParamBoxBdry a b` iff belonging to one of the four closed sides. -/
@[simp]
theorem mem_closedParamBoxBdry_iff (a b : Fin 2 → ℝ) (ξ : ℝ²) :
    ξ ∈ closedParamBoxBdry a b ↔
      ∃ s : Fin 4, ξ ∈ boxSideParam a b s '' Icc (boxSideLower a s) (boxSideUpper b s) :=
  mem_iUnion

/-- Every point on `closedParamBoxBdry a b` belongs to `closedParamBox a b` when `a ≤ b`. -/
theorem closedParamBoxBdry_subset_closedParamBox (a b : Fin 2 → ℝ) (hle : a ≤ b) :
    closedParamBoxBdry a b ⊆ closedParamBox a b := by
  rintro ξ hξ
  rw [mem_closedParamBoxBdry_iff] at hξ
  rcases hξ with ⟨s, t, ht, rfl⟩
  exact boxSideParam_mem_closedParamBox hle s ht

/-- `closedParamBoxBdry a b` is compact in `ℝ²`. -/
theorem isCompact_closedParamBoxBdry (a b : Fin 2 → ℝ) :
    IsCompact (closedParamBoxBdry a b) :=
  isCompact_iUnion fun s ↦ isCompact_Icc.image (continuous_boxSideParam a b s)

private lemma boxSideParam_disjoint_open (a b : Fin 2 → ℝ) (hlt : ∀ α, a α < b α) :
    ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
      Disjoint (boxSideParam a b s₁ '' Ioo (boxSideLower a s₁) (boxSideUpper b s₁))
        (boxSideParam a b s₂ '' Ioo (boxSideLower a s₂) (boxSideUpper b s₂)) := by
  intro s₁ s₂ hne
  rw [Set.disjoint_left]
  rintro ξ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  have h0 := congrArg (fun x : ℝ² ↦ x 0) heq
  have h1 := congrArg (fun x : ℝ² ↦ x 1) heq
  fin_cases s₁ <;> fin_cases s₂ <;> try exact hne rfl
  all_goals
    simp at ht₁ ht₂ h0 h1
    linarith [hlt 0, hlt 1]

/-- **Single embedded `C²` rectangular patch atlas**: for an injective `C²` regular parametrization
`σ : ℝ² → ℝ³` on `U ⊇ closedParamBox a b` (`a 0 < b 0`, `a 1 < b 1`), its image
`Γ = ofLp '' (σ '' closedParamBox a b)` and four-edge boundary
`dΓ = ofLp '' (σ '' closedParamBoxBdry a b)` form a `C2SurfaceAtlas`. -/
def C2SurfaceAtlas.singlePatch {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj : InjOn σ (closedParamBox a b))
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp)
    (hnb_eq : ∀ (s : Fin 4), ∀ t ∈ Ioo (boxSideLower a s) (boxSideUpper b s),
      nBdry (σ (boxSideParam a b s t)).ofLp = boxSideConormal σ s (boxSideParam a b s t)) :
    C2SurfaceAtlas
      (WithLp.ofLp '' (σ '' closedParamBox a b))
      (WithLp.ofLp '' (σ '' closedParamBoxBdry a b))
      nField nBdry where
  ι := Unit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  nonempty_ι := inferInstance
  lower _ := a
  upper _ := b
  openDom _ := U
  chart _ := σ
  lower_lt_upper _ := hlt
  isOpen_openDom _ := hU
  closedBox_subset _ := hsub
  contDiffOn_chart _ := hσ
  normalCross_ne_zero _ := hnc
  injOn_openBox _ := hinj.mono (openParamBox_subset_closedParamBox a b)
  pairwise_disjoint_openImage i j hij := absurd (Subsingleton.elim i j) hij
  cover_surface := by rw [iUnion_const]
  nField_eq_unitNormal _ := hn_eq
  differentiableAt_nField _ := hn_diff
  isBdry _ := true
  injOn_bdrySide p _ := by
    rcases p with ⟨⟨⟩, s⟩
    have hL_inj : InjOn (boxSideParam a b s) (Ioo (boxSideLower a s) (boxSideUpper b s)) := by
      intro t₁ _ t₂ _ heq
      fin_cases s
      · simpa using congrArg (fun x : ℝ² ↦ x 1) heq
      · simpa using congrArg (fun x : ℝ² ↦ x 1) heq
      · simpa using congrArg (fun x : ℝ² ↦ x 0) heq
      · simpa using congrArg (fun x : ℝ² ↦ x 0) heq
    exact hinj.comp hL_inj fun t ht ↦
      boxSideParam_mem_closedParamBox (fun α ↦ (hlt α).le) s (Ioo_subset_Icc_self ht)
  pairwise_disjoint_bdrySide p q hpq _ _ := by
    rcases p with ⟨⟨⟩, s₁⟩; rcases q with ⟨⟨⟩, s₂⟩
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hpq (Prod.ext rfl h)
    have hdisj_param := boxSideParam_disjoint_open a b hlt s₁ s₂ hs_ne
    rw [Set.disjoint_left]
    rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hle : a ≤ b := fun α ↦ (hlt α).le
    have h1_cl := boxSideParam_mem_closedParamBox hle s₁ (Ioo_subset_Icc_self ht₁)
    have h2_cl := boxSideParam_mem_closedParamBox hle s₂ (Ioo_subset_Icc_self ht₂)
    exact Set.disjoint_left.mp hdisj_param ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hinj h2_cl h1_cl heq⟩
  bdry_subset := by
    rintro x hx
    rw [mem_iUnion₂] at hx
    rcases hx with ⟨p, -, y, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨boxSideParam a b p.2 t,
      mem_closedParamBoxBdry_iff a b _ |>.mpr ⟨p.2, t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩, rfl⟩
  bdry_subset_surface :=
    image_mono (image_mono (closedParamBoxBdry_subset_closedParamBox a b fun α ↦ (hlt α).le))
  measurableSet_bdry := by
    have hσ1 : ContDiffOn ℝ 1 σ U := hσ.of_le (by norm_num)
    have hσ_cont : ContinuousOn σ (closedParamBoxBdry a b) :=
      (hσ1.continuousOn.mono hsub).mono
        (closedParamBoxBdry_subset_closedParamBox a b fun α ↦ (hlt α).le)
    have hcomp_img : IsCompact (WithLp.ofLp '' (σ '' closedParamBoxBdry a b)) :=
      ((isCompact_closedParamBoxBdry a b).image_of_continuousOn hσ_cont).image
        ofLp3CLM'.continuous
    exact hcomp_img.isClosed.measurableSet
  bdry_diff_null := by
    have hsub_pts :
        (WithLp.ofLp '' (σ '' closedParamBoxBdry a b)) \
          (⋃ p ∈ {p : Unit × Fin 4 | true = true},
            WithLp.ofLp '' ((fun t ↦ σ (boxSideParam a b p.2 t)) ''
              Ioo (boxSideLower a p.2) (boxSideUpper b p.2))) ⊆
        ⋃ s : Fin 4,
          ({(σ (boxSideParam a b s (boxSideLower a s))).ofLp} ∪
            {(σ (boxSideParam a b s (boxSideUpper b s))).ofLp}) := by
      rintro x ⟨⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, hnot⟩
      rw [mem_closedParamBoxBdry_iff] at hξ
      rcases hξ with ⟨s, t, ht, rfl⟩
      rw [mem_iUnion]
      refine ⟨s, ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt_u
        · exact Or.inr rfl
        · exfalso; apply hnot
          rw [mem_iUnion₂]
          exact ⟨((), s), rfl, _, ⟨t, ⟨hgt, hlt_u⟩, rfl⟩, rfl⟩
    refine measure_mono_null hsub_pts ?_
    exact measure_iUnion_null fun s ↦
      measure_union_null (euclideanCurveMeasure_singleton _) (euclideanCurveMeasure_singleton _)
  nBdry_eq_conormal p _ := hnb_eq p.2
  seamInv p := p
  seamInv_involutive _ h := by cases h
  seamInv_isBdry _ h := by cases h
  seamInv_ne_self _ h := by cases h
  seam_lower_eq _ h := by cases h
  seam_upper_eq _ h := by cases h
  seam_point_eq _ h := by cases h
  seam_conormal_cancel _ h := by cases h

/-- Data-field characterization of `C2SurfaceAtlas.singlePatch`. -/
theorem C2SurfaceAtlas.singlePatch_def {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj : InjOn σ (closedParamBox a b))
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp)
    (hnb_eq : ∀ (s : Fin 4), ∀ t ∈ Ioo (boxSideLower a s) (boxSideUpper b s),
      nBdry (σ (boxSideParam a b s t)).ofLp = boxSideConormal σ s (boxSideParam a b s t)) :
    let A := C2SurfaceAtlas.singlePatch hlt hU hsub hσ hnc hinj hn_eq hn_diff hnb_eq
    A.ι = Unit ∧ (∀ i, A.lower i = a) ∧ (∀ i, A.upper i = b) ∧
      (∀ i, A.openDom i = U) ∧ (∀ i, A.chart i = σ) ∧ (∀ p, A.isBdry p = true) :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Instance constructor of `IsCompactOrientedC2Surface` for a single embedded `C²` patch. -/
theorem isCompactOrientedC2Surface_singlePatch {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj : InjOn σ (closedParamBox a b))
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp)
    (hnb_eq : ∀ (s : Fin 4), ∀ t ∈ Ioo (boxSideLower a s) (boxSideUpper b s),
      nBdry (σ (boxSideParam a b s t)).ofLp = boxSideConormal σ s (boxSideParam a b s t)) :
    IsCompactOrientedC2Surface
      (WithLp.ofLp '' (σ '' closedParamBox a b))
      (WithLp.ofLp '' (σ '' closedParamBoxBdry a b))
      nField nBdry :=
  .of_atlas (C2SurfaceAtlas.singlePatch hlt hU hsub hσ hnc hinj hn_eq hn_diff hnb_eq)

/-- Top-and-bottom closed boundary `(boxSideParam a b 2 '' Icc (a 0) (b 0)) ∪
(boxSideParam a b 3 '' Icc (a 0) (b 0))` for a `ξ₀`-periodic surface patch (e.g. a closed circular
cylinder or flower-shaped shell). -/
def periodic0ParamBoxBdry (a b : Fin 2 → ℝ) : Set ℝ² :=
  (boxSideParam a b 2 '' Icc (a 0) (b 0)) ∪ (boxSideParam a b 3 '' Icc (a 0) (b 0))

/-- Unfolding characterization of `periodic0ParamBoxBdry`. -/
theorem periodic0ParamBoxBdry_def (a b : Fin 2 → ℝ) :
    periodic0ParamBoxBdry a b =
      (boxSideParam a b 2 '' Icc (a 0) (b 0)) ∪ (boxSideParam a b 3 '' Icc (a 0) (b 0)) :=
  rfl

/-- Membership in `periodic0ParamBoxBdry a b` iff belonging to top (`2`) or bottom (`3`) side. -/
@[simp]
theorem mem_periodic0ParamBoxBdry_iff (a b : Fin 2 → ℝ) (ξ : ℝ²) :
    ξ ∈ periodic0ParamBoxBdry a b ↔
      ξ ∈ boxSideParam a b 2 '' Icc (a 0) (b 0) ∨ ξ ∈ boxSideParam a b 3 '' Icc (a 0) (b 0) :=
  Iff.rfl

private lemma periodic0Patch_bdry_diff_null (σ : ℝ² → ℝ³) (a b : Fin 2 → ℝ) :
    euclideanCurveMeasure
      ((WithLp.ofLp '' (σ '' periodic0ParamBoxBdry a b)) \
        (⋃ p ∈ {p : Unit × Fin 4 |
            (match p.2 with | 0 => false | 1 => false | 2 => true | 3 => true) = true},
          WithLp.ofLp '' ((fun t ↦ σ (boxSideParam a b p.2 t)) ''
            Ioo (boxSideLower a p.2) (boxSideUpper b p.2)))) = 0 := by
  have hsub_pts :
      (WithLp.ofLp '' (σ '' periodic0ParamBoxBdry a b)) \
        (⋃ p ∈ {p : Unit × Fin 4 |
            (match p.2 with | 0 => false | 1 => false | 2 => true | 3 => true) = true},
          WithLp.ofLp '' ((fun t ↦ σ (boxSideParam a b p.2 t)) ''
            Ioo (boxSideLower a p.2) (boxSideUpper b p.2))) ⊆
      ({(σ (boxSideParam a b 2 (a 0))).ofLp} ∪ {(σ (boxSideParam a b 2 (b 0))).ofLp}) ∪
        ({(σ (boxSideParam a b 3 (a 0))).ofLp} ∪ {(σ (boxSideParam a b 3 (b 0))).ofLp}) := by
    rintro x ⟨⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, hnot⟩
    rcases hξ with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · left
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt_u
        · exact Or.inr rfl
        · exfalso; apply hnot; rw [mem_iUnion₂]
          exact ⟨((), 2), rfl, _, ⟨t, ⟨hgt, hlt_u⟩, rfl⟩, rfl⟩
    · right
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt_u
        · exact Or.inr rfl
        · exfalso; apply hnot; rw [mem_iUnion₂]
          exact ⟨((), 3), rfl, _, ⟨t, ⟨hgt, hlt_u⟩, rfl⟩, rfl⟩
  refine measure_mono_null hsub_pts ?_
  exact measure_union_null
    (measure_union_null (euclideanCurveMeasure_singleton _) (euclideanCurveMeasure_singleton _))
    (measure_union_null (euclideanCurveMeasure_singleton _) (euclideanCurveMeasure_singleton _))

private lemma periodic0Patch_seam_conormal_cancel {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hseam_tan0 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 0)
    (hseam_tan1 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 1)
    (p : Unit × Fin 4)
    (hp : (match p.2 with | 0 => false | 1 => false | 2 => true | 3 => true) = false)
    {t : ℝ} (ht : t ∈ Ioo (boxSideLower a p.2) (boxSideUpper b p.2)) :
    let q := match p.2 with | 0 => ((), (1 : Fin 4)) | 1 => ((), 0) | 2 => p | 3 => p
    ‖deriv (fun τ ↦ σ (boxSideParam a b q.2 τ)) t‖ •
        boxSideConormal σ q.2 (boxSideParam a b q.2 t) =
      -(‖deriv (fun τ ↦ σ (boxSideParam a b p.2 τ)) t‖ •
        boxSideConormal σ p.2 (boxSideParam a b p.2 t)) := by
  rcases p with ⟨⟨⟩, s⟩
  have ht1 : t ∈ Ioo (a 1) (b 1) := by fin_cases s <;> simp at hp <;> exact ht
  have hσ1 : ContDiffOn ℝ 1 σ U := hσ.of_le (by norm_num)
  have hU0 : toLp 2 ![b 0, t] ∈ U :=
    hsub ⟨⟨(hlt 0).le, le_rfl⟩, by simpa using Ioo_subset_Icc_self ht1⟩
  have hU1 : toLp 2 ![a 0, t] ∈ U :=
    hsub ⟨⟨le_rfl, (hlt 0).le⟩, by simpa using Ioo_subset_Icc_self ht1⟩
  have hd0 : DifferentiableAt ℝ σ (boxSideParam a b 0 t) :=
    (hσ1.contDiffAt (hU.mem_nhds hU0)).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ σ (boxSideParam a b 1 t) :=
    (hσ1.contDiffAt (hU.mem_nhds hU1)).differentiableAt one_ne_zero
  have hder0 : deriv (fun τ ↦ σ (boxSideParam a b 0 τ)) t =
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 1 := deriv_comp_boxSideParam 0 hd0
  have hder1 : deriv (fun τ ↦ σ (boxSideParam a b 1 τ)) t =
      ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 1 := deriv_comp_boxSideParam 1 hd1
  have hnc_eq : ParametricSurface.normalCross σ (toLp 2 ![b 0, t]) =
      ParametricSurface.normalCross σ (toLp 2 ![a 0, t]) := by
    rw [ParametricSurface.normalCross_def, ParametricSurface.normalCross_def,
      hseam_tan0 t ht1, hseam_tan1 t ht1]
  have hN_eq : ParametricSurface.unitNormal σ (toLp 2 ![b 0, t]) =
      ParametricSurface.unitNormal σ (toLp 2 ![a 0, t]) := by
    simp only [ParametricSurface.unitNormal_def, hnc_eq]
  have hco : boxSideConormal σ 0 (toLp 2 ![b 0, t]) = -boxSideConormal σ 1 (toLp 2 ![a 0, t]) := by
    rw [boxSideConormal_zero, boxSideConormal_one, hN_eq, hseam_tan1 t ht1, conormal_neg_right]
  fin_cases s <;> simp at hp
  · change ‖deriv (fun τ ↦ σ (boxSideParam a b 1 τ)) t‖ • boxSideConormal σ 1 (toLp 2 ![a 0, t]) =
      -(‖deriv (fun τ ↦ σ (boxSideParam a b 0 τ)) t‖ • boxSideConormal σ 0 (toLp 2 ![b 0, t]))
    rw [hder0, hder1, hseam_tan1 t ht1, hco, smul_neg, neg_neg]
  · change ‖deriv (fun τ ↦ σ (boxSideParam a b 0 τ)) t‖ • boxSideConormal σ 0 (toLp 2 ![b 0, t]) =
      -(‖deriv (fun τ ↦ σ (boxSideParam a b 1 τ)) t‖ • boxSideConormal σ 1 (toLp 2 ![a 0, t]))
    rw [hder0, hder1, hseam_tan1 t ht1, hco, smul_neg]

/-- **`ξ₀`-periodic `C²` patch atlas** (e.g. closed circular cylinder or flower-shaped shell):
sides `0` (`ξ₀ = b 0`) and `1` (`ξ₀ = a 0`) form a paired internal seam with canceling outward
conormals, while sides `2` (`ξ₁ = b 1`) and `3` (`ξ₁ = a 1`) form the exterior boundary. -/
def C2SurfaceAtlas.periodic0Patch {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj_halfOpen : InjOn σ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)})
    (hseam_pt : ∀ t ∈ Icc (a 1) (b 1), σ (toLp 2 ![b 0, t]) = σ (toLp 2 ![a 0, t]))
    (hseam_tan0 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 0)
    (hseam_tan1 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 1)
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp)
    (hnb_top : ∀ t ∈ Ioo (a 0) (b 0),
      nBdry (σ (boxSideParam a b 2 t)).ofLp = boxSideConormal σ 2 (boxSideParam a b 2 t))
    (hnb_bot : ∀ t ∈ Ioo (a 0) (b 0),
      nBdry (σ (boxSideParam a b 3 t)).ofLp = boxSideConormal σ 3 (boxSideParam a b 3 t)) :
    C2SurfaceAtlas
      (WithLp.ofLp '' (σ '' closedParamBox a b))
      (WithLp.ofLp '' (σ '' periodic0ParamBoxBdry a b))
      nField nBdry where
  ι := Unit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  nonempty_ι := inferInstance
  lower _ := a
  upper _ := b
  openDom _ := U
  chart _ := σ
  lower_lt_upper _ := hlt
  isOpen_openDom _ := hU
  closedBox_subset _ := hsub
  contDiffOn_chart _ := hσ
  normalCross_ne_zero _ := hnc
  injOn_openBox _ := by
    refine hinj_halfOpen.mono ?_; intro _ h
    exact ⟨Ioo_subset_Ico_self h.1, Ioo_subset_Icc_self h.2⟩
  pairwise_disjoint_openImage i j hij := absurd (Subsingleton.elim i j) hij
  cover_surface := by rw [iUnion_const]
  nField_eq_unitNormal _ := hn_eq
  differentiableAt_nField _ := hn_diff
  isBdry p := match p.2 with | 0 => false | 1 => false | 2 => true | 3 => true
  injOn_bdrySide p hp := by
    rcases p with ⟨⟨⟩, s⟩
    fin_cases s <;> simp at hp
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : boxSideParam a b 2 t₁ ∈ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} :=
        ⟨Ioo_subset_Ico_self ht₁, ⟨(hlt 1).le, le_rfl⟩⟩
      have h2 : boxSideParam a b 2 t₂ ∈ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} :=
        ⟨Ioo_subset_Ico_self ht₂, ⟨(hlt 1).le, le_rfl⟩⟩
      simpa using congrArg (fun x : ℝ² ↦ x 0) (hinj_halfOpen h1 h2 heq)
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : boxSideParam a b 3 t₁ ∈ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} :=
        ⟨Ioo_subset_Ico_self ht₁, ⟨le_rfl, (hlt 1).le⟩⟩
      have h2 : boxSideParam a b 3 t₂ ∈ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} :=
        ⟨Ioo_subset_Ico_self ht₂, ⟨le_rfl, (hlt 1).le⟩⟩
      simpa using congrArg (fun x : ℝ² ↦ x 0) (hinj_halfOpen h1 h2 heq)
  pairwise_disjoint_bdrySide p q hpq hp hq := by
    rcases p with ⟨⟨⟩, s₁⟩; rcases q with ⟨⟨⟩, s₂⟩
    fin_cases s₁ <;> fin_cases s₂ <;> simp at hp hq <;> try exact absurd rfl hpq
    · rw [Set.disjoint_left]
      rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have h1 : boxSideParam a b 2 t₁ ∈ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} :=
        ⟨Ioo_subset_Ico_self ht₁, ⟨(hlt 1).le, le_rfl⟩⟩
      have h2 : boxSideParam a b 3 t₂ ∈ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} :=
        ⟨Ioo_subset_Ico_self ht₂, ⟨le_rfl, (hlt 1).le⟩⟩
      exact (hlt 1).ne (by simpa using congrArg (fun x : ℝ² ↦ x 1) (hinj_halfOpen h2 h1 heq))
    · rw [Set.disjoint_left]
      rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have h1 : boxSideParam a b 3 t₁ ∈ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} :=
        ⟨Ioo_subset_Ico_self ht₁, ⟨le_rfl, (hlt 1).le⟩⟩
      have h2 : boxSideParam a b 2 t₂ ∈ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)} :=
        ⟨Ioo_subset_Ico_self ht₂, ⟨(hlt 1).le, le_rfl⟩⟩
      exact (hlt 1).ne' (by simpa using congrArg (fun x : ℝ² ↦ x 1) (hinj_halfOpen h2 h1 heq))
  bdry_subset := by
    rintro x hx; rw [mem_iUnion₂] at hx; rcases hx with ⟨⟨⟨⟩, s⟩, hs, y, ⟨t, ht, rfl⟩, rfl⟩
    fin_cases s <;> simp at hs
    · exact ⟨_, ⟨_, Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩, rfl⟩
  bdry_subset_surface := by
    refine image_mono (image_mono ?_)
    rintro ξ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨ht, ⟨(hlt 1).le, le_rfl⟩⟩
    · exact ⟨ht, ⟨le_rfl, (hlt 1).le⟩⟩
  measurableSet_bdry := by
    have hsub_pb : periodic0ParamBoxBdry a b ⊆ closedParamBox a b := by
      rintro ξ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨ht, ⟨(hlt 1).le, le_rfl⟩⟩
      · exact ⟨ht, ⟨le_rfl, (hlt 1).le⟩⟩
    have hcomp_pb : IsCompact (periodic0ParamBoxBdry a b) :=
      (isCompact_Icc.image (continuous_boxSideParam a b 2)).union
        (isCompact_Icc.image (continuous_boxSideParam a b 3))
    have hσ1 : ContDiffOn ℝ 1 σ U := hσ.of_le (by norm_num)
    have hσ_cont : ContinuousOn σ (periodic0ParamBoxBdry a b) :=
      (hσ1.continuousOn.mono hsub).mono hsub_pb
    exact ((hcomp_pb.image_of_continuousOn hσ_cont).image
      ofLp3CLM'.continuous).isClosed.measurableSet
  bdry_diff_null := by exact periodic0Patch_bdry_diff_null σ a b
  nBdry_eq_conormal p hp := by
    rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> simp at hp
    · exact hnb_top
    · exact hnb_bot
  seamInv p := match p.2 with | 0 => ((), 1) | 1 => ((), 0) | 2 => p | 3 => p
  seamInv_involutive p hp := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> simp at hp ⊢
  seamInv_isBdry p hp := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> simp at hp ⊢
  seamInv_ne_self p hp := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> simp at hp ⊢
  seam_lower_eq p hp := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> simp at hp <;> rfl
  seam_upper_eq p hp := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> simp at hp <;> rfl
  seam_point_eq p hp t ht := by
    rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> simp at hp
    · exact (hseam_pt t (Ioo_subset_Icc_self ht)).symm
    · exact hseam_pt t (Ioo_subset_Icc_self ht)
  seam_conormal_cancel p hp _ ht := by
    exact periodic0Patch_seam_conormal_cancel hlt hU hsub hσ hseam_tan0 hseam_tan1 p hp ht

/-- Data-field characterization of `C2SurfaceAtlas.periodic0Patch`. -/
theorem C2SurfaceAtlas.periodic0Patch_def {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj_halfOpen : InjOn σ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)})
    (hseam_pt : ∀ t ∈ Icc (a 1) (b 1), σ (toLp 2 ![b 0, t]) = σ (toLp 2 ![a 0, t]))
    (hseam_tan0 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 0)
    (hseam_tan1 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 1)
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp)
    (hnb_top : ∀ t ∈ Ioo (a 0) (b 0),
      nBdry (σ (boxSideParam a b 2 t)).ofLp = boxSideConormal σ 2 (boxSideParam a b 2 t))
    (hnb_bot : ∀ t ∈ Ioo (a 0) (b 0),
      nBdry (σ (boxSideParam a b 3 t)).ofLp = boxSideConormal σ 3 (boxSideParam a b 3 t)) :
    let A := C2SurfaceAtlas.periodic0Patch hlt hU hsub hσ hnc hinj_halfOpen hseam_pt
      hseam_tan0 hseam_tan1 hn_eq hn_diff hnb_top hnb_bot
    A.ι = Unit ∧ (∀ i, A.lower i = a) ∧ (∀ i, A.upper i = b) ∧
      (∀ i, A.openDom i = U) ∧ (∀ i, A.chart i = σ) ∧
      (∀ p, A.isBdry p = match p.2 with | 0 => false | 1 => false | 2 => true | 3 => true) :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Instance constructor of `IsCompactOrientedC2Surface` for a `ξ₀`-periodic `C²` patch. -/
theorem isCompactOrientedC2Surface_periodic0Patch {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj_halfOpen : InjOn σ {ξ : ℝ² | ξ 0 ∈ Ico (a 0) (b 0) ∧ ξ 1 ∈ Icc (a 1) (b 1)})
    (hseam_pt : ∀ t ∈ Icc (a 1) (b 1), σ (toLp 2 ![b 0, t]) = σ (toLp 2 ![a 0, t]))
    (hseam_tan0 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 0)
    (hseam_tan1 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 1)
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp)
    (hnb_top : ∀ t ∈ Ioo (a 0) (b 0),
      nBdry (σ (boxSideParam a b 2 t)).ofLp = boxSideConormal σ 2 (boxSideParam a b 2 t))
    (hnb_bot : ∀ t ∈ Ioo (a 0) (b 0),
      nBdry (σ (boxSideParam a b 3 t)).ofLp = boxSideConormal σ 3 (boxSideParam a b 3 t)) :
    IsCompactOrientedC2Surface
      (WithLp.ofLp '' (σ '' closedParamBox a b))
      (WithLp.ofLp '' (σ '' periodic0ParamBoxBdry a b))
      nField nBdry :=
  .of_atlas (C2SurfaceAtlas.periodic0Patch hlt hU hsub hσ hnc hinj_halfOpen hseam_pt
    hseam_tan0 hseam_tan1 hn_eq hn_diff hnb_top hnb_bot)

end AtlasAndCarrier

end TangentialCalculus

end
