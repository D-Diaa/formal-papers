/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.TangentialCalculus.SurfaceModels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Surface Divergence Contractions, Ergonomic `IsCompactOrientedC2Surface` API, and Witnesses

This module establishes the pointwise vector–tensor contraction identities pairing
`tensorSurfaceDiv` and `dirVecSurfaceGrad`, the ergonomic measure-finiteness, strict area
positivity, corner-safe boundary conormal integrability, Weingarten symmetry, and `C¹` ambient
open-neighborhood wrappers for `[IsCompactOrientedC2Surface Γ dΓ nField nBdry]`, the coupled flat
rectangular patch realization via the 1D fundamental theorem of calculus, and genuine
curved-surface non-vacuity and boundary-flux necessity witnesses on `euclideanSurfaceMeasure`
(`μHE[2]`) and `euclideanCurveMeasure` (`μHE[1]`).

## Main declarations

* `TangentialCalculus.dotProduct_tensorSurfaceDiv_eq`,
  `TangentialCalculus.dotProduct_tensorSurfaceDiv_eq_of_isSymm`: pointwise tensor–vector
  contraction identities pairing `tensorSurfaceDiv` and `dirVecSurfaceGrad` via the Frobenius
  inner product from `TauCeti.Analysis.Matrix.Frobenius`.
* `TangentialCalculus.IsCompactOrientedC2Surface.bdry_subset_surface`,
  `TangentialCalculus.IsCompactOrientedC2Surface.continuousOn_nField`,
  `TangentialCalculus.IsCompactOrientedC2Surface.euclideanSurfaceMeasure_lt_top`,
  `TangentialCalculus.IsCompactOrientedC2Surface.euclideanSurfaceMeasure_pos`,
  `TangentialCalculus.IsCompactOrientedC2Surface.euclideanCurveMeasure_lt_top`: ergonomic geometry
  and measure bounds on compact oriented `C²` surfaces.
* `TangentialCalculus.IsCompactOrientedC2Surface.integrableOn_surface_of_continuousOn`,
  `TangentialCalculus.IsCompactOrientedC2Surface.integrableOn_bdry_subset_of_continuousOn`,
  `TangentialCalculus.IsCompactOrientedC2Surface.integrableOn_bdry_dotProduct_conormal`,
  `TangentialCalculus.IsCompactOrientedC2Surface.integrableOn_bdry_mulVec_conormal`: surface and
  corner-safe boundary conormal integrability criteria requiring zero continuity of `nBdry` across
  corners.
* `TangentialCalculus.IsCompactOrientedC2Surface.isWeingartenMatrix_on_surface`: symmetry and
  normal annihilation of `weingartenMap nField` across all of `Γ` from `C¹` ambient regularity.
* `TangentialCalculus.surfaceDivTheorem_vec_of_contDiffOn`,
  `TangentialCalculus.surfaceDivTheorem_tensor_of_contDiffOn`,
  `TangentialCalculus.surfaceDivTheorem_inPlaneTensor_of_contDiffOn`: `C¹` ambient
  open-neighborhood surface divergence theorems discharging all integrability hypotheses
  automatically.
* `TangentialCalculus.flatRect_div_integral_eq_boundary`,
  `TangentialCalculus.flatRect_tensor_div_integral_eq_boundary`: coupled flat rectangular patch
  realization via the 1D fundamental theorem of calculus and Fubini's theorem.
* `TangentialCalculus.exists_curved_surfaceDivTheorem_vec`,
  `TangentialCalculus.exists_curved_not_surfaceDivTheorem_without_boundary`,
  `TangentialCalculus.exists_curved_surfaceDivTheorem_tensor`: genuine curved-surface (`κ = 2` on
  an upper patch of $\mathbb{S}^2$, `0 < euclideanSurfaceMeasure Γ`) non-vacuity and boundary-flux
  necessity witnesses.
-/

@[expose] public section

open Function Matrix MeasureTheory Measure Set WithLp
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace TangentialCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Pointwise vector–tensor contraction identities -/

section PointwiseContraction

variable (n : Fin 3 → ℝ) {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
variable {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}

/-- **Pointwise vector–tensor contraction identity**:
`(div_Γ A) ⬝ᵥ v + ⟪A, ∇_Γ^{dir} v⟫_ℝ = div_Γ (Aᵀ v)`. -/
theorem dotProduct_tensorSurfaceDiv_eq
    (hA : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) :
    dotProduct (tensorSurfaceDiv n A x) (v x) + ⟪A x, dirVecSurfaceGrad n v x⟫_ℝ =
      vecSurfaceDiv n (fun y ↦ (A y)ᵀ *ᵥ v y) x := by
  rw [vecSurfaceDiv_transpose_mulVec n hA hv, add_comm]

/-- **Symmetric pointwise vector–tensor contraction identity**: when `(A y)ᵀ = A y`,
`(div_Γ A) ⬝ᵥ v + ⟪A, ∇_Γ^{dir} v⟫_ℝ = div_Γ (A v)`. -/
theorem dotProduct_tensorSurfaceDiv_eq_of_isSymm
    (hA : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) (hsymm : ∀ y, (A y)ᵀ = A y) :
    dotProduct (tensorSurfaceDiv n A x) (v x) + ⟪A x, dirVecSurfaceGrad n v x⟫_ℝ =
      vecSurfaceDiv n (fun y ↦ A y *ᵥ v y) x := by
  rw [vecSurfaceDiv_mulVec_of_isSymm n hA hv hsymm, add_comm]

end PointwiseContraction

/-! ### 2. Ergonomic `IsCompactOrientedC2Surface` API -/

section ErgonomicSurfaceAPI

private def ofLp3CLM'' : ℝ³ →L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private def toLp2CLM'' : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def matrixEntryCLM' (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j)

private lemma dotProduct_transpose_mulVec_eq (M : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ) :
    dotProduct (Mᵀ *ᵥ v) w = dotProduct (M *ᵥ w) v := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

private lemma continuousOn_sum_fin3 {X M : Type*}
    [TopologicalSpace X] [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {f : Fin 3 → X → M} {U : Set X} (hf : ∀ i : Fin 3, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, f i x) U := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

/-- Inclusion `dΓ ⊆ Γ` of the boundary into the surface. -/
theorem IsCompactOrientedC2Surface.bdry_subset_surface {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    dΓ ⊆ Γ :=
  let ⟨A⟩ := hS.nonempty_atlas; A.bdry_subset_surface

/-- Nonemptiness of any compact oriented `C²` surface `Γ`. -/
theorem IsCompactOrientedC2Surface.nonempty_surface {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    Γ.Nonempty := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  obtain ⟨i⟩ := A.nonempty_ι
  obtain ⟨ξ, hξ⟩ := nonempty_openParamBox (A.lower_lt_upper i)
  refine ⟨(A.chart i ξ).ofLp, ?_⟩
  exact (Set.ext_iff.mp A.cover_surface _).mpr <| mem_iUnion.mpr
    ⟨i, A.chart i ξ, ⟨ξ, openParamBox_subset_closedParamBox _ _ hξ, rfl⟩, rfl⟩

/-- Unconditional continuity of the unit normal field `nField` on the entire compact surface `Γ`. -/
theorem IsCompactOrientedC2Surface.continuousOn_nField {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    ContinuousOn nField Γ := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  let K : A.ι → Set (Fin 3 → ℝ) :=
    fun i ↦ WithLp.ofLp '' (A.chart i '' closedParamBox (A.lower i) (A.upper i))
  have hK_closed : ∀ i, IsClosed (K i) := fun i ↦ by
    have hσ1 : ContDiffOn ℝ 1 (A.chart i) (A.openDom i) :=
      (A.contDiffOn_chart i).of_le (by norm_num)
    have hcont : ContinuousOn (A.chart i) (closedParamBox (A.lower i) (A.upper i)) :=
      hσ1.continuousOn.mono (A.closedBox_subset i)
    exact (((isCompact_closedParamBox _ _).image_of_continuousOn hcont).image
      ofLp3CLM''.continuous).isClosed
  have hK_cont : ∀ i, ContinuousOn nField (K i) := by
    intro i
    let B := closedParamBox (A.lower i) (A.upper i)
    let f : ℝ² → (Fin 3 → ℝ) := fun ξ ↦ (A.chart i ξ).ofLp
    let u : ℝ² → (Fin 3 → ℝ) := fun ξ ↦ (ParametricSurface.unitNormal (A.chart i) ξ).ofLp
    have hB_comp : IsCompact B := isCompact_closedParamBox (A.lower i) (A.upper i)
    have hσ1 : ContDiffOn ℝ 1 (A.chart i) (A.openDom i) :=
      (A.contDiffOn_chart i).of_le (by norm_num)
    have hf_cont : ContinuousOn f B :=
      ofLp3CLM''.continuous.comp_continuousOn (hσ1.continuousOn.mono (A.closedBox_subset i))
    have hpt_cont : ∀ β : Fin 2,
        ContinuousOn (fun ξ ↦ (ParametricSurface.paramTangent (A.chart i) ξ β).ofLp) B :=
      fun β ↦ ofLp3CLM''.continuous.comp_continuousOn
        (((hσ1.continuousOn_fderiv_of_isOpen (A.isOpen_openDom i) le_rfl).mono
          (A.closedBox_subset i)).clm_apply continuousOn_const)
    have hnc_cont : ContinuousOn (ParametricSurface.normalCross (A.chart i)) B := by
      let toLp3 : (Fin 3 → ℝ) →L[ℝ] ℝ³ :=
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hcross_cont : ContinuousOn
          (fun ξ ↦ crossProduct (ParametricSurface.paramTangent (A.chart i) ξ 0).ofLp
            (ParametricSurface.paramTangent (A.chart i) ξ 1).ofLp) B := by
        rw [continuousOn_pi]
        intro k; fin_cases k <;> simp only [cross_apply] <;>
          exact ((continuousOn_pi.mp (hpt_cont 0) _).mul
            (continuousOn_pi.mp (hpt_cont 1) _)).sub
            ((continuousOn_pi.mp (hpt_cont 0) _).mul
              (continuousOn_pi.mp (hpt_cont 1) _))
      exact toLp3.continuous.comp_continuousOn hcross_cont
    have hu_cont : ContinuousOn u B := by
      have hnorm_ne : ∀ ξ ∈ B, ‖ParametricSurface.normalCross (A.chart i) ξ‖ ≠ 0 :=
        fun ξ hξ ↦ norm_ne_zero_iff.mpr (A.normalCross_ne_zero i ξ (A.closedBox_subset i hξ))
      have hun_cont : ContinuousOn (ParametricSurface.unitNormal (A.chart i)) B :=
        ((continuous_norm.comp_continuousOn hnc_cont).inv₀ hnorm_ne).smul hnc_cont
      exact ofLp3CLM''.continuous.comp_continuousOn hun_cont
    have hK_eq : K i = f '' B := by ext x; simp [K, f, B]
    rw [hK_eq, continuousOn_iff_isClosed]
    intro C hC
    obtain ⟨v, hv_closed, huv⟩ := continuousOn_iff_isClosed.mp hu_cont C hC
    refine ⟨f '' (B ∩ v), ((hB_comp.inter_right hv_closed).image_of_continuousOn
      (hf_cont.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hxC, ξ, hξB, rfl⟩
      have hξu : ξ ∈ u ⁻¹' C ∩ B := by
        refine ⟨?_, hξB⟩
        rw [mem_preimage]
        dsimp only [u, f] at hxC ⊢
        rwa [← A.nField_eq_unitNormal i ξ (A.closedBox_subset i hξB)]
      rw [huv] at hξu
      exact ⟨⟨ξ, ⟨hξB, hξu.1⟩, rfl⟩, ⟨ξ, hξB, rfl⟩⟩
    · rintro ⟨⟨ξ, ⟨hξB, hξv⟩, rfl⟩, -⟩
      have hξu : ξ ∈ u ⁻¹' C ∩ B := huv.symm ▸ ⟨hξv, hξB⟩
      refine ⟨?_, ξ, hξB, rfl⟩
      rw [mem_preimage, A.nField_eq_unitNormal i ξ (A.closedBox_subset i hξB)]
      exact hξu.1
  have hunion : ∀ s : Finset A.ι,
      IsClosed (⋃ i ∈ s, K i) ∧ ContinuousOn nField (⋃ i ∈ s, K i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro i t _ ⟨ht_cl, ht_cont⟩
      rw [Finset.set_biUnion_insert]
      exact ⟨(hK_closed i).union ht_cl, (hK_cont i).union_of_isClosed ht_cont (hK_closed i) ht_cl⟩
  have hcov : Γ = ⋃ i ∈ (Finset.univ : Finset A.ι), K i :=
    A.cover_surface.trans (by ext x; simp [K])
  rw [hcov]
  exact (hunion Finset.univ).2

/-- Finiteness of the 2-dimensional surface Hausdorff measure `euclideanSurfaceMeasure Γ < ⊤`. -/
theorem IsCompactOrientedC2Surface.euclideanSurfaceMeasure_lt_top {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    euclideanSurfaceMeasure Γ < ⊤ := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  rw [A.cover_surface]
  refine lt_of_le_of_lt (measure_iUnion_fintype_le euclideanSurfaceMeasure _) ?_
  rw [ENNReal.sum_lt_top]
  intro i _
  have hσ1 : ContDiffOn ℝ 1 (A.chart i) (A.openDom i) :=
    (A.contDiffOn_chart i).of_le (by norm_num)
  let B := closedParamBox (A.lower i) (A.upper i)
  have hfderiv_cont : ContinuousOn (fun ξ ↦ ‖fderiv ℝ (A.chart i) ξ‖₊) B :=
    continuous_nnNorm.comp_continuousOn
      ((hσ1.continuousOn_fderiv_of_isOpen (A.isOpen_openDom i) le_rfl).mono (A.closedBox_subset i))
  obtain ⟨K, hK⟩ := (isCompact_closedParamBox (A.lower i) (A.upper i)).bddAbove_image hfderiv_cont
  have hconv : Convex ℝ B := by
    let p0 : ℝ² →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
    let p1 : ℝ² →ₗ[ℝ] ℝ := (EuclideanSpace.proj 1).toLinearMap
    have heq : B = (p0 ⁻¹' Icc (A.lower i 0) (A.upper i 0)) ∩
        (p1 ⁻¹' Icc (A.lower i 1) (A.upper i 1)) := rfl
    rw [heq]
    exact ((convex_Icc _ _).linear_preimage p0).inter ((convex_Icc _ _).linear_preimage p1)
  have hlip : LipschitzOnWith K (A.chart i) B :=
    hconv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun ξ hξ ↦ (hσ1.contDiffAt ((A.isOpen_openDom i).mem_nhds
        (A.closedBox_subset i hξ))).differentiableAt one_ne_zero)
      (fun ξ hξ ↦ hK (mem_image_of_mem _ hξ))
  rw [euclideanSurfaceMeasure_image_ofLp]
  refine lt_of_le_of_lt (LipschitzOnWith.euclideanHausdorffMeasure_image_le hlip 2) ?_
  have hbox_lt : (μHE[2] : Measure ℝ²) B < ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    exact (isCompact_closedParamBox (A.lower i) (A.upper i)).measure_lt_top
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hbox_lt

/-- Restriction of `euclideanSurfaceMeasure` to `Γ` is a finite measure. -/
theorem IsCompactOrientedC2Surface.isFiniteMeasure_restrict_surface {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    IsFiniteMeasure (euclideanSurfaceMeasure.restrict Γ) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hS.euclideanSurfaceMeasure_lt_top⟩

private lemma singlePatch_open_integral_one_pos {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ1 : ContDiffOn ℝ 1 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj : InjOn σ (openParamBox a b)) :
    0 < ∫ _ in WithLp.ofLp '' (σ '' openParamBox a b), (1 : ℝ) ∂euclideanSurfaceMeasure := by
  have hdiff_open : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ σ ξ := fun ξ hξ ↦
    (hσ1.contDiffAt
      (hU.mem_nhds (hsub (openParamBox_subset_closedParamBox a b hξ)))).differentiableAt
      one_ne_zero
  have hreg_open : ∀ ξ ∈ openParamBox a b, ParametricSurface.surfaceAreaElement σ ξ ≠ 0 :=
    fun ξ hξ ↦ (ParametricSurface.surfaceAreaElement_ne_zero_iff σ ξ).mpr
      (hnc ξ (hsub (openParamBox_subset_closedParamBox a b hξ)))
  have hpre : WithLp.ofLp ⁻¹' (WithLp.ofLp '' (σ '' openParamBox a b)) =
      σ '' openParamBox a b :=
    preimage_image_eq _ (WithLp.ofLp_injective 2)
  rw [setIntegral_euclideanSurfaceMeasure, hpre,
    ParametricSurface.integral_image_eq_integral_mul_surfaceAreaElement
      (measurableSet_openParamBox a b) hdiff_open hreg_open hinj]
  simp only [one_mul]
  have hdet_cont : ContinuousOn (fun ξ ↦ (ParametricSurface.firstFundForm σ ξ).det)
      (closedParamBox a b) := by
    have hpt_cont : ∀ β : Fin 2, ContinuousOn (fun ξ ↦ ParametricSurface.paramTangent σ ξ β)
        (closedParamBox a b) := fun β ↦
      ((hσ1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).clm_apply continuousOn_const
    have hI : ∀ γ δ : Fin 2, ContinuousOn (fun ξ ↦ ParametricSurface.firstFundForm σ ξ γ δ)
        (closedParamBox a b) := fun γ δ ↦ (hpt_cont γ).inner (hpt_cont δ)
    have hfn : (fun ξ ↦ (ParametricSurface.firstFundForm σ ξ).det) =
        fun ξ ↦ ParametricSurface.firstFundForm σ ξ 0 0 * ParametricSurface.firstFundForm σ ξ 1 1 -
          ParametricSurface.firstFundForm σ ξ 0 1 * ParametricSurface.firstFundForm σ ξ 1 0 :=
      funext fun _ ↦ Matrix.det_fin_two _
    rw [hfn]
    exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
  have harea_cont : ContinuousOn (ParametricSurface.surfaceAreaElement σ) (closedParamBox a b) := by
    have hfn : ParametricSurface.surfaceAreaElement σ =
        fun ξ ↦ √((ParametricSurface.firstFundForm σ ξ).det) :=
      funext (ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm σ)
    rw [hfn]; exact Real.continuous_sqrt.comp_continuousOn hdet_cont
  have hint_open : IntegrableOn (ParametricSurface.surfaceAreaElement σ) (openParamBox a b) :=
    (harea_cont.integrableOn_compact (isCompact_closedParamBox a b)).mono_set
      (openParamBox_subset_closedParamBox a b)
  have hpos_meas : 0 < volume (openParamBox a b) :=
    (isOpen_openParamBox a b).measure_pos volume (nonempty_openParamBox hlt)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun ξ ↦ ParametricSurface.surfaceAreaElement_nonneg σ ξ)
    hint_open]
  refine lt_of_lt_of_le hpos_meas (measure_mono fun ξ hξ ↦ ⟨?_, hξ⟩)
  rw [Function.mem_support]
  exact hreg_open ξ hξ

/-- Strict positivity `0 < euclideanSurfaceMeasure Γ` of the surface area measure. -/
theorem IsCompactOrientedC2Surface.euclideanSurfaceMeasure_pos {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    0 < euclideanSurfaceMeasure Γ := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  obtain ⟨i⟩ := A.nonempty_ι
  let S_i := WithLp.ofLp '' (A.chart i '' openParamBox (A.lower i) (A.upper i))
  have hsub : S_i ⊆ Γ := by
    rw [A.cover_surface]
    refine Subset.trans ?_ (subset_iUnion _ i)
    exact image_mono (image_mono (openParamBox_subset_closedParamBox _ _))
  have hint_pos : 0 < ∫ _ in S_i, (1 : ℝ) ∂euclideanSurfaceMeasure :=
    singlePatch_open_integral_one_pos (A.lower_lt_upper i) (A.isOpen_openDom i)
      (A.closedBox_subset i) ((A.contDiffOn_chart i).of_le (by norm_num))
      (A.normalCross_ne_zero i) (A.injOn_openBox i)
  have hne : euclideanSurfaceMeasure S_i ≠ 0 := by
    intro h0
    rw [setIntegral_measure_zero _ h0] at hint_pos
    exact lt_irrefl 0 hint_pos
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (measure_mono hsub)

/-- Strict positivity of the total surface area `0 < ∫ _ in Γ, 1 ∂euclideanSurfaceMeasure`. -/
theorem IsCompactOrientedC2Surface.integral_one_surface_pos {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    0 < ∫ _ in Γ, (1 : ℝ) ∂euclideanSurfaceMeasure := by
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  exact ENNReal.toReal_pos hS.euclideanSurfaceMeasure_pos.ne' hS.euclideanSurfaceMeasure_lt_top.ne

/-- Finiteness of the 1-dimensional boundary curve Hausdorff measure
`euclideanCurveMeasure dΓ < ⊤`. -/
theorem IsCompactOrientedC2Surface.euclideanCurveMeasure_lt_top {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    euclideanCurveMeasure dΓ < ⊤ := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  let γ : A.ι × Fin 4 → ℝ → ℝ³ :=
    fun p t ↦ A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)
  let I_side : A.ι × Fin 4 → Set ℝ :=
    fun p ↦ Ioo (boxSideLower (A.lower p.1) p.2) (boxSideUpper (A.upper p.1) p.2)
  let U_sides : Set (Fin 3 → ℝ) :=
    ⋃ p ∈ {p : A.ι × Fin 4 | A.isBdry p = true}, WithLp.ofLp '' (γ p '' I_side p)
  have hsub_cov : dΓ ⊆ (dΓ \ U_sides) ∪ U_sides := subset_sdiff_union dΓ U_sides
  refine lt_of_le_of_lt (measure_mono hsub_cov) ?_
  refine lt_of_le_of_lt (measure_union_le (dΓ \ U_sides) U_sides) ?_
  rw [A.bdry_diff_null, zero_add]
  let bdrySet : Finset (A.ι × Fin 4) :=
    (Finset.univ : Finset (A.ι × Fin 4)).filter fun p ↦ A.isBdry p = true
  have hU_eq : U_sides = ⋃ p ∈ bdrySet, WithLp.ofLp '' (γ p '' I_side p) := by
    ext x; simp [U_sides, bdrySet]
  rw [hU_eq]
  refine lt_of_le_of_lt (measure_biUnion_finset_le bdrySet _) ?_
  rw [ENNReal.sum_lt_top]
  intro p _
  rw [euclideanCurveMeasure_image_ofLp]
  have hσ1 : ContDiffOn ℝ 1 (A.chart p.1) (A.openDom p.1) :=
    (A.contDiffOn_chart p.1).of_le (by norm_num)
  let V : Set ℝ := boxSideParam (A.lower p.1) (A.upper p.1) p.2 ⁻¹' A.openDom p.1
  have hV_open : IsOpen V :=
    (A.isOpen_openDom p.1).preimage (continuous_boxSideParam (A.lower p.1) (A.upper p.1) p.2)
  have hV_sub : Icc (boxSideLower (A.lower p.1) p.2) (boxSideUpper (A.upper p.1) p.2) ⊆ V :=
    fun t ht ↦ A.closedBox_subset p.1
      (boxSideParam_mem_closedParamBox (A.lower_le_upper p.1) p.2 ht)
  have hbp_c1 : ContDiff ℝ 1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2) := by
    rcases p with ⟨i, s⟩
    fin_cases s
    · exact toLp2CLM''.contDiff.comp (contDiff_pi.mpr <| Fin.cases contDiff_const
        (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact contDiff_id))
    · exact toLp2CLM''.contDiff.comp (contDiff_pi.mpr <| Fin.cases contDiff_const
        (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact contDiff_id))
    · exact toLp2CLM''.contDiff.comp (contDiff_pi.mpr <| Fin.cases contDiff_id
        (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact contDiff_const))
    · exact toLp2CLM''.contDiff.comp (contDiff_pi.mpr <| Fin.cases contDiff_id
        (fun j ↦ by rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]; exact contDiff_const))
  have hγ_c1 : ContDiffOn ℝ 1 (γ p) V := hσ1.comp hbp_c1.contDiffOn Subset.rfl
  exact euclideanHausdorffMeasure_one_image_lt_top_of_contDiffOn hV_open hV_sub
    Ioo_subset_Icc_self hγ_c1

/-- Restriction of `euclideanCurveMeasure` to any subset `S ⊆ dΓ` is a finite measure. -/
theorem IsCompactOrientedC2Surface.isFiniteMeasure_restrict_bdry_subset {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {S : Set (Fin 3 → ℝ)} (hS_sub : S ⊆ dΓ) :
    IsFiniteMeasure (euclideanCurveMeasure.restrict S) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hS_sub) hS.euclideanCurveMeasure_lt_top⟩

/-- Restriction of `euclideanCurveMeasure` to `dΓ` is a finite measure. -/
theorem IsCompactOrientedC2Surface.isFiniteMeasure_restrict_bdry {Γ dΓ : Set (Fin 3 → ℝ)}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] :
    IsFiniteMeasure (euclideanCurveMeasure.restrict dΓ) :=
  hS.isFiniteMeasure_restrict_bdry_subset Subset.rfl

/-- Every function `f : (Fin 3 → ℝ) → E` continuous on `Γ` is `euclideanSurfaceMeasure`-integrable
on `Γ`. -/
theorem IsCompactOrientedC2Surface.integrableOn_surface_of_continuousOn
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {E : Type*} [NormedAddCommGroup E] {f : (Fin 3 → ℝ) → E}
    (hf : ContinuousOn f Γ) :
    IntegrableOn f Γ euclideanSurfaceMeasure :=
  hf.integrableOn_of_subset_isCompact hS.isCompact_surface hS.measurableSet_surface Subset.rfl
    hS.euclideanSurfaceMeasure_lt_top.ne

/-- Every function `f : (Fin 3 → ℝ) → E` continuous on `Γ` is `euclideanCurveMeasure`-integrable on
any measurable subset `S ⊆ dΓ`. -/
theorem IsCompactOrientedC2Surface.integrableOn_bdry_subset_of_continuousOn
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {E : Type*} [NormedAddCommGroup E] {f : (Fin 3 → ℝ) → E}
    {S : Set (Fin 3 → ℝ)} (hSm : MeasurableSet S) (hS_sub : S ⊆ dΓ)
    (hf : ContinuousOn f Γ) :
    IntegrableOn f S euclideanCurveMeasure :=
  hf.integrableOn_of_subset_isCompact hS.isCompact_surface hSm
    (hS_sub.trans hS.bdry_subset_surface)
    (lt_of_le_of_lt (measure_mono hS_sub) hS.euclideanCurveMeasure_lt_top).ne

/-- Every function `f : (Fin 3 → ℝ) → E` continuous on `Γ` is `euclideanCurveMeasure`-integrable on
`dΓ`. -/
theorem IsCompactOrientedC2Surface.integrableOn_bdry_of_continuousOn
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {E : Type*} [NormedAddCommGroup E] {f : (Fin 3 → ℝ) → E}
    (hf : ContinuousOn f Γ) :
    IntegrableOn f dΓ euclideanCurveMeasure :=
  hS.integrableOn_bdry_subset_of_continuousOn hS.measurableSet_bdry Subset.rfl hf

/-- **Corner-safe boundary conormal flux integrability**: for any vector field `F` continuous on
`Γ` and any measurable subset `S ⊆ dΓ`, `x ↦ F x ⬝ᵥ nBdry x` is `euclideanCurveMeasure`-integrable
on `S`, with **zero** continuity or measurability assumption on `nBdry` at boundary corners. -/
theorem IsCompactOrientedC2Surface.integrableOn_bdry_dotProduct_conormal
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {S : Set (Fin 3 → ℝ)} (hSm : MeasurableSet S) (hS_sub : S ⊆ dΓ)
    (hF : ContinuousOn F Γ) :
    IntegrableOn (fun x ↦ dotProduct (F x) (nBdry x)) S euclideanCurveMeasure := by
  have hint_dΓ : IntegrableOn (fun x ↦ dotProduct (F x) (nBdry x)) dΓ euclideanCurveMeasure := by
    obtain ⟨A⟩ := hS.nonempty_atlas
    rw [integrableOn_euclideanCurveMeasure_iff]
    let bdrySet : Finset (A.ι × Fin 4) :=
      (Finset.univ : Finset (A.ι × Fin 4)).filter fun p ↦ A.isBdry p = true
    let γ : A.ι × Fin 4 → ℝ → ℝ³ :=
      fun p t ↦ A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)
    let I_side : A.ι × Fin 4 → Set ℝ :=
      fun p ↦ Ioo (boxSideLower (A.lower p.1) p.2) (boxSideUpper (A.upper p.1) p.2)
    let E_side : A.ι × Fin 4 → Set ℝ³ := fun p ↦ γ p '' I_side p
    let U_bdry3 : Set ℝ³ := ⋃ p ∈ bdrySet, E_side p
    have hU_sub : U_bdry3 ⊆ WithLp.ofLp ⁻¹' dΓ := by
      rintro y hy
      rw [mem_iUnion₂] at hy
      rcases hy with ⟨p, hp, hyE⟩
      simp only [bdrySet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      apply A.bdry_subset
      rw [mem_iUnion₂]
      exact ⟨p, hp, y, hyE, rfl⟩
    have hU_ae : U_bdry3 =ᵐ[μHE[1]] (WithLp.ofLp ⁻¹' dΓ : Set ℝ³) := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]
      · have hdiff_eq :
            WithLp.ofLp ⁻¹' (dΓ \ ⋃ p ∈ {p : A.ι × Fin 4 | A.isBdry p = true},
              WithLp.ofLp '' E_side p) =
            (WithLp.ofLp ⁻¹' dΓ) \ U_bdry3 := by
          ext y
          simp only [mem_preimage, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, bdrySet,
            Finset.mem_filter, Finset.mem_univ, true_and, U_bdry3]
          constructor
          · rintro ⟨hyd, hnot⟩
            refine ⟨hyd, fun ⟨p, hp, hyE⟩ ↦ hnot ⟨p, hp, y, hyE, rfl⟩⟩
          · rintro ⟨hyd, hnot⟩
            refine ⟨hyd, ?_⟩
            rintro ⟨p, hp, z, hzE, hzy⟩
            have hzy' : z = y := WithLp.ofLp_injective 2 hzy
            exact hnot ⟨p, hp, hzy' ▸ hzE⟩
        have hnull := A.bdry_diff_null
        rw [euclideanCurveMeasure_apply, hdiff_eq] at hnull
        exact hnull
    refine IntegrableOn.congr_set_ae ?_ hU_ae.symm
    rw [integrableOn_finset_iUnion]
    intro p hp
    simp only [bdrySet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hσ1 : ContDiffOn ℝ 1 (A.chart p.1) (A.openDom p.1) :=
      (A.contDiffOn_chart p.1).of_le (by norm_num)
    have hξ_mem_dom : ∀ {t : ℝ}, t ∈ I_side p →
        boxSideParam (A.lower p.1) (A.upper p.1) p.2 t ∈ A.openDom p.1 := fun ht ↦
      A.closedBox_subset p.1
        (boxSideParam_mem_closedParamBox (A.lower_le_upper p.1) p.2 (Ioo_subset_Icc_self ht))
    have hd_γ : ∀ t ∈ I_side p, DifferentiableAt ℝ (γ p) t := fun t ht ↦
      ((hσ1.contDiffAt ((A.isOpen_openDom p.1).mem_nhds
        (hξ_mem_dom ht))).differentiableAt one_ne_zero).comp t
        (differentiableAt_boxSideParam _ _ p.2 t)
    have hreg_γ : ∀ t ∈ I_side p, deriv (γ p) t ≠ 0 := by
      intro t ht
      have hξ_U := hξ_mem_dom ht
      have hd_σ : DifferentiableAt ℝ (A.chart p.1)
          (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t) :=
        (hσ1.contDiffAt ((A.isOpen_openDom p.1).mem_nhds hξ_U)).differentiableAt one_ne_zero
      have hpt_ne : ∀ α : Fin 2,
          ParametricSurface.paramTangent (A.chart p.1)
            (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t) α ≠ 0 := by
        intro α
        refine Fin.cases ?_ (fun j ↦ ?_) α
        · intro h0; apply A.normalCross_ne_zero p.1 _ hξ_U
          change toLp 2 (crossProduct (ParametricSurface.paramTangent _ _ 0).ofLp _) = 0
          rw [h0]; simp
        · rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one]
          intro h0; apply A.normalCross_ne_zero p.1 _ hξ_U
          change toLp 2 (crossProduct _ (ParametricSurface.paramTangent _ _ 1).ofLp) = 0
          rw [h0]; simp
      change deriv (fun τ ↦ A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 τ)) t ≠ 0
      rw [deriv_comp_boxSideParam p.2 hd_σ]
      rcases p with ⟨i, s⟩
      fin_cases s
      · exact hpt_ne 1
      · exact hpt_ne 1
      · exact hpt_ne 0
      · exact hpt_ne 0
    rw [integrableOn_curve_image_iff_integrableOn_mul_norm_deriv measurableSet_Ioo hd_γ hreg_γ
      (A.injOn_bdrySide p hp)]
    have hF_patch : ContinuousOn F
        (WithLp.ofLp '' (A.chart p.1 '' closedParamBox (A.lower p.1) (A.upper p.1))) :=
      hF.mono fun x hx ↦ A.cover_surface.symm ▸ mem_iUnion.mpr ⟨p.1, hx⟩
    have hflux_cont : ∀ α : Fin 2,
        ContinuousOn (fun t ↦ pullbackAreaFlux (A.chart p.1) F
          (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t) α)
          (Icc (boxSideLower (A.lower p.1) p.2) (boxSideUpper (A.upper p.1) p.2)) := fun α ↦
      (continuousOn_pullbackAreaFlux (A.isOpen_openDom p.1) (A.closedBox_subset p.1) hσ1
        (A.normalCross_ne_zero p.1) hF_patch α).comp
        (continuous_boxSideParam (A.lower p.1) (A.upper p.1) p.2).continuousOn
        (fun _ ht ↦ boxSideParam_mem_closedParamBox (A.lower_le_upper p.1) p.2 ht)
    let rhsFn : ℝ → ℝ := fun t ↦
      match p.2 with
      | 0 => pullbackAreaFlux (A.chart p.1) F (boxSideParam (A.lower p.1) (A.upper p.1) 0 t) 0
      | 1 => -pullbackAreaFlux (A.chart p.1) F (boxSideParam (A.lower p.1) (A.upper p.1) 1 t) 0
      | 2 => pullbackAreaFlux (A.chart p.1) F (boxSideParam (A.lower p.1) (A.upper p.1) 2 t) 1
      | 3 => -pullbackAreaFlux (A.chart p.1) F (boxSideParam (A.lower p.1) (A.upper p.1) 3 t) 1
    have hrhs_cont : ContinuousOn rhsFn
        (Icc (boxSideLower (A.lower p.1) p.2) (boxSideUpper (A.upper p.1) p.2)) := by
      rcases p with ⟨i, s⟩
      fin_cases s
      · exact hflux_cont 0
      · exact (hflux_cont 0).neg
      · exact hflux_cont 1
      · exact (hflux_cont 1).neg
    have hrhs_int : IntegrableOn rhsFn (I_side p) :=
      hrhs_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine hrhs_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hξ_U := hξ_mem_dom ht
    have hd_σ : DifferentiableAt ℝ (A.chart p.1)
        (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t) :=
      (hσ1.contDiffAt ((A.isOpen_openDom p.1).mem_nhds hξ_U)).differentiableAt one_ne_zero
    have hnc_t := A.normalCross_ne_zero p.1 _ hξ_U
    change rhsFn t = dotProduct (F (γ p t).ofLp) (nBdry (γ p t).ofLp) * ‖deriv (γ p) t‖
    rw [A.nBdry_eq_conormal p hp t ht]
    rcases p with ⟨i, s⟩
    fin_cases s <;> exact (boxSide_conormal_flux_eq _ hd_σ hnc_t F).symm
  rw [IntegrableOn, ← Set.inter_eq_left.mpr hS_sub, ← Measure.restrict_restrict hSm]
  exact hint_dΓ.integrableOn

/-- **Corner-safe boundary tensor traction integrability**: for any matrix field `A` and vector
field `v` continuous on `Γ` and any measurable subset `S ⊆ dΓ`, `x ↦ (A x *ᵥ nBdry x) ⬝ᵥ v x` is
`euclideanCurveMeasure`-integrable on `S`, with **zero** continuity assumption on `nBdry`. -/
theorem IsCompactOrientedC2Surface.integrableOn_bdry_mulVec_conormal
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {S : Set (Fin 3 → ℝ)} (hSm : MeasurableSet S) (hS_sub : S ⊆ dΓ)
    (hA : ContinuousOn A Γ) (hv : ContinuousOn v Γ) :
    IntegrableOn (fun x ↦ dotProduct (A x *ᵥ nBdry x) (v x)) S euclideanCurveMeasure := by
  have hAtv_cont : ContinuousOn (fun x ↦ (A x)ᵀ *ᵥ v x) Γ := by
    rw [continuousOn_pi]
    intro k
    have hfn : (fun x ↦ ((A x)ᵀ *ᵥ v x) k) =
        fun x ↦ A x 0 k * v x 0 + A x 1 k * v x 1 + A x 2 k * v x 2 := by
      funext x; simp [mulVec, dotProduct, Fin.sum_univ_three]
    rw [hfn]
    have hAik : ∀ i : Fin 3, ContinuousOn (fun x ↦ A x i k) Γ :=
      fun i ↦ (matrixEntryCLM' i k).continuous.comp_continuousOn hA
    exact (((hAik 0).mul (continuousOn_pi.mp hv 0)).add
      ((hAik 1).mul (continuousOn_pi.mp hv 1))).add
      ((hAik 2).mul (continuousOn_pi.mp hv 2))
  exact (hS.integrableOn_bdry_dotProduct_conormal hSm hS_sub hAtv_cont).congr_fun
    (fun x _ ↦ dotProduct_transpose_mulVec_eq (A x) (v x) (nBdry x)) hSm

/-- **Weingarten symmetry and normal annihilation across `Γ`**: if `nField` is `C¹` on an open
neighborhood `Ω ⊇ Γ`, then `IsWeingartenMatrix (nField x) (weingartenMap nField x)` holds at every
point `x ∈ Γ` (including boundary and corner points). -/
theorem IsCompactOrientedC2Surface.isWeingartenMatrix_on_surface
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω)
    (hn : ContDiffOn ℝ 1 nField Ω) :
    ∀ x ∈ Γ, IsWeingartenMatrix (nField x) (weingartenMap nField x) := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  intro x hx
  have hx' : x ∈ ⋃ i : A.ι, WithLp.ofLp '' (A.chart i '' closedParamBox (A.lower i) (A.upper i)) :=
    A.cover_surface ▸ hx
  rw [mem_iUnion] at hx'
  rcases hx' with ⟨i, _, ⟨ξ, hξ, rfl⟩, rfl⟩
  let φ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun r ↦ (A.chart i (toLp2CLM'' r)).ofLp
  let V : Set (Fin 2 → ℝ) := toLp2CLM'' ⁻¹' A.openDom i
  have hV_open : IsOpen V := (A.isOpen_openDom i).preimage toLp2CLM''.continuous
  have hξ_mem_V : ξ.ofLp ∈ V := by
    change toLp 2 ξ.ofLp ∈ A.openDom i
    simpa using A.closedBox_subset i hξ
  have hφ_c2 : ContDiffOn ℝ 2 φ V :=
    ofLp3CLM''.contDiff.comp_contDiffOn
      ((A.contDiffOn_chart i).comp toLp2CLM''.contDiff.contDiffOn Subset.rfl)
  have hφ_at : ContDiffAt ℝ 2 φ ξ.ofLp := hφ_c2.contDiffAt (hV_open.mem_nhds hξ_mem_V)
  have hJ_col : ∀ s ∈ V, ∀ α : Fin 2,
      (fun k ↦ paramJacobian φ s k α) =
        (ParametricSurface.paramTangent (A.chart i) (toLp 2 s) α).ofLp := by
    intro s hs α; ext k
    have hd_s : DifferentiableAt ℝ (A.chart i) (toLp 2 s) :=
      (((A.contDiffOn_chart i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        ((A.isOpen_openDom i).mem_nhds hs)).differentiableAt one_ne_zero
    exact paramJacobian_comp_toLp_ofLp hd_s k α
  have hcross_eq : ∀ s ∈ V,
      crossProduct (fun k ↦ paramJacobian φ s k 0) (fun k ↦ paramJacobian φ s k 1) =
        (ParametricSurface.normalCross (A.chart i) (toLp 2 s)).ofLp := by
    intro s hs
    rw [hJ_col s hs 0, hJ_col s hs 1]; rfl
  have hcross_ne :
      crossProduct (fun k ↦ paramJacobian φ ξ.ofLp k 0)
        (fun k ↦ paramJacobian φ ξ.ofLp k 1) ≠ 0 := by
    rw [hcross_eq ξ.ofLp hξ_mem_V]
    have hnc := A.normalCross_ne_zero i ξ (A.closedBox_subset i hξ)
    intro h0
    apply hnc
    ext k
    simpa using congrFun h0 k
  have hφ_ξ : φ ξ.ofLp = (A.chart i ξ).ofLp := by simp [φ, toLp2CLM'']
  have hn_diff : DifferentiableAt ℝ nField (φ ξ.ofLp) := by
    rw [hφ_ξ]
    exact (hn.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
  have hn_loc : (fun s ↦ nField (φ s)) =ᶠ[𝓝 ξ.ofLp]
      fun s ↦ explicitUnitNormal (paramJacobian φ s) := by
    filter_upwards [hV_open.mem_nhds hξ_mem_V] with s hs
    have hs_dom : toLp 2 s ∈ A.openDom i := hs
    change nField (A.chart i (toLp 2 s)).ofLp = explicitUnitNormal (paramJacobian φ s)
    rw [A.nField_eq_unitNormal i (toLp 2 s) hs_dom, explicitUnitNormal_def, hcross_eq s hs]
    have hnorm : Real.sqrt (dotProduct
        (ParametricSurface.normalCross (A.chart i) (toLp 2 s)).ofLp
        (ParametricSurface.normalCross (A.chart i) (toLp 2 s)).ofLp) =
        ‖ParametricSurface.normalCross (A.chart i) (toLp 2 s)‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [hnorm]; rfl
  simpa [hφ_ξ] using isWeingartenMatrix_weingartenMap_of_parametrized hφ_at hcross_ne hn_diff hn_loc

/-- Continuity of `ambientJacobian v` on an open set `Ω` for any `C¹` vector field `v`. -/
theorem continuousOn_ambientJacobian_of_contDiffOn {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    ContinuousOn (ambientJacobian v) Ω := by
  have heq : ambientJacobian v =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ambientJacobian v x i j • Matrix.single i j (1 : ℝ) := by
    funext x; ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  refine continuousOn_sum_fin3 fun i ↦ continuousOn_sum_fin3 fun j ↦ ?_
  have hvi : ContDiffOn ℝ 1 (fun y ↦ v y i) Ω := contDiffOn_pi.mp hv i
  have hfderiv : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ v y i) x (Pi.single j 1)) Ω :=
    (hvi.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  exact hfderiv.smul continuousOn_const

/-- Continuity of `dirVecSurfaceGrad (nField x) v x` on an open set `Ω`. -/
theorem continuousOn_dirVecSurfaceGrad_of_contDiffOn {nField v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    (hn : ContinuousOn nField Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    ContinuousOn (fun x ↦ dirVecSurfaceGrad (nField x) v x) Ω := by
  have hJ := continuousOn_ambientJacobian_of_contDiffOn hΩ hv
  have heq : (fun x ↦ dirVecSurfaceGrad (nField x) v x) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (∑ k : Fin 3, ambientJacobian v x i k * tangentProj (nField x) k j) •
          Matrix.single i j (1 : ℝ) := by
    funext x; ext a b
    simp [dirVecSurfaceGrad_def, Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  refine continuousOn_sum_fin3 fun i ↦ continuousOn_sum_fin3 fun j ↦ ?_
  have hentry : ContinuousOn
      (fun x ↦ ∑ k : Fin 3, ambientJacobian v x i k * tangentProj (nField x) k j) Ω := by
    refine continuousOn_sum_fin3 fun k ↦ ?_
    have hJik : ContinuousOn (fun x ↦ ambientJacobian v x i k) Ω :=
      (matrixEntryCLM' i k).continuous.comp_continuousOn hJ
    have hPkj : ContinuousOn (fun x ↦ tangentProj (nField x) k j) Ω := by
      have hfn : (fun x ↦ tangentProj (nField x) k j) =
          fun x ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) k j - nField x k * nField x j :=
        funext fun x ↦ tangentProj_apply (nField x) k j
      rw [hfn]
      exact continuousOn_const.sub ((continuousOn_pi.mp hn k).mul (continuousOn_pi.mp hn j))
    exact hJik.mul hPkj
  exact hentry.smul continuousOn_const

/-- Continuity of `vecSurfaceDiv (nField x) v x` on an open set `Ω`. -/
theorem continuousOn_vecSurfaceDiv_of_contDiffOn {nField v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    (hn : ContinuousOn nField Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    ContinuousOn (fun x ↦ vecSurfaceDiv (nField x) v x) Ω := by
  have hdir := continuousOn_dirVecSurfaceGrad_of_contDiffOn hΩ hn hv
  have heq : (fun x ↦ vecSurfaceDiv (nField x) v x) =
      fun x ↦ ∑ i : Fin 3, dirVecSurfaceGrad (nField x) v x i i := by
    funext x; simp [vecSurfaceDiv_def, Matrix.trace]
  rw [heq]
  exact continuousOn_sum_fin3 fun i ↦ (matrixEntryCLM' i i).continuous.comp_continuousOn hdir

/-- Continuity of `meanCurvature nField` on an open set `Ω` for `C¹` `nField`. -/
theorem continuousOn_meanCurvature_of_contDiffOn {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hn : ContDiffOn ℝ 1 nField Ω) :
    ContinuousOn (meanCurvature nField) Ω :=
  continuousOn_vecSurfaceDiv_of_contDiffOn hΩ hn.continuousOn hn

/-- Continuity of `tensorSurfaceDiv (nField x) A x` on an open set `Ω` for `C¹` `A`. -/
theorem continuousOn_tensorSurfaceDiv_of_contDiffOn {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hΩ : IsOpen Ω) (hn : ContinuousOn nField Ω) (hA : ContDiffOn ℝ 1 A Ω) :
    ContinuousOn (fun x ↦ tensorSurfaceDiv (nField x) A x) Ω := by
  rw [continuousOn_pi]
  intro i
  have hrow : ContDiffOn ℝ 1 (fun y j ↦ A y i j) Ω :=
    contDiffOn_pi.mpr fun j ↦ (matrixEntryCLM' i j).contDiff.comp_contDiffOn hA
  exact continuousOn_vecSurfaceDiv_of_contDiffOn hΩ hn hrow

/-- **`C¹` open-neighborhood curved surface divergence theorem (vector form)**:
discharges all differentiability and surface/boundary integrability hypotheses automatically from
`ContDiffOn ℝ 1 nField Ω` and `ContDiffOn ℝ 1 q Ω` on an open neighborhood `Ω ⊇ Γ`. -/
theorem surfaceDivTheorem_vec_of_contDiffOn
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω)
    (hn : ContDiffOn ℝ 1 nField Ω) (hq : ContDiffOn ℝ 1 q Ω) :
    (∫ x in Γ, vecSurfaceDiv (nField x) q x ∂euclideanSurfaceMeasure) =
      (∫ x in Γ, meanCurvature nField x * dotProduct (q x) (nField x) ∂euclideanSurfaceMeasure) +
        ∫ x in dΓ, dotProduct (q x) (nBdry x) ∂euclideanCurveMeasure := by
  have hq_cont : ContinuousOn q Γ := hq.continuousOn.mono hΓΩ
  have hn_cont : ContinuousOn nField Γ := hn.continuousOn.mono hΓΩ
  have hq_diff : ∀ x ∈ Γ, DifferentiableAt ℝ q x :=
    fun x hx ↦ (hq.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
  have hint_div := hS.integrableOn_surface_of_continuousOn
    ((continuousOn_vecSurfaceDiv_of_contDiffOn hΩ hn.continuousOn hq).mono hΓΩ)
  have hdot_cont : ContinuousOn (fun x ↦ dotProduct (q x) (nField x)) Γ := by
    have hfn : (fun x ↦ dotProduct (q x) (nField x)) =
        fun x ↦ ∑ i : Fin 3, q x i * nField x i := rfl
    rw [hfn]
    exact continuousOn_sum_fin3 fun i ↦ (continuousOn_pi.mp hq_cont i).mul
      (continuousOn_pi.mp hn_cont i)
  have hint_curv := hS.integrableOn_surface_of_continuousOn
    (((continuousOn_meanCurvature_of_contDiffOn hΩ hn).mono hΓΩ).mul hdot_cont)
  have hint_bdry := hS.integrableOn_bdry_dotProduct_conormal hS.measurableSet_bdry Subset.rfl
    hq_cont
  exact surfaceDivTheorem_vec hq_cont hq_diff hint_div hint_curv hint_bdry

/-- **`C¹` open-neighborhood curved surface divergence theorem (tensor form)**:
discharges all differentiability and surface/boundary integrability hypotheses automatically from
`ContDiffOn ℝ 1` regularity of `nField`, `A`, and `v` on an open neighborhood `Ω ⊇ Γ`. -/
theorem surfaceDivTheorem_tensor_of_contDiffOn
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω)
    (hn : ContDiffOn ℝ 1 nField Ω) (hA : ContDiffOn ℝ 1 A Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    (∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) A x) (v x) ∂euclideanSurfaceMeasure) +
        (∫ x in Γ, ⟪A x, dirVecSurfaceGrad (nField x) v x⟫_ℝ ∂euclideanSurfaceMeasure) =
      (∫ x in Γ, meanCurvature nField x * dotProduct ((A x)ᵀ *ᵥ v x) (nField x)
          ∂euclideanSurfaceMeasure) +
        ∫ x in dΓ, dotProduct (A x *ᵥ nBdry x) (v x) ∂euclideanCurveMeasure := by
  have hA_cont : ContinuousOn A Γ := hA.continuousOn.mono hΓΩ
  have hv_cont : ContinuousOn v Γ := hv.continuousOn.mono hΓΩ
  have hn_cont : ContinuousOn nField Γ := hn.continuousOn.mono hΓΩ
  have hA_diff : ∀ x ∈ Γ, DifferentiableAt ℝ A x :=
    fun x hx ↦ (hA.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
  have hv_diff : ∀ x ∈ Γ, DifferentiableAt ℝ v x :=
    fun x hx ↦ (hv.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
  have hdivA_cont := (continuousOn_tensorSurfaceDiv_of_contDiffOn hΩ hn.continuousOn hA).mono hΓΩ
  have h1_cont : ContinuousOn (fun x ↦ dotProduct (tensorSurfaceDiv (nField x) A x) (v x)) Γ := by
    have hfn : (fun x ↦ dotProduct (tensorSurfaceDiv (nField x) A x) (v x)) =
        fun x ↦ ∑ i : Fin 3, tensorSurfaceDiv (nField x) A x i * v x i := rfl
    rw [hfn]
    exact continuousOn_sum_fin3 fun i ↦ (continuousOn_pi.mp hdivA_cont i).mul
      (continuousOn_pi.mp hv_cont i)
  have h2_cont : ContinuousOn (fun x ↦ ⟪A x, dirVecSurfaceGrad (nField x) v x⟫_ℝ) Γ :=
    hA_cont.inner ((continuousOn_dirVecSurfaceGrad_of_contDiffOn hΩ hn.continuousOn hv).mono hΓΩ)
  have hcurv_cont : ContinuousOn
      (fun x ↦ meanCurvature nField x * dotProduct ((A x)ᵀ *ᵥ v x) (nField x)) Γ := by
    have hdot_cont : ContinuousOn (fun x ↦ dotProduct ((A x)ᵀ *ᵥ v x) (nField x)) Γ := by
      have hfn : (fun x ↦ dotProduct ((A x)ᵀ *ᵥ v x) (nField x)) =
          fun x ↦ ∑ k : Fin 3, (∑ i : Fin 3, A x i k * v x i) * nField x k := by
        funext x; simp [dotProduct, mulVec]
      rw [hfn]
      exact continuousOn_sum_fin3 fun k ↦
        (continuousOn_sum_fin3 fun i ↦
          ((matrixEntryCLM' i k).continuous.comp_continuousOn hA_cont).mul
            (continuousOn_pi.mp hv_cont i)).mul (continuousOn_pi.mp hn_cont k)
    exact ((continuousOn_meanCurvature_of_contDiffOn hΩ hn).mono hΓΩ).mul hdot_cont
  exact surfaceDivTheorem_tensor hA_cont hv_cont hA_diff hv_diff
    (hS.integrableOn_surface_of_continuousOn h1_cont)
    (hS.integrableOn_surface_of_continuousOn h2_cont)
    (hS.integrableOn_surface_of_continuousOn hcurv_cont)
    (hS.integrableOn_bdry_mulVec_conormal hS.measurableSet_bdry Subset.rfl hA_cont hv_cont)

/-- **`C¹` open-neighborhood curved in-plane tensor surface divergence theorem**:
for an in-plane tensor `A` on `Γ` (`IsInPlaneTensor (nField x) (A x)`), the mean-curvature term
vanishes and `nField` needs no ambient derivative hypothesis (`hS.continuousOn_nField` suffices). -/
theorem surfaceDivTheorem_inPlaneTensor_of_contDiffOn
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry]
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω)
    (hA : ContDiffOn ℝ 1 A Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hinPlane : ∀ x ∈ Γ, IsInPlaneTensor (nField x) (A x)) :
    (∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) A x) (v x) ∂euclideanSurfaceMeasure) +
        (∫ x in Γ, ⟪A x, covVecSurfaceGrad (nField x) v x⟫_ℝ ∂euclideanSurfaceMeasure) =
      ∫ x in dΓ, dotProduct (A x *ᵥ nBdry x) (v x) ∂euclideanCurveMeasure := by
  have hA_cont : ContinuousOn A Γ := hA.continuousOn.mono hΓΩ
  have hv_cont : ContinuousOn v Γ := hv.continuousOn.mono hΓΩ
  have hn_cont : ContinuousOn nField Γ := hS.continuousOn_nField
  have hA_diff : ∀ x ∈ Γ, DifferentiableAt ℝ A x :=
    fun x hx ↦ (hA.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
  have hv_diff : ∀ x ∈ Γ, DifferentiableAt ℝ v x :=
    fun x hx ↦ (hv.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
  have hJA_cont : ∀ i : Fin 3, ContinuousOn (fun x ↦ ambientJacobian (fun y j ↦ A y i j) x) Γ :=
    fun i ↦ (continuousOn_ambientJacobian_of_contDiffOn hΩ
      (contDiffOn_pi.mpr fun j ↦ (matrixEntryCLM' i j).contDiff.comp_contDiffOn hA)).mono hΓΩ
  have hJv_cont : ContinuousOn (ambientJacobian v) Γ :=
    (continuousOn_ambientJacobian_of_contDiffOn hΩ hv).mono hΓΩ
  have hP_cont : ∀ k j : Fin 3, ContinuousOn (fun x ↦ tangentProj (nField x) k j) Γ := by
    intro k j
    have hfn : (fun x ↦ tangentProj (nField x) k j) =
        fun x ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) k j - nField x k * nField x j :=
      funext fun x ↦ tangentProj_apply (nField x) k j
    rw [hfn]
    exact continuousOn_const.sub ((continuousOn_pi.mp hn_cont k).mul (continuousOn_pi.mp hn_cont j))
  have h1_cont : ContinuousOn (fun x ↦ dotProduct (tensorSurfaceDiv (nField x) A x) (v x)) Γ := by
    have hfn : (fun x ↦ dotProduct (tensorSurfaceDiv (nField x) A x) (v x)) =
        fun x ↦ ∑ i : Fin 3,
          (∑ j : Fin 3, ∑ k : Fin 3,
            ambientJacobian (fun y l ↦ A y i l) x j k * tangentProj (nField x) k j) * v x i := by
      funext x
      simp [dotProduct, vecSurfaceDiv_def, dirVecSurfaceGrad_def, Matrix.trace, Matrix.mul_apply]
    rw [hfn]
    exact continuousOn_sum_fin3 fun i ↦
      (continuousOn_sum_fin3 fun j ↦ continuousOn_sum_fin3 fun k ↦
        ((matrixEntryCLM' j k).continuous.comp_continuousOn (hJA_cont i)).mul (hP_cont k j)).mul
        (continuousOn_pi.mp hv_cont i)
  have hdir_cont : ContinuousOn (fun x ↦ dirVecSurfaceGrad (nField x) v x) Γ := by
    have heq : (fun x ↦ dirVecSurfaceGrad (nField x) v x) =
        fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          (∑ k : Fin 3, ambientJacobian v x i k * tangentProj (nField x) k j) •
            Matrix.single i j (1 : ℝ) := by
      funext x; ext a b
      simp [dirVecSurfaceGrad_def, Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [heq]
    exact continuousOn_sum_fin3 fun i ↦ continuousOn_sum_fin3 fun j ↦
      (continuousOn_sum_fin3 fun k ↦
        ((matrixEntryCLM' i k).continuous.comp_continuousOn hJv_cont).mul (hP_cont k j)).smul
        continuousOn_const
  exact surfaceDivTheorem_inPlaneTensor hA_cont hv_cont hA_diff hv_diff hinPlane
    (hS.integrableOn_surface_of_continuousOn h1_cont)
    (hS.integrableOn_surface_of_continuousOn (hA_cont.inner hdir_cont))
    (hS.integrableOn_bdry_mulVec_conormal hS.measurableSet_bdry Subset.rfl hA_cont hv_cont)

end ErgonomicSurfaceAPI

/-! ### 3. Coupled flat rectangular patch realization via the 1D FTC -/

section FlatRectangleFTC

private lemma hasDerivAt_planeSlice0 {f : (Fin 3 → ℝ) → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ![x, y, 0]) :
    HasDerivAt (fun t : ℝ ↦ f ![t, y, 0])
      (fderiv ℝ f ![x, y, 0] (Pi.single 0 1)) x := by
  let L : ℝ →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (Pi.single (0 : Fin 3) 1)
  have hγ : HasDerivAt (fun t : ℝ ↦ ![0, y, 0] + L t) (Pi.single (0 : Fin 3) 1) x := by
    have hL : HasDerivAt L (Pi.single (0 : Fin 3) 1) x := by
      simpa only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (L.hasFDerivAt (x := x)).hasDerivAt
    simpa only [zero_add] using (hasDerivAt_const x (![0, y, 0] : Fin 3 → ℝ)).fun_add hL
  have hγ_eq : (fun t : ℝ ↦ ![0, y, 0] + L t) = fun t : ℝ ↦ ![t, y, 0] := by
    funext t; ext i; fin_cases i <;> simp [L]
  rw [hγ_eq] at hγ
  simpa only [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt x hγ

private lemma hasDerivAt_planeSlice1 {f : (Fin 3 → ℝ) → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ![x, y, 0]) :
    HasDerivAt (fun s : ℝ ↦ f ![x, s, 0])
      (fderiv ℝ f ![x, y, 0] (Pi.single 1 1)) y := by
  let L : ℝ →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (Pi.single (1 : Fin 3) 1)
  have hγ : HasDerivAt (fun s : ℝ ↦ ![x, 0, 0] + L s) (Pi.single (1 : Fin 3) 1) y := by
    have hL : HasDerivAt L (Pi.single (1 : Fin 3) 1) y := by
      simpa only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (L.hasFDerivAt (x := y)).hasDerivAt
    simpa only [zero_add] using (hasDerivAt_const y (![x, 0, 0] : Fin 3 → ℝ)).fun_add hL
  have hγ_eq : (fun s : ℝ ↦ ![x, 0, 0] + L s) = fun s : ℝ ↦ ![x, s, 0] := by
    funext s; ext i; fin_cases i <;> simp [L]
  rw [hγ_eq] at hγ
  simpa only [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt y hγ

/-- **Coupled flat rectangular patch divergence theorem (vector form)**: on `[a, b] × [c, d] × {0}`
with upward normal `planeNormal`, the iterated integral of `vecSurfaceDiv (planeNormal _) q`
equals the sum of the four outward boundary flux integrals, proved directly from the 1D
fundamental theorem of calculus and Fubini's theorem. -/
theorem flatRect_div_integral_eq_boundary {a b c d : ℝ}
    {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hq : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc c d, DifferentiableAt ℝ q ![x, y, 0])
    (hc0 : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ q r 0) ![p.1, p.2, 0] (Pi.single 0 1))
      (Set.uIcc a b ×ˢ Set.uIcc c d))
    (hc1 : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ q r 1) ![p.1, p.2, 0] (Pi.single 1 1))
      (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    (∫ y in c..d, ∫ x in a..b, vecSurfaceDiv (planeNormal ![x, y, 0]) q ![x, y, 0]) =
      ((∫ y in c..d, q ![b, y, 0] 0) - (∫ y in c..d, q ![a, y, 0] 0)) +
        ((∫ x in a..b, q ![x, d, 0] 1) - (∫ x in a..b, q ![x, c, 0] 1)) := by
  let f0 : ℝ → ℝ → ℝ := fun x y ↦ fderiv ℝ (fun r ↦ q r 0) ![x, y, 0] (Pi.single 0 1)
  let f1 : ℝ → ℝ → ℝ := fun x y ↦ fderiv ℝ (fun r ↦ q r 1) ![x, y, 0] (Pi.single 1 1)
  have hq0b : ContinuousOn (fun y ↦ q ![b, y, 0] 0) (Set.uIcc c d) := fun y hy ↦
    (hasDerivAt_planeSlice1
      (differentiableAt_pi.mp (hq b Set.right_mem_uIcc y hy) 0)).continuousAt.continuousWithinAt
  have hq0a : ContinuousOn (fun y ↦ q ![a, y, 0] 0) (Set.uIcc c d) := fun y hy ↦
    (hasDerivAt_planeSlice1
      (differentiableAt_pi.mp (hq a Set.left_mem_uIcc y hy) 0)).continuousAt.continuousWithinAt
  have hq1d : ContinuousOn (fun x ↦ q ![x, d, 0] 1) (Set.uIcc a b) := fun x hx ↦
    (hasDerivAt_planeSlice0
      (differentiableAt_pi.mp (hq x hx d Set.right_mem_uIcc) 1)).continuousAt.continuousWithinAt
  have hq1c : ContinuousOn (fun x ↦ q ![x, c, 0] 1) (Set.uIcc a b) := fun x hx ↦
    (hasDerivAt_planeSlice0
      (differentiableAt_pi.mp (hq x hx c Set.left_mem_uIcc) 1)).continuousAt.continuousWithinAt
  have hf0_x : ∀ y ∈ Set.uIcc c d, IntervalIntegrable (fun x ↦ f0 x y) volume a b := fun y hy ↦
    (hc0.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, hy⟩).intervalIntegrable
  have hf1_x : ∀ y ∈ Set.uIcc c d, IntervalIntegrable (fun x ↦ f1 x y) volume a b := fun y hy ↦
    (hc1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, hy⟩).intervalIntegrable
  have hf1_y : ∀ x ∈ Set.uIcc a b, IntervalIntegrable (fun y ↦ f1 x y) volume c d := fun x hx ↦
    (hc1.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨hx, hy⟩).intervalIntegrable
  have hftc0 : ∀ y ∈ Set.uIcc c d,
      (∫ x in a..b, f0 x y) = q ![b, y, 0] 0 - q ![a, y, 0] 0 := fun y hy ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_planeSlice0 (differentiableAt_pi.mp (hq x hx y hy) 0))
      (hf0_x y hy)
  have hftc1 : ∀ x ∈ Set.uIcc a b,
      (∫ y in c..d, f1 x y) = q ![x, d, 0] 1 - q ![x, c, 0] 1 := fun x hx ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_planeSlice1 (differentiableAt_pi.mp (hq x hx y hy) 1))
      (hf1_y x hx)
  have h1_prod_icc : IntegrableOn (Function.uncurry f1) (Set.uIcc a b ×ˢ Set.uIcc c d) :=
    hc1.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have h1_prod_ioc : IntegrableOn (Function.uncurry f1) (Set.uIoc a b ×ˢ Set.uIoc c d) :=
    h1_prod_icc.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have h1_swap_ioc : IntegrableOn (Function.uncurry fun y x ↦ f1 x y)
      (Set.uIoc c d ×ˢ Set.uIoc a b) := by
    have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ f1 p.2 p.1) (Set.uIcc c d ×ˢ Set.uIcc a b) :=
      hc1.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    exact (hcomp.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have h1_int_y : IntervalIntegrable (fun y ↦ ∫ x in a..b, f1 x y) volume c d := by
    have h : Integrable (Function.uncurry fun y x ↦ f1 x y)
        ((volume.restrict (Set.uIoc c d)).prod (volume.restrict (Set.uIoc a b))) := by
      simpa only [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using h1_swap_ioc
    have hleft := h.integral_prod_left
    let sgn : ℝ := if a ≤ b then 1 else -1
    have heq : (fun y ↦ ∫ x in a..b, f1 x y) =
        fun y ↦ sgn • ∫ x in Set.uIoc a b, f1 x y := by
      funext y
      by_cases hab : a ≤ b
      · simp [sgn, intervalIntegral.integral_of_le hab, hab]
      · have hba : b ≤ a := le_of_not_ge hab
        simp [sgn, intervalIntegral.integral_of_ge hba, Set.uIoc_of_ge hba, hab]
    rw [heq, intervalIntegrable_iff]
    exact hleft.smul sgn
  have h0_int_y : IntervalIntegrable (fun y ↦ ∫ x in a..b, f0 x y) volume c d := by
    rw [intervalIntegrable_iff]
    have hsub : IntegrableOn (fun y ↦ q ![b, y, 0] 0 - q ![a, y, 0] 0) (Set.uIoc c d) volume :=
      intervalIntegrable_iff.mp (hq0b.intervalIntegrable.sub hq0a.intervalIntegrable)
    exact hsub.congr_fun (fun y hy ↦ (hftc0 y (Set.uIoc_subset_uIcc hy)).symm) measurableSet_uIoc
  have hstep1 :
      (∫ y in c..d, ∫ x in a..b, vecSurfaceDiv (planeNormal ![x, y, 0]) q ![x, y, 0]) =
        (∫ y in c..d, ∫ x in a..b, f0 x y) + (∫ y in c..d, ∫ x in a..b, f1 x y) := by
    have hcongr :
        (∫ y in c..d, ∫ x in a..b, vecSurfaceDiv (planeNormal ![x, y, 0]) q ![x, y, 0]) =
          ∫ y in c..d, ((∫ x in a..b, f0 x y) + (∫ x in a..b, f1 x y)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      simp_rw [vecSurfaceDiv_planeNormal]
      exact intervalIntegral.integral_add (hf0_x y hy) (hf1_x y hy)
    rw [hcongr, intervalIntegral.integral_add h0_int_y h1_int_y]
  have hterm0 :
      (∫ y in c..d, ∫ x in a..b, f0 x y) =
        (∫ y in c..d, q ![b, y, 0] 0) - (∫ y in c..d, q ![a, y, 0] 0) := by
    rw [intervalIntegral.integral_congr hftc0,
      intervalIntegral.integral_sub hq0b.intervalIntegrable hq0a.intervalIntegrable]
  have hterm1 :
      (∫ y in c..d, ∫ x in a..b, f1 x y) =
        (∫ x in a..b, q ![x, d, 0] 1) - (∫ x in a..b, q ![x, c, 0] 1) := by
    rw [← intervalIntegral_intervalIntegral_swap h1_prod_ioc,
      intervalIntegral.integral_congr hftc1,
      intervalIntegral.integral_sub hq1d.intervalIntegrable hq1c.intervalIntegrable]
  rw [hstep1, hterm0, hterm1]

/-- **Coupled flat rectangular patch divergence theorem (tensor form)**: on `[a, b] × [c, d] × {0}`
with upward normal `planeNormal`, the iterated integral of
`(div_Γ A) ⬝ᵥ v + ⟪A, ∇_Γ^{dir} v⟫_ℝ` equals the four outward boundary traction-velocity flux
integrals with conormals `±e₀` and `±e₁`. -/
theorem flatRect_tensor_div_integral_eq_boundary {a b c d : ℝ}
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hA : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc c d, DifferentiableAt ℝ A ![x, y, 0])
    (hv : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc c d, DifferentiableAt ℝ v ![x, y, 0])
    (hc0 : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ ((A r)ᵀ *ᵥ v r) 0) ![p.1, p.2, 0] (Pi.single 0 1))
      (Set.uIcc a b ×ˢ Set.uIcc c d))
    (hc1 : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ ((A r)ᵀ *ᵥ v r) 1) ![p.1, p.2, 0] (Pi.single 1 1))
      (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    (∫ y in c..d, ∫ x in a..b,
        (dotProduct (tensorSurfaceDiv (planeNormal ![x, y, 0]) A ![x, y, 0]) (v ![x, y, 0]) +
          ⟪A ![x, y, 0], dirVecSurfaceGrad (planeNormal ![x, y, 0]) v ![x, y, 0]⟫_ℝ)) =
      ((∫ y in c..d, dotProduct (A ![b, y, 0] *ᵥ Pi.single 0 1) (v ![b, y, 0])) -
        (∫ y in c..d, dotProduct (A ![a, y, 0] *ᵥ Pi.single 0 1) (v ![a, y, 0]))) +
      ((∫ x in a..b, dotProduct (A ![x, d, 0] *ᵥ Pi.single 1 1) (v ![x, d, 0])) -
        (∫ x in a..b, dotProduct (A ![x, c, 0] *ᵥ Pi.single 1 1) (v ![x, c, 0]))) := by
  let q : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun r ↦ (A r)ᵀ *ᵥ v r
  have hq_entry : ∀ (r : Fin 3 → ℝ) (k : Fin 3),
      q r k = dotProduct (A r *ᵥ Pi.single k 1) (v r) := fun r k ↦ by
    have h := dotProduct_transpose_mulVec_eq (A r) (v r) (Pi.single k 1)
    simpa [q, dotProduct_single] using h
  have hq_diff : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc c d, DifferentiableAt ℝ q ![x, y, 0] := by
    intro x hx y hy
    rw [differentiableAt_pi]
    intro k
    have hrow : (fun r ↦ q r k) = fun r ↦ ∑ i : Fin 3, A r i k * v r i := by
      funext r; simp [q, mulVec, dotProduct]
    rw [hrow]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    exact ((matrixEntryCLM' i k).differentiableAt.comp ![x, y, 0] (hA x hx y hy)).fun_mul
      (differentiableAt_pi.mp (hv x hx y hy) i)
  have hcongr :
      (∫ y in c..d, ∫ x in a..b,
          (dotProduct (tensorSurfaceDiv (planeNormal ![x, y, 0]) A ![x, y, 0]) (v ![x, y, 0]) +
            ⟪A ![x, y, 0], dirVecSurfaceGrad (planeNormal ![x, y, 0]) v ![x, y, 0]⟫_ℝ)) =
        ∫ y in c..d, ∫ x in a..b, vecSurfaceDiv (planeNormal ![x, y, 0]) q ![x, y, 0] :=
    intervalIntegral.integral_congr fun y hy ↦
      intervalIntegral.integral_congr fun x hx ↦
        dotProduct_tensorSurfaceDiv_eq (planeNormal ![x, y, 0]) (hA x hx y hy) (hv x hx y hy)
  rw [hcongr]
  simpa only [hq_entry] using flatRect_div_integral_eq_boundary hq_diff hc0 hc1

end FlatRectangleFTC

/-! ### 4. Genuine Curved-Surface `euclideanSurfaceMeasure` / `euclideanCurveMeasure` Witnesses -/

section CurvedWitnesses

private def witnessSphereA : Fin 2 → ℝ := ![-1 / 2, -1 / 2]

private def witnessSphereB : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private lemma witnessSphere_lt : ∀ α : Fin 2, witnessSphereA α < witnessSphereB α := by
  intro α; fin_cases α <;> norm_num [witnessSphereA, witnessSphereB]

private lemma witnessSphere_disk :
    ∀ ξ ∈ closedParamBox witnessSphereA witnessSphereB, ξ 0 ^ 2 + ξ 1 ^ 2 < 1 := by
  rintro ξ ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
  simp only [witnessSphereA, witnessSphereB, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0l h0u h1l h1u
  nlinarith

private def witnessSphereSurface : Set (Fin 3 → ℝ) :=
  WithLp.ofLp '' (upperSphereGraphChart '' closedParamBox witnessSphereA witnessSphereB)

private def witnessSphereBdry : Set (Fin 3 → ℝ) :=
  WithLp.ofLp '' (upperSphereGraphChart '' closedParamBoxBdry witnessSphereA witnessSphereB)

private def witnessSphereConormal : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  mongeGraphBdryConormal upperSphereHeight witnessSphereA witnessSphereB

private lemma isCompactOrientedC2Surface_witnessSphere :
    IsCompactOrientedC2Surface witnessSphereSurface witnessSphereBdry sphereUnitNormal
      witnessSphereConormal :=
  isCompactOrientedC2Surface_upperSpherePatch witnessSphere_lt witnessSphere_disk

attribute [local instance] isCompactOrientedC2Surface_witnessSphere

private lemma isUnitNormal_mem_witnessSphereSurface {x : Fin 3 → ℝ}
    (hx : x ∈ witnessSphereSurface) : IsUnitNormal x := by
  rcases hx with ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
  exact isUnitNormal_upperSphereGraphChart (witnessSphere_disk ξ hξ)

private lemma meanCurvature_mem_witnessSphereSurface :
    ∀ x ∈ witnessSphereSurface, meanCurvature sphereUnitNormal x = 2 := fun _ hx ↦
  meanCurvature_sphereUnitNormal_of_isUnitNormal (isUnitNormal_mem_witnessSphereSurface hx)

/-- **Curved-surface non-vacuity witness for `surfaceDivTheorem_vec`**:
on the doubly curved upper spherical patch `Γ ⊂ 𝕊²` over `[-1/2, 1/2]²` equipped with
`euclideanSurfaceMeasure` (`μHE[2]`, `0 < euclideanSurfaceMeasure Γ`) and `euclideanCurveMeasure`
(`μHE[1]`), mean curvature is strictly positive (`κ = 2` everywhere on `Γ`), the radial field
`q(x) = x` has tangential divergence `div_Γ q = 2 > 0` with strictly positive surface integral
`∫_Γ div_Γ q ∂μ_Γ > 0`, and `surfaceDivTheorem_vec` holds unconditionally. -/
theorem exists_curved_surfaceDivTheorem_vec :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry q : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (_ : IsCompactOrientedC2Surface Γ dΓ nField nBdry),
      0 < euclideanSurfaceMeasure Γ ∧
        (∀ x ∈ Γ, IsUnitNormal (nField x)) ∧
        (∀ x ∈ Γ, meanCurvature nField x = 2) ∧
        0 < (∫ x in Γ, vecSurfaceDiv (nField x) q x ∂euclideanSurfaceMeasure) ∧
        (∫ x in Γ, vecSurfaceDiv (nField x) q x ∂euclideanSurfaceMeasure) =
          (∫ x in Γ, meanCurvature nField x * dotProduct (q x) (nField x)
              ∂euclideanSurfaceMeasure) +
            ∫ x in dΓ, dotProduct (q x) (nBdry x) ∂euclideanCurveMeasure := by
  let hS := isCompactOrientedC2Surface_witnessSphere
  let q : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ x
  have hdiv2 : ∀ x ∈ witnessSphereSurface, vecSurfaceDiv (sphereUnitNormal x) q x = 2 := by
    intro x hx
    rw [vecSurfaceDiv_def, dirVecSurfaceGrad_def, ambientJacobian_id, Matrix.one_mul,
      trace_tangentProj_eq_two (hS.isUnitNormal_on_surface x hx)]
  have hint_div : IntegrableOn (fun x ↦ vecSurfaceDiv (sphereUnitNormal x) q x)
      witnessSphereSurface euclideanSurfaceMeasure :=
    (hS.integrableOn_surface_of_continuousOn (continuousOn_const (c := (2 : ℝ)))).congr_fun
      (fun x hx ↦ (hdiv2 x hx).symm) hS.measurableSet_surface
  have hint_curv : IntegrableOn
      (fun x ↦ meanCurvature sphereUnitNormal x * dotProduct (q x) (sphereUnitNormal x))
      witnessSphereSurface euclideanSurfaceMeasure := by
    refine (hS.integrableOn_surface_of_continuousOn (continuousOn_const (c := (2 : ℝ)))).congr_fun
      (fun x hx ↦ ?_) hS.measurableSet_surface
    have hxu := isUnitNormal_mem_witnessSphereSurface hx
    rw [meanCurvature_mem_witnessSphereSurface x hx, sphereUnitNormal_eq_self hxu,
      hxu.dotProduct_self, mul_one]
  have hint_bdry : IntegrableOn (fun x ↦ dotProduct (q x) (witnessSphereConormal x))
      witnessSphereBdry euclideanCurveMeasure :=
    hS.integrableOn_bdry_dotProduct_conormal hS.measurableSet_bdry Subset.rfl
      continuous_id.continuousOn
  have hdiv_pos :
      0 < ∫ x in witnessSphereSurface, vecSurfaceDiv (sphereUnitNormal x) q x
        ∂euclideanSurfaceMeasure := by
    have heq : (∫ x in witnessSphereSurface, vecSurfaceDiv (sphereUnitNormal x) q x
          ∂euclideanSurfaceMeasure) =
        2 * ∫ _ in witnessSphereSurface, (1 : ℝ) ∂euclideanSurfaceMeasure := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hS.measurableSet_surface fun x hx ↦ by rw [hdiv2 x hx, mul_one]
    rw [heq]; linarith [hS.integral_one_surface_pos]
  exact ⟨witnessSphereSurface, witnessSphereBdry, sphereUnitNormal, witnessSphereConormal, q, hS,
    hS.euclideanSurfaceMeasure_pos, hS.isUnitNormal_on_surface,
    meanCurvature_mem_witnessSphereSurface, hdiv_pos,
    surfaceDivTheorem_vec continuous_id.continuousOn (fun _ _ ↦ differentiableAt_id)
      hint_div hint_curv hint_bdry⟩

/-- **Curved-surface boundary-flux necessity witness**:
on the doubly curved upper spherical patch `Γ ⊂ 𝕊²` over `[-1/2, 1/2]²` equipped with
`euclideanSurfaceMeasure` (`μHE[2]`, `0 < euclideanSurfaceMeasure Γ`) and `euclideanCurveMeasure`
(`μHE[1]`), for the horizontal field `q(x) = (x₀, 0, 0)`, omitting the boundary conormal flux
(`∫_{∂Γ} q ⬝ᵥ n_∂Γ ∂μ_{∂Γ}`) strictly violates the divergence identity:
`∫_Γ div_Γ q ∂μ_Γ ≠ ∫_Γ κ (q ⬝ᵥ n) ∂μ_Γ`. -/
theorem exists_curved_not_surfaceDivTheorem_without_boundary :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry q : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (_ : IsCompactOrientedC2Surface Γ dΓ nField nBdry),
      0 < euclideanSurfaceMeasure Γ ∧
        (∀ x ∈ Γ, IsUnitNormal (nField x)) ∧
        (∀ x ∈ Γ, meanCurvature nField x = 2) ∧
        (∫ x in Γ, vecSurfaceDiv (nField x) q x ∂euclideanSurfaceMeasure) ≠
          ∫ x in Γ, meanCurvature nField x * dotProduct (q x) (nField x)
            ∂euclideanSurfaceMeasure := by
  let hS := isCompactOrientedC2Surface_witnessSphere
  let q : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![x 0, 0, 0]
  have hJ_q : ∀ x : Fin 3 → ℝ,
      ambientJacobian q x = Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
    intro x; ext i j
    rw [ambientJacobian_apply]
    fin_cases i
    · change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) x
        (Pi.single j 1) = _
      rw [ContinuousLinearMap.fderiv]
      fin_cases j <;> simp
    · fin_cases j <;> simp [q]
    · fin_cases j <;> simp [q]
  have hdiv_q : ∀ x ∈ witnessSphereSurface,
      vecSurfaceDiv (sphereUnitNormal x) q x = 1 - x 0 ^ 2 := by
    intro x hx
    rw [vecSurfaceDiv_def, dirVecSurfaceGrad_def, hJ_q x,
      sphereUnitNormal_eq_self (isUnitNormal_mem_witnessSphereSurface hx)]
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, tangentProj_apply, sq]
  have hcurv_q : ∀ x ∈ witnessSphereSurface,
      meanCurvature sphereUnitNormal x * dotProduct (q x) (sphereUnitNormal x) =
        2 * x 0 ^ 2 := by
    intro x hx
    rw [meanCurvature_mem_witnessSphereSurface x hx,
      sphereUnitNormal_eq_self (isUnitNormal_mem_witnessSphereSurface hx)]
    simp [q, dotProduct, Fin.sum_univ_three, sq]
  have hdiff_ge : ∀ x ∈ witnessSphereSurface,
      (1 / 4 : ℝ) ≤ vecSurfaceDiv (sphereUnitNormal x) q x -
        meanCurvature sphereUnitNormal x * dotProduct (q x) (sphereUnitNormal x) := by
    intro x hx
    rw [hdiv_q x hx, hcurv_q x hx]
    rcases hx with ⟨_, ⟨ξ, ⟨⟨h0l, h0u⟩, -⟩, rfl⟩, rfl⟩
    simp only [witnessSphereA, witnessSphereB, Matrix.cons_val_zero] at h0l h0u
    have hx0 : (upperSphereGraphChart ξ).ofLp 0 = ξ 0 := by
      rw [upperSphereGraphChart_def, mongeGraphChart_apply_zero]
    rw [hx0]; nlinarith
  have hint_div : IntegrableOn (fun x ↦ vecSurfaceDiv (sphereUnitNormal x) q x)
      witnessSphereSurface euclideanSurfaceMeasure :=
    (hS.integrableOn_surface_of_continuousOn
      (continuous_const.sub ((continuous_apply 0).pow 2)).continuousOn).congr_fun
      (fun x hx ↦ (hdiv_q x hx).symm) hS.measurableSet_surface
  have hint_curv : IntegrableOn
      (fun x ↦ meanCurvature sphereUnitNormal x * dotProduct (q x) (sphereUnitNormal x))
      witnessSphereSurface euclideanSurfaceMeasure :=
    (hS.integrableOn_surface_of_continuousOn
      (continuous_const.mul ((continuous_apply 0).pow 2)).continuousOn).congr_fun
      (fun x hx ↦ (hcurv_q x hx).symm) hS.measurableSet_surface
  have hint_const : IntegrableOn (fun _ : Fin 3 → ℝ ↦ (1 / 4 : ℝ))
      witnessSphereSurface euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn continuousOn_const
  have hle_int :
      (∫ _ in witnessSphereSurface, (1 / 4 : ℝ) ∂euclideanSurfaceMeasure) ≤
        ∫ x in witnessSphereSurface, (vecSurfaceDiv (sphereUnitNormal x) q x -
          meanCurvature sphereUnitNormal x * dotProduct (q x) (sphereUnitNormal x))
          ∂euclideanSurfaceMeasure :=
    setIntegral_mono_on hint_const (hint_div.sub hint_curv) hS.measurableSet_surface hdiff_ge
  have hquarter_pos : 0 < ∫ _ in witnessSphereSurface, (1 / 4 : ℝ) ∂euclideanSurfaceMeasure := by
    have heq : (∫ _ in witnessSphereSurface, (1 / 4 : ℝ) ∂euclideanSurfaceMeasure) =
        (1 / 4 : ℝ) * ∫ _ in witnessSphereSurface, (1 : ℝ) ∂euclideanSurfaceMeasure := by
      rw [← integral_const_mul]; simp
    rw [heq]; linarith [hS.integral_one_surface_pos]
  rw [integral_sub hint_div hint_curv] at hle_int
  refine ⟨witnessSphereSurface, witnessSphereBdry, sphereUnitNormal, witnessSphereConormal, q, hS,
    hS.euclideanSurfaceMeasure_pos, hS.isUnitNormal_on_surface,
    meanCurvature_mem_witnessSphereSurface, ?_⟩
  linarith

/-- **Curved-surface in-plane tensor divergence witness**:
on the doubly curved upper spherical patch `Γ ⊂ 𝕊²` over `[-1/2, 1/2]²` (`κ = 2`,
`0 < euclideanSurfaceMeasure Γ`), taking `A(x) = tangentProj (sphereUnitNormal x)` and `v(x) = x`
gives `div_Γ A(x) = -2 • x` with strictly negative `∫_Γ (div_Γ A) ⬝ᵥ v ∂μ_Γ < 0` balanced by
`∫_Γ ⟪A, ∇_Γ^{cov} v⟫_ℝ ∂μ_Γ > 0` via `surfaceDivTheorem_inPlaneTensor_of_contDiffOn`. -/
theorem exists_curved_surfaceDivTheorem_tensor :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
      (_ : IsCompactOrientedC2Surface Γ dΓ nField nBdry),
      0 < euclideanSurfaceMeasure Γ ∧
        (∀ x ∈ Γ, IsInPlaneTensor (nField x) (A x)) ∧
        (∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) A x) (v x)
            ∂euclideanSurfaceMeasure) < 0 ∧
        (∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) A x) (v x)
            ∂euclideanSurfaceMeasure) +
          (∫ x in Γ, ⟪A x, covVecSurfaceGrad (nField x) v x⟫_ℝ ∂euclideanSurfaceMeasure) =
          ∫ x in dΓ, dotProduct (A x *ᵥ nBdry x) (v x) ∂euclideanCurveMeasure := by
  let hS := isCompactOrientedC2Surface_witnessSphere
  let Ω : Set (Fin 3 → ℝ) := ({0} : Set (Fin 3 → ℝ))ᶜ
  have hΩ : IsOpen Ω := isOpen_compl_singleton
  have hΓΩ : witnessSphereSurface ⊆ Ω :=
    fun _ hx h0 ↦ (isUnitNormal_mem_witnessSphereSurface hx).ne_zero (mem_singleton_iff.mp h0)
  have hn_c1 : ContDiffOn ℝ 1 sphereUnitNormal Ω := by
    intro x hx
    have hx_ne : x ≠ 0 := fun h0 ↦ hx (mem_singleton_iff.mpr h0)
    have hpos : 0 < dotProduct x x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
        fun h0 ↦ hx_ne (dotProduct_self_eq_zero.mp h0.symm)
    have hdot_c1 : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ ↦ dotProduct y y) x := by
      have hfn : (fun y : Fin 3 → ℝ ↦ dotProduct y y) = fun y ↦ ∑ i : Fin 3, y i * y i := rfl
      rw [hfn]
      exact ContDiffAt.sum fun i _ ↦ by
        let pi : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
        exact (pi.contDiff.contDiffAt (x := x)).mul (pi.contDiff.contDiffAt (x := x))
    have hinv_c1 : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ ↦ (Real.sqrt (dotProduct y y))⁻¹) x :=
      (hdot_c1.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
    have hfn : sphereUnitNormal = fun y ↦ (Real.sqrt (dotProduct y y))⁻¹ • y :=
      funext sphereUnitNormal_def
    rw [hfn]
    exact (hinv_c1.smul contDiffAt_id).contDiffWithinAt
  let A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ tangentProj (sphereUnitNormal x)
  have hA_c1 : ContDiffOn ℝ 1 A Ω := by
    have heq : A = fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - sphereUnitNormal x i * sphereUnitNormal x j) •
          Matrix.single i j (1 : ℝ) := by
      funext x; ext i j
      simp [A, tangentProj_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
      (contDiffOn_const.sub
        (((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp_contDiffOn hn_c1).mul
          ((ContinuousLinearMap.proj (R := ℝ) j).contDiff.comp_contDiffOn hn_c1))).smul
        contDiffOn_const
  have hinP : ∀ x ∈ witnessSphereSurface, IsInPlaneTensor (sphereUnitNormal x) (A x) :=
    fun x hx ↦ isInPlaneTensor_tangentProj (hS.isUnitNormal_on_surface x hx)
  have hneg2 : ∀ x ∈ witnessSphereSurface,
      dotProduct (tensorSurfaceDiv (sphereUnitNormal x) A x) x = -2 := by
    intro x hx
    have hxu := isUnitNormal_mem_witnessSphereSurface hx
    rw [tensorSurfaceDiv_tangentProj_sphereUnitNormal hxu, smul_dotProduct,
      hxu.dotProduct_self, smul_eq_mul, mul_one]
  have hneg_int :
      (∫ x in witnessSphereSurface, dotProduct (tensorSurfaceDiv (sphereUnitNormal x) A x) x
          ∂euclideanSurfaceMeasure) < 0 := by
    have heq :
        (∫ x in witnessSphereSurface, dotProduct (tensorSurfaceDiv (sphereUnitNormal x) A x) x
            ∂euclideanSurfaceMeasure) =
          (-2 : ℝ) * ∫ _ in witnessSphereSurface, (1 : ℝ) ∂euclideanSurfaceMeasure := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hS.measurableSet_surface fun x hx ↦ by rw [hneg2 x hx, mul_one]
    rw [heq]; linarith [hS.integral_one_surface_pos]
  exact ⟨witnessSphereSurface, witnessSphereBdry, sphereUnitNormal, witnessSphereConormal, id, A,
    hS, hS.euclideanSurfaceMeasure_pos, hinP, hneg_int,
    surfaceDivTheorem_inPlaneTensor_of_contDiffOn hΩ hΓΩ hA_c1 contDiffOn_id hinP⟩

end CurvedWitnesses

end TangentialCalculus

end
