/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.Complex.HardySpace.HalfPlane

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product Hardy Space `H²(ℂ_+ × 𝔻; E)` and Double Cauchy Reproducing Kernels

Banach-space-valued product Hardy space `H²(ℂ_+ × 𝔻; E)` on `ℂ_+ × 𝔻` with normalized distinguished-
boundary product measure `(4π²)⁻¹ dω dθ` on `iℝ × 𝕋`.

## Main declarations

- Domains & measure: `Complex.halfPlaneDiskOpen`, `Complex.halfPlaneDiskClosed`,
  `Complex.halfPlaneDiskBoundary`, `Complex.halfPlaneDiskMeasure`,
  `Complex.sigmaFinite_imagAxisMeasure`, `Complex.sFinite_imagAxisMeasure`,
  `Complex.sFinite_unitCircleMeasure`, `Complex.sigmaFinite_halfPlaneDiskMeasure`,
  `Complex.ae_mem_halfPlaneDiskBoundary`, `Complex.measurePreserving_star_halfPlaneDiskMeasure`,
  `Complex.integral_comp_star_halfPlaneDiskMeasure`, `Complex.setIntegral_halfPlaneDiskBoundary_eq`,
  `Complex.integral_halfPlaneDiskMeasure_prod`, `Complex.integral_halfPlaneDiskMeasure_prod_symm`,
  `Complex.integral_halfPlaneDiskMeasure_eq`, `Complex.integral_halfPlaneDiskMeasure_eq_symm`.
- Space & norm: `Complex.halfPlaneDiskHardyNormSq`, `Complex.IsInHalfPlaneDiskHardy`,
  `Complex.isInHalfPlaneDiskHardy_def`, linear/CLM closure, `.bilinear_prod`, `.smul_disk`,
  `.mul_disk`, `.smul_disk_right`, `isInHalfPlaneDiskHardy_inv_sub_mul_inv_sub`, and
  `isInHalfPlaneDiskHardy_of_norm_le_div`.
- Integrability & pointwise bound: `IsInHalfPlaneDiskHardy.integrable_mul_smul`,
  `integral_star_div_star_sub_sq_smul_imagAxisMeasure`, `integral_cauchy_prod_smul`,
  `IsInHalfPlaneDiskHardy.norm_le_of_mem_halfPlaneDiskOpen`,
  `IsInHalfPlaneDiskHardy.eq_zero_of_halfPlaneDiskHardyNormSq_eq_zero`.
- Double Cauchy kernels (`lam ∈ openLeftHalfPlane`, `pi ∈ extUnitDisk`):
  `integral_inv_star_sub_mul_inv_star_sub_smul`,
  `integral_inv_star_sub_sq_mul_inv_star_sub_smul`,
  `integral_inv_star_sub_mul_star_div_star_sub_sq_smul`,
  `integral_inv_star_sub_mul_inv_star_sub_sq_smul`,
  `integral_star_div_star_sub_sq_mul_inv_star_sub_smul`, plus `_comp_clm` and `_comp_antilinear`.
- Witnesses: `isInHalfPlaneDiskHardy_witness_pole`, `halfPlaneDiskHardyNormSq_witness_pole`,
  `norm_witness_pole_eq_bound`, sign checks for all five kernels, and non-membership witnesses.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal

namespace Complex

/-! ### Product Domains and Distinguished Boundary Measure -/

section ProductMeasure

/-- The open product domain `ℂ_+ × 𝔻 ⊆ ℂ × ℂ`. -/
def halfPlaneDiskOpen : Set (ℂ × ℂ) := openRightHalfPlane ×ˢ openUnitDisk
/-- The closed product domain `cl(ℂ_+) × cl(𝔻) ⊆ ℂ × ℂ`. -/
def halfPlaneDiskClosed : Set (ℂ × ℂ) := closedRightHalfPlane ×ˢ closedUnitDisk
/-- The distinguished (Shilov) boundary `iℝ × 𝕋 ⊆ ℂ × ℂ`. -/
def halfPlaneDiskBoundary : Set (ℂ × ℂ) := imagAxisSet ×ˢ unitCircleSet
/-- The normalized product measure `(4π²)⁻¹ dω dθ` supported on `iℝ × 𝕋`. -/
def halfPlaneDiskMeasure : Measure (ℂ × ℂ) := imagAxisMeasure.prod unitCircleMeasure
theorem halfPlaneDiskOpen_def : halfPlaneDiskOpen = openRightHalfPlane ×ˢ openUnitDisk := by rfl
theorem halfPlaneDiskClosed_def :
    halfPlaneDiskClosed = closedRightHalfPlane ×ˢ closedUnitDisk := by rfl
theorem halfPlaneDiskBoundary_def :
    halfPlaneDiskBoundary = imagAxisSet ×ˢ unitCircleSet := by rfl
theorem halfPlaneDiskMeasure_def :
    halfPlaneDiskMeasure = imagAxisMeasure.prod unitCircleMeasure := by rfl

@[simp] theorem mem_halfPlaneDiskOpen_iff {p : ℂ × ℂ} :
    p ∈ halfPlaneDiskOpen ↔ 0 < p.1.re ∧ ‖p.2‖ < 1 := by simp [halfPlaneDiskOpen_def]
@[simp] theorem mem_halfPlaneDiskClosed_iff {p : ℂ × ℂ} :
    p ∈ halfPlaneDiskClosed ↔ 0 ≤ p.1.re ∧ ‖p.2‖ ≤ 1 := by simp [halfPlaneDiskClosed_def]
@[simp] theorem mem_halfPlaneDiskBoundary_iff {p : ℂ × ℂ} :
    p ∈ halfPlaneDiskBoundary ↔ p.1.re = 0 ∧ ‖p.2‖ = 1 := by simp [halfPlaneDiskBoundary_def]
theorem isOpen_halfPlaneDiskOpen : IsOpen halfPlaneDiskOpen :=
  isOpen_openRightHalfPlane.prod isOpen_openUnitDisk
theorem isClosed_halfPlaneDiskClosed : IsClosed halfPlaneDiskClosed :=
  isClosed_closedRightHalfPlane.prod isClosed_closedUnitDisk
theorem isClosed_halfPlaneDiskBoundary : IsClosed halfPlaneDiskBoundary :=
  isClosed_imagAxisSet.prod isClosed_sphere
theorem measurableSet_halfPlaneDiskBoundary : MeasurableSet halfPlaneDiskBoundary :=
  isClosed_halfPlaneDiskBoundary.measurableSet
theorem halfPlaneDiskOpen_subset_halfPlaneDiskClosed :
    halfPlaneDiskOpen ⊆ halfPlaneDiskClosed :=
  Set.prod_mono openRightHalfPlane_subset_closedRightHalfPlane fun _ hz ↦
    mem_closedUnitDisk_iff.mpr (mem_openUnitDisk_iff.mp hz).le
theorem halfPlaneDiskBoundary_subset_halfPlaneDiskClosed :
    halfPlaneDiskBoundary ⊆ halfPlaneDiskClosed :=
  Set.prod_mono imagAxisSet_subset_closedRightHalfPlane fun _ hz ↦
    mem_closedUnitDisk_iff.mpr (mem_unitCircleSet_iff.mp hz).le

/-- The normalized imaginary-axis measure `imagAxisMeasure` is `σ`-finite. -/
theorem sigmaFinite_imagAxisMeasure : SigmaFinite imagAxisMeasure := by
  rw [imagAxisMeasure_def]
  refine ⟨⟨{
    set := fun n ↦ imagAxisParam '' (Icc (-(n : ℝ)) (n : ℝ)) ∪ imagAxisSetᶜ
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hm : MeasurableSet (imagAxisParam '' Icc (-(n : ℝ)) (n : ℝ)) :=
        measurableEmbedding_imagAxisParam.measurableSet_image.mpr measurableSet_Icc
      have hcm : MeasurableSet imagAxisSetᶜ := isClosed_imagAxisSet.measurableSet.compl
      rw [smul_apply, smul_eq_mul]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      calc Measure.map imagAxisParam volume
            (imagAxisParam '' Icc (-(n : ℝ)) (n : ℝ) ∪ imagAxisSetᶜ)
          ≤ Measure.map imagAxisParam volume (imagAxisParam '' Icc (-(n : ℝ)) (n : ℝ)) +
            Measure.map imagAxisParam volume imagAxisSetᶜ := measure_union_le _ _
        _ = volume (Icc (-(n : ℝ)) (n : ℝ)) + 0 := by
            rw [Measure.map_apply measurableEmbedding_imagAxisParam.measurable hm,
              preimage_image_eq _ injective_imagAxisParam,
              Measure.map_apply measurableEmbedding_imagAxisParam.measurable hcm,
              show imagAxisParam ⁻¹' imagAxisSetᶜ = ∅ by ext ω; simp, measure_empty]
        _ < ⊤ := by simp [Real.volume_Icc]
    spanning := by
      ext s; simp only [mem_iUnion, mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hs : s ∈ imagAxisSet
      · obtain ⟨n, hn⟩ := exists_nat_ge |s.im|
        refine ⟨n, Or.inl ⟨s.im, ⟨by linarith [neg_abs_le s.im],
          (le_abs_self s.im).trans hn⟩, ?_⟩⟩
        apply Complex.ext <;> simp [imagAxisParam_def, mem_imagAxisSet_iff.mp hs]
      · exact ⟨0, Or.inr hs⟩ }⟩⟩

/-- `imagAxisMeasure` is `s`-finite. -/
theorem sFinite_imagAxisMeasure : SFinite imagAxisMeasure :=
  have := sigmaFinite_imagAxisMeasure; inferInstance
/-- `unitCircleMeasure` is `s`-finite (in fact a probability measure). -/
theorem sFinite_unitCircleMeasure : SFinite unitCircleMeasure :=
  have := isProbabilityMeasure_unitCircleMeasure; inferInstance
/-- The product boundary measure `halfPlaneDiskMeasure` is `σ`-finite. -/
theorem sigmaFinite_halfPlaneDiskMeasure : SigmaFinite halfPlaneDiskMeasure := by
  have := sigmaFinite_imagAxisMeasure; have := isProbabilityMeasure_unitCircleMeasure
  rw [halfPlaneDiskMeasure_def]; infer_instance
/-- `halfPlaneDiskMeasure` is `s`-finite. -/
theorem sFinite_halfPlaneDiskMeasure : SFinite halfPlaneDiskMeasure :=
  have := sigmaFinite_halfPlaneDiskMeasure; inferInstance

/-- Characterization of `AEStronglyMeasurable` with respect to `imagAxisMeasure`. -/
theorem aestronglyMeasurable_imagAxisMeasure_iff {F : Type*} [TopologicalSpace F] {f : ℂ → F} :
    AEStronglyMeasurable f imagAxisMeasure ↔
      AEStronglyMeasurable (fun ω : ℝ ↦ f (I * (ω : ℂ))) volume := by
  have hc₀ : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))).ne'
  have hcomp : f ∘ imagAxisParam = fun ω : ℝ ↦ f (I * (ω : ℂ)) :=
    funext fun ω ↦ congrArg f (imagAxisParam_def ω)
  rw [imagAxisMeasure_def, ← hcomp]
  refine ⟨fun ⟨g, hg, hfg⟩ ↦ ?_, fun hf ↦ ?_⟩
  · rw [Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc₀] at hfg
    exact measurableEmbedding_imagAxisParam.aestronglyMeasurable_map_iff.mp ⟨g, hg, hfg⟩
  · obtain ⟨g, hg, hfg⟩ := measurableEmbedding_imagAxisParam.aestronglyMeasurable_map_iff.mpr hf
    exact ⟨g, hg, by rwa [Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc₀]⟩

/-- Almost every point with respect to `halfPlaneDiskMeasure` lies on `iℝ × 𝕋`. -/
theorem ae_mem_halfPlaneDiskBoundary :
    ∀ᵐ p ∂halfPlaneDiskMeasure, p ∈ halfPlaneDiskBoundary := by
  have := sFinite_imagAxisMeasure; have := sFinite_unitCircleMeasure
  rw [halfPlaneDiskMeasure_def,
    Measure.ae_prod_mem_iff_ae_ae_mem measurableSet_halfPlaneDiskBoundary]
  exact ae_mem_imagAxisSet.mono fun _ hs ↦ ae_mem_unitCircleSet.mono fun _ hz ↦ ⟨hs, hz⟩
private lemma measurableEmbedding_star_prod : MeasurableEmbedding (star : ℂ × ℂ → ℂ × ℂ) :=
  (Complex.conjCLE.toHomeomorph.prodCongr Complex.conjCLE.toHomeomorph).measurableEmbedding

/-- Componentwise complex conjugation `star : ℂ × ℂ → ℂ × ℂ` preserves `halfPlaneDiskMeasure`. -/
theorem measurePreserving_star_halfPlaneDiskMeasure :
    MeasurePreserving (star : ℂ × ℂ → ℂ × ℂ) halfPlaneDiskMeasure halfPlaneDiskMeasure := by
  have := sigmaFinite_imagAxisMeasure; have := isProbabilityMeasure_unitCircleMeasure
  rw [halfPlaneDiskMeasure_def]
  exact measurePreserving_star_imagAxisMeasure.prod measurePreserving_star_unitCircleMeasure

/-- Componentwise conjugation leaves integrals against `halfPlaneDiskMeasure` invariant. -/
theorem integral_comp_star_halfPlaneDiskMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℂ × ℂ → F) :
    ∫ p, f (star p) ∂halfPlaneDiskMeasure = ∫ p, f p ∂halfPlaneDiskMeasure :=
  measurePreserving_star_halfPlaneDiskMeasure.integral_comp measurableEmbedding_star_prod f

/-- Restricting an integral against `halfPlaneDiskMeasure` to `iℝ × 𝕋` leaves it unchanged. -/
theorem setIntegral_halfPlaneDiskBoundary_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ × ℂ → F) :
    ∫ p in halfPlaneDiskBoundary, f p ∂halfPlaneDiskMeasure = ∫ p, f p ∂halfPlaneDiskMeasure := by
  rw [Measure.restrict_eq_self_of_ae_mem ae_mem_halfPlaneDiskBoundary]

/-- Fubini's theorem on `halfPlaneDiskMeasure` (`unitCircleMeasure` inner). -/
theorem integral_halfPlaneDiskMeasure_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ × ℂ → F} (hf : Integrable f halfPlaneDiskMeasure) :
    ∫ p, f p ∂halfPlaneDiskMeasure =
      ∫ s, (∫ ξ, f (s, ξ) ∂unitCircleMeasure) ∂imagAxisMeasure := by
  have := sFinite_imagAxisMeasure; have := sFinite_unitCircleMeasure
  rw [halfPlaneDiskMeasure_def] at hf ⊢; exact integral_prod f hf

/-- Symmetric Fubini's theorem on `halfPlaneDiskMeasure` (`imagAxisMeasure` inner). -/
theorem integral_halfPlaneDiskMeasure_prod_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ × ℂ → F} (hf : Integrable f halfPlaneDiskMeasure) :
    ∫ p, f p ∂halfPlaneDiskMeasure =
      ∫ ξ, (∫ s, f (s, ξ) ∂imagAxisMeasure) ∂unitCircleMeasure := by
  have := sFinite_imagAxisMeasure; have := sFinite_unitCircleMeasure
  rw [halfPlaneDiskMeasure_def] at hf ⊢; exact integral_prod_symm f hf

/-- Parametric Bochner integral formula on `halfPlaneDiskMeasure` (`ω` outer, `θ` inner). -/
theorem integral_halfPlaneDiskMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ × ℂ → F} (hf : Integrable f halfPlaneDiskMeasure) :
    ∫ p, f p ∂halfPlaneDiskMeasure = (4 * Real.pi ^ 2)⁻¹ •
      ∫ ω : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f (I * (ω : ℂ), exp (I * (θ : ℂ))) := by
  rw [integral_halfPlaneDiskMeasure_prod hf, integral_imagAxisMeasure_eq]
  simp_rw [integral_unitCircleMeasure_eq, unitCircleParam_def]
  rw [integral_smul, smul_smul]; congr 1; field_simp [Real.pi_ne_zero]; ring

/-- Parametric Bochner integral formula on `halfPlaneDiskMeasure` (`θ` outer, `ω` inner). -/
theorem integral_halfPlaneDiskMeasure_eq_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ × ℂ → F} (hf : Integrable f halfPlaneDiskMeasure) :
    ∫ p, f p ∂halfPlaneDiskMeasure = (4 * Real.pi ^ 2)⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ω : ℝ, f (I * (ω : ℂ), exp (I * (θ : ℂ))) := by
  rw [integral_halfPlaneDiskMeasure_prod_symm hf, integral_unitCircleMeasure_eq]
  simp_rw [integral_imagAxisMeasure_eq, unitCircleParam_def]
  rw [intervalIntegral.integral_smul, smul_smul]; congr 1; field_simp [Real.pi_ne_zero]; ring

/-- Product integrability on `halfPlaneDiskMeasure` for factorized maps into a normed ring. -/
theorem integrable_mul_prod_halfPlaneDiskMeasure {R : Type*} [NormedRing R]
    {f g : ℂ → R} (hf : Integrable f imagAxisMeasure) (hg : Integrable g unitCircleMeasure) :
    Integrable (fun p : ℂ × ℂ ↦ f p.1 * g p.2) halfPlaneDiskMeasure := by
  have := sFinite_imagAxisMeasure; have := sFinite_unitCircleMeasure; exact hf.mul_prod hg

end ProductMeasure

/-! ### Product Hardy Space `H²(ℂ_+ × 𝔻; E)` -/

section NormSq

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared product Hardy norm `‖F‖²_{H²(ℂ_+ × 𝔻)} = ∫_{iℝ × 𝕋} ‖F(s, ξ)‖² dμ(s, ξ)`. -/
def halfPlaneDiskHardyNormSq (F : ℂ × ℂ → E) : ℝ := ∫ p, ‖F p‖ ^ 2 ∂halfPlaneDiskMeasure
theorem halfPlaneDiskHardyNormSq_def (F : ℂ × ℂ → E) :
    halfPlaneDiskHardyNormSq F = ∫ p, ‖F p‖ ^ 2 ∂halfPlaneDiskMeasure := by rfl
theorem halfPlaneDiskHardyNormSq_nonneg (F : ℂ × ℂ → E) : 0 ≤ halfPlaneDiskHardyNormSq F :=
  integral_nonneg fun _ ↦ sq_nonneg _
@[simp] theorem halfPlaneDiskHardyNormSq_zero :
    halfPlaneDiskHardyNormSq (fun _ : ℂ × ℂ ↦ (0 : E)) = 0 := by simp [halfPlaneDiskHardyNormSq_def]
@[simp] theorem halfPlaneDiskHardyNormSq_neg (F : ℂ × ℂ → E) :
    halfPlaneDiskHardyNormSq (fun p ↦ -F p) = halfPlaneDiskHardyNormSq F := by
  simp [halfPlaneDiskHardyNormSq_def]
theorem halfPlaneDiskHardyNormSq_eq_integral {F : ℂ × ℂ → E}
    (hF : Integrable (fun p : ℂ × ℂ ↦ ‖F p‖ ^ 2) halfPlaneDiskMeasure) :
    halfPlaneDiskHardyNormSq F = (4 * Real.pi ^ 2)⁻¹ *
      ∫ ω : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (I * (ω : ℂ), exp (I * (θ : ℂ)))‖ ^ 2 := by
  simpa [halfPlaneDiskHardyNormSq_def, smul_eq_mul] using integral_halfPlaneDiskMeasure_eq hF
theorem halfPlaneDiskHardyNormSq_eq_integral_symm {F : ℂ × ℂ → E}
    (hF : Integrable (fun p : ℂ × ℂ ↦ ‖F p‖ ^ 2) halfPlaneDiskMeasure) :
    halfPlaneDiskHardyNormSq F = (4 * Real.pi ^ 2)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ω : ℝ, ‖F (I * (ω : ℂ), exp (I * (θ : ℂ)))‖ ^ 2 := by
  simpa [halfPlaneDiskHardyNormSq_def, smul_eq_mul] using integral_halfPlaneDiskMeasure_eq_symm hF
private lemma norm_add_sq_le {u v : E} : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_add_le u v; nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v)]

end NormSq

section ProductHardyDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem halfPlaneDiskHardyNormSq_smul (c : ℂ) (F : ℂ × ℂ → E) :
    halfPlaneDiskHardyNormSq (fun p ↦ c • F p) = ‖c‖ ^ 2 * halfPlaneDiskHardyNormSq F := by
  simp only [halfPlaneDiskHardyNormSq_def, norm_smul, mul_pow, integral_const_mul]

/-- The squared product Hardy norm of `p ↦ f p.1 • g p.2` factorizes as
`halfPlaneHardyNormSq f * unitDiskHardyNormSq g`. -/
theorem halfPlaneDiskHardyNormSq_smul_prod {f : ℂ → ℂ} {g : ℂ → E} :
    halfPlaneDiskHardyNormSq (fun p : ℂ × ℂ ↦ f p.1 • g p.2) =
      halfPlaneHardyNormSq f * unitDiskHardyNormSq g := by
  have := sFinite_imagAxisMeasure; have := sFinite_unitCircleMeasure
  rw [halfPlaneDiskHardyNormSq_def, halfPlaneDiskMeasure_def, halfPlaneHardyNormSq_def,
    unitDiskHardyNormSq_def]
  simpa only [norm_smul, mul_pow] using
    integral_prod_mul (μ := imagAxisMeasure) (ν := unitCircleMeasure)
      (fun s ↦ ‖f s‖ ^ 2) (fun ξ ↦ ‖g ξ‖ ^ 2)

/-- Membership in the product Hardy space `H²(ℂ_+ × 𝔻; E)`. -/
structure IsInHalfPlaneDiskHardy (F : ℂ × ℂ → E) : Prop where
  /-- Joint holomorphicity on `ℂ_+ × 𝔻`. -/
  differentiableOn : DifferentiableOn ℂ F halfPlaneDiskOpen
  /-- Uniform `L²` bound across interior slices `(η + iℝ) × r𝕋` for `η > 0`, `r ∈ (0, 1)`. -/
  exists_norm_sq_bound : ∃ M : ℝ, ∀ η : ℝ, 0 < η → ∀ r : ℝ, 0 < r → r < 1 →
    Integrable (fun ω : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
      ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2) volume ∧
      (∫ ω : ℝ, ∫ θ in (0 : ℝ)..(2 * π),
        ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2) ≤ M
  /-- Strong measurability of the boundary trace on `iℝ × 𝕋`. -/
  aestronglyMeasurable : AEStronglyMeasurable F halfPlaneDiskMeasure
  /-- Square-integrability of the boundary trace on `iℝ × 𝕋`. -/
  integrable_norm_sq : Integrable (fun p : ℂ × ℂ ↦ ‖F p‖ ^ 2) halfPlaneDiskMeasure
  /-- Half-plane Hardy slices for every interior parameter `ξ ∈ 𝔻`. -/
  halfPlane_slice_open : ∀ ξ ∈ openUnitDisk, IsInHalfPlaneHardy (fun s ↦ F (s, ξ))
  /-- Half-plane Hardy slices for `unitCircleMeasure`-a.e. boundary parameter `ξ ∈ 𝕋`. -/
  halfPlane_slice_ae : ∀ᵐ ξ ∂unitCircleMeasure, IsInHalfPlaneHardy (fun s ↦ F (s, ξ))
  /-- Disc Hardy slices for every interior frequency `s ∈ ℂ_+`. -/
  disk_slice_open : ∀ s ∈ openRightHalfPlane, IsInUnitDiskHardy (fun ξ ↦ F (s, ξ))
  /-- Disc Hardy slices for `imagAxisMeasure`-a.e. boundary frequency `s ∈ iℝ`. -/
  disk_slice_ae : ∀ᵐ s ∂imagAxisMeasure, IsInUnitDiskHardy (fun ξ ↦ F (s, ξ))
theorem isInHalfPlaneDiskHardy_def (F : ℂ × ℂ → E) :
    IsInHalfPlaneDiskHardy F ↔
      DifferentiableOn ℂ F halfPlaneDiskOpen ∧
      (∃ M : ℝ, ∀ η : ℝ, 0 < η → ∀ r : ℝ, 0 < r → r < 1 →
        Integrable (fun ω : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
          ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2) volume ∧
        (∫ ω : ℝ, ∫ θ in (0 : ℝ)..(2 * π),
          ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2) ≤ M) ∧
      AEStronglyMeasurable F halfPlaneDiskMeasure ∧
      Integrable (fun p : ℂ × ℂ ↦ ‖F p‖ ^ 2) halfPlaneDiskMeasure ∧
      (∀ ξ ∈ openUnitDisk, IsInHalfPlaneHardy (fun s ↦ F (s, ξ))) ∧
      (∀ᵐ ξ ∂unitCircleMeasure, IsInHalfPlaneHardy (fun s ↦ F (s, ξ))) ∧
      (∀ s ∈ openRightHalfPlane, IsInUnitDiskHardy (fun ξ ↦ F (s, ξ))) ∧
      (∀ᵐ s ∂imagAxisMeasure, IsInUnitDiskHardy (fun ξ ↦ F (s, ξ))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
theorem IsInHalfPlaneDiskHardy.differentiableOn_fst {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {ξ : ℂ} (hξ : ξ ∈ openUnitDisk) :
    DifferentiableOn ℂ (fun s ↦ F (s, ξ)) openRightHalfPlane :=
  (hF.halfPlane_slice_open ξ hξ).differentiableOn
theorem IsInHalfPlaneDiskHardy.differentiableOn_snd {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    DifferentiableOn ℂ (fun ξ ↦ F (s, ξ)) openUnitDisk :=
  (hF.disk_slice_open s hs).differentiableOn
private lemma slice_continuous {F : ℂ × ℂ → E} (hd : DifferentiableOn ℂ F halfPlaneDiskOpen)
    {η r : ℝ} (hη : 0 < η) (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous (fun q : ℝ × ℝ ↦ F (↑η + I * (q.1 : ℂ), (r : ℂ) * unitCircleParam q.2)) :=
  hd.continuousOn.comp_continuous
    ((continuous_const.add (continuous_const.mul (continuous_ofReal.comp continuous_fst))).prodMk
      (continuous_const.mul (continuous_unitCircleParam.comp continuous_snd)))
    fun _ ↦ by
      rw [mem_halfPlaneDiskOpen_iff]; refine ⟨by simp [hη], ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_unitCircleParam, mul_one]
      exact hr1
private lemma slice_theta_cont {F : ℂ × ℂ → E} (hd : DifferentiableOn ℂ F halfPlaneDiskOpen)
    {η r : ℝ} (hη : 0 < η) (hr0 : 0 < r) (hr1 : r < 1) (ω : ℝ) :
    Continuous (fun θ : ℝ ↦ ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2) :=
  (((slice_continuous hd hη hr0 hr1).comp (continuous_const.prodMk continuous_id)).norm).pow 2
private lemma slice_bound_of_dom {F : ℂ × ℂ → E} (hd : DifferentiableOn ℂ F halfPlaneDiskOpen)
    {η r M : ℝ} (hη : 0 < η) (hr0 : 0 < r) (hr1 : r < 1) {g : ℝ → ℝ} (hg : Integrable g volume)
    (hle : ∀ ω : ℝ, ∫ θ in (0 : ℝ)..(2 * π),
      ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2 ≤ g ω)
    (hM : ∫ ω : ℝ, g ω ≤ M) :
    Integrable (fun ω : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
      ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2) volume ∧
      (∫ ω : ℝ, ∫ θ in (0 : ℝ)..(2 * π),
        ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2) ≤ M := by
  have hc : Continuous (fun q : ℝ × ℝ ↦
      ‖F (↑η + I * (q.1 : ℂ), (r : ℂ) * unitCircleParam q.2)‖ ^ 2) :=
    ((slice_continuous hd hη hr0 hr1).norm).pow 2
  have hsm : AEStronglyMeasurable (fun ω : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
      ‖F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ)‖ ^ 2) volume := by
    have h := hc.aestronglyMeasurable (μ := volume.prod (volume.restrict (Ioc 0 (2 * π))))
    simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le] using h.integral_prod_right'
  have hint := hg.mono' hsm (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le
      fun _ _ ↦ sq_nonneg _)]
    exact hle ω)
  exact ⟨hint, (integral_mono hint hg hle).trans hM⟩

/-- The zero function belongs to `H²(ℂ_+ × 𝔻; E)`. -/
theorem isInHalfPlaneDiskHardy_zero : IsInHalfPlaneDiskHardy (fun _ : ℂ × ℂ ↦ (0 : E)) :=
  ⟨differentiableOn_const 0, ⟨0, fun _ _ _ _ _ ↦ ⟨by simp, by simp⟩⟩,
    aestronglyMeasurable_const, by simp,
    fun _ _ ↦ isInHalfPlaneHardy_zero, ae_of_all _ fun _ ↦ isInHalfPlaneHardy_zero,
    fun _ _ ↦ isInUnitDiskHardy_zero, ae_of_all _ fun _ ↦ isInUnitDiskHardy_zero⟩

/-- `H²(ℂ_+ × 𝔻; E)` is closed under addition. -/
theorem IsInHalfPlaneDiskHardy.add {F G : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) (hG : IsInHalfPlaneDiskHardy G) :
    IsInHalfPlaneDiskHardy (fun p ↦ F p + G p) := by
  obtain ⟨MF, hMF⟩ := hF.exists_norm_sq_bound; obtain ⟨MG, hMG⟩ := hG.exists_norm_sq_bound
  have hd := hF.differentiableOn.add hG.differentiableOn
  refine ⟨hd, ⟨2 * MF + 2 * MG, fun η hη r hr0 hr1 ↦ ?_⟩,
    hF.aestronglyMeasurable.add hG.aestronglyMeasurable,
    ((hF.integrable_norm_sq.const_mul 2).add (hG.integrable_norm_sq.const_mul 2)).mono'
      ((hF.aestronglyMeasurable.add hG.aestronglyMeasurable).norm.pow 2)
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_add_sq_le),
    fun ξ hξ ↦ (hF.halfPlane_slice_open ξ hξ).add (hG.halfPlane_slice_open ξ hξ),
    (hF.halfPlane_slice_ae.and hG.halfPlane_slice_ae).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2,
    fun s hs ↦ (hF.disk_slice_open s hs).add (hG.disk_slice_open s hs),
    (hF.disk_slice_ae.and hG.disk_slice_ae).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2⟩
  have hf := (hMF η hη r hr0 hr1).1.const_mul 2; have hg := (hMG η hη r hr0 hr1).1.const_mul 2
  refine slice_bound_of_dom hd hη hr0 hr1 (g := fun ω ↦
      2 * (∫ θ in (0 : ℝ)..(2 * π), ‖F (↑η + I * ↑ω, ↑r * unitCircleParam θ)‖ ^ 2) +
      2 * (∫ θ in (0 : ℝ)..(2 * π), ‖G (↑η + I * ↑ω, ↑r * unitCircleParam θ)‖ ^ 2))
    (hf.add hg) (fun ω ↦ ?_) ?_
  · have hFi := (slice_theta_cont hF.differentiableOn hη hr0 hr1 ω).intervalIntegrable
      (μ := volume) 0 (2 * π)
    have hGi := (slice_theta_cont hG.differentiableOn hη hr0 hr1 ω).intervalIntegrable
      (μ := volume) 0 (2 * π)
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((slice_theta_cont hd hη hr0 hr1 ω).intervalIntegrable (μ := volume) 0 (2 * π))
      ((hFi.const_mul 2).add (hGi.const_mul 2)) fun _ _ ↦ norm_add_sq_le).trans_eq ?_
    rw [intervalIntegral.integral_add (hFi.const_mul 2) (hGi.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · rw [integral_add hf hg, integral_const_mul, integral_const_mul]
    linarith [(hMF η hη r hr0 hr1).2, (hMG η hη r hr0 hr1).2]

/-- Post-composition by a continuous `ℂ`-linear map preserves `H²(ℂ_+ × 𝔻; ·)`. -/
theorem IsInHalfPlaneDiskHardy.comp_clm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (L : E →L[ℂ] E') {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) :
    IsInHalfPlaneDiskHardy (fun p ↦ L (F p)) := by
  obtain ⟨M, hM⟩ := hF.exists_norm_sq_bound
  have hLsq : ∀ x : E, ‖L x‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
  have hd := L.differentiable.comp_differentiableOn hF.differentiableOn
  refine ⟨hd, ⟨‖L‖ ^ 2 * M, fun η hη r hr0 hr1 ↦ ?_⟩,
    L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable,
    (hF.integrable_norm_sq.const_mul (‖L‖ ^ 2)).mono'
      ((L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable).norm.pow 2)
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hLsq _),
    fun ξ hξ ↦ (hF.halfPlane_slice_open ξ hξ).comp_clm L,
    hF.halfPlane_slice_ae.mono fun _ h ↦ h.comp_clm L,
    fun s hs ↦ (hF.disk_slice_open s hs).comp_continuousLinearMap L,
    hF.disk_slice_ae.mono fun _ h ↦ h.comp_continuousLinearMap L⟩
  refine slice_bound_of_dom hd hη hr0 hr1 ((hM η hη r hr0 hr1).1.const_mul (‖L‖ ^ 2))
    (fun ω ↦ (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((slice_theta_cont hd hη hr0 hr1 ω).intervalIntegrable (μ := volume) 0 (2 * π))
      (((slice_theta_cont hF.differentiableOn hη hr0 hr1 ω).intervalIntegrable
        (μ := volume) 0 (2 * π)).const_mul _)
      fun _ _ ↦ hLsq _).trans_eq (intervalIntegral.integral_const_mul _ _)) ?_
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hM η hη r hr0 hr1).2 (sq_nonneg _)

/-- `H²(ℂ_+ × 𝔻; E)` is closed under complex scalar multiplication. -/
theorem IsInHalfPlaneDiskHardy.smul (c : ℂ) {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) :
    IsInHalfPlaneDiskHardy (fun p ↦ c • F p) :=
  hF.comp_clm (c • ContinuousLinearMap.id ℂ E)
/-- `H²(ℂ_+ × 𝔻; E)` is closed under negation. -/
theorem IsInHalfPlaneDiskHardy.neg {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) :
    IsInHalfPlaneDiskHardy (fun p ↦ -F p) := by simpa using hF.smul (-1 : ℂ)
/-- `H²(ℂ_+ × 𝔻; E)` is closed under subtraction. -/
theorem IsInHalfPlaneDiskHardy.sub {F G : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) (hG : IsInHalfPlaneDiskHardy G) :
    IsInHalfPlaneDiskHardy (fun p ↦ F p - G p) := by simpa only [sub_eq_add_neg] using hF.add hG.neg
private lemma isInUnitDiskHardy_congr {f g : ℂ → E} (hf : IsInUnitDiskHardy f)
    (hfg : EqOn f g closedUnitDisk) : IsInUnitDiskHardy g := by
  have hbd : ∀ θ : ℝ, f (unitCircleParam θ) = g (unitCircleParam θ) := fun θ ↦
    hfg (mem_closedUnitDisk_iff.mpr (norm_unitCircleParam θ).le)
  have hrad : ∀ r : ℝ, 0 < r → r < 1 → ∀ θ : ℝ,
      f ((r : ℂ) * unitCircleParam θ) = g ((r : ℂ) * unitCircleParam θ) := fun r hr0 hr1 θ ↦
    hfg (by
      rw [mem_closedUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        norm_unitCircleParam, mul_one]; exact hr1.le)
  obtain ⟨M, hM⟩ := hf.exists_norm_sq_bound
  refine ⟨hf.differentiableOn.congr fun z hz ↦
      (hfg (mem_closedUnitDisk_iff.mpr (mem_openUnitDisk_iff.mp hz).le)).symm,
    ⟨M, fun r hr0 hr1 ↦ by simpa only [← hrad r hr0 hr1] using hM r hr0 hr1⟩,
    by simpa only [← hbd] using hf.aestronglyMeasurable,
    by simpa only [← hbd] using hf.integrableOn_norm_sq,
    hf.tendsto_radial_L2.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      congr 1; ext θ; rw [hrad r hr.1 hr.2 θ, hbd θ])⟩

/-- `IsInHalfPlaneDiskHardy` depends only on the values of `F` on `halfPlaneDiskClosed`. -/
theorem IsInHalfPlaneDiskHardy.congr {F G : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F)
    (hFG : EqOn F G halfPlaneDiskClosed) : IsInHalfPlaneDiskHardy G := by
  have hslice : ∀ η : ℝ, 0 < η → ∀ r : ℝ, 0 < r → r < 1 → ∀ ω θ : ℝ,
      F (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ) =
        G (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ) := fun η hη r hr0 hr1 _ _ ↦
    hFG (by
      rw [mem_halfPlaneDiskClosed_iff]; refine ⟨by simp [hη.le], ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_unitCircleParam, mul_one]
      exact hr1.le)
  have hae : F =ᵐ[halfPlaneDiskMeasure] G := ae_mem_halfPlaneDiskBoundary.mono fun p hp ↦
    hFG (halfPlaneDiskBoundary_subset_halfPlaneDiskClosed hp)
  obtain ⟨M, hM⟩ := hF.exists_norm_sq_bound
  refine ⟨hF.differentiableOn.congr fun p hp ↦
      (hFG (halfPlaneDiskOpen_subset_halfPlaneDiskClosed hp)).symm,
    ⟨M, fun η hη r hr0 hr1 ↦ by simpa only [← hslice η hη r hr0 hr1] using hM η hη r hr0 hr1⟩,
    hF.aestronglyMeasurable.congr hae,
    hF.integrable_norm_sq.congr (hae.mono fun _ hp ↦ by dsimp only; rw [hp]),
    fun ξ hξ ↦ (hF.halfPlane_slice_open ξ hξ).congr fun s hs ↦
      hFG (by rw [halfPlaneDiskClosed_def]; exact ⟨hs, mem_closedUnitDisk_iff.mpr
        (mem_openUnitDisk_iff.mp hξ).le⟩),
    (hF.halfPlane_slice_ae.and ae_mem_unitCircleSet).mono fun ξ ⟨hξ, hm⟩ ↦
      hξ.congr fun s hs ↦ hFG (by rw [halfPlaneDiskClosed_def]; exact ⟨hs,
        mem_closedUnitDisk_iff.mpr (mem_unitCircleSet_iff.mp hm).le⟩),
    fun s hs ↦ isInUnitDiskHardy_congr (hF.disk_slice_open s hs) fun ξ hξ ↦
      hFG (by rw [halfPlaneDiskClosed_def]
              exact ⟨openRightHalfPlane_subset_closedRightHalfPlane hs, hξ⟩),
    (hF.disk_slice_ae.and ae_mem_imagAxisSet).mono fun s ⟨hs, hm⟩ ↦
      isInUnitDiskHardy_congr hs fun ξ hξ ↦ hFG (by
        rw [halfPlaneDiskClosed_def]; exact ⟨imagAxisSet_subset_closedRightHalfPlane hm, hξ⟩)⟩

/-! ### Separable Products and Sufficient Decay Criterion -/

/-- Bilinear product constructor: if `f ∈ H²(ℂ_+; E₁)`, `g ∈ H²(𝔻; E₂)`, and
`B : E₁ →L[ℂ] E₂ →L[ℂ] E`, then `(s, ξ) ↦ B (f s) (g ξ) ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem IsInHalfPlaneHardy.bilinear_prod
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E) {f : ℂ → E₁} {g : ℂ → E₂}
    (hf : IsInHalfPlaneHardy f) (hg : IsInUnitDiskHardy g) :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ B (f p.1) (g p.2)) := by
  have := sFinite_imagAxisMeasure; have := sFinite_unitCircleMeasure
  have hd : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ B (f p.1) (g p.2)) halfPlaneDiskOpen :=
    fun p hp ↦ by
      have hf' := hf.differentiableOn.differentiableAt (isOpen_openRightHalfPlane.mem_nhds hp.1)
      have hg' := hg.differentiableOn.differentiableAt (isOpen_openUnitDisk.mem_nhds hp.2)
      exact ((B.isBoundedBilinearMap.hasFDerivAt (f p.1, g p.2)).differentiableAt.comp p
        ((hf'.comp p differentiableAt_fst).prodMk
          (hg'.comp p differentiableAt_snd))).differentiableWithinAt
  have hfm := aestronglyMeasurable_imagAxisMeasure_iff.mpr hf.aestronglyMeasurable_boundary
  have hgm := aestronglyMeasurable_unitCircleMeasure_iff.mpr hg.aestronglyMeasurable
  have hBmeas : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ B (f p.1) (g p.2)) halfPlaneDiskMeasure := by
    rw [halfPlaneDiskMeasure_def]
    exact B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hfm.comp_fst.prodMk hgm.comp_snd)
  have hBle : ∀ (x : E₁) (y : E₂), ‖B x y‖ ^ 2 ≤ ‖B‖ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := fun x y ↦ by
    calc ‖B x y‖ ^ 2 ≤ (‖B‖ * ‖x‖ * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm₂ x y) 2
      _ = ‖B‖ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring
  obtain ⟨Mf, hMf⟩ := hf.exists_uniform_bound; obtain ⟨Mg, hMg⟩ := hg.exists_norm_sq_bound
  refine ⟨hd, ⟨‖B‖ ^ 2 * max Mf 0 * max Mg 0, fun η hη r hr0 hr1 ↦ ?_⟩, hBmeas,
    ((integrable_mul_prod_halfPlaneDiskMeasure hf.integrable_sq_imagAxisMeasure
      hg.integrable_norm_sq_unitCircleMeasure).const_mul (‖B‖ ^ 2)).mono'
      (hBmeas.norm.pow 2) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hBle _ _),
    fun ξ _ ↦ hf.comp_clm (B.flip (g ξ)), ae_of_all _ fun ξ ↦ hf.comp_clm (B.flip (g ξ)),
    fun s _ ↦ hg.comp_continuousLinearMap (B (f s)),
    ae_of_all _ fun s ↦ hg.comp_continuousLinearMap (B (f s))⟩
  refine slice_bound_of_dom hd hη hr0 hr1 ((hMf η hη).1.const_mul (‖B‖ ^ 2 * max Mg 0))
    (fun ω ↦ ?_) ?_
  · have hgc : Continuous (fun θ : ℝ ↦ ‖g ((r : ℂ) * unitCircleParam θ)‖ ^ 2) :=
      ((hg.differentiableOn.continuousOn.comp_continuous
        (continuous_const.mul continuous_unitCircleParam) fun θ ↦ by
          change (r : ℂ) * unitCircleParam θ ∈ openUnitDisk
          rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            norm_unitCircleParam, mul_one]; exact hr1).norm).pow 2
    have hstep := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((slice_theta_cont hd hη hr0 hr1 ω).intervalIntegrable (μ := volume) 0 (2 * π))
      ((hgc.intervalIntegrable (μ := volume) 0 (2 * π)).const_mul
        (‖B‖ ^ 2 * ‖f (↑η + I * ↑ω)‖ ^ 2)) fun _ _ ↦ (hBle _ _).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at hstep
    calc _ ≤ ‖B‖ ^ 2 * ‖f (↑η + I * ↑ω)‖ ^ 2 *
            ∫ θ in (0 : ℝ)..(2 * π), ‖g ((r : ℂ) * unitCircleParam θ)‖ ^ 2 := hstep
      _ ≤ ‖B‖ ^ 2 * ‖f (↑η + I * ↑ω)‖ ^ 2 * max Mg 0 :=
          mul_le_mul_of_nonneg_left ((hMg r hr0 hr1).trans (le_max_left _ _)) (by positivity)
      _ = (‖B‖ ^ 2 * max Mg 0) * ‖f (↑η + I * ↑ω)‖ ^ 2 := by ring
  · rw [integral_const_mul]
    have hMg0 : 0 ≤ max Mg 0 := le_max_right _ _
    calc (‖B‖ ^ 2 * max Mg 0) * ∫ ω : ℝ, ‖f (↑η + I * ↑ω)‖ ^ 2
        ≤ (‖B‖ ^ 2 * max Mg 0) * max Mf 0 :=
          mul_le_mul_of_nonneg_left ((hMf η hη).2.trans (le_max_left _ _)) (by positivity)
      _ = ‖B‖ ^ 2 * max Mf 0 * max Mg 0 := by ring

/-- Separable scalar-times-vector product: `(s, ξ) ↦ f s • g ξ ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem IsInHalfPlaneHardy.smul_disk {f : ℂ → ℂ} {g : ℂ → E}
    (hf : IsInHalfPlaneHardy f) (hg : IsInUnitDiskHardy g) :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ f p.1 • g p.2) :=
  hf.bilinear_prod (ContinuousLinearMap.lsmul ℂ ℂ) hg

/-- Separable scalar product: `(s, ξ) ↦ f s * g ξ ∈ H²(ℂ_+ × 𝔻; ℂ)`. -/
theorem IsInHalfPlaneHardy.mul_disk {f g : ℂ → ℂ}
    (hf : IsInHalfPlaneHardy f) (hg : IsInUnitDiskHardy g) :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ f p.1 * g p.2) := hf.smul_disk hg

/-- Separable vector-times-scalar product: `(s, ξ) ↦ g ξ • f s ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem IsInHalfPlaneHardy.smul_disk_right {f : ℂ → E} {g : ℂ → ℂ}
    (hf : IsInHalfPlaneHardy f) (hg : IsInUnitDiskHardy g) :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ g p.2 • f p.1) :=
  hf.bilinear_prod (ContinuousLinearMap.lsmul ℂ ℂ).flip hg

/-- Product simple pole `(s, ξ) ↦ (s - lam)⁻¹ * (ξ - pi)⁻¹ ∈ H²(ℂ_+ × 𝔻; ℂ)`. -/
theorem isInHalfPlaneDiskHardy_inv_sub_mul_inv_sub {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ (p.1 - lam)⁻¹ * (p.2 - pi)⁻¹) :=
  (isInHalfPlaneHardy_inv_sub hlam).mul_disk
    (isInUnitDiskHardy_inv_sub (mem_extUnitDisk_iff.mp hpi))

/-- Vector-valued product simple pole `((s - lam)⁻¹ * (ξ - pi)⁻¹) • v ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem isInHalfPlaneDiskHardy_inv_sub_mul_inv_sub_smul {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) (v : E) :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ ((p.1 - lam)⁻¹ * (p.2 - pi)⁻¹) • v) :=
  (isInHalfPlaneDiskHardy_inv_sub_mul_inv_sub hlam hpi).comp_clm
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v)
private lemma differentiableOn_halfPlane_of_continuousOn [CompleteSpace E] {F : ℂ × ℂ → E}
    (hcont : ContinuousOn F halfPlaneDiskClosed) (hdiff : DifferentiableOn ℂ F halfPlaneDiskOpen)
    {ξ : ℂ} (hξ : ξ ∈ closedUnitDisk) :
    DifferentiableOn ℂ (fun s ↦ F (s, ξ)) openRightHalfPlane := by
  have hlim : TendstoLocallyUniformlyOn (fun (r : ℝ) (s : ℂ) ↦ F (s, (r : ℂ) * ξ))
      (fun s ↦ F (s, ξ)) (𝓝[<] (1 : ℝ)) openRightHalfPlane := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_openRightHalfPlane]
    intro K hKU hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have huc := (hK.prod isCompact_closedUnitDisk).uniformContinuousOn_of_continuous <|
      hcont.mono (Set.prod_mono (hKU.trans openRightHalfPlane_subset_closedRightHalfPlane)
        Subset.rfl)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hδ0))] with r hr s hs
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr.1
    have hrδ : 1 - r < δ := by linarith [(le_max_right (0 : ℝ) (1 - δ)).trans_lt hr.1]
    have hrξ : (r : ℂ) * ξ ∈ closedUnitDisk := by
      rw [mem_closedUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_right hr0.le (mem_closedUnitDisk_iff.mp hξ)).trans hr.2.le
    refine hδ (s, ξ) ⟨hs, hξ⟩ (s, (r : ℂ) * ξ) ⟨hs, hrξ⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
      show ξ - (r : ℂ) * ξ = ((1 - r : ℝ) : ℂ) * ξ by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hr.2.le) (mem_closedUnitDisk_iff.mp hξ)).trans_lt
      hrδ
  refine hlim.differentiableOn ?_ isOpen_openRightHalfPlane
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
  refine hdiff.comp (differentiableOn_id.prodMk (differentiableOn_const _)) fun s hs ↦ ⟨hs, ?_⟩
  rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact (mul_le_of_le_one_right hr.1.le (mem_closedUnitDisk_iff.mp hξ)).trans_lt hr.2
private lemma differentiableOn_disk_of_continuousOn [CompleteSpace E] {F : ℂ × ℂ → E}
    (hcont : ContinuousOn F halfPlaneDiskClosed) (hdiff : DifferentiableOn ℂ F halfPlaneDiskOpen)
    {s : ℂ} (hs : s ∈ closedRightHalfPlane) :
    DifferentiableOn ℂ (fun ξ ↦ F (s, ξ)) openUnitDisk := by
  have hlim : TendstoLocallyUniformlyOn (fun (η : ℝ) (ξ : ℂ) ↦ F (s + (η : ℂ), ξ))
      (fun ξ ↦ F (s, ξ)) (𝓝[>] (0 : ℝ)) openUnitDisk := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_openUnitDisk]
    intro K hKU hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let seg : Set ℂ := (fun η : ℝ ↦ s + (η : ℂ)) '' Icc (0 : ℝ) 1
    have hsub : seg ×ˢ K ⊆ halfPlaneDiskClosed := by
      rintro ⟨_, ξ⟩ ⟨⟨η, hη, rfl⟩, hξ⟩
      rw [mem_halfPlaneDiskClosed_iff]
      exact ⟨by simp; linarith [mem_closedRightHalfPlane_iff.mp hs, hη.1],
        (mem_openUnitDisk_iff.mp (hKU hξ)).le⟩
    have huc := ((isCompact_Icc.image (continuous_const.add Complex.continuous_ofReal)).prod
      hK).uniformContinuousOn_of_continuous (hcont.mono hsub)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hδ0)] with η hη ξ hξ
    refine hδ (s, ξ) ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, hξ⟩
      (s + (η : ℂ), ξ) ⟨⟨η, ⟨hη.1.le, (hη.2.trans_le (min_le_left _ _)).le⟩, rfl⟩, hξ⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, sub_add_cancel_left,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg hη.1.le]
    exact hη.2.trans_le (min_le_right _ _)
  refine hlim.differentiableOn ?_ isOpen_openUnitDisk
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  refine hdiff.comp ((differentiableOn_const _).prodMk differentiableOn_id) fun _ hξ ↦ ⟨?_, hξ⟩
  rw [mem_openRightHalfPlane_iff]; simp; linarith [mem_closedRightHalfPlane_iff.mp hs]

/-- **Sufficient decay criterion for `H²(ℂ_+ × 𝔻; E)`**: if `F : ℂ × ℂ → E` is continuous on
`cl(ℂ_+) × cl(𝔻)`, holomorphic on `ℂ_+ × 𝔻`, and satisfies `‖F (s, ξ)‖ ≤ C / (1 + ‖s‖)` on
`cl(ℂ_+) × cl(𝔻)`, then `F ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem isInHalfPlaneDiskHardy_of_norm_le_div [CompleteSpace E] {F : ℂ × ℂ → E}
    (hcont : ContinuousOn F halfPlaneDiskClosed) (hdiff : DifferentiableOn ℂ F halfPlaneDiskOpen)
    (hbound : ∃ C : ℝ, ∀ p ∈ halfPlaneDiskClosed, ‖F p‖ ≤ C / (1 + ‖p.1‖)) :
    IsInHalfPlaneDiskHardy F := by
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := by
    have h0 := hC (0, 0) (by simp)
    simp only [norm_zero, add_zero, div_one] at h0; exact (norm_nonneg _).trans h0
  have hsq_le : ∀ p ∈ halfPlaneDiskClosed, ‖F p‖ ^ 2 ≤ C ^ 2 * (1 + p.1.im ^ 2)⁻¹ := fun p hp ↦ by
    have him : |p.1.im| ≤ ‖p.1‖ := Complex.abs_im_le_norm p.1
    have h1 : ‖F p‖ ≤ C / (1 + |p.1.im|) := (hC p hp).trans
      (div_le_div_of_nonneg_left hC0 (by positivity) (by linarith))
    have h2 : 1 + p.1.im ^ 2 ≤ (1 + |p.1.im|) ^ 2 := by
      rw [add_sq, sq_abs]; nlinarith [abs_nonneg p.1.im]
    calc ‖F p‖ ^ 2 ≤ (C / (1 + |p.1.im|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 / (1 + |p.1.im|) ^ 2 := div_pow _ _ _
      _ ≤ C ^ 2 / (1 + p.1.im ^ 2) := div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) h2
      _ = C ^ 2 * (1 + p.1.im ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hsm : AEStronglyMeasurable F halfPlaneDiskMeasure := by
    have hsm' := (hcont.mono halfPlaneDiskBoundary_subset_halfPlaneDiskClosed).aestronglyMeasurable
      measurableSet_halfPlaneDiskBoundary (μ := halfPlaneDiskMeasure)
    rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_halfPlaneDiskBoundary] at hsm'
  have hdom_s : Integrable (fun s : ℂ ↦ C ^ 2 * (1 + s.im ^ 2)⁻¹) imagAxisMeasure := by
    rw [integrable_imagAxisMeasure_iff]
    simpa [imagAxisParam_im] using integrable_inv_one_add_sq.const_mul (C ^ 2)
  have hdom_z : Integrable (fun _ : ℂ ↦ (1 : ℝ)) unitCircleMeasure :=
    have := isProbabilityMeasure_unitCircleMeasure; integrable_const 1
  have hslice_hp : ∀ ξ ∈ closedUnitDisk, IsInHalfPlaneHardy (fun s ↦ F (s, ξ)) := fun ξ hξ ↦
    isInHalfPlaneHardy_of_norm_le_div
      (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦
        by rw [halfPlaneDiskClosed_def]; exact ⟨hs, hξ⟩)
      (differentiableOn_halfPlane_of_continuousOn hcont hdiff hξ)
      ⟨C, fun s hs ↦ hC (s, ξ) (by rw [halfPlaneDiskClosed_def]; exact ⟨hs, hξ⟩)⟩
  have hslice_dk : ∀ s ∈ closedRightHalfPlane, IsInUnitDiskHardy (fun ξ ↦ F (s, ξ)) := fun s hs ↦
    isInUnitDiskHardy_of_continuousOn_closedBall
      (hcont.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦
        by rw [halfPlaneDiskClosed_def]; exact ⟨hs, hξ⟩)
      (differentiableOn_disk_of_continuousOn hcont hdiff hs)
  refine ⟨hdiff, ⟨2 * π ^ 2 * C ^ 2, fun η hη r hr0 hr1 ↦ ?_⟩, hsm,
    (integrable_mul_prod_halfPlaneDiskMeasure hdom_s hdom_z).mono' (hsm.norm.pow 2)
      (ae_mem_halfPlaneDiskBoundary.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_one]
        exact hsq_le p (halfPlaneDiskBoundary_subset_halfPlaneDiskClosed hp)),
    fun ξ hξ ↦ hslice_hp ξ (mem_closedUnitDisk_iff.mpr (mem_openUnitDisk_iff.mp hξ).le),
    ae_mem_unitCircleSet.mono fun ξ hξ ↦
      hslice_hp ξ (mem_closedUnitDisk_iff.mpr (mem_unitCircleSet_iff.mp hξ).le),
    fun s hs ↦ hslice_dk s (openRightHalfPlane_subset_closedRightHalfPlane hs),
    ae_mem_imagAxisSet.mono fun s hs ↦
      hslice_dk s (imagAxisSet_subset_closedRightHalfPlane hs)⟩
  refine slice_bound_of_dom hdiff hη hr0 hr1 (integrable_inv_one_add_sq.const_mul (2 * π * C ^ 2))
    (fun ω ↦ (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((slice_theta_cont hdiff hη hr0 hr1 ω).intervalIntegrable (μ := volume) 0 (2 * π))
      (intervalIntegrable_const (c := C ^ 2 * (1 + ω ^ 2)⁻¹)) fun θ _ ↦ by
        have hp : (↑η + I * (ω : ℂ), (r : ℂ) * unitCircleParam θ) ∈ halfPlaneDiskClosed := by
          rw [mem_halfPlaneDiskClosed_iff]; refine ⟨by simp [hη.le], ?_⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_unitCircleParam,
            mul_one]; exact hr1.le
        simpa using hsq_le _ hp).trans_eq (by
          simp [intervalIntegral.integral_const, smul_eq_mul]; ring)) ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]; exact le_of_eq (by ring)

end ProductHardyDef

/-! ### Factorized `L²` Kernel Integrability and Sharp Pointwise Bound -/

section KernelIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- General factorized `L²` kernel integrability on `halfPlaneDiskMeasure`: if
`k₁ ∈ L²(imagAxisMeasure)` and `k₂ ∈ L²(unitCircleMeasure)`, then
`p ↦ (k₁ p.1 * k₂ p.2) • F p` is Bochner integrable for every `F ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem IsInHalfPlaneDiskHardy.integrable_mul_smul {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {k₁ k₂ : ℂ → ℂ}
    (hk₁m : AEStronglyMeasurable k₁ imagAxisMeasure)
    (hk₁ : Integrable (fun s : ℂ ↦ ‖k₁ s‖ ^ 2) imagAxisMeasure)
    (hk₂m : AEStronglyMeasurable k₂ unitCircleMeasure)
    (hk₂ : Integrable (fun ξ : ℂ ↦ ‖k₂ ξ‖ ^ 2) unitCircleMeasure) :
    Integrable (fun p : ℂ × ℂ ↦ (k₁ p.1 * k₂ p.2) • F p) halfPlaneDiskMeasure := by
  have := sFinite_imagAxisMeasure; have := sFinite_unitCircleMeasure
  have hkm : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ k₁ p.1 * k₂ p.2) halfPlaneDiskMeasure := by
    rw [halfPlaneDiskMeasure_def]; exact hk₁m.comp_fst.mul hk₂m.comp_snd
  have hk2 : Integrable (fun p : ℂ × ℂ ↦ ‖k₁ p.1 * k₂ p.2‖ ^ 2) halfPlaneDiskMeasure := by
    simpa only [norm_mul, mul_pow] using integrable_mul_prod_halfPlaneDiskMeasure hk₁ hk₂
  exact ((hk2.add hF.integrable_norm_sq).div_const 2).mono' (hkm.smul hF.aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by
      change ‖(k₁ p.1 * k₂ p.2) • F p‖ ≤ (‖k₁ p.1 * k₂ p.2‖ ^ 2 + ‖F p‖ ^ 2) / 2
      rw [norm_smul]; nlinarith [sq_nonneg (‖k₁ p.1 * k₂ p.2‖ - ‖F p‖)])
private lemma cauchy_schwarz_halfPlaneDisk {f g : ℂ × ℂ → ℝ}
    (hf : AEStronglyMeasurable f halfPlaneDiskMeasure)
    (hg : AEStronglyMeasurable g halfPlaneDiskMeasure)
    (hf2 : Integrable (fun p ↦ f p ^ 2) halfPlaneDiskMeasure)
    (hg2 : Integrable (fun p ↦ g p ^ 2) halfPlaneDiskMeasure)
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ p, 0 ≤ g p) :
    ∫ p, f p * g p ∂halfPlaneDiskMeasure ≤
      Real.sqrt (∫ p, f p ^ 2 ∂halfPlaneDiskMeasure) *
        Real.sqrt (∫ p, g p ^ 2 ∂halfPlaneDiskMeasure) := by
  set A : ℝ := ∫ p, f p ^ 2 ∂halfPlaneDiskMeasure
  set B : ℝ := ∫ p, g p ^ 2 ∂halfPlaneDiskMeasure
  set J : ℝ := ∫ p, f p * g p ∂halfPlaneDiskMeasure
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun p ↦ mul_nonneg (hf0 p) (hg0 p)
  have hfg : Integrable (fun p ↦ f p * g p) halfPlaneDiskMeasure :=
    ((hf2.add hg2).div_const 2).mono' (hf.mul hg) (ae_of_all _ fun p ↦ by
      change ‖f p * g p‖ ≤ (f p ^ 2 + g p ^ 2) / 2
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 p) (hg0 p))]; nlinarith [sq_nonneg (f p - g p)])
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * J + B := fun t ↦ by
    have h1 := hf2.const_mul (t ^ 2); have h2 := hfg.const_mul (2 * t)
    have h0 : 0 ≤ ∫ p, (t * f p - g p) ^ 2 ∂halfPlaneDiskMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun p ↦ (t * f p - g p) ^ 2) =
        fun p ↦ (t ^ 2 * f p ^ 2 - 2 * t * (f p * g p)) + g p ^ 2 by ext p; ring,
      integral_add (f := fun p ↦ t ^ 2 * f p ^ 2 - 2 * t * (f p * g p)) (h1.sub h2) hg2,
      integral_sub (f := fun p ↦ t ^ 2 * f p ^ 2) h1 h2, integral_const_mul,
      integral_const_mul] at h0; exact h0
  rw [← Real.sqrt_mul hA]; refine Real.le_sqrt_of_sq_le ?_
  rcases hA.eq_or_lt with hA0 | hApos
  · have hJ0 : J = 0 := by
      by_contra hne; have hpos : 0 < J := lt_of_le_of_ne hJ (Ne.symm hne)
      have ht := hquad ((B + 1) / (2 * J)); rw [← hA0, mul_zero, zero_sub] at ht
      have : 2 * ((B + 1) / (2 * J)) * J = B + 1 := by field_simp [hpos.ne']
      linarith
    simp [← hA0, hJ0]
  · have ht := hquad (J / A)
    rw [show (J / A) ^ 2 * A - 2 * (J / A) * J + B = B - J ^ 2 / A by
      field_simp [hApos.ne']; ring] at ht
    exact ((div_le_iff₀ hApos).mp (by linarith)).trans_eq (mul_comm B A)
private lemma imagAxis_pole_ne_zero {lam s : ℂ} (hlam : lam ∈ openLeftHalfPlane)
    (hs : s ∈ imagAxisSet) : star (s - lam) ≠ 0 := fun h0 ↦ by
  have hre : (s - lam).re = 0 := by rw [star_eq_zero.mp h0]; rfl
  simp only [sub_re, mem_imagAxisSet_iff.mp hs, zero_sub, neg_eq_zero] at hre
  linarith [mem_openLeftHalfPlane_iff.mp hlam]
private lemma l2_inv_sub_imagAxis {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    AEStronglyMeasurable (fun s : ℂ ↦ (s₀ - s)⁻¹) imagAxisMeasure ∧
      Integrable (fun s : ℂ ↦ ‖(s₀ - s)⁻¹‖ ^ 2) imagAxisMeasure ∧
      ∫ s : ℂ, ‖(s₀ - s)⁻¹‖ ^ 2 ∂imagAxisMeasure = (2 * s₀.re)⁻¹ := by
  have hs0 : 0 < s₀.re := mem_openRightHalfPlane_iff.mp hs₀
  have hc : Continuous (fun ω : ℝ ↦ (s₀ - I * (ω : ℂ))⁻¹) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).inv₀ fun _ h0 ↦
      hs0.ne' (by simpa [sub_eq_zero] using congrArg Complex.re h0)
  have heq : (fun ω : ℝ ↦ ‖(s₀ - I * (ω : ℂ))⁻¹‖ ^ 2) =
      fun ω : ℝ ↦ (s₀.re ^ 2)⁻¹ * (1 + ((ω - s₀.im) / s₀.re) ^ 2)⁻¹ := by
    ext ω
    have hns : ‖s₀ - I * (ω : ℂ)‖ ^ 2 = s₀.re ^ 2 + (ω - s₀.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
    rw [norm_inv, inv_pow, hns]; field_simp [pow_ne_zero 2 hs0.ne']
  have hint_r : Integrable (fun ω : ℝ ↦ ‖(s₀ - I * (ω : ℂ))⁻¹‖ ^ 2) volume := by
    rw [heq]; exact ((integrable_inv_one_add_sq.comp_div hs0.ne').comp_sub_right s₀.im).const_mul _
  refine ⟨aestronglyMeasurable_imagAxisMeasure_iff.mpr hc.aestronglyMeasurable,
    integrable_imagAxisMeasure_iff.mpr hint_r, ?_⟩
  rw [integral_imagAxisMeasure_eq, smul_eq_mul, heq, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ (1 + (t / s₀.re) ^ 2)⁻¹) s₀.im,
    Measure.integral_comp_div (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) s₀.re, smul_eq_mul,
    integral_univ_inv_one_add_sq, abs_of_pos hs0]
  field_simp [Real.pi_ne_zero, hs0.ne']
private lemma l2_inv_star_sub_imagAxis {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    AEStronglyMeasurable (fun s : ℂ ↦ (star (s - lam))⁻¹) imagAxisMeasure ∧
      Integrable (fun s : ℂ ↦ ‖(star (s - lam))⁻¹‖ ^ 2) imagAxisMeasure := by
  obtain ⟨hm, hi, _⟩ := l2_inv_sub_imagAxis (neg_star_mem_openRightHalfPlane_iff.mpr hlam)
  have hae : (fun s : ℂ ↦ (-star lam - s)⁻¹) =ᵐ[imagAxisMeasure] fun s ↦ (star (s - lam))⁻¹ :=
    ae_mem_imagAxisSet.mono fun s hs ↦ by
      dsimp only; congr 1
      have hst : star s = -s := by apply Complex.ext <;> simp [mem_imagAxisSet_iff.mp hs]
      rw [star_sub, hst]; ring
  exact ⟨hm.congr hae, hi.congr (hae.mono fun s h ↦ by
    change ‖(-star lam - s)⁻¹‖ ^ 2 = ‖(star (s - lam))⁻¹‖ ^ 2; dsimp only at h; rw [h])⟩
private lemma l2_inv_star_sub_sq_imagAxis {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    AEStronglyMeasurable (fun s : ℂ ↦ ((star (s - lam)) ^ 2)⁻¹) imagAxisMeasure ∧
      Integrable (fun s : ℂ ↦ ‖((star (s - lam)) ^ 2)⁻¹‖ ^ 2) imagAxisMeasure := by
  have ha : 0 < -lam.re := neg_pos.mpr (mem_openLeftHalfPlane_iff.mp hlam)
  obtain ⟨hm, hi⟩ := l2_inv_star_sub_imagAxis hlam
  have hm2 : AEStronglyMeasurable (fun s : ℂ ↦ ((star (s - lam)) ^ 2)⁻¹) imagAxisMeasure := by
    rw [show (fun s : ℂ ↦ ((star (s - lam)) ^ 2)⁻¹) = fun s ↦ (star (s - lam))⁻¹ ^ 2 by
      ext s; rw [inv_pow]]
    exact hm.pow 2
  refine ⟨hm2, (hi.const_mul ((-lam.re) ^ 2)⁻¹).mono' (hm2.norm.pow 2)
    (ae_mem_imagAxisSet.mono fun s hs ↦ ?_)⟩
  have hge : -lam.re ≤ ‖star (s - lam)‖ := by
    rw [norm_star]; exact (show -lam.re ≤ (s - lam).re by
      simp [mem_imagAxisSet_iff.mp hs]).trans (Complex.re_le_norm _)
  have hinv : ‖(star (s - lam))⁻¹‖ ^ 2 ≤ ((-lam.re) ^ 2)⁻¹ := by
    rw [norm_inv, inv_pow]; exact inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hge 2)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_inv, norm_pow, ← inv_pow, ← norm_inv,
    show (‖(star (s - lam))⁻¹‖ ^ 2) ^ 2 = ‖(star (s - lam))⁻¹‖ ^ 2 * ‖(star (s - lam))⁻¹‖ ^ 2 by
      ring]
  exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
private lemma l2_star_div_star_sub_sq_imagAxis {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    AEStronglyMeasurable (fun s : ℂ ↦ star s / (star (s - lam)) ^ 2) imagAxisMeasure ∧
      Integrable (fun s : ℂ ↦ ‖star s / (star (s - lam)) ^ 2‖ ^ 2) imagAxisMeasure := by
  obtain ⟨hm1, hi1⟩ := l2_inv_star_sub_imagAxis hlam
  obtain ⟨hm2, hi2⟩ := l2_inv_star_sub_sq_imagAxis hlam
  have hae : (fun s : ℂ ↦ (star (s - lam))⁻¹ + star lam * ((star (s - lam)) ^ 2)⁻¹)
      =ᵐ[imagAxisMeasure] fun s ↦ star s / (star (s - lam)) ^ 2 :=
    ae_mem_imagAxisSet.mono fun s hs ↦ by
      dsimp only; have h := imagAxis_pole_ne_zero hlam hs
      rw [star_sub] at h ⊢; field_simp [h]; ring
  have hm := (hm1.add (aestronglyMeasurable_const.mul hm2)).congr hae
  have hdom := (hi1.const_mul 2).add ((hi2.const_mul (‖star lam‖ ^ 2)).const_mul 2)
  refine ⟨hm, hdom.mono' (hm.norm.pow 2) (hae.mono fun s h ↦ ?_)⟩
  change ‖‖star s / (star (s - lam)) ^ 2‖ ^ 2‖ ≤
    2 * ‖(star (s - lam))⁻¹‖ ^ 2 + 2 * (‖star lam‖ ^ 2 * ‖((star (s - lam)) ^ 2)⁻¹‖ ^ 2)
  dsimp only at h; rw [Real.norm_of_nonneg (sq_nonneg _), ← h]
  simpa only [norm_mul, mul_pow] using
    norm_add_sq_le (u := (star (s - lam))⁻¹) (v := star lam * ((star (s - lam)) ^ 2)⁻¹)
private lemma l2_continuousOn_unitCircle {k : ℂ → ℂ} (hk : ContinuousOn k unitCircleSet) :
    AEStronglyMeasurable k unitCircleMeasure ∧
      Integrable (fun z : ℂ ↦ ‖k z‖ ^ 2) unitCircleMeasure := by
  have hc : Continuous (fun θ : ℝ ↦ k (unitCircleParam θ)) :=
    hk.comp_continuous continuous_unitCircleParam unitCircleParam_mem_unitCircleSet
  exact ⟨aestronglyMeasurable_unitCircleMeasure_iff.mpr hc.aestronglyMeasurable,
    integrable_unitCircleMeasure_iff.mpr (hc.norm.pow 2).integrableOn_Ioc⟩
private lemma l2_szego_unitCircle {w : ℂ} (hw : w ∈ openUnitDisk) :
    AEStronglyMeasurable (fun z : ℂ ↦ (1 - w * star z)⁻¹) unitCircleMeasure ∧
      Integrable (fun z : ℂ ↦ ‖(1 - w * star z)⁻¹‖ ^ 2) unitCircleMeasure ∧
      ∫ z : ℂ, ‖(1 - w * star z)⁻¹‖ ^ 2 ∂unitCircleMeasure = (1 - ‖w‖ ^ 2)⁻¹ := by
  have hw1 : ‖w‖ < 1 := mem_openUnitDisk_iff.mp hw
  have hne : ∀ z ∈ unitCircleSet, 1 - w * star z ≠ 0 := fun z hz h0 ↦ by
    have hlt : ‖w * star z‖ < 1 := by
      rw [norm_mul, norm_star, mem_unitCircleSet_iff.mp hz, mul_one]; exact hw1
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  obtain ⟨hm, hi⟩ := l2_continuousOn_unitCircle (k := fun z : ℂ ↦ (1 - w * star z)⁻¹) <|
    (continuousOn_const.sub (continuousOn_const.mul continuous_star.continuousOn)).inv₀ hne
  refine ⟨hm, hi, ?_⟩
  have hne_f : ∀ z ∈ closedUnitDisk, 1 - star w * z ≠ 0 := fun z hz h0 ↦ by
    have hlt : ‖star w * z‖ < 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg w) (mem_closedUnitDisk_iff.mp hz)).trans_lt hw1
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hf : IsInUnitDiskHardy (fun z : ℂ ↦ (1 - star w * z)⁻¹) :=
    isInUnitDiskHardy_of_continuousOn_closedBall
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀ hne_f)
      ((differentiableOn_const 1 |>.sub
        (differentiableOn_const (star w) |>.mul differentiableOn_id)).inv fun z hz ↦
          hne_f z (mem_closedUnitDisk_iff.mpr (mem_openUnitDisk_iff.mp hz).le))
  have hcongr : (fun z : ℂ ↦ (((‖(1 - w * star z)⁻¹‖ ^ 2 : ℝ) : ℂ))) =
      fun z ↦ (1 - w * star z)⁻¹ * (1 - star w * z)⁻¹ := by
    ext z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← star_def,
      star_inv₀, star_sub, star_one, star_mul, star_star, mul_comm z (star w), mul_comm]
  have hre : ((∫ z : ℂ, ‖(1 - w * star z)⁻¹‖ ^ 2 ∂unitCircleMeasure : ℝ) : ℂ) =
      (1 - star w * w)⁻¹ := by
    have hc := Complex.ofRealCLM.integral_comp_comm hi
    change ∫ z : ℂ, ((‖(1 - w * star z)⁻¹‖ ^ 2 : ℝ) : ℂ) ∂unitCircleMeasure =
      ((∫ z : ℂ, ‖(1 - w * star z)⁻¹‖ ^ 2 ∂unitCircleMeasure : ℝ) : ℂ) at hc
    rw [← hc, hcongr]
    simpa [smul_eq_mul] using integral_inv_one_sub_mul_star_smul_unitCircleMeasure hf hw1
  have hrhs : (1 - star w * w) = (((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) := by
    rw [star_def, Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  rw [hrhs, ← Complex.ofReal_inv] at hre; exact Complex.ofReal_injective hre

/-- Integrability of `(star s / (star (s - lam)) ^ 2) • F s` against `imagAxisMeasure`. -/
theorem integrable_star_div_star_sub_sq_smul_imagAxisMeasure {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    Integrable (fun s : ℂ ↦ (star s / (star (s - lam)) ^ 2) • F s) imagAxisMeasure := by
  have h1 := integrable_inv_star_sub_smul_imagAxisMeasure hF hlam
  have h2 := (integrable_inv_star_sub_sq_smul_imagAxisMeasure hF hlam).smul (star lam)
  refine (h1.add h2).congr (ae_mem_imagAxisSet.mono fun s hs ↦ ?_)
  dsimp only [Pi.add_apply, Pi.smul_apply]; rw [smul_smul, ← add_smul]; congr 1
  have h := imagAxis_pole_ne_zero hlam hs; rw [star_sub] at h ⊢; field_simp [h]; ring

/-- Shifted half-plane derivative kernel: for `F ∈ H²(ℂ_+; E)` and `lam ∈ openLeftHalfPlane`,
evaluates to `F (-star lam) - star lam • deriv F (-star lam)`. -/
theorem integral_star_div_star_sub_sq_smul_imagAxisMeasure [CompleteSpace E] {F : ℂ → E}
    (hF : IsInHalfPlaneHardy F) {lam : ℂ} (hlam : lam ∈ openLeftHalfPlane) :
    ∫ s : ℂ, (star s / (star (s - lam)) ^ 2) • F s ∂imagAxisMeasure =
      F (-star lam) - star lam • deriv F (-star lam) := by
  have h1 := integrable_inv_star_sub_smul_imagAxisMeasure hF hlam
  have h2 : Integrable (fun s : ℂ ↦ star lam • ((star (s - lam)) ^ 2)⁻¹ • F s) imagAxisMeasure :=
    (integrable_inv_star_sub_sq_smul_imagAxisMeasure hF hlam).smul (star lam)
  have hae : (fun s : ℂ ↦ (star s / (star (s - lam)) ^ 2) • F s) =ᵐ[imagAxisMeasure]
      fun s ↦ (star (s - lam))⁻¹ • F s + star lam • (((star (s - lam)) ^ 2)⁻¹ • F s) :=
    ae_mem_imagAxisSet.mono fun s hs ↦ by
      dsimp only; rw [smul_smul, ← add_smul]; congr 1
      have h := imagAxis_pole_ne_zero hlam hs; rw [star_sub] at h ⊢; field_simp [h]; ring
  rw [integral_congr_ae hae, integral_add h1 h2, integral_smul,
    integral_inv_star_sub_smul_imagAxisMeasure hF hlam,
    integral_inv_star_sub_sq_smul_imagAxisMeasure hF hlam, smul_neg, sub_eq_add_neg]
private lemma fubini_halfPlane_first {F : ℂ × ℂ → E}
    (k₁ k₂ : ℂ → ℂ) {v : ℂ → E}
    (hint : Integrable (fun p : ℂ × ℂ ↦ (k₁ p.1 * k₂ p.2) • F p) halfPlaneDiskMeasure)
    (heval : ∀ᵐ ξ ∂unitCircleMeasure, ∫ s : ℂ, k₁ s • F (s, ξ) ∂imagAxisMeasure = v ξ) :
    ∫ p : ℂ × ℂ, (k₁ p.1 * k₂ p.2) • F p ∂halfPlaneDiskMeasure =
      ∫ ξ : ℂ, k₂ ξ • v ξ ∂unitCircleMeasure := by
  rw [integral_halfPlaneDiskMeasure_prod_symm hint]
  refine integral_congr_ae (heval.mono fun ξ hξ ↦ ?_); dsimp only
  rw [show (fun s : ℂ ↦ (k₁ s * k₂ ξ) • F (s, ξ)) = fun s ↦ k₂ ξ • (k₁ s • F (s, ξ)) by
      ext s; rw [smul_smul, mul_comm], integral_smul, hξ]
private lemma fubini_disk_first {F : ℂ × ℂ → E}
    (k₁ k₂ : ℂ → ℂ) {v : ℂ → E}
    (hint : Integrable (fun p : ℂ × ℂ ↦ (k₁ p.1 * k₂ p.2) • F p) halfPlaneDiskMeasure)
    (heval : ∀ᵐ s ∂imagAxisMeasure, ∫ ξ : ℂ, k₂ ξ • F (s, ξ) ∂unitCircleMeasure = v s) :
    ∫ p : ℂ × ℂ, (k₁ p.1 * k₂ p.2) • F p ∂halfPlaneDiskMeasure =
      ∫ s : ℂ, k₁ s • v s ∂imagAxisMeasure := by
  rw [integral_halfPlaneDiskMeasure_prod hint]
  refine integral_congr_ae (heval.mono fun s hs ↦ ?_); dsimp only
  rw [show (fun ξ : ℂ ↦ (k₁ s * k₂ ξ) • F (s, ξ)) = fun ξ ↦ k₁ s • (k₂ ξ • F (s, ξ)) by
      ext ξ; rw [smul_smul], integral_smul, hs]

/-- Integrability of the interior product Cauchy–Szegő kernel against `F ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem integrable_cauchy_prod_smul {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F)
    {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ halfPlaneDiskOpen) :
    Integrable (fun p : ℂ × ℂ ↦ ((p₀.1 - p.1)⁻¹ * (1 - p₀.2 * star p.2)⁻¹) • F p)
      halfPlaneDiskMeasure := by
  obtain ⟨hm1, hi1, _⟩ := l2_inv_sub_imagAxis hp₀.1
  obtain ⟨hm2, hi2, _⟩ := l2_szego_unitCircle hp₀.2
  exact hF.integrable_mul_smul hm1 hi1 hm2 hi2

/-- **Interior Cauchy–Szegő reproducing formula** on `H²(ℂ_+ × 𝔻; E)`: for `p₀ = (s₀, w) ∈ ℂ_+ × 𝔻`,
`∫ p, ((s₀ - p.1)⁻¹ * (1 - w * star p.2)⁻¹) • F p ∂halfPlaneDiskMeasure = F (s₀, w)`. -/
theorem integral_cauchy_prod_smul [CompleteSpace E] {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ halfPlaneDiskOpen) :
    ∫ p : ℂ × ℂ, ((p₀.1 - p.1)⁻¹ * (1 - p₀.2 * star p.2)⁻¹) • F p ∂halfPlaneDiskMeasure =
      F p₀ := by
  refine (fubini_halfPlane_first (fun s ↦ (p₀.1 - s)⁻¹) (fun ξ ↦ (1 - p₀.2 * star ξ)⁻¹)
    (integrable_cauchy_prod_smul hF hp₀)
    (hF.halfPlane_slice_ae.mono fun _ hξ ↦ integral_inv_sub_smul_imagAxisMeasure hξ hp₀.1)).trans ?_
  exact integral_inv_one_sub_mul_star_smul_unitCircleMeasure
    (hF.disk_slice_open p₀.1 hp₀.1) (mem_openUnitDisk_iff.mp hp₀.2)

/-- **Sharp pointwise evaluation bound** on `H²(ℂ_+ × 𝔻; E)`: for every `p₀ ∈ ℂ_+ × 𝔻`,
`‖F p₀‖ ≤ √(halfPlaneDiskHardyNormSq F / (2 * p₀.1.re * (1 - ‖p₀.2‖ ^ 2)))`. -/
theorem IsInHalfPlaneDiskHardy.norm_le_of_mem_halfPlaneDiskOpen [CompleteSpace E] {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ halfPlaneDiskOpen) :
    ‖F p₀‖ ≤ Real.sqrt (halfPlaneDiskHardyNormSq F / (2 * p₀.1.re * (1 - ‖p₀.2‖ ^ 2))) := by
  have hs0 : 0 < p₀.1.re := mem_openRightHalfPlane_iff.mp hp₀.1
  have hw0 : 0 < 1 - ‖p₀.2‖ ^ 2 := by
    have hlt : ‖p₀.2‖ < 1 := mem_openUnitDisk_iff.mp hp₀.2; nlinarith [norm_nonneg p₀.2]
  obtain ⟨hm1, hi1, hval1⟩ := l2_inv_sub_imagAxis hp₀.1
  obtain ⟨hm2, hi2, hval2⟩ := l2_szego_unitCircle hp₀.2
  have := sFinite_imagAxisMeasure; have := sFinite_unitCircleMeasure
  let K : ℂ × ℂ → ℂ := fun p ↦ (p₀.1 - p.1)⁻¹ * (1 - p₀.2 * star p.2)⁻¹
  have hKm : AEStronglyMeasurable K halfPlaneDiskMeasure := by
    rw [halfPlaneDiskMeasure_def]; exact hm1.comp_fst.mul hm2.comp_snd
  have hK2 : Integrable (fun p ↦ ‖K p‖ ^ 2) halfPlaneDiskMeasure := by
    simpa only [K, norm_mul, mul_pow] using integrable_mul_prod_halfPlaneDiskMeasure hi1 hi2
  have hKint : ∫ p, ‖K p‖ ^ 2 ∂halfPlaneDiskMeasure = (2 * p₀.1.re * (1 - ‖p₀.2‖ ^ 2))⁻¹ := by
    rw [show (fun p : ℂ × ℂ ↦ ‖K p‖ ^ 2) = fun p ↦
        ‖(p₀.1 - p.1)⁻¹‖ ^ 2 * ‖(1 - p₀.2 * star p.2)⁻¹‖ ^ 2 by ext p; simp [K, mul_pow],
      halfPlaneDiskMeasure_def,
      integral_prod_mul (μ := imagAxisMeasure) (ν := unitCircleMeasure)
        (fun s ↦ ‖(p₀.1 - s)⁻¹‖ ^ 2) (fun ξ ↦ ‖(1 - p₀.2 * star ξ)⁻¹‖ ^ 2),
      hval1, hval2, ← mul_inv]
  have hstep : ‖F p₀‖ ≤ Real.sqrt (∫ p, ‖K p‖ ^ 2 ∂halfPlaneDiskMeasure) *
      Real.sqrt (halfPlaneDiskHardyNormSq F) := by
    rw [← integral_cauchy_prod_smul hF hp₀]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_smul, halfPlaneDiskHardyNormSq_def] using
      cauchy_schwarz_halfPlaneDisk hKm.norm hF.aestronglyMeasurable.norm hK2 hF.integrable_norm_sq
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine hstep.trans_eq ?_
  rw [hKint, ← Real.sqrt_mul (by positivity), ← div_eq_inv_mul]

/-- Non-degeneracy of `halfPlaneDiskHardyNormSq`: if `halfPlaneDiskHardyNormSq F = 0`, then `F`
vanishes identically on `ℂ_+ × 𝔻`. -/
theorem IsInHalfPlaneDiskHardy.eq_zero_of_halfPlaneDiskHardyNormSq_eq_zero [CompleteSpace E]
    {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) (h0 : halfPlaneDiskHardyNormSq F = 0)
    {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ halfPlaneDiskOpen) : F p₀ = 0 := by
  have h := hF.norm_le_of_mem_halfPlaneDiskOpen hp₀
  rw [h0, zero_div, Real.sqrt_zero] at h; exact norm_le_zero_iff.mp h

end KernelIntegrability

/-! ### Pole-Shifted Double Cauchy and Partial-Derivative Reproducing Kernels -/

section DoubleCauchyKernels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
private lemma disk_pole_ne_zero {pi : ℂ} (hpi : pi ∈ extUnitDisk) {z : ℂ}
    (hz : z ∈ unitCircleSet) : star (z - pi) ≠ 0 := fun h0 ↦ by
  have hz1 : ‖z‖ = 1 := mem_unitCircleSet_iff.mp hz
  rw [sub_eq_zero.mp (star_eq_zero.mp h0)] at hz1; linarith [mem_extUnitDisk_iff.mp hpi]
private lemma inv_star_mem_openUnitDisk {pi : ℂ} (hpi : pi ∈ extUnitDisk) :
    (star pi)⁻¹ ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff, norm_inv, norm_star]
  exact inv_lt_one_of_one_lt₀ (mem_extUnitDisk_iff.mp hpi)
private lemma l2_inv_star_sub_unitCircle {pi : ℂ} (hpi : pi ∈ extUnitDisk) :
    AEStronglyMeasurable (fun z : ℂ ↦ (star (z - pi))⁻¹) unitCircleMeasure ∧
      Integrable (fun z : ℂ ↦ ‖(star (z - pi))⁻¹‖ ^ 2) unitCircleMeasure :=
  l2_continuousOn_unitCircle (k := fun z : ℂ ↦ (star (z - pi))⁻¹) <|
    (continuous_star.comp (continuous_id.sub continuous_const)).continuousOn.inv₀
      fun _ hz ↦ disk_pole_ne_zero hpi hz
private lemma l2_star_div_star_sub_sq_unitCircle {pi : ℂ} (hpi : pi ∈ extUnitDisk) :
    AEStronglyMeasurable (fun z : ℂ ↦ star z / (star (z - pi)) ^ 2) unitCircleMeasure ∧
      Integrable (fun z : ℂ ↦ ‖star z / (star (z - pi)) ^ 2‖ ^ 2) unitCircleMeasure :=
  l2_continuousOn_unitCircle (k := fun z : ℂ ↦ star z / (star (z - pi)) ^ 2) <|
    continuous_star.continuousOn.div
      ((continuous_star.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
      fun _ hz ↦ pow_ne_zero 2 (disk_pole_ne_zero hpi hz)
private lemma l2_inv_star_sub_sq_unitCircle {pi : ℂ} (hpi : pi ∈ extUnitDisk) :
    AEStronglyMeasurable (fun z : ℂ ↦ ((star (z - pi)) ^ 2)⁻¹) unitCircleMeasure ∧
      Integrable (fun z : ℂ ↦ ‖((star (z - pi)) ^ 2)⁻¹‖ ^ 2) unitCircleMeasure :=
  l2_continuousOn_unitCircle (k := fun z : ℂ ↦ ((star (z - pi)) ^ 2)⁻¹) <|
    ((continuous_star.comp (continuous_id.sub continuous_const)).pow 2).continuousOn.inv₀
      fun _ hz ↦ pow_ne_zero 2 (disk_pole_ne_zero hpi hz)

/-- Integrability of the double point-evaluation Cauchy kernel against `F ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem integrable_inv_star_sub_mul_inv_star_sub_smul {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    Integrable (fun p : ℂ × ℂ ↦ ((star (p.1 - lam))⁻¹ * (star (p.2 - pi))⁻¹) • F p)
      halfPlaneDiskMeasure :=
  let ⟨hm1, hi1⟩ := l2_inv_star_sub_imagAxis hlam
  let ⟨hm2, hi2⟩ := l2_inv_star_sub_unitCircle hpi
  hF.integrable_mul_smul hm1 hi1 hm2 hi2

/-- **Double Cauchy point-evaluation kernel** on `H²(ℂ_+ × 𝔻; E)`: evaluates to
`-(star pi)⁻¹ • F (-star lam, (star pi)⁻¹)`. -/
theorem integral_inv_star_sub_mul_inv_star_sub_smul [CompleteSpace E] {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((star (p.1 - lam))⁻¹ * (star (p.2 - pi))⁻¹) • F p ∂halfPlaneDiskMeasure =
      -(star pi)⁻¹ • F (-star lam, (star pi)⁻¹) :=
  (fubini_halfPlane_first (fun s ↦ (star (s - lam))⁻¹) (fun ξ ↦ (star (ξ - pi))⁻¹)
    (integrable_inv_star_sub_mul_inv_star_sub_smul hF hlam hpi)
    (hF.halfPlane_slice_ae.mono fun _ hξ ↦ integral_inv_star_sub_smul_imagAxisMeasure hξ hlam)
  ).trans <| integral_inv_star_sub_smul_unitCircleMeasure_disk
    (hF.disk_slice_open (-star lam) (neg_star_mem_openRightHalfPlane_iff.mpr hlam))
    (mem_extUnitDisk_iff.mp hpi)

/-- Integrability of the frequency (`s`) partial-derivative kernel against `F ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem integrable_inv_star_sub_sq_mul_inv_star_sub_smul {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    Integrable (fun p : ℂ × ℂ ↦ (((star (p.1 - lam)) ^ 2)⁻¹ * (star (p.2 - pi))⁻¹) • F p)
      halfPlaneDiskMeasure :=
  let ⟨hm1, hi1⟩ := l2_inv_star_sub_sq_imagAxis hlam
  let ⟨hm2, hi2⟩ := l2_inv_star_sub_unitCircle hpi
  hF.integrable_mul_smul hm1 hi1 hm2 hi2

/-- **Frequency partial-derivative Cauchy kernel** on `H²(ℂ_+ × 𝔻; E)`: evaluates to
`(star pi)⁻¹ • deriv (fun s ↦ F (s, (star pi)⁻¹)) (-star lam)`. -/
theorem integral_inv_star_sub_sq_mul_inv_star_sub_smul [CompleteSpace E] {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, (((star (p.1 - lam)) ^ 2)⁻¹ * (star (p.2 - pi))⁻¹) • F p ∂halfPlaneDiskMeasure =
      (star pi)⁻¹ • deriv (fun s ↦ F (s, (star pi)⁻¹)) (-star lam) := by
  refine (fubini_disk_first (fun s ↦ ((star (s - lam)) ^ 2)⁻¹) (fun ξ ↦ (star (ξ - pi))⁻¹)
    (integrable_inv_star_sub_sq_mul_inv_star_sub_smul hF hlam hpi)
    (hF.disk_slice_ae.mono fun _ hs ↦
      integral_inv_star_sub_smul_unitCircleMeasure_disk hs (mem_extUnitDisk_iff.mp hpi))).trans ?_
  rw [show (fun s : ℂ ↦ ((star (s - lam)) ^ 2)⁻¹ • (-(star pi)⁻¹ • F (s, (star pi)⁻¹))) =
      fun s ↦ (-(star pi)⁻¹) • (((star (s - lam)) ^ 2)⁻¹ • F (s, (star pi)⁻¹)) by
      ext s; rw [smul_smul, smul_smul, mul_comm],
    integral_smul, integral_inv_star_sub_sq_smul_imagAxisMeasure
      (hF.halfPlane_slice_open (star pi)⁻¹ (inv_star_mem_openUnitDisk hpi)) hlam,
    neg_smul, smul_neg, neg_neg]

/-- Integrability of the parameter (`ξ`) partial-derivative kernel against `F ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem integrable_inv_star_sub_mul_star_div_star_sub_sq_smul {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    Integrable (fun p : ℂ × ℂ ↦
        ((star (p.1 - lam))⁻¹ * (star p.2 / (star (p.2 - pi)) ^ 2)) • F p)
      halfPlaneDiskMeasure :=
  let ⟨hm1, hi1⟩ := l2_inv_star_sub_imagAxis hlam
  let ⟨hm2, hi2⟩ := l2_star_div_star_sub_sq_unitCircle hpi
  hF.integrable_mul_smul hm1 hi1 hm2 hi2

/-- **Parameter partial-derivative Cauchy kernel** on `H²(ℂ_+ × 𝔻; E)`: evaluates to
`((star pi) ^ 2)⁻¹ • deriv (fun ξ ↦ F (-star lam, ξ)) (star pi)⁻¹`. -/
theorem integral_inv_star_sub_mul_star_div_star_sub_sq_smul [CompleteSpace E] {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((star (p.1 - lam))⁻¹ * (star p.2 / (star (p.2 - pi)) ^ 2)) • F p
      ∂halfPlaneDiskMeasure =
      ((star pi) ^ 2)⁻¹ • deriv (fun ξ ↦ F (-star lam, ξ)) (star pi)⁻¹ :=
  (fubini_halfPlane_first (fun s ↦ (star (s - lam))⁻¹) (fun ξ ↦ star ξ / (star (ξ - pi)) ^ 2)
    (integrable_inv_star_sub_mul_star_div_star_sub_sq_smul hF hlam hpi)
    (hF.halfPlane_slice_ae.mono fun _ hξ ↦ integral_inv_star_sub_smul_imagAxisMeasure hξ hlam)
  ).trans <| integral_star_div_star_sub_sq_smul_unitCircleMeasure_disk
    (hF.disk_slice_open (-star lam) (neg_star_mem_openRightHalfPlane_iff.mpr hlam))
    (mem_extUnitDisk_iff.mp hpi)

/-- Integrability of the unshifted parameter double-pole kernel against `F ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem integrable_inv_star_sub_mul_inv_star_sub_sq_smul {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    Integrable (fun p : ℂ × ℂ ↦ ((star (p.1 - lam))⁻¹ * ((star (p.2 - pi)) ^ 2)⁻¹) • F p)
      halfPlaneDiskMeasure :=
  let ⟨hm1, hi1⟩ := l2_inv_star_sub_imagAxis hlam
  let ⟨hm2, hi2⟩ := l2_inv_star_sub_sq_unitCircle hpi
  hF.integrable_mul_smul hm1 hi1 hm2 hi2

/-- **Unshifted parameter double-pole kernel** on `H²(ℂ_+ × 𝔻; E)`: evaluates to
`((star pi) ^ 2)⁻¹ • (F (-star lam, (star pi)⁻¹) +
  (star pi)⁻¹ • ∂_ξ F (-star lam, (star pi)⁻¹))`. -/
theorem integral_inv_star_sub_mul_inv_star_sub_sq_smul [CompleteSpace E] {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((star (p.1 - lam))⁻¹ * ((star (p.2 - pi)) ^ 2)⁻¹) • F p ∂halfPlaneDiskMeasure =
      ((star pi) ^ 2)⁻¹ • (F (-star lam, (star pi)⁻¹) +
        (star pi)⁻¹ • deriv (fun ξ ↦ F (-star lam, ξ)) (star pi)⁻¹) :=
  (fubini_halfPlane_first (fun s ↦ (star (s - lam))⁻¹) (fun ξ ↦ ((star (ξ - pi)) ^ 2)⁻¹)
    (integrable_inv_star_sub_mul_inv_star_sub_sq_smul hF hlam hpi)
    (hF.halfPlane_slice_ae.mono fun _ hξ ↦ integral_inv_star_sub_smul_imagAxisMeasure hξ hlam)
  ).trans <| integral_inv_star_sub_sq_smul_unitCircleMeasure_disk
    (hF.disk_slice_open (-star lam) (neg_star_mem_openRightHalfPlane_iff.mpr hlam))
    (mem_extUnitDisk_iff.mp hpi)

/-- Integrability of the shifted frequency double-pole kernel `star p.1 / (star (p.1 - lam)) ^ 2`
times `(star (p.2 - pi))⁻¹` against `F ∈ H²(ℂ_+ × 𝔻; E)`. -/
theorem integrable_star_div_star_sub_sq_mul_inv_star_sub_smul {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    Integrable (fun p : ℂ × ℂ ↦
        ((star p.1 / (star (p.1 - lam)) ^ 2) * (star (p.2 - pi))⁻¹) • F p)
      halfPlaneDiskMeasure :=
  let ⟨hm1, hi1⟩ := l2_star_div_star_sub_sq_imagAxis hlam
  let ⟨hm2, hi2⟩ := l2_inv_star_sub_unitCircle hpi
  hF.integrable_mul_smul hm1 hi1 hm2 hi2

/-- **Shifted frequency double-pole kernel** on `H²(ℂ_+ × 𝔻; E)` (for Kronecker `E`-gradients):
evaluates to `-(star pi)⁻¹ • (F (-star lam, (star pi)⁻¹) - star lam • ∂_s F)`. -/
theorem integral_star_div_star_sub_sq_mul_inv_star_sub_smul [CompleteSpace E] {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((star p.1 / (star (p.1 - lam)) ^ 2) * (star (p.2 - pi))⁻¹) • F p
      ∂halfPlaneDiskMeasure =
      -(star pi)⁻¹ • (F (-star lam, (star pi)⁻¹) -
        star lam • deriv (fun s ↦ F (s, (star pi)⁻¹)) (-star lam)) := by
  refine (fubini_disk_first (fun s ↦ star s / (star (s - lam)) ^ 2) (fun ξ ↦ (star (ξ - pi))⁻¹)
    (integrable_star_div_star_sub_sq_mul_inv_star_sub_smul hF hlam hpi)
    (hF.disk_slice_ae.mono fun _ hs ↦
      integral_inv_star_sub_smul_unitCircleMeasure_disk hs (mem_extUnitDisk_iff.mp hpi))).trans ?_
  rw [show (fun s : ℂ ↦ (star s / (star (s - lam)) ^ 2) • (-(star pi)⁻¹ • F (s, (star pi)⁻¹))) =
      fun s ↦ (-(star pi)⁻¹) • ((star s / (star (s - lam)) ^ 2) • F (s, (star pi)⁻¹)) by
      ext s; rw [smul_smul, smul_smul, mul_comm],
    integral_smul, integral_star_div_star_sub_sq_smul_imagAxisMeasure
      (hF.halfPlane_slice_open (star pi)⁻¹ (inv_star_mem_openUnitDisk hpi)) hlam, neg_smul]

/-! ### Continuous Linear and Conjugate-Linear Post-Composition Variants -/

section LinearAndAntilinear

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
private lemma deriv_comp_clm_fst (L : E →L[ℂ] E') {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    deriv (fun s ↦ L (F (s, (star pi)⁻¹))) (-star lam) =
      L (deriv (fun s ↦ F (s, (star pi)⁻¹)) (-star lam)) :=
  (L.hasFDerivAt.comp_hasDerivAt (-star lam)
    ((hF.differentiableOn_fst (inv_star_mem_openUnitDisk hpi)).differentiableAt
      (isOpen_openRightHalfPlane.mem_nhds
        (neg_star_mem_openRightHalfPlane_iff.mpr hlam))).hasDerivAt).deriv
private lemma deriv_comp_clm_snd (L : E →L[ℂ] E') {F : ℂ × ℂ → E}
    (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    deriv (fun ξ ↦ L (F (-star lam, ξ))) (star pi)⁻¹ =
      L (deriv (fun ξ ↦ F (-star lam, ξ)) (star pi)⁻¹) :=
  (L.hasFDerivAt.comp_hasDerivAt (star pi)⁻¹
    ((hF.differentiableOn_snd (neg_star_mem_openRightHalfPlane_iff.mpr hlam)).differentiableAt
      (isOpen_openUnitDisk.mem_nhds (inv_star_mem_openUnitDisk hpi))).hasDerivAt).deriv

/-- Double point-evaluation kernel post-composed with `L : E →L[ℂ] E'`. -/
theorem integral_inv_star_sub_mul_inv_star_sub_comp_clm [CompleteSpace E'] (L : E →L[ℂ] E')
    {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((star (p.1 - lam))⁻¹ * (star (p.2 - pi))⁻¹) • L (F p) ∂halfPlaneDiskMeasure =
      -(star pi)⁻¹ • L (F (-star lam, (star pi)⁻¹)) :=
  integral_inv_star_sub_mul_inv_star_sub_smul (hF.comp_clm L) hlam hpi

/-- Frequency partial-derivative kernel post-composed with `L : E →L[ℂ] E'`. -/
theorem integral_inv_star_sub_sq_mul_inv_star_sub_comp_clm [CompleteSpace E'] (L : E →L[ℂ] E')
    {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, (((star (p.1 - lam)) ^ 2)⁻¹ * (star (p.2 - pi))⁻¹) • L (F p)
      ∂halfPlaneDiskMeasure =
      (star pi)⁻¹ • L (deriv (fun s ↦ F (s, (star pi)⁻¹)) (-star lam)) := by
  rw [integral_inv_star_sub_sq_mul_inv_star_sub_smul (hF.comp_clm L) hlam hpi,
    deriv_comp_clm_fst L hF hlam hpi]

/-- Parameter partial-derivative kernel post-composed with `L : E →L[ℂ] E'`. -/
theorem integral_inv_star_sub_mul_star_div_star_sub_sq_comp_clm [CompleteSpace E'] (L : E →L[ℂ] E')
    {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((star (p.1 - lam))⁻¹ * (star p.2 / (star (p.2 - pi)) ^ 2)) • L (F p)
      ∂halfPlaneDiskMeasure =
      ((star pi) ^ 2)⁻¹ • L (deriv (fun ξ ↦ F (-star lam, ξ)) (star pi)⁻¹) := by
  rw [integral_inv_star_sub_mul_star_div_star_sub_sq_smul (hF.comp_clm L) hlam hpi,
    deriv_comp_clm_snd L hF hlam hpi]

/-- Unshifted parameter double-pole kernel post-composed with `L : E →L[ℂ] E'`. -/
theorem integral_inv_star_sub_mul_inv_star_sub_sq_comp_clm [CompleteSpace E'] (L : E →L[ℂ] E')
    {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((star (p.1 - lam))⁻¹ * ((star (p.2 - pi)) ^ 2)⁻¹) • L (F p)
      ∂halfPlaneDiskMeasure =
      ((star pi) ^ 2)⁻¹ • (L (F (-star lam, (star pi)⁻¹)) +
        (star pi)⁻¹ • L (deriv (fun ξ ↦ F (-star lam, ξ)) (star pi)⁻¹)) := by
  rw [integral_inv_star_sub_mul_inv_star_sub_sq_smul (hF.comp_clm L) hlam hpi,
    deriv_comp_clm_snd L hF hlam hpi]

/-- Shifted frequency double-pole kernel post-composed with `L : E →L[ℂ] E'`. -/
theorem integral_star_div_star_sub_sq_mul_inv_star_sub_comp_clm [CompleteSpace E'] (L : E →L[ℂ] E')
    {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F) {lam pi : ℂ}
    (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((star p.1 / (star (p.1 - lam)) ^ 2) * (star (p.2 - pi))⁻¹) • L (F p)
      ∂halfPlaneDiskMeasure =
      -(star pi)⁻¹ • (L (F (-star lam, (star pi)⁻¹)) -
        star lam • L (deriv (fun s ↦ F (s, (star pi)⁻¹)) (-star lam))) := by
  rw [integral_star_div_star_sub_sq_mul_inv_star_sub_smul (hF.comp_clm L) hlam hpi,
    deriv_comp_clm_fst L hF hlam hpi]

private def antilinearToRealCLM (A : E →SL[starRingEnd ℂ] E') : E →L[ℝ] E' where
  toFun := A; map_add' := A.map_add; cont := A.continuous
  map_smul' r x := by
    change A (r • x) = r • A x
    rw [← algebraMap_smul ℂ r x, A.map_smulₛₗ, Complex.coe_algebraMap, Complex.conj_ofReal,
      ← Complex.coe_algebraMap, algebraMap_smul]
private lemma integral_antilinear_prod [CompleteSpace E] [CompleteSpace E']
    (A : E →SL[starRingEnd ℂ] E') {c : ℂ × ℂ → ℂ} {F : ℂ × ℂ → E} {v : E}
    (hint : Integrable (fun p ↦ star (c p) • F p) halfPlaneDiskMeasure)
    (heval : ∫ p, star (c p) • F p ∂halfPlaneDiskMeasure = v) :
    ∫ p, c p • A (F p) ∂halfPlaneDiskMeasure = A v := by
  have hcomm := (antilinearToRealCLM A).integral_comp_comm hint
  rw [heval] at hcomm; change _ = (antilinearToRealCLM A) v; rw [← hcomm]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by
    change c p • A (F p) = A (star (c p) • F p); rw [A.map_smulₛₗ]; simp)

/-- Conjugate-linear double point-evaluation kernel (e.g. `star` or `Matrix.conjTranspose`). -/
theorem integral_inv_sub_mul_inv_sub_comp_antilinear [CompleteSpace E] [CompleteSpace E']
    (A : E →SL[starRingEnd ℂ] E') {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F)
    {lam pi : ℂ} (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((p.1 - lam)⁻¹ * (p.2 - pi)⁻¹) • A (F p) ∂halfPlaneDiskMeasure =
      -pi⁻¹ • A (F (-star lam, (star pi)⁻¹)) := by
  have h := integral_antilinear_prod A (c := fun p ↦ (p.1 - lam)⁻¹ * (p.2 - pi)⁻¹)
    (by simpa [star_mul, star_inv₀, mul_comm] using
      integrable_inv_star_sub_mul_inv_star_sub_smul hF hlam hpi)
    (by simpa [star_mul, star_inv₀, mul_comm] using
      integral_inv_star_sub_mul_inv_star_sub_smul hF hlam hpi)
  rw [h, map_neg, A.map_smulₛₗ]; simp

/-- Conjugate-linear frequency partial-derivative kernel. -/
theorem integral_inv_sub_sq_mul_inv_sub_comp_antilinear [CompleteSpace E] [CompleteSpace E']
    (A : E →SL[starRingEnd ℂ] E') {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F)
    {lam pi : ℂ} (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, (((p.1 - lam) ^ 2)⁻¹ * (p.2 - pi)⁻¹) • A (F p) ∂halfPlaneDiskMeasure =
      pi⁻¹ • A (deriv (fun s ↦ F (s, (star pi)⁻¹)) (-star lam)) := by
  have h := integral_antilinear_prod A (c := fun p ↦ ((p.1 - lam) ^ 2)⁻¹ * (p.2 - pi)⁻¹)
    (by simpa [star_mul, star_inv₀, star_pow, mul_comm] using
      integrable_inv_star_sub_sq_mul_inv_star_sub_smul hF hlam hpi)
    (by simpa [star_mul, star_inv₀, star_pow, mul_comm] using
      integral_inv_star_sub_sq_mul_inv_star_sub_smul hF hlam hpi)
  rw [h, A.map_smulₛₗ]; simp

/-- Conjugate-linear parameter partial-derivative kernel. -/
theorem integral_inv_sub_mul_id_div_sub_sq_comp_antilinear [CompleteSpace E] [CompleteSpace E']
    (A : E →SL[starRingEnd ℂ] E') {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F)
    {lam pi : ℂ} (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((p.1 - lam)⁻¹ * (p.2 / (p.2 - pi) ^ 2)) • A (F p) ∂halfPlaneDiskMeasure =
      (pi ^ 2)⁻¹ • A (deriv (fun ξ ↦ F (-star lam, ξ)) (star pi)⁻¹) := by
  have h := integral_antilinear_prod A (c := fun p ↦ (p.1 - lam)⁻¹ * (p.2 / (p.2 - pi) ^ 2))
    (by simpa [star_mul, star_div₀, star_inv₀, star_pow, mul_comm] using
      integrable_inv_star_sub_mul_star_div_star_sub_sq_smul hF hlam hpi)
    (by simpa [star_mul, star_div₀, star_inv₀, star_pow, mul_comm] using
      integral_inv_star_sub_mul_star_div_star_sub_sq_smul hF hlam hpi)
  rw [h, A.map_smulₛₗ]; simp

/-- Conjugate-linear unshifted parameter double-pole kernel. -/
theorem integral_inv_sub_mul_inv_sub_sq_comp_antilinear [CompleteSpace E] [CompleteSpace E']
    (A : E →SL[starRingEnd ℂ] E') {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F)
    {lam pi : ℂ} (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((p.1 - lam)⁻¹ * ((p.2 - pi) ^ 2)⁻¹) • A (F p) ∂halfPlaneDiskMeasure =
      (pi ^ 2)⁻¹ • (A (F (-star lam, (star pi)⁻¹)) +
        pi⁻¹ • A (deriv (fun ξ ↦ F (-star lam, ξ)) (star pi)⁻¹)) := by
  have h := integral_antilinear_prod A (c := fun p ↦ (p.1 - lam)⁻¹ * ((p.2 - pi) ^ 2)⁻¹)
    (by simpa [star_mul, star_inv₀, star_pow, mul_comm] using
      integrable_inv_star_sub_mul_inv_star_sub_sq_smul hF hlam hpi)
    (by simpa [star_mul, star_inv₀, star_pow, mul_comm] using
      integral_inv_star_sub_mul_inv_star_sub_sq_smul hF hlam hpi)
  rw [h, map_add, A.map_smulₛₗ, A.map_smulₛₗ, A.map_smulₛₗ]; simp [smul_add]

/-- Conjugate-linear shifted frequency double-pole kernel. -/
theorem integral_id_div_sub_sq_mul_inv_sub_comp_antilinear [CompleteSpace E] [CompleteSpace E']
    (A : E →SL[starRingEnd ℂ] E') {F : ℂ × ℂ → E} (hF : IsInHalfPlaneDiskHardy F)
    {lam pi : ℂ} (hlam : lam ∈ openLeftHalfPlane) (hpi : pi ∈ extUnitDisk) :
    ∫ p : ℂ × ℂ, ((p.1 / (p.1 - lam) ^ 2) * (p.2 - pi)⁻¹) • A (F p) ∂halfPlaneDiskMeasure =
      -pi⁻¹ • (A (F (-star lam, (star pi)⁻¹)) -
        lam • A (deriv (fun s ↦ F (s, (star pi)⁻¹)) (-star lam))) := by
  have h := integral_antilinear_prod A (c := fun p ↦ (p.1 / (p.1 - lam) ^ 2) * (p.2 - pi)⁻¹)
    (by simpa [star_mul, star_div₀, star_inv₀, star_pow, mul_comm] using
      integrable_star_div_star_sub_sq_mul_inv_star_sub_smul hF hlam hpi)
    (by simpa [star_mul, star_div₀, star_inv₀, star_pow, mul_comm] using
      integral_star_div_star_sub_sq_mul_inv_star_sub_smul hF hlam hpi)
  rw [h, map_neg, A.map_smulₛₗ, map_sub, A.map_smulₛₗ]; simp

end LinearAndAntilinear

end DoubleCauchyKernels

/-! ### Concrete `[Nontrivial]` Witnesses and Sign Checks -/

section Witnesses

/-- Concrete membership witness: `F (s, ξ) = (s + 1)⁻¹ * (ξ - 2)⁻¹ ∈ H²(ℂ_+ × 𝔻; ℂ)`. -/
theorem isInHalfPlaneDiskHardy_witness_pole :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ (p.1 + 1)⁻¹ * (p.2 - 2)⁻¹) := by
  simpa [sub_neg_eq_add] using isInHalfPlaneDiskHardy_inv_sub_mul_inv_sub
    (lam := -1) (pi := 2) (by simp) (by simp)

/-- Concrete membership witness: `F (s, ξ) = (s + 1)⁻¹ ∈ H²(ℂ_+ × 𝔻; ℂ)`. -/
theorem isInHalfPlaneDiskHardy_witness_const_disk :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ (p.1 + 1)⁻¹) := by
  simpa [mul_one] using isInHalfPlaneHardy_inv_add_one.mul_disk isInUnitDiskHardy_const_one

/-- Concrete membership witness: `F (s, ξ) = (s + 1)⁻¹ * ξ ∈ H²(ℂ_+ × 𝔻; ℂ)`. -/
theorem isInHalfPlaneDiskHardy_witness_id_disk :
    IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ (p.1 + 1)⁻¹ * p.2) :=
  isInHalfPlaneHardy_inv_add_one.mul_disk isInUnitDiskHardy_id

/-- Exact squared Hardy norm of `(s + 1)⁻¹ * (ξ - 2)⁻¹`: `‖F‖² = 1 / 6`. -/
theorem halfPlaneDiskHardyNormSq_witness_pole :
    halfPlaneDiskHardyNormSq (fun p : ℂ × ℂ ↦ (p.1 + 1)⁻¹ * (p.2 - 2)⁻¹) = (6 : ℝ)⁻¹ := by
  have hprod := halfPlaneDiskHardyNormSq_smul_prod
    (f := fun s : ℂ ↦ (s + 1)⁻¹) (g := fun ξ : ℂ ↦ (ξ - 2)⁻¹)
  simp only [smul_eq_mul] at hprod
  rw [hprod, halfPlaneHardyNormSq_inv_add_one]
  have hdisk : unitDiskHardyNormSq (fun ξ : ℂ ↦ (ξ - 2)⁻¹) = (3 : ℝ)⁻¹ := by
    rw [unitDiskHardyNormSq_def]
    have hcongr : (fun z : ℂ ↦ ‖(z - 2)⁻¹‖ ^ 2) =
        fun z ↦ (4 : ℝ)⁻¹ * ‖(1 - (2 : ℂ)⁻¹ * star z)⁻¹‖ ^ 2 := by
      ext z
      rw [norm_inv, ← norm_star (z - 2), star_sub, show star (2 : ℂ) = 2 by simp]
      have hfac : star z - 2 = (-2 : ℂ) * (1 - (2 : ℂ)⁻¹ * star z) := by ring
      rw [hfac, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by simp, mul_inv, mul_pow,
        inv_pow, norm_inv]
      norm_num
    obtain ⟨_, _, hsz⟩ := l2_szego_unitCircle (w := (2 : ℂ)⁻¹) (by simp; norm_num)
    rw [hcongr, integral_const_mul, hsz]; norm_num
  rw [hdisk]; norm_num

/-- Sharpness witness: equality holds in `norm_le_of_mem_halfPlaneDiskOpen` for
`F (s, ξ) = (s + 1)⁻¹ * (ξ - 2)⁻¹` at `(1, 1/2)`. -/
theorem norm_witness_pole_eq_bound :
    ‖((1 : ℂ) + 1)⁻¹ * ((2 : ℂ)⁻¹ - 2)⁻¹‖ =
      Real.sqrt (halfPlaneDiskHardyNormSq (fun p : ℂ × ℂ ↦ (p.1 + 1)⁻¹ * (p.2 - 2)⁻¹) /
        (2 * (1 : ℂ).re * (1 - ‖(2 : ℂ)⁻¹‖ ^ 2))) := by
  rw [halfPlaneDiskHardyNormSq_witness_pole]
  have hlhs : ‖((1 : ℂ) + 1)⁻¹ * ((2 : ℂ)⁻¹ - 2)⁻¹‖ = (3 : ℝ)⁻¹ := by
    rw [show ((1 : ℂ) + 1)⁻¹ * ((2 : ℂ)⁻¹ - 2)⁻¹ = -(3 : ℂ)⁻¹ by norm_num, norm_neg, norm_inv]
    norm_num
  rw [hlhs]; norm_num
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
private lemma deriv_inv_sub_two_at_half :
    deriv (fun ξ : ℂ ↦ (ξ - 2)⁻¹) (2 : ℂ)⁻¹ = -(4 / 9 : ℂ) := by
  have hd : HasDerivAt (fun ξ : ℂ ↦ (ξ - 2)⁻¹) (-1 / ((2 : ℂ)⁻¹ - 2) ^ 2) (2 : ℂ)⁻¹ :=
    ((hasDerivAt_id (2 : ℂ)⁻¹).sub_const (2 : ℂ)).inv (by norm_num)
  rw [hd.deriv]; norm_num
private lemma diffAt_inv_add_one : DifferentiableAt ℂ (fun s : ℂ ↦ (s + 1)⁻¹) (1 : ℂ) :=
  (differentiableAt_id.add (differentiableAt_const (1 : ℂ))).inv (by norm_num)
private lemma diffAt_inv_sub_two : DifferentiableAt ℂ (fun ξ : ℂ ↦ (ξ - 2)⁻¹) (2 : ℂ)⁻¹ :=
  (differentiableAt_id.sub (differentiableAt_const (2 : ℂ))).inv (by norm_num)

/-- Sign check 1: double point-evaluation kernel on `(s + 1)⁻¹ * (ξ - 2)⁻¹` at `(-1, 2)`. -/
theorem witness_integral_point_eval_pole :
    ∫ p : ℂ × ℂ, ((star (p.1 - (-1 : ℂ)))⁻¹ * (star (p.2 - 2))⁻¹) *
      ((p.1 + 1)⁻¹ * (p.2 - 2)⁻¹) ∂halfPlaneDiskMeasure = (6 : ℂ)⁻¹ := by
  have h := integral_inv_star_sub_mul_inv_star_sub_smul isInHalfPlaneDiskHardy_witness_pole
    (lam := -1) (pi := 2) (by simp) (by simp)
  simp only [smul_eq_mul, star_neg, star_one, neg_neg, show star (2 : ℂ) = 2 by simp] at h
  rw [h]; norm_num

/-- Sign check 2: frequency partial-derivative kernel on `(s + 1)⁻¹ * (ξ - 2)⁻¹` at `(-1, 2)`. -/
theorem witness_integral_deriv_freq_pole :
    ∫ p : ℂ × ℂ, (((star (p.1 - (-1 : ℂ))) ^ 2)⁻¹ * (star (p.2 - 2))⁻¹) *
      ((p.1 + 1)⁻¹ * (p.2 - 2)⁻¹) ∂halfPlaneDiskMeasure = (12 : ℂ)⁻¹ := by
  have h := integral_inv_star_sub_sq_mul_inv_star_sub_smul isInHalfPlaneDiskHardy_witness_pole
    (lam := -1) (pi := 2) (by simp) (by simp)
  simp only [smul_eq_mul, star_neg, star_one, neg_neg, show star (2 : ℂ) = 2 by simp] at h
  rw [h, deriv_mul_const diffAt_inv_add_one, deriv_inv_add_one_at_one]; norm_num

/-- Sign check 3: parameter partial-derivative kernel on `(s + 1)⁻¹ * (ξ - 2)⁻¹` at `(-1, 2)`. -/
theorem witness_integral_deriv_param_pole :
    ∫ p : ℂ × ℂ, ((star (p.1 - (-1 : ℂ)))⁻¹ * (star p.2 / (star (p.2 - 2)) ^ 2)) *
      ((p.1 + 1)⁻¹ * (p.2 - 2)⁻¹) ∂halfPlaneDiskMeasure = -(18 : ℂ)⁻¹ := by
  have h := integral_inv_star_sub_mul_star_div_star_sub_sq_smul
    isInHalfPlaneDiskHardy_witness_pole (lam := -1) (pi := 2) (by simp) (by simp)
  simp only [smul_eq_mul, star_neg, star_one, neg_neg, show star (2 : ℂ) = 2 by simp] at h
  rw [h, deriv_const_mul _ diffAt_inv_sub_two, deriv_inv_sub_two_at_half]; norm_num

/-- Sign check 4: unshifted parameter double-pole kernel on `(s + 1)⁻¹ * (ξ - 2)⁻¹` at `(-1, 2)`. -/
theorem witness_integral_double_pole_param :
    ∫ p : ℂ × ℂ, ((star (p.1 - (-1 : ℂ)))⁻¹ * ((star (p.2 - 2)) ^ 2)⁻¹) *
      ((p.1 + 1)⁻¹ * (p.2 - 2)⁻¹) ∂halfPlaneDiskMeasure = -(9 : ℂ)⁻¹ := by
  have h := integral_inv_star_sub_mul_inv_star_sub_sq_smul
    isInHalfPlaneDiskHardy_witness_pole (lam := -1) (pi := 2) (by simp) (by simp)
  simp only [smul_eq_mul, star_neg, star_one, neg_neg, show star (2 : ℂ) = 2 by simp] at h
  rw [h, deriv_const_mul _ diffAt_inv_sub_two, deriv_inv_sub_two_at_half]; norm_num

/-- Sign check 5: shifted frequency double-pole kernel on `(s + 1)⁻¹ * (ξ - 2)⁻¹` at `(-1, 2)`. -/
theorem witness_integral_shifted_freq_pole :
    ∫ p : ℂ × ℂ, ((star p.1 / (star (p.1 - (-1 : ℂ))) ^ 2) * (star (p.2 - 2))⁻¹) *
      ((p.1 + 1)⁻¹ * (p.2 - 2)⁻¹) ∂halfPlaneDiskMeasure = (12 : ℂ)⁻¹ := by
  have h := integral_star_div_star_sub_sq_mul_inv_star_sub_smul
    isInHalfPlaneDiskHardy_witness_pole (lam := -1) (pi := 2) (by simp) (by simp)
  simp only [smul_eq_mul, star_neg, star_one, neg_neg, show star (2 : ℂ) = 2 by simp] at h
  rw [h, deriv_mul_const diffAt_inv_add_one, deriv_inv_add_one_at_one]; norm_num

/-- Sign check on `(s + 1)⁻¹ * ξ`: parameter partial-derivative kernel evaluates to `1 / 8`. -/
theorem witness_integral_deriv_param_id :
    ∫ p : ℂ × ℂ, ((star (p.1 - (-1 : ℂ)))⁻¹ * (star p.2 / (star (p.2 - 2)) ^ 2)) *
      ((p.1 + 1)⁻¹ * p.2) ∂halfPlaneDiskMeasure = (8 : ℂ)⁻¹ := by
  have h := integral_inv_star_sub_mul_star_div_star_sub_sq_smul
    isInHalfPlaneDiskHardy_witness_id_disk (lam := -1) (pi := 2) (by simp) (by simp)
  simp only [smul_eq_mul, star_neg, star_one, neg_neg, show star (2 : ℂ) = 2 by simp] at h
  rw [h, deriv_const_mul _ differentiableAt_id, deriv_id'']; norm_num

/-- Non-membership witness: the constant function `1` does not belong to `H²(ℂ_+ × 𝔻; ℂ)`. -/
theorem not_isInHalfPlaneDiskHardy_const_one :
    ¬ IsInHalfPlaneDiskHardy (fun _ : ℂ × ℂ ↦ (1 : ℂ)) := fun h ↦
  not_isInHalfPlaneHardy_const_one (h.halfPlane_slice_open 0 (by simp))

/-- Non-membership witness: `(s, ξ) ↦ (s + 1)⁻¹ * ξ⁻¹` does not belong to `H²(ℂ_+ × 𝔻; ℂ)`. -/
theorem not_isInHalfPlaneDiskHardy_inv_snd :
    ¬ IsInHalfPlaneDiskHardy (fun p : ℂ × ℂ ↦ (p.1 + 1)⁻¹ * p.2⁻¹) := fun h ↦ by
  have hd := (h.disk_slice_open 1 (by simp)).smul (2 : ℂ)
  refine not_isInUnitDiskHardy_inv ?_
  convert hd using 1; ext ξ; simp only [smul_eq_mul]; ring

end Witnesses

end Complex
