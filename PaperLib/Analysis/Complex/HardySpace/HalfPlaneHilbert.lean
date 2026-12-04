/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import PaperLib.Analysis.Complex.HalfPlaneHardy.HardySpace
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Hilbert-Space Carrier, Cayley Isomorphism, Conjugation, and Composition Operators on `H²(ℂ_+)`

Hilbert-space carrier `Complex.HalfPlaneHardySpace` of `H²(ℂ_+)` inside `Lp ℂ 2 imagAxisMeasure`
via the Paley–Wiener isometry, holomorphic evaluation, reproducing kernels, vertical-`L²`-bound
representation `ofHolomorphicBound`, canonical conjugations `diskConj` and `conj`, unitary Cayley
isomorphism `cayleyEquiv : TauCeti.HardySpace ≃ₗᵢ[ℂ] HalfPlaneHardySpace`, separability, and
bounded composition operators.

## Main declarations

- Carrier & evaluation: `Complex.paleyWienerSub`, `Complex.halfPlaneHardySubmodule`,
  `Complex.HalfPlaneHardySpace`, `Complex.isClosed_halfPlaneHardySubmodule`,
  `Complex.paleyWienerEquiv`, `Complex.HalfPlaneHardySpace.halfPlaneFunction`,
  `Complex.HalfPlaneHardySpace.differentiableOn_halfPlaneFunction`,
  `Complex.HalfPlaneHardySpace.ext_halfPlaneFunction`,
  `Complex.HalfPlaneHardySpace.norm_halfPlaneFunction_le`,
  `Complex.HalfPlaneHardySpace.ofIsInHalfPlaneHardy`.
- Reproducing kernels & vertical-`L²` bound: `Complex.HalfPlaneHardySpace.reproducingKernel`,
  `Complex.HalfPlaneHardySpace.halfPlaneFunction_reproducingKernel`,
  `Complex.HalfPlaneHardySpace.inner_reproducingKernel`,
  `Complex.HalfPlaneHardySpace.norm_reproducingKernel_sq`,
  `Complex.HalfPlaneHardySpace.norm_reproducingKernel`,
  `Complex.HalfPlaneHardySpace.reproducingKernel_ne_zero`,
  `Complex.HalfPlaneHardySpace.eq_reproducingKernel_iff`,
  `Complex.HalfPlaneHardySpace.ofHolomorphicBound`,
  `Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound`,
  `Complex.HalfPlaneHardySpace.norm_sq_ofHolomorphicBound_le`,
  `Complex.HalfPlaneHardySpace.tendsto_integral_norm_sq_ofHolomorphicBound`.
- Conjugations, Cayley & composition operators: `TauCeti.HardySpace.diskConj`,
  `TauCeti.HardySpace.diskFunction_diskConj`, `Complex.HalfPlaneHardySpace.conj`,
  `Complex.HalfPlaneHardySpace.halfPlaneFunction_conj`, `Complex.HalfPlaneHardySpace.cayleyEquiv`,
  `Complex.HalfPlaneHardySpace.halfPlaneFunction_cayleyEquiv`,
  `Complex.HalfPlaneHardySpace.diskFunction_cayleyEquiv_symm`,
  `Complex.HalfPlaneHardySpace.cayleyEquiv_diskConj`,
  `Complex.HalfPlaneHardySpace.IsCompositionOp`, `Complex.HalfPlaneHardySpace.HasBoundedCompOp`,
  `Complex.HalfPlaneHardySpace.compOp`, `Complex.HalfPlaneHardySpace.eq_of_isCompositionOp`,
  `Complex.HalfPlaneHardySpace.adjoint_compOp_reproducingKernel`,
  `Complex.HalfPlaneHardySpace.isCompositionOp_id`,
  `Complex.HalfPlaneHardySpace.isCompositionOp_vertShift`,
  `Complex.HalfPlaneHardySpace.not_hasBoundedCompOp_const`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib
open scoped ENNReal FourierTransform InnerProductSpace

namespace Complex

section Helpers

private lemma inner_Lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F G : Lp ℂ 2 μ) : ⟪F, G⟫_ℂ = ∫ t : α, star (F t) * G t ∂μ :=
  (L2.inner_def F G).trans
    (integral_congr_ae (ae_of_all _ fun t ↦ by simp [RCLike.inner_apply, mul_comm]))
private lemma inner_toLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ t : α, star (f t) * g t ∂μ := by
  rw [inner_Lp_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2; rw [h1, h2]
private lemma integral_norm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (G : Lp ℂ 2 μ) : ∫ t : α, ‖G t‖ ^ 2 ∂μ = ‖G‖ ^ 2 := by
  have h := inner_Lp_eq_integral G G
  rw [inner_self_eq_norm_sq_to_K, show (fun t : α ↦ star (G t) * G t) =
      fun t : α ↦ ((‖G t‖ ^ 2 : ℝ) : ℂ) by ext t; simp [Complex.conj_mul'],
    integral_complex_ofReal] at h
  simp [← Complex.ofReal_pow] at h; exact h.symm
private lemma integral_norm_sq_eq_norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : ∫ t : α, ‖f t‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 :=
  (integral_norm_sq_Lp (hf.toLp f)).symm.trans
    (integral_congr_ae (hf.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])) |>.symm
private lemma ofReal_norm_sq_eq_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  simp [← Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
private lemma memLp_of_isInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    MemLp F 2 imagAxisMeasure := by
  have hc₀ : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
  obtain ⟨g, hg, hfg⟩ := measurableEmbedding_imagAxisParam.aestronglyMeasurable_map_iff.mpr
    ((funext fun ω ↦ congrArg F (imagAxisParam_def ω) :
      F ∘ imagAxisParam = fun ω : ℝ ↦ F (I * (ω : ℂ))) ▸ hF.aestronglyMeasurable_boundary)
  refine (memLp_two_iff_integrable_sq_norm ⟨g, hg, ?_⟩).mpr hF.integrable_sq_imagAxisMeasure
  rw [imagAxisMeasure_def, Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc₀]; exact hfg
private lemma norm_sub_sq_eq_zero_of_inner_eq {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H → K)
    (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) {x : H} {y : K}
    (hxy : ∀ z : H, ⟪T z, y⟫_ℂ = ⟪z, x⟫_ℂ) (hyy : ⟪y, y⟫_ℂ = ⟪x, x⟫_ℂ) : T x = y := by
  apply sub_eq_zero.mp; rw [← norm_eq_zero, ← sq_eq_zero_iff]; apply Complex.ofReal_injective
  rw [ofReal_norm_sq_eq_inner, Complex.ofReal_zero, inner_sub_left, inner_sub_right,
    inner_sub_right, hT x x, hxy x, ← inner_conj_symm y (T x), hxy x, inner_conj_symm, hyy]; ring
private lemma inv_sq_vertical_l2 {a : ℝ} {s₀ : ℂ} (ha : a ≠ s₀.re) :
    Continuous (fun ω : ℝ ↦ (↑a + I * (ω : ℂ) - s₀)⁻¹) ∧
      Integrable (fun ω : ℝ ↦ ‖(↑a + I * (ω : ℂ) - s₀)⁻¹‖ ^ 2) volume ∧
      ∫ ω : ℝ, ‖(↑a + I * (ω : ℂ) - s₀)⁻¹‖ ^ 2 = Real.pi / |a - s₀.re| := by
  have heq : (fun ω : ℝ ↦ ‖(↑a + I * (ω : ℂ) - s₀)⁻¹‖ ^ 2) =
      fun ω : ℝ ↦ ((a - s₀.re) ^ 2)⁻¹ * (1 + ((ω - s₀.im) / (a - s₀.re)) ^ 2)⁻¹ := by
    ext ω; have hn : ‖(↑a + I * (ω : ℂ) - s₀)‖ ^ 2 = (a - s₀.re) ^ 2 + (ω - s₀.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [norm_inv, inv_pow, hn]; field_simp [pow_ne_zero 2 (sub_ne_zero.mpr ha)]
  refine ⟨((continuous_const.add (continuous_const.mul continuous_ofReal)).sub
      continuous_const).inv₀ fun _ h0 ↦ ha (by simpa [sub_eq_zero] using congrArg Complex.re h0),
    by rw [heq]; exact ((integrable_inv_one_add_sq.comp_div
      (sub_ne_zero.mpr ha)).comp_sub_right s₀.im).const_mul _, ?_⟩
  set δ : ℝ := a - s₀.re
  rw [heq, integral_const_mul, integral_sub_right_eq_self (fun t : ℝ ↦ (1 + (t / δ) ^ 2)⁻¹) s₀.im,
    Measure.integral_comp_div (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) δ, smul_eq_mul,
    integral_univ_inv_one_add_sq, ← sq_abs δ]; field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr ha)]
private lemma integrable_mul_of_sq_integrable_c {f g : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) volume)
    (hg2 : Integrable (fun x ↦ ‖g x‖ ^ 2) volume) : Integrable (fun x ↦ f x * g x) volume :=
  ((hf2.add hg2).div_const 2).mono' (hf.mul hg) (ae_of_all _ fun x ↦ by
    rw [norm_mul]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)])
private lemma norm_integral_mul_le_sqrt_c {f g : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) volume)
    (hg2 : Integrable (fun x ↦ ‖g x‖ ^ 2) volume) :
    ‖∫ x, f x * g x‖ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  have hfm := (memLp_two_iff_integrable_sq_norm hf.norm).mpr (by simpa [sq_abs] using hf2)
  have hgm := (memLp_two_iff_integrable_sq_norm hg.norm).mpr (by simpa [sq_abs] using hg2)
  have hinner : ∫ x, ‖f x‖ * ‖g x‖ = ⟪hfm.toLp fun x ↦ ‖f x‖, hgm.toLp fun x ↦ ‖g x‖⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hfm.coeFn_toLp, hgm.coeFn_toLp] with x h1 h2
    simp [h1, h2, RCLike.inner_apply, mul_comm]
  have hns : ∀ {u : ℝ → ℝ} (hu : MemLp u 2 volume), ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 := fun hu ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; simp [hx, sq])
  refine (norm_integral_le_integral_norm _).trans ?_; simp_rw [norm_mul]
  refine (le_of_eq_of_le hinner (real_inner_le_norm _ _)).trans_eq ?_
  rw [← Real.sqrt_sq (norm_nonneg (hfm.toLp _)), ← Real.sqrt_sq (norm_nonneg (hgm.toLp _)),
    hns hfm, hns hgm]
end Helpers

/-! ### Hilbert-Space Carrier `Complex.HalfPlaneHardySpace` -/

section Carrier
private def paleyWienerToLp (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Lp ℂ 2 imagAxisMeasure :=
  (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).toLp
    (halfPlaneLaplaceExt (σ : ℝ → ℂ))
private lemma inner_paleyWienerToLp (σ μ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⟪paleyWienerToLp μ, paleyWienerToLp σ⟫_ℂ = ⟪μ, σ⟫_ℂ := by
  have hσ := Lp.memLp σ; have hμ := Lp.memLp μ
  rw [paleyWienerToLp, paleyWienerToLp, inner_toLp_eq_integral
      (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt hμ))
      (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt hσ)),
    inner_Lp_eq_integral μ σ, integral_imagAxisMeasure_eq, Complex.real_smul,
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
    integral_halfPlaneLaplaceExt_mul_star_boundary hσ hμ]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
/-- The Paley–Wiener linear isometry `Lp ℂ 2 (volume.restrict (Ioi 0)) →ₗᵢ[ℂ] Lp ℂ 2
imagAxisMeasure`. -/
def paleyWienerSub : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℂ] Lp ℂ 2 imagAxisMeasure where
  toFun := paleyWienerToLp
  map_add' σ₁ σ₂ := norm_sub_sq_eq_zero_of_inner_eq paleyWienerToLp
    (fun x y ↦ inner_paleyWienerToLp y x)
    (fun z ↦ by rw [inner_add_right, inner_paleyWienerToLp, inner_paleyWienerToLp, inner_add_right])
    (by simp only [inner_add_left, inner_add_right, inner_paleyWienerToLp])
  map_smul' c σ := norm_sub_sq_eq_zero_of_inner_eq paleyWienerToLp
    (fun x y ↦ inner_paleyWienerToLp y x)
    (fun z ↦ by simp only [RingHom.id_apply, inner_smul_right, inner_paleyWienerToLp])
    (by simp only [RingHom.id_apply, inner_smul_left, inner_smul_right, inner_paleyWienerToLp])
  norm_map' σ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_; apply Complex.ofReal_injective
    change ((‖paleyWienerToLp σ‖ ^ 2 : ℝ) : ℂ) = ((‖σ‖ ^ 2 : ℝ) : ℂ)
    rw [ofReal_norm_sq_eq_inner, ofReal_norm_sq_eq_inner, inner_paleyWienerToLp]
theorem paleyWienerSub_apply_ae (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (paleyWienerSub σ : ℂ → ℂ) =ᵐ[imagAxisMeasure] halfPlaneLaplaceExt (σ : ℝ → ℂ) :=
  (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).coeFn_toLp
theorem inner_paleyWienerSub (σ μ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⟪paleyWienerSub σ, paleyWienerSub μ⟫_ℂ = ⟪σ, μ⟫_ℂ := inner_paleyWienerToLp μ σ
/-- The Hardy submodule of `Lp ℂ 2 imagAxisMeasure` defined as the range of `paleyWienerSub`. -/
def halfPlaneHardySubmodule : Submodule ℂ (Lp ℂ 2 imagAxisMeasure) :=
  LinearMap.range paleyWienerSub.toLinearMap
theorem halfPlaneHardySubmodule_def :
    halfPlaneHardySubmodule = LinearMap.range paleyWienerSub.toLinearMap := by rfl
/-- `halfPlaneHardySubmodule` is a closed subspace of `Lp ℂ 2 imagAxisMeasure`. -/
theorem isClosed_halfPlaneHardySubmodule :
    IsClosed (halfPlaneHardySubmodule : Set (Lp ℂ 2 imagAxisMeasure)) :=
  paleyWienerSub.isometry.isClosedEmbedding.isClosed_range
/-- The Hilbert-space carrier of `H²(ℂ_+)`, realized as `halfPlaneHardySubmodule`. -/
abbrev HalfPlaneHardySpace := ↥halfPlaneHardySubmodule
/-- `HalfPlaneHardySpace` is a complete complex Hilbert space. -/
instance : CompleteSpace HalfPlaneHardySpace := isClosed_halfPlaneHardySubmodule.completeSpace_coe
/-- Unitary Paley–Wiener equivalence `Lp ℂ 2 (volume.restrict (Ioi 0)) ≃ₗᵢ[ℂ]
HalfPlaneHardySpace`. -/
def paleyWienerEquiv : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] HalfPlaneHardySpace where
  __ := LinearEquiv.ofBijective
    (paleyWienerSub.toLinearMap.codRestrict halfPlaneHardySubmodule fun σ ↦ ⟨σ, rfl⟩)
    ⟨fun _ _ h ↦ paleyWienerSub.injective (congrArg Subtype.val h),
      fun ⟨_, σ, hσ⟩ ↦ ⟨σ, Subtype.ext hσ⟩⟩
  norm_map' σ := paleyWienerSub.norm_map σ
@[simp] theorem paleyWienerEquiv_apply (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ((paleyWienerEquiv σ : HalfPlaneHardySpace) : Lp ℂ 2 imagAxisMeasure) =
      paleyWienerSub σ := by rfl
@[simp] theorem paleyWienerEquiv_symm_apply (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (h : paleyWienerSub σ ∈ halfPlaneHardySubmodule) :
    paleyWienerEquiv.symm ⟨paleyWienerSub σ, h⟩ = σ :=
  paleyWienerEquiv.symm_apply_eq.mpr (Subtype.ext rfl)
@[simp] theorem paleyWienerSub_paleyWienerEquiv_symm (f : HalfPlaneHardySpace) :
    paleyWienerSub (paleyWienerEquiv.symm f) = (f : Lp ℂ 2 imagAxisMeasure) := by
  simpa only [← paleyWienerEquiv_apply] using
    congrArg Subtype.val (paleyWienerEquiv.apply_symm_apply f)
end Carrier

/-! ### Holomorphic Evaluation, Embeddings from `IsInHalfPlaneHardy`, and Reproducing Kernels -/

namespace HalfPlaneHardySpace
/-- Holomorphic evaluation of `f : HalfPlaneHardySpace` on `openRightHalfPlane` (`0` outside). -/
def halfPlaneFunction (f : HalfPlaneHardySpace) (w : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if w ∈ openRightHalfPlane then halfPlaneLaplace (paleyWienerEquiv.symm f : ℝ → ℂ) w else 0
theorem halfPlaneFunction_def (f : HalfPlaneHardySpace) (w : ℂ) :
    f.halfPlaneFunction w = let _ := Classical.propDecidable
      if w ∈ openRightHalfPlane then halfPlaneLaplace (paleyWienerEquiv.symm f : ℝ → ℂ) w
      else 0 := by rfl
@[grind =] theorem halfPlaneFunction_of_mem (f : HalfPlaneHardySpace) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    f.halfPlaneFunction w = halfPlaneLaplace (paleyWienerEquiv.symm f : ℝ → ℂ) w := by
  classical simp [halfPlaneFunction_def, hw]
@[simp] theorem halfPlaneFunction_of_notMem (f : HalfPlaneHardySpace) {w : ℂ}
    (hw : w ∉ openRightHalfPlane) : f.halfPlaneFunction w = 0 := by
  classical simp [halfPlaneFunction_def, hw]
@[simp] theorem halfPlaneFunction_paleyWienerEquiv (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (paleyWienerEquiv σ).halfPlaneFunction w = halfPlaneLaplace (σ : ℝ → ℂ) w := by
  rw [halfPlaneFunction_of_mem _ hw]; simp
@[simp] theorem halfPlaneFunction_zero (w : ℂ) :
    (0 : HalfPlaneHardySpace).halfPlaneFunction w = 0 := by
  by_cases hw : w ∈ openRightHalfPlane
  · rw [halfPlaneFunction_of_mem _ hw, map_zero]
    exact (congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_zero _ _ _)) w).trans
      (halfPlaneLaplace_zero w)
  · simp [hw]
@[simp] theorem halfPlaneFunction_add (f g : HalfPlaneHardySpace) (w : ℂ) :
    (f + g).halfPlaneFunction w = f.halfPlaneFunction w + g.halfPlaneFunction w := by
  by_cases hw : w ∈ openRightHalfPlane
  · rw [halfPlaneFunction_of_mem _ hw, halfPlaneFunction_of_mem _ hw,
      halfPlaneFunction_of_mem _ hw, map_add,
      congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_add _ _)) w]
    exact halfPlaneLaplace_add (Lp.memLp _) (Lp.memLp _) hw
  · simp [hw]
@[simp] theorem halfPlaneFunction_smul (c : ℂ) (f : HalfPlaneHardySpace) (w : ℂ) :
    (c • f).halfPlaneFunction w = c * f.halfPlaneFunction w := by
  by_cases hw : w ∈ openRightHalfPlane
  · rw [halfPlaneFunction_of_mem _ hw, halfPlaneFunction_of_mem _ hw, map_smul,
      congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_smul c _)) w]
    exact halfPlaneLaplace_smul c _ w
  · simp [hw]
@[simp] theorem halfPlaneFunction_neg (f : HalfPlaneHardySpace) (w : ℂ) :
    (-f).halfPlaneFunction w = -f.halfPlaneFunction w := by
  simpa only [neg_one_smul, neg_one_mul] using halfPlaneFunction_smul (-1 : ℂ) f w
@[simp] theorem halfPlaneFunction_sub (f g : HalfPlaneHardySpace) (w : ℂ) :
    (f - g).halfPlaneFunction w = f.halfPlaneFunction w - g.halfPlaneFunction w := by
  simp only [sub_eq_add_neg, halfPlaneFunction_add, halfPlaneFunction_neg]
/-- Every `f.halfPlaneFunction` is holomorphic on `openRightHalfPlane`. -/
theorem differentiableOn_halfPlaneFunction (f : HalfPlaneHardySpace) :
    DifferentiableOn ℂ f.halfPlaneFunction openRightHalfPlane :=
  (differentiableOn_halfPlaneLaplace (Lp.memLp (paleyWienerEquiv.symm f))).congr
    fun _ hw ↦ halfPlaneFunction_of_mem f hw
theorem analyticOnNhd_halfPlaneFunction (f : HalfPlaneHardySpace) :
    AnalyticOnNhd ℂ f.halfPlaneFunction openRightHalfPlane :=
  f.differentiableOn_halfPlaneFunction.analyticOnNhd isOpen_openRightHalfPlane
theorem isInHalfPlaneHardy_halfPlaneLaplaceExt_symm (f : HalfPlaneHardySpace) :
    IsInHalfPlaneHardy (halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ)) :=
  isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp _)
theorem halfPlaneHardyNormSq_halfPlaneLaplaceExt_symm (f : HalfPlaneHardySpace) :
    halfPlaneHardyNormSq (halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ)) = ‖f‖ ^ 2 := by
  rw [halfPlaneHardyNormSq_halfPlaneLaplaceExt (Lp.memLp _),
    integral_norm_sq_eq_norm_toLp_sq (Lp.memLp _), Lp.toLp_coeFn, LinearIsometryEquiv.norm_map]
/-- Normalized vertical `L²` slices of `f.halfPlaneFunction` converge to `‖f‖ ^ 2` as `x → 0⁺`. -/
theorem tendsto_integral_norm_halfPlaneFunction_sq (f : HalfPlaneHardySpace) :
    Tendsto (fun x : ℝ ↦
        (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖f.halfPlaneFunction ((x : ℂ) + I * (y : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖f‖ ^ 2)) := by
  have ht := tendsto_integral_norm_halfPlaneLaplace_sq (Lp.memLp (paleyWienerEquiv.symm f))
  rw [integral_norm_sq_eq_norm_toLp_sq (Lp.memLp _), Lp.toLp_coeFn,
    LinearIsometryEquiv.norm_map] at ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; symm
  rw [halfPlaneFunction_of_mem f (by simpa [mem_openRightHalfPlane_iff] using hx)]
/-- Vectors in `HalfPlaneHardySpace` are equal if their `halfPlaneFunction`s agree on `ℂ_+`. -/
theorem ext_halfPlaneFunction {f g : HalfPlaneHardySpace}
    (h : ∀ w ∈ openRightHalfPlane, f.halfPlaneFunction w = g.halfPlaneFunction w) : f = g := by
  apply paleyWienerEquiv.symm.injective; apply Lp.ext
  exact ae_eq_Ioi_of_halfPlaneLaplace_eq (Lp.memLp _) (Lp.memLp _) fun w hw ↦ by
    simpa [halfPlaneFunction_of_mem _ hw] using h w hw
/-- Pointwise evaluation bound `‖f.halfPlaneFunction w‖ ≤ ‖f‖ / √(2 * w.re)` on `ℂ_+`. -/
theorem norm_halfPlaneFunction_le (f : HalfPlaneHardySpace) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) : ‖f.halfPlaneFunction w‖ ≤ ‖f‖ / Real.sqrt (2 * w.re) := by
  have hw0 : 0 < 2 * w.re := by linarith [mem_openRightHalfPlane_iff.mp hw]
  rw [halfPlaneFunction_of_mem f hw]; refine (norm_halfPlaneLaplace_le (Lp.memLp _) hw).trans_eq ?_
  rw [integral_norm_sq_eq_norm_toLp_sq (Lp.memLp _), Lp.toLp_coeFn,
    LinearIsometryEquiv.norm_map, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _),
    Real.rpow_neg hw0.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div]
private lemma toLp_eq_paleyWienerSub_of_isInHalfPlaneHardy {F : ℂ → ℂ}
    (hF : IsInHalfPlaneHardy F) :
    ∃ σ : ℝ → ℂ, ∃ hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))),
      (memLp_of_isInHalfPlaneHardy hF).toLp F = paleyWienerSub (hσ.toLp σ) ∧
      (∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace σ z) := by
  obtain ⟨σ, hσ, hrep, _, hbdry, _⟩ := paleyWiener_converse hF
  have hF_mem := memLp_of_isInHalfPlaneHardy hF
  have hF_lap := memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt hσ)
  have hzero : ‖hF_mem.toLp F - hF_lap.toLp (halfPlaneLaplaceExt σ)‖ ^ 2 = 0 := by
    rw [← integral_norm_sq_Lp]
    have hae : (fun s : ℂ ↦ ‖(hF_mem.toLp F - hF_lap.toLp (halfPlaneLaplaceExt σ)) s‖ ^ 2) =ᵐ[
          imagAxisMeasure] fun s : ℂ ↦ ‖F s - halfPlaneLaplaceExt σ s‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (hF_mem.toLp F) (hF_lap.toLp (halfPlaneLaplaceExt σ)),
        hF_mem.coeFn_toLp, hF_lap.coeFn_toLp] with s h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
    rw [integral_congr_ae hae, integral_imagAxisMeasure_eq, smul_eq_mul,
      integral_eq_zero_of_ae (hbdry.mono fun y hy ↦ by simp [hy]), mul_zero]
  have hpair : ∀ {a b : ℝ → ℂ} (ha : MemLp a 2 (volume.restrict (Ioi (0 : ℝ))))
      (hb : MemLp b 2 (volume.restrict (Ioi (0 : ℝ))))
      (hFa : MemLp (halfPlaneLaplaceExt a) 2 imagAxisMeasure)
      (hFb : MemLp (halfPlaneLaplaceExt b) 2 imagAxisMeasure),
      ⟪hFa.toLp (halfPlaneLaplaceExt a), hFb.toLp (halfPlaneLaplaceExt b)⟫_ℂ =
        ∫ t in Ioi (0 : ℝ), b t * star (a t) := fun ha hb hFa hFb ↦ by
    rw [inner_toLp_eq_integral hFa hFb, integral_imagAxisMeasure_eq, Complex.real_smul,
      integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)]
    exact integral_halfPlaneLaplaceExt_mul_star_boundary hb ha
  have hlap_eq : hF_lap.toLp (halfPlaneLaplaceExt σ) = paleyWienerSub (hσ.toLp σ) := by
    set F₂ := memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt
      (Lp.memLp (hσ.toLp σ)))
    change hF_lap.toLp (halfPlaneLaplaceExt σ) = F₂.toLp (halfPlaneLaplaceExt (hσ.toLp σ : ℝ → ℂ))
    have hae := hσ.coeFn_toLp
    have hc : ∀ {u v : ℝ → ℂ}, u =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ →
        v =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ →
        ∫ t in Ioi (0 : ℝ), u t * star (v t) = ∫ t in Ioi (0 : ℝ), σ t * star (σ t) :=
      fun hu hv ↦ integral_congr_ae ((hu.and hv).mono fun t ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
    apply sub_eq_zero.mp; rw [← norm_eq_zero, ← sq_eq_zero_iff]; apply Complex.ofReal_injective
    rw [ofReal_norm_sq_eq_inner, Complex.ofReal_zero, inner_sub_left, inner_sub_right,
      inner_sub_right, hpair hσ hσ hF_lap hF_lap, hpair hσ (Lp.memLp _) hF_lap F₂,
      hpair (Lp.memLp _) hσ F₂ hF_lap, hpair (Lp.memLp _) (Lp.memLp _) F₂ F₂,
      hc hae .rfl, hc .rfl hae, hc hae hae]; ring
  exact ⟨σ, hσ, (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).trans hlap_eq, hrep⟩
/-- Embeds any `F : ℂ → ℂ` satisfying `IsInHalfPlaneHardy F` into `HalfPlaneHardySpace`. -/
def ofIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) : HalfPlaneHardySpace :=
  let hmem := toLp_eq_paleyWienerSub_of_isInHalfPlaneHardy hF
  ⟨(memLp_of_isInHalfPlaneHardy hF).toLp F,
    let ⟨σ, hσ, heq, _⟩ := hmem; ⟨hσ.toLp σ, heq.symm⟩⟩
theorem coe_ofIsInHalfPlaneHardy_ae {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ((ofIsInHalfPlaneHardy hF : HalfPlaneHardySpace) : ℂ → ℂ) =ᵐ[imagAxisMeasure] F :=
  (memLp_of_isInHalfPlaneHardy hF).coeFn_toLp
@[simp] theorem halfPlaneFunction_ofIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F)
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (ofIsInHalfPlaneHardy hF).halfPlaneFunction w = F w := by
  obtain ⟨σ, hσ, heq, hrep⟩ := toLp_eq_paleyWienerSub_of_isInHalfPlaneHardy hF
  have hsymm : paleyWienerEquiv.symm (ofIsInHalfPlaneHardy hF) = hσ.toLp σ := by
    apply paleyWienerEquiv.injective; ext1
    rw [paleyWienerEquiv_apply, paleyWienerSub_paleyWienerEquiv_symm]; exact heq
  rw [halfPlaneFunction_of_mem _ hw, hsymm,
    congrFun (halfPlaneLaplace_congr_ae hσ.coeFn_toLp) w, hrep w hw]
/-- Squared norm identity `‖ofIsInHalfPlaneHardy hF‖ ^ 2 = halfPlaneHardyNormSq F`. -/
theorem norm_sq_ofIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ‖ofIsInHalfPlaneHardy hF‖ ^ 2 = halfPlaneHardyNormSq F := by
  rw [← Submodule.norm_coe, halfPlaneHardyNormSq_def, ← integral_norm_sq_Lp]
  exact integral_congr_ae ((coe_ofIsInHalfPlaneHardy_ae hF).mono fun s hs ↦ by dsimp only; rw [hs])
/-- The Cauchy reproducing kernel `K_u(s) = (s + star u)⁻¹` at `u : openRightHalfPlane`. -/
def reproducingKernel (u : openRightHalfPlane) : HalfPlaneHardySpace :=
  ofIsInHalfPlaneHardy (show IsInHalfPlaneHardy (fun s : ℂ ↦ (s + star (u : ℂ))⁻¹) from
    (isInHalfPlaneHardy_inv_sub (lam := -star (u : ℂ))
      (neg_star_mem_openRightHalfPlane_iff.mp (by simp))).congr
      (fun s _ ↦ by dsimp only; rw [sub_neg_eq_add]))
@[simp] theorem halfPlaneFunction_reproducingKernel (u : openRightHalfPlane) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    (reproducingKernel u).halfPlaneFunction w = (w + star (u : ℂ))⁻¹ := by
  rw [reproducingKernel, halfPlaneFunction_ofIsInHalfPlaneHardy _ hw]
/-- Reproducing identity `⟪reproducingKernel u, f⟫_ℂ = f.halfPlaneFunction u`. -/
@[simp↓] theorem inner_reproducingKernel (u : openRightHalfPlane) (f : HalfPlaneHardySpace) :
    ⟪reproducingKernel u, f⟫_ℂ = f.halfPlaneFunction u := by
  have hKu_ae : ((reproducingKernel u : HalfPlaneHardySpace) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ (s + star (u : ℂ))⁻¹ := by
    rw [reproducingKernel]; exact coe_ofIsInHalfPlaneHardy_ae _
  have hf_ae : (f : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ) := by
    rw [← paleyWienerSub_paleyWienerEquiv_symm f]; exact paleyWienerSub_apply_ae _
  change ⟪(reproducingKernel u : Lp ℂ 2 imagAxisMeasure), (f : Lp ℂ 2 imagAxisMeasure)⟫_ℂ = _
  rw [inner_Lp_eq_integral]
  have hae : (fun s : ℂ ↦ star ((reproducingKernel u : Lp ℂ 2 imagAxisMeasure) s) *
        (f : Lp ℂ 2 imagAxisMeasure) s) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ (star (s - (-star (u : ℂ))))⁻¹ •
        halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ) s := by
    filter_upwards [hKu_ae, hf_ae] with s h1 h2; rw [h1, h2, sub_neg_eq_add, star_inv₀, smul_eq_mul]
  rw [integral_congr_ae hae, integral_inv_star_sub_smul_imagAxisMeasure
      (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp _))
      (neg_star_mem_openRightHalfPlane_iff.mp (by simp)),
    star_neg, neg_neg, star_star, halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ u.2,
    halfPlaneFunction_of_mem f u.2]
/-- Squared norm `‖reproducingKernel u‖ ^ 2 = (2 * u.re)⁻¹` of `reproducingKernel u`. -/
theorem norm_reproducingKernel_sq (u : openRightHalfPlane) :
    ‖reproducingKernel u‖ ^ 2 = (2 * (u : ℂ).re)⁻¹ := by
  have hre : ((u : ℂ) + star (u : ℂ)) = ((2 * (u : ℂ).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  apply Complex.ofReal_injective; rw [ofReal_norm_sq_eq_inner, inner_reproducingKernel,
    halfPlaneFunction_reproducingKernel u u.2, hre, ← Complex.ofReal_inv]
/-- Norm `‖reproducingKernel u‖ = (√(2 * u.re))⁻¹` of `reproducingKernel u`. -/
theorem norm_reproducingKernel (u : openRightHalfPlane) :
    ‖reproducingKernel u‖ = (Real.sqrt (2 * (u : ℂ).re))⁻¹ := by
  rw [← Real.sqrt_inv, ← norm_reproducingKernel_sq u, Real.sqrt_sq (norm_nonneg _)]
@[simp] theorem reproducingKernel_ne_zero (u : openRightHalfPlane) : reproducingKernel u ≠ 0 := by
  rw [← norm_pos_iff, norm_reproducingKernel u]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [mem_openRightHalfPlane_iff.mp u.2]))
/-- Uniqueness characterization of `reproducingKernel u` by its reproducing property. -/
theorem eq_reproducingKernel_iff (u : openRightHalfPlane) (k : HalfPlaneHardySpace) :
    k = reproducingKernel u ↔ ∀ f : HalfPlaneHardySpace, ⟪k, f⟫_ℂ = f.halfPlaneFunction u :=
  ⟨fun h f ↦ h ▸ inner_reproducingKernel u f,
    fun h ↦ ext_inner_right ℂ fun f ↦ (h f).trans (inner_reproducingKernel u f).symm⟩
end HalfPlaneHardySpace

/-! ### Vertical-`L²`-Supremum Characterization `ofHolomorphicBound` -/

section HolomorphicBound

private lemma exists_norm_le_shift_of_holomorphic_bound {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane) {M : ℝ}
    (hM : ∀ x : ℝ, 0 < x → Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M)
    {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ε ≤ s.re → ‖F s‖ ≤ B := by
  let f₀ : ℝ → ℂ := fun t ↦ F (((ε / 2 : ℝ) : ℂ) + (t : ℂ) * I)
  have hmem : ∀ (η t : ℝ), 0 ≤ η → ((ε / 2 + η : ℝ) : ℂ) + (t : ℂ) * I ∈ openRightHalfPlane :=
    fun η t hη ↦ by rw [mem_openRightHalfPlane_iff]; simp; linarith
  have hcont_f₀ : Continuous f₀ :=
    hdiff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simpa using hmem 0 t le_rfl
  have hRHPH : IsRightHalfPlaneHardy F f₀ (ε / 2) := by
    rw [isRightHalfPlaneHardy_iff]
    refine ⟨(hdiff.analyticOnNhd isOpen_openRightHalfPlane).mono fun s hs ↦ by
        simp only [mem_ofPred_eq] at hs; rw [mem_openRightHalfPlane_iff]; linarith,
      hcont_f₀.aestronglyMeasurable, fun a b hab ↦ ?_, max M 0, le_max_right _ _,
      fun a ↦ ⟨(hcont_f₀.norm.pow 2).continuousOn.integrableOn_Icc, ?_⟩, fun η hη a ↦ ?_⟩
    · obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hdiff.continuousOn.comp (by fun_prop) fun p (hp : p ∈ Icc 0 1 ×ˢ Icc a b) ↦
          hmem p.1 p.2 hp.1.1)
      have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc a b))
        (F := fun η t ↦ ‖F (((ε / 2 + η : ℝ) : ℂ) + (t : ℂ) * I) - f₀ t‖ ^ 2)
        (f := fun _ : ℝ ↦ (0 : ℝ)) (l := 𝓝[>] (0 : ℝ)) (bound := fun _ ↦ (2 * K) ^ 2)
        (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun η hη ↦
          (((hdiff.continuousOn.comp_continuous (by fun_prop) fun t ↦
            hmem η t hη.1.le).sub hcont_f₀).norm.pow 2).aestronglyMeasurable.restrict)
        (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun η hη ↦
          ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
            have h1 := hK (η, t) ⟨⟨hη.1.le, hη.2.le⟩, Ioc_subset_Icc_self ht⟩
            have h2 := hK (0, t) ⟨⟨le_rfl, zero_le_one⟩, Ioc_subset_Icc_self ht⟩
            dsimp only [Function.comp_apply] at h1 h2; rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hsub : ‖F (((ε / 2 + η : ℝ) : ℂ) + (t : ℂ) * I) - f₀ t‖ ≤ 2 * K := by
              simpa only [f₀, add_zero, two_mul] using (norm_sub_le _ _).trans (add_le_add h1 h2)
            exact pow_le_pow_left₀ (norm_nonneg _) hsub 2)
        (integrableOn_const (by simp)) (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by
          have hc1 : ContinuousOn (fun η : ℝ ↦
              ‖F (((ε / 2 + η : ℝ) : ℂ) + (t : ℂ) * I) - f₀ t‖ ^ 2) (Ici 0) :=
            ((hdiff.continuousOn.comp (by fun_prop) fun η hη ↦ hmem η t hη).sub
              continuousOn_const).norm.pow 2
          simpa [f₀] using (hc1 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
            (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      simp_rw [intervalIntegral.integral_of_le hab]; simpa using ht
    · rw [intervalIntegral.integral_of_le (by linarith), show (fun t : ℝ ↦ ‖f₀ t‖ ^ 2) =
          fun t : ℝ ↦ ‖F (((ε / 2 : ℝ) : ℂ) + I * (t : ℂ))‖ ^ 2 from
        funext fun t ↦ by simp [f₀, mul_comm (t : ℂ) I]]
      exact (setIntegral_le_integral (hM (ε / 2) (half_pos hε)).1
        (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
        ((hM (ε / 2) (half_pos hε)).2.trans (le_max_left _ _))
    · rw [intervalIntegral.integral_of_le (by linarith),
        show (fun t : ℝ ↦ ‖F (((ε / 2 + η : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) =
          fun t : ℝ ↦ ‖F (((ε / 2 + η : ℝ) : ℂ) + I * (t : ℂ))‖ ^ 2 from
        funext fun t ↦ by simp [mul_comm (t : ℂ) I]]
      exact (setIntegral_le_integral (hM (ε / 2 + η) (by linarith)).1
        (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
        ((hM (ε / 2 + η) (by linarith)).2.trans (le_max_left _ _))
  obtain ⟨B, hB0, hB⟩ := hRHPH.exists_norm_le_on_re_ge (half_pos hε)
  exact ⟨B, hB0, fun s hs ↦ hB s (by linarith)⟩

private lemma cauchy_vertical_zero_of_bounded {H : ℂ → ℂ}
    (hH_diff : ∀ z ∈ closedRightHalfPlane, DifferentiableAt ℂ H z)
    {B : ℝ} (hH_bdd : ∀ s ∈ closedRightHalfPlane, ‖H s‖ ≤ B)
    {M : ℝ} (hH_l2 : ∀ x : ℝ, 0 ≤ x →
      Integrable (fun y : ℝ ↦ ‖H ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖H ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M)
    {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane) :
    ∫ y : ℝ, (I * (y : ℂ) - s₀)⁻¹ * H (I * (y : ℂ)) = -(2 * Real.pi : ℂ) * H s₀ := by
  have hs0 : 0 < s₀.re := mem_openRightHalfPlane_iff.mp hs₀
  have hB0 : 0 ≤ B := (norm_nonneg (H 0)).trans (hH_bdd 0 (by simp))
  have hcont_v : ∀ x : ℝ, 0 ≤ x → Continuous (fun y : ℝ ↦ H ((x : ℂ) + I * (y : ℂ))) :=
    fun x hx ↦ continuous_iff_continuousAt.mpr fun y ↦ (hH_diff _ (by simp [hx])).continuousAt.comp
      (continuous_const.add (continuous_const.mul continuous_ofReal)).continuousAt
  have hint_v : ∀ {x : ℝ}, 0 ≤ x → x ≠ s₀.re →
      Integrable (fun y : ℝ ↦ (↑x + I * (y : ℂ) - s₀)⁻¹ * H (↑x + I * (y : ℂ))) volume :=
    fun {x} hx hxne ↦ let ⟨hcK, hiK, _⟩ := inv_sq_vertical_l2 hxne
      integrable_mul_of_sq_integrable_c hcK.aestronglyMeasurable
        (hcont_v x hx).aestronglyMeasurable hiK (hH_l2 x hx).1
  have hstrip : ∀ R : ℝ, s₀.re < R →
      I * (∫ y : ℝ, (↑R + I * (y : ℂ) - s₀)⁻¹ * H (↑R + I * (y : ℂ))) -
        I * (∫ y : ℝ, (I * (y : ℂ) - s₀)⁻¹ * H (I * (y : ℂ))) =
        (2 * (Real.pi : ℂ) * I) * H s₀ := fun R hR ↦ by
    have hR0 : 0 ≤ R := (hs0.trans hR).le
    have hhoriz : ∀ σ : ℝ, |s₀.im| < |σ| →
        ‖∫ x : ℝ in (0 : ℝ)..R, (↑x + ↑σ * I - s₀)⁻¹ * H (↑x + ↑σ * I)‖ ≤
          R * ((|σ| - |s₀.im|)⁻¹ * B) := fun σ hσ ↦ by
      have hden : 0 < |σ| - |s₀.im| := sub_pos.mpr hσ
      have hσ_ne : σ ≠ s₀.im := fun h ↦ by subst h; exact hσ.ne rfl
      have hcont_h : ContinuousOn (fun x : ℝ ↦ (↑x + ↑σ * I - s₀)⁻¹ * H (↑x + ↑σ * I))
          (Icc 0 R) :=
        (((continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun _ h0 ↦ hσ_ne
          (by simpa [sub_eq_zero] using congrArg Complex.im h0)).continuousOn.mul fun x hx ↦
          ((hH_diff _ (by simp [hx.1])).continuousAt.comp
            (continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
      calc ‖∫ x : ℝ in (0 : ℝ)..R, (↑x + ↑σ * I - s₀)⁻¹ * H (↑x + ↑σ * I)‖
          ≤ ∫ x : ℝ in (0 : ℝ)..R, ‖(↑x + ↑σ * I - s₀)⁻¹ * H (↑x + ↑σ * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hR0
        _ ≤ ∫ _ in (0 : ℝ)..R, (|σ| - |s₀.im|)⁻¹ * B :=
            intervalIntegral.integral_mono_on hR0
              (uIcc_of_le hR0 ▸ hcont_h.norm).intervalIntegrable intervalIntegrable_const
              fun x hx ↦ by
                have him : |σ| - |s₀.im| ≤ |(↑x + ↑σ * I - s₀).im| := by
                  simpa using abs_sub_abs_le_abs_sub σ s₀.im
                have hinv : ‖(↑x + ↑σ * I - s₀)⁻¹‖ ≤ (|σ| - |s₀.im|)⁻¹ := by
                  rw [norm_inv]; exact inv_anti₀ hden (him.trans (Complex.abs_im_le_norm _))
                rw [norm_mul]
                exact mul_le_mul hinv (hH_bdd _ (by simp [hx.1])) (norm_nonneg _) (by positivity)
        _ = R * ((|σ| - |s₀.im|)⁻¹ * B) := by simp [intervalIntegral.integral_const]; ring
    have hlim_h : Tendsto (fun S : ℝ ↦ R * ((|S| - |s₀.im|)⁻¹ * B)) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp ((tendsto_abs_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := -|s₀.im|))).congr
          fun S ↦ (sub_eq_add_neg |S| |s₀.im|).symm)).mul_const B).const_mul R
    have hR_lim : Tendsto (fun S : ℝ ↦ I • ∫ y : ℝ in -S..S, (↑R + ↑y * I - s₀)⁻¹ * H (↑R + ↑y * I))
        atTop (𝓝 (I • ∫ y : ℝ, (↑R + I * (y : ℂ) - s₀)⁻¹ * H (↑R + I * (y : ℂ)))) := by
      have hi : Integrable (fun y : ℝ ↦ (↑R + ↑y * I - s₀)⁻¹ * H (↑R + ↑y * I)) volume := by
        simpa only [mul_comm _ I] using hint_v hR0 hR.ne'
      simpa only [mul_comm _ I, id_eq] using
        (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).const_smul I
    have h0_lim : Tendsto (fun S : ℝ ↦ I • ∫ y : ℝ in -S..S,
          (↑(0 : ℝ) + ↑y * I - s₀)⁻¹ * H (↑(0 : ℝ) + ↑y * I))
        atTop (𝓝 (I • ∫ y : ℝ, (I * (y : ℂ) - s₀)⁻¹ * H (I * (y : ℂ)))) := by
      have hi : Integrable (fun y : ℝ ↦ (↑(0 : ℝ) + ↑y * I - s₀)⁻¹ * H (↑(0 : ℝ) + ↑y * I))
          volume := by
        simpa only [ofReal_zero, zero_add, mul_comm _ I] using hint_v le_rfl hs0.ne
      simpa only [ofReal_zero, zero_add, mul_comm _ I, id_eq] using
        (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).const_smul I
    have htot := (((squeeze_zero_norm' (eventually_gt_atTop |s₀.im| |>.mono fun S hS ↦
          hhoriz (-S) (by simpa [abs_neg, abs_of_pos ((abs_nonneg _).trans_lt hS)] using hS))
          (by simpa [abs_neg] using hlim_h)).sub
        (squeeze_zero_norm' (eventually_gt_atTop |s₀.im| |>.mono fun S hS ↦
          hhoriz S (by simpa [abs_of_pos ((abs_nonneg _).trans_lt hS)] using hS)) hlim_h)).add
      hR_lim).sub h0_lim
    have hrect : ∀ᶠ S : ℝ in atTop,
        ((∫ x : ℝ in (0 : ℝ)..R, (↑x + ↑(-S) * I - s₀)⁻¹ * H (↑x + ↑(-S) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, (↑x + ↑S * I - s₀)⁻¹ * H (↑x + ↑S * I)) +
          I • (∫ y : ℝ in -S..S, (↑R + ↑y * I - s₀)⁻¹ * H (↑R + ↑y * I)) -
          I • (∫ y : ℝ in -S..S, (↑(0 : ℝ) + ↑y * I - s₀)⁻¹ * H (↑(0 : ℝ) + ↑y * I))) =
        (2 * (Real.pi : ℂ) * I) • H s₀ :=
      eventually_gt_atTop |s₀.im| |>.mono fun S hS ↦ integral_boundary_rect_sub_inv_smul hs0 hR
        (by linarith [neg_abs_le s₀.im]) (by linarith [le_abs_self s₀.im])
        fun z hz ↦ hH_diff z (by simp [hz.1.1])
    simpa only [sub_zero, zero_add, smul_eq_mul] using
      tendsto_nhds_unique (htot.congr' hrect) tendsto_const_nhds
  have hR_zero : Tendsto (fun R : ℝ ↦
      I * ∫ y : ℝ, (↑R + I * (y : ℂ) - s₀)⁻¹ * H (↑R + I * (y : ℂ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun R ↦ Real.sqrt (Real.pi / (R - s₀.re)) * Real.sqrt (max M 0)) ?_ ?_
    · filter_upwards [eventually_gt_atTop s₀.re] with R hR
      obtain ⟨hcK, hiK, hvK⟩ := inv_sq_vertical_l2 hR.ne'; rw [norm_mul, norm_I, one_mul]
      refine (norm_integral_mul_le_sqrt_c hcK.aestronglyMeasurable
        (hcont_v R (hs0.trans hR).le).aestronglyMeasurable hiK
        (hH_l2 R (hs0.trans hR).le).1).trans ?_
      rw [hvK, abs_of_pos (sub_pos.mpr hR)]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt ((hH_l2 R (hs0.trans hR).le).2.trans (le_max_left _ _)))
        (Real.sqrt_nonneg _)
    · simpa using ((tendsto_const_nhds.div_atTop
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := -s₀.re))).congr
          fun R ↦ (sub_eq_add_neg R s₀.re).symm)).sqrt).mul_const (Real.sqrt (max M 0))
  have hlt := (eventually_gt_atTop s₀.re).mono fun R hR ↦ eq_add_of_sub_eq' (hstrip R hR)
  have hI : I * ∫ y : ℝ, (I * (y : ℂ) - s₀)⁻¹ * H (I * (y : ℂ)) =
      -((2 * (Real.pi : ℂ) * I) * H s₀) :=
    eq_neg_of_add_eq_zero_left (tendsto_nhds_unique tendsto_const_nhds (hR_zero.congr' hlt))
  have hmul := congrArg (fun z : ℂ ↦ (-I) * z) hI
  rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, mul_neg, ← mul_assoc, neg_mul,
    show I * (2 * (Real.pi : ℂ) * I) = -(2 * (Real.pi : ℂ)) by ring_nf; simp [I_sq],
    neg_neg] at hmul
  ring_nf at hmul ⊢; exact hmul

private lemma fourier_exp_Ioi (z : ℂ) (hz : 0 < z.re) (ξ : ℝ) :
    𝓕 (Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ exp (-z * (t : ℂ)))) ξ =
      (z + 2 * (Real.pi : ℂ) * I * (ξ : ℂ))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (∫ t : ℝ, exp (↑(-2 * Real.pi * t * ξ) * I) •
        Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ exp (-z * (t : ℂ))) t) =
      ∫ t in Ioi (0 : ℝ), exp (-(z + 2 * (Real.pi : ℂ) * I * (ξ : ℂ)) * (t : ℂ)) by
    rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [ht],
    integral_exp_mul_complex_Ioi (a := -(z + 2 * (Real.pi : ℂ) * I * (ξ : ℂ))) (by simp [hz]) 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_div, div_neg, neg_neg, one_div]

private lemma fourier_exp_Iio {w : ℝ} (hw : 0 < w) (ξ : ℝ) :
    𝓕 (Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ exp ((w : ℂ) * (t : ℂ)))) ξ =
      ((w : ℂ) - 2 * (Real.pi : ℂ) * I * (ξ : ℂ))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (∫ t : ℝ, exp (↑(-2 * Real.pi * t * ξ) * I) •
        Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ exp ((w : ℂ) * (t : ℂ))) t) =
      ∫ t in Iio (0 : ℝ), exp (((w : ℂ) - 2 * (Real.pi : ℂ) * I * (ξ : ℂ)) * (t : ℂ)) by
    rw [← integral_indicator measurableSet_Iio]; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; by_cases ht : t ∈ Iio (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [ht], ← integral_Iic_eq_integral_Iio,
    integral_exp_mul_complex_Iic (a := (w : ℂ) - 2 * (Real.pi : ℂ) * I * (ξ : ℂ))
      (by simp [hw]) 0]
  simp [one_div]

private lemma memLp_indicator_exp_Ioi (z : ℂ) (hz : 0 < z.re) :
    MemLp (Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ exp (-z * (t : ℂ)))) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet,
    memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop)),
    show (fun t : ℝ ↦ ‖exp (-z * (t : ℂ))‖ ^ 2) = fun t : ℝ ↦ Real.exp ((-2 * z.re) * t) by
      ext t; rw [norm_exp, ← Real.exp_nat_mul]; simp; ring_nf]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

private lemma memLp_indicator_exp_Iio {w : ℝ} (hw : 0 < w) :
    MemLp (Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ exp ((w : ℂ) * (t : ℂ)))) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Iio.nullMeasurableSet,
    memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop)),
    show (fun t : ℝ ↦ ‖exp ((w : ℂ) * (t : ℂ))‖ ^ 2) = fun t : ℝ ↦ Real.exp ((2 * w) * t) by
      ext t; rw [norm_exp, ← Real.exp_nat_mul]; simp; ring_nf]
  change IntegrableOn (fun t : ℝ ↦ Real.exp ((2 * w) * t)) (Iio (0 : ℝ))
  rw [← integrableOn_Iic_iff_integrableOn_Iio]; exact integrableOn_exp_mul_Iic (by linarith) 0

private lemma exists_laplace_of_holomorphic_bounded {G : ℂ → ℂ}
    (hG_diff : ∀ z ∈ closedRightHalfPlane, DifferentiableAt ℂ G z)
    {B : ℝ} (hG_bdd : ∀ s ∈ closedRightHalfPlane, ‖G s‖ ≤ B)
    {M : ℝ} (hG_l2 : ∀ x : ℝ, 0 ≤ x →
      Integrable (fun y : ℝ ↦ ‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) :
    ∃ σ : ℝ → ℂ, MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ z ∈ openRightHalfPlane, G z = halfPlaneLaplace σ z) ∧
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖G (I * (y : ℂ))‖ ^ 2 := by
  have hc₀ : ∀ z ∈ openRightHalfPlane,
      (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, (z - I * (y : ℂ))⁻¹ * G (I * (y : ℂ)) = G z :=
    fun z hz ↦ by
      have hc := cauchy_vertical_zero_of_bounded hG_diff hG_bdd hG_l2 hz
      rw [show (fun y : ℝ ↦ (z - I * (y : ℂ))⁻¹ * G (I * (y : ℂ))) =
          fun y : ℝ ↦ -((I * (y : ℂ) - z)⁻¹ * G (I * (y : ℂ))) by
        ext y; rw [← neg_sub (I * (y : ℂ)) z, inv_neg, neg_mul], integral_neg, hc]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      field_simp [hpi]
  have hG0_int : Integrable (fun y : ℝ ↦ ‖G (I * (y : ℂ))‖ ^ 2) volume := by
    simpa [ofReal_zero, zero_add] using (hG_l2 0 le_rfl).1
  have hG0_cont : Continuous (fun y : ℝ ↦ G (I * (y : ℂ))) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hG_diff _ (by simp)).continuousAt.comp (continuous_const.mul continuous_ofReal).continuousAt
  have hw0 : ∀ w : ℝ, 0 < w →
      ∫ y : ℝ, ((w : ℂ) + I * (y : ℂ))⁻¹ * G (I * (y : ℂ)) = 0 := fun w hw ↦ by
    have hne : ∀ s ∈ closedRightHalfPlane, s + (w : ℂ) ≠ 0 := fun s hs h0 ↦ by
      have hre := congrArg Complex.re h0; simp only [add_re, ofReal_re, zero_re] at hre
      linarith [mem_closedRightHalfPlane_iff.mp hs]
    have hinv : ∀ s ∈ closedRightHalfPlane, ‖(s + (w : ℂ))⁻¹‖ ≤ w⁻¹ := fun s hs ↦ by
      rw [norm_inv]; exact inv_anti₀ hw ((show w ≤ (s + (w : ℂ)).re by
        simp only [add_re, ofReal_re]; linarith [mem_closedRightHalfPlane_iff.mp hs]).trans
        (Complex.re_le_norm _))
    let Hw : ℂ → ℂ := fun s ↦ (s + (w : ℂ))⁻¹ * G s
    have hHw_diff : ∀ s ∈ closedRightHalfPlane, DifferentiableAt ℂ Hw s := fun s hs ↦
      ((differentiableAt_id.add_const (w : ℂ)).inv (hne s hs)).mul (hG_diff s hs)
    have hHw_bdd : ∀ s ∈ closedRightHalfPlane, ‖Hw s‖ ≤ w⁻¹ * B := fun s hs ↦ by
      rw [norm_mul]; exact mul_le_mul (hinv s hs) (hG_bdd s hs) (norm_nonneg _) (by positivity)
    have hHw_l2 : ∀ x : ℝ, 0 ≤ x →
        Integrable (fun y : ℝ ↦ ‖Hw ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
        ∫ y : ℝ, ‖Hw ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ (w⁻¹) ^ 2 * M := fun x hx ↦ by
      have hdom := (hG_l2 x hx).1.const_mul ((w⁻¹) ^ 2)
      have hcont : Continuous (fun y : ℝ ↦ Hw ((x : ℂ) + I * (y : ℂ))) :=
        continuous_iff_continuousAt.mpr fun y ↦ (hHw_diff _ (by simp [hx])).continuousAt.comp
          (continuous_const.add (continuous_const.mul continuous_ofReal)).continuousAt
      have hpt : ∀ y : ℝ, ‖Hw ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
          (w⁻¹) ^ 2 * ‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2 := fun y ↦ by
        rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hinv _ (by simp [hx])) 2) (sq_nonneg _)
      have hint := hdom.mono' (hcont.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun y ↦ by
        change ‖‖Hw ((x : ℂ) + I * (y : ℂ))‖ ^ 2‖ ≤ _; rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt y)
      exact ⟨hint, (integral_mono hint hdom hpt).trans ((integral_const_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hG_l2 x hx).2 (sq_nonneg _)))⟩
    have hcHw := cauchy_vertical_zero_of_bounded hHw_diff hHw_bdd hHw_l2
      (s₀ := (w : ℂ)) (by simpa [mem_openRightHalfPlane_iff] using hw)
    have hcG := cauchy_vertical_zero_of_bounded hG_diff hG_bdd hG_l2
      (s₀ := (w : ℂ)) (by simpa [mem_openRightHalfPlane_iff] using hw)
    obtain ⟨hcKm, hiKm, _⟩ := inv_sq_vertical_l2 (a := 0) (s₀ := (w : ℂ)) (by simp [hw.ne])
    have hHw0_cont : Continuous (fun y : ℝ ↦ Hw (I * (y : ℂ))) :=
      continuous_iff_continuousAt.mpr fun y ↦ (hHw_diff _ (by simp)).continuousAt.comp
        (continuous_const.mul continuous_ofReal).continuousAt
    have hHw0_int : Integrable (fun y : ℝ ↦ ‖Hw (I * (y : ℂ))‖ ^ 2) volume := by
      simpa [ofReal_zero, zero_add] using (hHw_l2 0 le_rfl).1
    have hint1 : Integrable (fun y : ℝ ↦ ((w : ℂ) - I * (y : ℂ))⁻¹ * G (I * (y : ℂ))) volume :=
      (integrable_mul_of_sq_integrable_c hcKm.aestronglyMeasurable hG0_cont.aestronglyMeasurable
        hiKm hG0_int).neg.congr
        (ae_of_all _ fun y ↦ by rw [Pi.neg_apply, ← neg_mul, ← inv_neg, neg_sub]; simp)
    have hint2 : Integrable (fun y : ℝ ↦ ((w : ℂ) - I * (y : ℂ))⁻¹ * Hw (I * (y : ℂ))) volume :=
      (integrable_mul_of_sq_integrable_c hcKm.aestronglyMeasurable hHw0_cont.aestronglyMeasurable
        hiKm hHw0_int).neg.congr
        (ae_of_all _ fun y ↦ by rw [Pi.neg_apply, ← neg_mul, ← inv_neg, neg_sub]; simp)
    have hw_ne : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have hpf : ∀ y : ℝ, ((w : ℂ) - I * (y : ℂ))⁻¹ * Hw (I * (y : ℂ)) =
        (2 * (w : ℂ))⁻¹ * (((w : ℂ) - I * (y : ℂ))⁻¹ * G (I * (y : ℂ))) +
          (2 * (w : ℂ))⁻¹ * (((w : ℂ) + I * (y : ℂ))⁻¹ * G (I * (y : ℂ))) := fun y ↦ by
      have hm : (w : ℂ) - I * (y : ℂ) ≠ 0 :=
        fun h0 ↦ hw.ne' (by simpa [sub_eq_zero] using congrArg Complex.re h0)
      have hp' : I * (y : ℂ) + (w : ℂ) ≠ 0 := hne (I * (y : ℂ)) (by simp)
      have hp : (w : ℂ) + I * (y : ℂ) ≠ 0 := by rwa [add_comm]
      dsimp only [Hw]; field_simp [hm, hp, hp', hw_ne]; ring
    have hint_plus : Integrable (fun y : ℝ ↦ ((w : ℂ) + I * (y : ℂ))⁻¹ * G (I * (y : ℂ))) volume :=
      ((hint2.sub (hint1.const_mul (2 * (w : ℂ))⁻¹)).const_mul (2 * (w : ℂ))).congr
        (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; rw [hpf y]; field_simp [hw_ne]; ring)
    have h1 : ∫ y : ℝ, ((w : ℂ) - I * (y : ℂ))⁻¹ * G (I * (y : ℂ)) =
        (2 * (Real.pi : ℂ)) * G (w : ℂ) := by
      have := congrArg Neg.neg hcG
      simpa only [← integral_neg, ← neg_mul, ← inv_neg, neg_sub, neg_neg] using this
    have h2 : ∫ y : ℝ, ((w : ℂ) - I * (y : ℂ))⁻¹ * Hw (I * (y : ℂ)) =
        (2 * (Real.pi : ℂ)) * Hw (w : ℂ) := by
      have := congrArg Neg.neg hcHw
      simpa only [← integral_neg, ← neg_mul, ← inv_neg, neg_sub, neg_neg] using this
    simp_rw [hpf] at h2
    rw [integral_add (hint1.const_mul _) (hint_plus.const_mul _), integral_const_mul,
      integral_const_mul, h1, show Hw (w : ℂ) = (2 * (w : ℂ))⁻¹ * G (w : ℂ) by
        dsimp [Hw]; rw [← two_mul]] at h2
    have hlin : (2 * (w : ℂ))⁻¹ * ∫ y : ℝ, ((w : ℂ) + I * (y : ℂ))⁻¹ * G (I * (y : ℂ)) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp hlin).resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero hw_ne))
  let g : ℝ → ℂ := fun ξ ↦ G (I * ((2 * Real.pi * ξ : ℝ) : ℂ))
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hG_diff _ (by simp)).continuousAt.comp
      (continuous_const.mul
        (continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousAt
  have hg_mem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr
      (by simpa [g, ofReal_zero, zero_add] using hG0_int.comp_mul_left' Real.two_pi_pos.ne')
  let G_Lp : Lp ℂ 2 volume := hg_mem.toLp g; let FInv : Lp ℂ 2 volume := 𝓕⁻ G_Lp
  have hFInv : 𝓕 FInv = G_Lp := FourierInvPair.fourier_fourierInv_eq G_Lp
  have hlap0 : ∀ w : ℝ, 0 < w →
      ∫ t in Ioi (0 : ℝ), (FInv (-t) : ℂ) * exp (-(w : ℂ) * (t : ℂ)) = 0 := fun w hw ↦ by
    let ew : ℝ → ℂ := Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ exp ((w : ℂ) * (t : ℂ)))
    have hew_int : Integrable ew volume := by
      rw [integrable_indicator_iff measurableSet_Iio, ← integrableOn_Iic_iff_integrableOn_Iio]
      exact integrableOn_exp_mul_complex_Iic (by simp [hw]) 0
    have hew_mem : MemLp ew 2 volume := memLp_indicator_exp_Iio hw
    have hinner : ⟪hew_mem.toLp ew, FInv⟫_ℂ = 0 := by
      rw [← Lp.inner_fourier_eq, hFInv, inner_Lp_eq_integral]
      have hae : (fun ξ : ℝ ↦ star ((𝓕 (hew_mem.toLp ew) : Lp ℂ 2 volume) ξ) * G_Lp ξ) =ᵐ[volume]
          fun ξ : ℝ ↦ ((w : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹ * g ξ := by
        filter_upwards [hew_int.coeFn_fourier_toLp hew_mem, hg_mem.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, fourier_exp_Iio hw ξ]; simp only [Complex.star_def, map_inv₀, map_sub, map_mul,
          map_ofNat, Complex.conj_ofReal, Complex.conj_I]; congr 2; push_cast; ring
      rw [integral_congr_ae hae, show ∫ ξ : ℝ,
            ((w : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹ * g ξ =
          (2 * Real.pi)⁻¹ • ∫ y : ℝ, ((w : ℂ) + I * (y : ℂ))⁻¹ * G (I * (y : ℂ)) by
        simpa [g, abs_of_pos Real.two_pi_pos] using Measure.integral_comp_mul_left
          (fun y : ℝ ↦ ((w : ℂ) + I * (y : ℂ))⁻¹ * G (I * (y : ℂ))) (2 * Real.pi),
        hw0 w hw, smul_zero]
    have hinner_val : ⟪hew_mem.toLp ew, FInv⟫_ℂ =
        ∫ t in Iio (0 : ℝ), (FInv t : ℂ) * exp ((w : ℂ) * (t : ℂ)) := by
      rw [inner_Lp_eq_integral (hew_mem.toLp ew) FInv]
      refine (integral_congr_ae ?_).trans (integral_indicator measurableSet_Iio)
      filter_upwards [hew_mem.coeFn_toLp] with t ht; rw [ht]
      by_cases htm : t ∈ Iio (0 : ℝ) <;> simp [ew, htm, mul_comm, ← Complex.exp_conj]
    have hcomp := integral_comp_neg_Ioi 0 (fun t : ℝ ↦ (FInv t : ℂ) * exp ((w : ℂ) * (t : ℂ)))
    rw [neg_zero, integral_Iic_eq_integral_Iio] at hcomp; rw [hinner_val, ← hcomp] at hinner
    simpa [mul_neg, neg_mul] using hinner
  have hmp : ∀ {s t : Set ℝ}, MeasurableSet t → s = Neg.neg ⁻¹' t →
      MeasurePreserving Neg.neg (volume.restrict s) (volume.restrict t) := fun ht hs ↦
    ⟨measurable_neg, by rw [hs, ← Measure.restrict_map measurable_neg ht, Measure.map_neg_eq_self]⟩
  have hFInv_vanish : (FInv : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] (0 : ℝ → ℂ) :=
    ((hmp measurableSet_Ioi (by ext t; simp)).quasiMeasurePreserving.ae_eq_comp
      (ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero (((Lp.memLp FInv).restrict (Iio 0)
        ).comp_measurePreserving (hmp measurableSet_Iio (by ext t; simp))) hlap0)).mono
      fun t ht ↦ by simpa using ht
  let σ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (FInv : ℝ → ℂ)
  have hσ_full : MemLp σ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
      ((Lp.memLp FInv).restrict (Ioi 0))
  have hFInv_eq_σ : (FInv : ℝ → ℂ) =ᵐ[volume] σ := by
    have hnot : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ))ᶜ, (FInv : ℝ → ℂ) t = 0 := by
      have hc : (Ioi (0 : ℝ))ᶜ = Iio (0 : ℝ) ∪ {(0 : ℝ)} := by ext t; simp
      rw [hc, ae_restrict_union_iff]; refine ⟨hFInv_vanish, ?_⟩
      rw [ae_iff, Measure.restrict_apply' (measurableSet_singleton (0 : ℝ))]
      exact measure_mono_null Set.inter_subset_right
        (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi.compl).mp hnot] with t ht2
    by_cases ht : t ∈ Ioi (0 : ℝ); · simp [σ, ht]
    · simp [σ, ht, ht2 (by simpa using ht)]
  have htoLp_eq : hσ_full.toLp σ = FInv := by ext1; exact hσ_full.coeFn_toLp.trans hFInv_eq_σ.symm
  refine ⟨σ, hσ_full.restrict (Ioi 0), fun z hz ↦ ?_, ?_⟩
  · let kz : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun t ↦ exp (-star z * (t : ℂ)))
    have hkz_int : Integrable kz volume := (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_complex_Ioi (by simp [mem_openRightHalfPlane_iff.mp hz]) 0)
    have hkz_mem : MemLp kz 2 volume :=
      memLp_indicator_exp_Ioi (star z) (by simpa [mem_openRightHalfPlane_iff] using hz)
    have h1 : halfPlaneLaplace σ z = ⟪hkz_mem.toLp kz, FInv⟫_ℂ := by
      rw [← htoLp_eq, inner_toLp_eq_integral hkz_mem hσ_full, halfPlaneLaplace_def,
        show (fun t : ℝ ↦ star (kz t) * σ t) =
          Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ σ t * exp (-z * (t : ℂ))) from
          funext fun t ↦ by by_cases ht : t ∈ Ioi (0 : ℝ) <;>
            simp [kz, ht, mul_comm, ← Complex.exp_conj],
        integral_indicator measurableSet_Ioi]
    have h2 : ⟪hkz_mem.toLp kz, FInv⟫_ℂ = G z := by
      rw [← Lp.inner_fourier_eq, hFInv, ← hc₀ z hz, inner_Lp_eq_integral]
      have hae : (fun ξ : ℝ ↦ star ((𝓕 (hkz_mem.toLp kz) : Lp ℂ 2 volume) ξ) * G_Lp ξ) =ᵐ[volume]
          fun ξ : ℝ ↦ (z - I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹ * g ξ := by
        filter_upwards [hkz_int.coeFn_fourier_toLp hkz_mem, hg_mem.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, fourier_exp_Ioi (star z) (by simpa [mem_openRightHalfPlane_iff] using hz) ξ]
        simp only [Complex.star_def, map_inv₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I, Complex.conj_conj]; push_cast; ring
      rw [integral_congr_ae hae, show ∫ ξ : ℝ, (z - I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹ * g ξ =
          (2 * Real.pi)⁻¹ • ∫ y : ℝ, (z - I * (y : ℂ))⁻¹ * G (I * (y : ℂ)) by
        simpa [g, abs_of_pos Real.two_pi_pos] using Measure.integral_comp_mul_left
          (fun y : ℝ ↦ (z - I * (y : ℂ))⁻¹ * G (I * (y : ℂ))) (2 * Real.pi),
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact (h1.trans h2).symm
  · have hnorm_g : ∫ ξ : ℝ, ‖g ξ‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖G (I * (y : ℂ))‖ ^ 2 := by
      simpa [g, smul_eq_mul, abs_of_pos Real.two_pi_pos] using
        Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖G (I * (y : ℂ))‖ ^ 2) (2 * Real.pi)
    rw [← hnorm_g, integral_norm_sq_eq_norm_toLp_sq hg_mem, show hg_mem.toLp g = G_Lp from rfl,
      ← hFInv, Lp.norm_fourier_eq, ← htoLp_eq, ← integral_norm_sq_eq_norm_toLp_sq hσ_full,
      ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [σ, ht])

private lemma exists_halfPlaneLaplace_of_holomorphic_bound {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) :
    ∃ σ : ℝ → ℂ, MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace σ z) := by
  obtain ⟨M, hM'⟩ := hM
  have hshift : ∀ ε : ℝ, 0 < ε → ∃ σ_ε : ℝ → ℂ, MemLp σ_ε 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ z ∈ openRightHalfPlane, F (z + (ε : ℂ)) = halfPlaneLaplace σ_ε z) ∧
      ∫ t in Ioi (0 : ℝ), ‖σ_ε t‖ ^ 2 =
        (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖F ((ε : ℂ) + I * (y : ℂ))‖ ^ 2 := fun ε hε ↦ by
    obtain ⟨B, _, hB⟩ := exists_norm_le_shift_of_holomorphic_bound hdiff hM' hε
    have hex := exists_laplace_of_holomorphic_bounded (G := fun s ↦ F (s + (ε : ℂ)))
      (fun z hz ↦ (hdiff.differentiableAt (isOpen_openRightHalfPlane.mem_nhds
        (by rw [mem_openRightHalfPlane_iff]; simp
            linarith [mem_closedRightHalfPlane_iff.mp hz]))).comp
        z (differentiableAt_id.add_const (ε : ℂ)))
      (fun s hs ↦ hB (s + (ε : ℂ)) (by simp; linarith [mem_closedRightHalfPlane_iff.mp hs]))
      (fun x hx ↦ by
        rw [show (fun y : ℝ ↦ ‖F (((x : ℂ) + I * (y : ℂ)) + (ε : ℂ))‖ ^ 2) =
            fun y : ℝ ↦ ‖F (((x + ε : ℝ) : ℂ) + I * (y : ℂ))‖ ^ 2 from
          funext fun y ↦ congrArg (fun z : ℂ ↦ ‖F z‖ ^ 2) (by push_cast; ring)]
        exact hM' (x + ε) (by linarith))
    simpa only [zero_add, add_comm (I * _)] using hex
  choose σ_of hσ_mem hσ_rep hσ_norm using fun ε (hε : 0 < ε) ↦ hshift ε hε
  have hrel : ∀ {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h2 : 0 < ε₂), ε₁ ≤ ε₂ →
      σ_of ε₂ h2 =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t ↦ (Real.exp (-(ε₂ - ε₁) * t) : ℂ) * σ_of ε₁ h1 t := fun {ε₁ ε₂} h1 h2 h12 ↦ by
    have hmem_d : MemLp (fun t : ℝ ↦ (Real.exp (-(ε₂ - ε₁) * t) : ℂ) * σ_of ε₁ h1 t) 2
        (volume.restrict (Ioi (0 : ℝ))) :=
      (hσ_mem ε₁ h1).mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hσ_mem ε₁ h1).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr h12])))
    refine ae_eq_Ioi_of_halfPlaneLaplace_eq (hσ_mem ε₂ h2) hmem_d fun z hz ↦ ?_
    have hz' : z + ((ε₂ - ε₁ : ℝ) : ℂ) ∈ openRightHalfPlane := by
      rw [mem_openRightHalfPlane_iff]; simp; linarith [mem_openRightHalfPlane_iff.mp hz, h12]
    rw [← hσ_rep ε₂ h2 z hz,
      show z + (ε₂ : ℂ) = (z + ((ε₂ - ε₁ : ℝ) : ℂ)) + (ε₁ : ℂ) by push_cast; ring,
      hσ_rep ε₁ h1 _ hz', halfPlaneLaplace_def, halfPlaneLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.ofReal_exp, show (exp ((-(ε₂ - ε₁) * t : ℝ) : ℂ) * σ_of ε₁ h1 t) *
        exp (-z * (t : ℂ)) = σ_of ε₁ h1 t * (exp ((-(ε₂ - ε₁) * t : ℝ) : ℂ) *
        exp (-z * (t : ℂ))) by ring, ← Complex.exp_add]
    exact congrArg (fun a : ℂ ↦ σ_of ε₁ h1 t * exp a) (by push_cast; ring)
  let σ : ℝ → ℂ := fun t ↦ (Real.exp t : ℂ) * σ_of 1 one_pos t
  have hcompat : ∀ (ε : ℝ) (hε : 0 < ε),
      σ_of ε hε =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t ↦ (Real.exp (-ε * t) : ℂ) * σ t := fun ε hε ↦ by
    rcases le_total ε 1 with hε1 | h1ε
    · filter_upwards [hrel hε one_pos hε1] with t ht
      calc σ_of ε hε t = (Real.exp ((1 - ε) * t) : ℂ) *
              ((Real.exp (-(1 - ε) * t) : ℂ) * σ_of ε hε t) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel,
              Real.exp_zero, Complex.ofReal_one, one_mul]
        _ = (Real.exp ((1 - ε) * t) : ℂ) * σ_of 1 one_pos t := by rw [← ht]
        _ = (Real.exp (-ε * t) : ℂ) * σ t := by
            dsimp only [σ]; rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
            exact congrArg (fun a : ℝ ↦ (Real.exp a : ℂ) * σ_of 1 one_pos t) (by ring)
    · filter_upwards [hrel one_pos hε h1ε] with t ht
      rw [ht]; dsimp only [σ]; rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      exact congrArg (fun a : ℝ ↦ (Real.exp a : ℂ) * σ_of 1 one_pos t) (by ring)
  have hσ_aes : AEStronglyMeasurable σ (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (hσ_mem 1 one_pos).aestronglyMeasurable
  let σm : ℝ → ℂ := hσ_aes.mk σ
  have hσ_mk : σ =ᵐ[volume.restrict (Ioi (0 : ℝ))] σm := hσ_aes.ae_eq_mk
  let g_seq : ℕ → ℝ → ℝ≥0∞ :=
    fun n t ↦ ENNReal.ofReal (‖σm t‖ ^ 2 * Real.exp (-2 * ((n + 1 : ℝ)⁻¹) * t))
  have hg_meas : ∀ n : ℕ, Measurable (g_seq n) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp
      (((hσ_aes.stronglyMeasurable_mk.measurable.norm).pow_const 2).mul (by fun_prop))
  have hg_lim : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n : ℕ ↦ g_seq n t) atTop (𝓝 (ENNReal.ofReal (‖σm t‖ ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h0 : Tendsto (fun n : ℕ ↦ -2 * (n + 1 : ℝ)⁻¹ * t) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (-2)).mul_const t
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
      simpa using (tendsto_const_nhds (x := ‖σm t‖ ^ 2)).mul
        (Real.continuous_exp.continuousAt.tendsto.comp h0)
  have hlint_seq : ∀ n : ℕ,
      ∫⁻ t in Ioi (0 : ℝ), g_seq n t ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * max M 0) := fun n ↦ by
    let ε : ℝ := (n + 1 : ℝ)⁻¹; have hε : 0 < ε := by positivity
    have hint_σ :=
      (memLp_two_iff_integrable_sq_norm (hσ_mem ε hε).aestronglyMeasurable).mp (hσ_mem ε hε)
    have hcongr : (fun t : ℝ ↦ ‖σ_of ε hε t‖ ^ 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ ‖σm t‖ ^ 2 * Real.exp (-2 * ε * t) := by
      filter_upwards [hcompat ε hε, hσ_mk] with t h1 h2
      rw [h1, ← h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        ← Real.exp_nat_mul, mul_comm]; congr 2; ring
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_σ.congr hcongr)
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_; rw [← integral_congr_ae hcongr, hσ_norm ε hε]
    exact mul_le_mul_of_nonneg_left ((hM' ε hε).2.trans (le_max_left _ _)) (by positivity)
  have hlint_lim := lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hg_meas n).aemeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) m n hmn ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hinv : (n + 1 : ℝ)⁻¹ ≤ (m + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
        nlinarith)) (sq_nonneg _))) hg_lim
  have hlint_bound : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * max M 0) :=
    (lintegral_congr_ae (hσ_mk.mono fun t ht ↦
      congrArg (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)) ht)).trans_le
      (le_of_tendsto hlint_lim (Eventually.of_forall hlint_seq))
  have hσ_memLp : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm hσ_aes]
    refine ⟨hσ_aes.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hlint_bound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨σ, hσ_memLp, fun z hz ↦ ?_⟩
  let ε : ℝ := z.re / 2; have hε : 0 < ε := half_pos (mem_openRightHalfPlane_iff.mp hz)
  have hz_sub : z - (ε : ℂ) ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]; simp [ε]; linarith [mem_openRightHalfPlane_iff.mp hz]
  calc F z = F ((z - (ε : ℂ)) + (ε : ℂ)) := by ring_nf
    _ = halfPlaneLaplace (σ_of ε hε) (z - (ε : ℂ)) := hσ_rep ε hε _ hz_sub
    _ = halfPlaneLaplace (fun t ↦ (Real.exp (-ε * t) : ℂ) * σ t) (z - (ε : ℂ)) :=
        congrFun (halfPlaneLaplace_congr_ae (hcompat ε hε)) _
    _ = halfPlaneLaplace σ z := by
        rw [halfPlaneLaplace_def, halfPlaneLaplace_def]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [Complex.ofReal_exp, show (exp ((-ε * t : ℝ) : ℂ) * σ t) *
            exp (-(z - (ε : ℂ)) * (t : ℂ)) =
            σ t * (exp ((-ε * t : ℝ) : ℂ) * exp (-(z - (ε : ℂ)) * (t : ℂ))) by ring,
          ← Complex.exp_add]
        exact congrArg (fun a : ℂ ↦ σ t * exp a) (by push_cast; ring)

namespace HalfPlaneHardySpace

/-- Constructs the unique element of `HalfPlaneHardySpace` representing a holomorphic function `F`
on `openRightHalfPlane` with uniformly `L²`-bounded vertical slices. -/
def ofHolomorphicBound {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) : HalfPlaneHardySpace :=
  let h := exists_halfPlaneLaplace_of_holomorphic_bound hdiff hM
  paleyWienerEquiv (h.choose_spec.1.toLp h.choose)
@[simp] theorem halfPlaneFunction_ofHolomorphicBound {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M)
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (ofHolomorphicBound hdiff hM).halfPlaneFunction w = F w := by
  dsimp only [ofHolomorphicBound]; set h := exists_halfPlaneLaplace_of_holomorphic_bound hdiff hM
  rw [halfPlaneFunction_paleyWienerEquiv _ hw,
    congrFun (halfPlaneLaplace_congr_ae h.choose_spec.1.coeFn_toLp) w, ← h.choose_spec.2 w hw]
/-- Normalized vertical `L²` slices of `F` converge to `‖ofHolomorphicBound hdiff hM‖ ^ 2`. -/
theorem tendsto_integral_norm_sq_ofHolomorphicBound {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) :
    Tendsto (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖ofHolomorphicBound hdiff hM‖ ^ 2)) := by
  have ht := (ofHolomorphicBound hdiff hM).tendsto_integral_norm_halfPlaneFunction_sq
  refine ht.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; symm
  rw [halfPlaneFunction_ofHolomorphicBound hdiff hM
    (by simpa [mem_openRightHalfPlane_iff] using hx)]
/-- Upper bound `‖ofHolomorphicBound hdiff hM‖ ^ 2 ≤ (2π)⁻¹ * M` from vertical `L²` bounds. -/
theorem norm_sq_ofHolomorphicBound_le {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M)
    {M : ℝ} (hM_le : ∀ x : ℝ, 0 < x → ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) :
    ‖ofHolomorphicBound hdiff hM‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * M :=
  le_of_tendsto (tendsto_integral_norm_sq_ofHolomorphicBound hdiff hM)
    (eventually_nhdsWithin_of_forall fun x hx ↦
      mul_le_mul_of_nonneg_left (hM_le x hx) (by positivity))
end HalfPlaneHardySpace
end HolomorphicBound
end Complex

/-! ### Standard Conjugations and Isometric Cayley Isomorphism -/

namespace TauCeti.HardySpace
open Complex Filter
/-- The canonical conjugation `J_U` on `TauCeti.HardySpace` acting as coordinatewise conjugation
in `TauCeti.hardyBasis`. -/
noncomputable def diskConj : TauCeti.HardySpace ≃ₗᵢ⋆[ℂ] TauCeti.HardySpace :=
  InnerProductSpace.conjConjugation TauCeti.hardyBasis.repr.symm (InnerProductSpace.l2CoordConj ℕ)
/-- `TauCeti.HardySpace.diskConj` is an antiunitary involution (`IsConjugation`). -/
theorem isConjugation_diskConj : InnerProductSpace.IsConjugation diskConj :=
  (InnerProductSpace.isConjugation_l2CoordConj ℕ).conjConjugation
@[simp] theorem diskConj_symm : diskConj.symm = diskConj := isConjugation_diskConj.symm_eq
@[simp] theorem diskConj_diskConj (f : TauCeti.HardySpace) : diskConj (diskConj f) = f :=
  isConjugation_diskConj f
@[simp] theorem hardyBasis_repr_diskConj (f : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (diskConj f) n = star (TauCeti.hardyBasis.repr f n) := by
  simp [diskConj, InnerProductSpace.conjConjugation_apply, InnerProductSpace.l2CoordConj_apply]
@[simp] theorem diskFunction_diskConj (f : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (diskConj f).diskFunction z = star (f.diskFunction (star z)) := by
  have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hzs : ‖star z‖ < 1 := by simpa only [norm_star] using hz'
  have hsum : HasSum (fun n : ℕ ↦
      fourierCoeff (diskConj f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n *
        z ^ n) (star (f.diskFunction (star z))) := by
    have h0 := (f.hasSum_diskFunction hzs).map (starRingEnd ℂ) Complex.continuous_conj
    refine h0.congr_fun fun n ↦ ?_; dsimp only [Function.comp_apply]
    rw [map_mul, map_pow, Complex.star_def, Complex.conj_conj, ← TauCeti.hardyBasis_repr,
      ← TauCeti.hardyBasis_repr, hardyBasis_repr_diskConj]; rfl
  exact ((diskConj f).hasSum_diskFunction hz').unique hsum
end TauCeti.HardySpace

namespace Complex
namespace HalfPlaneHardySpace
private lemma memLp_star_Ioi (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun t : ℝ ↦ star (σ t)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (Lp.memLp σ).mono (Complex.conjCLE.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable σ)) (ae_of_all _ fun t ↦ by simp)
private noncomputable def l2IoiConj :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  let J : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗ⋆[ℂ]
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
    { toFun := fun σ ↦ (memLp_star_Ioi σ).toLp (fun t : ℝ ↦ star (σ t))
      map_add' := fun σ₁ σ₂ ↦ by
        ext1; filter_upwards [(memLp_star_Ioi (σ₁ + σ₂)).coeFn_toLp, Lp.coeFn_add σ₁ σ₂,
          Lp.coeFn_add ((memLp_star_Ioi σ₁).toLp _) ((memLp_star_Ioi σ₂).toLp _),
          (memLp_star_Ioi σ₁).coeFn_toLp, (memLp_star_Ioi σ₂).coeFn_toLp] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, star_add, h3, Pi.add_apply, h4, h5]
      map_smul' := fun c σ ↦ by
        ext1; filter_upwards [(memLp_star_Ioi (c • σ)).coeFn_toLp, Lp.coeFn_smul c σ,
          Lp.coeFn_smul (starRingEnd ℂ c) ((memLp_star_Ioi σ).toLp _),
          (memLp_star_Ioi σ).coeFn_toLp] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, star_mul, mul_comm, h3, Pi.smul_apply,
          smul_eq_mul, h4]; rfl }
  InnerProductSpace.conjugationOfInvolutiveIsometry J
    (fun σ ↦ by
      ext1; dsimp only [J]
      refine (memLp_star_Ioi ((memLp_star_Ioi σ).toLp (fun t ↦ star (σ t)))).coeFn_toLp.trans ?_
      filter_upwards [(memLp_star_Ioi σ).coeFn_toLp] with t ht; rw [ht, star_star])
    (fun σ ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖(memLp_star_Ioi σ).toLp (fun t : ℝ ↦ star (σ t))‖ ^ 2 = ‖σ‖ ^ 2
      rw [← integral_norm_sq_eq_norm_toLp_sq (memLp_star_Ioi σ), ← integral_norm_sq_Lp σ]; simp)
private lemma l2IoiConj_apply_ae (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (l2IoiConj σ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ star (σ t) :=
  (memLp_star_Ioi σ).coeFn_toLp
/-- The canonical conjugation `J` on `HalfPlaneHardySpace`. -/
def conj : HalfPlaneHardySpace ≃ₗᵢ⋆[ℂ] HalfPlaneHardySpace :=
  InnerProductSpace.conjConjugation paleyWienerEquiv l2IoiConj
/-- `HalfPlaneHardySpace.conj` is an antiunitary involution (`IsConjugation`). -/
theorem isConjugation_conj : InnerProductSpace.IsConjugation conj :=
  InnerProductSpace.IsConjugation.conjConjugation (fun σ ↦ by
    ext1; filter_upwards [l2IoiConj_apply_ae (l2IoiConj σ), l2IoiConj_apply_ae σ] with t h1 h2
    rw [h1, h2, star_star])
@[simp] theorem conj_symm : conj.symm = conj := isConjugation_conj.symm_eq
@[simp] theorem conj_conj (f : HalfPlaneHardySpace) : conj (conj f) = f := isConjugation_conj f
theorem norm_conj (f : HalfPlaneHardySpace) : ‖conj f‖ = ‖f‖ := conj.norm_map f
@[simp] theorem halfPlaneFunction_conj (f : HalfPlaneHardySpace) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    (conj f).halfPlaneFunction w = star (f.halfPlaneFunction (star w)) := by
  have hws : star w ∈ openRightHalfPlane := by simpa [mem_openRightHalfPlane_iff] using hw
  have hsymm : paleyWienerEquiv.symm (conj f) = l2IoiConj (paleyWienerEquiv.symm f) := by
    rw [conj]; simp [InnerProductSpace.conjConjugation_apply]
  rw [halfPlaneFunction_of_mem _ hw, halfPlaneFunction_of_mem _ hws, hsymm,
    congrFun (halfPlaneLaplace_congr_ae (l2IoiConj_apply_ae (paleyWienerEquiv.symm f))) w,
    halfPlaneLaplace_def, halfPlaneLaplace_def]
  simp_rw [Complex.star_def]; rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change star ((paleyWienerEquiv.symm f : ℝ → ℂ) t) * exp (-w * (t : ℂ)) =
    starRingEnd ℂ ((paleyWienerEquiv.symm f : ℝ → ℂ) t * exp (-star w * (t : ℂ)))
  simp [← Complex.exp_conj]
@[simp] theorem conj_reproducingKernel (u : openRightHalfPlane) :
    conj (reproducingKernel u) =
      reproducingKernel ⟨star (u : ℂ), mem_openRightHalfPlane_iff.mpr
        (by simpa using mem_openRightHalfPlane_iff.mp u.2)⟩ := by
  refine ext_halfPlaneFunction fun w hw ↦ ?_
  have hws : star w ∈ openRightHalfPlane := by simpa [mem_openRightHalfPlane_iff] using hw
  rw [halfPlaneFunction_conj _ hw, halfPlaneFunction_reproducingKernel _ hws,
    halfPlaneFunction_reproducingKernel _ hw]; simp
private def cayleyPt (u : ℂ) : ℂ := (1 - u) / (1 + u)
private lemma one_add_ne_zero_of_openRightHalfPlane {u : ℂ} (hu : u ∈ openRightHalfPlane) :
    1 + u ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith [mem_openRightHalfPlane_iff.mp hu]
private lemma one_add_ne_zero_of_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ≠ 0 := fun h0 ↦ by
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hzn; linarith
private lemma cayleyPt_mem_ball {u : ℂ} (hu : u ∈ openRightHalfPlane) :
    cayleyPt u ∈ ball (0 : ℂ) 1 := by
  have hne : 1 + u ≠ 0 := one_add_ne_zero_of_openRightHalfPlane hu
  have hdiff : 0 < ‖1 + u‖ ^ 2 - ‖1 - u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]; simp; linarith [mem_openRightHalfPlane_iff.mp hu]
  rw [Metric.mem_ball, dist_zero_right, cayleyPt, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
private lemma cayleyPt_mem_openRightHalfPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cayleyPt z ∈ openRightHalfPlane := by
  have hne : 1 + z ≠ 0 := one_add_ne_zero_of_ball hz
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [mem_openRightHalfPlane_iff, cayleyPt, div_re, Complex.normSq_eq_norm_sq, ← add_div]
  have hnum : (1 - z).re * (1 + z).re + (1 - z).im * (1 + z).im = 1 - ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hnum]; exact div_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr hne))
private lemma cayleyPt_cayleyPt {u : ℂ} (hu : 1 + u ≠ 0) : cayleyPt (cayleyPt u) = u := by
  dsimp only [cayleyPt]; have h2 : 1 + (1 - u) / (1 + u) ≠ 0 := by rw [one_add_div hu]; simp [hu]
  field_simp [hu, h2]; ring
private noncomputable def cayleyKer (u : openRightHalfPlane) : TauCeti.HardySpace :=
  ((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ))) •
    TauCeti.HardySpace.reproducingKernel ⟨cayleyPt u, cayleyPt_mem_ball u.2⟩
private lemma inner_cayleyKer (u v : openRightHalfPlane) :
    ⟪cayleyKer u, cayleyKer v⟫_ℂ = ⟪reproducingKernel u, reproducingKernel v⟫_ℂ := by
  have hu_ne : 1 + (u : ℂ) ≠ 0 := one_add_ne_zero_of_openRightHalfPlane u.2
  have hv_ne : 1 + star (v : ℂ) ≠ 0 := by
    rw [← star_one, ← star_add, star_ne_zero]; exact one_add_ne_zero_of_openRightHalfPlane v.2
  have huv_ne : (u : ℂ) + star (v : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
    linarith [mem_openRightHalfPlane_iff.mp u.2, mem_openRightHalfPlane_iff.mp v.2]
  have hau : ‖cayleyPt u‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using cayleyPt_mem_ball u.2
  rw [inner_reproducingKernel, halfPlaneFunction_reproducingKernel v u.2]; dsimp only [cayleyKer]
  rw [inner_smul_left, inner_smul_right, TauCeti.HardySpace.inner_reproducingKernel,
    TauCeti.HardySpace.diskFunction_reproducingKernel _ hau]
  simp only [starRingEnd_apply, map_div₀, map_add, map_one, star_star]
  have hstar_a : star (cayleyPt v) = (1 - star (v : ℂ)) / (1 + star (v : ℂ)) := by
    rw [cayleyPt, star_div₀, star_sub, star_add, star_one]
  have hs2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [hstar_a, hs2]; dsimp only [cayleyPt]
  have h1 : 1 - (1 - star (v : ℂ)) / (1 + star (v : ℂ)) * ((1 - (u : ℂ)) / (1 + (u : ℂ))) =
      2 * ((u : ℂ) + star (v : ℂ)) / ((1 + star (v : ℂ)) * (1 + (u : ℂ))) := by
    field_simp [hv_ne, hu_ne]; ring
  rw [h1, inv_div]; field_simp [hu_ne, hv_ne, huv_ne]; exact hsqrt2
private lemma denseRange_span_cayleyKer :
    DenseRange (Submodule.span ℂ (Set.range cayleyKer)).subtype := by
  rw [denseRange_iff_closure_range, Submodule.coe_subtype, Subtype.range_coe,
    ← Submodule.topologicalClosure_coe]
  suffices htop : (Submodule.span ℂ (Set.range cayleyKer)).topologicalClosure = ⊤ by rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf; refine (TauCeti.HardySpace.eqOn_diskFunction_zero_iff f).mp fun z hz ↦ ?_
  let u : openRightHalfPlane := ⟨cayleyPt z, cayleyPt_mem_openRightHalfPlane hz⟩
  have horth : ⟪cayleyKer u, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf (cayleyKer u) (Submodule.subset_span ⟨u, rfl⟩)
  have hne : star ((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ))) ≠ 0 := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, map_add, map_one, Complex.conj_conj]
    exact div_ne_zero (by simp [Real.sqrt_eq_zero (zero_le_two)])
      (one_add_ne_zero_of_openRightHalfPlane u.2)
  dsimp only [cayleyKer] at horth
  rw [inner_smul_left, TauCeti.HardySpace.inner_reproducingKernel] at horth
  have hpt : f.diskFunction (cayleyPt (u : ℂ)) = 0 := (mul_eq_zero.mp horth).resolve_left hne
  rwa [show cayleyPt (u : ℂ) = z from cayleyPt_cayleyPt (one_add_ne_zero_of_ball hz)] at hpt
private lemma denseRange_span_reproducingKernel :
    DenseRange (Submodule.span ℂ (Set.range reproducingKernel)).subtype := by
  rw [denseRange_iff_closure_range, Submodule.coe_subtype, Subtype.range_coe,
    ← Submodule.topologicalClosure_coe]
  suffices htop : (Submodule.span ℂ (Set.range reproducingKernel)).topologicalClosure = ⊤ by
    rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf; refine ext_halfPlaneFunction fun w hw ↦ ?_
  have horth : ⟪reproducingKernel ⟨w, hw⟩, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf (reproducingKernel ⟨w, hw⟩)
      (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
  simpa only [inner_reproducingKernel, halfPlaneFunction_zero] using horth
private lemma norm_linearCombination_cayleyKer_eq (c : openRightHalfPlane →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ cayleyKer c‖ =
      ‖Finsupp.linearCombination ℂ reproducingKernel c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_; apply Complex.ofReal_injective
  rw [ofReal_norm_sq_eq_inner, ofReal_norm_sq_eq_inner]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right, inner_cayleyKer]
private noncomputable def cayleyL1 :
    (openRightHalfPlane →₀ ℂ) →ₗ[ℂ] Submodule.span ℂ (Set.range cayleyKer) :=
  (Finsupp.linearCombination ℂ cayleyKer).codRestrict _
    (fun c ↦ Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩)
private noncomputable def cayleyL2 :
    (openRightHalfPlane →₀ ℂ) →ₗ[ℂ] Submodule.span ℂ (Set.range reproducingKernel) :=
  (Finsupp.linearCombination ℂ reproducingKernel).codRestrict _
    (fun c ↦ Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩)
private lemma cayleyL1_surjective : Function.Surjective cayleyL1 := fun x ↦
  let ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp x.2; ⟨c, Subtype.ext hc⟩
private lemma cayleyL2_surjective : Function.Surjective cayleyL2 := fun y ↦
  let ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp y.2; ⟨c, Subtype.ext hc⟩
private lemma cayleyL_ker_le : LinearMap.ker cayleyL1 ≤ LinearMap.ker cayleyL2 := fun c hc ↦ by
  rw [LinearMap.mem_ker] at hc ⊢
  have h1 : Finsupp.linearCombination ℂ cayleyKer c = 0 := congrArg Subtype.val hc
  rw [← norm_eq_zero, norm_linearCombination_cayleyKer_eq c, norm_eq_zero] at h1
  exact Subtype.ext h1
private noncomputable def cayleySpanMap :
    Submodule.span ℂ (Set.range cayleyKer) →ₗ[ℂ] Submodule.span ℂ (Set.range reproducingKernel) :=
  (LinearMap.ker cayleyL1 |>.liftQ cayleyL2 cayleyL_ker_le).comp
    (cayleyL1.quotKerEquivOfSurjective cayleyL1_surjective).symm.toLinearMap
private lemma cayleySpanMap_apply (c : openRightHalfPlane →₀ ℂ) :
    cayleySpanMap (cayleyL1 c) = cayleyL2 c := by
  have hsym : (cayleyL1.quotKerEquivOfSurjective cayleyL1_surjective).symm (cayleyL1 c) =
      (LinearMap.ker cayleyL1).mkQ c :=
    (cayleyL1.quotKerEquivOfSurjective cayleyL1_surjective).symm_apply_eq.mpr rfl
  change (LinearMap.ker cayleyL1).liftQ cayleyL2 cayleyL_ker_le
    ((cayleyL1.quotKerEquivOfSurjective cayleyL1_surjective).symm (cayleyL1 c)) = cayleyL2 c
  rw [hsym]; rfl
private lemma cayleySpanMap_norm (x : Submodule.span ℂ (Set.range cayleyKer)) :
    ‖(cayleySpanMap x : HalfPlaneHardySpace)‖ = ‖(x : TauCeti.HardySpace)‖ := by
  obtain ⟨c, rfl⟩ := cayleyL1_surjective x; rw [cayleySpanMap_apply c]
  exact (norm_linearCombination_cayleyKer_eq c).symm
private noncomputable def cayleySpanEquiv :
    Submodule.span ℂ (Set.range cayleyKer) ≃ₗ[ℂ] Submodule.span ℂ (Set.range reproducingKernel) :=
  LinearEquiv.ofBijective cayleySpanMap
    ⟨fun x y hxy ↦ by
      apply sub_eq_zero.mp; rw [← norm_eq_zero]
      have h0' : ‖((x - y : Submodule.span ℂ (Set.range cayleyKer)) : TauCeti.HardySpace)‖ = 0 :=
        (cayleySpanMap_norm (x - y)).symm.trans (by rw [map_sub, hxy, sub_self]; simp)
      simpa using h0',
    fun y ↦ let ⟨c, hc⟩ := cayleyL2_surjective y; ⟨cayleyL1 c, (cayleySpanMap_apply c).trans hc⟩⟩
/-- The unitary Cayley isomorphism `V : TauCeti.HardySpace ≃ₗᵢ[ℂ] HalfPlaneHardySpace`, sending
`(√2 / (1 + star u)) • k_{(1 - u)/(1 + u)}` to `K_u`. -/
def cayleyEquiv : TauCeti.HardySpace ≃ₗᵢ[ℂ] HalfPlaneHardySpace :=
  LinearEquiv.extendOfIsometry cayleySpanEquiv (Submodule.span ℂ (Set.range cayleyKer)).subtype
    (Submodule.span ℂ (Set.range reproducingKernel)).subtype
    denseRange_span_cayleyKer denseRange_span_reproducingKernel cayleySpanMap_norm
private lemma cayleyEquiv_cayleyKer (u : openRightHalfPlane) :
    cayleyEquiv (cayleyKer u) = reproducingKernel u := by
  let x : Submodule.span ℂ (Set.range cayleyKer) := ⟨cayleyKer u, Submodule.subset_span ⟨u, rfl⟩⟩
  have h := LinearEquiv.extendOfIsometry_eq cayleySpanEquiv
    (Submodule.span ℂ (Set.range cayleyKer)).subtype
    (Submodule.span ℂ (Set.range reproducingKernel)).subtype
    denseRange_span_cayleyKer denseRange_span_reproducingKernel cayleySpanMap_norm x
  change cayleyEquiv (x : TauCeti.HardySpace) = (cayleySpanMap x : HalfPlaneHardySpace) at h
  have hx : x = cayleyL1 (Finsupp.single u 1) :=
    Subtype.ext (by simp [x, cayleyL1, Finsupp.linearCombination_single])
  rw [h, hx, cayleySpanMap_apply]; simp [cayleyL2, Finsupp.linearCombination_single]
@[simp] theorem halfPlaneFunction_cayleyEquiv (f : TauCeti.HardySpace) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    (cayleyEquiv f).halfPlaneFunction w =
      (Real.sqrt 2 : ℂ) / (1 + w) * f.diskFunction ((1 - w) / (1 + w)) := by
  let u : openRightHalfPlane := ⟨w, hw⟩
  rw [← inner_reproducingKernel u (cayleyEquiv f), ← cayleyEquiv_cayleyKer u,
    LinearIsometryEquiv.inner_map_map]; dsimp only [cayleyKer]
  rw [inner_smul_left, TauCeti.HardySpace.inner_reproducingKernel]; simp [u, cayleyPt]
@[simp] theorem diskFunction_cayleyEquiv_symm (g : HalfPlaneHardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (cayleyEquiv.symm g).diskFunction z =
      (Real.sqrt 2 : ℂ) / (1 + z) * g.halfPlaneFunction ((1 - z) / (1 + z)) := by
  have hw : (1 - z) / (1 + z) ∈ openRightHalfPlane := cayleyPt_mem_openRightHalfPlane hz
  have h := halfPlaneFunction_cayleyEquiv (cayleyEquiv.symm g) hw
  rw [cayleyEquiv.apply_symm_apply, show (1 - (1 - z) / (1 + z)) / (1 + (1 - z) / (1 + z)) = z from
    cayleyPt_cayleyPt (one_add_ne_zero_of_ball hz)] at h
  have h1z : 1 + z ≠ 0 := one_add_ne_zero_of_ball hz
  have h1w : 1 + (1 - z) / (1 + z) ≠ 0 := one_add_ne_zero_of_openRightHalfPlane hw
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp [Real.sqrt_eq_zero (zero_le_two)]
  have h2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hfac : (Real.sqrt 2 : ℂ) / (1 + (1 - z) / (1 + z)) = (1 + z) / (Real.sqrt 2 : ℂ) := by
    field_simp [h1z, h1w, hsqrt2]
    calc (Real.sqrt 2 : ℂ) ^ 2 = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) := sq _
      _ = 2 := h2
      _ = (1 + z) + (1 - z) := by ring
  rw [h, hfac]; field_simp [h1z, hsqrt2]
/-- `cayleyEquiv` intertwines `TauCeti.HardySpace.diskConj` with `HalfPlaneHardySpace.conj`. -/
theorem cayleyEquiv_diskConj (f : TauCeti.HardySpace) :
    cayleyEquiv (TauCeti.HardySpace.diskConj f) = conj (cayleyEquiv f) := by
  refine ext_halfPlaneFunction fun w hw ↦ ?_
  have hws : star w ∈ openRightHalfPlane := by simpa [mem_openRightHalfPlane_iff] using hw
  rw [halfPlaneFunction_cayleyEquiv _ hw, halfPlaneFunction_conj _ hw,
    halfPlaneFunction_cayleyEquiv _ hws,
    TauCeti.HardySpace.diskFunction_diskConj _ (by simpa [cayleyPt] using cayleyPt_mem_ball hw)]
  simp [star_div₀]
/-- `HalfPlaneHardySpace` is a separable topological space. -/
instance : TopologicalSpace.SeparableSpace HalfPlaneHardySpace :=
  have h1 : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have h2 : TopologicalSpace.SeparableSpace TauCeti.HardySpace :=
    TauCeti.hardyBasis.repr.symm.surjective.denseRange.separableSpace
      TauCeti.hardyBasis.repr.symm.continuous
  cayleyEquiv.surjective.denseRange.separableSpace cayleyEquiv.continuous
end HalfPlaneHardySpace
end Complex

/-! ### Composition Operators on `HalfPlaneHardySpace` -/

namespace Complex
namespace HalfPlaneHardySpace
/-- `IsCompositionOp φ T` holds when `T` acts on holomorphic representatives via pullback along
`φ`. -/
def IsCompositionOp (φ : ℂ → ℂ) (T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace) : Prop :=
  ∀ (f : HalfPlaneHardySpace) (w : ℂ), w ∈ openRightHalfPlane →
    (T f).halfPlaneFunction w = f.halfPlaneFunction (φ w)
theorem isCompositionOp_def (φ : ℂ → ℂ) (T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace) :
    IsCompositionOp φ T ↔ ∀ (f : HalfPlaneHardySpace) (w : ℂ), w ∈ openRightHalfPlane →
      (T f).halfPlaneFunction w = f.halfPlaneFunction (φ w) := by rfl
@[simp, grind =] theorem isCompositionOp_iff {φ : ℂ → ℂ}
    {T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace} :
    IsCompositionOp φ T ↔ ∀ (f : HalfPlaneHardySpace) (w : ℂ), w ∈ openRightHalfPlane →
      (T f).halfPlaneFunction w = f.halfPlaneFunction (φ w) := Iff.rfl
/-- `HasBoundedCompOp φ` asserts the existence of a bounded linear operator `T` on
`HalfPlaneHardySpace` satisfying `IsCompositionOp φ T`. -/
def HasBoundedCompOp (φ : ℂ → ℂ) : Prop :=
  ∃ T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace, IsCompositionOp φ T
theorem hasBoundedCompOp_def (φ : ℂ → ℂ) :
    HasBoundedCompOp φ ↔
      ∃ T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace, IsCompositionOp φ T := by rfl
@[simp, grind =] theorem hasBoundedCompOp_iff {φ : ℂ → ℂ} :
    HasBoundedCompOp φ ↔
      ∃ T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace, IsCompositionOp φ T := Iff.rfl
/-- Two bounded composition operators on `HalfPlaneHardySpace` with the same symbol coincide. -/
theorem eq_of_isCompositionOp {φ : ℂ → ℂ}
    {T₁ T₂ : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace}
    (h₁ : IsCompositionOp φ T₁) (h₂ : IsCompositionOp φ T₂) : T₁ = T₂ := by
  ext f : 1; exact ext_halfPlaneFunction fun w hw ↦ (h₁ f w hw).trans (h₂ f w hw).symm
/-- Canonical bounded composition operator attached to a symbol `φ` with `HasBoundedCompOp φ`. -/
def compOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp φ) :
    HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace := Classical.choose hφ
theorem isCompositionOp_compOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp φ) :
    IsCompositionOp φ (compOp hφ) := Classical.choose_spec hφ
theorem compOp_eq_of_isCompositionOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp φ)
    {T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace} (hT : IsCompositionOp φ T) :
    compOp hφ = T := eq_of_isCompositionOp (isCompositionOp_compOp hφ) hT
theorem halfPlaneFunction_compOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp φ)
    (f : HalfPlaneHardySpace) {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (compOp hφ f).halfPlaneFunction w = f.halfPlaneFunction (φ w) :=
  isCompositionOp_compOp hφ f w hw
/-- Adjoint action `T.adjoint (reproducingKernel u) = reproducingKernel ⟨φ u, _⟩` for `T = C_φ`. -/
theorem adjoint_compOp_reproducingKernel {φ : ℂ → ℂ}
    (hmaps : MapsTo φ openRightHalfPlane openRightHalfPlane)
    {T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace} (hT : IsCompositionOp φ T)
    (u : openRightHalfPlane) :
    ContinuousLinearMap.adjoint T (reproducingKernel u) =
      reproducingKernel ⟨φ u, hmaps u.2⟩ := by
  rw [eq_reproducingKernel_iff]; intro f
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel, hT f u u.2]
/-- The identity map `id` induces the identity operator `1` on `HalfPlaneHardySpace`. -/
theorem isCompositionOp_id :
    IsCompositionOp id (1 : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace) := fun _ _ _ ↦ rfl
theorem hasBoundedCompOp_id : HasBoundedCompOp id := ⟨1, isCompositionOp_id⟩
theorem isCompositionOp_comp {φ₁ φ₂ : ℂ → ℂ}
    {T₁ T₂ : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace}
    (hmaps : MapsTo φ₁ openRightHalfPlane openRightHalfPlane)
    (h₁ : IsCompositionOp φ₁ T₁) (h₂ : IsCompositionOp φ₂ T₂) :
    IsCompositionOp (φ₂ ∘ φ₁) (T₁.comp T₂) := fun f w hw ↦ by
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [h₁ (T₂ f) w hw, h₂ f (φ₁ w) (hmaps hw)]

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- `HalfPlaneHardySpace` is nontrivial, witnessed by `reproducingKernel ⟨1, _⟩ ≠ 0`. -/
instance : Nontrivial HalfPlaneHardySpace :=
  ⟨⟨reproducingKernel ⟨1, by simp⟩, 0, reproducingKernel_ne_zero _⟩⟩
private lemma memLp_vertShift_Ioi (b : ℝ) (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun t : ℝ ↦ exp (-I * (b : ℂ) * (t : ℂ)) * σ t) 2
      (volume.restrict (Ioi (0 : ℝ))) :=
  (Lp.memLp σ).mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    (Lp.aestronglyMeasurable σ)) (ae_of_all _ fun t ↦ by
    rw [norm_mul, show (-I * (b : ℂ) * (t : ℂ)) = ((-b * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul])
private noncomputable def l2IoiVertShift (b : ℝ) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) where
  toFun σ := (memLp_vertShift_Ioi b σ).toLp (fun t : ℝ ↦ exp (-I * (b : ℂ) * (t : ℂ)) * σ t)
  map_add' σ₁ σ₂ := by
    ext1; filter_upwards [(memLp_vertShift_Ioi b (σ₁ + σ₂)).coeFn_toLp, Lp.coeFn_add σ₁ σ₂,
      Lp.coeFn_add ((memLp_vertShift_Ioi b σ₁).toLp _) ((memLp_vertShift_Ioi b σ₂).toLp _),
      (memLp_vertShift_Ioi b σ₁).coeFn_toLp, (memLp_vertShift_Ioi b σ₂).coeFn_toLp] with
      t h1 h2 h3 h4 h5; rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5]
  map_smul' c σ := by
    ext1; simp only [RingHom.id_apply]
    filter_upwards [(memLp_vertShift_Ioi b (c • σ)).coeFn_toLp, Lp.coeFn_smul c σ,
      Lp.coeFn_smul c ((memLp_vertShift_Ioi b σ).toLp _),
      (memLp_vertShift_Ioi b σ).coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]; ring
  norm_map' σ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(memLp_vertShift_Ioi b σ).toLp (fun t : ℝ ↦ exp (-I * (b : ℂ) * (t : ℂ)) * σ t)‖ ^ 2 =
      ‖σ‖ ^ 2
    rw [← integral_norm_sq_eq_norm_toLp_sq (memLp_vertShift_Ioi b σ), ← integral_norm_sq_Lp σ]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    rw [norm_mul, show (-I * (b : ℂ) * (t : ℂ)) = ((-b * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
private lemma l2IoiVertShift_apply_ae (b : ℝ) (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (l2IoiVertShift b σ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ exp (-I * (b : ℂ) * (t : ℂ)) * σ t := (memLp_vertShift_Ioi b σ).coeFn_toLp
/-- Explicit unitary vertical-translation composition operator `f ↦ (w ↦ f (w + ib))` on
`HalfPlaneHardySpace`. -/
def vertShiftOp (b : ℝ) : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace :=
  (paleyWienerEquiv.toLinearIsometry.comp
    ((l2IoiVertShift b).comp paleyWienerEquiv.symm.toLinearIsometry)).toContinuousLinearMap
/-- `vertShiftOp b` acts as the composition operator with symbol `w ↦ w + I * b` on `ℂ_+`. -/
theorem isCompositionOp_vertShift (b : ℝ) :
    IsCompositionOp (fun w : ℂ ↦ w + I * (b : ℂ)) (vertShiftOp b) := by
  intro f w hw
  have hwb : w + I * (b : ℂ) ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]; simpa using mem_openRightHalfPlane_iff.mp hw
  have hsymm : paleyWienerEquiv.symm (vertShiftOp b f) =
      l2IoiVertShift b (paleyWienerEquiv.symm f) := by rw [vertShiftOp]; simp
  rw [halfPlaneFunction_of_mem _ hw, halfPlaneFunction_of_mem _ hwb, hsymm,
    congrFun (halfPlaneLaplace_congr_ae (l2IoiVertShift_apply_ae b (paleyWienerEquiv.symm f))) w,
    halfPlaneLaplace_def, halfPlaneLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show (exp (-I * (b : ℂ) * (t : ℂ)) * (paleyWienerEquiv.symm f : ℝ → ℂ) t) *
        exp (-w * (t : ℂ)) = (paleyWienerEquiv.symm f : ℝ → ℂ) t *
        (exp (-I * (b : ℂ) * (t : ℂ)) * exp (-w * (t : ℂ))) by ring, ← Complex.exp_add]
  exact congrArg (fun a : ℂ ↦ (paleyWienerEquiv.symm f : ℝ → ℂ) t * exp a) (by ring)
theorem hasBoundedCompOp_vertShift (b : ℝ) :
    HasBoundedCompOp (fun w : ℂ ↦ w + I * (b : ℂ)) := ⟨vertShiftOp b, isCompositionOp_vertShift b⟩
/-- The constant map `w ↦ 1` does not induce a bounded composition operator on `H²(ℂ_+)`. -/
theorem not_hasBoundedCompOp_const : ¬ HasBoundedCompOp (fun _ : ℂ ↦ (1 : ℂ)) := by
  rintro ⟨T, hT⟩
  let u1 : openRightHalfPlane := ⟨1, by simp⟩
  let f : HalfPlaneHardySpace := reproducingKernel u1
  have hval : ∀ x : ℝ, 0 < x → (T f).halfPlaneFunction (x : ℂ) = (2 : ℂ)⁻¹ := fun x hx ↦ by
    rw [hT f (x : ℂ) (by simpa [mem_openRightHalfPlane_iff] using hx),
      halfPlaneFunction_reproducingKernel _ (by simp)]
    norm_num [u1]
  have hle : ∀ x : ℝ, 0 < x → (2 : ℝ)⁻¹ ≤ ‖T f‖ / Real.sqrt (2 * x) := fun x hx ↦ by
    have h1 := (T f).norm_halfPlaneFunction_le (w := (x : ℂ))
      (by simpa [mem_openRightHalfPlane_iff] using hx)
    rw [hval x hx] at h1; simpa [norm_inv] using h1
  let R : ℝ := 2 * ‖T f‖ ^ 2 + 1
  have hcontra := hle R (by positivity)
  have hsqrt : 2 * ‖T f‖ < Real.sqrt (2 * R) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith [norm_nonneg (T f)]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hcontra; linarith
end HalfPlaneHardySpace
end Complex
