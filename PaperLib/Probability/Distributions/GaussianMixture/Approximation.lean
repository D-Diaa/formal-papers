/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Universal $L^q$ Approximation by Gaussian Mixtures

This module proves simultaneous $L^1 \cap L^q$ ($1 \le q < \infty$) universal density
approximation by finite multivariate Gaussian mixtures on `EuclideanSpace ℝ (Fin d)`, together
with single-exponent $L^q$ approximation, worked examples, and an $L^\infty$-sharpness
counterexample on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `ProbabilityTheory.exists_eLpNorm_one_and_q_sub_multivariateGaussianMixturePDFReal_lt`,
  `ProbabilityTheory.exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_lt`:
  simultaneous $L^1 \cap L^q$ and single-$L^q$ ($1 \le q < \infty$) universal approximation of
  nonnegative probability densities on `EuclideanSpace ℝ (Fin d)` by finite Gaussian mixtures with
  strictly positive weights and positive-definite covariances.
- `ProbabilityTheory.tentDensity`, `ProbabilityTheory.tentDensity_zero`,
  `ProbabilityTheory.tentDensity_approx_witness`:
  compactly supported piecewise-linear tent density on `EuclideanSpace ℝ (Fin 1)` and an
  explicit $L^1 \cap L^2$ Gaussian-mixture approximation example.
- `ProbabilityTheory.posHalfLineExpDensity`, `ProbabilityTheory.posHalfLineExpDensity_zero`,
  `ProbabilityTheory.posHalfLineExpDensity_approx_witness`:
  unbounded-support one-sided exponential density on `EuclideanSpace ℝ (Fin 1)` and an explicit
  $L^1 \cap L^2$ Gaussian-mixture approximation example.
- `ProbabilityTheory.bumpTrainDensity`, `ProbabilityTheory.bumpTrainDensity_zero`,
  `ProbabilityTheory.bumpTrainDensity_spikeCenter`,
  `ProbabilityTheory.le_eLpNorm_top_bumpTrainDensity_sub_multivariateGaussianMixturePDFReal`:
  continuous spike-train probability density on `EuclideanSpace ℝ (Fin 1)` demonstrating that
  finite Gaussian mixtures fail to approximate general continuous probability densities in
  $L^\infty$ (`q = ∞` sharpness).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Gaussian kernel, coordinate boxes, and cube partitions -/

section Helpers

private lemma posDef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix ι ι ℝ)).PosDef := by
  refine ⟨Matrix.isHermitian_one.smul (IsSelfAdjoint.all c), fun x hx ↦ ?_⟩
  simpa [Finsupp.sum, Finset.mul_sum, mul_assoc, mul_left_comm] using
    mul_pos hc ((Matrix.PosDef.one (n := ι) (R := ℝ)).2 hx)

private lemma smul_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv (by simp [smul_smul, hc])

private lemma integrable_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume := by
  have huniv : (volume.withDensity (multivariateGaussianPDF m S)) univ = 1 := by
    rw [← multivariateGaussian_eq_withDensity hS m]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  refine ⟨(measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (∫⁻ a, ‖multivariateGaussianPDFReal m S a‖ₑ ∂volume) =
      ∫⁻ a, multivariateGaussianPDF m S a ∂volume := lintegral_congr fun a ↦ by
    rw [Real.eNorm_eq_ofReal (multivariateGaussianPDFReal_nonneg m S a),
      multivariateGaussianPDF_def]
  rw [hcongr, huniv]; exact ENNReal.one_lt_top

private lemma integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal m S x = 1 := by
  have huniv : (volume.withDensity (multivariateGaussianPDF m S)) univ = 1 := by
    rw [← multivariateGaussian_eq_withDensity hS m]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))
    (measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable]
  simp only [multivariateGaussianPDF_def] at huniv
  rw [huniv, ENNReal.toReal_one]

private lemma multivariateGaussianPDFReal_sub_center {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x = multivariateGaussianPDFReal 0 S (x - m) := by
  simp [multivariateGaussianPDFReal_def]

private lemma memLp_of_integrable_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_int : Integrable g μ) {C : ℝ} (_hC : 0 ≤ C) (hbound : ∀ x, |g x| ≤ C)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) : MemLp g q μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq1
  have hr0 : 0 < q.toReal := zero_lt_one.trans_le hr
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hg_int.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hle : ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ ≤
      (ENNReal.ofReal C) ^ (q.toReal - 1) * ∫⁻ x, ‖g x‖ₑ ∂μ := by
    rw [← lintegral_const_mul'' _ hg_int.aestronglyMeasurable.eNorm]
    refine lintegral_mono fun x ↦ ?_
    rcases eq_or_ne (g x) 0 with hx0 | hx0
    · simp [hx0, hr0]
    · have h1 : ‖g x‖ₑ ≤ ENNReal.ofReal C := by
        simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hbound x)
      calc ‖g x‖ₑ ^ q.toReal
          = ‖g x‖ₑ ^ (q.toReal - 1) * ‖g x‖ₑ := by
              conv_lhs => rw [← sub_add_cancel q.toReal 1]
              rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hr) zero_le_one, ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal C) ^ (q.toReal - 1) * ‖g x‖ₑ := by gcongr
  exact (hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hr) ENNReal.ofReal_ne_top)
    hg_int.hasFiniteIntegral)).ne

private def isoGaussKernel (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multivariateGaussianPDFReal 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) y

private lemma isoGaussKernel_nonneg (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ isoGaussKernel d σ y := multivariateGaussianPDFReal_nonneg _ _ _

private lemma isoGaussKernel_le (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin d)) :
    isoGaussKernel d σ y ≤
      (2 * π) ^ (-(d : ℝ) / 2) *
        (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) := by
  rw [isoGaussKernel, multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero]
  have hS : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := posDef_smul_one (sq_pos_of_pos hσ)
  have hinv : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := smul_one_inv (sq_pos_of_pos hσ).ne'
  have hinner : 0 ≤ ⟪y, (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin y⟫ := by
    rw [hinv, map_smul, show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id by
      ext x i; simp]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    positivity
  have hexp : Real.exp (-⟪y, (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin y⟫ / 2)
      ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcoeff : 0 ≤ (2 * π) ^ (-(d : ℝ) / 2) *
      (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) := by
    have := hS.det_pos; positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hcoeff

private lemma continuous_isoGaussKernel (d : ℕ) (σ : ℝ) : Continuous (isoGaussKernel d σ) := by
  have heq : isoGaussKernel d σ = fun y ↦ (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
      (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪y - 0,
        (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (y - 0)⟫ / 2) := by
    ext y; rw [isoGaussKernel, multivariateGaussianPDFReal_def]
  rw [heq]; fun_prop

private lemma measurable_isoGaussKernel (d : ℕ) (σ : ℝ) : Measurable (isoGaussKernel d σ) :=
  (continuous_isoGaussKernel d σ).measurable

private lemma integrable_isoGaussKernel (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (isoGaussKernel d σ) volume :=
  integrable_multivariateGaussianPDFReal 0 (posDef_smul_one (sq_pos_of_pos hσ))

private lemma integral_isoGaussKernel (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ y, isoGaussKernel d σ y = 1 :=
  integral_multivariateGaussianPDFReal_eq_one 0 (posDef_smul_one (sq_pos_of_pos hσ))

private lemma memLp_isoGaussKernel (d : ℕ) {σ : ℝ} (hσ : 0 < σ) {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) : MemLp (isoGaussKernel d σ) q volume := by
  let C : ℝ := (2 * π) ^ (-(d : ℝ) / 2) *
    (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2)
  have hC : 0 ≤ C := by
    have := (posDef_smul_one (ι := Fin d) (sq_pos_of_pos hσ)).det_pos; positivity
  refine memLp_of_integrable_of_bound (integrable_isoGaussKernel d hσ) hC (fun y ↦ ?_) hq1 hqtop
  rw [abs_of_nonneg (isoGaussKernel_nonneg d σ y)]; exact isoGaussKernel_le d hσ y

private lemma isoGaussKernel_tail_le (d : ℕ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | δ ≤ ‖y‖},
        ENNReal.ofReal (isoGaussKernel d σ y) ∂volume ≤
      ENNReal.ofReal ((σ / δ) *
        ∫ z, ‖z‖ ∂(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let Sσ := σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hSσ : Sσ.PosDef := posDef_smul_one (sq_pos_of_pos hσ)
  have hmeas_set : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | δ ≤ ‖y‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hwith : ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | δ ≤ ‖y‖},
      ENNReal.ofReal (isoGaussKernel d σ y) ∂volume =
      (multivariateGaussian 0 Sσ) {y | δ ≤ ‖y‖} := by
    rw [multivariateGaussian_eq_withDensity hSσ 0, withDensity_apply _ hmeas_set]
    simp only [isoGaussKernel, multivariateGaussianPDF_def, Sσ]
  have hmap : (multivariateGaussian 0 Sσ) {y | δ ≤ ‖y‖} =
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) {z | δ / σ ≤ ‖z‖} := by
    have hsmul := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      Matrix.PosSemidef.one 0 σ
    simp only [smul_zero, add_zero, zero_add] at hsmul
    rw [← hsmul, Measure.map_apply (by fun_prop) hmeas_set]
    congr 1; ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hσ.le]
    exact (div_le_iff₀' hσ).symm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
    (f := fun z ↦ ‖z‖) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 1)).norm (δ / σ)
  have hbound_real : (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).real
      {z | δ / σ ≤ ‖z‖} ≤
      (σ / δ) * ∫ z, ‖z‖ ∂(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    calc (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).real {z | δ / σ ≤ ‖z‖}
        ≤ (∫ z, ‖z‖ ∂(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))) / (δ / σ) :=
          (le_div_iff₀' (div_pos hδ hσ)).mpr hmarkov
      _ = (σ / δ) * ∫ z, ‖z‖ ∂(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
          field_simp [hδ.ne', hσ.ne']
  rw [hwith, hmap, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hbound_real

private lemma eLpNorm_integral_le_lintegral_eLpNorm {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {H : α → β → ℝ}
    (hG : AEStronglyMeasurable (fun x ↦ ∫ y, H x y ∂ν) μ)
    (hH : Measurable (Function.uncurry H))
    (hHx : ∀ y, AEStronglyMeasurable (fun x ↦ H x y) μ) :
    eLpNorm (fun x ↦ ∫ y, H x y ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ H x y) p μ ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hG]
  calc (∫⁻ x, ‖∫ y, H x y ∂ν‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ y, ‖H x y‖ₑ ∂ν) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
          gcongr with x; exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, (∫⁻ x, ‖H x y‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂ν :=
        TauCeti.lintegral_Lp_lintegral_le hH.eNorm.aemeasurable hr
    _ = ∫⁻ y, eLpNorm (fun x ↦ H x y) p μ ∂ν := lintegral_congr fun y ↦
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hHx y)).symm

private def coordBox (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (-R) R)

private lemma mem_coordBox_iff {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ coordBox d R ↔ ∀ i : Fin d, x i ∈ Set.Ico (-R) R :=
  ⟨fun ⟨_, hv, h⟩ i ↦ h ▸ hv i (Set.mem_univ i), fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩⟩

private lemma measurableSet_coordBox (d : ℕ) (R : ℝ) : MeasurableSet (coordBox d R) := by
  rw [show coordBox d R =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ico (-R) R by
    ext x; simp [mem_coordBox_iff]]
  exact MeasurableSet.iInter fun _ ↦ measurableSet_Ico.preimage (by fun_prop)

private def subInterval (R : ℝ) (M : ℕ) (j : Fin M) : Set ℝ :=
  Set.Ico (-R + (j : ℝ) * (2 * R / M)) (-R + ((j : ℝ) + 1) * (2 * R / M))

private def subCube (d : ℕ) (R : ℝ) (M : ℕ) (α : Fin d → Fin M) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 '' (Set.pi Set.univ fun i : Fin d ↦ subInterval R M (α i))

private lemma mem_subCube_iff {d : ℕ} {R : ℝ} {M : ℕ} {α : Fin d → Fin M}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ subCube d R M α ↔ ∀ i : Fin d, x i ∈ subInterval R M (α i) :=
  ⟨fun ⟨_, hv, h⟩ i ↦ h ▸ hv i (Set.mem_univ i), fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩⟩

private lemma measurableSet_subCube (d : ℕ) (R : ℝ) (M : ℕ) (α : Fin d → Fin M) :
    MeasurableSet (subCube d R M α) := by
  rw [show subCube d R M α =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' subInterval R M (α i) by
    ext x; simp [mem_subCube_iff]]
  exact MeasurableSet.iInter fun _ ↦ measurableSet_Ico.preimage (by fun_prop)

private lemma pairwise_disjoint_subCube (d : ℕ) {R : ℝ} (hR : 0 < R) (M : ℕ) :
    Pairwise (Function.onFun Disjoint (subCube d R M)) := by
  intro α β hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hxα hxβ
  have hdiff : ∃ i, α i ≠ β i := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hdiff
  have hxa := (mem_subCube_iff.mp hxα) i
  have hxb := (mem_subCube_iff.mp hxβ) i
  have hstep : 0 ≤ 2 * R / M := by positivity
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have h1 : (α i : ℝ) + 1 ≤ (β i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h2 : -R + ((α i : ℝ) + 1) * (2 * R / M) ≤ -R + (β i : ℝ) * (2 * R / M) := by nlinarith
    linarith [hxa.2, hxb.1]
  · have h1 : (β i : ℝ) + 1 ≤ (α i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have h2 : -R + ((β i : ℝ) + 1) * (2 * R / M) ≤ -R + (α i : ℝ) * (2 * R / M) := by nlinarith
    linarith [hxa.1, hxb.2]

private lemma iUnion_subCube_eq_coordBox (d : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) :
    (⋃ α : Fin d → Fin M, subCube d R M α) = coordBox d R := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstep : 0 < 2 * R / M := div_pos (mul_pos two_pos hR) hMpos
  ext x
  simp only [Set.mem_iUnion, mem_subCube_iff, mem_coordBox_iff]
  constructor
  · rintro ⟨α, hα⟩ i
    obtain ⟨hlo, hhi⟩ := hα i
    have h0 : (0 : ℝ) ≤ (α i : ℝ) := Nat.cast_nonneg _
    have h1 : (α i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (α i).isLt
    have hlo' : -R ≤ -R + (α i : ℝ) * (2 * R / M) := by nlinarith
    have hhi' : -R + ((α i : ℝ) + 1) * (2 * R / M) ≤ R := by
      calc -R + ((α i : ℝ) + 1) * (2 * R / M) ≤ -R + (M : ℝ) * (2 * R / M) := by nlinarith
        _ = R := by field_simp; ring
    exact ⟨hlo'.trans hlo, hhi.trans_le hhi'⟩
  · intro hx
    have hex : ∀ i : Fin d, ∃ j : Fin M, x i ∈ subInterval R M j := fun i ↦ by
      obtain ⟨hlo, hhi⟩ := hx i
      have h0 : 0 ≤ (x i + R) / (2 * R / M) := div_nonneg (by linarith) hstep.le
      have hlt : (x i + R) / (2 * R / M) < M := by
        rw [div_lt_iff₀ hstep]
        have hEq : (M : ℝ) * (2 * R / M) = 2 * R := by field_simp
        linarith
      let k := Nat.floor ((x i + R) / (2 * R / M))
      refine ⟨⟨k, (Nat.floor_lt h0).mpr hlt⟩, ?_⟩
      have hk_le : (k : ℝ) ≤ (x i + R) / (2 * R / M) := Nat.floor_le h0
      have hlt_succ : (x i + R) / (2 * R / M) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hstep] at hk_le; rw [div_lt_iff₀ hstep] at hlt_succ
      exact ⟨by linarith, by linarith⟩
    exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩

private def cubeCenter (d : ℕ) (R : ℝ) (M : ℕ) (α : Fin d → Fin M) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ -R + ((α i : ℝ) + 1 / 2) * (2 * R / M)

private lemma norm_cubeCenter_sub_le {d : ℕ} {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    {α : Fin d → Fin M} {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ subCube d R M α) :
    ‖cubeCenter d R M α - y‖ ≤ √(d : ℝ) * R / M := by
  have hstep : 0 < 2 * R / M := div_pos (mul_pos two_pos hR) (Nat.cast_pos.mpr hM)
  have hcoord : ∀ i : Fin d, ‖(cubeCenter d R M α - y) i‖ ≤ R / M := fun i ↦ by
    obtain ⟨hlo, hhi⟩ := (mem_subCube_iff.mp hy) i
    simp only [PiLp.sub_apply, cubeCenter, Real.norm_eq_abs]
    rw [abs_le]
    have hhalf : (1 / 2 : ℝ) * (2 * R / M) = R / M := by ring
    exact ⟨by linarith, by linarith⟩
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(cubeCenter d R M α - y) i‖ ^ 2 ≤ (d : ℝ) * (R / M) ^ 2 := by
    calc ∑ i : Fin d, ‖(cubeCenter d R M α - y) i‖ ^ 2
        ≤ ∑ _ : Fin d, (R / M) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * (R / M) ^ 2 := by simp
  calc √(∑ i : Fin d, ‖(cubeCenter d R M α - y) i‖ ^ 2)
      ≤ √((d : ℝ) * (R / M) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * (R / M) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    _ = √(d : ℝ) * R / M := by ring

end Helpers

/-! ### 2. Simultaneous $L^1 \cap L^q$ universal approximation -/

section UniversalApproximation

private lemma exists_trunc_renorm_approx {d : ℕ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    {ε₁ εq : ℝ} (hε₁ : 0 < ε₁) (hεq : 0 < εq) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : Integrable f volume) (hf_memLp : MemLp f q volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) (hf_integral : ∫ x, f x = 1) :
    ∃ (R : ℝ) (_ : 0 < R) (fR : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable fR ∧ (∀ x, 0 ≤ fR x) ∧ (∀ x, x ∉ coordBox d R → fR x = 0) ∧
      Integrable fR volume ∧ MemLp fR q volume ∧ (∫ x, fR x = 1) ∧
      eLpNorm (fun x ↦ f x - fR x) 1 volume < ENNReal.ofReal (ε₁ / 3) ∧
      eLpNorm (fun x ↦ f x - fR x) q volume < ENNReal.ofReal (εq / 3) := by
  let fm : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (hf_int.aestronglyMeasurable.mk f x) 0
  have hfm_meas : Measurable fm :=
    (hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const
  have hfm_nn : ∀ x, 0 ≤ fm x := fun _ ↦ le_max_right _ _
  have hfm_ae : f =ᵐ[volume] fm := by
    filter_upwards [hf_int.aestronglyMeasurable.ae_eq_mk, hf_nonneg] with x hx hnn
    exact hx.trans (max_eq_left (hx ▸ hnn)).symm
  have hfm_int : Integrable fm volume := hf_int.congr hfm_ae
  have hfm_memLp : MemLp fm q volume := hf_memLp.ae_eq hfm_ae
  have hfm_integral : ∫ x, fm x = 1 := (integral_congr_ae hfm_ae).symm.trans hf_integral
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (coordBox d ((n : ℝ) + 1)).indicator fm
  have hg_meas (n : ℕ) : Measurable (g n) := hfm_meas.indicator (measurableSet_coordBox d _)
  have hg_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ g n x) atTop (𝓝 (fm x)) := ae_of_all _ fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hx_box : x ∈ coordBox d ((n : ℝ) + 1) := by
      rw [mem_coordBox_iff]; intro i
      have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact (abs_lt.mp (hi.trans_lt (hN.trans_le (by linarith)))).imp le_of_lt id
    exact (Set.indicator_of_mem hx_box fm).symm
  have hg_bound (n : ℕ) : ∀ᵐ x ∂volume, ‖g n x - fm x‖ₑ ≤ (1 : ℝ≥0) * ‖fm x‖ₑ :=
    ae_of_all _ fun x ↦ by
      simp only [g, ENNReal.coe_one, one_mul]
      by_cases hx : x ∈ coordBox d ((n : ℝ) + 1) <;> simp [hx]
  have htend1 : Tendsto (fun n ↦ eLpNorm (g n - fm) 1 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.one_ne_top
      (Filter.Eventually.of_forall fun n ↦ (hg_meas n).aestronglyMeasurable)
      (memLp_one_iff_integrable.mpr hfm_int) (Filter.Eventually.of_forall hg_bound) hg_lim
  have htendq : Tendsto (fun n ↦ eLpNorm (g n - fm) q volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hqtop
      (Filter.Eventually.of_forall fun n ↦ (hg_meas n).aestronglyMeasurable)
      hfm_memLp (Filter.Eventually.of_forall hg_bound) hg_lim
  have hg_int (n : ℕ) : Integrable (g n) volume := hfm_int.indicator (measurableSet_coordBox d _)
  have hint_tend : Tendsto (fun n ↦ ∫ x, g n x) atTop (𝓝 1) := by
    rw [← hfm_integral]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖fm x‖)
      (Filter.Eventually.of_forall fun n ↦ (hg_meas n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_) hfm_int.norm hg_lim
    by_cases hx : x ∈ coordBox d ((n : ℝ) + 1) <;> simp [g, hx]
  have h0_inv : Tendsto (fun n ↦ ‖1 - (∫ x, g n x)⁻¹‖ₑ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ (1 : ℝ) - (∫ x, g n x)⁻¹) atTop (𝓝 ((1 : ℝ) - 1⁻¹)) :=
      tendsto_const_nhds.sub (hint_tend.inv₀ one_ne_zero)
    rw [inv_one, sub_self] at hsub; simpa using hsub.eNorm
  have hscale_1 : Tendsto (fun n ↦ ‖1 - (∫ x, g n x)⁻¹‖ₑ * eLpNorm fm 1 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h0_inv
      (Or.inr (memLp_one_iff_integrable.mpr hfm_int).ne)
  have hscale_q : Tendsto (fun n ↦ ‖1 - (∫ x, g n x)⁻¹‖ₑ * eLpNorm fm q volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h0_inv (Or.inr hfm_memLp.ne)
  have hev_pos := hint_tend.eventually (Ioi_mem_nhds zero_lt_one)
  have hev_g1 := htend1.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε₁ / 6)))
  have hev_gq := htendq.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < εq / 6)))
  have hev_s1 := hscale_1.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε₁ / 6)))
  have hev_sq := hscale_q.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < εq / 6)))
  obtain ⟨n, hn_pos, hn_g1, hn_gq, hn_s1, hn_sq⟩ :=
    (hev_pos.and (hev_g1.and (hev_gq.and (hev_s1.and hev_sq)))).exists
  set R : ℝ := (n : ℝ) + 1
  set c : ℝ := (∫ x, g n x)⁻¹
  set fR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c * g n x
  have hR_pos : 0 < R := by positivity
  have hc_pos : 0 < c := inv_pos.mpr hn_pos
  have hfR_meas : Measurable fR := measurable_const.mul (hg_meas n)
  have hfR_nn : ∀ x, 0 ≤ fR x := fun x ↦
    mul_nonneg hc_pos.le (Set.indicator_nonneg (fun y _ ↦ hfm_nn y) x)
  have hfR_zero : ∀ x, x ∉ coordBox d R → fR x = 0 := fun x hx ↦ by
    simp [fR, g, R, Set.indicator_of_notMem hx]
  have hfR_int : Integrable fR volume := (hg_int n).const_mul c
  have hg_memLp : MemLp (g n) q volume :=
    hfm_memLp.mono' (hg_meas n).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ coordBox d R
      · simp [g, R, hx, abs_of_nonneg (hfm_nn x)]
      · simp [g, R, hx, hfm_nn x])
  have hfR_memLp : MemLp fR q volume := hg_memLp.const_smul c
  have hfR_integral : ∫ x, fR x = 1 := by
    simp only [fR, integral_const_mul]; exact inv_mul_cancel₀ hn_pos.ne'
  have herr_bound (p : ℝ≥0∞) (hp1 : 1 ≤ p) :
      eLpNorm (fun x ↦ f x - fR x) p volume ≤
        eLpNorm (g n - fm) p volume + ‖1 - c‖ₑ * eLpNorm fm p volume := by
    have hae : (fun x ↦ f x - fR x) =ᵐ[volume] fun x ↦ (fm x - g n x) + (1 - c) * g n x := by
      filter_upwards [hfm_ae] with x hx; rw [hx]; simp only [fR]; ring
    rw [eLpNorm_congr_ae hae, show (fun x ↦ (fm x - g n x) + (1 - c) * g n x) =
        (fun x ↦ fm x - g n x) + (1 - c) • g n from rfl]
    refine (eLpNorm_add_le hp1).trans ?_
    have hsub_eq : eLpNorm (fun x ↦ fm x - g n x) p volume = eLpNorm (g n - fm) p volume := by
      change eLpNorm (fm - g n) p volume = eLpNorm (g n - fm) p volume
      simpa only [neg_sub] using eLpNorm_neg (f := g n - fm) (p := p) (μ := volume)
    have hgn_le : eLpNorm (g n) p volume ≤ eLpNorm fm p volume :=
      eLpNorm_mono_eNorm (hg_meas n).aestronglyMeasurable fun x ↦ by
        by_cases hx : x ∈ coordBox d R <;> simp [g, R, hx]
    rw [hsub_eq, eLpNorm_const_smul]; gcongr
  have h1_lt : eLpNorm (fun x ↦ f x - fR x) 1 volume < ENNReal.ofReal (ε₁ / 3) := by
    calc eLpNorm (fun x ↦ f x - fR x) 1 volume
        ≤ eLpNorm (g n - fm) 1 volume + ‖1 - c‖ₑ * eLpNorm fm 1 volume := herr_bound 1 le_rfl
      _ < ENNReal.ofReal (ε₁ / 6) + ENNReal.ofReal (ε₁ / 6) := ENNReal.add_lt_add hn_g1 hn_s1
      _ = ENNReal.ofReal (ε₁ / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hq_lt : eLpNorm (fun x ↦ f x - fR x) q volume < ENNReal.ofReal (εq / 3) := by
    calc eLpNorm (fun x ↦ f x - fR x) q volume
        ≤ eLpNorm (g n - fm) q volume + ‖1 - c‖ₑ * eLpNorm fm q volume := herr_bound q hq1
      _ < ENNReal.ofReal (εq / 6) + ENNReal.ofReal (εq / 6) := ENNReal.add_lt_add hn_gq hn_sq
      _ = ENNReal.ofReal (εq / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  exact ⟨R, hR_pos, fR, hfR_meas, hfR_nn, hfR_zero, hfR_int, hfR_memLp, hfR_integral,
    h1_lt, hq_lt⟩

private lemma eLpNorm_lintegral_isoGauss_sub_le {d : ℕ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    {fR : EuclideanSpace ℝ (Fin d) → ℝ} (hfR_meas : Measurable fR) (hfR_nn : ∀ x, 0 ≤ fR x)
    (hfR_int : Integrable fR volume) (hfR_memLp : MemLp fR q volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ {σ : ℝ}, 0 < σ → σ ≤ σ₀ →
      eLpNorm (fun x ↦ (∫ y, isoGaussKernel d σ (x - y) * fR y) - fR x) q volume <
        ENNReal.ofReal ε := by
  have hmem : {h : EuclideanSpace ℝ (Fin d) |
      eLpNorm (fun x ↦ fR (x + h) - fR x) q volume < ENNReal.ofReal (ε / 2)} ∈ nhds 0 :=
    (hfR_memLp.tendsto_eLpNorm_comp_add_sub hq1 hqtop)
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.mem_nhds_iff.mp hmem
  let C₁ : ℝ := ∫ z, ‖z‖ ∂(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let L : ℝ := (2 * eLpNorm fR q volume).toReal + 1
  have hL_pos : 0 < L := by positivity
  have h2f_le_L : 2 * eLpNorm fR q volume ≤ ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) hfR_memLp.ne)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let σ₀ : ℝ := (ε / 4) * δ / (L * (C₁ + 1))
  refine ⟨σ₀, by positivity, fun {σ} hσ hσle ↦ ?_⟩
  let Sσ := σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hSσ : Sσ.PosDef := posDef_smul_one (sq_pos_of_pos hσ)
  let Cσ : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * Sσ.det ^ (-(1 : ℝ) / 2)
  have hCσ_nn : 0 ≤ Cσ := by have := hSσ.det_pos; positivity
  let gσ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, isoGaussKernel d σ (x - y) * fR y
  have hgσ_cont : Continuous gσ := by
    refine continuous_of_dominated (bound := fun y ↦ Cσ * fR y)
      (fun x ↦ (((measurable_isoGaussKernel d σ).comp (measurable_const.sub measurable_id)).mul
        hfR_meas).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun y ↦ ?_) (hfR_int.const_mul Cσ)
      (ae_of_all _ fun y ↦ ((continuous_isoGaussKernel d σ).comp
        (continuous_id.sub continuous_const)).mul continuous_const)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (isoGaussKernel_nonneg d σ _),
      abs_of_nonneg (hfR_nn y)]
    exact mul_le_mul_of_nonneg_right (isoGaussKernel_le d hσ _) (hfR_nn y)
  have hgσ_eq (x : EuclideanSpace ℝ (Fin d)) :
      gσ x - fR x = ∫ u, isoGaussKernel d σ u * (fR (x - u) - fR x) := by
    have h1 : gσ x = ∫ u, isoGaussKernel d σ u * fR (x - u) := by
      change ∫ y, isoGaussKernel d σ (x - y) * fR y = _
      rw [show (fun y ↦ isoGaussKernel d σ (x - y) * fR y) =
          fun y ↦ (fun u ↦ isoGaussKernel d σ u * fR (x - u)) (x - y) by ext y; simp]
      exact integral_sub_left_eq_self (fun u ↦ isoGaussKernel d σ u * fR (x - u)) volume x
    have h2 : fR x = ∫ u, isoGaussKernel d σ u * fR x := by
      rw [integral_mul_const, integral_isoGaussKernel d hσ, one_mul]
    have hi1 : Integrable (fun u ↦ isoGaussKernel d σ u * fR (x - u)) volume := by
      have hint_sub : Integrable (fun u ↦ fR (x - u)) volume :=
        (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hfR_int
      refine (hint_sub.const_mul Cσ).mono
        (((measurable_isoGaussKernel d σ).mul
          (hfR_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (isoGaussKernel_nonneg d σ u), abs_of_nonneg (hfR_nn _),
        abs_of_nonneg (mul_nonneg hCσ_nn (hfR_nn _))]
      exact mul_le_mul_of_nonneg_right (isoGaussKernel_le d hσ u) (hfR_nn _)
    conv_lhs => rw [h1, h2]
    rw [← integral_sub hi1 ((integrable_isoGaussKernel d hσ).mul_const _)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x u ↦ isoGaussKernel d σ u * (fR (x - u) - fR x)
  have hH_meas : Measurable (Function.uncurry H) :=
    ((measurable_isoGaussKernel d σ).comp measurable_snd).mul
      ((hfR_meas.comp measurable_sub).sub (hfR_meas.comp measurable_fst))
  have hHx (u : EuclideanSpace ℝ (Fin d)) : AEStronglyMeasurable (fun x ↦ H x u) volume :=
    ((measurable_const.mul
      ((hfR_meas.comp (measurable_id.sub measurable_const)).sub hfR_meas))).aestronglyMeasurable
  have hmink : eLpNorm (fun x ↦ gσ x - fR x) q volume ≤
      ∫⁻ u, ENNReal.ofReal (isoGaussKernel d σ u) *
        eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ∂volume := by
    have heq : (fun x ↦ gσ x - fR x) = fun x ↦ ∫ u, H x u := funext hgσ_eq
    rw [heq]
    refine (eLpNorm_integral_le_lintegral_eLpNorm hq1 hqtop
      (heq ▸ (hgσ_cont.aestronglyMeasurable.sub hfR_meas.aestronglyMeasurable))
      hH_meas hHx).trans_eq (lintegral_congr fun u ↦ ?_)
    rw [show (fun x ↦ H x u) = isoGaussKernel d σ u • (fun x ↦ fR (x - u) - fR x) from rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal (isoGaussKernel_nonneg d σ u)]
  let B := {u : EuclideanSpace ℝ (Fin d) | ‖u‖ < δ}
  have hB : MeasurableSet B := measurableSet_lt continuous_norm.measurable measurable_const
  have hker_int : ∫⁻ u, ENNReal.ofReal (isoGaussKernel d σ u) ∂volume = 1 := by
    have huniv : (volume.withDensity (multivariateGaussianPDF 0 Sσ)) univ = 1 := by
      rw [← multivariateGaussian_eq_withDensity hSσ 0]; exact measure_univ
    simpa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      multivariateGaussianPDF_def, isoGaussKernel, Sσ] using huniv
  have hnear : ∫⁻ u in B, ENNReal.ofReal (isoGaussKernel d σ u) *
      eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ∂volume ≤ ENNReal.ofReal (ε / 2) := by
    have h1 : ∀ u ∈ B, eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ≤ ENNReal.ofReal (ε / 2) := by
      intro u hu
      have hmemu : -u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
        simpa [Metric.mem_ball, dist_zero_right, norm_neg] using (show ‖u‖ < δ from hu)
      rw [show (fun x ↦ fR (x - u) - fR x) = fun x ↦ fR (x + -u) - fR x by
        funext x; rw [sub_eq_add_neg x u]]
      exact (hδ_bound hmemu).le
    calc ∫⁻ u in B, ENNReal.ofReal (isoGaussKernel d σ u) *
          eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ∂volume
        ≤ ∫⁻ u in B, ENNReal.ofReal (isoGaussKernel d σ u) * ENNReal.ofReal (ε / 2) ∂volume :=
          setLIntegral_mono_ae' hB (ae_of_all _ fun u hu ↦ by gcongr; exact h1 u hu)
      _ = (∫⁻ u in B, ENNReal.ofReal (isoGaussKernel d σ u) ∂volume) * ENNReal.ofReal (ε / 2) :=
          lintegral_mul_const _ ((continuous_isoGaussKernel d σ).measurable.ennreal_ofReal)
      _ ≤ 1 * ENNReal.ofReal (ε / 2) := by
          gcongr; exact (setLIntegral_le_lintegral _ _).trans_eq hker_int
      _ = ENNReal.ofReal (ε / 2) := one_mul _
  have hfar : ∫⁻ u in Bᶜ, ENNReal.ofReal (isoGaussKernel d σ u) *
      eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ∂volume < ENNReal.ofReal (ε / 2) := by
    have h2 : ∀ u, eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ≤ ENNReal.ofReal L := fun u ↦ by
      rw [show (fun x ↦ fR (x - u) - fR x) = fun x ↦ fR (x + -u) - fR x by
        funext x; rw [sub_eq_add_neg x u]]
      exact (eLpNorm_comp_add_sub_le_two_mul hfR_meas.aestronglyMeasurable hq1 (-u)).trans h2f_le_L
    have htail_lt : (∫⁻ u in Bᶜ, ENNReal.ofReal (isoGaussKernel d σ u) ∂volume) *
        ENNReal.ofReal L < ENNReal.ofReal (ε / 2) := by
      have hBc : Bᶜ = {u : EuclideanSpace ℝ (Fin d) | δ ≤ ‖u‖} := by ext u; simp [B]
      have htail := hBc ▸ isoGaussKernel_tail_le d hσ hδ
      have hmul : ((σ / δ) * C₁) * L < ε / 2 := by
        have hle1 : σ * C₁ ≤ σ₀ * C₁ := mul_le_mul_of_nonneg_right hσle hC₁_nn
        have hle2 : (σ / δ) * C₁ * L ≤ (σ₀ / δ) * C₁ * L := by
          calc (σ / δ) * C₁ * L = (σ * C₁) * (L / δ) := by ring
            _ ≤ (σ₀ * C₁) * (L / δ) := mul_le_mul_of_nonneg_right hle1 (by positivity)
            _ = (σ₀ / δ) * C₁ * L := by ring
        have hσ₀_eval : (σ₀ / δ) * C₁ * L = (ε / 4) * (C₁ / (C₁ + 1)) := by
          dsimp only [σ₀]; field_simp [hδ.ne', hL_pos.ne']
        have hfrac : C₁ / (C₁ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hquarter : (ε / 4) * (C₁ / (C₁ + 1)) ≤ ε / 4 := by
          simpa using mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ ε / 4)
        linarith
      calc (∫⁻ u in Bᶜ, ENNReal.ofReal (isoGaussKernel d σ u) ∂volume) * ENNReal.ofReal L
          ≤ ENNReal.ofReal ((σ / δ) * C₁) * ENNReal.ofReal L := by gcongr
        _ = ENNReal.ofReal (((σ / δ) * C₁) * L) := (ENNReal.ofReal_mul (by positivity)).symm
        _ < ENNReal.ofReal (ε / 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hmul
    calc ∫⁻ u in Bᶜ, ENNReal.ofReal (isoGaussKernel d σ u) *
          eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ∂volume
        ≤ ∫⁻ u in Bᶜ, ENNReal.ofReal (isoGaussKernel d σ u) * ENNReal.ofReal L ∂volume :=
          setLIntegral_mono_ae' hB.compl (ae_of_all _ fun u _ ↦ by gcongr; exact h2 u)
      _ = (∫⁻ u in Bᶜ, ENNReal.ofReal (isoGaussKernel d σ u) ∂volume) * ENNReal.ofReal L :=
          lintegral_mul_const _ ((continuous_isoGaussKernel d σ).measurable.ennreal_ofReal)
      _ < ENNReal.ofReal (ε / 2) := htail_lt
  calc eLpNorm (fun x ↦ gσ x - fR x) q volume
      ≤ ∫⁻ u, ENNReal.ofReal (isoGaussKernel d σ u) *
          eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ∂volume := hmink
    _ = (∫⁻ u in B, ENNReal.ofReal (isoGaussKernel d σ u) *
          eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ∂volume) +
        (∫⁻ u in Bᶜ, ENNReal.ofReal (isoGaussKernel d σ u) *
          eLpNorm (fun x ↦ fR (x - u) - fR x) q volume ∂volume) := (lintegral_add_compl _ hB).symm
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnear) hnear hfar
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma eLpNorm_convolution_sub_cubeSum_lt {d : ℕ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) {fR : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfR_meas : Measurable fR) (hfR_nn : ∀ x, 0 ≤ fR x)
    (hfR_zero : ∀ x, x ∉ coordBox d R → fR x = 0)
    (hfR_int : Integrable fR volume) (hfR_integral : ∫ x, fR x = 1)
    {ε₁ εq : ℝ} (hε₁ : 0 < ε₁) (hεq : 0 < εq) :
    ∃ (M : ℕ) (_ : 0 < M),
      eLpNorm (fun x ↦ (∫ y, isoGaussKernel d σ (x - y) * fR y) -
        ∑ α : Fin d → Fin M, (∫ y in subCube d R M α, fR y) *
          isoGaussKernel d σ (x - cubeCenter d R M α)) 1 volume < ENNReal.ofReal (ε₁ / 3) ∧
      eLpNorm (fun x ↦ (∫ y, isoGaussKernel d σ (x - y) * fR y) -
        ∑ α : Fin d → Fin M, (∫ y in subCube d R M α, fR y) *
          isoGaussKernel d σ (x - cubeCenter d R M α)) q volume < ENNReal.ofReal (εq / 3) := by
  have hker1 : MemLp (isoGaussKernel d σ) 1 volume :=
    memLp_isoGaussKernel d hσ le_rfl ENNReal.one_ne_top
  have hkerq : MemLp (isoGaussKernel d σ) q volume := memLp_isoGaussKernel d hσ hq1 hqtop
  have hmem1 := (hker1.tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top)
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε₁ / 4)))
  have hmemq := (hkerq.tendsto_eLpNorm_comp_add_sub hq1 hqtop)
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < εq / 4)))
  obtain ⟨η, hη, hη_bound⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem1 hmemq)
  let M : ℕ := Nat.floor (√(d : ℝ) * R / η) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hM_lt : √(d : ℝ) * R / (M : ℝ) < η := by
    have hfl : √(d : ℝ) * R / η < (M : ℝ) := by
      simpa [M] using Nat.lt_floor_add_one (√(d : ℝ) * R / η)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hM)).mpr (by linarith [(div_lt_iff₀ hη).mp hfl])
  refine ⟨M, hM, ?_⟩
  let Sσ := σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hSσ : Sσ.PosDef := posDef_smul_one (sq_pos_of_pos hσ)
  let Cσ : ℝ := (2 * π) ^ (-(d : ℝ) / 2) * Sσ.det ^ (-(1 : ℝ) / 2)
  have hCσ_nn : 0 ≤ Cσ := by have := hSσ.det_pos; positivity
  let G : (Fin d → Fin M) → EuclideanSpace ℝ (Fin d) → ℝ := fun α x ↦
    ∫ y in subCube d R M α,
      (isoGaussKernel d σ (x - y) - isoGaussKernel d σ (x - cubeCenter d R M α)) * fR y
  have hdiff_eq (x : EuclideanSpace ℝ (Fin d)) :
      (∫ y, isoGaussKernel d σ (x - y) * fR y) -
        ∑ α : Fin d → Fin M, (∫ y in subCube d R M α, fR y) *
          isoGaussKernel d σ (x - cubeCenter d R M α) = ∑ α, G α x := by
    have hint_xy : Integrable (fun y ↦ isoGaussKernel d σ (x - y) * fR y) volume := by
      refine (hfR_int.const_mul Cσ).mono
        (((measurable_isoGaussKernel d σ).comp (measurable_const.sub measurable_id)).mul
          hfR_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (isoGaussKernel_nonneg d σ _), abs_of_nonneg (hfR_nn y),
        abs_of_nonneg (mul_nonneg hCσ_nn (hfR_nn y))]
      exact mul_le_mul_of_nonneg_right (isoGaussKernel_le d hσ _) (hfR_nn y)
    have hbox : ∫ y, isoGaussKernel d σ (x - y) * fR y =
        ∫ y in coordBox d R, isoGaussKernel d σ (x - y) * fR y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hfR_zero y hy]).symm
    have hsplit_box : ∫ y in coordBox d R, isoGaussKernel d σ (x - y) * fR y =
        ∑ α : Fin d → Fin M, ∫ y in subCube d R M α, isoGaussKernel d σ (x - y) * fR y := by
      rw [← iUnion_subCube_eq_coordBox d hR hM]
      exact integral_iUnion_fintype (fun α ↦ measurableSet_subCube d R M α)
        (pairwise_disjoint_subCube d hR M) fun _ ↦ hint_xy.integrableOn
    have hsub_term (α : Fin d → Fin M) :
        G α x = (∫ y in subCube d R M α, isoGaussKernel d σ (x - y) * fR y) -
          (∫ y in subCube d R M α, fR y) * isoGaussKernel d σ (x - cubeCenter d R M α) := by
      have heq_integrand : (fun y ↦ (isoGaussKernel d σ (x - y) -
          isoGaussKernel d σ (x - cubeCenter d R M α)) * fR y) =
          (fun y ↦ isoGaussKernel d σ (x - y) * fR y -
            isoGaussKernel d σ (x - cubeCenter d R M α) * fR y) := by ext y; ring
      rw [show G α x = ∫ y in subCube d R M α, _ from rfl, heq_integrand,
        integral_sub hint_xy.integrableOn (hfR_int.const_mul _).integrableOn,
        integral_const_mul, mul_comm (isoGaussKernel d σ _)]
    rw [hbox, hsplit_box, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ (hsub_term α).symm
  have herr_p (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {εp : ℝ} (hεp : 0 < εp)
      (hbound_u : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ < η →
        eLpNorm (fun x ↦ isoGaussKernel d σ (x + u) - isoGaussKernel d σ x) p volume <
          ENNReal.ofReal (εp / 4)) :
      eLpNorm (fun x ↦ ∑ α, G α x) p volume < ENNReal.ofReal (εp / 3) := by
    have hG_cont (α : Fin d → Fin M) : Continuous (G α) := by
      refine continuous_of_dominated (bound := fun y ↦ (2 * Cσ) * fR y)
        (fun x ↦ (((measurable_isoGaussKernel d σ).comp (measurable_const.sub measurable_id)).sub
          measurable_const |>.mul hfR_meas).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun y ↦ ?_) ((hfR_int.const_mul (2 * Cσ)).integrableOn)
        (ae_of_all _ fun y ↦ (((continuous_isoGaussKernel d σ).comp
          (continuous_id.sub continuous_const)).sub ((continuous_isoGaussKernel d σ).comp
            (continuous_id.sub continuous_const))).mul continuous_const)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfR_nn y)]
      have ha : |isoGaussKernel d σ (x - y)| ≤ Cσ := by
        rw [abs_of_nonneg (isoGaussKernel_nonneg d σ _)]; exact isoGaussKernel_le d hσ _
      have hb : |isoGaussKernel d σ (x - cubeCenter d R M α)| ≤ Cσ := by
        rw [abs_of_nonneg (isoGaussKernel_nonneg d σ _)]; exact isoGaussKernel_le d hσ _
      have hc := abs_sub_le (isoGaussKernel d σ (x - y)) 0
        (isoGaussKernel d σ (x - cubeCenter d R M α))
      simp only [sub_zero, zero_sub, abs_neg] at hc
      exact mul_le_mul_of_nonneg_right (by linarith) (hfR_nn y)
    have hG_bound (α : Fin d → Fin M) :
        eLpNorm (G α) p volume ≤
          (∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) ∂volume) * ENNReal.ofReal (εp / 4) := by
      let Hα : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦
        (isoGaussKernel d σ (x - y) - isoGaussKernel d σ (x - cubeCenter d R M α)) * fR y
      have hHα_meas : Measurable (Function.uncurry Hα) :=
        (((measurable_isoGaussKernel d σ).comp measurable_sub).sub
          ((measurable_isoGaussKernel d σ).comp (measurable_fst.sub measurable_const))).mul
          (hfR_meas.comp measurable_snd)
      have hHαx (y : EuclideanSpace ℝ (Fin d)) : AEStronglyMeasurable (fun x ↦ Hα x y) volume :=
        ((((measurable_isoGaussKernel d σ).comp (measurable_id.sub measurable_const)).sub
          ((measurable_isoGaussKernel d σ).comp (measurable_id.sub measurable_const))).mul
          measurable_const).aestronglyMeasurable
      have hmink : eLpNorm (G α) p volume ≤
          ∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) *
            eLpNorm (fun x ↦ isoGaussKernel d σ (x - y) -
              isoGaussKernel d σ (x - cubeCenter d R M α)) p volume ∂volume := by
        refine (eLpNorm_integral_le_lintegral_eLpNorm hp1 hptop
          (hG_cont α).aestronglyMeasurable hHα_meas hHαx).trans_eq (lintegral_congr fun y ↦ ?_)
        rw [show (fun x ↦ Hα x y) = fR y • fun x ↦
            isoGaussKernel d σ (x - y) - isoGaussKernel d σ (x - cubeCenter d R M α) by
          ext x; simp [Hα, mul_comm], eLpNorm_const_smul, Real.eNorm_eq_ofReal (hfR_nn y)]
      refine hmink.trans ?_
      calc ∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) *
              eLpNorm (fun x ↦ isoGaussKernel d σ (x - y) -
                isoGaussKernel d σ (x - cubeCenter d R M α)) p volume ∂volume
          ≤ ∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) * ENNReal.ofReal (εp / 4) ∂volume := by
            refine setLIntegral_mono_ae' (measurableSet_subCube d R M α)
              (ae_of_all _ fun y hy ↦ ?_)
            gcongr
            let u := cubeCenter d R M α - y
            have hu : ‖u‖ < η := (norm_cubeCenter_sub_le hR hM hy).trans_lt hM_lt
            have hcomp : (fun x ↦ isoGaussKernel d σ (x - y) -
                  isoGaussKernel d σ (x - cubeCenter d R M α)) =
                (fun z ↦ isoGaussKernel d σ (z + u) - isoGaussKernel d σ z) ∘
                  fun x ↦ x + -(cubeCenter d R M α) := by
              ext x; simp only [Function.comp_apply, u]; congr 2; abel
            have hasm : AEStronglyMeasurable
                (fun z ↦ isoGaussKernel d σ (z + u) - isoGaussKernel d σ z) volume :=
              (((measurable_isoGaussKernel d σ).comp (measurable_id.add measurable_const)).sub
                (measurable_isoGaussKernel d σ)).aestronglyMeasurable
            rw [hcomp, eLpNorm_comp_measurePreserving hasm
              (measurePreserving_add_right volume (-cubeCenter d R M α))]
            exact (hbound_u u hu).le
        _ = (∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) ∂volume) * ENNReal.ofReal (εp / 4) :=
            lintegral_mul_const _ (hfR_meas.ennreal_ofReal)
    have hsum_fR : ∑ α : Fin d → Fin M, ∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) ∂volume =
        1 := by
      have hdisj : ∑ α : Fin d → Fin M,
          ∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) ∂volume =
          ∫⁻ y in coordBox d R, ENNReal.ofReal (fR y) ∂volume := by
        rw [← iUnion_subCube_eq_coordBox d hR hM,
          lintegral_iUnion (fun α ↦ measurableSet_subCube d R M α)
            (pairwise_disjoint_subCube d hR M), tsum_fintype]
      rw [hdisj]
      have hfull : ∫⁻ y in coordBox d R, ENNReal.ofReal (fR y) ∂volume =
          ∫⁻ y, ENNReal.ofReal (fR y) ∂volume := by
        rw [← lintegral_indicator (measurableSet_coordBox d R)]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ coordBox d R
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, hfR_zero y hy]
      rw [hfull, ← ofReal_integral_eq_lintegral_ofReal hfR_int (ae_of_all _ hfR_nn),
        hfR_integral, ENNReal.ofReal_one]
    calc eLpNorm (fun x ↦ ∑ α, G α x) p volume
        = eLpNorm (∑ α, G α) p volume := by congr 1; ext x; simp
      _ ≤ ∑ α, eLpNorm (G α) p volume := eLpNorm_sum_le hp1
      _ ≤ ∑ α, (∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) ∂volume) *
            ENNReal.ofReal (εp / 4) := Finset.sum_le_sum fun α _ ↦ hG_bound α
      _ = (∑ α, ∫⁻ y in subCube d R M α, ENNReal.ofReal (fR y) ∂volume) *
            ENNReal.ofReal (εp / 4) := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (εp / 4) := by rw [hsum_fR, one_mul]
      _ < ENNReal.ofReal (εp / 3) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  simp_rw [hdiff_eq]
  refine ⟨herr_p 1 le_rfl ENNReal.one_ne_top hε₁ fun u hu ↦ ?_,
      herr_p q hq1 hqtop hεq fun u hu ↦ ?_⟩
  · exact (hη_bound (by simpa [Metric.mem_ball, dist_zero_right] using hu)).1
  · exact (hη_bound (by simpa [Metric.mem_ball, dist_zero_right] using hu)).2

/-- **Simultaneous $L^1 \cap L^q$ universal approximation by finite Gaussian mixtures.**
Any nonnegative probability density `f` in `L^1 ∩ L^q` (`1 ≤ q < ∞`) on `EuclideanSpace ℝ (Fin d)`
is simultaneously within `ε₁` in `L^1` and `εq` in `L^q` of a finite multivariate Gaussian
mixture density with strictly positive weights and positive-definite covariance matrices. -/
theorem exists_eLpNorm_one_and_q_sub_multivariateGaussianMixturePDFReal_lt
    (d : ℕ) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) {ε₁ εq : ℝ} (hε₁ : 0 < ε₁) (hεq : 0 < εq)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_int : Integrable f volume) (hf_memLp : MemLp f q volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) (hf_integral : ∫ x, f x = 1) :
    ∃ (N : ℕ) (_ : 0 < N) (w : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin d)) (S : Fin N → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < w.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun x ↦ f x - multivariateGaussianMixturePDFReal w m S x) 1 volume <
        ENNReal.ofReal ε₁ ∧
      eLpNorm (fun x ↦ f x - multivariateGaussianMixturePDFReal w m S x) q volume <
        ENNReal.ofReal εq := by
  by_cases hd : d = 0
  · subst hd
    have hS1 : (1 : Matrix (Fin 0) (Fin 0) ℝ).PosDef := Matrix.PosDef.one
    have hpdf : ∀ x : EuclideanSpace ℝ (Fin 0),
        multivariateGaussianPDFReal 0 (1 : Matrix (Fin 0) (Fin 0) ℝ) x = 1 := fun x ↦ by
      rw [multivariateGaussianPDFReal_def]
      simp [Subsingleton.elim (x - 0) 0]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ = 1 := by
      have hm := multivariateGaussian_eq_withDensity hS1 (0 : EuclideanSpace ℝ (Fin 0))
      have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) 1) Set.univ = 1 := measure_univ
      rw [hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
        simpa [multivariateGaussianPDF_def, hpdf] using h1
      simp [measureReal_def, huniv]
    have hf_const : ∀ x : EuclideanSpace ℝ (Fin 0), f x = f 0 :=
      fun x ↦ congrArg f (Subsingleton.elim x 0)
    have hf0 : f 0 = 1 := by
      have hint : ∫ x : EuclideanSpace ℝ (Fin 0), f x = f 0 := by
        rw [integral_congr_ae (ae_of_all _ hf_const), integral_const, hvol, one_smul]
      linarith [hf_integral]
    let w : Convexity.StdSimplex ℝ≥0 (Fin 1) := Convexity.StdSimplex.single 0
    have hzero : (fun x ↦ f x - multivariateGaussianMixturePDFReal w (fun _ ↦ 0)
        (fun _ ↦ (1 : Matrix (Fin 0) (Fin 0) ℝ)) x) = 0 := by
      ext x
      rw [hf_const x, hf0, multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun _ _ ↦ hS1)]
      simp [w, hpdf x]
    refine ⟨1, one_pos, w, fun _ ↦ 0, fun _ ↦ 1, fun i ↦ ?_, fun _ ↦ hS1, ?_, ?_⟩
    · fin_cases i; simp [w]
    · rw [hzero, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hε₁
    · rw [hzero, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hεq
  obtain ⟨R, hR, fR, hfR_meas, hfR_nn, hfR_zero, hfR_int, hfR_memLp, hfR_integral,
    hfR_err1, hfR_errq⟩ :=
    exists_trunc_renorm_approx hq1 hqtop hε₁ hεq hf_int hf_memLp hf_nonneg hf_integral
  obtain ⟨σ₁, hσ₁, hconv1⟩ :=
    eLpNorm_lintegral_isoGauss_sub_le le_rfl ENNReal.one_ne_top hfR_meas hfR_nn hfR_int
      (memLp_one_iff_integrable.mpr hfR_int) (by positivity : 0 < ε₁ / 3)
  obtain ⟨σq, hσq, hconvq⟩ :=
    eLpNorm_lintegral_isoGauss_sub_le hq1 hqtop hfR_meas hfR_nn hfR_int hfR_memLp
      (by positivity : 0 < εq / 3)
  let σ : ℝ := min σ₁ σq
  have hσ : 0 < σ := lt_min hσ₁ hσq
  have hg1 := hconv1 hσ (min_le_left _ _)
  have hgq := hconvq hσ (min_le_right _ _)
  obtain ⟨M, hM, hdisc1, hdiscq⟩ :=
    eLpNorm_convolution_sub_cubeSum_lt hq1 hqtop hR hσ hfR_meas hfR_nn hfR_zero hfR_int
      hfR_integral hε₁ hεq
  let w_raw : (Fin d → Fin M) → ℝ := fun α ↦ ∫ y in subCube d R M α, fR y
  have hw_nn (α : Fin d → Fin M) : 0 ≤ w_raw α :=
    setIntegral_nonneg (measurableSet_subCube d R M α) fun y _ ↦ hfR_nn y
  have hw_sum : ∑ α : Fin d → Fin M, w_raw α = 1 := by
    rw [show ∑ α : Fin d → Fin M, w_raw α = ∫ y in coordBox d R, fR y by
      rw [← iUnion_subCube_eq_coordBox d hR hM]
      exact (integral_iUnion_fintype (fun α ↦ measurableSet_subCube d R M α)
        (pairwise_disjoint_subCube d hR M) fun _ ↦ hfR_int.integrableOn).symm,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hfR_zero y hy, hfR_integral]
  let posIdx : Finset (Fin d → Fin M) := Finset.univ.filter fun α ↦ 0 < w_raw α
  have hposIdx_ne : posIdx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ α, w_raw α = 0 := fun α ↦ by
      have hnot : α ∉ posIdx := hemp ▸ Finset.notMem_empty α
      simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hw_nn α)
    linarith [hw_sum, Finset.sum_eq_zero (s := Finset.univ) fun α _ ↦ hall0 α]
  let N : ℕ := posIdx.card
  have hN : 0 < N := Finset.card_pos.mpr hposIdx_ne
  let e : Fin N ≃ posIdx := posIdx.equivFin.symm
  let wFun : Fin N → ℝ≥0 := fun i ↦ ⟨w_raw (e i).1, hw_nn (e i).1⟩
  have hwFun_pos : ∀ i, 0 < wFun i := fun i ↦ by
    have hmem := (e i).2
    simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hwFun_sum : ∑ i : Fin N, wFun i = 1 := by
    apply NNReal.coe_injective; push_cast
    calc ∑ i : Fin N, w_raw (e i).1
        = ∑ α : posIdx, w_raw α.1 := Equiv.sum_comp e fun α : posIdx ↦ w_raw α.1
      _ = ∑ α ∈ posIdx, w_raw α := Finset.sum_coe_sort posIdx w_raw
      _ = ∑ α : Fin d → Fin M, w_raw α := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hα ↦ ?_
          simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hα
          exact le_antisymm hα (hw_nn α)
      _ = 1 := hw_sum
  let w : Convexity.StdSimplex ℝ≥0 (Fin N) :=
    { weights := Finsupp.equivFunOnFinite.symm wFun
      nonneg := zero_le
      total := by simpa [Finsupp.sum_fintype] using hwFun_sum }
  let m : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ cubeCenter d R M (e i).1
  let S : Fin N → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : ∀ i, (S i).PosDef := fun _ ↦ posDef_smul_one (sq_pos_of_pos hσ)
  have hmix_eq (x : EuclideanSpace ℝ (Fin d)) :
      multivariateGaussianMixturePDFReal w m S x =
        ∑ α : Fin d → Fin M, w_raw α * isoGaussKernel d σ (x - cubeCenter d R M α) := by
    rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun i _ ↦ hS i)]
    have hcomp : ∀ i : Fin N,
        (w.weights i : ℝ) * multivariateGaussianPDFReal (m i) (S i) x =
          w_raw (e i).1 * isoGaussKernel d σ (x - cubeCenter d R M (e i).1) := fun i ↦ by
      rw [multivariateGaussianPDFReal_sub_center]; rfl
    simp_rw [hcomp]
    calc ∑ i : Fin N, w_raw (e i).1 * isoGaussKernel d σ (x - cubeCenter d R M (e i).1)
        = ∑ α : posIdx, w_raw α.1 * isoGaussKernel d σ (x - cubeCenter d R M α.1) :=
          Equiv.sum_comp e fun α : posIdx ↦
            w_raw α.1 * isoGaussKernel d σ (x - cubeCenter d R M α.1)
      _ = ∑ α ∈ posIdx, w_raw α * isoGaussKernel d σ (x - cubeCenter d R M α) :=
          Finset.sum_coe_sort posIdx (fun α ↦ w_raw α * isoGaussKernel d σ (x - cubeCenter d R M α))
      _ = ∑ α : Fin d → Fin M, w_raw α * isoGaussKernel d σ (x - cubeCenter d R M α) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hα ↦ ?_
          simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hα
          rw [le_antisymm hα (hw_nn α), zero_mul]
  let gσ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, isoGaussKernel d σ (x - y) * fR y
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ multivariateGaussianMixturePDFReal w m S x
  have htri (p : ℝ≥0∞) (hp1 : 1 ≤ p) {εp : ℝ} (h1 : eLpNorm (fun x ↦ f x - fR x) p volume <
        ENNReal.ofReal (εp / 3))
      (h2 : eLpNorm (fun x ↦ gσ x - fR x) p volume < ENNReal.ofReal (εp / 3))
      (h3 : eLpNorm (fun x ↦ gσ x - h x) p volume < ENNReal.ofReal (εp / 3))
      (hεp : 0 < εp) :
      eLpNorm (fun x ↦ f x - h x) p volume < ENNReal.ofReal εp := by
    have hsplit : (fun x ↦ f x - h x) =
        (fun x ↦ f x - fR x) + ((fun x ↦ fR x - gσ x) + (fun x ↦ gσ x - h x)) := by
      ext x; simp only [Pi.add_apply]; ring
    have h2' : eLpNorm (fun x ↦ fR x - gσ x) p volume < ENNReal.ofReal (εp / 3) := by
      rwa [show (fun x ↦ fR x - gσ x) = -(fun x ↦ gσ x - fR x) by ext x; simp, eLpNorm_neg]
    calc eLpNorm (fun x ↦ f x - h x) p volume
        ≤ eLpNorm (fun x ↦ f x - fR x) p volume +
            eLpNorm ((fun x ↦ fR x - gσ x) + (fun x ↦ gσ x - h x)) p volume := by
          rw [hsplit]; exact eLpNorm_add_le hp1
      _ ≤ eLpNorm (fun x ↦ f x - fR x) p volume +
            (eLpNorm (fun x ↦ fR x - gσ x) p volume + eLpNorm (fun x ↦ gσ x - h x) p volume) := by
          gcongr; exact eLpNorm_add_le hp1
      _ < ENNReal.ofReal (εp / 3) + (ENNReal.ofReal (εp / 3) + ENNReal.ofReal (εp / 3)) :=
          ENNReal.add_lt_add h1 (ENNReal.add_lt_add h2' h3)
      _ = ENNReal.ofReal εp := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine ⟨N, hN, w, m, S, hwFun_pos, hS,
    htri 1 le_rfl hfR_err1 hg1 (by simpa only [gσ, h, hmix_eq] using hdisc1) hε₁,
    htri q hq1 hfR_errq hgq (by simpa only [gσ, h, hmix_eq] using hdiscq) hεq⟩

/-- **Universal $L^q$ approximation by finite Gaussian mixtures.** Single-exponent corollary of
`exists_eLpNorm_one_and_q_sub_multivariateGaussianMixturePDFReal_lt` for `1 ≤ q < ∞`. -/
theorem exists_eLpNorm_sub_multivariateGaussianMixturePDFReal_lt
    (d : ℕ) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_int : Integrable f volume) (hf_memLp : MemLp f q volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) (hf_integral : ∫ x, f x = 1) :
    ∃ (N : ℕ) (_ : 0 < N) (w : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin d)) (S : Fin N → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < w.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun x ↦ f x - multivariateGaussianMixturePDFReal w m S x) q volume <
        ENNReal.ofReal ε := by
  obtain ⟨N, hN, w, m, S, hw, hS, _, hq⟩ :=
    exists_eLpNorm_one_and_q_sub_multivariateGaussianMixturePDFReal_lt d hq1 hqtop one_pos hε
      hf_int hf_memLp hf_nonneg hf_integral
  exact ⟨N, hN, w, m, S, hw, hS, hq⟩

end UniversalApproximation

/-! ### 3. Concrete non-vacuity and $L^\infty$-sharpness witnesses -/

section Witnesses

private def finOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma finOneMeasurableEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    finOneMeasurableEquiv x = x 0 := rfl

private lemma measurePreserving_finOneMeasurableEquiv :
    MeasurePreserving finOneMeasurableEquiv volume volume :=
  MeasurePreserving.trans (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma integral_comp_finOne (g : ℝ → ℝ) :
    ∫ x, g (finOneMeasurableEquiv x) = ∫ t, g t :=
  measurePreserving_finOneMeasurableEquiv.integral_comp
    finOneMeasurableEquiv.measurableEmbedding g

private lemma lintegral_comp_finOne (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g (finOneMeasurableEquiv x) ∂volume = ∫⁻ t, g t ∂volume :=
  measurePreserving_finOneMeasurableEquiv.lintegral_comp_emb
    finOneMeasurableEquiv.measurableEmbedding g

private lemma norm_fin_one_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private def tentReal (t : ℝ) : ℝ := max 0 (1 - |t|)

private lemma integrable_tentReal : Integrable tentReal volume := by
  have hdom : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine hdom.mono' (by unfold tentReal; fun_prop) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ tentReal t from le_max_left _ _)]
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem ht]; exact max_le zero_le_one (by linarith [abs_nonneg t])
  · rw [Set.indicator_of_notMem ht]
    have habs : 1 < |t| := not_le.mp fun h ↦ ht (abs_le.mp h)
    exact (max_eq_left (by linarith : 1 - |t| ≤ 0)).le

private lemma integral_tentReal : ∫ t : ℝ, tentReal t = 1 := by
  have hsym : ∫ t : ℝ, tentReal t = 2 * ∫ t : ℝ in Set.Ioi 0, max 0 (1 - t) :=
    integral_comp_abs (f := fun y : ℝ ↦ max 0 (1 - y))
  have hsupp : ∫ t : ℝ in Set.Ioi 0, max 0 (1 - t) = ∫ t : ℝ in Set.Ioc 0 1, max 0 (1 - t) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht0 : 0 < t
    · by_cases ht1 : t ≤ 1
      · simp [ht0, ht1]
      · simp [ht0, ht1, max_eq_left (by linarith : 1 - t ≤ 0)]
    · simp [ht0]
  have hioc : ∫ t : ℝ in Set.Ioc 0 1, max 0 (1 - t) = ∫ t : ℝ in (0 : ℝ)..1, (1 - t) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ max_eq_right (by linarith [ht.2])
  have hftc : ∫ t : ℝ in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := fun x _ ↦
      ((hasDerivAt_id' x).sub (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  linarith [hsym, hsupp, hioc, hftc]

/-- Compactly supported piecewise-linear tent probability density `max 0 (1 - ‖x‖)` on
`EuclideanSpace ℝ (Fin 1)`. -/
def tentDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ := max 0 (1 - ‖x‖)

lemma tentDensity_def (x : EuclideanSpace ℝ (Fin 1)) : tentDensity x = max 0 (1 - ‖x‖) := by rfl

@[simp, grind =] lemma tentDensity_zero : tentDensity 0 = 1 := by simp [tentDensity_def]

lemma tentDensity_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ tentDensity x := le_max_left _ _

lemma tentDensity_le_one (x : EuclideanSpace ℝ (Fin 1)) : tentDensity x ≤ 1 := by
  rw [tentDensity_def]; exact max_le zero_le_one (by linarith [norm_nonneg x])

lemma continuous_tentDensity : Continuous tentDensity := by
  rw [show tentDensity = fun x ↦ max 0 (1 - ‖x‖) from funext tentDensity_def]; fun_prop

lemma integrable_tentDensity : Integrable tentDensity volume := by
  have hcomp : tentDensity = tentReal ∘ finOneMeasurableEquiv := by
    ext x; simp [tentDensity_def, tentReal, finOneMeasurableEquiv_apply, norm_fin_one_eq_abs]
  rw [hcomp]
  exact (measurePreserving_finOneMeasurableEquiv.integrable_comp_emb
    finOneMeasurableEquiv.measurableEmbedding).mpr integrable_tentReal

lemma integral_tentDensity : ∫ x, tentDensity x = 1 := by
  have hcomp : ∀ x, tentDensity x = tentReal (finOneMeasurableEquiv x) := fun x ↦ by
    simp [tentDensity_def, tentReal, finOneMeasurableEquiv_apply, norm_fin_one_eq_abs]
  simp_rw [hcomp]; rw [integral_comp_finOne, integral_tentReal]

/-- Concrete $L^1 \cap L^2$ Gaussian-mixture approximation witness for `tentDensity` at
tolerance `ε = 1 / 10`. -/
theorem tentDensity_approx_witness :
    ∃ (N : ℕ) (_ : 0 < N) (w : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin 1)) (S : Fin N → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ i, 0 < w.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun x ↦ tentDensity x - multivariateGaussianMixturePDFReal w m S x) 1 volume <
        ENNReal.ofReal (1 / 10) ∧
      eLpNorm (fun x ↦ tentDensity x - multivariateGaussianMixturePDFReal w m S x) 2 volume <
        ENNReal.ofReal (1 / 10) := by
  have hmem2 : MemLp tentDensity 2 volume :=
    memLp_of_integrable_of_bound integrable_tentDensity zero_le_one
      (fun x ↦ by rw [abs_of_nonneg (tentDensity_nonneg x)]; exact tentDensity_le_one x)
      (by norm_num) (by simp)
  exact exists_eLpNorm_one_and_q_sub_multivariateGaussianMixturePDFReal_lt 1 (by norm_num)
    (by simp) (by norm_num) (by norm_num) integrable_tentDensity hmem2
    (ae_of_all _ tentDensity_nonneg) integral_tentDensity

/-- Unbounded-support one-sided standard exponential probability density on
`EuclideanSpace ℝ (Fin 1)`, equal to `exp (-x 0)` for `0 < x 0` and `0` otherwise. -/
def posHalfLineExpDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 < x 0 then Real.exp (-x 0) else 0

lemma posHalfLineExpDensity_def (x : EuclideanSpace ℝ (Fin 1)) :
    posHalfLineExpDensity x = if 0 < x 0 then Real.exp (-x 0) else 0 := by rfl

@[simp, grind =] lemma posHalfLineExpDensity_zero : posHalfLineExpDensity 0 = 0 := by
  simp [posHalfLineExpDensity_def]

lemma posHalfLineExpDensity_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ posHalfLineExpDensity x := by
  rw [posHalfLineExpDensity_def]; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma posHalfLineExpDensity_le_one (x : EuclideanSpace ℝ (Fin 1)) :
    posHalfLineExpDensity x ≤ 1 := by
  rw [posHalfLineExpDensity_def]; split_ifs with hx
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact zero_le_one

lemma measurable_posHalfLineExpDensity : Measurable posHalfLineExpDensity := by
  have heq : posHalfLineExpDensity =
      ((Set.Ioi (0 : ℝ)).indicator fun t ↦ Real.exp (-t)) ∘ finOneMeasurableEquiv := by
    ext x; simp [posHalfLineExpDensity_def, finOneMeasurableEquiv_apply, Set.indicator_apply]
  rw [heq]
  exact ((Real.continuous_exp.comp continuous_neg).measurable.indicator measurableSet_Ioi).comp
    finOneMeasurableEquiv.measurable

lemma integrable_posHalfLineExpDensity : Integrable posHalfLineExpDensity volume := by
  have heq : posHalfLineExpDensity =
      ((Set.Ioi (0 : ℝ)).indicator fun t ↦ Real.exp (-t)) ∘ finOneMeasurableEquiv := by
    ext x; simp [posHalfLineExpDensity_def, finOneMeasurableEquiv_apply, Set.indicator_apply]
  rw [heq]
  exact (measurePreserving_finOneMeasurableEquiv.integrable_comp_emb
    finOneMeasurableEquiv.measurableEmbedding).mpr
    ((integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi)

lemma integral_posHalfLineExpDensity : ∫ x, posHalfLineExpDensity x = 1 := by
  have heq : ∀ x, posHalfLineExpDensity x =
      ((Set.Ioi (0 : ℝ)).indicator fun t ↦ Real.exp (-t)) (finOneMeasurableEquiv x) := fun x ↦ by
    simp [posHalfLineExpDensity_def, finOneMeasurableEquiv_apply, Set.indicator_apply]
  simp_rw [heq]
  rw [integral_comp_finOne, integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]

/-- Concrete unbounded-support $L^1 \cap L^2$ Gaussian-mixture approximation witness for
`posHalfLineExpDensity` at tolerance `ε = 1 / 10`. -/
theorem posHalfLineExpDensity_approx_witness :
    (∀ R : ℝ, ∃ x : EuclideanSpace ℝ (Fin 1), R < ‖x‖ ∧ 0 < posHalfLineExpDensity x) ∧
    ∃ (N : ℕ) (_ : 0 < N) (w : Convexity.StdSimplex ℝ≥0 (Fin N))
      (m : Fin N → EuclideanSpace ℝ (Fin 1)) (S : Fin N → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ i, 0 < w.weights i) ∧ (∀ i, (S i).PosDef) ∧
      eLpNorm (fun x ↦ posHalfLineExpDensity x - multivariateGaussianMixturePDFReal w m S x)
        1 volume < ENNReal.ofReal (1 / 10) ∧
      eLpNorm (fun x ↦ posHalfLineExpDensity x - multivariateGaussianMixturePDFReal w m S x)
        2 volume < ENNReal.ofReal (1 / 10) := by
  refine ⟨fun R ↦ ?_, ?_⟩
  · let t : ℝ := max R 0 + 1
    have ht_pos : 0 < t := by positivity
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
    have hx0 : x 0 = t := by simp [x]
    refine ⟨x, ?_, ?_⟩
    · rw [norm_fin_one_eq_abs, hx0, abs_of_pos ht_pos]; linarith [le_max_left R 0]
    · simp [posHalfLineExpDensity_def, hx0, ht_pos, Real.exp_pos]
  · have hmem2 : MemLp posHalfLineExpDensity 2 volume :=
      memLp_of_integrable_of_bound integrable_posHalfLineExpDensity zero_le_one
        (fun x ↦ by
          rw [abs_of_nonneg (posHalfLineExpDensity_nonneg x)]
          exact posHalfLineExpDensity_le_one x)
        (by norm_num) (by simp)
    exact exists_eLpNorm_one_and_q_sub_multivariateGaussianMixturePDFReal_lt 1 (by norm_num)
      (by simp) (by norm_num) (by norm_num) integrable_posHalfLineExpDensity hmem2
      (ae_of_all _ posHalfLineExpDensity_nonneg) integral_posHalfLineExpDensity

private def bumpSpike (k : ℕ) (t : ℝ) : ℝ :=
  tentReal ((2 : ℝ) ^ (k + 1) * (t - ((k : ℝ) + 2)))

private lemma bumpSpike_nonneg (k : ℕ) (t : ℝ) : 0 ≤ bumpSpike k t := le_max_left _ _

private lemma bumpSpike_eq_zero_of_abs_ge {k : ℕ} {t : ℝ}
    (ht : (1 / 2 : ℝ) ^ (k + 1) ≤ |t - ((k : ℝ) + 2)|) : bumpSpike k t = 0 := by
  dsimp only [bumpSpike, tentReal]
  have h1 : 1 ≤ |(2 : ℝ) ^ (k + 1) * (t - ((k : ℝ) + 2))| := by
    rw [abs_mul, abs_of_pos (pow_pos two_pos (k + 1))]
    calc (1 : ℝ) = (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
      _ ≤ (2 : ℝ) ^ (k + 1) * |t - ((k : ℝ) + 2)| :=
          mul_le_mul_of_nonneg_left ht (by positivity)
  exact max_eq_left (by linarith)

private lemma mem_Ioo_of_bumpSpike_ne_zero {k : ℕ} {t : ℝ} (h : bumpSpike k t ≠ 0) :
    (k : ℝ) + 3 / 2 < t ∧ t < (k : ℝ) + 5 / 2 := by
  have hlt : |t - ((k : ℝ) + 2)| < (1 / 2 : ℝ) ^ (k + 1) :=
    not_le.mp fun hge ↦ h (bumpSpike_eq_zero_of_abs_ge hge)
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := pow_succ _ _
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 1 / 2 := one_mul _
  have habs := abs_lt.mp (hlt.trans_le hpow)
  exact ⟨by linarith, by linarith⟩

private lemma bumpSpike_eq_zero_of_ne {k j : ℕ} {t : ℝ}
    (hk : bumpSpike k t ≠ 0) (hj : j ≠ k) : bumpSpike j t = 0 := by
  by_contra hne
  have ⟨hlo_k, hhi_k⟩ := mem_Ioo_of_bumpSpike_ne_zero hk
  have ⟨hlo_j, hhi_j⟩ := mem_Ioo_of_bumpSpike_ne_zero hne
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private lemma summable_bumpSpike (t : ℝ) : Summable fun k : ℕ ↦ bumpSpike k t := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor (max 0 t) + 1)) fun k hk ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk
  by_contra hne
  have hlo := (mem_Ioo_of_bumpSpike_ne_zero hne).1
  have hfl : max 0 t < (Nat.floor (max 0 t) + 1 : ℕ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max 0 t)
  have hk' : ((Nat.floor (max 0 t) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  linarith [le_max_right 0 t]

private lemma integrable_bumpSpike (k : ℕ) : Integrable (bumpSpike k) volume := by
  have h1 : Integrable (fun u : ℝ ↦ tentReal ((2 : ℝ) ^ (k + 1) * u)) volume :=
    integrable_tentReal.comp_mul_left' (pow_pos two_pos (k + 1)).ne'
  exact (measurePreserving_sub_right volume ((k : ℝ) + 2)).integrable_comp_of_integrable h1

private lemma integral_bumpSpike (k : ℕ) : ∫ t : ℝ, bumpSpike k t = (1 / 2 : ℝ) ^ (k + 1) := by
  have hshift : ∫ t : ℝ, bumpSpike k t = ∫ u : ℝ, tentReal ((2 : ℝ) ^ (k + 1) * u) :=
    integral_sub_right_eq_self (fun u : ℝ ↦ tentReal ((2 : ℝ) ^ (k + 1) * u)) ((k : ℝ) + 2)
  rw [hshift, Measure.integral_comp_mul_left tentReal ((2 : ℝ) ^ (k + 1)), integral_tentReal,
    smul_eq_mul, mul_one, abs_of_pos (inv_pos.mpr (pow_pos two_pos (k + 1))), ← inv_pow, one_div]

/-- Continuous spike-train probability density on `EuclideanSpace ℝ (Fin 1)`, consisting of
disjoint triangular spikes of unit height `1` and base `2 ^ (-k)` centered at `k + 2` (`k : ℕ`)
whose areas `2 ^ (-(k + 1))` sum to `1`. -/
def bumpTrainDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ∑' k : ℕ, max 0 (1 - (2 : ℝ) ^ (k + 1) * |x 0 - ((k : ℝ) + 2)|)

lemma bumpTrainDensity_def (x : EuclideanSpace ℝ (Fin 1)) :
    bumpTrainDensity x =
      ∑' k : ℕ, max 0 (1 - (2 : ℝ) ^ (k + 1) * |x 0 - ((k : ℝ) + 2)|) := by rfl

private lemma bumpTrainDensity_eq_tsum_bumpSpike (x : EuclideanSpace ℝ (Fin 1)) :
    bumpTrainDensity x = ∑' k : ℕ, bumpSpike k (x 0) := by
  rw [bumpTrainDensity_def]
  refine tsum_congr fun k ↦ ?_
  dsimp only [bumpSpike, tentReal]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos two_pos (k + 1)
  rw [abs_mul, abs_of_pos hpos]

@[simp, grind =]
lemma bumpTrainDensity_zero : bumpTrainDensity 0 = 0 := by
  rw [bumpTrainDensity_eq_tsum_bumpSpike, PiLp.zero_apply]
  have hall : ∀ k : ℕ, bumpSpike k 0 = 0 := fun k ↦ by
    by_contra hne
    linarith [(mem_Ioo_of_bumpSpike_ne_zero hne).1, Nat.cast_nonneg (α := ℝ) k]
  simp [hall]

/-- At each spike center `EuclideanSpace.single 0 (k + 2)`, `bumpTrainDensity` attains peak
height `1`. -/
@[simp, grind =]
lemma bumpTrainDensity_spikeCenter (k : ℕ) :
    bumpTrainDensity (EuclideanSpace.single 0 ((k : ℝ) + 2)) = 1 := by
  have hpk : bumpSpike k ((EuclideanSpace.single (0 : Fin 1) ((k : ℝ) + 2)) 0) = 1 := by
    simp [bumpSpike, tentReal]
  rw [bumpTrainDensity_eq_tsum_bumpSpike,
    tsum_eq_single k fun j hj ↦ bumpSpike_eq_zero_of_ne (by linarith) hj, hpk]

lemma bumpTrainDensity_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ bumpTrainDensity x := by
  rw [bumpTrainDensity_eq_tsum_bumpSpike]
  exact tsum_nonneg fun k ↦ bumpSpike_nonneg k (x 0)

lemma bumpTrainDensity_le_one (x : EuclideanSpace ℝ (Fin 1)) : bumpTrainDensity x ≤ 1 := by
  rw [bumpTrainDensity_eq_tsum_bumpSpike]
  by_cases hex : ∃ k : ℕ, bumpSpike k (x 0) ≠ 0
  · obtain ⟨k, hk⟩ := hex
    rw [tsum_eq_single k fun j hj ↦ bumpSpike_eq_zero_of_ne hk hj]
    dsimp only [bumpSpike, tentReal]
    exact max_le zero_le_one (by linarith [abs_nonneg ((2 : ℝ) ^ (k + 1) * (x 0 - (k + 2)))])
  · push Not at hex; simp [hex]

lemma continuous_bumpTrainDensity : Continuous bumpTrainDensity := by
  rw [continuous_iff_continuousAt]; intro x
  let N : ℕ := Nat.floor (max 0 (x 0)) + 1
  have hxN : x 0 < (N : ℝ) + 3 / 2 := by
    have hfl : max 0 (x 0) < (N : ℕ) := by
      simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max 0 (x 0))
    linarith [le_max_right 0 (x 0)]
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < (N : ℝ) + 3 / 2} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
  have hev : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ∑ k ∈ Finset.range N, bumpSpike k (y 0)) =ᶠ[𝓝 x]
      bumpTrainDensity := by
    filter_upwards [hopen.mem_nhds hxN] with y hy
    rw [bumpTrainDensity_eq_tsum_bumpSpike]
    refine (tsum_eq_sum fun k hk ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hk
    by_contra hne
    have hlo := (mem_Ioo_of_bumpSpike_ne_zero hne).1
    have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith [show y 0 < (N : ℝ) + 3 / 2 from hy]
  have hcont_sum : Continuous
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ∑ k ∈ Finset.range N, bumpSpike k (y 0)) := by
    dsimp only [bumpSpike, tentReal]; fun_prop
  exact hcont_sum.continuousAt.congr hev

private lemma lintegral_ofReal_bumpTrainDensity :
    ∫⁻ x, ENNReal.ofReal (bumpTrainDensity x) ∂volume = 1 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (bumpTrainDensity x) =
        ∑' k : ℕ, ENNReal.ofReal (bumpSpike k (finOneMeasurableEquiv x)) := fun x ↦ by
    rw [bumpTrainDensity_eq_tsum_bumpSpike]
    by_cases hex : ∃ k : ℕ, bumpSpike k (x 0) ≠ 0
    · obtain ⟨k, hk⟩ := hex
      rw [tsum_eq_single k fun j hj ↦ bumpSpike_eq_zero_of_ne hk hj,
        tsum_eq_single k fun j hj ↦ by
          simp [finOneMeasurableEquiv_apply, bumpSpike_eq_zero_of_ne hk hj],
        finOneMeasurableEquiv_apply]
    · push Not at hex; simp [finOneMeasurableEquiv_apply, hex]
  simp_rw [hpt]
  have hmeas : ∀ k : ℕ,
      AEMeasurable (fun x ↦ ENNReal.ofReal (bumpSpike k (finOneMeasurableEquiv x))) volume :=
    fun k ↦ (by dsimp only [bumpSpike, tentReal]; fun_prop :
      Measurable fun x ↦ ENNReal.ofReal (bumpSpike k (finOneMeasurableEquiv x))).aemeasurable
  rw [lintegral_tsum hmeas]
  have hterm : ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal (bumpSpike k (finOneMeasurableEquiv x)) ∂volume =
        (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ≥0∞) := fun k ↦ by
    rw [lintegral_comp_finOne (fun t ↦ ENNReal.ofReal (bumpSpike k t)),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_bumpSpike k)
        (ae_of_all _ (bumpSpike_nonneg k)),
      integral_bumpSpike, one_div, ← NNReal.coe_two, ← NNReal.coe_inv, ← NNReal.coe_pow,
      ENNReal.ofReal_coe_nnreal]
  simp_rw [hterm]
  have hgeom : HasSum (fun k : ℕ ↦ (2⁻¹ : ℝ≥0) ^ (k + 1)) 1 := by
    rw [← NNReal.hasSum_coe, NNReal.coe_one,
      show (fun k : ℕ ↦ (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k from funext fun k ↦ by
          rw [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_two, pow_succ', one_div]]
    simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  exact (ENNReal.tsum_coe_eq hgeom).trans ENNReal.coe_one

lemma integrable_bumpTrainDensity : Integrable bumpTrainDensity volume := by
  refine ⟨continuous_bumpTrainDensity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    show (fun x ↦ ‖bumpTrainDensity x‖ₑ) = fun x ↦ ENNReal.ofReal (bumpTrainDensity x) from
      funext fun x ↦ Real.eNorm_eq_ofReal (bumpTrainDensity_nonneg x),
    lintegral_ofReal_bumpTrainDensity]
  exact ENNReal.one_lt_top

lemma integral_bumpTrainDensity : ∫ x, bumpTrainDensity x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ bumpTrainDensity_nonneg)
    continuous_bumpTrainDensity.aestronglyMeasurable, lintegral_ofReal_bumpTrainDensity,
    ENNReal.toReal_one]

/-- **$L^\infty$-sharpness of universal Gaussian-mixture approximation (`q = ∞` fails).**
For every finite Gaussian mixture `(w, m, S)` on `EuclideanSpace ℝ (Fin 1)` with positive-definite
covariances, the essential-supremum error against the continuous probability density
`bumpTrainDensity` is at least `1 / 2`. -/
theorem le_eLpNorm_top_bumpTrainDensity_sub_multivariateGaussianMixturePDFReal
    {κ : Type*} [Fintype κ] (w : Convexity.StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ (Fin 1)) {S : κ → Matrix (Fin 1) (Fin 1) ℝ}
    (hS : ∀ i, (S i).PosDef) :
    ENNReal.ofReal (1 / 2) ≤
      eLpNorm (fun x ↦ bumpTrainDensity x - multivariateGaussianMixturePDFReal w m S x)
        ∞ volume := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hcomp_tend : ∀ i : κ,
      Tendsto (fun t : ℝ ↦
        (w.weights i : ℝ) * multivariateGaussianPDFReal (m i) (S i) (EuclideanSpace.single 0 t))
        atTop (𝓝 0) := fun i ↦ by
    let ci : ℝ := ⟪e₀, (S i)⁻¹.toEuclideanLin e₀⟫
    have hci_eq : ci = ((S i)⁻¹).det := by simp [ci, e₀, PiLp.inner_apply, Matrix.toLpLin_apply]
    have hci_pos : 0 < ci := hci_eq ▸ (hS i).inv.det_pos
    let Ci : ℝ := (2 * π) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) * (S i).det ^ (-(1 : ℝ) / 2)
    have hfn : (fun t : ℝ ↦
        (w.weights i : ℝ) * multivariateGaussianPDFReal (m i) (S i) (EuclideanSpace.single 0 t)) =
        fun t : ℝ ↦ ((w.weights i : ℝ) * Ci) * Real.exp (-(ci / 2) * (t - m i 0) ^ 2) := by
      ext t; rw [multivariateGaussianPDFReal_def]; dsimp only
      have hv : EuclideanSpace.single (0 : Fin 1) t - m i = (t - m i 0) • e₀ := by
        ext j; fin_cases j; simp [e₀]
      rw [hv, map_smul, real_inner_smul_left, real_inner_smul_right]; dsimp only [Ci, ci]; ring_nf
    rw [hfn]
    have ht1 : Tendsto (fun t : ℝ ↦ (t - m i 0) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right _ (-m i 0) tendsto_id)
    have ht2 : Tendsto (fun t : ℝ ↦ -(ci / 2) * (t - m i 0) ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) ht1
    exact ((Real.tendsto_exp_atBot.comp ht2).const_mul ((w.weights i : ℝ) * Ci)).congr'
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.trans (by simp)
  have hmix_tend : Tendsto
      (fun t : ℝ ↦ multivariateGaussianMixturePDFReal w m S (EuclideanSpace.single 0 t))
      atTop (𝓝 0) := by
    rw [show (fun t : ℝ ↦ multivariateGaussianMixturePDFReal w m S (EuclideanSpace.single 0 t)) =
        fun t : ℝ ↦ ∑ i : κ, (w.weights i : ℝ) *
          multivariateGaussianPDFReal (m i) (S i) (EuclideanSpace.single 0 t) from
      funext fun _ ↦ multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun i _ ↦ hS i) _]
    have hfin : ∀ s : Finset κ, Tendsto (fun t : ℝ ↦ ∑ i ∈ s, (w.weights i : ℝ) *
        multivariateGaussianPDFReal (m i) (S i) (EuclideanSpace.single 0 t)) atTop (𝓝 0) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => simp_rw [Finset.sum_cons]; simpa using (hcomp_tend a).add ih
    exact hfin Finset.univ
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hmix_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let k : ℕ := Nat.ceil (max 0 R)
  let r : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
  have hr_pos : 0 < r := by positivity
  let Ik : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x : EuclideanSpace ℝ (Fin 1) | |x 0 - ((k : ℝ) + 2)| < r}
  have hIk_open : IsOpen Ik :=
    isOpen_lt (continuous_abs.comp ((PiLp.continuous_apply 2 _ 0).sub continuous_const))
      continuous_const
  have hIk_pos : 0 < volume Ik :=
    hIk_open.measure_pos volume ⟨EuclideanSpace.single 0 ((k : ℝ) + 2), by simp [Ik, hr_pos]⟩
  let g : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ bumpTrainDensity x - multivariateGaussianMixturePDFReal w m S x
  have hbound_Ik : ∀ x ∈ Ik, ENNReal.ofReal (1 / 2) ≤ ‖g x‖ₑ := fun x hx ↦ by
    have hx_lt : |x 0 - ((k : ℝ) + 2)| < r := hx
    have hr_le : r ≤ 1 := by
      dsimp only [r]
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k + 1)]
    have hx_ge_R : R ≤ x 0 := by
      have hkR : R ≤ (k : ℝ) := (le_max_right 0 R).trans (Nat.le_ceil _)
      linarith [(abs_lt.mp hx_lt).1]
    have hx_single : x = EuclideanSpace.single 0 (x 0) := by ext j; fin_cases j; simp
    have hmix_lt : multivariateGaussianMixturePDFReal w m S x < 1 / 4 :=
      hx_single ▸ hR (x 0) hx_ge_R
    have hbump_ge : 3 / 4 ≤ bumpTrainDensity x := by
      rw [bumpTrainDensity_eq_tsum_bumpSpike]
      refine (?_ : 3 / 4 ≤ bumpSpike k (x 0)).trans
        ((summable_bumpSpike (x 0)).le_tsum k fun j _ ↦ bumpSpike_nonneg j (x 0))
      dsimp only [bumpSpike, tentReal]; refine le_max_of_le_right ?_
      rw [abs_mul, abs_of_pos (pow_pos two_pos (k + 1))]
      have hmul : (2 : ℝ) ^ (k + 1) * |x 0 - ((k : ℝ) + 2)| < 1 / 4 := by
        calc (2 : ℝ) ^ (k + 1) * |x 0 - ((k : ℝ) + 2)|
            < (2 : ℝ) ^ (k + 1) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
              mul_lt_mul_of_pos_left hx_lt (pow_pos two_pos (k + 1))
          _ = (1 / 4 : ℝ) * ((2 : ℝ) * (1 / 2 : ℝ)) ^ (k + 1) := by rw [mul_pow]; ring
          _ = 1 / 4 := by norm_num
      linarith
    have hdiff : 1 / 2 ≤ g x := by dsimp only [g]; linarith
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hdiff.trans (le_abs_self _))
  by_contra hlt
  push Not at hlt
  rw [eLpNorm_exponent_top] at hlt
  · have hnull : volume {x | ¬ ‖g x‖ₑ ≤ eLpNormEssSup g volume} = 0 :=
      ae_iff.mp ae_le_eLpNormEssSup
    have hsub : Ik ⊆ {x | ¬ ‖g x‖ₑ ≤ eLpNormEssSup g volume} := fun x hx hle ↦
      (hlt.trans_le (hbound_Ik x hx)).not_ge hle
    exact hIk_pos.ne' (measure_mono_null hsub hnull)
  · exact (continuous_bumpTrainDensity.measurable.sub
      (measurable_multivariateGaussianMixturePDFReal w m S)).aestronglyMeasurable

end Witnesses

end ProbabilityTheory
