module

public import PaperLib.Probability.Gaussian.Isoperimetry.MinkowskiContent
public import PaperLib.Probability.Gaussian.Isoperimetry.Profile

import PaperLib.Probability.Gaussian.Isoperimetry.Bobkov
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The Borell–Sudakov–Tsirel'son Gaussian Isoperimetric Inequality and Cheeger Constant

This module (`PaperLib.Probability.Gaussian.Isoperimetry.BorellTsirelson`) deduces the
**Borell–Sudakov–Tsirel'son Gaussian isoperimetric inequality**, exact Gaussian isoperimetric
profile, Gaussian Cheeger constant, and Cheeger-set characterizations from
`PaperLib.ProbabilityTheory.bobkov_stdGaussian_of_mem_Icc`:

1. **Smooth mollification of shifted `Metric.infDist` cutoffs**: for any nonempty measurable set
   `A : Set E` and scales `0 < δ`, `2 * δ < ε`, convolving the Lipschitz cutoff
   `x ↦ max 0 (min 1 ((ε - δ - Metric.infDist x A) / (ε - 2 * δ)))` against the normalized bump
   function `(ContDiffBump.normed _ μ)` with `μ := (stdOrthonormalBasis ℝ E).toBasis.addHaar`
   yields a `C³` function into `[0, 1]` with sharp gradient bound `1 / (ε - 2 * δ)`, uniform
   second and third derivative bounds via `HasCompactSupport.hasFDerivAt_convolution_right` and
   `norm_iteratedFDeriv_fderiv`, and exact localization `f = 1`, `fderiv ℝ f = 0` on `A` and
   `f = 0`, `fderiv ℝ f = 0` outside `Metric.thickening ε A`.
2. **Borell–Sudakov–Tsirel'son inequality**: feeding the mollified cutoff at `δ = ε ^ 2` into
   `PaperLib.ProbabilityTheory.bobkov_stdGaussian_of_mem_Icc` and passing to the `𝓝[>] 0` limit
   proves `PaperLib.ProbabilityTheory.gaussianIsop_le_lowerMinkowskiContent_stdGaussian` and its
   CDF/PDF form `PaperLib.ProbabilityTheory.gaussianPDFReal_le_lowerMinkowskiContent_stdGaussian`.
3. **Exact profile and half-space extremality**: for `[Nontrivial E]`,
   `PaperLib.ProbabilityTheory.isoperimetricProfile_stdGaussian` identifies
   `PaperLib.MeasureTheory.Measure.isoperimetricProfile (stdGaussian E) v` with
   `ENNReal.ofReal (PaperLib.ProbabilityTheory.gaussianIsop v)` on `[0, 1]`, and
   `PaperLib.ProbabilityTheory.lowerMinkowskiContent_halfSpace_eq_isoperimetricProfile` shows that
   every open or closed half-space achieves the profile at its Gaussian measure.
4. **Gaussian Cheeger theory and benchmark witnesses**: proves
   `PaperLib.ProbabilityTheory.sqrt_two_div_pi_mul_min_le_lowerMinkowskiContent_stdGaussian`,
   `PaperLib.ProbabilityTheory.cheeger_inequality_stdGaussian`,
   `PaperLib.ProbabilityTheory.cheegerConstant_stdGaussian`, origin-passing half-space Cheeger sets
   (`PaperLib.ProbabilityTheory.isCheegerSet_stdGaussian_setOf_inner_lt`,
   `PaperLib.ProbabilityTheory.isCheegerSet_stdGaussian_setOf_lt_inner`,
   `PaperLib.ProbabilityTheory.isCheegerSet_stdGaussian_setOf_inner_le`,
   `PaperLib.ProbabilityTheory.isCheegerSet_stdGaussian_setOf_le_inner`), necessity of measure
   `1 / 2` (`PaperLib.ProbabilityTheory.stdGaussian_real_eq_half_of_isCheegerSet`), dimension-0
   degeneracy (`PaperLib.ProbabilityTheory.cheegerConstant_stdGaussian_fin_zero`), and
   `EuclideanSpace ℝ (Fin 2)` benchmark witnesses.

## Main results

- `PaperLib.ProbabilityTheory.gaussianIsop_le_lowerMinkowskiContent_stdGaussian`:
  `ENNReal.ofReal (PaperLib.ProbabilityTheory.gaussianIsop ((stdGaussian E).real A)) ≤`
  `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent (stdGaussian E) A`.
- `PaperLib.ProbabilityTheory.gaussianPDFReal_le_lowerMinkowskiContent_stdGaussian`:
  PDF lower bound when `(stdGaussian E).real A = cdf (gaussianReal 0 1) t`.
- `PaperLib.ProbabilityTheory.isoperimetricProfile_stdGaussian`: exact isoperimetric profile on
  `[0, 1]` for `[Nontrivial E]`.
- `PaperLib.ProbabilityTheory.lowerMinkowskiContent_halfSpace_eq_isoperimetricProfile`: all four
  open and closed half-space families achieve
  `PaperLib.MeasureTheory.Measure.isoperimetricProfile (stdGaussian E)`.
- `PaperLib.ProbabilityTheory.sqrt_two_div_pi_mul_min_le_lowerMinkowskiContent_stdGaussian`,
  `PaperLib.ProbabilityTheory.cheeger_inequality_stdGaussian`,
  `PaperLib.ProbabilityTheory.cheegerConstant_stdGaussian`: sharp Gaussian Cheeger inequality and
  constant `ENNReal.ofReal (Real.sqrt (2 / Real.pi))`.
- `PaperLib.ProbabilityTheory.isCheegerSet_stdGaussian_setOf_inner_lt`,
  `PaperLib.ProbabilityTheory.isCheegerSet_stdGaussian_setOf_lt_inner`,
  `PaperLib.ProbabilityTheory.isCheegerSet_stdGaussian_setOf_inner_le`,
  `PaperLib.ProbabilityTheory.isCheegerSet_stdGaussian_setOf_le_inner`: origin-passing half-spaces
  are Cheeger sets for `stdGaussian E`.
- `PaperLib.ProbabilityTheory.stdGaussian_real_eq_half_of_isCheegerSet`,
  `PaperLib.ProbabilityTheory.lowerMinkowskiContent_eq_of_isCheegerSet_stdGaussian`: every Cheeger
  set of `stdGaussian E` has measure `1 / 2` and Minkowski content
  `ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹`.
- `PaperLib.ProbabilityTheory.cheegerConstant_stdGaussian_fin_zero`,
  `PaperLib.ProbabilityTheory.isoperimetricProfile_stdGaussian_fin_zero_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.not_isCheegerSet_stdGaussian_fin_zero`,
  `PaperLib.ProbabilityTheory.euclidean_fin_two_halfSpace_one_not_cheeger`,
  `PaperLib.ProbabilityTheory.euclidean_fin_two_halfSpace_union_rat_not_cheeger`: concrete
  dimension-0 and `EuclideanSpace ℝ (Fin 2)` benchmark witnesses.

## References

- Michel Ledoux, *The Concentration of Measure Phenomenon*, American Mathematical Society, 2005,
  doi:10.1090/surv/089.
- Vladimir Bogachev, *Gaussian Measures*, American Mathematical Society, 1998,
  doi:10.1090/surv/062.
- Christer Borell, *The Brunn-Minkowski inequality in Gauss space*, Inventiones Mathematicae 30
  (1975), 207–216, doi:10.1007/bf01425510.
- Michel Ledoux, *A Short Proof of the Gaussian Isoperimetric Inequality*, High Dimensional
  Probability, Birkhäuser, 1998, 229–232, doi:10.1007/978-3-0348-8829-5_12.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set ProbabilityTheory
open PaperLib.MeasureTheory PaperLib.MeasureTheory.Measure PaperLib.MeasureTheory.Isometry
open scoped Convolution ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Smooth Mollification of Shifted Distance Cutoffs -/

section Mollification

private lemma sqrt_sq_add_sq_le (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| :=
  Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]⟩

private def distCutoff {E : Type*} [PseudoMetricSpace E] (A : Set E) (ε δ : ℝ) (x : E) : ℝ :=
  max 0 (min 1 ((ε - δ - Metric.infDist x A) / (ε - 2 * δ)))

private lemma distCutoff_mem_Icc {E : Type*} [PseudoMetricSpace E] (A : Set E) (ε δ : ℝ)
    (x : E) : distCutoff A ε δ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma distCutoff_eq_one {E : Type*} [PseudoMetricSpace E] {A : Set E} {ε δ : ℝ}
    (hden : 0 < ε - 2 * δ) {x : E} (hx : Metric.infDist x A ≤ δ) :
    distCutoff A ε δ x = 1 := by
  have h1 : 1 ≤ (ε - δ - Metric.infDist x A) / (ε - 2 * δ) :=
    (one_le_div hden).mpr (by linarith)
  simp [distCutoff, min_eq_left h1]

private lemma distCutoff_eq_zero {E : Type*} [PseudoMetricSpace E] {A : Set E} {ε δ : ℝ}
    (hden : 0 < ε - 2 * δ) {x : E} (hx : ε - δ ≤ Metric.infDist x A) :
    distCutoff A ε δ x = 0 := by
  have h0 : (ε - δ - Metric.infDist x A) / (ε - 2 * δ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  simp [distCutoff, max_eq_left ((min_le_right _ _).trans h0)]

private lemma lipschitzWith_distCutoff {E : Type*} [PseudoMetricSpace E] (A : Set E) {ε δ : ℝ}
    (hden : 0 < ε - 2 * δ) :
    LipschitzWith ⟨(ε - 2 * δ)⁻¹, inv_nonneg.mpr hden.le⟩ (distCutoff A ε δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have hmax : |distCutoff A ε δ x - distCutoff A ε δ y| ≤
      |min 1 ((ε - δ - Metric.infDist x A) / (ε - 2 * δ)) -
        min 1 ((ε - δ - Metric.infDist y A) / (ε - 2 * δ))| := by
    simpa [distCutoff, abs_sub_comm] using
      abs_max_sub_max_le_max 0 (min 1 ((ε - δ - Metric.infDist x A) / (ε - 2 * δ)))
        0 (min 1 ((ε - δ - Metric.infDist y A) / (ε - 2 * δ)))
  have hmin : |min 1 ((ε - δ - Metric.infDist x A) / (ε - 2 * δ)) -
        min 1 ((ε - δ - Metric.infDist y A) / (ε - 2 * δ))| ≤
      |(ε - δ - Metric.infDist x A) / (ε - 2 * δ) -
        (ε - δ - Metric.infDist y A) / (ε - 2 * δ)| := by
    simpa using
      abs_min_sub_min_le_max 1 ((ε - δ - Metric.infDist x A) / (ε - 2 * δ))
        1 ((ε - δ - Metric.infDist y A) / (ε - 2 * δ))
  have hdiv : |(ε - δ - Metric.infDist x A) / (ε - 2 * δ) -
        (ε - δ - Metric.infDist y A) / (ε - 2 * δ)| =
      |Metric.infDist y A - Metric.infDist x A| / (ε - 2 * δ) := by
    rw [← sub_div, abs_div, abs_of_pos hden]
    congr 1; ring_nf
  have hinf : |Metric.infDist y A - Metric.infDist x A| ≤ dist x y := by
    simpa [Real.dist_eq, dist_comm, abs_sub_comm] using
      (Metric.lipschitz_infDist_pt A).dist_le_mul x y
  calc |distCutoff A ε δ x - distCutoff A ε δ y|
      ≤ |Metric.infDist y A - Metric.infDist x A| / (ε - 2 * δ) :=
        hmax.trans (hmin.trans_eq hdiv)
    _ ≤ dist x y / (ε - 2 * δ) := div_le_div_of_nonneg_right hinf hden.le
    _ = (ε - 2 * δ)⁻¹ * dist x y := by rw [div_eq_inv_mul]

private lemma norm_convolution_le_of_abs_le {E F' F'' : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    (μ : Measure E) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [IsLocallyFiniteMeasure μ] (L' : ℝ →L[ℝ] F' →L[ℝ] F'')
    (hL' : ∀ a b, ‖L' a b‖ ≤ ‖a‖ * ‖b‖) {h : E → ℝ} (hh_loc : LocallyIntegrable h μ)
    (hh_bdd : ∀ x, |h x| ≤ 1) {G : E → F'} (hGc : HasCompactSupport G) (hGcont : Continuous G)
    (x : E) : ‖(h ⋆[L', μ] G) x‖ ≤ ∫ z, ‖G z‖ ∂μ := by
  have hconv_int : Integrable (fun t ↦ L' (h t) (G (x - t))) μ :=
    (hGc.convolutionExists_right L' hh_loc hGcont x).integrable
  have hG_int : Integrable (fun z ↦ ‖G z‖) μ :=
    hGcont.norm.integrable_of_hasCompactSupport hGc.norm
  have hdom_int : Integrable (fun t ↦ ‖G (x - t)‖) μ := hG_int.comp_sub_left x
  calc ‖(h ⋆[L', μ] G) x‖
      = ‖∫ t, L' (h t) (G (x - t)) ∂μ‖ := by rw [convolution_def]
    _ ≤ ∫ t, ‖L' (h t) (G (x - t))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖G (x - t)‖ ∂μ := by
        refine integral_mono hconv_int.norm hdom_int fun t ↦ ?_
        calc ‖L' (h t) (G (x - t))‖
            ≤ ‖h t‖ * ‖G (x - t)‖ := hL' (h t) (G (x - t))
          _ ≤ 1 * ‖G (x - t)‖ :=
              mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hh_bdd t)
                (norm_nonneg _)
          _ = ‖G (x - t)‖ := one_mul _
    _ = ∫ z, ‖G z‖ ∂μ := integral_sub_left_eq_self (fun z ↦ ‖G z‖) μ x

private lemma isNegInvariant_basis_addHaar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ((stdOrthonormalBasis ℝ E).toBasis.addHaar).IsNegInvariant := by
  let μ := (stdOrthonormalBasis ℝ E).toBasis.addHaar
  refine ⟨?_⟩
  have h := MeasureTheory.Measure.map_addHaar_smul μ (by norm_num : (-1 : ℝ) ≠ 0)
  have hsmul : ((-1 : ℝ) • · : E → E) = Neg.neg := by ext x; simp
  have hfin : |((-1 : ℝ) ^ Module.finrank ℝ E)⁻¹| = 1 := by simp
  rw [hsmul, hfin, ENNReal.ofReal_one, one_smul] at h
  rw [MeasureTheory.Measure.neg_def]
  exact h

private lemma mollify_distCutoff_props {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} (hAne : A.Nonempty) {ε δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < ε) :
    ∃ f : E → ℝ,
      ContDiff ℝ 3 f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, ‖fderiv ℝ f x‖ ≤ 1 / (ε - 2 * δ)) ∧
      (∃ M₂ : ℝ, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) ∧
      (∃ M₃ : ℝ, ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) ∧
      (∀ x ∈ A, f x = 1 ∧ fderiv ℝ f x = 0) ∧
      (∀ x ∉ Metric.thickening ε A, f x = 0 ∧ fderiv ℝ f x = 0) := by
  let μ : Measure E := (stdOrthonormalBasis ℝ E).toBasis.addHaar
  have hneg : μ.IsNegInvariant := isNegInvariant_basis_addHaar
  have hden : 0 < ε - 2 * δ := sub_pos.mpr h2δ
  let K : ℝ≥0 := ⟨(ε - 2 * δ)⁻¹, inv_nonneg.mpr hden.le⟩
  have hK : (K : ℝ) = (ε - 2 * δ)⁻¹ := rfl
  let φ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g₀ : E → ℝ := φ.normed μ
  let h : E → ℝ := distCutoff A ε δ
  let L₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let f : E → ℝ := h ⋆[L₀, μ] g₀
  have hh_lip : LipschitzWith K h := lipschitzWith_distCutoff A hden
  have hh_loc : LocallyIntegrable h μ := hh_lip.continuous.locallyIntegrable
  have hh_range (x : E) : 0 ≤ h x ∧ h x ≤ 1 := distCutoff_mem_Icc A ε δ x
  have hh_abs (x : E) : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [(hh_range x).1], (hh_range x).2⟩
  have hg₀_supp : HasCompactSupport g₀ := φ.hasCompactSupport_normed
  have hg₀_cd : ContDiff ℝ 3 g₀ := φ.contDiff_normed
  have hf_cd : ContDiff ℝ 3 f := hg₀_supp.contDiff_convolution_right L₀ hh_loc hg₀_cd
  have hf_range (x : E) : 0 ≤ f x ∧ f x ≤ 1 := by
    have hfi : Integrable (fun t ↦ L₀ (h t) (g₀ (x - t))) μ :=
      (hg₀_supp.convolutionExists_right L₀ hh_loc hg₀_cd.continuous x).integrable
    have hgi : Integrable (fun t ↦ g₀ (x - t)) μ := (φ.integrable_normed (μ := μ)).comp_sub_left x
    refine ⟨integral_nonneg fun t ↦ mul_nonneg (hh_range t).1 (φ.nonneg_normed _), ?_⟩
    calc f x = ∫ t, h t * g₀ (x - t) ∂μ := rfl
      _ ≤ ∫ t, g₀ (x - t) ∂μ := by
          refine integral_mono hfi hgi fun t ↦ ?_
          simpa using mul_le_of_le_one_left (φ.nonneg_normed _) (hh_range t).2
      _ = 1 := by
          rw [integral_sub_left_eq_self g₀ μ x]
          exact φ.integral_normed
  have hf_lip : LipschitzWith K f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hswap (z : E) : f z = ∫ t, h (z - t) * g₀ t ∂μ := by
      dsimp only [f]
      rw [convolution_def]
      simpa [L₀] using integral_sub_left_eq_self (fun t ↦ h (z - t) * g₀ t) μ z
    have hint (z : E) : Integrable (fun t ↦ h (z - t) * g₀ t) μ :=
      (hg₀_supp.convolutionExists_right L₀ hh_loc hg₀_cd.continuous z).integrable_swap
    have hdiff_eq : (fun t ↦ h (x - t) * g₀ t - h (y - t) * g₀ t) =
        fun t ↦ (h (x - t) - h (y - t)) * g₀ t := by
      funext t; ring
    have hsub_int : Integrable (fun t ↦ ‖(h (x - t) - h (y - t)) * g₀ t‖) μ :=
      ((hint x).sub (hint y)).norm.congr (.of_forall fun t ↦ by simp [sub_mul])
    rw [Real.dist_eq, hswap x, hswap y, ← integral_sub (hint x) (hint y), hdiff_eq]
    calc |∫ t, (h (x - t) - h (y - t)) * g₀ t ∂μ|
        = ‖∫ t, (h (x - t) - h (y - t)) * g₀ t ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ‖(h (x - t) - h (y - t)) * g₀ t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (K : ℝ) * dist x y * g₀ t ∂μ := by
          refine integral_mono hsub_int ((φ.integrable_normed (μ := μ)).const_mul _) fun t ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
          refine mul_le_mul_of_nonneg_right ?_ (φ.nonneg_normed t)
          simpa [Real.dist_eq, dist_sub_right] using hh_lip.dist_le_mul (x - t) (y - t)
      _ = (K : ℝ) * dist x y := by
          rw [integral_const_mul, φ.integral_normed, mul_one]
  have hf_M₁ (x : E) : ‖fderiv ℝ f x‖ ≤ 1 / (ε - 2 * δ) := by
    rw [one_div, ← hK]
    exact norm_fderiv_le_of_lipschitz ℝ hf_lip
  let L₁ := L₀.precompR E
  let g₁ := fderiv ℝ g₀
  have hg₁_supp : HasCompactSupport g₁ := hg₀_supp.fderiv ℝ
  have hg₁_cd : ContDiff ℝ 2 g₁ := hg₀_cd.fderiv_right (by norm_num)
  have hf_fd1 : fderiv ℝ f = h ⋆[L₁, μ] g₁ := by
    ext1 x
    exact (hg₀_supp.hasFDerivAt_convolution_right L₀ hh_loc (hg₀_cd.of_le (by norm_num)) x).fderiv
  let L₂ := L₁.precompR E
  let g₂ := fderiv ℝ g₁
  have hg₂_supp : HasCompactSupport g₂ := hg₁_supp.fderiv ℝ
  have hg₂_cd : ContDiff ℝ 1 g₂ := hg₁_cd.fderiv_right (by norm_num)
  have hf_fd2 : fderiv ℝ (fderiv ℝ f) = h ⋆[L₂, μ] g₂ := by
    ext1 x
    rw [hf_fd1]
    exact (hg₁_supp.hasFDerivAt_convolution_right L₁ hh_loc (hg₁_cd.of_le one_le_two) x).fderiv
  let L₃ := L₂.precompR E
  let g₃ := fderiv ℝ g₂
  have hg₃_supp : HasCompactSupport g₃ := hg₂_supp.fderiv ℝ
  have hg₃_cont : Continuous g₃ := hg₂_cd.continuous_fderiv one_ne_zero
  have hf_fd3 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) = h ⋆[L₃, μ] g₃ := by
    ext1 x
    rw [hf_fd2]
    exact (hg₂_supp.hasFDerivAt_convolution_right L₂ hh_loc hg₂_cd x).fderiv
  have hL₀_bdd : ∀ a b, ‖L₀ a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
    simp [L₀, Real.norm_eq_abs]
  have hL₁_bdd : ∀ a b, ‖L₁ a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦
    (ContinuousLinearMap.opNorm_comp_le (L₀ a) b).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun c ↦ hL₀_bdd a c) (norm_nonneg b))
  have hL₂_bdd : ∀ a b, ‖L₂ a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦
    (ContinuousLinearMap.opNorm_comp_le (L₁ a) b).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun c ↦ hL₁_bdd a c) (norm_nonneg b))
  have hL₃_bdd : ∀ a b, ‖L₃ a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦
    (ContinuousLinearMap.opNorm_comp_le (L₂ a) b).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun c ↦ hL₂_bdd a c) (norm_nonneg b))
  have hf_M₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ ∫ z, ‖g₂ z‖ ∂μ := fun x ↦ by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hf_fd2]
    exact norm_convolution_le_of_abs_le μ L₂ hL₂_bdd hh_loc hh_abs hg₂_supp hg₂_cd.continuous x
  have hf_M₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ ∫ z, ‖g₃ z‖ ∂μ := fun x ↦ by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one, hf_fd3]
    exact norm_convolution_le_of_abs_le μ L₃ hL₃_bdd hh_loc hh_abs hg₃_supp hg₃_cont x
  have hf_flip (x : E) : f x = (g₀ ⋆[L₀, μ] h) x := by
    have hL₀ : L₀.flip = L₀ := by
      refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
      simp [L₀, mul_comm]
    have hsymm := convolution_symm L₀ hL₀ (μ := μ) (f := g₀) (f' := h)
    exact congrFun hsymm.symm x
  refine ⟨f, hf_cd, hf_range, hf_M₁, ⟨_, hf_M₂⟩, ⟨_, hf_M₃⟩, fun x hxA ↦ ?_, fun x hxT ↦ ?_⟩
  · have hx1 : h x = 1 :=
      distCutoff_eq_one hden (by rw [Metric.infDist_zero_of_mem hxA]; exact hδ.le)
    have hfx : f x = 1 := by
      rw [hf_flip, φ.normed_convolution_eq_right fun y hy ↦ ?_, hx1]
      exact (distCutoff_eq_one hden ((Metric.infDist_le_dist_of_mem hxA).trans hy.le)).trans
        hx1.symm
    have hmax : IsLocalMax f x :=
      Filter.Eventually.of_forall fun y ↦ (hf_range y).2.trans_eq hfx.symm
    exact ⟨hfx, hmax.fderiv_eq_zero⟩
  · have hxe : ε ≤ Metric.infDist x A := by
      simpa only [Metric.mem_thickening_iff_infDist_lt hAne, not_lt] using hxT
    have hx0 : h x = 0 := distCutoff_eq_zero hden (by linarith)
    have hfx : f x = 0 := by
      rw [hf_flip, φ.normed_convolution_eq_right fun y hy ↦ ?_, hx0]
      have hy_ge : ε - δ ≤ Metric.infDist y A := by
        have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := A)
        have hxy : dist x y < δ := by simpa [dist_comm] using Metric.mem_ball.mp hy
        linarith
      exact (distCutoff_eq_zero hden hy_ge).trans hx0.symm
    have hmin : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦ hfx.trans_le (hf_range y).1
    exact ⟨hfx, hmin.fderiv_eq_zero⟩

private lemma bobkov_thickening_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} (hA : MeasurableSet A) (hAne : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 4) :
    ∃ v : ℝ,
      (stdGaussian E).real A ≤ v ∧
      v - (stdGaussian E).real A ≤ (stdGaussian E).real (Metric.thickening ε A \ A) ∧
      gaussianIsop v ≤
        (ε * gaussianIsop (1 / 2) + (1 - 2 * ε)⁻¹) *
          ((stdGaussian E).real (Metric.thickening ε A \ A) / ε) := by
  let γ := stdGaussian E
  have hδ : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have h2δ : 2 * ε ^ 2 < ε := by nlinarith
  obtain ⟨f, hf_cd, hf_range, hf_M₁, ⟨M₂, hf_M₂⟩, ⟨M₃, hf_M₃⟩, hf_on_A, hf_out⟩ :=
    mollify_distCutoff_props hAne hδ h2δ
  have hbob := bobkov_stdGaussian_of_mem_Icc hf_cd hf_range hf_M₁ hf_M₂ hf_M₃
  let C : ℝ := gaussianIsop (1 / 2) + 1 / (ε - 2 * ε ^ 2)
  have hf_int : Integrable f γ :=
    Integrable.of_bound hf_cd.continuous.aestronglyMeasurable 1 (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hf_range x).1], (hf_range x).2⟩)
  have hA_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) γ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hTh_int : Integrable ((Metric.thickening ε A).indicator (fun _ ↦ (1 : ℝ))) γ :=
    (integrable_const (1 : ℝ)).indicator Metric.isOpen_thickening.measurableSet
  have hv_lo : γ.real A ≤ ∫ x, f x ∂γ := by
    rw [← integral_indicator_one hA]
    refine integral_mono hA_int hf_int fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp [hx, (hf_on_A x hx).1]
    · simp [hx, (hf_range x).1]
  have hv_hi : ∫ x, f x ∂γ ≤ γ.real (Metric.thickening ε A) := by
    rw [← integral_indicator_one Metric.isOpen_thickening.measurableSet]
    refine integral_mono hf_int hTh_int fun x ↦ ?_
    by_cases hx : x ∈ Metric.thickening ε A
    · simp [hx, (hf_range x).2]
    · simp [hx, (hf_out x hx).1]
  have hdiff_eq : γ.real (Metric.thickening ε A) - γ.real A =
      γ.real (Metric.thickening ε A \ A) := by
    rw [measureReal_sdiff (Metric.self_subset_thickening hε0 A) hA]
  have hR_int : Integrable (fun x ↦ Real.sqrt (gaussianIsop (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)) γ :=
    Integrable.of_bound
      ((((continuous_gaussianIsop.comp hf_cd.continuous).pow 2).add
        ((hf_cd.continuous_fderiv (by norm_num)).norm.pow 2)).sqrt.aestronglyMeasurable)
      C (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (gaussianIsop (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)
            ≤ |gaussianIsop (f x)| + |‖fderiv ℝ f x‖| := sqrt_sq_add_sq_le _ _
          _ ≤ C := by
              rw [abs_of_nonneg (gaussianIsop_nonneg _), abs_of_nonneg (norm_nonneg _)]
              exact add_le_add (gaussianIsop_le_half _) (hf_M₁ x))
  have hInd_int : Integrable ((Metric.thickening ε A \ A).indicator (fun _ ↦ C)) γ :=
    (integrable_const C).indicator (Metric.isOpen_thickening.measurableSet.diff hA)
  have hR_le : ∫ x, Real.sqrt (gaussianIsop (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂γ ≤
      C * γ.real (Metric.thickening ε A \ A) := by
    have hint_eq : ∫ x, (Metric.thickening ε A \ A).indicator (fun _ ↦ C) x ∂γ =
        C * γ.real (Metric.thickening ε A \ A) := by
      rw [integral_indicator (Metric.isOpen_thickening.measurableSet.diff hA), setIntegral_const,
        smul_eq_mul, mul_comm]
    rw [← hint_eq]
    refine integral_mono hR_int hInd_int fun x ↦ ?_
    by_cases hxT : x ∈ Metric.thickening ε A
    · by_cases hxA : x ∈ A
      · obtain ⟨hfx, hfdx⟩ := hf_on_A x hxA
        simp [hxT, hxA, hfx, hfdx]
      · simp only [Set.mem_sdiff, hxT, hxA, not_false_eq_true, and_self, Set.indicator_of_mem]
        calc Real.sqrt (gaussianIsop (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)
            ≤ |gaussianIsop (f x)| + |‖fderiv ℝ f x‖| := sqrt_sq_add_sq_le _ _
          _ ≤ C := by
              rw [abs_of_nonneg (gaussianIsop_nonneg _), abs_of_nonneg (norm_nonneg _)]
              exact add_le_add (gaussianIsop_le_half _) (hf_M₁ x)
    · obtain ⟨hfx, hfdx⟩ := hf_out x hxT
      simp [hxT, hfx, hfdx]
  have hbob_scaled : gaussianIsop (∫ x, f x ∂γ) ≤
      (ε * gaussianIsop (1 / 2) + (1 - 2 * ε)⁻¹) *
        (γ.real (Metric.thickening ε A \ A) / ε) := by
    refine (hbob.trans hR_le).trans_eq ?_
    have h12ε : 1 - 2 * ε ≠ 0 := by linarith
    have hfac : C = (ε * gaussianIsop (1 / 2) + (1 - 2 * ε)⁻¹) / ε := by
      dsimp [C]
      have hsq : ε - 2 * ε ^ 2 = ε * (1 - 2 * ε) := by ring
      rw [hsq]
      field_simp [hε0.ne', h12ε]
    rw [hfac]
    ring
  exact ⟨∫ x, f x ∂γ, hv_lo, by linarith, hbob_scaled⟩

end Mollification

/-! ### 2. The Borell–Sudakov–Tsirel'son Gaussian Isoperimetric Inequality -/

section BorellTsirelson

/-- **Borell–Sudakov–Tsirel'son Gaussian isoperimetric inequality**: for every measurable subset `A`
of a finite-dimensional real inner product space `E` equipped with `stdGaussian E`,
`ENNReal.ofReal (PaperLib.ProbabilityTheory.gaussianIsop ((stdGaussian E).real A)) ≤`
`PaperLib.MeasureTheory.Measure.lowerMinkowskiContent (stdGaussian E) A`.
-/
theorem gaussianIsop_le_lowerMinkowskiContent_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : Set E} (hA : MeasurableSet A) :
    ENNReal.ofReal (gaussianIsop ((stdGaussian E).real A)) ≤
      lowerMinkowskiContent (stdGaussian E) A := by
  classical
  let γ := stdGaussian E
  by_cases hv : γ.real A ∈ Set.Ioo (0 : ℝ) 1
  swap
  · rw [gaussianIsop_of_notMem hv, ENNReal.ofReal_zero]
    exact zero_le
  have hAne : A.Nonempty := by
    by_contra hAE
    rw [Set.not_nonempty_iff_eq_empty] at hAE
    simp [hAE] at hv
  by_contra hlt
  rw [not_le] at hlt
  have hL_ne_top : lowerMinkowskiContent γ A ≠ ⊤ := (hlt.trans_le le_top).ne
  have hL_lt : (lowerMinkowskiContent γ A).toReal < gaussianIsop (γ.real A) := by
    have hlt' : ENNReal.ofReal (lowerMinkowskiContent γ A).toReal <
        ENNReal.ofReal (gaussianIsop (γ.real A)) := by
      simpa [ENNReal.ofReal_toReal hL_ne_top] using hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (gaussianIsop_pos_of_mem_Ioo hv)).mp hlt'
  let r : ℝ := ((lowerMinkowskiContent γ A).toReal + gaussianIsop (γ.real A)) / 2
  have hr_pos : 0 < r := by
    dsimp [r]; linarith [ENNReal.toReal_nonneg (a := lowerMinkowskiContent γ A),
      gaussianIsop_pos_of_mem_Ioo hv]
  have hr_gt : lowerMinkowskiContent γ A < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hL_ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr (by dsimp [r]; linarith)
  have hr_lt : r < gaussianIsop (γ.real A) := by dsimp [r]; linarith
  let Q : ℝ → ℝ≥0∞ := fun ε ↦ γ (Metric.thickening ε A \ A) / ENNReal.ofReal ε
  have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), Q ε < ENNReal.ofReal r := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hle : ENNReal.ofReal r ≤ lowerMinkowskiContent γ A := by
      rw [lowerMinkowskiContent_def]
      exact le_liminf_of_le (by isBoundedDefault) (hnot.mono fun ε hε ↦ not_lt.mp hε)
    exact hr_gt.not_ge hle
  let S : Set ℝ := {ε : ℝ | Q ε < ENNReal.ofReal r}
  have hne : Filter.NeBot (𝓝[>] (0 : ℝ) ⊓ Filter.principal S) := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    exact (hfreq.and_eventually hU).exists.imp fun x hx ↦ ⟨hx.2, hx.1⟩
  let l : Filter ℝ := 𝓝[>] (0 : ℝ) ⊓ Filter.principal S
  have hl_le : l ≤ 𝓝[>] (0 : ℝ) := inf_le_left
  have hl_S : ∀ᶠ ε in l, ε ∈ S := mem_inf_of_right (mem_principal_self S)
  have hl_Ioo : ∀ᶠ ε in l, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    hl_le (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
  let vfn : ℝ → ℝ := fun ε ↦
    if h : ε ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ ε ∈ S then
      (bobkov_thickening_bound hA hAne h.1.1 h.1.2).choose
    else γ.real A
  have hv_spec : ∀ᶠ ε in l,
      γ.real A ≤ vfn ε ∧ vfn ε - γ.real A ≤ r * ε ∧
        gaussianIsop (vfn ε) ≤ (ε * gaussianIsop (1 / 2) + (1 - 2 * ε)⁻¹) * r := by
    filter_upwards [hl_Ioo, hl_S] with ε hε hεS
    have hch := (bobkov_thickening_bound hA hAne hε.1 hε.2).choose_spec
    have hvfn_eq : vfn ε = (bobkov_thickening_bound hA hAne hε.1 hε.2).choose := by
      dsimp only [vfn]
      split_ifs with h'
      · rfl
      · exact absurd ⟨hε, hεS⟩ h'
    have hQ_lt : Q ε < ENNReal.ofReal r := hεS
    have hmeas_lt : γ (Metric.thickening ε A \ A) < ENNReal.ofReal (r * ε) := by
      rw [ENNReal.ofReal_mul hr_pos.le]
      exact (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hε.1).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp hQ_lt
    have hm_le : γ.real (Metric.thickening ε A \ A) ≤ r * ε := by
      rw [measureReal_def]
      have h1 : ENNReal.ofReal (γ (Metric.thickening ε A \ A)).toReal ≤ ENNReal.ofReal (r * ε) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top γ _)]
        exact hmeas_lt.le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr_pos.le hε.1.le)).mp h1
    have hdiv_le : γ.real (Metric.thickening ε A \ A) / ε ≤ r :=
      (div_le_iff₀ hε.1).mpr hm_le
    have hfac_nn : 0 ≤ ε * gaussianIsop (1 / 2) + (1 - 2 * ε)⁻¹ := by
      have h12 : 0 < 1 - 2 * ε := by linarith [hε.2]
      exact add_nonneg (mul_nonneg hε.1.le (gaussianIsop_nonneg _)) (inv_nonneg.mpr h12.le)
    rw [hvfn_eq]
    exact ⟨hch.1, hch.2.1.trans hm_le,
      hch.2.2.trans (mul_le_mul_of_nonneg_left hdiv_le hfac_nn)⟩
  have hε_tend : Tendsto (fun ε : ℝ ↦ ε) l (𝓝 0) :=
    hl_le.trans nhdsWithin_le_nhds
  have hv_tend : Tendsto vfn l (𝓝 (γ.real A)) := by
    have hr_tend : Tendsto (fun ε : ℝ ↦ γ.real A + r * ε) l (𝓝 (γ.real A)) := by
      simpa using (tendsto_const_nhds (x := γ.real A)).add (hε_tend.const_mul r)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_tend
      (hv_spec.mono fun _ h ↦ h.1) (hv_spec.mono fun _ h ↦ by linarith [h.2.1])
  have hLHS_tend : Tendsto (fun ε ↦ gaussianIsop (vfn ε)) l (𝓝 (gaussianIsop (γ.real A))) :=
    continuous_gaussianIsop.continuousAt.tendsto.comp hv_tend
  have hRHS_tend :
      Tendsto (fun ε : ℝ ↦ (ε * gaussianIsop (1 / 2) + (1 - 2 * ε)⁻¹) * r) l (𝓝 r) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε * gaussianIsop (1 / 2) + (1 - 2 * ε)⁻¹) l (𝓝 1) := by
      have hsub : Tendsto (fun ε : ℝ ↦ 1 - 2 * ε) l (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hε_tend.const_mul 2)
      simpa using (hε_tend.mul_const (gaussianIsop (1 / 2))).add (hsub.inv₀ one_ne_zero)
    simpa using h1.mul_const r
  have hle : gaussianIsop (γ.real A) ≤ r :=
    le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (hv_spec.mono fun _ h ↦ h.2.2)
  linarith

/-- **Borell–Sudakov–Tsirel'son Gaussian PDF lower bound**: if `A : Set E` is measurable with
`(stdGaussian E).real A = cdf (gaussianReal 0 1) t`, then `ENNReal.ofReal (gaussianPDFReal 0 1 t) ≤`
`PaperLib.MeasureTheory.Measure.lowerMinkowskiContent (stdGaussian E) A`. -/
theorem gaussianPDFReal_le_lowerMinkowskiContent_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : Set E} (hA : MeasurableSet A) {t : ℝ}
    (ht : (stdGaussian E).real A = cdf (gaussianReal 0 1) t) :
    ENNReal.ofReal (gaussianPDFReal 0 1 t) ≤ lowerMinkowskiContent (stdGaussian E) A := by
  simpa [ht, gaussianIsop_cdf] using gaussianIsop_le_lowerMinkowskiContent_stdGaussian hA

end BorellTsirelson

/-! ### 3. Exact Gaussian Isoperimetric Profile and Half-Space Extremality -/

section ProfileAndHalfSpaces

private lemma map_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ‖ν‖ = 1) :
    (stdGaussian E).map (fun x : E ↦ ⟪x, ν⟫_ℝ) = gaussianReal 0 1 := by
  let L : StrongDual ℝ E := innerSL ℝ ν
  have hL_apply : (fun x : E ↦ ⟪x, ν⟫_ℝ) = L :=
    funext fun x ↦ by simpa [L, innerSL_apply_apply] using real_inner_comm ν x
  have hnorm : ‖L‖ = 1 := by simpa [L] using (innerSL_apply_norm (𝕜 := ℝ) ν).trans hν
  rw [hL_apply, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hnorm, one_pow, Real.toNNReal_one]

private lemma thickening_setOf_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Metric.thickening ε {x : E | ⟪x, ν⟫_ℝ ≤ c} = {x : E | ⟪x, ν⟫_ℝ < c + ε} := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx
    have hcs : ⟪x - z, ν⟫_ℝ ≤ ‖x - z‖ * ‖ν‖ := real_inner_le_norm (x - z) ν
    rw [hν, mul_one, ← dist_eq_norm] at hcs
    have hsub : ⟪x, ν⟫_ℝ - ⟪z, ν⟫_ℝ = ⟪x - z, ν⟫_ℝ := (inner_sub_left x z ν).symm
    have hz' : ⟪z, ν⟫_ℝ ≤ c := hz
    change ⟪x, ν⟫_ℝ < c + ε
    linarith
  · rw [← thickening_setOf_inner_lt hν c hε]
    intro y hy
    obtain ⟨z, hz, hzy⟩ := Metric.mem_thickening_iff.mp hy
    exact Metric.mem_thickening_iff.mpr ⟨z, le_of_lt (Set.mem_ofPred_eq.mp hz), hzy⟩

private lemma stdGaussian_setOf_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    stdGaussian E {x : E | ⟪x, ν⟫_ℝ ≤ c} = ENNReal.ofReal (cdf (gaussianReal 0 1) c) := by
  have hmeas : Measurable (fun x : E ↦ ⟪x, ν⟫_ℝ) := by fun_prop
  rw [show {x : E | ⟪x, ν⟫_ℝ ≤ c} = (fun x : E ↦ ⟪x, ν⟫_ℝ) ⁻¹' Set.Iic c from rfl,
    ← MeasureTheory.Measure.map_apply hmeas measurableSet_Iic, map_inner_stdGaussian hν,
    ofReal_cdf (gaussianReal 0 1) c]

private lemma stdGaussian_setOf_lt_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    stdGaussian E {x : E | c < ⟪x, ν⟫_ℝ} = ENNReal.ofReal (cdf (gaussianReal 0 1) (-c)) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hmeas : Measurable e := e.continuous.measurable
  rw [show {x : E | c < ⟪x, ν⟫_ℝ} = e ⁻¹' {x : E | ⟪x, ν⟫_ℝ < -c} from by
      ext x; simp [e, inner_neg_left, neg_lt_neg_iff],
    ← MeasureTheory.Measure.map_apply hmeas (measurableSet_lt (by fun_prop) measurable_const),
    stdGaussian_map e, stdGaussian_setOf_inner_lt hν (-c)]

private lemma stdGaussian_setOf_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    stdGaussian E {x : E | c ≤ ⟪x, ν⟫_ℝ} = ENNReal.ofReal (cdf (gaussianReal 0 1) (-c)) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hmeas : Measurable e := e.continuous.measurable
  rw [show {x : E | c ≤ ⟪x, ν⟫_ℝ} = e ⁻¹' {x : E | ⟪x, ν⟫_ℝ ≤ -c} from by
      ext x; simp [e, inner_neg_left, neg_le_neg_iff],
    ← MeasureTheory.Measure.map_apply hmeas (measurableSet_le (by fun_prop) measurable_const),
    stdGaussian_map e, stdGaussian_setOf_inner_le hν (-c)]

private lemma lowerMinkowskiContent_stdGaussian_setOf_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    lowerMinkowskiContent (stdGaussian E) {x : E | ⟪x, ν⟫_ℝ ≤ c} =
      ENNReal.ofReal (gaussianPDFReal 0 1 c) := by
  rw [lowerMinkowskiContent_def]
  have hd : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 c) (c + 0) := by
    simpa only [add_zero] using TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero c
  have hslope : Filter.Tendsto (slope (fun ε : ℝ ↦ cdf (gaussianReal 0 1) (c + ε)) 0)
      (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 c)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1
      (by simpa [Function.comp_def] using
        (hd.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add c)).hasDerivWithinAt)
  refine Filter.Tendsto.liminf_eq ((ENNReal.tendsto_ofReal hslope).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hdiff : Metric.thickening ε {x : E | ⟪x, ν⟫_ℝ ≤ c} \ {x : E | ⟪x, ν⟫_ℝ ≤ c} =
      (fun x : E ↦ ⟪x, ν⟫_ℝ) ⁻¹' Set.Ioo c (c + ε) := by
    rw [thickening_setOf_inner_le hν c hε]
    ext x; simp [Set.mem_Ioo, and_comm, not_le]
  have hreal : (gaussianReal 0 1).real (Set.Ioo c (c + ε)) =
      cdf (gaussianReal 0 1) (c + ε) - cdf (gaussianReal 0 1) c := by
    simpa using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (le_add_of_nonneg_right hε.le) Subset.rfl Set.Ioo_subset_Icc_self
  rw [hdiff, ← MeasureTheory.Measure.map_apply (by fun_prop) measurableSet_Ioo,
    map_inner_stdGaussian hν, ← ofReal_measureReal (measure_ne_top (gaussianReal 0 1) _), hreal,
    ← ENNReal.ofReal_div_of_pos hε, slope_def_field, sub_zero, add_zero]

private lemma lowerMinkowskiContent_stdGaussian_setOf_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    lowerMinkowskiContent (stdGaussian E) {x : E | c ≤ ⟪x, ν⟫_ℝ} =
      ENNReal.ofReal (gaussianPDFReal 0 1 c) := by
  let e : E ≃ᵢ E := (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
  have he_map : (stdGaussian E).map e = stdGaussian E := stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  rw [show {x : E | c ≤ ⟪x, ν⟫_ℝ} = e ⁻¹' {x : E | ⟪x, ν⟫_ℝ ≤ -c} from
      by ext x; simp [e, inner_neg_left, neg_le_neg_iff],
    lowerMinkowskiContent_preimage e (stdGaussian E), he_map,
    lowerMinkowskiContent_stdGaussian_setOf_inner_le hν (-c),
    TauCeti.Probability.gaussianPDFReal_zero_neg]

/-- **Exact Gaussian isoperimetric profile**: on any nontrivial finite-dimensional real inner
product space `E` equipped with `stdGaussian E`,
`PaperLib.MeasureTheory.Measure.isoperimetricProfile (stdGaussian E) v =`
`ENNReal.ofReal (PaperLib.ProbabilityTheory.gaussianIsop v)` for every `v ∈ Set.Icc 0 1`. -/
theorem isoperimetricProfile_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    isoperimetricProfile (stdGaussian E) v = ENNReal.ofReal (gaussianIsop v) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hv.1 with rfl | hv0
    · simpa [gaussianIsop_zero] using
        isoperimetricProfile_le (stdGaussian E) MeasurableSet.empty (by simp)
    rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · simpa [gaussianIsop_one] using
        isoperimetricProfile_le (stdGaussian E) MeasurableSet.univ (by simp)
    have hv_ioo : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv0, hv1⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    let ν : E := (‖x‖⁻¹ : ℝ) • x
    have hν : ‖ν‖ = 1 := norm_smul_inv_norm hx
    let t : ℝ := (gaussianReal 0 1).quantile v
    let H : Set E := {y : E | ⟪y, ν⟫_ℝ < t}
    have hHm : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
    have hHv : (stdGaussian E).real H = v := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [stdGaussian_real_setOf_inner_lt hν t,
        MeasureTheory.Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hv_ioo.1 hv_ioo.2]
    have hHM : lowerMinkowskiContent (stdGaussian E) H = ENNReal.ofReal (gaussianIsop v) := by
      rw [lowerMinkowskiContent_stdGaussian_setOf_inner_lt hν t,
        gaussianIsop_apply_of_mem_Ioo hv_ioo]
    exact (isoperimetricProfile_le (stdGaussian E) hHm hHv).trans_eq hHM
  · refine le_isoperimetricProfile (stdGaussian E) fun A hA hAv ↦ ?_
    rw [← hAv]
    exact gaussianIsop_le_lowerMinkowskiContent_stdGaussian hA

/-- **Half-space extremality**: every open or closed half-space defined by a unit normal `ν : E`
(`‖ν‖ = 1`) and threshold `c : ℝ` achieves
`PaperLib.MeasureTheory.Measure.isoperimetricProfile (stdGaussian E)` at its Gaussian measure. -/
theorem lowerMinkowskiContent_halfSpace_eq_isoperimetricProfile
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    lowerMinkowskiContent (stdGaussian E) {x : E | ⟪x, ν⟫_ℝ < c} =
        isoperimetricProfile (stdGaussian E) ((stdGaussian E).real {x : E | ⟪x, ν⟫_ℝ < c}) ∧
      lowerMinkowskiContent (stdGaussian E) {x : E | ⟪x, ν⟫_ℝ ≤ c} =
        isoperimetricProfile (stdGaussian E) ((stdGaussian E).real {x : E | ⟪x, ν⟫_ℝ ≤ c}) ∧
      lowerMinkowskiContent (stdGaussian E) {x : E | c < ⟪x, ν⟫_ℝ} =
        isoperimetricProfile (stdGaussian E) ((stdGaussian E).real {x : E | c < ⟪x, ν⟫_ℝ}) ∧
      lowerMinkowskiContent (stdGaussian E) {x : E | c ≤ ⟪x, ν⟫_ℝ} =
        isoperimetricProfile (stdGaussian E) ((stdGaussian E).real {x : E | c ≤ ⟪x, ν⟫_ℝ}) := by
  have hnt : Nontrivial E := ⟨⟨ν, 0, fun h ↦ by simp [h] at hν⟩⟩
  have h_aux {H : Set E} {t : ℝ}
      (hH_real : (stdGaussian E).real H = cdf (gaussianReal 0 1) t)
      (hH_mink : lowerMinkowskiContent (stdGaussian E) H = ENNReal.ofReal (gaussianPDFReal 0 1 t)) :
      lowerMinkowskiContent (stdGaussian E) H =
        isoperimetricProfile (stdGaussian E) ((stdGaussian E).real H) := by
    have hv : (stdGaussian E).real H ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (subset_univ H)).trans_eq probReal_univ⟩
    rw [isoperimetricProfile_stdGaussian hv, hH_real, gaussianIsop_cdf, hH_mink]
  refine ⟨h_aux (stdGaussian_real_setOf_inner_lt hν c)
      (lowerMinkowskiContent_stdGaussian_setOf_inner_lt hν c),
    h_aux (by rw [MeasureTheory.Measure.real_def, stdGaussian_setOf_inner_le hν c,
        ENNReal.toReal_ofReal (cdf_nonneg _ c)])
      (lowerMinkowskiContent_stdGaussian_setOf_inner_le hν c),
    h_aux (t := -c) (by rw [MeasureTheory.Measure.real_def, stdGaussian_setOf_lt_inner hν c,
        ENNReal.toReal_ofReal (cdf_nonneg _ _)])
      (by rw [lowerMinkowskiContent_stdGaussian_setOf_lt_inner hν c,
        TauCeti.Probability.gaussianPDFReal_zero_neg]),
    h_aux (t := -c) (by rw [MeasureTheory.Measure.real_def, stdGaussian_setOf_le_inner hν c,
        ENNReal.toReal_ofReal (cdf_nonneg _ _)])
      (by rw [lowerMinkowskiContent_stdGaussian_setOf_le_inner hν c,
        TauCeti.Probability.gaussianPDFReal_zero_neg])⟩

end ProfileAndHalfSpaces

/-! ### 4. Gaussian Cheeger Inequality, Cheeger Constant, and Cheeger Sets -/

section Cheeger

/-- **Gaussian Cheeger profile lower bound on sets**: for every measurable `A : Set E`,
`ENNReal.ofReal (Real.sqrt (2 / Real.pi) * min ((stdGaussian E).real A)`
`(1 - (stdGaussian E).real A)) ≤`
`PaperLib.MeasureTheory.Measure.lowerMinkowskiContent (stdGaussian E) A`. -/
theorem sqrt_two_div_pi_mul_min_le_lowerMinkowskiContent_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : Set E} (hA : MeasurableSet A) :
    ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
        min ((stdGaussian E).real A) (1 - (stdGaussian E).real A)) ≤
      lowerMinkowskiContent (stdGaussian E) A := by
  have hv : (stdGaussian E).real A ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩
  exact (ENNReal.ofReal_le_ofReal (sqrt_two_div_pi_mul_min_le_gaussianIsop hv)).trans
    (gaussianIsop_le_lowerMinkowskiContent_stdGaussian hA)

/-- **Sharp Gaussian Cheeger inequality**: for every measurable `A : Set E`,
`min (stdGaussian E A) (1 - stdGaussian E A) ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *`
`PaperLib.MeasureTheory.Measure.lowerMinkowskiContent (stdGaussian E) A`. -/
theorem cheeger_inequality_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : Set E} (hA : MeasurableSet A) :
    min (stdGaussian E A) (1 - stdGaussian E A) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * lowerMinkowskiContent (stdGaussian E) A := by
  have h1 : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  have h2 : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (div_pos Real.pi_pos two_pos)
  have hprod : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (div_pos Real.pi_pos two_pos).le]
    have hmul : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hmul, Real.sqrt_one]
  have hmin_eq : min (stdGaussian E A) (1 - stdGaussian E A) =
      ENNReal.ofReal (min ((stdGaussian E).real A) (1 - (stdGaussian E).real A)) := by
    have hfin := measure_ne_top (stdGaussian E) A
    rw [ENNReal.ofReal_min, ofReal_measureReal hfin,
      ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal hfin]
  have hle := sqrt_two_div_pi_mul_min_le_lowerMinkowskiContent_stdGaussian hA
  rw [ENNReal.ofReal_mul h1.le, ← hmin_eq] at hle
  calc min (stdGaussian E A) (1 - stdGaussian E A)
      = ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
          (ENNReal.ofReal (Real.sqrt (2 / Real.pi)) *
            min (stdGaussian E A) (1 - stdGaussian E A)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul h2.le, hprod, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * lowerMinkowskiContent (stdGaussian E) A :=
        mul_le_mul_right hle _

private lemma ofReal_half_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← one_div]

private lemma inv_sqrt_two_pi_div_half :
    (Real.sqrt (2 * Real.pi))⁻¹ / (1 / 2 : ℝ) = Real.sqrt (2 / Real.pi) := by
  rw [div_eq_mul_inv, inv_div, div_one, mul_comm]
  nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  congr 1; field_simp [Real.pi_ne_zero]

private lemma half_sub_half_ennreal : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
  rw [← ofReal_half_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

/-- **Gaussian Cheeger constant**: on any nontrivial finite-dimensional real inner product space
`E` equipped with `stdGaussian E`,
`PaperLib.MeasureTheory.Measure.cheegerConstant (stdGaussian E) =`
`ENNReal.ofReal (Real.sqrt (2 / Real.pi))`. -/
theorem cheegerConstant_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    cheegerConstant (stdGaussian E) = ENNReal.ofReal (Real.sqrt (2 / Real.pi)) := by
  rw [cheegerConstant_eq_iInf_isoperimetricProfile (stdGaussian E)]
  refine le_antisymm ?_ ?_
  · refine (iInf₂_le (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).trans_eq ?_
    rw [isoperimetricProfile_stdGaussian ⟨by norm_num, by norm_num⟩, gaussianIsop_half]
    have hmin : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
    rw [hmin, ← ENNReal.ofReal_div_of_pos (by norm_num), inv_sqrt_two_pi_div_half]
  · refine le_iInf₂ fun v hv ↦ ?_
    have hd_pos : 0 < min v (1 - v) := lt_min hv.1 (sub_pos.mpr hv.2)
    have hd0 : ENNReal.ofReal (min v (1 - v)) ≠ 0 := (ENNReal.ofReal_pos.mpr hd_pos).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl ENNReal.ofReal_ne_top),
      isoperimetricProfile_stdGaussian (Ioo_subset_Icc_self hv),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (sqrt_two_div_pi_mul_min_le_gaussianIsop (Ioo_subset_Icc_self hv))

private lemma isCheegerSet_stdGaussian_of_eq_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} (hAm : MeasurableSet A) (hA_meas : stdGaussian E A = 1 / 2)
    (hA_mink : lowerMinkowskiContent (stdGaussian E) A =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹) :
    IsCheegerSet (stdGaussian E) A := by
  have hnt : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
    · simp only [measure_empty] at hA_meas
      have h0 := congrArg ENNReal.toReal hA_meas
      norm_num at h0
    · have hAu : A = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hAu, measure_univ] at hA_meas
      have h1 := congrArg ENNReal.toReal hA_meas
      norm_num at h1
  rw [isCheegerSet_iff]
  refine ⟨hAm, by rw [hA_meas]; norm_num, by rw [hA_meas, measure_univ]; norm_num, ?_⟩
  rw [hA_meas, hA_mink, measure_univ, cheegerConstant_stdGaussian, half_sub_half_ennreal,
    min_self, ← ofReal_half_eq, ← ENNReal.ofReal_div_of_pos (by norm_num),
    inv_sqrt_two_pi_div_half]

/-- For every unit vector `ν : E` (`‖ν‖ = 1`), the open origin-passing half-space
`{x : E | ⟪x, ν⟫_ℝ < 0}` is a Cheeger set for `stdGaussian E`. -/
theorem isCheegerSet_stdGaussian_setOf_inner_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : E} (hν : ‖ν‖ = 1) :
    IsCheegerSet (stdGaussian E) {x : E | ⟪x, ν⟫_ℝ < 0} :=
  isCheegerSet_stdGaussian_of_eq_half (measurableSet_lt (by fun_prop) measurable_const)
    (by rw [stdGaussian_setOf_inner_lt hν 0,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, ofReal_half_eq])
    (by rw [lowerMinkowskiContent_stdGaussian_setOf_inner_lt hν 0,
      TauCeti.Probability.gaussianPDFReal_zero_one]; simp)

/-- For every unit vector `ν : E` (`‖ν‖ = 1`), the open origin-passing half-space
`{x : E | 0 < ⟪x, ν⟫_ℝ}` is a Cheeger set for `stdGaussian E`. -/
theorem isCheegerSet_stdGaussian_setOf_lt_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : E} (hν : ‖ν‖ = 1) :
    IsCheegerSet (stdGaussian E) {x : E | 0 < ⟪x, ν⟫_ℝ} :=
  isCheegerSet_stdGaussian_of_eq_half (measurableSet_lt measurable_const (by fun_prop))
    (by rw [stdGaussian_setOf_lt_inner hν 0, neg_zero,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, ofReal_half_eq])
    (by rw [lowerMinkowskiContent_stdGaussian_setOf_lt_inner hν 0,
      TauCeti.Probability.gaussianPDFReal_zero_one]; simp)

/-- For every unit vector `ν : E` (`‖ν‖ = 1`), the closed origin-passing half-space
`{x : E | ⟪x, ν⟫_ℝ ≤ 0}` is a Cheeger set for `stdGaussian E`. -/
theorem isCheegerSet_stdGaussian_setOf_inner_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : E} (hν : ‖ν‖ = 1) :
    IsCheegerSet (stdGaussian E) {x : E | ⟪x, ν⟫_ℝ ≤ 0} :=
  isCheegerSet_stdGaussian_of_eq_half (measurableSet_le (by fun_prop) measurable_const)
    (by rw [stdGaussian_setOf_inner_le hν 0,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, ofReal_half_eq])
    (by rw [lowerMinkowskiContent_stdGaussian_setOf_inner_le hν 0,
      TauCeti.Probability.gaussianPDFReal_zero_one]; simp)

/-- For every unit vector `ν : E` (`‖ν‖ = 1`), the closed origin-passing half-space
`{x : E | 0 ≤ ⟪x, ν⟫_ℝ}` is a Cheeger set for `stdGaussian E`. -/
theorem isCheegerSet_stdGaussian_setOf_le_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : E} (hν : ‖ν‖ = 1) :
    IsCheegerSet (stdGaussian E) {x : E | 0 ≤ ⟪x, ν⟫_ℝ} :=
  isCheegerSet_stdGaussian_of_eq_half (measurableSet_le measurable_const (by fun_prop))
    (by rw [stdGaussian_setOf_le_inner hν 0, neg_zero,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, ofReal_half_eq])
    (by rw [lowerMinkowskiContent_stdGaussian_setOf_le_inner hν 0,
      TauCeti.Probability.gaussianPDFReal_zero_one]; simp)

private lemma nontrivial_of_isCheegerSet_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {S : Set E} (hS : IsCheegerSet (stdGaussian E) S) : Nontrivial E := by
  obtain ⟨_, hS0, hS1, _⟩ := isCheegerSet_iff.mp hS
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
  · simp at hS0
  · have hSu : S = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hSu] at hS1
    exact lt_irrefl _ hS1

/-- **Necessary volume of Gaussian Cheeger sets**: every Cheeger set `S` of `stdGaussian E`
necessarily has Gaussian measure `(stdGaussian E).real S = 1 / 2`. -/
theorem stdGaussian_real_eq_half_of_isCheegerSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsCheegerSet (stdGaussian E) S) :
    (stdGaussian E).real S = 1 / 2 := by
  have hnt : Nontrivial E := nontrivial_of_isCheegerSet_stdGaussian hS
  obtain ⟨hSm, hS0, hS1, hratio⟩ := isCheegerSet_iff.mp hS
  let v : ℝ := (stdGaussian E).real S
  have hv0 : 0 < v := ENNReal.toReal_pos hS0.ne' (measure_ne_top _ _)
  have hv1 : v < 1 := by
    simpa [v, measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_strict_mono ENNReal.one_ne_top (by simpa [measure_univ] using hS1)
  have hmin_pos : 0 < min v (1 - v) := lt_min hv0 (sub_pos.mpr hv1)
  have hmin_eq : min (stdGaussian E S) (stdGaussian E Set.univ - stdGaussian E S) =
      ENNReal.ofReal (min v (1 - v)) := by
    have hfin := measure_ne_top (stdGaussian E) S
    rw [measure_univ, ENNReal.ofReal_min, ofReal_measureReal hfin,
      ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal hfin]
  rw [cheegerConstant_stdGaussian, hmin_eq] at hratio
  have hle_ratio : ENNReal.ofReal (gaussianIsop v / min v (1 - v)) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi)) := by
    rw [ENNReal.ofReal_div_of_pos hmin_pos, ← hratio]
    exact ENNReal.div_le_div_right (gaussianIsop_le_lowerMinkowskiContent_stdGaussian hSm) _
  have hle_real : gaussianIsop v ≤ Real.sqrt (2 / Real.pi) * min v (1 - v) := by
    have h1 := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle_ratio
    exact (div_le_iff₀ hmin_pos).mp h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (sqrt_two_div_pi_mul_min_lt_gaussianIsop (Or.inl ⟨hv0, hlt⟩)).not_ge hle_real
  · exact (sqrt_two_div_pi_mul_min_lt_gaussianIsop (Or.inr ⟨hgt, hv1⟩)).not_ge hle_real

/-- Every Cheeger set `S` of `stdGaussian E` has lower Minkowski content equal to
`ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹`. -/
theorem lowerMinkowskiContent_eq_of_isCheegerSet_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsCheegerSet (stdGaussian E) S) :
    lowerMinkowskiContent (stdGaussian E) S = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hnt : Nontrivial E := nontrivial_of_isCheegerSet_stdGaussian hS
  have hv : (stdGaussian E).real S = 1 / 2 := stdGaussian_real_eq_half_of_isCheegerSet hS
  have hS_meas : stdGaussian E S = 1 / 2 := by
    rw [← ofReal_measureReal (measure_ne_top _ S), hv, ofReal_half_eq]
  have hmin : min (stdGaussian E S) (stdGaussian E Set.univ - stdGaussian E S) =
      ENNReal.ofReal (1 / 2) := by
    rw [hS_meas, measure_univ, half_sub_half_ennreal, min_self, ofReal_half_eq]
  have hratio := hS.cheegerRatio_eq
  rw [cheegerConstant_stdGaussian, hmin] at hratio
  have hmul : lowerMinkowskiContent (stdGaussian E) S =
      ENNReal.ofReal (Real.sqrt (2 / Real.pi)) * ENNReal.ofReal (1 / 2) := by
    rw [← hratio, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top]
  rw [hmul, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  rw [← inv_sqrt_two_pi_div_half]
  ring

end Cheeger

/-! ### 5. Dimension-Zero Degeneracy and Two-Dimensional Benchmark Witnesses -/

section Witnesses

/-- **Dimension-zero Cheeger degeneracy**: on `EuclideanSpace ℝ (Fin 0)`, there are no measurable
sets of measure strictly between `0` and `1`, so
`PaperLib.MeasureTheory.Measure.cheegerConstant (stdGaussian (EuclideanSpace ℝ (Fin 0))) = ⊤`. -/
theorem cheegerConstant_stdGaussian_fin_zero :
    cheegerConstant (stdGaussian (EuclideanSpace ℝ (Fin 0))) = ⊤ := by
  rw [cheegerConstant_def, eq_top_iff]
  refine le_iInf₂ fun A _ ↦ le_iInf₂ fun hA0 hA1 ↦ ?_
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
  · simp at hA0
  · have hAu : A = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
    exact absurd (hAu ▸ hA1) (lt_irrefl _)

/-- **Dimension-zero profile degeneracy**: for any `v ∈ Set.Ioo (0 : ℝ) 1`,
`PaperLib.MeasureTheory.Measure.isoperimetricProfile (stdGaussian (EuclideanSpace ℝ (Fin 0))) v`
`= ⊤`. -/
theorem isoperimetricProfile_stdGaussian_fin_zero_of_mem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    isoperimetricProfile (stdGaussian (EuclideanSpace ℝ (Fin 0))) v = ⊤ := by
  rw [isoperimetricProfile_def, eq_top_iff]
  refine le_iInf₂ fun A _ ↦ le_iInf fun hAv ↦ ?_
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
  · simp only [measureReal_empty] at hAv; linarith [hv.1]
  · have hAu : A = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hAu, probReal_univ] at hAv
    linarith [hv.2]

/-- On `EuclideanSpace ℝ (Fin 0)`, no set is a Cheeger set for `stdGaussian`. -/
theorem not_isCheegerSet_stdGaussian_fin_zero (A : Set (EuclideanSpace ℝ (Fin 0))) :
    ¬ IsCheegerSet (stdGaussian (EuclideanSpace ℝ (Fin 0))) A := by
  intro hA
  have hv := stdGaussian_real_eq_half_of_isCheegerSet hA
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
  · simp at hv
  · have hAu : A = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hAu, probReal_univ] at hv
    norm_num at hv

private lemma norm_euclideanSingle_two_zero :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).1 0

private lemma inner_euclideanSingle_two_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = x 0 := by
  simpa using EuclideanSpace.inner_single_right (0 : Fin 2) (1 : ℝ) x

/- Two-dimensional Cheeger & isoperimetric witness: on `EuclideanSpace ℝ (Fin 2)`, the
origin-passing half-space `{x | x 0 < 0}` is a Cheeger set with measure `1 / 2`, lower Minkowski
content `ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹`, and attains the Cheeger constant
`ENNReal.ofReal (Real.sqrt (2 / Real.pi))`. -/
example :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let H₀ : Set E₂ := {x | x 0 < 0}
    IsCheegerSet (stdGaussian E₂) H₀ ∧
      (stdGaussian E₂).real H₀ = 1 / 2 ∧
      lowerMinkowskiContent (stdGaussian E₂) H₀ =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ ∧
      cheegerConstant (stdGaussian E₂) = ENNReal.ofReal (Real.sqrt (2 / Real.pi)) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hH₀_eq : {x : E₂ | x 0 < 0} =
      {x : E₂ | ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ < 0} :=
    Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq]; rw [inner_euclideanSingle_two_zero x]
  have hCh : IsCheegerSet (stdGaussian E₂) {x : E₂ | x 0 < 0} := by
    rw [hH₀_eq]
    exact isCheegerSet_stdGaussian_setOf_inner_lt norm_euclideanSingle_two_zero
  exact ⟨hCh, stdGaussian_real_eq_half_of_isCheegerSet hCh,
    lowerMinkowskiContent_eq_of_isCheegerSet_stdGaussian hCh, cheegerConstant_stdGaussian⟩

/-- **Non-Cheeger profile-achieving witness**: on `EuclideanSpace ℝ (Fin 2)`, the shifted
half-space `{x | x 0 < 1}` achieves `PaperLib.MeasureTheory.Measure.isoperimetricProfile`, yet is
not a Cheeger set because its Gaussian measure `cdf (gaussianReal 0 1) 1` differs from
`1 / 2`. -/
theorem euclidean_fin_two_halfSpace_one_not_cheeger :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let H₁ : Set E₂ := {x | x 0 < 1}
    lowerMinkowskiContent (stdGaussian E₂) H₁ =
        isoperimetricProfile (stdGaussian E₂) ((stdGaussian E₂).real H₁) ∧
      ¬ IsCheegerSet (stdGaussian E₂) H₁ := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hH₁_eq : {x : E₂ | x 0 < 1} =
      {x : E₂ | ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ < 1} :=
    Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq]; rw [inner_euclideanSingle_two_zero x]
  refine ⟨?_, fun hCh ↦ ?_⟩
  · change lowerMinkowskiContent (stdGaussian E₂) {x : E₂ | x 0 < 1} = _
    rw [hH₁_eq]
    exact (lowerMinkowskiContent_halfSpace_eq_isoperimetricProfile
      norm_euclideanSingle_two_zero 1).1
  · have hhalf := stdGaussian_real_eq_half_of_isCheegerSet hCh
    change (stdGaussian E₂).real {x : E₂ | x 0 < 1} = 1 / 2 at hhalf
    rw [hH₁_eq, stdGaussian_real_setOf_inner_lt norm_euclideanSingle_two_zero 1] at hhalf
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt
    linarith

/-- **Null-modification rigidity-breaking witness**: on `EuclideanSpace ℝ (Fin 2)`, adding the
dense `stdGaussian`-null hyperplane union `{x | ∃ q : ℚ, x 0 = q}` to `{x | x 0 < 0}` preserves
measurability and Gaussian measure `1 / 2`, yet raises the lower Minkowski content to `⊤` and
destroys the Cheeger-set property. -/
theorem euclidean_fin_two_halfSpace_union_rat_not_cheeger :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let H₀ : Set E₂ := {x | x 0 < 0}
    let Q₀ : Set E₂ := {x | ∃ q : ℚ, x 0 = q}
    MeasurableSet (H₀ ∪ Q₀) ∧
      (H₀ ∪ Q₀ =ᵐ[stdGaussian E₂] H₀) ∧
      (stdGaussian E₂).real (H₀ ∪ Q₀) = 1 / 2 ∧
      lowerMinkowskiContent (stdGaussian E₂) (H₀ ∪ Q₀) = ⊤ ∧
      ¬ IsCheegerSet (stdGaussian E₂) (H₀ ∪ Q₀) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let γ := stdGaussian E₂
  let H₀ : Set E₂ := {x | x 0 < 0}
  let Q₀ : Set E₂ := {x | ∃ q : ℚ, x 0 = q}
  have hcoord : Measurable (fun x : E₂ ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hQ_eq : Q₀ = ⋃ q : ℚ, (fun x : E₂ ↦ x 0) ⁻¹' {(q : ℝ)} := by ext x; simp [Q₀]
  have hQ_meas : MeasurableSet Q₀ :=
    hQ_eq ▸ MeasurableSet.iUnion fun q ↦ (measurableSet_singleton _).preimage hcoord
  have hmap : γ.map (fun x : E₂ ↦ x 0) = gaussianReal 0 1 := by
    rw [show (fun x : E₂ ↦ x 0) = fun x ↦ ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ from
      funext fun x ↦ (inner_euclideanSingle_two_zero x).symm]
    exact map_inner_stdGaussian norm_euclideanSingle_two_zero
  have hQ_null : γ Q₀ = 0 := hQ_eq ▸ measure_iUnion_null fun q ↦ by
    rw [← MeasureTheory.Measure.map_apply hcoord (measurableSet_singleton _), hmap]
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton (q : ℝ)
  have hAE : H₀ ∪ Q₀ =ᵐ[γ] H₀ := union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hQ_null)
  have hreal : γ.real (H₀ ∪ Q₀) = 1 / 2 := by
    rw [measureReal_congr hAE,
      show H₀ = {x : E₂ | ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ < 0} from
        Set.ext fun x ↦ by simp only [H₀, Set.mem_ofPred_eq]; rw [inner_euclideanSingle_two_zero x],
      stdGaussian_real_setOf_inner_lt norm_euclideanSingle_two_zero 0,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hthick : ∀ ε : ℝ, 0 < ε → Metric.thickening ε (H₀ ∪ Q₀) = Set.univ := fun ε hε ↦
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨q, hqx, hqx'⟩ := exists_rat_btwn (lt_add_of_pos_right (x 0) hε)
      let z : E₂ := x + ((q : ℝ) - x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      refine Metric.mem_thickening_iff.mpr ⟨z, Or.inr ⟨q, ?_⟩, ?_⟩
      · change z 0 = (q : ℝ)
        rw [← inner_euclideanSingle_two_zero z]
        dsimp [z]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_euclideanSingle_two_zero, one_pow, mul_one, inner_euclideanSingle_two_zero]
        ring
      · have hdiff : x - z = (x 0 - (q : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          dsimp [z]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, neg_sub]
        rw [dist_eq_norm, hdiff, norm_smul, norm_euclideanSingle_two_zero, mul_one,
          Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hqx)]
        linarith
  have hcompl : (1 / 2 : ℝ≥0∞) ≤ γ (H₀ ∪ Q₀)ᶜ := by
    have hge : γ H₀ᶜ = 1 / 2 := by
      have hH₀_meas : MeasurableSet H₀ := measurableSet_lt hcoord measurable_const
      have hH₀_real : γ.real H₀ = 1 / 2 := by
        rw [measureReal_congr hAE.symm]; exact hreal
      have hH₀_enn : γ H₀ = 1 / 2 := by
        rw [← ofReal_measureReal (measure_ne_top γ H₀), hH₀_real, ofReal_half_eq]
      rw [measure_compl hH₀_meas (measure_ne_top γ H₀), measure_univ, hH₀_enn,
        half_sub_half_ennreal]
    have hdiff_null : γ (H₀ᶜ \ (H₀ ∪ Q₀)ᶜ) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hQ_null
      by_contra hQ
      exact hx.2 (not_or.mpr ⟨hx.1, hQ⟩)
    calc (1 / 2 : ℝ≥0∞) = γ H₀ᶜ := hge.symm
      _ ≤ γ ((H₀ ∪ Q₀)ᶜ ∪ (H₀ᶜ \ (H₀ ∪ Q₀)ᶜ)) := measure_mono (fun x hx ↦ by
          by_cases hx' : x ∈ (H₀ ∪ Q₀)ᶜ
          · exact Or.inl hx'
          · exact Or.inr ⟨hx, hx'⟩)
      _ ≤ γ (H₀ ∪ Q₀)ᶜ + γ (H₀ᶜ \ (H₀ ∪ Q₀)ᶜ) := measure_union_le _ _
      _ = γ (H₀ ∪ Q₀)ᶜ := by rw [hdiff_null, add_zero]
  have hMink : lowerMinkowskiContent γ (H₀ ∪ Q₀) = ⊤ := by
    rw [lowerMinkowskiContent_def]
    have hlow : Filter.Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ≥0∞) / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 ⊤) := by
      convert ENNReal.Tendsto.const_div (a := (1 / 2 : ℝ≥0∞))
        ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).mono_left nhdsWithin_le_nhds)
        (Or.inl ENNReal.zero_ne_top)
      rw [ENNReal.div_zero (by norm_num)]
    refine top_unique (hlow.liminf_eq ▸ liminf_le_liminf ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hthick ε hε, ← Set.compl_eq_univ_sdiff]
    exact ENNReal.div_le_div_right hcompl _
  refine ⟨(measurableSet_lt hcoord measurable_const).union hQ_meas, hAE, hreal, hMink, fun hCh ↦ ?_⟩
  have hlt := lowerMinkowskiContent_eq_of_isCheegerSet_stdGaussian hCh
  rw [hMink] at hlt
  exact ENNReal.top_ne_ofReal hlt

end Witnesses

end PaperLib.ProbabilityTheory

end
