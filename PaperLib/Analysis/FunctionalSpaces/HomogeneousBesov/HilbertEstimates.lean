module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Hilbert

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Estimates, Interpolation, Riesz Potentials, Duality, and Witnesses for $\dot B^s_{2,r}$

Building on `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Hilbert`, this module proves
the harmonic-analysis inequalities on both `L²(E, F)` and `𝓢'(E, F)` (`\mathcal{S}'_h`):

* low-pass, high-pass, and Fourier-support (ball and annulus) Bernstein inequalities on `L²(E, F)`,
  plus dyadic block commutation and Besov isomorphism for the Riesz potential `homogRieszPotential`;
* real interpolation (logarithmic convexity), conjugate duality pairing, and hybrid intersection
  bounds on `L²(E, F)`;
* **distributional `p = 2` estimates on `𝓢'(E, F)`** (without requiring `u ∈ L²`): low-pass and
  high-pass Bernstein inequalities (`\mathcal{S}'_h`-preserving), real interpolation into
  `\dot B^s_{2,1}` and `\dot B^s_{2,r}`, and hybrid intersection bounds for
  `\dot B^{s₁}_{2,∞} ∩ \dot H^{s₂}`;
* **nontriviality and `\mathcal{S}'_h \setminus L²` witnesses**: positive and negative `L²`
  witnesses, plus a nonzero `u ∈ \mathcal{S}'_h ∩ \dot B^s_{2,∞} ∩ \dot H^N` (`0 < s < dim E / 2`,
  `s < N`, in particular `s = 1/2` in dimension `≥ 2`) that does not belong to `L²(E, F)`.

## Main declarations

* `MeasureTheory.Lp.exists_homogBesovNorm_homogLowPass_le`,
  `MeasureTheory.Lp.exists_homogBesovNorm_homogHighPass_le`,
  `MeasureTheory.Lp.homogSobolevNorm_le_of_fourier_support_ball`,
  `MeasureTheory.Lp.homogSobolevNorm_bounds_of_fourier_support_annulus`,
  `MeasureTheory.Lp.exists_norm_homogRieszPotential_homogBlock_equiv`,
  `MeasureTheory.Lp.homogBlock_homogRieszPotential`,
  `MeasureTheory.Lp.exists_homogBesovNorm_homogRieszPotential_equiv`
* `MeasureTheory.Lp.exists_homogBesovNorm_one_le_rpow_mul_rpow`,
  `MeasureTheory.Lp.exists_homogBesovNorm_le_rpow_mul_rpow`,
  `MeasureTheory.Lp.exists_norm_inner_le_homogBesovNorm_mul`,
  `MeasureTheory.Lp.exists_homogBesovNorm_top_le_of_forall_inner_le`,
  `MeasureTheory.Lp.exists_homogBesovNorm_one_le_hybrid`,
  `MeasureTheory.Lp.exists_homogSobolevNorm_le_hybrid`,
  `MeasureTheory.Lp.homogBesovNorm_top_le_hybrid`
* `TemperedDistribution.exists_homBesovSeminorm_homLowFreqCutoff_le`,
  `TemperedDistribution.exists_homBesovSeminorm_sub_homLowFreqCutoff_le`,
  `TemperedDistribution.exists_homBesovSeminorm_one_le_rpow_mul_rpow`,
  `TemperedDistribution.exists_homBesovSeminorm_le_rpow_mul_rpow`,
  `TemperedDistribution.exists_homBesovSeminorm_one_le_hybrid`,
  `TemperedDistribution.exists_homSobolevSeminorm_le_hybrid`,
  `TemperedDistribution.homBesovSeminorm_top_le_hybrid`
* `MeasureTheory.Lp.exists_ne_zero_memHomogBesov_and_pos`,
  `MeasureTheory.Lp.exists_not_memHomogBesov`,
  `TemperedDistribution.exists_isHomRealized_memHomBesov_memHomSobolev_not_mem_L2`,
  `TemperedDistribution.exists_isHomRealized_memHomBesov_half_memHomSobolev_not_mem_L2`
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace InnerProduct Topology
  SchwartzMap Laplacian Real
open Filter FourierTransform MeasureTheory ContinuousLinearMap Metric

namespace MeasureTheory.Lp

section BesovEstimates

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-! ### 1. Bernstein Inequalities (Frequency Cutoffs and Support Localization) -/

private lemma homogBesovNorm_fourierMultiplier_le (φ : ContDiffBump (0 : E))
    {m : Lp ℂ ∞ (volume : Measure E)} (hm : ‖m‖ ≤ 1) {s₁ s₂ : ℝ} {factor : ℝ≥0}
    {r : ℝ≥0∞} {f : Lp F 2 (volume : Measure E)} (hf : MemHomogBesov φ s₂ r f)
    (hband : ∀ j : ℤ, homogBlock F φ j (Lp.fourierMultiplierCLM F m f) = 0 ∨
      (2 : ℝ) ^ (s₁ * (j : ℝ)) ≤ (factor : ℝ) * (2 : ℝ) ^ (s₂ * (j : ℝ))) :
    MemHomogBesov φ s₁ r (Lp.fourierMultiplierCLM F m f) ∧
    homogBesovNorm φ s₁ r (Lp.fourierMultiplierCLM F m f) ≤
      (factor : ℝ) * homogBesovNorm φ s₂ r f := by
  have hle : homogBesovENorm φ s₁ r (Lp.fourierMultiplierCLM F m f) ≤
      (factor : ℝ≥0∞) * homogBesovENorm φ s₂ r f := by
    rw [homogBesovENorm_def, homogBesovENorm_def]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := factor)
      Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun j ↦ ?_) r
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg (homogBesovSeq_nonneg ..), Real.norm_of_nonneg (homogBesovSeq_nonneg ..)]
    simp only [homogBesovSeq_apply]
    rcases hband j with h0 | hexp
    · rw [h0, norm_zero, mul_zero]; positivity
    · have hcomm : homogBlock F φ j (Lp.fourierMultiplierCLM F m f) =
          Lp.fourierMultiplierCLM F m (homogBlock F φ j f) := by
        rw [homogBlock_def, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
          Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]; congr 2; apply Lp.ext
        filter_upwards [coeFn_lpSMul (r := ∞) (littlewoodPaleySymbol φ j) m,
          coeFn_lpSMul (r := ∞) m (littlewoodPaleySymbol φ j)] with ξ h1 h2
        simp [h1, h2, mul_comm]
      have hnorm : ‖homogBlock F φ j (Lp.fourierMultiplierCLM F m f)‖ ≤ ‖homogBlock F φ j f‖ := by
        rw [hcomm]; exact (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hm)
      exact (mul_le_mul hexp hnorm (norm_nonneg _) (by positivity)).trans_eq (mul_assoc ..)
  have hfin := ENNReal.mul_ne_top (a := (factor : ℝ≥0∞)) ENNReal.coe_ne_top
    ((memHomogBesov_iff ..).1 hf)
  exact ⟨(memHomogBesov_iff ..).2 (ne_top_of_le_ne_top hfin hle),
    by simpa [homogBesovNorm_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hle⟩

/-- **Low-pass Bernstein inequality**:
`‖\dot S_{j₀} f‖_{\dot B^s_{2,r}} ≤ C 2^{(s - s₀) j₀} ‖f‖_{\dot B^{s₀}_{2,r}}`. -/
theorem exists_homogBesovNorm_homogLowPass_le (φ : ContDiffBump (0 : E)) {s₀ s : ℝ} (hs : s₀ ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j₀ : ℤ) (r : ℝ≥0∞) {f : Lp F 2 (volume : Measure E)},
      MemHomogBesov φ s₀ r f → MemHomogBesov φ s r (homogLowPass F φ j₀ f) ∧
      homogBesovNorm φ s r (homogLowPass F φ j₀ f) ≤
        C * (2 : ℝ) ^ ((s - s₀) * (j₀ : ℝ)) * homogBesovNorm φ s₀ r f := by
  obtain ⟨K, hK⟩ := exists_homogBlock_comp_homogLowPass_eq_zero (F := F) φ
  refine ⟨(2 : ℝ) ^ ((s - s₀) * (K : ℝ)), by positivity, fun j₀ r {f} hf ↦ ?_⟩
  set factor : ℝ≥0 := ⟨(2 : ℝ) ^ ((s - s₀) * (K : ℝ)) * (2 : ℝ) ^ ((s - s₀) * (j₀ : ℝ)),
    by positivity⟩
  rw [homogLowPass_def]
  refine homogBesovNorm_fourierMultiplier_le φ (norm_lowPassSymbol_le_one φ j₀) (factor := factor)
    hf fun j ↦ ?_
  by_cases hj : j₀ + (K : ℤ) < j
  · left; have := congrArg (fun T ↦ T f) (hK j₀ j hj); rwa [homogLowPass_def] at this
  · right; rw [not_lt] at hj
    change (2 : ℝ) ^ (s * (j : ℝ)) ≤ (2 : ℝ) ^ ((s - s₀) * (K : ℝ)) *
      (2 : ℝ) ^ ((s - s₀) * (j₀ : ℝ)) * (2 : ℝ) ^ (s₀ * (j : ℝ))
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have hj' : (j : ℝ) ≤ (j₀ : ℝ) + (K : ℝ) := by exact_mod_cast hj
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- **High-pass Bernstein inequality**:
`‖(I - \dot S_{j₀}) f‖_{\dot B^{s₀}_{2,r}} ≤ C 2^{(s₀ - s) j₀} ‖f‖_{\dot B^s_{2,r}}`. -/
theorem exists_homogBesovNorm_homogHighPass_le (φ : ContDiffBump (0 : E)) {s₀ s : ℝ} (hs : s₀ ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j₀ : ℤ) (r : ℝ≥0∞) {f : Lp F 2 (volume : Measure E)},
      MemHomogBesov φ s r f → MemHomogBesov φ s₀ r (homogHighPass F φ j₀ f) ∧
      homogBesovNorm φ s₀ r (homogHighPass F φ j₀ f) ≤
        C * (2 : ℝ) ^ ((s₀ - s) * (j₀ : ℝ)) * homogBesovNorm φ s r f := by
  obtain ⟨K, hK⟩ := exists_homogBlock_comp_homogHighPass_eq_zero (F := F) φ
  refine ⟨(2 : ℝ) ^ ((s - s₀) * (K : ℝ)), by positivity, fun j₀ r {f} hf ↦ ?_⟩
  set factor : ℝ≥0 := ⟨(2 : ℝ) ^ ((s - s₀) * (K : ℝ)) * (2 : ℝ) ^ ((s₀ - s) * (j₀ : ℝ)),
    by positivity⟩
  rw [homogHighPass_eq_fourierMultiplierCLM]
  refine homogBesovNorm_fourierMultiplier_le φ (norm_highPassSymbol_le_one φ j₀) (factor := factor)
    hf fun j ↦ ?_
  by_cases hj : j < j₀ - (K : ℤ)
  · left; have := congrArg (fun T ↦ T f) (hK j₀ j hj)
    rwa [homogHighPass_eq_fourierMultiplierCLM] at this
  · right; rw [not_lt] at hj
    change (2 : ℝ) ^ (s₀ * (j : ℝ)) ≤ (2 : ℝ) ^ ((s - s₀) * (K : ℝ)) *
      (2 : ℝ) ^ ((s₀ - s) * (j₀ : ℝ)) * (2 : ℝ) ^ (s * (j : ℝ))
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have hj' : (j₀ : ℝ) - (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- **Fourier-support Bernstein inequality on a ball**: if `𝓕 f` vanishes a.e. outside
`‖ξ‖ ≤ lam * R` (`lam, R > 0`, `m ≥ 0`), then `homogSobolevNorm m f ≤ (lam * R)^m ‖f‖₂`. -/
theorem homogSobolevNorm_le_of_fourier_support_ball {m lam R : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (hR : 0 < R) {f : Lp F 2 (volume : Measure E)}
    (hsupp : ∀ᵐ ξ ∂(volume : Measure E), lam * R < ‖ξ‖ → (𝓕 f : Lp F 2 volume) ξ = 0) :
    homogSobolevENorm m f ≠ ⊤ ∧ homogSobolevNorm m f ≤ (lam * R) ^ m * ‖f‖ := by
  set C : ℝ≥0 := ⟨(lam * R) ^ m, by positivity⟩
  have hle : homogSobolevENorm m f ≤ (C : ℝ≥0∞) * eLpNorm (𝓕 f : Lp F 2 volume) 2 volume := by
    rw [homogSobolevENorm_def]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (aestronglyMeasurable_rpow_smul_fourier m f) ?_ 2
    filter_upwards [hsupp] with ξ hξ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    by_cases hball : ‖ξ‖ ≤ lam * R
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) m)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg ξ) hball hm) (norm_nonneg _)
    · rw [not_le] at hball; simp [hξ hball]
  have hf_fin := ENNReal.mul_ne_top (a := (C : ℝ≥0∞)) ENNReal.coe_ne_top (Lp.eLpNorm_ne_top (𝓕 f))
  refine ⟨ne_top_of_le_ne_top hf_fin hle, ?_⟩
  rw [homogSobolevNorm_def]
  have hr := ENNReal.toReal_mono hf_fin hle
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def, Lp.norm_fourier_eq] at hr

/-- **Fourier-support Bernstein inequalities on an annulus** `lam * r ≤ ‖ξ‖ ≤ lam * R`. -/
theorem homogSobolevNorm_bounds_of_fourier_support_annulus {m lam r R : ℝ} (hlam : 0 < lam)
    (hr : 0 < r) (hrR : r ≤ R) {f : Lp F 2 (volume : Measure E)}
    (hsupp : ∀ᵐ ξ ∂(volume : Measure E),
      ‖ξ‖ < lam * r ∨ lam * R < ‖ξ‖ → (𝓕 f : Lp F 2 volume) ξ = 0) :
    homogSobolevENorm m f ≠ ⊤ ∧
    min ((lam * r) ^ m) ((lam * R) ^ m) * ‖f‖ ≤ homogSobolevNorm m f ∧
    homogSobolevNorm m f ≤ max ((lam * r) ^ m) ((lam * R) ^ m) * ‖f‖ := by
  have hlr : 0 < lam * r := mul_pos hlam hr
  have hlR : 0 < lam * R := mul_pos hlam (hr.trans_le hrR)
  set cmin : ℝ≥0 := ⟨min ((lam * r) ^ m) ((lam * R) ^ m),
    le_min (Real.rpow_nonneg hlr.le m) (Real.rpow_nonneg hlR.le m)⟩
  set cmax : ℝ≥0 := ⟨max ((lam * r) ^ m) ((lam * R) ^ m),
    le_max_of_le_left (Real.rpow_nonneg hlr.le m)⟩
  have hcmin_pos : (0 : ℝ) < (cmin : ℝ) :=
    lt_min (Real.rpow_pos_of_pos hlr m) (Real.rpow_pos_of_pos hlR m)
  have hhi : homogSobolevENorm m f ≤ (cmax : ℝ≥0∞) * eLpNorm (𝓕 f : Lp F 2 volume) 2 volume := by
    rw [homogSobolevENorm_def]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (aestronglyMeasurable_rpow_smul_fourier m f) ?_ 2
    filter_upwards [hsupp] with ξ hξ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    by_cases hann : lam * r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ lam * R
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) m)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rcases le_total 0 m with hm | hm
      · exact (Real.rpow_le_rpow (norm_nonneg ξ) hann.2 hm).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hlr hann.1 hm).trans (le_max_left _ _)
    · rw [not_and_or, not_le, not_le] at hann; simp [hξ hann]
  have hlo : (cmin : ℝ≥0∞) * eLpNorm (𝓕 f : Lp F 2 volume) 2 volume ≤ homogSobolevENorm m f := by
    have hinv : eLpNorm (𝓕 f : Lp F 2 volume) 2 volume ≤
        (cmin⁻¹ : ℝ≥0) * homogSobolevENorm m f := by
      rw [homogSobolevENorm_def]
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable (𝓕 f)) ?_ 2
      filter_upwards [hsupp] with ξ hξ
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
      by_cases hann : lam * r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ lam * R
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) m)]
        have hpow : (cmin : ℝ) ≤ ‖ξ‖ ^ m := by
          rcases le_total 0 m with hm | hm
          · exact (min_le_left _ _).trans (Real.rpow_le_rpow hlr.le hann.1 hm)
          · exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos (hlr.trans_le hann.1) hann.2 hm)
        rw [NNReal.coe_inv, ← mul_assoc, ← div_eq_inv_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hcmin_pos).2 hpow)
      · rw [not_and_or, not_le, not_le] at hann; simp [hξ hann]
    calc (cmin : ℝ≥0∞) * eLpNorm (𝓕 f : Lp F 2 volume) 2 volume
        ≤ (cmin : ℝ≥0∞) * ((cmin⁻¹ : ℝ≥0) * homogSobolevENorm m f) := by gcongr
      _ = homogSobolevENorm m f := by
          rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ (NNReal.coe_pos.1 hcmin_pos).ne',
            ENNReal.coe_one, one_mul]
  have hf_fin := ENNReal.mul_ne_top (a := (cmax : ℝ≥0∞)) ENNReal.coe_ne_top
    (Lp.eLpNorm_ne_top (𝓕 f))
  have hfin := ne_top_of_le_ne_top hf_fin hhi
  refine ⟨hfin, ?_, ?_⟩
  · rw [homogSobolevNorm_def]
    have h := ENNReal.toReal_mono hfin hlo
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def, Lp.norm_fourier_eq] at h
  · rw [homogSobolevNorm_def]
    have h := ENNReal.toReal_mono hf_fin hhi
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def, Lp.norm_fourier_eq] at h

private lemma fourier_homogBlock_support_annulus (φ : ContDiffBump (0 : E)) (j : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    ∀ᵐ ξ ∂(volume : Measure E),
      ‖ξ‖ < (2 : ℝ) ^ j * (φ.rIn / 2) ∨ (2 : ℝ) ^ j * φ.rOut < ‖ξ‖ →
        (𝓕 (homogBlock F φ j f) : Lp F 2 volume) ξ = 0 := by
  filter_upwards [coeFn_lpSMul (r := 2) (littlewoodPaleySymbol φ j) (𝓕 f),
    littlewoodPaleySymbol_coeFn φ j] with ξ h1 h2 hout
  rw [fourier_homogBlock, h1, Pi.smul_apply', h2]
  rcases hout with hlo | hhi
  · rw [φ.littlewoodPaley_eq_zero_of_norm_le
      (by rw [zpow_sub_one₀ two_ne_zero]; linarith), Complex.ofReal_zero, zero_smul]
  · rw [φ.littlewoodPaley_eq_zero_of_le_norm hhi.le, Complex.ofReal_zero, zero_smul]

/-- **Two-sided Bernstein equivalence for `Λ^σ` on a homogeneous dyadic block**:
`c₁ 2^{σ j} ‖\dot\Delta_j f‖₂ ≤ ‖Λ^σ (\dot\Delta_j f)‖₂ ≤ c₂ 2^{σ j} ‖\dot\Delta_j f‖₂`. -/
theorem exists_norm_homogRieszPotential_homogBlock_equiv (φ : ContDiffBump (0 : E)) (σ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (j : ℤ) (f : Lp F 2 (volume : Measure E)),
      homogSobolevENorm σ (homogBlock F φ j f) ≠ ⊤ ∧
      c₁ * (2 : ℝ) ^ (σ * (j : ℝ)) * ‖homogBlock F φ j f‖ ≤
        ‖homogRieszPotential σ (homogBlock F φ j f)‖ ∧
      ‖homogRieszPotential σ (homogBlock F φ j f)‖ ≤
        c₂ * (2 : ℝ) ^ (σ * (j : ℝ)) * ‖homogBlock F φ j f‖ := by
  have hr : 0 < φ.rIn / 2 := half_pos φ.rIn_pos
  have hrR : φ.rIn / 2 ≤ φ.rOut := by linarith [φ.rIn_lt_rOut, φ.rIn_pos]
  refine ⟨min ((φ.rIn / 2) ^ σ) (φ.rOut ^ σ), max ((φ.rIn / 2) ^ σ) (φ.rOut ^ σ),
    lt_min (Real.rpow_pos_of_pos hr σ) (Real.rpow_pos_of_pos φ.rOut_pos σ),
    lt_max_of_lt_left (Real.rpow_pos_of_pos hr σ), fun j f ↦ ?_⟩
  obtain ⟨hfin, hlo, hhi⟩ := homogSobolevNorm_bounds_of_fourier_support_annulus (m := σ)
    (zpow_pos two_pos j) hr hrR (fourier_homogBlock_support_annulus φ j f)
  have hpow (a : ℝ) (ha : 0 ≤ a) : ((2 : ℝ) ^ j * a) ^ σ = a ^ σ * (2 : ℝ) ^ (σ * (j : ℝ)) := by
    rw [Real.mul_rpow (zpow_nonneg zero_le_two j) ha, ← Real.rpow_intCast,
      ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) σ, mul_comm]
  rw [hpow _ hr.le, hpow _ φ.rOut_pos.le,
    ← min_mul_of_nonneg _ _ (by positivity)] at hlo
  rw [hpow _ hr.le, hpow _ φ.rOut_pos.le,
    ← max_mul_of_nonneg _ _ (by positivity)] at hhi
  rw [norm_homogRieszPotential]
  exact ⟨hfin, hlo, hhi⟩

/-- **Dyadic block commutation for `Λ^σ` on `L²(E, F)`**: when `homogSobolevENorm σ f ≠ ⊤`,
`homogBlock F φ j (homogRieszPotential σ f) = homogRieszPotential σ (homogBlock F φ j f)`. -/
theorem homogBlock_homogRieszPotential (φ : ContDiffBump (0 : E)) (j : ℤ) {σ : ℝ}
    {f : Lp F 2 (volume : Measure E)} (hf : homogSobolevENorm σ f ≠ ⊤) :
    homogBlock F φ j (homogRieszPotential σ f) = homogRieszPotential σ (homogBlock F φ j f) := by
  obtain ⟨_, _, _, _, hB⟩ := exists_norm_homogRieszPotential_homogBlock_equiv (F := F) φ σ
  apply (Lp.fourierTransformₗᵢ E F).injective; apply Lp.ext
  filter_upwards [coeFn_lpSMul (r := 2) (littlewoodPaleySymbol φ j) (𝓕 (homogRieszPotential σ f)),
    fourier_homogRieszPotential_coeFn hf, fourier_homogRieszPotential_coeFn (hB j f).1,
    coeFn_lpSMul (r := 2) (littlewoodPaleySymbol φ j) (𝓕 f),
    littlewoodPaleySymbol_coeFn φ j] with ξ h1 h2 h3 h4 h5
  change (𝓕 (homogBlock F φ j (homogRieszPotential σ f)) : Lp F 2 volume) ξ =
    (𝓕 (homogRieszPotential σ (homogBlock F φ j f)) : Lp F 2 volume) ξ
  rw [fourier_homogBlock, h1, Pi.smul_apply', h2, h3, fourier_homogBlock, h4, Pi.smul_apply', h5,
    smul_comm]

/-- **Homogeneous Riesz potential isomorphism on `L²(E, F)`**: when `homogSobolevENorm σ f ≠ ⊤`,
`Λ^σ f ∈ \dot B^{s - σ}_{2,r} ↔ f ∈ \dot B^s_{2,r}` with two-sided Besov norm equivalence. -/
theorem exists_homogBesovNorm_homogRieszPotential_equiv
    (φ : ContDiffBump (0 : E)) (s σ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (r : ℝ≥0∞) {f : Lp F 2 (volume : Measure E)},
      homogSobolevENorm σ f ≠ ⊤ →
      (MemHomogBesov φ (s - σ) r (homogRieszPotential σ f) ↔ MemHomogBesov φ s r f) ∧
      c₁ * homogBesovNorm φ s r f ≤ homogBesovNorm φ (s - σ) r (homogRieszPotential σ f) ∧
      homogBesovNorm φ (s - σ) r (homogRieszPotential σ f) ≤ c₂ * homogBesovNorm φ s r f := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hB⟩ := exists_norm_homogRieszPotential_homogBlock_equiv (F := F) φ σ
  set c₁ : ℝ≥0 := ⟨a₁, ha₁.le⟩
  set c₂ : ℝ≥0 := ⟨a₂, ha₂.le⟩
  refine ⟨c₁, c₂, ha₁, ha₂, fun r {f} hf ↦ ?_⟩
  have hseq (j : ℤ) : (c₁ : ℝ) * homogBesovSeq φ s f j ≤
        homogBesovSeq φ (s - σ) (homogRieszPotential σ f) j ∧
      homogBesovSeq φ (s - σ) (homogRieszPotential σ f) j ≤
        (c₂ : ℝ) * homogBesovSeq φ s f j := by
    obtain ⟨_, hlo, hhi⟩ := hB j f
    have hexp : (2 : ℝ) ^ ((s - σ) * (j : ℝ)) * (2 : ℝ) ^ (σ * (j : ℝ)) =
        (2 : ℝ) ^ (s * (j : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    simp only [homogBesovSeq_apply, homogBlock_homogRieszPotential φ j hf]
    refine ⟨?_, ?_⟩
    · calc a₁ * ((2 : ℝ) ^ (s * (j : ℝ)) * ‖homogBlock F φ j f‖)
          = (2 : ℝ) ^ ((s - σ) * (j : ℝ)) *
              (a₁ * (2 : ℝ) ^ (σ * (j : ℝ)) * ‖homogBlock F φ j f‖) := by rw [← hexp]; ring
        _ ≤ (2 : ℝ) ^ ((s - σ) * (j : ℝ)) * ‖homogRieszPotential σ (homogBlock F φ j f)‖ :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    · calc (2 : ℝ) ^ ((s - σ) * (j : ℝ)) * ‖homogRieszPotential σ (homogBlock F φ j f)‖
          ≤ (2 : ℝ) ^ ((s - σ) * (j : ℝ)) *
              (a₂ * (2 : ℝ) ^ (σ * (j : ℝ)) * ‖homogBlock F φ j f‖) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = a₂ * ((2 : ℝ) ^ (s * (j : ℝ)) * ‖homogBlock F φ j f‖) := by rw [← hexp]; ring
  have hhi_e : homogBesovENorm φ (s - σ) r (homogRieszPotential σ f) ≤
      (c₂ : ℝ≥0∞) * homogBesovENorm φ s r f := by
    rw [homogBesovENorm_def, homogBesovENorm_def]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun j ↦ ?_) r
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg (homogBesovSeq_nonneg ..), Real.norm_of_nonneg (homogBesovSeq_nonneg ..)]
    exact (hseq j).2
  have hlo_e : (c₁ : ℝ≥0∞) * homogBesovENorm φ s r f ≤
      homogBesovENorm φ (s - σ) r (homogRieszPotential σ f) := by
    have hinv : homogBesovENorm φ s r f ≤
        (c₁⁻¹ : ℝ≥0) * homogBesovENorm φ (s - σ) r (homogRieszPotential σ f) := by
      rw [homogBesovENorm_def, homogBesovENorm_def]
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul Measurable.of_discrete.aestronglyMeasurable
        (Eventually.of_forall fun j ↦ ?_) r
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_inv, coe_nnNorm, coe_nnNorm,
        Real.norm_of_nonneg (homogBesovSeq_nonneg ..),
        Real.norm_of_nonneg (homogBesovSeq_nonneg ..)]
      exact (le_inv_mul_iff₀ ha₁).2 (hseq j).1
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ ha₁.ne' (congrArg NNReal.toReal h0)
    calc (c₁ : ℝ≥0∞) * homogBesovENorm φ s r f
        ≤ (c₁ : ℝ≥0∞) * ((c₁⁻¹ : ℝ≥0) * homogBesovENorm φ (s - σ) r (homogRieszPotential σ f)) :=
          by gcongr
      _ = homogBesovENorm φ (s - σ) r (homogRieszPotential σ f) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hc₁_ne, ENNReal.coe_one, one_mul]
  have hc₁_enn : (c₁ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 fun h0 ↦
    ha₁.ne' (congrArg NNReal.toReal h0)
  have hiff : MemHomogBesov φ (s - σ) r (homogRieszPotential σ f) ↔ MemHomogBesov φ s r f := by
    rw [memHomogBesov_iff, memHomogBesov_iff]
    exact ⟨fun h htop ↦ by rw [htop, ENNReal.mul_top hc₁_enn] at hlo_e; exact h (top_unique hlo_e),
      fun h ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h) hhi_e⟩
  refine ⟨hiff, ?_, ?_⟩
  · by_cases hs : MemHomogBesov φ s r f
    · simpa [homogBesovNorm_def, ENNReal.toReal_mul] using
        ENNReal.toReal_mono ((memHomogBesov_iff ..).1 (hiff.2 hs)) hlo_e
    · rw [memHomogBesov_iff, not_not] at hs; simp [homogBesovNorm_def, hs]
  · by_cases hs : MemHomogBesov φ s r f
    · simpa [homogBesovNorm_def, ENNReal.toReal_mul] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ((memHomogBesov_iff ..).1 hs))
          hhi_e
    · have hs' : ¬ MemHomogBesov φ (s - σ) r (homogRieszPotential σ f) := mt hiff.1 hs
      rw [memHomogBesov_iff, not_not] at hs hs'; simp [homogBesovNorm_def, hs, hs']

/-! ### 2. Real Interpolation (Logarithmic Convexity) -/

private lemma tsum_int_split_le (a : ℤ → ℝ≥0∞) (j₀ : ℤ) :
    ∑' j : ℤ, a j = (∑' n : ℕ, a (j₀ - n)) + (∑' n : ℕ, a (j₀ + 1 + n)) := by
  let e : Bool × ℕ ≃ ℤ :=
    { toFun := fun p ↦ if p.1 then j₀ - (p.2 : ℤ) else j₀ + 1 + (p.2 : ℤ)
      invFun := fun j ↦ if j ≤ j₀ then (true, (j₀ - j).toNat) else (false, (j - j₀ - 1).toNat)
      left_inv := fun ⟨b, n⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, show ¬(j₀ + 1 + (n : ℤ) ≤ j₀) by omega]
          congr 1; omega
        · simp only [↓reduceIte, sub_le_self_iff, Nat.cast_nonneg, sub_sub_cancel,
            Int.toNat_natCast]
      right_inv := fun j ↦ by
        by_cases hj : j ≤ j₀ <;> simp only [hj, ↓reduceIte, Bool.false_eq_true] <;> omega }
  rw [← Equiv.tsum_eq e a,
    show (∑' c : Bool × ℕ, a (e c)) = ∑' c : Bool × ℕ, (fun b n ↦ a (e (b, n))) c.1 c.2 from rfl,
    tsum_prod (f := fun b n ↦ a (e (b, n))), tsum_bool, add_comm]
  simp [e]

private lemma weighted_seq_l1_le_rpow_mul_rpow {s₁ s₂ θ : ℝ} (hs : s₁ < s₂) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℤ → ℝ) {M₁ M₂ : ℝ},
      (∀ j : ℤ, 0 ≤ b j) → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ j : ℤ, (2 : ℝ) ^ (s₁ * (j : ℝ)) * b j ≤ M₁) →
      (∀ j : ℤ, (2 : ℝ) ^ (s₂ * (j : ℝ)) * b j ≤ M₂) →
      eLpNorm (fun j : ℤ ↦ (2 : ℝ) ^ ((θ * s₁ + (1 - θ) * s₂) * (j : ℝ)) * b j) 1 Measure.count ≤
        ENNReal.ofReal (C * M₁ ^ θ * M₂ ^ (1 - θ)) := by
  set d := s₂ - s₁
  have hd : 0 < d := sub_pos.2 hs
  set α := (1 - θ) * d
  set β := θ * d
  have hα : 0 < α := mul_pos (sub_pos.2 hθ1) hd
  have hβ : 0 < β := mul_pos hθ0 hd
  have hrα : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα)
  have hrβ : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hβ)
  set C : ℝ := (1 - (2 : ℝ) ^ (-α))⁻¹ + (1 - (2 : ℝ) ^ (-β))⁻¹
  refine ⟨C, add_pos (inv_pos.2 (sub_pos.2 hrα)) (inv_pos.2 (sub_pos.2 hrβ)),
    fun b {M₁ M₂} hb hM₁0 hM₂0 h1 h2 ↦ ?_⟩
  set s := θ * s₁ + (1 - θ) * s₂
  set seq : ℤ → ℝ := fun j ↦ (2 : ℝ) ^ (s * (j : ℝ)) * b j
  have hseq_nn (j : ℤ) : 0 ≤ seq j := mul_nonneg (by positivity) (hb j)
  have hbd₁ (j : ℤ) : seq j ≤ M₁ * (2 : ℝ) ^ (α * (j : ℝ)) := by
    calc (2 : ℝ) ^ (s * (j : ℝ)) * b j
        = (2 : ℝ) ^ (α * (j : ℝ)) * ((2 : ℝ) ^ (s₁ * (j : ℝ)) * b j) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos]; congr 2; dsimp only [s, α, d]; ring
      _ ≤ M₁ * (2 : ℝ) ^ (α * (j : ℝ)) := by
          rw [mul_comm M₁]; exact mul_le_mul_of_nonneg_left (h1 j) (by positivity)
  have hbd₂ (j : ℤ) : seq j ≤ M₂ * (2 : ℝ) ^ (-β * (j : ℝ)) := by
    calc (2 : ℝ) ^ (s * (j : ℝ)) * b j
        = (2 : ℝ) ^ (-β * (j : ℝ)) * ((2 : ℝ) ^ (s₂ * (j : ℝ)) * b j) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos]; congr 2; dsimp only [s, β, d]; ring
      _ ≤ M₂ * (2 : ℝ) ^ (-β * (j : ℝ)) := by
          rw [mul_comm M₂]; exact mul_le_mul_of_nonneg_left (h2 j) (by positivity)
  rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
  by_cases hM : M₁ = 0 ∨ M₂ = 0
  · have hzero (j : ℤ) : seq j = 0 := le_antisymm
      (by rcases hM with h0 | h0 <;> [simpa [h0] using hbd₁ j; simpa [h0] using hbd₂ j]) (hseq_nn j)
    simp [hzero]
  push Not at hM
  have hM₁ : 0 < M₁ := lt_of_le_of_ne hM₁0 (Ne.symm hM.1)
  have hM₂ : 0 < M₂ := lt_of_le_of_ne hM₂0 (Ne.symm hM.2)
  set t : ℝ := Real.log (M₂ / M₁) / (d * Real.log 2)
  set j₀ : ℤ := ⌊t⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2t : (2 : ℝ) ^ (d * t) = M₂ / M₁ := by
    rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * (d * t) = Real.log (M₂ / M₁) by
      dsimp only [t]; field_simp [hd.ne', hlog2.ne'], Real.exp_log (div_pos hM₂ hM₁)]
  have hj_le : (j₀ : ℝ) ≤ t := Int.floor_le t
  have hj_gt : t < (j₀ : ℝ) + 1 := Int.lt_floor_add_one t
  have hgeom (M γ : ℝ) (hM0 : 0 ≤ M) (hγ : 0 < γ) (g : ℕ → ℤ)
      (hbd : ∀ n : ℕ, seq (g n) ≤ M * (2 : ℝ) ^ (-γ * (n : ℝ))) :
      ∑' n : ℕ, ‖seq (g n)‖ₑ ≤ ENNReal.ofReal (M * (1 - (2 : ℝ) ^ (-γ))⁻¹) := by
    have hrγ : (2 : ℝ) ^ (-γ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hγ)
    calc ∑' n : ℕ, ‖seq (g n)‖ₑ
        ≤ ∑' n : ℕ, ENNReal.ofReal M * ENNReal.ofReal ((2 : ℝ) ^ (-γ)) ^ n :=
          tsum_le_tsum fun n ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (hseq_nn _),
              ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hM0]
            exact ENNReal.ofReal_le_ofReal ((hbd n).trans_eq <| by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) n, ← Real.rpow_mul zero_le_two])
      _ = ENNReal.ofReal M * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-γ)))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = ENNReal.ofReal (M * (1 - (2 : ℝ) ^ (-γ))⁻¹) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
            ← ENNReal.ofReal_inv_of_pos (sub_pos.2 hrγ), ← ENNReal.ofReal_mul hM0]
  have hlow := hgeom (M₁ * (2 : ℝ) ^ (α * (j₀ : ℝ))) α (by positivity) hα (fun n ↦ j₀ - n)
    fun n ↦ (hbd₁ (j₀ - n)).trans_eq (by
      rw [mul_assoc M₁, ← Real.rpow_add two_pos]; congr 2; push_cast; ring)
  have hhigh := hgeom (M₂ * (2 : ℝ) ^ (-β * ((j₀ : ℝ) + 1))) β (by positivity) hβ
    (fun n ↦ j₀ + 1 + n) fun n ↦ (hbd₂ (j₀ + 1 + n)).trans_eq (by
      rw [mul_assoc M₂, ← Real.rpow_add two_pos]; congr 2; push_cast; ring)
  have h1_le : M₁ * (2 : ℝ) ^ (α * (j₀ : ℝ)) ≤ M₁ ^ θ * M₂ ^ (1 - θ) := by
    calc M₁ * (2 : ℝ) ^ (α * (j₀ : ℝ))
        ≤ M₁ * (2 : ℝ) ^ (α * t) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) hM₁.le
      _ = M₁ * (M₂ / M₁) ^ (1 - θ) := by
          rw [← h2t, ← Real.rpow_mul zero_le_two]; congr 2; dsimp only [α]; ring
      _ = M₁ ^ θ * M₂ ^ (1 - θ) := by
          rw [Real.div_rpow hM₂.le hM₁.le, ← mul_div_assoc, div_eq_mul_inv,
            ← Real.rpow_neg hM₁.le, mul_right_comm,
            ← Real.rpow_one_add' hM₁.le (by linarith : 1 + -(1 - θ) ≠ 0)]; ring_nf
  have h2_le : M₂ * (2 : ℝ) ^ (-β * ((j₀ : ℝ) + 1)) ≤ M₁ ^ θ * M₂ ^ (1 - θ) := by
    calc M₂ * (2 : ℝ) ^ (-β * ((j₀ : ℝ) + 1))
        ≤ M₂ * (2 : ℝ) ^ (-β * t) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) hM₂.le
      _ = M₂ * (M₂ / M₁) ^ (-θ) := by
          rw [← h2t, ← Real.rpow_mul zero_le_two]; congr 2; dsimp only [β]; ring
      _ = M₁ ^ θ * M₂ ^ (1 - θ) := by
          rw [Real.rpow_neg (div_nonneg hM₂.le hM₁.le), Real.div_rpow hM₂.le hM₁.le, inv_div,
            ← mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hM₂.le, mul_right_comm,
            ← Real.rpow_one_add' hM₂.le (by linarith : 1 + -θ ≠ 0), mul_comm]; ring_nf
  rw [tsum_int_split_le _ j₀]
  refine (add_le_add hlow hhigh).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc M₁ * (2 : ℝ) ^ (α * (j₀ : ℝ)) * (1 - (2 : ℝ) ^ (-α))⁻¹ +
        M₂ * (2 : ℝ) ^ (-β * ((j₀ : ℝ) + 1)) * (1 - (2 : ℝ) ^ (-β))⁻¹
      ≤ (M₁ ^ θ * M₂ ^ (1 - θ)) * (1 - (2 : ℝ) ^ (-α))⁻¹ +
        (M₁ ^ θ * M₂ ^ (1 - θ)) * (1 - (2 : ℝ) ^ (-β))⁻¹ := by gcongr
    _ = C * M₁ ^ θ * M₂ ^ (1 - θ) := by dsimp only [C]; ring

end BesovEstimates

end MeasureTheory.Lp

namespace TemperedDistribution

section InterpolationAndHybrid

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Distributional real interpolation into `\dot B^s_{2,1}` on `𝓢'(E, F)`**: for `s₁ < s₂`,
`θ ∈ (0, 1)`, and `s = θ s₁ + (1 - θ) s₂`,
`‖u‖_{\dot B^s_{2,1}} ≤ C ‖u‖_{\dot B^{s₁}_{2,∞}}^θ ‖u‖_{\dot B^{s₂}_{2,∞}}^{1 - θ}`. -/
theorem exists_homBesovSeminorm_one_le_rpow_mul_rpow (φ : ContDiffBump (0 : E)) {s₁ s₂ θ : ℝ}
    (hs : s₁ < s₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : 𝓢'(E, F)},
      u.MemHomBesov φ s₁ 2 ∞ → u.MemHomBesov φ s₂ 2 ∞ →
      u.MemHomBesov φ (θ * s₁ + (1 - θ) * s₂) 2 1 ∧
      homBesovSeminorm φ (θ * s₁ + (1 - θ) * s₂) 2 1 u ≤
        C * (homBesovSeminorm φ s₁ 2 ∞ u) ^ θ * (homBesovSeminorm φ s₂ 2 ∞ u) ^ (1 - θ) := by
  obtain ⟨C, hC, hseq⟩ := Lp.weighted_seq_l1_le_rpow_mul_rpow hs hθ0 hθ1
  refine ⟨C, hC, fun {u} hu₁ hu₂ ↦ ?_⟩
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu₁
  refine memHomBesov_and_seminorm_le_of_eLpNorm_le φ _ 1 hf
    (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (homBesovSeminorm_nonneg u) _))
      (Real.rpow_nonneg (homBesovSeminorm_nonneg u) _))
    (hseq (fun j ↦ ‖f j‖) (fun _ ↦ norm_nonneg _)
      (homBesovSeminorm_nonneg u) (homBesovSeminorm_nonneg u)
      (fun j ↦ rpow_mul_norm_block_le_homBesovSeminorm hu₁ (hf j))
      (fun j ↦ rpow_mul_norm_block_le_homBesovSeminorm hu₂ (hf j)))

/-- **Distributional real interpolation into `\dot B^s_{2,r}` on `𝓢'(E, F)`** for every `r ≥ 1`. -/
theorem exists_homBesovSeminorm_le_rpow_mul_rpow (φ : ContDiffBump (0 : E)) {s₁ s₂ θ : ℝ}
    (hs : s₁ < s₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] {u : 𝓢'(E, F)},
      u.MemHomBesov φ s₁ 2 ∞ → u.MemHomBesov φ s₂ 2 ∞ →
      u.MemHomBesov φ (θ * s₁ + (1 - θ) * s₂) 2 r ∧
      homBesovSeminorm φ (θ * s₁ + (1 - θ) * s₂) 2 r u ≤
        C * (homBesovSeminorm φ s₁ 2 ∞ u) ^ θ * (homBesovSeminorm φ s₂ 2 ∞ u) ^ (1 - θ) := by
  obtain ⟨C, hC, h1⟩ := exists_homBesovSeminorm_one_le_rpow_mul_rpow (F := F) φ hs hθ0 hθ1
  refine ⟨C, hC, fun {r} _ {u} hu₁ hu₂ ↦ ?_⟩
  obtain ⟨hmem1, hle1⟩ := h1 hu₁ hu₂
  obtain ⟨hmemr, hanti⟩ := homBesovSeminorm_anti_exponent φ _ (Fact.out : 1 ≤ r) hmem1
  exact ⟨hmemr, hanti.trans hle1⟩

/-- **Distributional hybrid intersection dominance (`\dot B^s_{2,1}`)** on `𝓢'(E, F)` for
`s ∈ (s₁, s₂)`: `u ∈ \dot B^{s₁}_{2,∞} ∩ \dot H^{s₂}` implies `u ∈ \dot B^s_{2,1}` with
`‖u‖_{\dot B^s_{2,1}} ≤ C (‖u‖_{\dot B^{s₁}_{2,∞}} + ‖u‖_{\dot H^{s₂}})`. -/
theorem exists_homBesovSeminorm_one_le_hybrid (φ : ContDiffBump (0 : E)) {s₁ s₂ s : ℝ}
    (hs₁ : s₁ < s) (hs₂ : s < s₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : 𝓢'(E, F)},
      u.MemHomBesov φ s₁ 2 ∞ → u.MemHomSobolev φ s₂ →
      u.MemHomBesov φ s 2 1 ∧
      homBesovSeminorm φ s 2 1 u ≤
        C * (homBesovSeminorm φ s₁ 2 ∞ u + homSobolevSeminorm φ s₂ u) := by
  set θ : ℝ := (s₂ - s) / (s₂ - s₁)
  have hθ0 : 0 < θ := div_pos (sub_pos.2 hs₂) (sub_pos.2 (hs₁.trans hs₂))
  have hθ1 : θ < 1 := (div_lt_one (sub_pos.2 (hs₁.trans hs₂))).2 (by linarith)
  obtain ⟨C, hC, h⟩ := exists_homBesovSeminorm_one_le_rpow_mul_rpow (F := F) φ
    (hs₁.trans hs₂) hθ0 hθ1
  rw [show θ * s₁ + (1 - θ) * s₂ = s by
    dsimp only [θ]; field_simp [(sub_pos.2 (hs₁.trans hs₂)).ne']; ring] at h
  refine ⟨C, hC, fun {u} hu₁ hu₂ ↦ ?_⟩
  rw [memHomSobolev_def] at hu₂
  obtain ⟨hu₂_top, h2le⟩ := homBesovSeminorm_anti_exponent φ s₂ (le_top : (2 : ℝ≥0∞) ≤ ∞) hu₂
  obtain ⟨hmem, hle⟩ := h hu₁ hu₂_top
  have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_nonneg.2 hθ1.le)
    (homBesovSeminorm_nonneg (φ := φ) (s := s₁) (p := 2) (q := ∞) u)
    (homBesovSeminorm_nonneg (φ := φ) (s := s₂) (p := 2) (q := ∞) u) (add_sub_cancel θ 1)
  refine ⟨hmem, hle.trans (by
    rw [mul_assoc, homSobolevSeminorm_def]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    nlinarith [homBesovSeminorm_nonneg (φ := φ) (s := s₁) (p := 2) (q := ∞) u,
      homBesovSeminorm_nonneg (φ := φ) (s := s₂) (p := 2) (q := ∞) u])⟩

/-- **Distributional hybrid intersection dominance (`\dot H^s`)** on `𝓢'(E, F)` for
`s ∈ (s₁, s₂)`. -/
theorem exists_homSobolevSeminorm_le_hybrid (φ : ContDiffBump (0 : E)) {s₁ s₂ s : ℝ}
    (hs₁ : s₁ < s) (hs₂ : s < s₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : 𝓢'(E, F)},
      u.MemHomBesov φ s₁ 2 ∞ → u.MemHomSobolev φ s₂ →
      u.MemHomSobolev φ s ∧
      homSobolevSeminorm φ s u ≤
        C * (homBesovSeminorm φ s₁ 2 ∞ u + homSobolevSeminorm φ s₂ u) := by
  obtain ⟨C, hC, h⟩ := exists_homBesovSeminorm_one_le_hybrid (F := F) φ hs₁ hs₂
  refine ⟨C, hC, fun {u} hu₁ hu₂ ↦ ?_⟩
  obtain ⟨hmem1, hle1⟩ := h hu₁ hu₂
  obtain ⟨hmem2, hanti⟩ := homBesovSeminorm_anti_exponent φ s (by norm_num : (1 : ℝ≥0∞) ≤ 2) hmem1
  exact ⟨(memHomSobolev_def φ s u).2 hmem2, by rw [homSobolevSeminorm_def]; exact hanti.trans hle1⟩

/-- **Distributional hybrid intersection dominance (`\dot B^s_{2,∞}`)** on `𝓢'(E, F)` for
`s ∈ [s₁, s₂]`. -/
theorem homBesovSeminorm_top_le_hybrid (φ : ContDiffBump (0 : E)) {s₁ s₂ s : ℝ}
    (hs₁ : s₁ ≤ s) (hs₂ : s ≤ s₂) {u : 𝓢'(E, F)}
    (hu₁ : u.MemHomBesov φ s₁ 2 ∞) (hu₂ : u.MemHomSobolev φ s₂) :
    u.MemHomBesov φ s 2 ∞ ∧
    homBesovSeminorm φ s 2 ∞ u ≤ homBesovSeminorm φ s₁ 2 ∞ u + homSobolevSeminorm φ s₂ u := by
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu₁
  rw [memHomSobolev_def] at hu₂
  refine memHomBesov_and_seminorm_le_of_eLpNorm_le φ s ∞ hf
    (add_nonneg (homBesovSeminorm_nonneg u) (homSobolevSeminorm_nonneg φ s₂ u)) ?_
  rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable, eLpNormEssSup_count]
  refine iSup_le fun j ↦ ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hj : j ≤ 0
  · have hjr : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    have hseq : (2 : ℝ) ^ (s * (j : ℝ)) * ‖f j‖ ≤ (2 : ℝ) ^ (s₁ * (j : ℝ)) * ‖f j‖ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
        (norm_nonneg _)
    linarith [rpow_mul_norm_block_le_homBesovSeminorm hu₁ (hf j), homSobolevSeminorm_nonneg φ s₂ u]
  · have hjr : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 0 ≤ j)
    have h2 := rpow_mul_norm_block_le_homBesovSeminorm hu₂ (hf j)
    rw [← homSobolevSeminorm_def] at h2
    have hseq : (2 : ℝ) ^ (s * (j : ℝ)) * ‖f j‖ ≤ (2 : ℝ) ^ (s₂ * (j : ℝ)) * ‖f j‖ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
        (norm_nonneg _)
    linarith [homBesovSeminorm_nonneg (φ := φ) (s := s₁) (p := 2) (q := ∞) u]

end InterpolationAndHybrid

end TemperedDistribution

namespace MeasureTheory.Lp

section BesovInterpolationDualityWitnesses

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Real interpolation (logarithmic convexity) into `\dot B^s_{2,1}`**: for `s₁ < s₂`,
`θ ∈ (0, 1)`, and `s = θ s₁ + (1 - θ) s₂`,
`‖f‖_{\dot B^s_{2,1}} ≤ C ‖f‖_{\dot B^{s₁}_{2,∞}}^θ ‖f‖_{\dot B^{s₂}_{2,∞}}^{1 - θ}`. -/
theorem exists_homogBesovNorm_one_le_rpow_mul_rpow (φ : ContDiffBump (0 : E)) {s₁ s₂ θ : ℝ}
    (hs : s₁ < s₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Lp F 2 (volume : Measure E)},
      MemHomogBesov φ s₁ ∞ f → MemHomogBesov φ s₂ ∞ f →
      MemHomogBesov φ (θ * s₁ + (1 - θ) * s₂) 1 f ∧
      homogBesovNorm φ (θ * s₁ + (1 - θ) * s₂) 1 f ≤
        C * (homogBesovNorm φ s₁ ∞ f) ^ θ * (homogBesovNorm φ s₂ ∞ f) ^ (1 - θ) := by
  obtain ⟨C, hC, h⟩ := TemperedDistribution.exists_homBesovSeminorm_one_le_rpow_mul_rpow (F := F) φ
    hs hθ0 hθ1
  refine ⟨C, hC, fun {f} hf₁ hf₂ ↦ ?_⟩
  obtain ⟨hm, hle⟩ := h ((memHomogBesov_iff_memHomBesov φ s₁ ENNReal.top_ne_zero f).1 hf₁)
    ((memHomogBesov_iff_memHomBesov φ s₂ ENNReal.top_ne_zero f).1 hf₂)
  simpa only [← memHomogBesov_iff_memHomBesov φ _ one_ne_zero f,
    ← homogBesovNorm_eq_homBesovSeminorm] using And.intro hm hle

/-- **Real interpolation into `\dot B^s_{2,r}`** for every `r ≥ 1`. -/
theorem exists_homogBesovNorm_le_rpow_mul_rpow (φ : ContDiffBump (0 : E)) {s₁ s₂ θ : ℝ}
    (hs : s₁ < s₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ≥0∞}, 1 ≤ r → ∀ {f : Lp F 2 (volume : Measure E)},
      MemHomogBesov φ s₁ ∞ f → MemHomogBesov φ s₂ ∞ f →
      MemHomogBesov φ (θ * s₁ + (1 - θ) * s₂) r f ∧
      homogBesovNorm φ (θ * s₁ + (1 - θ) * s₂) r f ≤
        C * (homogBesovNorm φ s₁ ∞ f) ^ θ * (homogBesovNorm φ s₂ ∞ f) ^ (1 - θ) := by
  obtain ⟨C, hC, h⟩ := exists_homogBesovNorm_one_le_rpow_mul_rpow (F := F) φ hs hθ0 hθ1
  refine ⟨C, hC, fun {r} hr {f} hf₁ hf₂ ↦ ?_⟩
  obtain ⟨hmem1, hle1⟩ := h hf₁ hf₂
  exact ⟨hmem1.mono_exponent one_ne_zero hr,
    (homogBesovNorm_anti_exponent φ _ one_ne_zero hr hmem1).trans hle1⟩

/-! ### 3. Duality Pairing and Hybrid Intersection Space Bounds -/

private lemma two_rpow_shift_le (s : ℝ) {L : ℕ} {a b : ℤ} (h1 : -(L : ℤ) ≤ a - b)
    (h2 : a - b ≤ (L : ℤ)) :
    (2 : ℝ) ^ (s * (a : ℝ)) ≤ (2 : ℝ) ^ (|s| * (L : ℝ)) * (2 : ℝ) ^ (s * (b : ℝ)) := by
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hab : |(a : ℝ) - (b : ℝ)| ≤ (L : ℝ) := abs_le.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hsm : s * ((a : ℝ) - (b : ℝ)) ≤ |s| * (L : ℝ) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  linarith

/-- **Homogeneous Besov duality estimate**: for Hölder conjugate exponents `r, r'`
(`1/r + 1/r' = 1`) and `s : ℝ`, `‖⟪f, g⟫_ℂ‖ ≤ C ‖f‖_{\dot B^s_{2,r}} ‖g‖_{\dot B^{-s}_{2,r'}}`. -/
theorem exists_norm_inner_le_homogBesovNorm_mul [Nontrivial E]
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r r' : ℝ≥0∞} [ENNReal.HolderConjugate r r'],
      ∀ {f g : Lp F 2 (volume : Measure E)},
      MemHomogBesov φ s r f → MemHomogBesov φ (-s) r' g →
      ‖inner ℂ f g‖ ≤ C * homogBesovNorm φ s r f * homogBesovNorm φ (-s) r' g := by
  obtain ⟨L, hL1, hL⟩ := exists_littlewoodPaley_mul_eq_zero φ
  set S : Finset ℤ := Finset.Ioo (-(L : ℤ)) (L : ℤ)
  set C : ℝ := (S.card : ℝ) * (2 : ℝ) ^ (|s| * (L : ℝ))
  have hS_pos : 0 < S.card := Finset.card_pos.2 ⟨0, Finset.mem_Ioo.2 ⟨by omega, by omega⟩⟩
  refine ⟨C, mul_pos (Nat.cast_pos.2 hS_pos) (by positivity), fun {r r'} _ {f g} hf hg ↦ ?_⟩
  have htend : Tendsto (fun N : ℕ ↦ ‖inner ℂ (∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
      homogBlock F φ j f) g‖) atTop (𝓝 ‖inner ℂ f g‖) := by
    have hcont : Continuous fun h : Lp F 2 (volume : Measure E) ↦ ‖inner ℂ h g‖ :=
      (Continuous.inner continuous_id continuous_const).norm
    exact (hcont.tendsto f).comp (tendsto_sum_homogBlock_Ioc φ f)
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  have hinner_j : ∀ j : ℤ, ‖inner ℂ (homogBlock F φ j f) g‖ ≤
      (2 : ℝ) ^ (|s| * (L : ℝ)) * ∑ m ∈ S,
        homogBesovSeq φ s f j * homogBesovSeq φ (-s) g (j + m) := fun j ↦ by
    have hrep : homogBlock F φ j f =
        ∑ k ∈ Finset.Ioo (j - L) (j + L), homogBlock F φ k (homogBlock F φ j f) := by
      simpa [comp_apply, sum_apply] using
        (congrArg (fun T ↦ T f) (sum_homogBlock_comp_eq_self (F := F) φ hL j)).symm
    have hrew : inner ℂ (homogBlock F φ j f) g =
        ∑ k ∈ Finset.Ioo (j - L) (j + L), inner ℂ (homogBlock F φ j f) (homogBlock F φ k g) := by
      conv_lhs => rw [hrep]
      rw [sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← adjoint_inner_right, adjoint_homogBlock]
    rw [hrew]
    calc ‖∑ k ∈ Finset.Ioo (j - L) (j + L), inner ℂ (homogBlock F φ j f) (homogBlock F φ k g)‖
        ≤ ∑ k ∈ Finset.Ioo (j - L) (j + L), ‖homogBlock F φ j f‖ * ‖homogBlock F φ k g‖ :=
          (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ ↦ norm_inner_le_norm ..)
      _ = ∑ m ∈ S, ‖homogBlock F φ j f‖ * ‖homogBlock F φ (j + m) g‖ := by
          refine Finset.sum_bij (fun k _ ↦ k - j) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
            (fun m hm ↦ ⟨j + m, ?_, by omega⟩) (fun k _ ↦ by rw [add_sub_cancel])
          · rw [Finset.mem_Ioo] at hk ⊢; omega
          · rw [Finset.mem_Ioo] at hm ⊢; omega
      _ ≤ ∑ m ∈ S, (2 : ℝ) ^ (|s| * (L : ℝ)) *
            (homogBesovSeq φ s f j * homogBesovSeq φ (-s) g (j + m)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Ioo] at hm; simp only [homogBesovSeq_apply]
          have hsh := two_rpow_shift_le (-s) (L := L) (a := j) (b := j + m) (by omega) (by omega)
          rw [abs_neg] at hsh
          have hexp : (1 : ℝ) ≤ (2 : ℝ) ^ (|s| * (L : ℝ)) *
              ((2 : ℝ) ^ (s * (j : ℝ)) * (2 : ℝ) ^ (-s * ((j + m : ℤ) : ℝ))) := by
            have h1 := mul_le_mul_of_nonneg_left hsh (by positivity : 0 ≤ (2 : ℝ) ^ (s * (j : ℝ)))
            rw [← Real.rpow_add two_pos, show s * (j : ℝ) + -s * (j : ℝ) = 0 by ring,
              Real.rpow_zero] at h1
            linarith
          calc ‖homogBlock F φ j f‖ * ‖homogBlock F φ (j + m) g‖
              = 1 * (‖homogBlock F φ j f‖ * ‖homogBlock F φ (j + m) g‖) := (one_mul _).symm
            _ ≤ ((2 : ℝ) ^ (|s| * (L : ℝ)) *
                  ((2 : ℝ) ^ (s * (j : ℝ)) * (2 : ℝ) ^ (-s * ((j + m : ℤ) : ℝ)))) *
                  (‖homogBlock F φ j f‖ * ‖homogBlock F φ (j + m) g‖) :=
                mul_le_mul_of_nonneg_right hexp (by positivity)
            _ = (2 : ℝ) ^ (|s| * (L : ℝ)) * (((2 : ℝ) ^ (s * (j : ℝ)) * ‖homogBlock F φ j f‖) *
                  ((2 : ℝ) ^ (-s * ((j + m : ℤ) : ℝ)) * ‖homogBlock F φ (j + m) g‖)) := by ring
      _ = (2 : ℝ) ^ (|s| * (L : ℝ)) * ∑ m ∈ S,
            homogBesovSeq φ s f j * homogBesovSeq φ (-s) g (j + m) := (Finset.mul_sum ..).symm
  have hshift : ∀ m : ℤ,
      ∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
        homogBesovSeq φ s f j * homogBesovSeq φ (-s) g (j + m) ≤
      homogBesovNorm φ s r f * homogBesovNorm φ (-s) r' g := fun m ↦ by
    have hprod : eLpNorm (homogBesovSeq φ s f • fun j ↦ homogBesovSeq φ (-s) g (j + m)) 1
        Measure.count ≤ homogBesovENorm φ s r f * homogBesovENorm φ (-s) r' g :=
      (eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one).trans_eq
        (by rw [eLpNorm_comp_add_count, homogBesovENorm_def, homogBesovENorm_def])
    have hsum_le : ENNReal.ofReal (∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
          homogBesovSeq φ s f j * homogBesovSeq φ (-s) g (j + m)) ≤
        homogBesovENorm φ s r f * homogBesovENorm φ (-s) r' g := by
      calc ENNReal.ofReal (∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
              homogBesovSeq φ s f j * homogBesovSeq φ (-s) g (j + m))
          = ∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
              ‖(homogBesovSeq φ s f • fun j ↦ homogBesovSeq φ (-s) g (j + m)) j‖ₑ := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
              mul_nonneg (homogBesovSeq_nonneg ..) (homogBesovSeq_nonneg ..))]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Pi.smul_apply', smul_eq_mul, ← ofReal_norm,
                Real.norm_of_nonneg
                  (mul_nonneg (homogBesovSeq_nonneg ..) (homogBesovSeq_nonneg ..))]
        _ ≤ ∑' j : ℤ, ‖(homogBesovSeq φ s f • fun j ↦ homogBesovSeq φ (-s) g (j + m)) j‖ₑ :=
            sum_le_tsum _
        _ = eLpNorm (homogBesovSeq φ s f • fun j ↦ homogBesovSeq φ (-s) g (j + m)) 1
              Measure.count := by
            rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
              lintegral_count]
        _ ≤ homogBesovENorm φ s r f * homogBesovENorm φ (-s) r' g := hprod
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ((memHomogBesov_iff ..).1 hf) ((memHomogBesov_iff ..).1 hg)) hsum_le
    rw [homogBesovNorm_def, homogBesovNorm_def]
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (homogBesovSeq_nonneg ..) (homogBesovSeq_nonneg ..)),
      ENNReal.toReal_mul] at htr
  calc ‖inner ℂ (∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), homogBlock F φ j f) g‖
      ≤ ∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), (2 : ℝ) ^ (|s| * (L : ℝ)) *
          ∑ m ∈ S, homogBesovSeq φ s f j * homogBesovSeq φ (-s) g (j + m) := by
        rw [sum_inner]; exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ ↦ hinner_j j)
    _ = (2 : ℝ) ^ (|s| * (L : ℝ)) * ∑ m ∈ S, ∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
          homogBesovSeq φ s f j * homogBesovSeq φ (-s) g (j + m) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 : ℝ) ^ (|s| * (L : ℝ)) * ∑ _m ∈ S,
          (homogBesovNorm φ s r f * homogBesovNorm φ (-s) r' g) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hshift m) (by positivity)
    _ = C * homogBesovNorm φ s r f * homogBesovNorm φ (-s) r' g := by
        simp only [Finset.sum_const, nsmul_eq_mul, C]; ring

/-- **Duality converse for `\dot B^s_{2,∞}`**: if `‖⟪f, ψ⟫_ℂ‖ ≤ A ‖ψ‖_{\dot B^{-s}_{2,1}}` for
all `ψ ∈ \dot B^{-s}_{2,1}` (`A ≥ 0`), then `f ∈ \dot B^s_{2,∞}` and
`‖f‖_{\dot B^s_{2,∞}} ≤ C A`. -/
theorem exists_homogBesovNorm_top_le_of_forall_inner_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Lp F 2 (volume : Measure E)} {A : ℝ}, 0 ≤ A →
      (∀ ψ : Lp F 2 (volume : Measure E), MemHomogBesov φ (-s) 1 ψ →
        ‖inner ℂ f ψ‖ ≤ A * homogBesovNorm φ (-s) 1 ψ) →
      MemHomogBesov φ s ∞ f ∧ homogBesovNorm φ s ∞ f ≤ C * A := by
  obtain ⟨L, hL1, hL⟩ := exists_homogBlock_comp_eq_zero (F := F) φ
  set S : Finset ℤ := Finset.Ioo (-(L : ℤ)) (L : ℤ)
  set C : ℝ := (S.card : ℝ) * (2 : ℝ) ^ (|s| * (L : ℝ))
  have hS_pos : 0 < S.card := Finset.card_pos.2 ⟨0, Finset.mem_Ioo.2 ⟨by omega, by omega⟩⟩
  refine ⟨C, mul_pos (Nat.cast_pos.2 hS_pos) (by positivity), fun {f A} hA htest ↦ ?_⟩
  have hj_bound : ∀ j : ℤ, homogBesovSeq φ s f j ≤ C * A := fun j ↦ by
    set ψ : Lp F 2 (volume : Measure E) := homogBlock F φ j (homogBlock F φ j f)
    have hψ_zero : ∀ k : ℤ, k ∉ Finset.Ioo (j - L) (j + L) → homogBlock F φ k ψ = 0 :=
      fun k hk ↦ by
        rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hk
        exact congrArg (fun T ↦ T (homogBlock F φ j f)) (hL k j (by
          rcases hk with hk | hk <;> [rw [abs_of_nonpos (by omega)];
            rw [abs_of_nonneg (by omega)]] <;> omega))
    have hψ_enorm : homogBesovENorm φ (-s) 1 ψ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-s * (j : ℝ)) * ‖homogBlock F φ j f‖) := by
      rw [homogBesovENorm_one_eq_tsum, tsum_eq_sum (s := Finset.Ioo (j - L) (j + L))
        (fun k hk ↦ by simp [homogBesovSeq_apply, hψ_zero k hk])]
      calc ∑ k ∈ Finset.Ioo (j - L) (j + L), ‖homogBesovSeq φ (-s) ψ k‖ₑ
          ≤ ∑ _k ∈ Finset.Ioo (j - L) (j + L), ENNReal.ofReal ((2 : ℝ) ^ (|s| * (L : ℝ)) *
              (2 : ℝ) ^ (-s * (j : ℝ)) * ‖homogBlock F φ j f‖) := Finset.sum_le_sum fun k hk ↦ by
            rw [Finset.mem_Ioo] at hk
            rw [← ofReal_norm, Real.norm_of_nonneg (homogBesovSeq_nonneg ..), homogBesovSeq_apply]
            have hsh := two_rpow_shift_le (-s) (L := L) (a := k) (b := j) (by omega) (by omega)
            rw [abs_neg] at hsh
            exact ENNReal.ofReal_le_ofReal (mul_le_mul hsh
              ((norm_homogBlock_apply_le φ k ψ).trans (norm_homogBlock_apply_le φ j _))
              (norm_nonneg _) (by positivity))
        _ = ENNReal.ofReal (C * (2 : ℝ) ^ (-s * (j : ℝ)) * ‖homogBlock F φ j f‖) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              show (Finset.Ioo (j - L) (j + L)).card = S.card by simp only [S, Int.card_Ioo]; omega]
            dsimp only [C]; ring_nf
    have hsq : ‖homogBlock F φ j f‖ ^ 2 ≤
        A * (C * (2 : ℝ) ^ (-s * (j : ℝ)) * ‖homogBlock F φ j f‖) := by
      have hinner : ‖inner ℂ f ψ‖ = ‖homogBlock F φ j f‖ ^ 2 := by
        have h1 : inner ℂ f ψ = inner ℂ (homogBlock F φ j f) (homogBlock F φ j f) := by
          dsimp only [ψ]; rw [← adjoint_inner_right, adjoint_homogBlock]
        rw [h1, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
      rw [← hinner]
      have hnorm_le : homogBesovNorm φ (-s) 1 ψ ≤
          C * (2 : ℝ) ^ (-s * (j : ℝ)) * ‖homogBlock F φ j f‖ := by
        rw [homogBesovNorm_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hψ_enorm
      exact (htest ψ ((memHomogBesov_iff ..).2
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hψ_enorm))).trans
        (mul_le_mul_of_nonneg_left hnorm_le hA)
    by_cases h0 : ‖homogBlock F φ j f‖ = 0
    · rw [homogBesovSeq_apply, h0, mul_zero]; positivity
    · have hpos : 0 < ‖homogBlock F φ j f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : ‖homogBlock F φ j f‖ ≤ C * A * (2 : ℝ) ^ (-s * (j : ℝ)) := by nlinarith
      rw [homogBesovSeq_apply]
      calc (2 : ℝ) ^ (s * (j : ℝ)) * ‖homogBlock F φ j f‖
          ≤ (2 : ℝ) ^ (s * (j : ℝ)) * (C * A * (2 : ℝ) ^ (-s * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * A * ((2 : ℝ) ^ (s * (j : ℝ)) * (2 : ℝ) ^ (-s * (j : ℝ))) := by ring
        _ = C * A := by
            rw [← Real.rpow_add two_pos, show s * (j : ℝ) + -s * (j : ℝ) = 0 by ring,
              Real.rpow_zero, mul_one]
  have htop : homogBesovENorm φ s ∞ f ≤ ENNReal.ofReal (C * A) := by
    rw [homogBesovENorm_top_eq_iSup]; refine iSup_le fun j ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (homogBesovSeq_nonneg ..)]
    exact ENNReal.ofReal_le_ofReal (hj_bound j)
  exact ⟨(memHomogBesov_iff ..).2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop),
    by rw [homogBesovNorm_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) htop⟩

/-- **Hybrid intersection dominance (`\dot B^s_{2,1}`)** for `s ∈ (s₁, s₂)`. -/
theorem exists_homogBesovNorm_one_le_hybrid (φ : ContDiffBump (0 : E)) {s₁ s₂ s : ℝ}
    (hs₁ : s₁ < s) (hs₂ : s < s₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Lp F 2 (volume : Measure E)},
      MemHomogBesov φ s₁ ∞ f → MemHomogBesov φ s₂ 2 f →
      MemHomogBesov φ s 1 f ∧
      homogBesovNorm φ s 1 f ≤ C * (homogBesovNorm φ s₁ ∞ f + homogBesovNorm φ s₂ 2 f) := by
  obtain ⟨C, hC, h⟩ := TemperedDistribution.exists_homBesovSeminorm_one_le_hybrid (F := F) φ hs₁ hs₂
  refine ⟨C, hC, fun {f} hf₁ hf₂ ↦ ?_⟩
  obtain ⟨hm, hle⟩ := h ((memHomogBesov_iff_memHomBesov φ s₁ ENNReal.top_ne_zero f).1 hf₁)
    ((TemperedDistribution.memHomSobolev_def φ s₂ _).2
      ((memHomogBesov_iff_memHomBesov φ s₂ two_ne_zero f).1 hf₂))
  rw [TemperedDistribution.homSobolevSeminorm_def] at hle
  simpa only [← memHomogBesov_iff_memHomBesov φ s one_ne_zero f,
    ← homogBesovNorm_eq_homBesovSeminorm] using And.intro hm hle

/-- **Hybrid intersection dominance (`\dot H^s`)** for `s ∈ (s₁, s₂)`. -/
theorem exists_homogSobolevNorm_le_hybrid [Nontrivial E] (φ : ContDiffBump (0 : E)) {s₁ s₂ s : ℝ}
    (hs₁ : s₁ < s) (hs₂ : s < s₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Lp F 2 (volume : Measure E)},
      MemHomogBesov φ s₁ ∞ f → MemHomogBesov φ s₂ 2 f →
      homogSobolevENorm s f ≠ ⊤ ∧
      homogSobolevNorm s f ≤ C * (homogBesovNorm φ s₁ ∞ f + homogBesovNorm φ s₂ 2 f) := by
  obtain ⟨C₁, hC₁, hhyb⟩ := exists_homogBesovNorm_one_le_hybrid (F := F) φ hs₁ hs₂
  obtain ⟨c₁, _, hc₁, _, hpl⟩ := exists_homogBesovNorm_two_equiv_homogSobolevNorm (F := F) φ s
  refine ⟨C₁ / c₁, div_pos hC₁ hc₁, fun {f} hf₁ hf₂ ↦ ?_⟩
  obtain ⟨hmem1, hle1⟩ := hhyb hf₁ hf₂
  obtain ⟨hiff, hlo, _⟩ := hpl f
  refine ⟨hiff.1 (hmem1.mono_exponent one_ne_zero (by norm_num)), ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]
  exact hlo.trans ((homogBesovNorm_anti_exponent φ s one_ne_zero (by norm_num) hmem1).trans hle1)

/-- **Hybrid intersection dominance (`\dot B^s_{2,∞}`)** for `s ∈ [s₁, s₂]`. -/
theorem homogBesovNorm_top_le_hybrid (φ : ContDiffBump (0 : E)) {s₁ s₂ s : ℝ}
    (hs₁ : s₁ ≤ s) (hs₂ : s ≤ s₂) {f : Lp F 2 (volume : Measure E)}
    (hf₁ : MemHomogBesov φ s₁ ∞ f) (hf₂ : MemHomogBesov φ s₂ 2 f) :
    MemHomogBesov φ s ∞ f ∧
    homogBesovNorm φ s ∞ f ≤ homogBesovNorm φ s₁ ∞ f + homogBesovNorm φ s₂ 2 f := by
  obtain ⟨hm, hle⟩ := TemperedDistribution.homBesovSeminorm_top_le_hybrid φ hs₁ hs₂
    ((memHomogBesov_iff_memHomBesov φ s₁ ENNReal.top_ne_zero f).1 hf₁)
    ((TemperedDistribution.memHomSobolev_def φ s₂ _).2
      ((memHomogBesov_iff_memHomBesov φ s₂ two_ne_zero f).1 hf₂))
  rw [TemperedDistribution.homSobolevSeminorm_def] at hle
  simpa only [← memHomogBesov_iff_memHomBesov φ s ENNReal.top_ne_zero f,
    ← homogBesovNorm_eq_homBesovSeminorm] using And.intro hm hle

/-! ### 4. Nontriviality Witnesses (Positive and Negative) -/

omit [MeasurableSpace E] [BorelSpace E] in
private lemma _root_.ContDiffBump.exists_ball_littlewoodPaley_pos' [Nontrivial E]
    (φ : ContDiffBump (0 : E)) :
    ∃ (ξ₀ : E) (δ c : ℝ), 0 < δ ∧ 0 < c ∧
      ∀ ξ ∈ Metric.ball ξ₀ δ, c ≤ |φ.littlewoodPaley 0 ξ| := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℤ, φ.littlewoodPaley j₀ e ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero ((φ.hasSum_littlewoodPaley he).unique (by simpa only [h] using hasSum_zero))
  set ξ₀ : E := ((2 : ℝ) ^ j₀)⁻¹ • e
  have hξ₀ : φ.littlewoodPaley 0 ξ₀ ≠ 0 := by rwa [← φ.littlewoodPaley_apply_eq_zero_apply j₀ e]
  set c : ℝ := |φ.littlewoodPaley 0 ξ₀| / 2
  have hc : 0 < c := half_pos (abs_pos.2 hξ₀)
  have hcont : Continuous fun ξ : E ↦ |φ.littlewoodPaley 0 ξ| :=
    continuous_abs.comp (φ.contDiff_littlewoodPaley (n := 0) 0).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := ξ₀)) c hc
  refine ⟨ξ₀, δ, c, hδ, hc, fun ξ hξ ↦ ?_⟩
  have hdist : abs (|φ.littlewoodPaley 0 ξ| - |φ.littlewoodPaley 0 ξ₀|) ≤ c := by
    rw [← Real.dist_eq]; exact (hball hξ).le
  linarith [(abs_sub_le_iff.1 hdist).2, show |φ.littlewoodPaley 0 ξ₀| = 2 * c by dsimp [c]; ring]

/-- Frequency-localized `L²` packet at scale `j` with controlled `L²` norm and `j`-block lower
bound. -/
private lemma _root_.MeasureTheory.Lp.exists_scaled_packet_homogBlock_bounds'
    [Nontrivial E] [Nontrivial F] (φ : ContDiffBump (0 : E)) :
    ∃ c : ℝ, 0 < c ∧ ∃ u₀ : ℤ → Lp F 2 (volume : Measure E),
      (∀ j : ℤ, ‖u₀ j‖ = 1) ∧
      (∀ (j k : ℤ) {L : ℕ}, (∀ m n : ℤ, (L : ℤ) ≤ |m - n| → ∀ ξ : E,
        φ.littlewoodPaley m ξ * φ.littlewoodPaley n ξ = 0) →
        (L : ℤ) ≤ |k - j| → homogBlock F φ k (u₀ j) = 0) ∧
      (∀ j : ℤ, c ≤ ‖homogBlock F φ j (u₀ j)‖) := by
  obtain ⟨ξ₀, δ, c, hδ, hc, hball⟩ := φ.exists_ball_littlewoodPaley_pos'
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  set v : F := (‖v₀‖⁻¹ : ℝ) • v₀
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  set B : ℤ → Set E := fun j ↦ Metric.ball (((2 : ℝ) ^ j) • ξ₀) (((2 : ℝ) ^ j) * δ)
  have hB_meas (j : ℤ) : MeasurableSet (B j) := measurableSet_ball
  have hB_pos (j : ℤ) : 0 < volume (B j) :=
    Metric.measure_ball_pos volume _ (mul_pos (zpow_pos two_pos j) hδ)
  have hB_fin (j : ℤ) : volume (B j) ≠ ⊤ := measure_ball_lt_top.ne
  have hB_lp (j : ℤ) {ξ : E} (hξ : ξ ∈ B j) : c ≤ |φ.littlewoodPaley j ξ| := by
    have hpos : 0 < (2 : ℝ) ^ j := zpow_pos two_pos j
    rw [φ.littlewoodPaley_apply_eq_zero_apply j ξ]
    refine hball _ ?_
    rw [Metric.mem_ball, dist_eq_norm_sub] at hξ ⊢
    rw [show ((2 : ℝ) ^ j)⁻¹ • ξ - ξ₀ = ((2 : ℝ) ^ j)⁻¹ • (ξ - ((2 : ℝ) ^ j) • ξ₀) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul],
      norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_lt_iff₀ hpos]
    exact hξ
  set unit : ℤ → Lp F 2 (volume : Measure E) := fun j ↦
    ((volume (B j)).toReal ^ (-(1 : ℝ) / 2) : ℝ) • indicatorConstLp 2 (hB_meas j) (hB_fin j) v
  have hunit_norm (j : ℤ) : ‖unit j‖ = 1 := by
    have hvol_pos : 0 < (volume (B j)).toReal := ENNReal.toReal_pos (hB_pos j).ne' (hB_fin j)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hvol_pos.le _),
      norm_indicatorConstLp (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
      Measure.real_def, hv_norm, one_mul, ← Real.rpow_add hvol_pos,
      show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero]
  have hunit_out (j : ℤ) : ∀ᵐ ξ ∂(volume : Measure E), ξ ∉ B j → (unit j) ξ = 0 := by
    filter_upwards [Lp.coeFn_smul ((volume (B j)).toReal ^ (-(1 : ℝ) / 2) : ℝ)
        (indicatorConstLp 2 (hB_meas j) (hB_fin j) v),
      indicatorConstLp_coeFn (p := 2) (hs := hB_meas j) (hμs := hB_fin j) (c := v)] with
      ξ h1 h2 hnot
    rw [h1, Pi.smul_apply, h2, Set.indicator_of_notMem hnot, smul_zero]
  set u₀ : ℤ → Lp F 2 (volume : Measure E) := fun j ↦ 𝓕⁻ (unit j)
  refine ⟨c, hc, u₀, fun j ↦ by rw [← Lp.norm_fourier_eq, FourierInvPair.fourier_fourierInv_eq,
    hunit_norm], fun j k {L} hL hkj ↦ ?_, fun j ↦ ?_⟩
  · rw [← (Lp.fourierTransformₗᵢ E F).map_eq_zero_iff]
    change 𝓕 (homogBlock F φ k (u₀ j)) = 0
    rw [fourier_homogBlock, FourierInvPair.fourier_fourierInv_eq]; apply Lp.ext
    filter_upwards [coeFn_lpSMul (r := 2) (littlewoodPaleySymbol φ k) (unit j),
      littlewoodPaleySymbol_coeFn φ k, hunit_out j,
      Lp.coeFn_zero F 2 (volume : Measure E)] with ξ h1 h2 hout h0
    rw [h1, Pi.smul_apply', h2, h0, Pi.zero_apply]
    by_cases hξ : ξ ∈ B j
    · rw [(mul_eq_zero.1 (hL k j hkj ξ)).resolve_right (abs_pos.1 (hc.trans_le (hB_lp j hξ))),
        Complex.ofReal_zero, zero_smul]
    · rw [hout hξ, smul_zero]
  · rw [← Lp.norm_fourier_eq, fourier_homogBlock, FourierInvPair.fourier_fourierInv_eq]
    have hle : ‖(c : ℝ) • unit j‖ ≤ ‖(littlewoodPaleySymbol φ j • unit j : Lp F 2 volume)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
        ?_)
      filter_upwards [Lp.coeFn_smul c (unit j),
        coeFn_lpSMul (r := 2) (littlewoodPaleySymbol φ j) (unit j),
        littlewoodPaleySymbol_coeFn φ j, hunit_out j] with ξ h1 h2 h3 hout
      rw [h1, Pi.smul_apply, h2, Pi.smul_apply', h3, norm_smul, norm_smul,
        Real.norm_of_nonneg hc.le, Complex.norm_real, Real.norm_eq_abs]
      by_cases hξ : ξ ∈ B j
      · exact mul_le_mul_of_nonneg_right (hB_lp j hξ) (norm_nonneg _)
      · simp [hout hξ]
    rwa [norm_smul, Real.norm_of_nonneg hc.le, hunit_norm, mul_one] at hle

/-- **Positive witness**: on nontrivial `E` and `F`, there exists a nonzero `f ∈ L²(E, F)` with
`MemHomogBesov φ s r f` for all `s, r` and `0 < homogBesovNorm φ s r f` whenever `r ≠ 0`. -/
theorem exists_ne_zero_memHomogBesov_and_pos [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) :
    ∃ f : Lp F 2 (volume : Measure E), f ≠ 0 ∧
      (∀ (s : ℝ) (r : ℝ≥0∞), MemHomogBesov φ s r f) ∧
      (∀ (s : ℝ) {r : ℝ≥0∞}, r ≠ 0 → 0 < homogBesovNorm φ s r f) := by
  obtain ⟨c, hc, u₀, _, hu_orth, hu_lb⟩ := exists_scaled_packet_homogBlock_bounds' (F := F) φ
  obtain ⟨L, _, hL⟩ := exists_littlewoodPaley_mul_eq_zero φ
  set f : Lp F 2 (volume : Measure E) := u₀ 0
  have hblock0_ne : homogBlock F φ 0 f ≠ 0 :=
    norm_pos_iff.1 (hc.trans_le (hu_lb 0))
  have hmem_all (s : ℝ) (r : ℝ≥0∞) : MemHomogBesov φ s r f := by
    have hzero (j : ℤ) (hj : j ∉ Finset.Ioo (-(L : ℤ)) (L : ℤ)) : homogBesovSeq φ s f j = 0 := by
      rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hj
      rw [homogBesovSeq_apply, hu_orth 0 j hL (by
        rcases hj with hj | hj <;> [rw [abs_of_nonpos (by omega)];
          rw [abs_of_nonneg (by omega)]] <;> omega), norm_zero, mul_zero]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [memHomogBesov_iff, homogBesovENorm_def,
        eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable]
      exact ENNReal.zero_ne_top
    · have hfin : (Function.support fun j : ℤ ↦ (2 : ℝ) ^ (s * (j : ℝ)) *
          ‖homogBlock F φ j f‖).Finite :=
        (Finset.Ioo (-(L : ℤ)) (L : ℤ)).finite_toSet.subset fun j hj ↦ by
          by_contra hnot; exact hj (by simpa only [homogBesovSeq_apply] using hzero j hnot)
      exact (memHomogBesov_iff_memHomBesov φ s hr0 f).2
        (TemperedDistribution.memHomBesov_iff.2 ⟨fun j ↦ homogBlock F φ j f,
          fun j ↦ (toTemperedDistribution_homogBlock φ j f).symm,
          (memℓp_zero hfin).of_exponent_ge bot_le⟩)
  refine ⟨f, fun h0 ↦ hblock0_ne (by rw [h0, map_zero]), hmem_all, fun s {r} hr ↦ ?_⟩
  have hpos0 : 0 < homogBesovSeq φ s f 0 := by
    rw [homogBesovSeq_apply]; exact mul_pos (by positivity) (norm_pos_iff.2 hblock0_ne)
  exact hpos0.trans_le (homogBesovSeq_le_homogBesovNorm φ s hr (hmem_all s r) 0)

/-- **Negative witness**: on nontrivial `E` and `F`, for `s ≠ 0` and `r ≠ 0`, there exists
`f ∈ L²(E, F)` with `¬ MemHomogBesov φ s r f`. -/
theorem exists_not_memHomogBesov [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : s ≠ 0) {r : ℝ≥0∞} (hr : r ≠ 0) :
    ∃ f : Lp F 2 (volume : Measure E), ¬ MemHomogBesov φ s r f := by
  obtain ⟨c, hc, u₀, hu_norm, hu_orth, hu_lb⟩ :=
    exists_scaled_packet_homogBlock_bounds' (F := F) φ
  obtain ⟨L, hL1, hL⟩ := exists_littlewoodPaley_mul_eq_zero φ
  set sgn : ℤ := if 0 < s then 1 else -1
  have hsgn_abs : 0 < s * (sgn : ℝ) := by
    dsimp only [sgn]; split_ifs with h
    · simpa using h
    · have hlt : s < 0 := lt_of_le_of_ne (not_lt.1 h) hs; push_cast; linarith
  set jseq : ℕ → ℤ := fun k ↦ sgn * (L : ℤ) * (k : ℤ)
  set α : ℝ := s * (sgn : ℝ) * (L : ℝ) / 2
  have hα : 0 < α := by have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega); positivity
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα)
  set term : ℕ → Lp F 2 (volume : Measure E) := fun k ↦ ((q ^ k : ℝ) : ℂ) • u₀ (jseq k)
  have hsumm : Summable term := Summable.of_norm <| by
    simpa [term, norm_smul, Complex.norm_of_nonneg (pow_nonneg hq_nn _), hu_norm] using
      summable_geometric_of_lt_one hq_nn hq_lt
  set f : Lp F 2 (volume : Measure E) := ∑' k : ℕ, term k
  refine ⟨f, fun hf_mem ↦ ?_⟩
  have hblock_f (k : ℕ) : homogBlock F φ (jseq k) f = homogBlock F φ (jseq k) (term k) := by
    have hsingle : HasSum (fun m : ℕ ↦ homogBlock F φ (jseq k) (term m))
        (homogBlock F φ (jseq k) (term k)) := by
      have hite : (fun m : ℕ ↦ if m = k then homogBlock F φ (jseq k) (term k) else 0) =
          fun m : ℕ ↦ homogBlock F φ (jseq k) (term m) := by
        funext m; split_ifs with hmk
        · subst hmk; rfl
        · dsimp only [term]; rw [map_smul, hu_orth (jseq m) (jseq k) hL ?_, smul_zero]
          have h1' : |jseq k - jseq m| = (L : ℤ) * |(k : ℤ) - (m : ℤ)| := by
            rw [show jseq k - jseq m = sgn * ((L : ℤ) * ((k : ℤ) - (m : ℤ))) by
                dsimp only [jseq]; ring,
              abs_mul, show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> decide, one_mul,
              abs_mul, abs_of_nonneg (Nat.cast_nonneg L)]
          have hkm1 : (1 : ℤ) ≤ |(k : ℤ) - (m : ℤ)| := Int.one_le_abs (by omega)
          rw [h1']; nlinarith
      rw [← hite]; exact hasSum_ite_eq k _
    exact (hsumm.hasSum.map (homogBlock F φ (jseq k)) (homogBlock F φ (jseq k)).continuous).unique
      hsingle
  have hseq_lb (k : ℕ) : c * ((2 : ℝ) ^ α) ^ k ≤ homogBesovNorm φ s r f := by
    refine le_trans ?_ (homogBesovSeq_le_homogBesovNorm φ s hr hf_mem (jseq k))
    rw [homogBesovSeq_apply, hblock_f k]
    dsimp only [term]
    rw [map_smul, norm_smul, Complex.norm_of_nonneg (pow_nonneg hq_nn k)]
    calc c * ((2 : ℝ) ^ α) ^ k
        = (2 : ℝ) ^ (s * (jseq k : ℝ)) * (q ^ k * c) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ α) k, ← Real.rpow_mul zero_le_two,
            show q ^ k = (2 : ℝ) ^ (-α * (k : ℝ)) by
              dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]]
          have hpow : (2 : ℝ) ^ (s * (jseq k : ℝ)) * (2 : ℝ) ^ (-α * (k : ℝ)) =
              (2 : ℝ) ^ (α * (k : ℝ)) := by
            rw [← Real.rpow_add two_pos]; congr 1; dsimp only [jseq, α]; push_cast; ring
          rw [← hpow]; ring
      _ ≤ (2 : ℝ) ^ (s * (jseq k : ℝ)) * (q ^ k * ‖homogBlock F φ (jseq k) (u₀ (jseq k))‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu_lb (jseq k)) (pow_nonneg hq_nn k)) (by positivity)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (homogBesovNorm φ s r f / c)
    (Real.one_lt_rpow one_lt_two hα)
  linarith [(div_lt_iff₀ hc).1 hk, hseq_lb k]

end BesovInterpolationDualityWitnesses

end MeasureTheory.Lp

/-! ### 5. Distributional `p = 2` Bernstein Estimates and Non-`L²` Witnesses on `𝓢'(E, F)` -/

namespace TemperedDistribution

section HilbertDistributionalEstimates

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private theorem memHomBesov_and_seminorm_le_of_pointwise (φ : ContDiffBump (0 : E))
    {s₀ s : ℝ} (r : ℝ≥0∞) [Fact (1 ≤ r)] {u v : 𝓢'(E, F)}
    {f g : ℤ → Lp F 2 (volume : Measure E)}
    (hf : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j)
    (hg : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j v = g j)
    (hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s₀ * (j : ℝ)) * ‖f j‖) r) (c : ℝ≥0)
    (hpt : ∀ j : ℤ, (2 : ℝ) ^ (s * (j : ℝ)) * ‖g j‖ ≤
      (c : ℝ) * ((2 : ℝ) ^ (s₀ * (j : ℝ)) * ‖f j‖)) :
    v.MemHomBesov φ s 2 r ∧
      homBesovSeminorm φ s 2 r v ≤ (c : ℝ) * homBesovSeminorm φ s₀ 2 r u := by
  refine memHomBesov_and_seminorm_le_of_eLpNorm_le φ s r hg
    (mul_nonneg c.coe_nonneg (homBesovSeminorm_nonneg u)) ?_
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (g := fun j : ℤ ↦ (2 : ℝ) ^ (s₀ * (j : ℝ)) * ‖f j‖) (c := c)
    Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun j ↦ ?_) r).trans_eq ?_
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hpt j
  · rw [eLpNorm_count_eq_ofReal_homBesovSeminorm φ s₀ r hf hmem,
      ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def, smul_eq_mul]

/-- **Distributional low-pass Bernstein inequality on `𝓢'(E, F)`**: for `s₀ ≤ s` and `1 ≤ r`,
`\dot S_{j₀}` maps `\dot B^{s₀}_{2,r}` into `\dot B^s_{2,r}` with norm `≤ C 2^{(s - s₀) j₀}` and
preserves `IsHomRealized φ`. -/
theorem exists_homBesovSeminorm_homLowFreqCutoff_le (φ : ContDiffBump (0 : E)) {s₀ s : ℝ}
    (hs : s₀ ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j₀ : ℤ) (r : ℝ≥0∞) [Fact (1 ≤ r)] {u : 𝓢'(E, F)},
      u.MemHomBesov φ s₀ 2 r →
      (IsHomRealized φ u → IsHomRealized φ (homLowFreqCutoff F φ j₀ u)) ∧
      (homLowFreqCutoff F φ j₀ u).MemHomBesov φ s 2 r ∧
      homBesovSeminorm φ s 2 r (homLowFreqCutoff F φ j₀ u) ≤
        C * (2 : ℝ) ^ ((s - s₀) * (j₀ : ℝ)) * homBesovSeminorm φ s₀ 2 r u := by
  obtain ⟨K, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  have hK : φ.rOut ≤ 2 ^ K * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hn).le
  refine ⟨(2 : ℝ) ^ ((s - s₀) * (K : ℝ)), by positivity, fun j₀ r _ {u} hu ↦ ?_⟩
  have htg (j : ℤ) : (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero j two_ne_zero))).comp_left
      Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))
  have hreal : IsHomRealized φ u → IsHomRealized φ (homLowFreqCutoff F φ j₀ u) := fun hru ψ ↦ by
    have hcomm (j : ℤ) : homLowFreqCutoff F φ j (homLowFreqCutoff F φ j₀ u) ψ =
        homLowFreqCutoff F φ j u
          (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (φ (((2 : ℝ) ^ j₀)⁻¹ • ξ) : ℂ)) (𝓕⁻ ψ))) := by
      have heq : homLowFreqCutoff F φ j (homLowFreqCutoff F φ j₀ u) =
          homLowFreqCutoff F φ j₀ (homLowFreqCutoff F φ j u) := by
        rw [homLowFreqCutoff_apply, homLowFreqCutoff_apply, homLowFreqCutoff_apply (j := j₀),
          homLowFreqCutoff_apply (j := j),
          fourierMultiplierCLM_fourierMultiplierCLM_apply (htg j₀) (htg j), mul_comm]
        exact (fourierMultiplierCLM_fourierMultiplierCLM_apply (htg j) (htg j₀) u).symm
      rw [heq, homLowFreqCutoff_apply (j := j₀), fourierMultiplierCLM_apply_apply]
    simp_rw [hcomm]; exact hru _
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  set g : ℤ → Lp F 2 (volume : Measure E) := fun j ↦
    if j₀ + (K : ℤ) < j then 0 else Lp.homogLowPass F φ j₀ (f j)
  have hg (j : ℤ) : homLittlewoodPaleyBlock F φ j (homLowFreqCutoff F φ j₀ u) = g j := by
    dsimp only [g]; split_ifs with hj
    · rw [homLowFreqCutoff_apply, homLittlewoodPaleyBlock_apply,
        fourierMultiplierCLM_fourierMultiplierCLM_apply (htg j₀)
          (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
      have hzero : ((fun ξ : E ↦ (φ (((2 : ℝ) ^ j₀)⁻¹ • ξ) : ℂ)) *
          fun ξ : E ↦ (φ.littlewoodPaley j ξ : ℂ)) = fun _ ↦ 0 := by
        funext ξ; simp only [Pi.mul_apply, ← Complex.ofReal_mul]
        rcases le_or_gt ‖ξ‖ (2 ^ (j - 1) * φ.rIn) with hξ | hξ
        · rw [φ.littlewoodPaley_eq_zero_of_norm_le hξ, mul_zero, Complex.ofReal_zero]
        · refine Complex.ofReal_eq_zero.2 (mul_eq_zero_of_left (φ.zero_of_le_dist ?_) _)
          rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (zpow_nonneg zero_le_two _),
            le_inv_mul_iff₀ (zpow_pos two_pos j₀)]
          exact (mul_le_mul_of_nonneg_left hK (zpow_nonneg zero_le_two _)).trans <| by
            rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
            exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega))
              φ.rIn_pos.le).trans hξ.le
      rw [hzero, fourierMultiplierCLM_const, zero_smul, zero_apply, Lp.toTemperedDistribution_zero]
    · rw [homLowFreqCutoff_apply, homLittlewoodPaleyBlock_fourierMultiplierCLM_comm φ (htg j₀),
        ← homLowFreqCutoff_apply, hf j, Lp.toTemperedDistribution_homogLowPass]
  set factor : ℝ≥0 := ⟨(2 : ℝ) ^ ((s - s₀) * (K : ℝ)) * (2 : ℝ) ^ ((s - s₀) * (j₀ : ℝ)),
    by positivity⟩
  obtain ⟨hmem', hle'⟩ := memHomBesov_and_seminorm_le_of_pointwise φ r hf hg hmem factor fun j ↦ by
    dsimp only [g]; split_ifs with hj
    · rw [norm_zero, mul_zero]; positivity
    · rw [not_lt] at hj
      have hnorm : ‖Lp.homogLowPass F φ j₀ (f j)‖ ≤ ‖f j‖ := by
        rw [Lp.homogLowPass_def]
        exact (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (Lp.norm_lowPassSymbol_le_one φ j₀))
      have hexp : (2 : ℝ) ^ (s * (j : ℝ)) ≤ (factor : ℝ) * (2 : ℝ) ^ (s₀ * (j : ℝ)) := by
        change (2 : ℝ) ^ (s * (j : ℝ)) ≤ (2 : ℝ) ^ ((s - s₀) * (K : ℝ)) *
          (2 : ℝ) ^ ((s - s₀) * (j₀ : ℝ)) * (2 : ℝ) ^ (s₀ * (j : ℝ))
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        have hj' : (j : ℝ) ≤ (j₀ : ℝ) + (K : ℝ) := by exact_mod_cast hj
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      exact (mul_le_mul hexp hnorm (norm_nonneg _) (by positivity)).trans_eq (mul_assoc ..)
  exact ⟨hreal, hmem', hle'⟩

/-- **Distributional high-pass Bernstein inequality on `𝓢'(E, F)`**: for `s₀ ≤ s` and `1 ≤ r`,
`I - \dot S_{j₀}` maps `\dot B^s_{2,r}` into `\dot B^{s₀}_{2,r}` with norm `≤ C 2^{(s₀ - s) j₀}` and
preserves `IsHomRealized φ`. -/
theorem exists_homBesovSeminorm_sub_homLowFreqCutoff_le (φ : ContDiffBump (0 : E)) {s₀ s : ℝ}
    (hs : s₀ ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j₀ : ℤ) (r : ℝ≥0∞) [Fact (1 ≤ r)] {u : 𝓢'(E, F)},
      u.MemHomBesov φ s 2 r →
      (IsHomRealized φ u → IsHomRealized φ (u - homLowFreqCutoff F φ j₀ u)) ∧
      (u - homLowFreqCutoff F φ j₀ u).MemHomBesov φ s₀ 2 r ∧
      homBesovSeminorm φ s₀ 2 r (u - homLowFreqCutoff F φ j₀ u) ≤
        C * (2 : ℝ) ^ ((s₀ - s) * (j₀ : ℝ)) * homBesovSeminorm φ s 2 r u := by
  obtain ⟨K, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  have hK : φ.rOut ≤ 2 ^ K * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hn).le
  obtain ⟨_, _, hlow_real⟩ := exists_homBesovSeminorm_homLowFreqCutoff_le (F := F) φ (le_refl s)
  refine ⟨(2 : ℝ) ^ ((s - s₀) * (K : ℝ)), by positivity, fun j₀ r _ {u} hu ↦ ?_⟩
  have hreal : IsHomRealized φ u → IsHomRealized φ (u - homLowFreqCutoff F φ j₀ u) :=
    fun hru ↦ hru.sub ((hlow_real j₀ r hu).1 hru)
  have htg₀ : (fun ξ : E ↦ (φ (((2 : ℝ) ^ j₀)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero j₀ two_ne_zero))).comp_left
      Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  set g : ℤ → Lp F 2 (volume : Measure E) := fun j ↦
    if j < j₀ - (K : ℤ) then 0 else Lp.homogHighPass F φ j₀ (f j)
  have hg (j : ℤ) : homLittlewoodPaleyBlock F φ j (u - homLowFreqCutoff F φ j₀ u) = g j := by
    dsimp only [g]; split_ifs with hj
    · rw [map_sub, Lp.toTemperedDistribution_zero, sub_eq_zero]; symm
      rw [homLittlewoodPaleyBlock_apply φ j (homLowFreqCutoff F φ j₀ u),
        homLittlewoodPaleyBlock_apply φ j u, homLowFreqCutoff_apply,
        fourierMultiplierCLM_fourierMultiplierCLM_apply htg₀
          (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
      congr 2; funext ξ; simp only [Pi.mul_apply]
      rcases le_or_gt (2 ^ j * φ.rOut) ‖ξ‖ with hξ | hξ
      · rw [φ.littlewoodPaley_eq_zero_of_le_norm hξ, Complex.ofReal_zero, mul_zero]
      · have hball : ‖((2 : ℝ) ^ j₀)⁻¹ • ξ‖ ≤ φ.rIn := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (zpow_nonneg zero_le_two _),
            inv_mul_le_iff₀ (zpow_pos two_pos j₀)]
          exact hξ.le.trans ((mul_le_mul_of_nonneg_left hK (zpow_nonneg zero_le_two _)).trans <| by
            rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
            exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega))
              φ.rIn_pos.le)
        rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hball), Complex.ofReal_one, one_mul]
    · rw [map_sub, homLowFreqCutoff_apply, homLittlewoodPaleyBlock_fourierMultiplierCLM_comm φ htg₀,
        ← homLowFreqCutoff_apply, hf j, Lp.toTemperedDistribution_homogHighPass]
  set factor : ℝ≥0 := ⟨(2 : ℝ) ^ ((s - s₀) * (K : ℝ)) * (2 : ℝ) ^ ((s₀ - s) * (j₀ : ℝ)),
    by positivity⟩
  obtain ⟨hmem', hle'⟩ := memHomBesov_and_seminorm_le_of_pointwise φ r hf hg hmem factor fun j ↦ by
    dsimp only [g]; split_ifs with hj
    · rw [norm_zero, mul_zero]; positivity
    · rw [not_lt] at hj
      have hnorm : ‖Lp.homogHighPass F φ j₀ (f j)‖ ≤ ‖f j‖ := by
        rw [Lp.homogHighPass_eq_fourierMultiplierCLM]
        exact (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (Lp.norm_highPassSymbol_le_one φ j₀))
      have hexp : (2 : ℝ) ^ (s₀ * (j : ℝ)) ≤ (factor : ℝ) * (2 : ℝ) ^ (s * (j : ℝ)) := by
        change (2 : ℝ) ^ (s₀ * (j : ℝ)) ≤ (2 : ℝ) ^ ((s - s₀) * (K : ℝ)) *
          (2 : ℝ) ^ ((s₀ - s) * (j₀ : ℝ)) * (2 : ℝ) ^ (s * (j : ℝ))
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        have hj' : (j₀ : ℝ) - (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      exact (mul_le_mul hexp hnorm (norm_nonneg _) (by positivity)).trans_eq (mul_assoc ..)
  exact ⟨hreal, hmem', hle'⟩

/-- **Non-`L²` witness in `\mathcal{S}'_h ∩ \dot B^s_{2,∞} ∩ \dot H^N`**: for `0 < s < dim E / 2`
and `s < N` on nontrivial `E` and `F`, there exists a nonzero `u : 𝓢'(E, F)` realized at infinity
with `u ∈ \dot B^s_{2,∞} ∩ \dot H^N` that is not the distribution of any `g ∈ L²(E, F)`. -/
theorem exists_isHomRealized_memHomBesov_memHomSobolev_not_mem_L2 [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) {s N : ℝ} (hs0 : 0 < s)
    (hsn : s < (Module.finrank ℝ E : ℝ) / 2) (hsN : s < N) :
    ∃ u : 𝓢'(E, F), u ≠ 0 ∧ IsHomRealized φ u ∧ u.MemHomBesov φ s 2 ∞ ∧ u.MemHomSobolev φ N ∧
      ¬ ∃ g : Lp F 2 (volume : Measure E), (g : 𝓢'(E, F)) = u := by
  obtain ⟨c, hc, u₀, hu_norm, _, hu_lb⟩ := Lp.exists_scaled_packet_homogBlock_bounds' (F := F) φ
  obtain ⟨L, _, hL⟩ := Lp.exists_littlewoodPaley_mul_eq_zero φ
  obtain ⟨C_top, hC_top, hB_top⟩ :=
    exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ (p := 2) (r := ∞) le_top
  set jseq : ℕ → ℤ := fun k ↦ -(2 * (L : ℤ)) * ((k + 1 : ℕ) : ℤ)
  set v : ℕ → Lp F 2 (volume : Measure E) := fun k ↦
    (((2 : ℝ) ^ (-s * (jseq k : ℝ)) : ℝ) : ℂ) • u₀ (jseq k)
  set w : ℕ → Lp F 2 (volume : Measure E) := fun k ↦ Lp.homogBlock F φ (jseq k) (v k)
  have hw_norm (k : ℕ) : ‖w k‖ ≤ (2 : ℝ) ^ (-s * (jseq k : ℝ)) := by
    dsimp only [w, v]; rw [map_smul, norm_smul, Complex.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      ((Lp.norm_homogBlock_apply_le φ _ _).trans_eq (hu_norm _))
  have hw_block_zero {j : ℤ} {k : ℕ} (hjk : (L : ℤ) ≤ |j - jseq k|) :
      Lp.homogBlock F φ j (w k) = 0 := by
    dsimp only [w, v]; rw [map_smul, map_smul, Lp.homogBlock_def, Lp.homogBlock_def,
      ← ContinuousLinearMap.comp_apply, Lp.fourierMultiplierCLM_comp_eq_zero_of_ae_mul_eq_zero]
    · simp
    · filter_upwards [Lp.littlewoodPaleySymbol_coeFn φ j,
        Lp.littlewoodPaleySymbol_coeFn φ (jseq k)] with ξ h1 h2
      rw [h1, h2, ← Complex.ofReal_mul, hL j (jseq k) hjk ξ, Complex.ofReal_zero]
  have hw_dist (k : ℕ) : homLittlewoodPaleyBlock F φ (jseq k) (v k : 𝓢'(E, F)) = (w k : 𝓢'(E, F)) :=
    (Lp.toTemperedDistribution_homogBlock φ (jseq k) (v k)).symm
  choose h hh hhn using fun k : ℕ ↦ hB_top (jseq k) _ _ (hw_dist k)
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 - s
  have hqα : (2 : ℝ) ^ (-2 * (L : ℝ) * α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two <| by
    have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
    have : 0 < α := sub_pos.2 hsn; nlinarith
  have hh_norm (k : ℕ) : ‖h k‖ ≤ C_top * ((2 : ℝ) ^ (-2 * (L : ℝ) * α)) ^ (k + 1) := by
    have h1 := (hhn k).trans
      (mul_le_mul_of_nonneg_left (hw_norm k) (mul_nonneg hC_top (by positivity)))
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_top, inv_zero, sub_zero, ← div_eq_mul_inv] at h1
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 2; dsimp only [jseq, α]; push_cast; ring
  have hsum_h : Summable h := Summable.of_norm <| (((summable_geometric_of_lt_one (by positivity)
    hqα).comp_injective Nat.succ_injective).mul_left C_top).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hh_norm
  set u : 𝓢'(E, F) := ((∑' k : ℕ, h k : Lp F ∞ volume) : 𝓢'(E, F))
  set S : ℕ → Lp F 2 (volume : Measure E) := fun M ↦ ∑ k ∈ Finset.range M, w k
  have htend (ψ : 𝓢(E, ℂ)) : Tendsto (fun M ↦ (S M : 𝓢'(E, F)) ψ) atTop (𝓝 (u ψ)) := by
    have hS_dist (M : ℕ) : (S M : 𝓢'(E, F)) =
        ((∑ k ∈ Finset.range M, h k : Lp F ∞ volume) : 𝓢'(E, F)) := by
      rw [Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (hw_dist k).symm.trans (hh k)
    simp_rw [hS_dist]
    exact (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
      (((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp
        hsum_h.hasSum.tendsto_sum_nat)) ψ
  have huniq {j : ℤ} {k₁ k₂ : ℕ} (h1 : |j - jseq k₁| < L) (h2 : |j - jseq k₂| < L) : k₁ = k₂ := by
    have hdiff : |(jseq k₁ - jseq k₂ : ℤ)| < 2 * (L : ℤ) := by
      rw [show jseq k₁ - jseq k₂ = (j - jseq k₂) - (j - jseq k₁) by ring]
      exact (abs_sub _ _).trans_lt (by omega)
    rw [show jseq k₁ - jseq k₂ = (2 * (L : ℤ)) * ((k₂ : ℤ) - (k₁ : ℤ)) by
      dsimp only [jseq]; push_cast; ring, abs_mul, abs_of_nonneg (by positivity)] at hdiff
    by_contra hne
    have : (1 : ℤ) ≤ |(k₂ : ℤ) - (k₁ : ℤ)| := Int.one_le_abs (by omega); nlinarith
  have hS_top {σ : ℝ} (hσ : s ≤ σ) (M : ℕ) : Lp.MemHomogBesov φ σ ∞ (S M) ∧
      Lp.homogBesovNorm φ σ ∞ (S M) ≤ (2 : ℝ) ^ (s * (L : ℝ)) := by
    have htot : Lp.homogBesovENorm φ σ ∞ (S M) ≤ ENNReal.ofReal ((2 : ℝ) ^ (s * (L : ℝ))) := by
      rw [Lp.homogBesovENorm_top_eq_iSup]; refine iSup_le fun j ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (Lp.homogBesovSeq_nonneg ..), Lp.homogBesovSeq_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hex : ∃ k ∈ Finset.range M, |j - jseq k| < (L : ℤ)
      · obtain ⟨k₀, hk₀, hjk₀⟩ := hex
        rw [show Lp.homogBlock F φ j (S M) = Lp.homogBlock F φ j (w k₀) by
          rw [map_sum]; exact Finset.sum_eq_single k₀
            (fun k _ hne ↦ hw_block_zero (not_lt.1 fun hlt ↦ hne (huniq hlt hjk₀)))
            (fun hnot ↦ (hnot hk₀).elim)]
        have hj_neg : (j : ℝ) ≤ 0 := by
          have h1 : j - jseq k₀ < L := (abs_lt.1 hjk₀).2
          have h2 : jseq k₀ ≤ -(2 * (L : ℤ)) := by
            dsimp only [jseq]; simpa using mul_le_mul_of_nonpos_left
              (show (1 : ℤ) ≤ ((k₀ + 1 : ℕ) : ℤ) by omega) (by omega : -(2 * (L : ℤ)) ≤ 0)
          exact_mod_cast (by omega : j ≤ 0)
        calc (2 : ℝ) ^ (σ * (j : ℝ)) * ‖Lp.homogBlock F φ j (w k₀)‖
            ≤ (2 : ℝ) ^ (s * (j : ℝ)) * ‖Lp.homogBlock F φ j (w k₀)‖ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (norm_nonneg _)
          _ ≤ (2 : ℝ) ^ (s * (j : ℝ)) * (2 : ℝ) ^ (-s * (jseq k₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left ((Lp.norm_homogBlock_apply_le φ _ _).trans (hw_norm k₀))
                (by positivity)
          _ = (2 : ℝ) ^ (s * ((j - jseq k₀ : ℤ) : ℝ)) := by
              rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
          _ ≤ (2 : ℝ) ^ (s * (L : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two <| by
              have : ((j - jseq k₀ : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_lt.1 hjk₀).2.le
              nlinarith
      · push Not at hex
        rw [show Lp.homogBlock F φ j (S M) = 0 by
          rw [map_sum]; exact Finset.sum_eq_zero fun k hk ↦ hw_block_zero (hex k hk),
          norm_zero, mul_zero]; positivity
    exact ⟨(Lp.memHomogBesov_iff ..).2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot),
      by rw [Lp.homogBesovNorm_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot⟩
  set θ : ℝ := 1 / (N + 1 - s)
  have hθ0 : 0 < θ := div_pos one_pos (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨C_int, hC_int, hint⟩ := Lp.exists_homogBesovNorm_le_rpow_mul_rpow (F := F) φ
    (s₁ := s) (s₂ := N + 1) (θ := θ) (by linarith) hθ0 hθ1
  rw [show θ * s + (1 - θ) * (N + 1) = N by
    dsimp only [θ]; field_simp [(by linarith : N + 1 - s ≠ 0)]; ring] at hint
  set B : ℝ := (2 : ℝ) ^ (s * (L : ℝ))
  have hS_sob (M : ℕ) : Lp.MemHomogBesov φ N 2 (S M) ∧
      Lp.homogBesovNorm φ N 2 (S M) ≤ C_int * B ^ θ * B ^ (1 - θ) := by
    obtain ⟨hmem, hle⟩ := hint (r := 2) one_le_two (hS_top (le_refl s) M).1
      (hS_top (σ := N + 1) (by linarith) M).1
    exact ⟨hmem, hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Lp.homogBesovNorm_nonneg ..) (hS_top (le_refl s) M).2 hθ0.le) hC_int.le)
      (Real.rpow_le_rpow (Lp.homogBesovNorm_nonneg ..) (hS_top (σ := N + 1) (by linarith) M).2
        (sub_nonneg.2 hθ1.le)) (Real.rpow_nonneg (Lp.homogBesovNorm_nonneg ..) _) (by positivity))⟩
  have hu_besov : u.MemHomBesov φ s 2 ∞ :=
    (memHomBesov_and_seminorm_le_of_tendsto φ htend (fun M ↦
      (Lp.memHomogBesov_iff_memHomBesov φ s ENNReal.top_ne_zero _).1 (hS_top (le_refl s) M).1)
      (M := B) (by positivity) fun M ↦ by
        rw [← Lp.homogBesovNorm_eq_homBesovSeminorm]; exact (hS_top (le_refl s) M).2).1
  have hu_sob : u.MemHomSobolev φ N :=
    (memHomSobolev_and_seminorm_le_of_tendsto φ htend (fun M ↦ (memHomSobolev_def φ N _).2
      ((Lp.memHomogBesov_iff_memHomBesov φ N two_ne_zero _).1 (hS_sob M).1))
      (M := C_int * B ^ θ * B ^ (1 - θ)) (by positivity) fun M ↦ by
        rw [homSobolevSeminorm_def, ← Lp.homogBesovNorm_eq_homBesovSeminorm]; exact (hS_sob M).2).1
  have hu_real : IsHomRealized φ u :=
    isHomRealized_of_tendsto_of_homBesovSeminorm_le φ (p := 2) (q := ∞)
      (by simpa [div_eq_mul_inv] using hsn) htend
      (fun M ↦ IsHomRealized.of_lp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (S M))
      (fun M ↦ (Lp.memHomogBesov_iff_memHomBesov φ s ENNReal.top_ne_zero _).1
        (hS_top (le_refl s) M).1) (M := B) (by positivity) fun M ↦ by
        rw [← Lp.homogBesovNorm_eq_homBesovSeminorm]; exact (hS_top (le_refl s) M).2
  have hblk_u (j : ℤ) {k : ℕ} (hjk : |j - jseq k| < L) :
      homLittlewoodPaleyBlock F φ j u = (Lp.homogBlock F φ j (w k) : 𝓢'(E, F)) := by
    ext ψ
    have hlhs : Tendsto (fun M ↦ homLittlewoodPaleyBlock F φ j (S M : 𝓢'(E, F)) ψ) atTop
        (𝓝 (homLittlewoodPaleyBlock F φ j u ψ)) := by
      simp_rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply_apply]; exact htend _
    have hev : (fun _ : ℕ ↦ (Lp.homogBlock F φ j (w k) : 𝓢'(E, F)) ψ) =ᶠ[atTop]
        fun M ↦ homLittlewoodPaleyBlock F φ j (S M : 𝓢'(E, F)) ψ :=
      eventually_atTop.2 ⟨k + 1, fun M hM ↦ by
        dsimp only; symm
        rw [← Lp.toTemperedDistribution_homogBlock, map_sum, Finset.sum_eq_single k
          (fun m _ hmk ↦ hw_block_zero (not_lt.1 fun hlt ↦ hmk (huniq hlt hjk)))
          (fun hnot ↦ (hnot (Finset.mem_range.2 hM)).elim)]⟩
    exact tendsto_nhds_unique hlhs (tendsto_const_nhds.congr' hev)
  have hlb (k : ℕ) : c * ((2 : ℝ) ^ (2 * s * (L : ℝ))) ^ (k + 1) ≤ ‖w k‖ := by
    dsimp only [w, v]; rw [map_smul, norm_smul, Complex.norm_of_nonneg (by positivity),
      show (2 : ℝ) ^ (-s * (jseq k : ℝ)) = ((2 : ℝ) ^ (2 * s * (L : ℝ))) ^ (k + 1) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1
        dsimp only [jseq]; push_cast; ring, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hu_lb (jseq k)) (by positivity)
  have hw_repro (k : ℕ) : w k = ∑ j ∈ Finset.Ioo (jseq k - L) (jseq k + L),
      Lp.homogBlock F φ j (w k) := by
    simpa [w, ContinuousLinearMap.comp_apply, sum_apply] using
      (congrArg (fun T ↦ T (v k)) (Lp.sum_homogBlock_comp_eq_self (F := F) φ hL (jseq k))).symm
  refine ⟨u, fun hu0 ↦ ?_, hu_real, hu_besov, hu_sob, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hw0 : w 0 = 0 := by
      rw [hw_repro 0]; refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_Ioo] at hj
      exact LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          ← hblk_u j (abs_lt.2 ⟨by omega, by omega⟩), hu0, map_zero, map_zero]
    have hle0 := hlb 0; rw [hw0, norm_zero] at hle0
    linarith [show 0 < c * ((2 : ℝ) ^ (2 * s * (L : ℝ))) ^ (0 + 1) by positivity]
  · have hg_le (k : ℕ) : c * ((2 : ℝ) ^ (2 * s * (L : ℝ))) ^ (k + 1) ≤ (2 * (L : ℝ)) * ‖g‖ := by
      have hgk : w k = ∑ j ∈ Finset.Ioo (jseq k - L) (jseq k + L), Lp.homogBlock F φ j g := by
        rw [hw_repro k]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Ioo] at hj
        exact LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
          simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
            Lp.toTemperedDistribution_homogBlock, hg] using
            (hblk_u j (abs_lt.2 ⟨by omega, by omega⟩)).symm
      refine (hlb k).trans <| hgk ▸ (norm_sum_le ..).trans ((Finset.sum_le_sum fun j _ ↦
        Lp.norm_homogBlock_apply_le φ j g).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]; gcongr; rw [Int.card_Ioo]
      exact_mod_cast (by omega : ((jseq k + (L : ℤ) - (jseq k - L) - 1).toNat : ℤ) ≤ 2 * L)
    have hgt1 : 1 < (2 : ℝ) ^ (2 * s * (L : ℝ)) := Real.one_lt_rpow one_lt_two
      (by have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega); positivity)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((2 * (L : ℝ)) * ‖g‖ / c) hgt1
    have hle1 : ((2 : ℝ) ^ (2 * s * (L : ℝ))) ^ k ≤ ((2 : ℝ) ^ (2 * s * (L : ℝ))) ^ (k + 1) :=
      pow_le_pow_right₀ hgt1.le (Nat.le_succ k)
    linarith [(div_lt_iff₀ hc).1 hk, mul_le_mul_of_nonneg_left hle1 hc.le, hg_le k]

/-- **Specialization to `s = 1/2` in dimension `≥ 2`**: for `2 ≤ dim E` and `1/2 < N` on
nontrivial `F`, there exists a nonzero `u ∈ \mathcal{S}'_h ∩ \dot B^{1/2}_{2,∞} ∩ \dot H^N` not in
`L²(E, F)`. -/
theorem exists_isHomRealized_memHomBesov_half_memHomSobolev_not_mem_L2 [Nontrivial F]
    (φ : ContDiffBump (0 : E)) (hdim : 2 ≤ Module.finrank ℝ E) {N : ℝ} (hN : 1 / 2 < N) :
    ∃ u : 𝓢'(E, F), u ≠ 0 ∧ IsHomRealized φ u ∧ u.MemHomBesov φ (1 / 2) 2 ∞ ∧
      u.MemHomSobolev φ N ∧ ¬ ∃ g : Lp F 2 (volume : Measure E), (g : 𝓢'(E, F)) = u :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  exists_isHomRealized_memHomBesov_memHomSobolev_not_mem_L2 φ (by norm_num) (by linarith) hN
end HilbertDistributionalEstimates
end TemperedDistribution
