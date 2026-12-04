module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import PaperLib.Analysis.FractionalSobolev.SpectralLaplacian
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Finite Hilbert Transform, Principal-Value Privalov Decomposition, and Tricomi Weighted Bounds

This module formalizes the finite Hilbert transform on bounded open intervals `(a, b) ⊆ ℝ` at the
`L²` operator level, the Cauchy principal-value integral `finiteHilbertPV` on Hölder-continuous
functions via the Privalov decomposition, endpoint-vanishing uniform bounds and continuous
extension to `[a, b]`, and the Tricomi weighted `L^q(-1, 1)` regularity (`1 < q < 4 / 3`) for the
singular integral of `(1 - τ²)^{1/2} χ(τ)` via Muckenhoupt $A_2$ power weights.

## Main declarations

* `MeasureTheory.extendByZeroInterval`, `MeasureTheory.finiteHilbertTransform`,
  `MeasureTheory.finiteHilbertTransformReal`: zero-extension from `(a, b)` to `ℝ`, the complex
  finite Hilbert transform on `L²((a, b); ℂ)` with operator norm at most `1`, and its real
  restriction on `L²((a, b); ℝ)`.
* `MeasureTheory.finiteHilbertPV`, `MeasureTheory.finiteHilbertPV_eq_of_holderOnWith`,
  `MeasureTheory.norm_finiteHilbertPV_le_of_holderOnWith`,
  `MeasureTheory.continuousOn_finiteHilbertPV_of_holderOnWith`: Cauchy principal-value integral,
  Privalov decomposition, uniform boundedness, and continuous extension to `[a, b]` when
  `f a = f b = 0`.
* `MeasureTheory.tricomiInputMemLp`, `MeasureTheory.memLp_tricomiWeightedHilbert_of_memLp_two`,
  `MeasureTheory.tricomiWeightedHilbertLp`: weighted `L^q(-1, 1)` membership (`1 < q < 4 / 3`) of
  `s ↦ (1 - s²)^{-1/2} Re(H((1 - τ²)^{1/2} χ)(s))` for `χ ∈ L²(-1, 1)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal FourierTransform Topology

namespace MeasureTheory

/-! ### 1. Finite Hilbert Transform on $L^2((a, b); \mathbb{C})$ and $L^2((a, b); \mathbb{R})$ -/

section FiniteHilbertOp

/-- Complex-linear isometric extension by zero from `L²((a, b); ℂ)` to `L²(ℝ; ℂ)`. -/
noncomputable def extendByZeroInterval (a b : ℝ) :
    Lp ℂ 2 (volume.restrict (Set.Ioo a b)) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ)
    Measure.restrict_univ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℝ) measurableSet_Ioo.nullMeasurableSet
      (Set.subset_univ _)).toContinuousLinearMap

/-- Definitional unfolding of `MeasureTheory.extendByZeroInterval`. -/
theorem extendByZeroInterval_def (a b : ℝ) :
    extendByZeroInterval a b =
      (TauCeti.castLpₗᵢ (𝕜 := ℂ)
        Measure.restrict_univ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℝ) measurableSet_Ioo.nullMeasurableSet
          (Set.subset_univ _)).toContinuousLinearMap :=
  rfl

/-- Almost-everywhere representative of `extendByZeroInterval a b f` on `ℝ`. -/
theorem coeFn_extendByZeroInterval (a b : ℝ) (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    (extendByZeroInterval a b f : ℝ → ℂ) =ᵐ[volume] (Set.Ioo a b).indicator f := by
  have h1 := TauCeti.coeFn_extendByZeroLpₗᵢ (𝕜 := ℂ) (μ := (volume : Measure ℝ)) (p := 2)
    measurableSet_Ioo.nullMeasurableSet (Set.subset_univ _) f
  have h2 : (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℝ) measurableSet_Ioo.nullMeasurableSet
      (Set.subset_univ _) f : ℝ → ℂ) =ᵐ[volume] (Set.Ioo a b).indicator f := by
    convert h1; exact Measure.restrict_univ.symm
  filter_upwards [h2] with x hx
  exact (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ _ x).trans hx

/-- `extendByZeroInterval a b` preserves the `L²` norm. -/
theorem norm_extendByZeroInterval_apply (a b : ℝ) (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    ‖extendByZeroInterval a b f‖ = ‖f‖ := by
  change ‖(TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ)
    (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℝ) measurableSet_Ioo.nullMeasurableSet
      (Set.subset_univ _) f)‖ = ‖f‖
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

/-- The operator norm of `extendByZeroInterval a b` is at most `1`. -/
theorem norm_extendByZeroInterval_le (a b : ℝ) : ‖extendByZeroInterval a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [norm_extendByZeroInterval_apply, one_mul]

/-- The **finite Hilbert transform** on `L²((a, b); ℂ)`, obtained by extending by zero to `ℝ`,
applying `MeasureTheory.hilbertTransform`, and restricting back to `(a, b)`. -/
noncomputable def finiteHilbertTransform (a b : ℝ) :
    Lp ℂ 2 (volume.restrict (Set.Ioo a b)) →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
  LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioo a b) ∘L
    hilbertTransform ∘L extendByZeroInterval a b

/-- Definitional unfolding of `MeasureTheory.finiteHilbertTransform`. -/
theorem finiteHilbertTransform_def (a b : ℝ) :
    finiteHilbertTransform a b =
      LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioo a b) ∘L
        hilbertTransform ∘L extendByZeroInterval a b :=
  rfl

/-- Pointwise operator application of `MeasureTheory.finiteHilbertTransform`. -/
@[simp]
theorem finiteHilbertTransform_apply (a b : ℝ) (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    finiteHilbertTransform a b f =
      LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioo a b)
        (hilbertTransform (extendByZeroInterval a b f)) :=
  rfl

/-- The finite Hilbert transform is a contraction on `L²((a, b); ℂ)`: its operator norm is at
most `1`. -/
theorem norm_finiteHilbertTransform_le (a b : ℝ) : ‖finiteHilbertTransform a b‖ ≤ 1 := by
  have hH : ‖hilbertTransform‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [norm_hilbertTransform_apply, one_mul]
  have hR : ‖LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioo a b)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
      calc eLpNorm (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioo a b) g) 2
              (volume.restrict (Set.Ioo a b))
          = eLpNorm (g : ℝ → ℂ) 2 (volume.restrict (Set.Ioo a b)) :=
            eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ (μ := (volume : Measure ℝ)) (p := 2)
              (Set.Ioo a b) g)
        _ ≤ eLpNorm (g : ℝ → ℂ) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
  calc ‖finiteHilbertTransform a b‖
      ≤ ‖LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioo a b)‖ *
          ‖hilbertTransform ∘L extendByZeroInterval a b‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖hilbertTransform‖ * ‖extendByZeroInterval a b‖) :=
        mul_le_mul hR (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hH (norm_extendByZeroInterval_le a b) (norm_nonneg _) zero_le_one) zero_le_one
    _ = 1 := by norm_num

/-- Almost-everywhere restriction identity for `finiteHilbertTransform a b f` on `(a, b)`. -/
theorem finiteHilbertTransform_apply_ae (a b : ℝ) (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    (finiteHilbertTransform a b f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      hilbertTransform (extendByZeroInterval a b f) :=
  LpToLpRestrictCLM_coeFn ℝ (μ := (volume : Measure ℝ)) (p := 2) (Set.Ioo a b)
    (hilbertTransform (extendByZeroInterval a b f))

/-- Off-support singular integral representation of `hilbertTransform (extendByZeroInterval a b f)`
outside `[a, b]`. -/
theorem ae_hilbertTransform_extendByZeroInterval_eq_integral (a b : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    ∀ᵐ x : ℝ, x ∉ Set.Icc a b →
      hilbertTransform (extendByZeroInterval a b f) x =
        ∫ y in Set.Ioo a b, ((Real.pi * (x - y))⁻¹ : ℝ) • f y := by
  have hvan : ∀ᵐ x : ℝ, x ∉ Set.Icc a b → extendByZeroInterval a b f x = 0 := by
    filter_upwards [coeFn_extendByZeroInterval a b f] with x hx hmem
    rw [hx, indicator_of_notMem fun hIoo ↦ hmem (Set.Ioo_subset_Icc_self hIoo)]
  filter_upwards [ae_hilbertTransform_eq_integral (extendByZeroInterval a b f) isCompact_Icc hvan]
    with x hx hxs
  rw [hx hxs, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ((coeFn_extendByZeroInterval a b f).mono fun y hy ↦ ?_)
  dsimp only; rw [hy]
  by_cases hy0 : y ∈ Set.Ioo a b <;> simp [hy0]

/-- The Hilbert transform commutes with pointwise complex conjugation on `L²(ℝ; ℂ)`. -/
theorem star_hilbertTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    star (hilbertTransform f) = hilbertTransform (star f) := by
  set m : Lp ℂ ∞ (volume : Measure ℝ) := TauCeti.rieszSymbolLp (1 : ℝ)
  have h1 : hilbertTransform f = 𝓕⁻ (m • 𝓕 f) := by
    rw [hilbertTransform_def, TauCeti.rieszTransform_def, Lp.fourierMultiplierCLM_apply]
  have h2 : hilbertTransform (star f) = 𝓕⁻ (m • 𝓕 (star f)) := by
    rw [hilbertTransform_def, TauCeti.rieszTransform_def, Lp.fourierMultiplierCLM_apply]
  rw [h1, h2, TauCeti.star_fourierInv_lp_eq]
  have hstar_smul : star (m • 𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) = (-m) • 𝓕⁻ (star f) := by
    rw [← TauCeti.star_fourier_lp_eq, ← TauCeti.star_rieszSymbolLp (1 : ℝ)]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (m • 𝓕 f : Lp ℂ 2 (volume : Measure ℝ)),
      Lp.coeFn_lpSMul (r := 2) m (𝓕 f),
      Lp.coeFn_lpSMul (r := 2) (star m) (star (𝓕 f)),
      Lp.coeFn_star m, Lp.coeFn_star (𝓕 f)] with ξ hs1 hs2 hs3 hsm hsf
    rw [hs1, Pi.star_apply, hs2, hs3, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul,
      star_mul', hsm, hsf, Pi.star_apply, Pi.star_apply]
  rw [hstar_smul, TauCeti.fourierInv_lp_eq_fourier_dilate (m • 𝓕 (star f))]
  congr 1
  rw [TauCeti.fourierInv_lp_eq_dilate_fourier (star f)]
  refine Lp.ext ?_
  have hdil1 := Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ) (-1) (by norm_num) (𝓕 (star f))
  have hdil2 := Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ) (-1) (by norm_num)
    (m • 𝓕 (star f))
  have hneg_qmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hm_neg : ∀ᵐ ξ ∂(volume : Measure ℝ), (m : ℝ → ℂ) (-ξ) = TauCeti.rieszSymbol (1 : ℝ) (-ξ) :=
    hneg_qmp.ae (TauCeti.coeFn_rieszSymbolLp (1 : ℝ))
  have hsm2_neg := hneg_qmp.ae (Lp.coeFn_lpSMul (r := 2) m (𝓕 (star f)))
  filter_upwards [hdil1, hdil2,
    Lp.coeFn_lpSMul (r := 2) (-m)
      (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) (𝓕 (star f))),
    hsm2_neg, Lp.coeFn_neg m, TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hm_neg]
    with ξ hd1 hd2 hsm1 hsm2_neg hneg hmξ hmξ_neg
  have hinv : (-1 : ℝ) • ξ = -ξ := by norm_num
  have hodd : TauCeti.rieszSymbol (1 : ℝ) (-ξ) = -TauCeti.rieszSymbol (1 : ℝ) ξ := by
    simp only [TauCeti.rieszSymbol_apply, inner_neg_left, norm_neg, neg_div, Complex.ofReal_neg,
      mul_neg]
  rw [hsm1, Pi.smul_apply', smul_eq_mul, hneg, Pi.neg_apply, hd1, hinv, hmξ,
    hd2, hinv, hsm2_neg, Pi.smul_apply', smul_eq_mul, hmξ_neg, hodd]
  simp only [Complex.real_smul]; ring

/-- The finite Hilbert transform preserves real-valued `L²((a, b); ℂ)` functions almost
everywhere. -/
theorem ae_im_eq_zero_finiteHilbertTransform {a b : ℝ}
    {f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))}
    (hf : ∀ᵐ x ∂volume.restrict (Set.Ioo a b), (f x).im = 0) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a b), (finiteHilbertTransform a b f x).im = 0 := by
  have hstar_ext : star (extendByZeroInterval a b f) = extendByZeroInterval a b f := by
    refine Lp.ext ?_
    have h1 := coeFn_extendByZeroInterval a b f
    have h2 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b → (f x).im = 0 :=
      (ae_restrict_iff' measurableSet_Ioo).mp hf
    filter_upwards [Lp.coeFn_star (extendByZeroInterval a b f), h1, h2] with x hs hx hxim
    rw [hs, Pi.star_apply, hx]
    by_cases hmem : x ∈ Set.Ioo a b
    · rw [indicator_of_mem hmem, Complex.star_def, Complex.conj_eq_iff_im]
      exact hxim hmem
    · simp [indicator_of_notMem hmem]
  have hstar_fin : star (finiteHilbertTransform a b f) = finiteHilbertTransform a b f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (finiteHilbertTransform a b f),
      finiteHilbertTransform_apply_ae a b f,
      ae_restrict_of_ae (s := Set.Ioo a b)
        (Lp.coeFn_star (hilbertTransform (extendByZeroInterval a b f))),
      ae_restrict_of_ae (s := Set.Ioo a b)
        (Lp.ext_iff.mp (star_hilbertTransform (extendByZeroInterval a b f)))]
      with x hs1 hfa hs2 hst
    rw [hs1, Pi.star_apply, hfa, ← Pi.star_apply, ← hs2, hst, hstar_ext]
  filter_upwards [Lp.ext_iff.mp hstar_fin,
    Lp.coeFn_star (finiteHilbertTransform a b f)] with x h1 h2
  rw [h2, Pi.star_apply, Complex.star_def, Complex.conj_eq_iff_im] at h1
  exact h1

/-- The real-valued **finite Hilbert transform** on `L²((a, b); ℝ)`, obtained by embedding into
`L²((a, b); ℂ)`, applying `finiteHilbertTransform a b`, and taking the real part. -/
noncomputable def finiteHilbertTransformReal (a b : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Ioo a b)) →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo a b)) :=
  Complex.reCLM.compLpL 2 (volume.restrict (Set.Ioo a b)) ∘L
    (finiteHilbertTransform a b).restrictScalars ℝ ∘L
    Complex.ofRealCLM.compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Definitional unfolding of `MeasureTheory.finiteHilbertTransformReal`. -/
theorem finiteHilbertTransformReal_def (a b : ℝ) :
    finiteHilbertTransformReal a b =
      Complex.reCLM.compLpL 2 (volume.restrict (Set.Ioo a b)) ∘L
        (finiteHilbertTransform a b).restrictScalars ℝ ∘L
        Complex.ofRealCLM.compLpL 2 (volume.restrict (Set.Ioo a b)) :=
  rfl

/-- The real finite Hilbert transform is a contraction on `L²((a, b); ℝ)` with norm at most `1`. -/
theorem norm_finiteHilbertTransformReal_le (a b : ℝ) :
    ‖finiteHilbertTransformReal a b‖ ≤ 1 := by
  have hre : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  have hof : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have h1 : ‖Complex.reCLM.compLpL 2 (volume.restrict (Set.Ioo a b))‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le Complex.reCLM).trans hre
  have h2 : ‖(finiteHilbertTransform a b).restrictScalars ℝ‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.norm_restrictScalars] using norm_finiteHilbertTransform_le a b
  have h3 : ‖Complex.ofRealCLM.compLpL 2 (volume.restrict (Set.Ioo a b))‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le Complex.ofRealCLM).trans hof
  calc ‖finiteHilbertTransformReal a b‖
      ≤ ‖Complex.reCLM.compLpL 2 (volume.restrict (Set.Ioo a b))‖ *
          ‖(finiteHilbertTransform a b).restrictScalars ℝ ∘L
            Complex.ofRealCLM.compLpL 2 (volume.restrict (Set.Ioo a b))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖(finiteHilbertTransform a b).restrictScalars ℝ‖ *
          ‖Complex.ofRealCLM.compLpL 2 (volume.restrict (Set.Ioo a b))‖) :=
        mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one) zero_le_one
    _ = 1 := by norm_num

/-- Embedding `finiteHilbertTransformReal a b g` into `L²((a, b); ℂ)` coincides with
`finiteHilbertTransform a b (Complex.ofRealCLM.compLp g)`. -/
theorem ofReal_compLp_finiteHilbertTransformReal (a b : ℝ)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :
    Complex.ofRealCLM.compLp (finiteHilbertTransformReal a b g) =
      finiteHilbertTransform a b (Complex.ofRealCLM.compLp g) := by
  have him : ∀ᵐ x ∂volume.restrict (Set.Ioo a b),
      (finiteHilbertTransform a b (Complex.ofRealCLM.compLp g) x).im = 0 :=
    ae_im_eq_zero_finiteHilbertTransform <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with x hx
      simp [hx]
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (finiteHilbertTransformReal a b g),
    Complex.reCLM.coeFn_compLp
      (finiteHilbertTransform a b (Complex.ofRealCLM.compLp g)), him] with x h1 h2 h3
  rw [h1, Complex.ofRealCLM_apply, finiteHilbertTransformReal_def]
  change ((Complex.reCLM.compLp
    (finiteHilbertTransform a b (Complex.ofRealCLM.compLp g)) : ℝ → ℝ) x : ℂ) = _
  rw [h2, Complex.reCLM_apply]
  exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h3)

end FiniteHilbertOp

/-! ### 2. Cauchy Principal-Value Integral, Privalov Decomposition, and Endpoint Continuity -/

section FiniteHilbertPV

/-- The **Cauchy principal-value integral** of `f : ℝ → ℂ` over `(a, b)` at `t ∈ ℝ`, defined as
`lim_{δ → 0⁺} π⁻¹ ∫_{τ ∈ (a, b), |τ - t| ≥ δ} f(τ) / (τ - t) dτ`. -/
noncomputable def finiteHilbertPV (a b : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun δ ↦
    (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, f τ / ((τ - t : ℝ) : ℂ)

/-- Definitional unfolding of `MeasureTheory.finiteHilbertPV`. -/
theorem finiteHilbertPV_def (a b : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    finiteHilbertPV a b f t =
      limUnder (𝓝[>] (0 : ℝ)) fun δ ↦
        (Real.pi : ℂ)⁻¹ *
          ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, f τ / ((τ - t : ℝ) : ℂ) :=
  rfl

private lemma integrableOn_div_sub_of_pos {a b t δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioo a b) volume) :
    IntegrableOn (fun τ ↦ f τ / ((τ - t : ℝ) : ℂ))
      {τ ∈ Set.Ioo a b | δ ≤ |τ - t|} volume := by
  let S : Set ℝ := {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}
  have hS : MeasurableSet S := measurableSet_Ioo.inter
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet
  have hbdd : ∀ᵐ τ ∂volume.restrict S, ‖((τ - t : ℝ) : ℂ)⁻¹‖ ≤ δ⁻¹ :=
    ae_restrict_of_forall_mem hS fun τ hτ ↦ by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact inv_anti₀ hδ (mem_sep_iff.mp hτ).2
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ ((τ - t : ℝ) : ℂ)⁻¹) (volume.restrict S) := by
    fun_prop
  have hmul : Integrable (fun τ ↦ ((τ - t : ℝ) : ℂ)⁻¹ * f τ) (volume.restrict S) :=
    (hf.mono_set fun _ h ↦ (mem_sep_iff.mp h).1).bdd_mul hmeas hbdd
  simpa only [IntegrableOn, div_eq_inv_mul] using hmul

/-- Additivity of `MeasureTheory.finiteHilbertPV` when `f, g` are integrable on `(a, b)` and both
principal-value limits exist. -/
theorem finiteHilbertPV_add {a b t : ℝ} {f g : ℝ → ℂ} {L₁ L₂ : ℂ}
    (hf_int : IntegrableOn f (Set.Ioo a b) volume)
    (hg_int : IntegrableOn g (Set.Ioo a b) volume)
    (hf : Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, f τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 L₁))
    (hg : Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, g τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 L₂)) :
    finiteHilbertPV a b (f + g) t = finiteHilbertPV a b f t + finiteHilbertPV a b g t := by
  have hsum : Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, (f + g) τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (L₁ + L₂)) := by
    refine (hf.add hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have heq : (fun τ ↦ (f + g) τ / ((τ - t : ℝ) : ℂ)) =
        fun τ ↦ f τ / ((τ - t : ℝ) : ℂ) + g τ / ((τ - t : ℝ) : ℂ) := by ext τ; simp [add_div]
    rw [heq, integral_add (integrableOn_div_sub_of_pos hδ hf_int)
      (integrableOn_div_sub_of_pos hδ hg_int), mul_add]
  rw [finiteHilbertPV_def, finiteHilbertPV_def, finiteHilbertPV_def,
    hsum.limUnder_eq, hf.limUnder_eq, hg.limUnder_eq]

/-- Subtraction law for `MeasureTheory.finiteHilbertPV` when `f, g` are integrable on `(a, b)`
and both principal-value limits exist. -/
theorem finiteHilbertPV_sub {a b t : ℝ} {f g : ℝ → ℂ} {L₁ L₂ : ℂ}
    (hf_int : IntegrableOn f (Set.Ioo a b) volume)
    (hg_int : IntegrableOn g (Set.Ioo a b) volume)
    (hf : Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, f τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 L₁))
    (hg : Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, g τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 L₂)) :
    finiteHilbertPV a b (f - g) t = finiteHilbertPV a b f t - finiteHilbertPV a b g t := by
  have hdiff : Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, (f - g) τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (L₁ - L₂)) := by
    refine (hf.sub hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have heq : (fun τ ↦ (f - g) τ / ((τ - t : ℝ) : ℂ)) =
        fun τ ↦ f τ / ((τ - t : ℝ) : ℂ) - g τ / ((τ - t : ℝ) : ℂ) := by ext τ; simp [sub_div]
    rw [heq, integral_sub (integrableOn_div_sub_of_pos hδ hf_int)
      (integrableOn_div_sub_of_pos hδ hg_int), mul_sub]
  rw [finiteHilbertPV_def, finiteHilbertPV_def, finiteHilbertPV_def,
    hdiff.limUnder_eq, hf.limUnder_eq, hg.limUnder_eq]

/-- Complex scalar homogeneity of `MeasureTheory.finiteHilbertPV` when the principal-value limit
exists. -/
theorem finiteHilbertPV_smul {a b t : ℝ} (c : ℂ) {f : ℝ → ℂ} {L : ℂ}
    (hf : Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, f τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    finiteHilbertPV a b (c • f) t = c • finiteHilbertPV a b f t := by
  have hsm : Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, (c • f) τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (c • L)) := by
    refine (hf.const_smul c).congr fun δ ↦ ?_
    have heq : (fun τ ↦ (c • f) τ / ((τ - t : ℝ) : ℂ)) =
        fun τ ↦ c • (f τ / ((τ - t : ℝ) : ℂ)) := by ext τ; simp [smul_eq_mul, mul_div_assoc]
    rw [heq, integral_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  rw [finiteHilbertPV_def, finiteHilbertPV_def, hsm.limUnder_eq, hf.limUnder_eq]

private lemma holderOnWith_norm_sub_le {s : Set ℝ} {r C : ℝ≥0} {f : ℝ → ℂ}
    (hf : HolderOnWith C r f s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ (C : ℝ) * |x - y| ^ (r : ℝ) := by
  have h := hf x hx y hy
  rw [edist_dist, dist_eq_norm, edist_dist, Real.dist_eq, ENNReal.coe_nnreal_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) r.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private lemma integrableOn_abs_sub_rpow_Icc {a b t r : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc a b) :
    IntegrableOn (fun τ : ℝ ↦ |τ - t| ^ (r - 1)) (Set.Icc a b) volume := by
  rw [← Set.Icc_union_Icc_eq_Icc ht.1 ht.2]
  refine IntegrableOn.union ?_ ?_
  · rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · simp
    · have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1)) (Set.Ioo 0 (t - a)) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hat)).mpr (by linarith)
      have hpre : (Set.Ioo (0 : ℝ) (t - a)).preimage (fun τ ↦ t - τ) = Set.Ioo a t := by
        ext τ; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
      have h2 := ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
        (Homeomorph.subLeft t).measurableEmbedding).mpr h1
      rw [hpre] at h2
      refine h2.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
      dsimp only [Function.comp_apply]
      rw [abs_of_neg (sub_neg.mpr hτ.2), neg_sub]
  · rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · simp
    · have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1)) (Set.Ioo 0 (b - t)) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr htb)).mpr (by linarith)
      have hpre : (Set.Ioo (0 : ℝ) (b - t)).preimage (fun τ ↦ τ + (-t)) = Set.Ioo t b := by
        ext τ; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
      have h2 := ((measurePreserving_add_right volume (-t)).integrableOn_comp_preimage
        (Homeomorph.addRight (-t)).measurableEmbedding).mpr h1
      rw [hpre] at h2
      refine h2.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
      dsimp only [Function.comp_apply]
      rw [← sub_eq_add_neg, abs_of_pos (sub_pos.mpr hτ.1)]

private lemma integrableOn_holder_sub_div {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    IntegrableOn (fun τ ↦ (f τ - f t) / ((τ - t : ℝ) : ℂ)) (Set.Icc a b) volume := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hcont : ContinuousOn f (Set.Icc a b) := hf.continuousOn hr'
  have hmeas : AEStronglyMeasurable (fun τ ↦ (f τ - f t) / ((τ - t : ℝ) : ℂ))
      (volume.restrict (Set.Icc a b)) := by
    refine AEStronglyMeasurable.congr
      (((hcont.aestronglyMeasurable measurableSet_Icc).sub aestronglyMeasurable_const).mul
        (Complex.measurable_ofReal.comp
          (measurable_id.sub measurable_const)).inv.aestronglyMeasurable)
      (.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm)
  refine ((integrableOn_abs_sub_rpow_Icc hr' ht).const_mul (C : ℝ)).mono' hmeas ?_
  have hae : ∀ᵐ τ ∂volume.restrict (Set.Icc a b), τ ≠ t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with τ hτ hne
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have habs_pos : 0 < |τ - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  calc ‖f τ - f t‖ / |τ - t|
      ≤ ((C : ℝ) * |τ - t| ^ (r : ℝ)) / |τ - t| :=
        div_le_div_of_nonneg_right (holderOnWith_norm_sub_le hf hτ ht) habs_pos.le
    _ = (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add habs_pos,
          ← sub_eq_add_neg]

private lemma setIntegral_abs_sub_rpow_Icc {a b t r : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc a b) :
    ∫ τ in Set.Icc a b, |τ - t| ^ (r - 1) = (t - a) ^ r / r + (b - t) ^ r / r := by
  have h1 : ∫ τ in Set.Ioc a t, |τ - t| ^ (r - 1) = (t - a) ^ r / r := by
    rw [← intervalIntegral.integral_of_le ht.1]
    have heq : EqOn (fun τ : ℝ ↦ |τ - t| ^ (r - 1)) (fun τ : ℝ ↦ (t - τ) ^ (r - 1))
        (Set.uIcc a t) := by
      rw [Set.uIcc_of_le ht.1]
      intro τ hτ; dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub]
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (r - 1)) t, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
  have h2 : ∫ τ in Set.Ioc t b, |τ - t| ^ (r - 1) = (b - t) ^ r / r := by
    rw [← intervalIntegral.integral_of_le ht.2]
    have heq : EqOn (fun τ : ℝ ↦ |τ - t| ^ (r - 1)) (fun τ : ℝ ↦ (τ - t) ^ (r - 1))
        (Set.uIcc t b) := by
      rw [Set.uIcc_of_le ht.2]
      intro τ hτ; dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (r - 1)) t, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
  have hint := integrableOn_abs_sub_rpow_Icc hr ht
  rw [integral_Icc_eq_integral_Ioc, ← Set.Ioc_union_Ioc_eq_Ioc ht.1 ht.2,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hint.mono_set Set.Ioc_subset_Icc_self).mono_set (Set.Ioc_subset_Ioc_right ht.2))
      ((hint.mono_set Set.Ioc_subset_Icc_self).mono_set (Set.Ioc_subset_Ioc_left ht.1)),
    h1, h2]

private lemma setIntegral_sub_inv_Ioo {a b t δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < t - a) (hδ2 : δ < b - t) :
    ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, ((τ - t : ℝ) : ℂ)⁻¹ =
      ((Real.log ((b - t) / (t - a)) : ℝ) : ℂ) := by
  have hreal : ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, (τ - t)⁻¹ =
      Real.log ((b - t) / (t - a)) := by
    have hset : {τ ∈ Set.Ioo a b | δ ≤ |τ - t|} = Set.Ioo a (t - δ) ∪ Set.Ioo (t + δ) b ∪
        {t - δ, t + δ} := by
      ext τ
      simp only [mem_ofPred_eq, mem_Ioo, mem_union, mem_insert_iff, mem_singleton_iff, le_abs]
      constructor
      · rintro ⟨⟨ha, hb⟩, hle | hle⟩
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inr (Or.inr (by ring))
          · exact Or.inl (Or.inr ⟨by linarith, hb⟩)
        · rcases eq_or_lt_of_le hle with h | hlt
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inl (Or.inl ⟨ha, by linarith⟩)
      · rintro ((⟨ha, h1⟩ | ⟨h2, hb⟩) | rfl | rfl)
        · exact ⟨⟨ha, by linarith⟩, Or.inr (by linarith)⟩
        · exact ⟨⟨by linarith, hb⟩, Or.inl (by linarith)⟩
        · exact ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
        · exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
    have hae_set : ({τ ∈ Set.Ioo a b | δ ≤ |τ - t|} : Set ℝ) =ᵐ[volume]
        Set.Ioc a (t - δ) ∪ Set.Ioc (t + δ) b := by
      rw [hset]
      have hnull : ({t - δ, t + δ} : Set ℝ) =ᵐ[volume] (∅ : Set ℝ) :=
        ae_eq_empty.mpr (Set.Finite.measure_zero (by simp) volume)
      exact (EventuallyEqSet.union (EventuallyEqSet.union Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc) hnull).trans
        (EventuallyEqSet.of_eq (union_empty _))
    have hdisj : Disjoint (Set.Ioc a (t - δ)) (Set.Ioc (t + δ) b) :=
      Set.Ioc_disjoint_Ioc_of_le (by linarith)
    have hcont1 : ContinuousOn (fun τ : ℝ ↦ (τ - t)⁻¹) (Set.Icc a (t - δ)) :=
      ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun τ hτ ↦ by have := hτ.2; linarith
    have hcont2 : ContinuousOn (fun τ : ℝ ↦ (τ - t)⁻¹) (Set.Icc (t + δ) b) :=
      ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun τ hτ ↦ by have := hτ.1; linarith
    have hI1 : ∫ τ in Set.Ioc a (t - δ), (τ - t)⁻¹ = -Real.log ((t - a) / δ) := by
      rw [← intervalIntegral.integral_of_le (by linarith : a ≤ t - δ)]
      have hneg : (fun τ : ℝ ↦ (τ - t)⁻¹) = fun τ ↦ -((t - τ)⁻¹) := by
        ext τ; rw [← neg_sub t τ, inv_neg]
      rw [hneg, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) t, sub_sub_cancel,
        integral_inv_of_pos hδ0 (by linarith)]
    have hI2 : ∫ τ in Set.Ioc (t + δ) b, (τ - t)⁻¹ = Real.log ((b - t) / δ) := by
      rw [← intervalIntegral.integral_of_le (by linarith : t + δ ≤ b),
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) t, add_sub_cancel_left,
        integral_inv_of_pos hδ0 (by linarith)]
    rw [Measure.restrict_congr_set hae_set, setIntegral_union hdisj measurableSet_Ioc
      ((ContinuousOn.integrableOn_Icc hcont1).mono_set Set.Ioc_subset_Icc_self)
      ((ContinuousOn.integrableOn_Icc hcont2).mono_set Set.Ioc_subset_Icc_self),
      hI1, hI2, Real.log_div (by linarith) hδ0.ne', Real.log_div (by linarith) hδ0.ne',
      Real.log_div (by linarith) (by linarith)]
    ring
  have hint : IntegrableOn (fun τ : ℝ ↦ (τ - t)⁻¹) {τ ∈ Set.Ioo a b | δ ≤ |τ - t|} volume := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ (τ - t)⁻¹) (Set.Icc a b \ Metric.ball t δ) :=
      ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun τ hτ ↦ by
        have h := hτ.2; rw [Metric.mem_ball, Real.dist_eq, not_lt] at h
        exact abs_pos.mp (hδ0.trans_le h)
    refine (ContinuousOn.integrableOn_compact
      (isCompact_Icc.diff Metric.isOpen_ball) hcont).mono_set fun _ h ↦
      ⟨Set.Ioo_subset_Icc_self h.1, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, not_lt]; exact h.2
  have hinv : (fun τ : ℝ ↦ ((τ - t : ℝ) : ℂ)⁻¹) = fun τ ↦ Complex.ofRealCLM ((τ - t)⁻¹) := by
    ext τ; exact (Complex.ofReal_inv _).symm
  rw [hinv, Complex.ofRealCLM.integral_comp_comm hint, hreal]; rfl

private lemma tendsto_setIntegral_Ioo_sub_ge {a b t : ℝ} (hab : a < b) {g : ℝ → ℂ}
    (hg_int : IntegrableOn g (Set.Ioo a b) volume) :
    Tendsto (fun δ : ℝ ↦ ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, g τ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ τ in a..b, g τ)) := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hclosed : ∀ δ : ℝ, MeasurableSet {τ : ℝ | δ ≤ |τ - t|} := fun _ ↦
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet
  have hrew : (fun δ : ℝ ↦ ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, g τ) =
      fun δ : ℝ ↦ ∫ τ in Set.Ioo a b, {τ : ℝ | δ ≤ |τ - t|}.indicator g τ := by
    ext δ
    have hset_eq : {τ ∈ Set.Ioo a b | δ ≤ |τ - t|} =
        Set.Ioo a b ∩ {τ : ℝ | δ ≤ |τ - t|} := by ext τ; rfl
    rw [hset_eq, ← setIntegral_indicator (hclosed δ)]
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖g τ‖)
    (.of_forall fun δ ↦ hg_int.aestronglyMeasurable.indicator (hclosed δ))
    (.of_forall fun δ ↦ .of_forall fun τ ↦ norm_indicator_le_norm_self g τ)
    hg_int.norm ?_
  have hae : ∀ᵐ τ ∂volume.restrict (Set.Ioo a b), τ ≠ t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
  filter_upwards [hae] with τ hne
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr hne))] with δ hδ
  rw [indicator_of_mem hδ.2.le]

/-- Convergence of the truncated Cauchy principal-value integrals on `(a, b)` for a Hölder
function `f` on `[a, b]` at an interior point `t ∈ (a, b)`. -/
theorem tendsto_finiteHilbertPV_of_holderOnWith {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Tendsto (fun δ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, f τ / ((τ - t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi : ℂ)⁻¹ * (∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ)) +
        (f t / Real.pi) * Real.log ((b - t) / (t - a)))) := by
  let g : ℝ → ℂ := fun τ ↦ (f τ - f t) / ((τ - t : ℝ) : ℂ)
  have hg_int : IntegrableOn g (Set.Ioo a b) volume :=
    (integrableOn_holder_sub_div hr hf (Set.Ioo_subset_Icc_self ht)).mono_set
      Set.Ioo_subset_Icc_self
  have h1 : Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, g τ) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ τ in a..b, g τ)) :=
    (tendsto_setIntegral_Ioo_sub_ge (t := t) hab hg_int).const_mul _
  refine (h1.add_const ((f t / Real.pi) * Real.log ((b - t) / (t - a)))).congr' ?_
  have hmin_pos : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  filter_upwards [Ioo_mem_nhdsGT hmin_pos] with δ hδ
  have hδ1 : δ < t - a := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ2 : δ < b - t := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  let S : Set ℝ := {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}
  have hsplit : (fun τ ↦ f τ / ((τ - t : ℝ) : ℂ)) =
      fun τ ↦ g τ + f t * ((τ - t : ℝ) : ℂ)⁻¹ := by
    ext τ; dsimp [g]; simp only [div_eq_mul_inv]; ring
  have hcont2 : ContinuousOn (fun τ : ℝ ↦ ((τ - t : ℝ) : ℂ)⁻¹)
      (Set.Icc a b \ Metric.ball t δ) :=
    ContinuousOn.inv₀
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
      fun τ hτ ↦ by
        have h := hτ.2; rw [Metric.mem_ball, Real.dist_eq, not_lt] at h
        exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.1.trans_le h))
  have hint2 : IntegrableOn (fun τ ↦ f t * ((τ - t : ℝ) : ℂ)⁻¹) S volume := by
    refine ((ContinuousOn.integrableOn_compact
      (isCompact_Icc.diff Metric.isOpen_ball) hcont2).mono_set fun _ (h : _ ∈ S) ↦
      ⟨Set.Ioo_subset_Icc_self h.1, ?_⟩).const_mul _
    rw [Metric.mem_ball, Real.dist_eq, not_lt]; exact h.2
  rw [hsplit, integral_add (hg_int.mono_set fun _ (h : _ ∈ S) ↦ h.1) hint2,
    integral_const_mul, setIntegral_sub_inv_Ioo hδ.1 hδ1 hδ2, mul_add]
  congr 1; simp only [div_eq_mul_inv]; ring

/-- **Privalov Decomposition**: for `a < b`, `0 < r`, `HolderOnWith C r f (Set.Icc a b)`, and
`t ∈ Set.Ioo a b`, the Cauchy principal-value integral decomposes into a weakly singular integral
plus `(f t / π) * log ((b - t) / (t - a))`. -/
theorem finiteHilbertPV_eq_of_holderOnWith {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    finiteHilbertPV a b f t =
      (Real.pi : ℂ)⁻¹ * (∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ)) +
        (f t / Real.pi) * Real.log ((b - t) / (t - a)) :=
  (tendsto_finiteHilbertPV_of_holderOnWith hab hr hf ht).limUnder_eq

private lemma rpow_mul_neg_log_le {u r : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hr : 0 < r) :
    u ^ r * -Real.log u ≤ (2 / r) * u ^ (r / 2) := by
  have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu0
  have hlog_pow : -Real.log u = (2 / r) * Real.log ((u⁻¹) ^ (r / 2)) := by
    rw [Real.log_rpow hinv_pos, Real.log_inv]; field_simp [hr.ne']
  have hlog_le : Real.log ((u⁻¹) ^ (r / 2)) ≤ (u⁻¹) ^ (r / 2) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hinv_pos _)).trans (by linarith)
  calc u ^ r * -Real.log u
      = u ^ r * ((2 / r) * Real.log ((u⁻¹) ^ (r / 2))) := by rw [hlog_pow]
    _ ≤ u ^ r * ((2 / r) * (u⁻¹) ^ (r / 2)) := by gcongr
    _ = (2 / r) * u ^ (r / 2) := by
        rw [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, ← mul_assoc, mul_comm (u ^ r),
          mul_assoc, ← Real.rpow_add hu0]; congr 2; ring

private lemma rpow_mul_abs_log_le {u L r : ℝ} (hu : 0 < u) (huL : u ≤ L) (hr : 0 < r) :
    u ^ r * |Real.log u| ≤ max (L ^ r * |Real.log L|) (2 / r) := by
  rcases le_or_gt 1 u with hu1 | hu1
  · refine le_max_of_le_left ?_
    have hL1 : 1 ≤ L := hu1.trans huL
    rw [abs_of_nonneg (Real.log_nonneg hu1), abs_of_nonneg (Real.log_nonneg hL1)]
    exact mul_le_mul (Real.rpow_le_rpow hu.le huL hr.le) (Real.log_le_log hu huL)
      (Real.log_nonneg hu1) (Real.rpow_nonneg (zero_le_one.trans hL1) r)
  · refine le_max_of_le_right ?_
    rw [abs_of_neg (Real.log_neg hu hu1)]
    refine (rpow_mul_neg_log_le hu hu1 hr).trans ?_
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.rpow_le_one hu.le hu1.le (half_pos hr).le) (by positivity)

private lemma norm_weakSingularIntegral_le {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ)‖ ≤
      2 * (C : ℝ) * (b - a) ^ (r : ℝ) / r := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  have hint := integrableOn_holder_sub_div hr hf ht
  have hdom := (integrableOn_abs_sub_rpow_Icc hr' ht).const_mul (C : ℝ)
  have hae : ∀ᵐ τ ∂volume.restrict (Set.Icc a b), τ ≠ t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
  have hpt : ∀ᵐ τ ∂volume.restrict (Set.Icc a b),
      ‖(f τ - f t) / ((τ - t : ℝ) : ℂ)‖ ≤ (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with τ hτ hne
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    have habs_pos : 0 < |τ - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    calc ‖f τ - f t‖ / |τ - t|
        ≤ ((C : ℝ) * |τ - t| ^ (r : ℝ)) / |τ - t| :=
          div_le_div_of_nonneg_right (holderOnWith_norm_sub_le hf hτ ht) habs_pos.le
      _ = (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add habs_pos,
            ← sub_eq_add_neg]
  calc ‖∫ τ in Set.Icc a b, (f τ - f t) / ((τ - t : ℝ) : ℂ)‖
      ≤ ∫ τ in Set.Icc a b, ‖(f τ - f t) / ((τ - t : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Set.Icc a b, (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1) := integral_mono_ae hint.norm hdom hpt
    _ = (C : ℝ) * ((t - a) ^ (r : ℝ) / r + (b - t) ^ (r : ℝ) / r) := by
        rw [integral_const_mul, setIntegral_abs_sub_rpow_Icc hr' ht]
    _ ≤ (C : ℝ) * ((b - a) ^ (r : ℝ) / r + (b - a) ^ (r : ℝ) / r) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) C.coe_nonneg
        · exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith [ht.2]) hr'.le) hr'.le
        · exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1]) hr'.le) hr'.le
    _ = 2 * (C : ℝ) * (b - a) ^ (r : ℝ) / r := by ring

/-- **Endpoint-Vanishing Uniform Bound**: if `f` is `r`-Hölder on `[a, b]` (`0 < r`) with
`f a = 0` and `f b = 0`, then `‖finiteHilbertPV a b f t‖` is uniformly bounded on `(a, b)`. -/
theorem norm_finiteHilbertPV_le_of_holderOnWith {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    ‖finiteHilbertPV a b f t‖ ≤
      Real.pi⁻¹ * (2 * (C : ℝ) * (b - a) ^ (r : ℝ) / r +
        2 * (C : ℝ) * max ((b - a) ^ (r : ℝ) * |Real.log (b - a)|) (2 / r)) := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  rw [finiteHilbertPV_eq_of_holderOnWith hab hr hf ht]
  have htIcc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
  have hft_a : ‖f t‖ ≤ (C : ℝ) * (t - a) ^ (r : ℝ) := by
    have h := holderOnWith_norm_sub_le hf htIcc (Set.left_mem_Icc.mpr hab.le)
    rwa [hfa, sub_zero, abs_of_pos (sub_pos.mpr ht.1)] at h
  have hft_b : ‖f t‖ ≤ (C : ℝ) * (b - t) ^ (r : ℝ) := by
    have h := holderOnWith_norm_sub_le hf htIcc (Set.right_mem_Icc.mpr hab.le)
    rwa [hfb, sub_zero, abs_of_neg (sub_neg.mpr ht.2), neg_sub] at h
  have hlog : |Real.log ((b - t) / (t - a))| ≤ |Real.log (b - t)| + |Real.log (t - a)| := by
    rw [Real.log_div (sub_pos.mpr ht.2).ne' (sub_pos.mpr ht.1).ne']; exact abs_sub _ _
  have hprod : ‖f t‖ * |Real.log ((b - t) / (t - a))| ≤
      2 * (C : ℝ) * max ((b - a) ^ (r : ℝ) * |Real.log (b - a)|) (2 / r) := by
    calc ‖f t‖ * |Real.log ((b - t) / (t - a))|
        ≤ ‖f t‖ * |Real.log (b - t)| + ‖f t‖ * |Real.log (t - a)| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
      _ ≤ (C : ℝ) * (b - t) ^ (r : ℝ) * |Real.log (b - t)| +
            (C : ℝ) * (t - a) ^ (r : ℝ) * |Real.log (t - a)| := by gcongr
      _ ≤ (C : ℝ) * max ((b - a) ^ (r : ℝ) * |Real.log (b - a)|) (2 / r) +
            (C : ℝ) * max ((b - a) ^ (r : ℝ) * |Real.log (b - a)|) (2 / r) := by
          rw [mul_assoc (C : ℝ), mul_assoc (C : ℝ)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (rpow_mul_abs_log_le (sub_pos.mpr ht.2) (by linarith [ht.1]) hr') C.coe_nonneg)
            (mul_le_mul_of_nonneg_left
              (rpow_mul_abs_log_le (sub_pos.mpr ht.1) (by linarith [ht.2]) hr') C.coe_nonneg)
      _ = 2 * (C : ℝ) * max ((b - a) ^ (r : ℝ) * |Real.log (b - a)|) (2 / r) := by ring
  refine (norm_add_le ((Real.pi : ℂ)⁻¹ * (∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ)))
    ((f t / Real.pi) * Real.log ((b - t) / (t - a)))).trans ?_
  simp only [norm_mul, norm_div, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  have h1 := norm_weakSingularIntegral_le hab hr hf htIcc
  have hpi : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  calc Real.pi⁻¹ * ‖∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ)‖ +
          ‖f t‖ / Real.pi * |Real.log ((b - t) / (t - a))|
      ≤ Real.pi⁻¹ * (2 * (C : ℝ) * (b - a) ^ (r : ℝ) / r) +
          Real.pi⁻¹ * (2 * (C : ℝ) * max ((b - a) ^ (r : ℝ) * |Real.log (b - a)|) (2 / r)) := by
        rw [div_eq_mul_inv, mul_comm ‖f t‖, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hpi) (mul_le_mul_of_nonneg_left hprod hpi)
    _ = Real.pi⁻¹ * (2 * (C : ℝ) * (b - a) ^ (r : ℝ) / r +
          2 * (C : ℝ) * max ((b - a) ^ (r : ℝ) * |Real.log (b - a)|) (2 / r)) := by ring

private lemma finiteHilbertPV_endpoint_of_zero {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) (hft : f t = 0) :
    finiteHilbertPV a b f t = (Real.pi : ℂ)⁻¹ * ∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun τ ↦ (f τ - f t) / ((τ - t : ℝ) : ℂ)
  have hg_int : IntegrableOn g (Set.Ioo a b) volume :=
    (integrableOn_holder_sub_div hr hf ht).mono_set Set.Ioo_subset_Icc_self
  have hfun : (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, f τ / ((τ - t : ℝ) : ℂ)) =
      fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ τ in {τ ∈ Set.Ioo a b | δ ≤ |τ - t|}, g τ := by
    ext δ; dsimp [g]; simp [hft]
  rw [finiteHilbertPV_def, hfun,
    ((tendsto_setIntegral_Ioo_sub_ge hab hg_int).const_mul ((Real.pi : ℂ)⁻¹)).limUnder_eq]

private lemma setIntegral_norm_ball_sub_div_le {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ τ in Set.Icc a b ∩ Metric.ball t ρ, ‖(f τ - f t) / ((τ - t : ℝ) : ℂ)‖ ≤
      2 * (C : ℝ) * ρ ^ (r : ℝ) / r := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let S : Set ℝ := Set.Icc a b ∩ Metric.ball t ρ
  have hS : MeasurableSet S := measurableSet_Icc.inter measurableSet_ball
  have hint := (integrableOn_holder_sub_div hr hf ht).mono_set
    (Set.inter_subset_left (s := Set.Icc a b) (t := Metric.ball t ρ))
  have hdom0 : IntegrableOn (fun τ : ℝ ↦ (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1)) (Set.Icc a b) volume :=
    (integrableOn_abs_sub_rpow_Icc hr' ht).const_mul (C : ℝ)
  have hdom := hdom0.mono_set (Set.inter_subset_left (s := Set.Icc a b) (t := Metric.ball t ρ))
  have hae : ∀ᵐ τ ∂volume.restrict S, τ ≠ t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
  have hpt : ∀ᵐ τ ∂volume.restrict S,
      ‖(f τ - f t) / ((τ - t : ℝ) : ℂ)‖ ≤ (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1) := by
    filter_upwards [ae_restrict_mem hS, hae] with τ hτ hne
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    have habs_pos : 0 < |τ - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    calc ‖f τ - f t‖ / |τ - t|
        ≤ ((C : ℝ) * |τ - t| ^ (r : ℝ)) / |τ - t| :=
          div_le_div_of_nonneg_right (holderOnWith_norm_sub_le hf hτ.1 ht) habs_pos.le
      _ = (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add habs_pos,
            ← sub_eq_add_neg]
  have hsub_Icc : S ⊆ Set.Icc (t - ρ) (t + ρ) := fun τ hτ ↦ by
    have hb := abs_lt.mp (Real.dist_eq τ t ▸ Metric.mem_ball.mp hτ.2)
    exact ⟨by linarith, by linarith⟩
  have ht_Icc : t ∈ Set.Icc (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
  calc ∫ τ in S, ‖(f τ - f t) / ((τ - t : ℝ) : ℂ)‖
      ≤ ∫ τ in S, (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1) := integral_mono_ae hint.norm hdom hpt
    _ ≤ ∫ τ in Set.Icc (t - ρ) (t + ρ), (C : ℝ) * |τ - t| ^ ((r : ℝ) - 1) :=
        setIntegral_mono_set ((integrableOn_abs_sub_rpow_Icc hr' ht_Icc).const_mul (C : ℝ))
          (.of_forall fun τ ↦ mul_nonneg C.coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
          hsub_Icc.eventuallySubset
    _ = 2 * (C : ℝ) * ρ ^ (r : ℝ) / r := by
        rw [integral_const_mul, setIntegral_abs_sub_rpow_Icc hr' ht_Icc,
          sub_sub_cancel, add_sub_cancel_left]; ring

private lemma continuousOn_weakSingularIntegral {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b)) :
    ContinuousOn (fun t : ℝ ↦ ∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ)) (Set.Icc a b) := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hcont_f : ContinuousOn f (Set.Icc a b) := hf.continuousOn hr'
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let I : ℝ → ℂ := fun t ↦ ∫ τ in Set.Icc a b, (f τ - f t) / ((τ - t : ℝ) : ℂ)
  have hI_eq : ∀ t : ℝ, (∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ)) = I t := fun t ↦ by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  simp_rw [hI_eq]
  rcases eq_or_ne C 0 with rfl | hC
  · refine ⟨1, zero_lt_one, fun t ht _ ↦ ?_⟩
    have h0 : ∀ s ∈ Set.Icc a b, I s = 0 := fun s hs ↦ integral_eq_zero_of_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have h1 := holderOnWith_norm_sub_le hf hτ ht₀
      have h2 := holderOnWith_norm_sub_le hf hs ht₀
      simp only [Pi.zero_apply, NNReal.coe_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h1 h2 ⊢
      rw [h1, h2, sub_self, zero_div]
    rw [h0 t ht, h0 t₀ ht₀, dist_self]; exact hε
  · have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC)
    let δ : ℝ := min 1 ((ε * r / (8 * (C : ℝ) * (3 / 2 : ℝ) ^ (r : ℝ))) ^ (1 / (r : ℝ)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    have hδ_bound : 2 * (C : ℝ) * ((3 / 2 : ℝ) * δ) ^ (r : ℝ) / r ≤ ε / 4 := by
      have hrpow := Real.rpow_le_rpow hδ_pos.le (min_le_right _ _ : δ ≤ _) hr'.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr'.ne', Real.rpow_one] at hrpow
      rw [Real.mul_rpow (by positivity) hδ_pos.le]
      calc 2 * (C : ℝ) * ((3 / 2 : ℝ) ^ (r : ℝ) * δ ^ (r : ℝ)) / r
          ≤ 2 * (C : ℝ) * ((3 / 2 : ℝ) ^ (r : ℝ) *
              (ε * r / (8 * (C : ℝ) * (3 / 2 : ℝ) ^ (r : ℝ)))) / r := by gcongr
        _ = ε / 4 := by
            have h32 : (3 / 2 : ℝ) ^ (r : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
            field_simp [hr'.ne', hC_pos.ne', h32]; ring
    let S_out : Set ℝ := Set.Icc a b \ Metric.ball t₀ δ
    have hS_out_meas : MeasurableSet S_out := measurableSet_Icc.diff measurableSet_ball
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_f
    let M : ℝ := max Mf 0
    have hM_nonneg : 0 ≤ M := le_max_right _ _
    have hfar_tend : Tendsto (fun t : ℝ ↦ ∫ τ in S_out, (f τ - f t) / ((τ - t : ℝ) : ℂ))
        (𝓝[Set.Icc a b] t₀) (𝓝 (∫ τ in S_out, (f τ - f t₀) / ((τ - t₀ : ℝ) : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * M) / (δ / 2))
        ?_ ?_ (integrableOn_const (hs := (measure_Icc_lt_top.trans_le'
          (measure_mono Set.sdiff_subset)).ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        refine AEStronglyMeasurable.congr
          ((((hcont_f.mono Set.sdiff_subset).aestronglyMeasurable hS_out_meas).sub
            aestronglyMeasurable_const).mul
            (Complex.measurable_ofReal.comp
              (measurable_id.sub measurable_const)).inv.aestronglyMeasurable)
          (.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm)
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ (half_pos hδ_pos)),
          self_mem_nhdsWithin] with t ht_ball ht_Icc
        filter_upwards [ae_restrict_mem hS_out_meas] with τ hτ
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hτ_far : δ ≤ |τ - t₀| := by
          have h := Metric.mem_ball.not.mp hτ.2; rwa [Real.dist_eq, not_lt] at h
        have ht_close : |t - t₀| < δ / 2 := by
          have h := Metric.mem_ball.mp ht_ball; rwa [Real.dist_eq] at h
        have hτt_ge : δ / 2 ≤ |τ - t| := by linarith [abs_sub_le τ t t₀]
        refine div_le_div₀ (by positivity) ?_ (half_pos hδ_pos) hτt_ge
        calc ‖f τ - f t‖ ≤ ‖f τ‖ + ‖f t‖ := norm_sub_le _ _
          _ ≤ Mf + Mf := add_le_add (hMf τ hτ.1) (hMf t ht_Icc)
          _ ≤ 2 * M := by linarith [le_max_left Mf 0]
      · filter_upwards [ae_restrict_mem hS_out_meas] with τ hτ
        have hne : τ ≠ t₀ := fun h ↦ hτ.2 (h ▸ Metric.mem_ball_self hδ_pos)
        have hsub_ne : ((τ - t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
        have hden_tend : Tendsto (fun t : ℝ ↦ ((τ - t : ℝ) : ℂ))
            (𝓝[Set.Icc a b] t₀) (𝓝 ((τ - t₀ : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.continuousAt.comp
            (continuous_const.sub continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        exact (tendsto_const_nhds.sub (hcont_f t₀ ht₀)).div hden_tend hsub_ne
    have hfar_ev := Metric.tendsto_nhds.mp hfar_tend (ε / 2) (half_pos hε)
    have hball_ev : ∀ᶠ t in 𝓝[Set.Icc a b] t₀, dist t t₀ < δ / 2 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ (half_pos hδ_pos))
    obtain ⟨η, hη_pos, hη⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (hfar_ev.and (hball_ev.and self_mem_nhdsWithin))
    refine ⟨η, hη_pos, fun t ht hdist ↦ ?_⟩
    obtain ⟨hfar_t, hball_t, _⟩ := hη ⟨hdist, ht⟩
    let S_in : Set ℝ := Set.Icc a b ∩ Metric.ball t₀ δ
    have hdisj : Disjoint S_out S_in := disjoint_sdiff_self_left.mono_right Set.inter_subset_right
    have hS_in_meas : MeasurableSet S_in := measurableSet_Icc.inter measurableSet_ball
    have hsplit_eq : ∀ s ∈ Set.Icc a b,
        I s = (∫ τ in S_out, (f τ - f s) / ((τ - s : ℝ) : ℂ)) +
          (∫ τ in S_in, (f τ - f s) / ((τ - s : ℝ) : ℂ)) := fun s hs ↦ by
      dsimp [I]
      rw [← Set.sdiff_union_inter (Set.Icc a b) (Metric.ball t₀ δ),
        setIntegral_union hdisj hS_in_meas
          ((integrableOn_holder_sub_div hr hf hs).mono_set Set.sdiff_subset)
          ((integrableOn_holder_sub_div hr hf hs).mono_set
            (Set.inter_subset_left (s := Set.Icc a b) (t := Metric.ball t₀ δ)))]
    have hsub_ball : S_in ⊆ Set.Icc a b ∩ Metric.ball t ((3 / 2 : ℝ) * δ) := by
      rintro τ ⟨hτ1, hτ2⟩
      refine ⟨hτ1, Metric.mem_ball.mpr ?_⟩
      calc dist τ t ≤ dist τ t₀ + dist t₀ t := dist_triangle _ _ _
        _ < δ + δ / 2 := add_lt_add (Metric.mem_ball.mp hτ2) (dist_comm t t₀ ▸ hball_t)
        _ = (3 / 2 : ℝ) * δ := by ring
    have hin_t : ‖∫ τ in S_in, (f τ - f t) / ((τ - t : ℝ) : ℂ)‖ ≤ ε / 4 :=
      (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_set (t := Set.Icc a b ∩ Metric.ball t ((3 / 2 : ℝ) * δ))
          ((integrableOn_holder_sub_div hr hf ht).mono_set
            (Set.inter_subset_left (s := Set.Icc a b) (t := Metric.ball t ((3 / 2 : ℝ) * δ)))).norm
          (.of_forall fun _ ↦ norm_nonneg _) hsub_ball.eventuallySubset).trans <|
          (setIntegral_norm_ball_sub_div_le hr hf ht (by positivity)).trans hδ_bound
    have hin_t₀ : ‖∫ τ in S_in, (f τ - f t₀) / ((τ - t₀ : ℝ) : ℂ)‖ ≤ ε / 4 :=
      (norm_integral_le_integral_norm _).trans <|
        (setIntegral_norm_ball_sub_div_le hr hf ht₀ hδ_pos).trans <|
          (by gcongr; linarith :
            2 * (C : ℝ) * δ ^ (r : ℝ) / r ≤
              2 * (C : ℝ) * ((3 / 2 : ℝ) * δ) ^ (r : ℝ) / r).trans hδ_bound
    rw [hsplit_eq t ht, hsplit_eq t₀ ht₀, dist_eq_norm,
      show ∀ a₁ b₁ a₂ b₂ : ℂ, (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) from fun _ _ _ _ ↦ by
        ring]
    calc ‖((∫ τ in S_out, (f τ - f t) / ((τ - t : ℝ) : ℂ)) -
            ∫ τ in S_out, (f τ - f t₀) / ((τ - t₀ : ℝ) : ℂ)) +
          ((∫ τ in S_in, (f τ - f t) / ((τ - t : ℝ) : ℂ)) -
            ∫ τ in S_in, (f τ - f t₀) / ((τ - t₀ : ℝ) : ℂ))‖
        ≤ dist (∫ τ in S_out, (f τ - f t) / ((τ - t : ℝ) : ℂ))
            (∫ τ in S_out, (f τ - f t₀) / ((τ - t₀ : ℝ) : ℂ)) +
          (‖∫ τ in S_in, (f τ - f t) / ((τ - t : ℝ) : ℂ)‖ +
            ‖∫ τ in S_in, (f τ - f t₀) / ((τ - t₀ : ℝ) : ℂ)‖) := by
          rw [dist_eq_norm]; exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ < ε / 2 + (ε / 4 + ε / 4) := add_lt_add_of_lt_of_le hfar_t (add_le_add hin_t hin_t₀)
      _ = ε := by ring

private lemma tendsto_rpow_mul_abs_log_nhdsGE_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ ↦ u ^ r * |Real.log u|) (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 0) := by
  have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by ext x; simp [le_iff_eq_or_lt]
  rw [hunion, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mem_singleton_iff.mp hu, Real.zero_rpow hr.ne', zero_mul]
  · have h1 : Tendsto (fun u : ℝ ↦ (2 / r) * u ^ (r / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hpow : Tendsto (fun u : ℝ ↦ u ^ (r / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const (half_pos hr).le).continuousAt (x := 0) |>.tendsto
        rw [Real.zero_rpow (half_pos hr).ne'] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hpow.const_mul (2 / r)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (abs_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u ⟨hu0, hu1⟩
      rw [abs_of_neg (Real.log_neg hu0 hu1)]
      exact rpow_mul_neg_log_le hu0 hu1 hr

/-- **Endpoint-Vanishing Continuous Extension**: if `f` is `r`-Hölder on `[a, b]` (`0 < r`) with
`f a = 0` and `f b = 0`, then `finiteHilbertPV a b f` is continuous on `[a, b]`. -/
theorem continuousOn_finiteHilbertPV_of_holderOnWith {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) :
    ContinuousOn (finiteHilbertPV a b f) (Set.Icc a b) := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  let I₁ : ℝ → ℂ := fun t ↦ (Real.pi : ℂ)⁻¹ * ∫ τ in a..b, (f τ - f t) / ((τ - t : ℝ) : ℂ)
  let I₂ : ℝ → ℂ := fun t ↦ if t ∈ Set.Ioo a b then
    (f t / Real.pi) * Real.log ((b - t) / (t - a)) else 0
  have heq : EqOn (finiteHilbertPV a b f) (fun t ↦ I₁ t + I₂ t) (Set.Icc a b) := by
    intro t ht
    by_cases ht_open : t ∈ Set.Ioo a b
    · dsimp [I₁, I₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_open h]
      exact finiteHilbertPV_eq_of_holderOnWith hab hr hf ht_open
    · dsimp [I₁, I₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_open, add_zero]
      simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at ht ht_open
      rcases ht_open with hle | hge
      · rw [le_antisymm hle ht.1]
        exact finiteHilbertPV_endpoint_of_zero hab hr hf (Set.left_mem_Icc.mpr hab.le) hfa
      · rw [le_antisymm ht.2 hge]
        exact finiteHilbertPV_endpoint_of_zero hab hr hf (Set.right_mem_Icc.mpr hab.le) hfb
  refine ((continuousOn_const.mul (continuousOn_weakSingularIntegral hab hr hf)).add ?_).congr heq
  intro t₀ ht₀
  by_cases ht₀_open : t₀ ∈ Set.Ioo a b
  · have hcont_f : ContinuousOn f (Set.Icc a b) := hf.continuousOn hr'
    have hcont_open : ContinuousWithinAt
        (fun t : ℝ ↦ (f t / Real.pi) * Real.log ((b - t) / (t - a))) (Set.Ioo a b) t₀ := by
      refine ((hcont_f.mono Set.Ioo_subset_Icc_self t₀ ht₀_open).div_const _).mul ?_
      refine (Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_log (div_pos (sub_pos.mpr ht₀_open.2)
          (sub_pos.mpr ht₀_open.1)).ne').tendsto.comp ?_)
      exact (continuous_const.sub continuous_id).continuousWithinAt.div
        (continuous_id.sub continuous_const).continuousWithinAt (sub_ne_zero.mpr ht₀_open.1.ne')
    have hnhds : 𝓝[Set.Icc a b] t₀ = 𝓝[Set.Ioo a b] t₀ := by
      rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht₀_open),
        nhdsWithin_eq_nhds.mpr (mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self,
          isOpen_Ioo, ht₀_open⟩)]
    rw [ContinuousWithinAt, hnhds]
    exact hcont_open.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h)
      (ite_eq_left_iff.mpr fun h ↦ absurd ht₀_open h)
  · have hlr : t₀ = a ∨ t₀ = b := by
      simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at ht₀ ht₀_open
      rcases ht₀_open with hle | hge
      · exact Or.inl (le_antisymm hle ht₀.1)
      · exact Or.inr (le_antisymm ht₀.2 hge)
    have hlog_bound : ∀ {u v : ℝ}, 0 < u → 0 < v →
        |Real.log (u / v)| ≤ |Real.log u| + |Real.log v| := fun hu hv ↦ by
      rw [Real.log_div hu.ne' hv.ne']; exact abs_sub _ _
    rcases hlr with rfl | rfl
    · rw [ContinuousWithinAt]; dsimp [I₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl _), tendsto_zero_iff_norm_tendsto_zero]
      have hsub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[Set.Icc t₀ b] t₀) (𝓝[Set.Ici (0 : ℝ)] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨(((continuous_id.sub continuous_const).tendsto t₀).mono_left
          nhdsWithin_le_nhds).trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun _ ht ↦ sub_nonneg.mpr ht.1⟩
      have hcont1 : Continuous fun t : ℝ ↦ (C : ℝ) * (t - t₀) ^ (r : ℝ) :=
        continuous_const.mul ((Real.continuous_rpow_const hr'.le).comp
          (continuous_id.sub continuous_const))
      have hp1 : Tendsto (fun t : ℝ ↦ (C : ℝ) * (t - t₀) ^ (r : ℝ)) (𝓝[Set.Icc t₀ b] t₀) (𝓝 0) := by
        simpa only [sub_self, Real.zero_rpow hr'.ne', mul_zero] using
          (hcont1.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Set.Icc t₀ b))
      have hp2 : Tendsto (fun t : ℝ ↦ |Real.log (b - t)|) (𝓝[Set.Icc t₀ b] t₀)
          (𝓝 |Real.log (b - t₀)|) :=
        (continuous_abs.tendsto _).comp ((Real.continuousAt_log (sub_pos.mpr hab).ne').tendsto.comp
          (((continuous_const.sub continuous_id).tendsto t₀).mono_left nhdsWithin_le_nhds))
      have ht2 : Tendsto (fun t : ℝ ↦ (C : ℝ) * (t - t₀) ^ (r : ℝ) * |Real.log (t - t₀)|)
          (𝓝[Set.Icc t₀ b] t₀) (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def, mul_assoc] using
          ((tendsto_rpow_mul_abs_log_nhdsGE_zero hr').comp hsub).const_mul (C : ℝ)
      have hdom := ((hp1.mul hp2).add ht2).const_mul Real.pi⁻¹
      rw [zero_mul, add_zero, mul_zero] at hdom
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      by_cases ht_open : t ∈ Set.Ioo t₀ b
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_open h]
        have hft : ‖f t‖ ≤ (C : ℝ) * (t - t₀) ^ (r : ℝ) := by
          have h := holderOnWith_norm_sub_le hf ht (Set.left_mem_Icc.mpr hab.le)
          rwa [hfa, sub_zero, abs_of_pos (sub_pos.mpr ht_open.1)] at h
        have h1 := hlog_bound (sub_pos.mpr ht_open.2) (sub_pos.mpr ht_open.1)
        simp only [norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
        calc ‖f t‖ / Real.pi * |Real.log ((b - t) / (t - t₀))|
            ≤ ((C : ℝ) * (t - t₀) ^ (r : ℝ)) / Real.pi *
                (|Real.log (b - t)| + |Real.log (t - t₀)|) :=
              mul_le_mul (div_le_div_of_nonneg_right hft Real.pi_pos.le) h1 (abs_nonneg _)
                (div_nonneg (mul_nonneg C.coe_nonneg
                  (Real.rpow_nonneg (sub_nonneg.mpr ht_open.1.le) _)) Real.pi_pos.le)
          _ = Real.pi⁻¹ * ((C : ℝ) * (t - t₀) ^ (r : ℝ) * |Real.log (b - t)| +
                (C : ℝ) * (t - t₀) ^ (r : ℝ) * |Real.log (t - t₀)|) := by ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_open, norm_zero]
        have hr1 : 0 ≤ (C : ℝ) * (t - t₀) ^ (r : ℝ) :=
          mul_nonneg C.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
        exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
          (add_nonneg (mul_nonneg hr1 (abs_nonneg _)) (mul_nonneg hr1 (abs_nonneg _)))
    · rw [ContinuousWithinAt]; dsimp [I₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl _), tendsto_zero_iff_norm_tendsto_zero]
      have hsub : Tendsto (fun t : ℝ ↦ t₀ - t) (𝓝[Set.Icc a t₀] t₀) (𝓝[Set.Ici (0 : ℝ)] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨(((continuous_const.sub continuous_id).tendsto t₀).mono_left
          nhdsWithin_le_nhds).trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun _ ht ↦ sub_nonneg.mpr ht.2⟩
      have ht1 : Tendsto (fun t : ℝ ↦ (C : ℝ) * (t₀ - t) ^ (r : ℝ) * |Real.log (t₀ - t)|)
          (𝓝[Set.Icc a t₀] t₀) (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def, mul_assoc] using
          ((tendsto_rpow_mul_abs_log_nhdsGE_zero hr').comp hsub).const_mul (C : ℝ)
      have hcont2 : Continuous fun t : ℝ ↦ (C : ℝ) * (t₀ - t) ^ (r : ℝ) :=
        continuous_const.mul ((Real.continuous_rpow_const hr'.le).comp
          (continuous_const.sub continuous_id))
      have hp1 : Tendsto (fun t : ℝ ↦ (C : ℝ) * (t₀ - t) ^ (r : ℝ)) (𝓝[Set.Icc a t₀] t₀) (𝓝 0) := by
        simpa only [sub_self, Real.zero_rpow hr'.ne', mul_zero] using
          (hcont2.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Set.Icc a t₀))
      have hp2 : Tendsto (fun t : ℝ ↦ |Real.log (t - a)|) (𝓝[Set.Icc a t₀] t₀)
          (𝓝 |Real.log (t₀ - a)|) :=
        (continuous_abs.tendsto _).comp ((Real.continuousAt_log (sub_pos.mpr hab).ne').tendsto.comp
          (((continuous_id.sub continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds))
      have hdom := (ht1.add (hp1.mul hp2)).const_mul Real.pi⁻¹
      rw [zero_mul, add_zero, mul_zero] at hdom
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      by_cases ht_open : t ∈ Set.Ioo a t₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_open h]
        have hft : ‖f t‖ ≤ (C : ℝ) * (t₀ - t) ^ (r : ℝ) := by
          have h := holderOnWith_norm_sub_le hf ht (Set.right_mem_Icc.mpr hab.le)
          rwa [hfb, sub_zero, abs_of_neg (sub_neg.mpr ht_open.2), neg_sub] at h
        have h1 := hlog_bound (sub_pos.mpr ht_open.2) (sub_pos.mpr ht_open.1)
        simp only [norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
        calc ‖f t‖ / Real.pi * |Real.log ((t₀ - t) / (t - a))|
            ≤ ((C : ℝ) * (t₀ - t) ^ (r : ℝ)) / Real.pi *
                (|Real.log (t₀ - t)| + |Real.log (t - a)|) :=
              mul_le_mul (div_le_div_of_nonneg_right hft Real.pi_pos.le) h1 (abs_nonneg _)
                (div_nonneg (mul_nonneg C.coe_nonneg
                  (Real.rpow_nonneg (sub_nonneg.mpr ht_open.2.le) _)) Real.pi_pos.le)
          _ = Real.pi⁻¹ * ((C : ℝ) * (t₀ - t) ^ (r : ℝ) * |Real.log (t₀ - t)| +
                (C : ℝ) * (t₀ - t) ^ (r : ℝ) * |Real.log (t - a)|) := by ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_open, norm_zero]
        have hr1 : 0 ≤ (C : ℝ) * (t₀ - t) ^ (r : ℝ) :=
          mul_nonneg C.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
        exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
          (add_nonneg (mul_nonneg hr1 (abs_nonneg _)) (mul_nonneg hr1 (abs_nonneg _)))

/-- Finite right-hand limit of `finiteHilbertPV a b f` at `a` when `f` is `r`-Hölder on `[a, b]`
with `f a = f b = 0`. -/
theorem tendsto_finiteHilbertPV_nhdsGT_left {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) :
    Tendsto (finiteHilbertPV a b f) (𝓝[>] a) (𝓝 (finiteHilbertPV a b f a)) :=
  (continuousOn_finiteHilbertPV_of_holderOnWith hab hr hf hfa hfb a
    (Set.left_mem_Icc.mpr hab.le)).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hab) Set.Ioo_subset_Icc_self))

/-- Finite left-hand limit of `finiteHilbertPV a b f` at `b` when `f` is `r`-Hölder on `[a, b]`
with `f a = f b = 0`. -/
theorem tendsto_finiteHilbertPV_nhdsLT_right {a b : ℝ} {r : ℝ≥0} {C : ℝ≥0} {f : ℝ → ℂ}
    (hab : a < b) (hr : 0 < r) (hf : HolderOnWith C r f (Set.Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) :
    Tendsto (finiteHilbertPV a b f) (𝓝[<] b) (𝓝 (finiteHilbertPV a b f b)) :=
  (continuousOn_finiteHilbertPV_of_holderOnWith hab hr hf hfa hfb b
    (Set.right_mem_Icc.mpr hab.le)).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hab) Set.Ioo_subset_Icc_self))

end FiniteHilbertPV

/-! ### 3. Tricomi Weighted $L^q(-1, 1)$ Regularity (`1 < q < 4 / 3`) via $A_2$ Power Weights -/

section TricomiWeightedLp

/-- Translation invariance of Muckenhoupt $A_p$ power weights on `ℝ`: for `1 < p`,
`-1 < γ < p - 1`, and `c : ℝ`, `x ↦ realPowerWeight γ (x + c)` belongs to
`IsMuckenhouptWeight volume p`. -/
theorem isMuckenhouptWeight_realPowerWeight_add {p γ : ℝ} (hp : 1 < p) (hγ_lo : -1 < γ)
    (hγ_hi : γ < p - 1) (c : ℝ) :
    IsMuckenhouptWeight (volume : Measure ℝ) p (fun x ↦ realPowerWeight γ (x + c)) := by
  have hw := isMuckenhouptWeight_realPowerWeight hp hγ_lo hγ_hi
  have mp := measurePreserving_add_right (volume : Measure ℝ) c
  rw [isMuckenhouptWeight_iff] at hw ⊢
  refine ⟨((measurable_realPowerWeight γ).comp (measurable_id.add measurable_const)).aemeasurable,
    mp.quasiMeasurePreserving.ae hw.2.1, ?_⟩
  have havg : ∀ (w : ℝ → ℝ≥0∞), Measurable w → ∀ (x : ℝ) {r : ℝ}, 0 < r →
      ⨍⁻ y in Metric.ball x r, w (y + c) ∂volume = ⨍⁻ z in Metric.ball (x + c) r, w z ∂volume := by
    intro w hwm x r hr
    have hpre : (Metric.ball (x + c) r).preimage (fun y ↦ y + c) = Metric.ball x r := by
      ext y; simp [Metric.mem_ball, Real.dist_eq]
    rw [setLAverage_eq, setLAverage_eq, Real.volume_ball, Real.volume_ball, ← hpre,
      mp.setLIntegral_comp_preimage measurableSet_ball hwm]
  have hconst : muckenhouptConst (volume : Measure ℝ) p (fun x ↦ realPowerWeight γ (x + c)) =
      muckenhouptConst (volume : Measure ℝ) p (realPowerWeight γ) := by
    rw [muckenhouptConst_def, muckenhouptConst_def]
    refine (Equiv.addRight c).iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
    dsimp only [Equiv.coe_addRight]
    rw [← havg (realPowerWeight γ) (measurable_realPowerWeight γ) x hr,
      ← havg (fun y ↦ realPowerWeight γ y ^ (-(1 / (p - 1))))
        ((measurable_realPowerWeight γ).pow_const _) x hr]
  rw [hconst]; exact hw.2.2

/-- If `χ ∈ L²((-1, 1); ℝ)`, then the zero-extended weighted function
`τ ↦ 1_{(-1, 1)}(τ) * ((1 - τ²)^{1/2} * χ(τ))` belongs to `L²(ℝ; ℂ)`. -/
theorem tricomiInputMemLp {χ : ℝ → ℝ}
    (hχ : MemLp χ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    MemLp ((Set.Ioo (-1 : ℝ) 1).indicator
      fun τ ↦ ((Real.sqrt (1 - τ ^ 2) * χ τ : ℝ) : ℂ)) 2 (volume : Measure ℝ) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ ((Real.sqrt (1 - τ ^ 2) * χ τ : ℝ) : ℂ))
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((by fun_prop : Continuous fun τ : ℝ ↦ Real.sqrt (1 - τ ^ 2)).aestronglyMeasurable.mul
        hχ.aestronglyMeasurable)
  refine hχ.mono hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg τ)))

private lemma tricomi_weighted_input_lintegral_lt_top {χ : ℝ → ℝ}
    (hχ : MemLp χ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hf : MemLp ((Set.Ioo (-1 : ℝ) 1).indicator
      fun τ ↦ ((Real.sqrt (1 - τ ^ 2) * χ τ : ℝ) : ℂ)) 2 (volume : Measure ℝ))
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∫⁻ x, ‖(hf.toLp _) x‖ₑ ^ (2 : ℝ) * realPowerWeight (-1 / 2) (x + c) < ∞ := by
  let f : ℝ → ℂ := (Set.Ioo (-1 : ℝ) 1).indicator
    fun τ ↦ ((Real.sqrt (1 - τ ^ 2) * χ τ : ℝ) : ℂ)
  have hae : (fun x : ℝ ↦ ‖(hf.toLp f) x‖ₑ ^ (2 : ℝ) * realPowerWeight (-1 / 2) (x + c))
      =ᵐ[volume]
      (Set.Ioo (-1 : ℝ) 1).indicator
        (fun τ ↦ ‖f τ‖ₑ ^ (2 : ℝ) * realPowerWeight (-1 / 2) (τ + c)) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    by_cases hmem : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [f, indicator_of_mem hmem]
    · simp [f, indicator_of_notMem hmem]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
  have hpt : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1,
      ‖f τ‖ₑ ^ (2 : ℝ) * realPowerWeight (-1 / 2) (τ + c) ≤
        ENNReal.ofReal (2 * Real.sqrt 2) * ‖χ τ‖ₑ ^ (2 : ℝ) := by
    intro τ hτ
    have h1τ_pos : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
    have h1p : 0 < τ + 1 := by linarith [hτ.1]
    have h1m : 0 < 1 - τ := by linarith [hτ.2]
    have hfac : 1 - τ ^ 2 = (τ + 1) * (1 - τ) := by ring
    dsimp [f]
    rw [indicator_of_mem hτ, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.rpow_two, Real.rpow_two,
      Real.sq_sqrt h1τ_pos.le, Real.eNorm_eq_ofReal_abs (χ τ),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (χ τ)) (by norm_num), Real.rpow_two]
    rcases hc with rfl | rfl
    · rw [abs_of_pos h1p, ENNReal.ofReal_rpow_of_pos h1p, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : (τ + 1) * (τ + 1) ^ (-1 / 2 : ℝ) = Real.sqrt (τ + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h1p.le (by norm_num)]; congr 1; norm_num
      have hcalc : (1 - τ ^ 2) * |χ τ| ^ 2 * (τ + 1) ^ (-1 / 2 : ℝ) =
          (Real.sqrt (τ + 1) * (1 - τ)) * |χ τ| ^ 2 := by rw [hfac, ← hpow]; ring
      have hs1 : Real.sqrt (τ + 1) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith [hτ.2])
      have hs2 : 1 - τ ≤ 2 := by linarith [hτ.1]
      rw [hcalc, mul_comm (2 : ℝ) (Real.sqrt 2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hs1 hs2 h1m.le (Real.sqrt_nonneg _)) (sq_nonneg _)
    · have habs_m : |τ + -1| = 1 - τ := by rw [abs_of_neg (by linarith [hτ.2])]; ring
      rw [habs_m, ENNReal.ofReal_rpow_of_pos h1m, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : (1 - τ) * (1 - τ) ^ (-1 / 2 : ℝ) = Real.sqrt (1 - τ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h1m.le (by norm_num)]; congr 1; norm_num
      have hcalc : (1 - τ ^ 2) * |χ τ| ^ 2 * (1 - τ) ^ (-1 / 2 : ℝ) =
          ((τ + 1) * Real.sqrt (1 - τ)) * |χ τ| ^ 2 := by rw [hfac, ← hpow]; ring
      have hs1 : τ + 1 ≤ 2 := by linarith [hτ.2]
      have hs2 : Real.sqrt (1 - τ) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith [hτ.1])
      rw [hcalc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)) (sq_nonneg _)
  calc ∫⁻ τ in Set.Ioo (-1 : ℝ) 1, ‖f τ‖ₑ ^ (2 : ℝ) * realPowerWeight (-1 / 2) (τ + c)
      ≤ ∫⁻ τ in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (2 * Real.sqrt 2) * ‖χ τ‖ₑ ^ (2 : ℝ) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = ENNReal.ofReal (2 * Real.sqrt 2) * ∫⁻ τ in Set.Ioo (-1 : ℝ) 1, ‖χ τ‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have hχ2 := hχ.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hχ.aestronglyMeasurable, ENNReal.toReal_ofNat] at hχ2
        by_contra htop
        rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hχ2
        exact lt_irrefl ∞ hχ2

private lemma lintegral_one_sub_sq_rpow_Ioo_lt_top {α : ℝ} (hα_gt : -1 < α) (hα_neg : α ≤ 0) :
    ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ α) < ∞ := by
  have hIoo_split : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 := by
    have h2 : (Set.Ioc (-1 : ℝ) 1 : Set ℝ) = Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    exact Ioo_ae_eq_Ioc.trans (h2 ▸ EventuallyEqSet.union Ioo_ae_eq_Ioc.symm Ioo_ae_eq_Ioc.symm)
  have hint_right : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ α) < ∞ := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ α) (Set.Ioo 0 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hα_gt
    have hpre : (Set.Ioo (0 : ℝ) 1).preimage (fun s ↦ 1 - s) = Set.Ioo 0 1 := by
      ext s; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    have h2 : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ α) (Set.Ioo 0 1) volume := by
      have h := ((Measure.measurePreserving_sub_left volume (1 : ℝ)).integrableOn_comp_preimage
        (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr h1
      rwa [hpre] at h
    calc ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ α)
        ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - s) ^ α) :=
          setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal <|
            Real.rpow_le_rpow_of_nonpos (by linarith [hs.2]) (by nlinarith [hs.1, hs.2]) hα_neg
      _ < ∞ := h2.hasFiniteIntegral.trans_eq' (setLIntegral_congr_fun measurableSet_Ioo
          fun s hs ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)])
  have hint_left : ∫⁻ s in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal ((1 - s ^ 2) ^ α) < ∞ := by
    have hpre : (Set.Ioo (0 : ℝ) 1).preimage (fun s : ℝ ↦ -s) = Set.Ioo (-1 : ℝ) 0 := by
      ext s; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    have hmeas : Measurable fun u : ℝ ↦ ENNReal.ofReal ((1 - u ^ 2) ^ α) := by fun_prop
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo hmeas
    rw [hpre] at hmp
    have hsym : (∫⁻ s in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal ((1 - (-s) ^ 2) ^ α)) =
        ∫⁻ s in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal ((1 - s ^ 2) ^ α) :=
      setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp
    rw [← hsym, hmp]; exact hint_right
  have hdisj : Disjoint (Set.Ioo (-1 : ℝ) 0) (Set.Ioo (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [Measure.restrict_congr_set hIoo_split, lintegral_union measurableSet_Ioo hdisj]
  exact ENNReal.add_lt_top.mpr ⟨hint_left, hint_right⟩

/-- **Tricomi Weighted $L^q(-1, 1)$ Regularity Theorem**: for every `χ ∈ L²((-1, 1); ℝ)`, letting
`f(τ) = 1_{(-1, 1)}(τ) * ((1 - τ²)^{1/2} * χ(τ))`, the weighted Hilbert transform
`s ↦ (1 - s²)^{-1/2} * Re(H(f)(s))` belongs to `L^q((-1, 1); ℝ)` for every `1 < q < 4 / 3`. -/
theorem memLp_tricomiWeightedHilbert_of_memLp_two {χ : ℝ → ℝ}
    (hχ : MemLp χ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 4 / 3) :
    MemLp (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹ *
      (hilbertTransform ((tricomiInputMemLp hχ).toLp _) s).re)
      (ENNReal.ofReal q) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := (tricomiInputMemLp hχ).toLp _
  let w₁ : ℝ → ℝ≥0∞ := fun x ↦ realPowerWeight (-1 / 2) (x + 1)
  let w₂ : ℝ → ℝ≥0∞ := fun x ↦ realPowerWeight (-1 / 2) (x - 1)
  have hw₁ : IsMuckenhouptWeight (volume : Measure ℝ) 2 w₁ :=
    isMuckenhouptWeight_realPowerWeight_add one_lt_two (by norm_num) (by norm_num) 1
  have hw₂ : IsMuckenhouptWeight (volume : Measure ℝ) 2 w₂ := by
    simpa only [w₂, sub_eq_add_neg] using
      isMuckenhouptWeight_realPowerWeight_add one_lt_two (by norm_num) (by norm_num) (-1)
  obtain ⟨C, hC⟩ := hilbertTransform_weighted_A2_bound
  have h_out_fin : ∀ (w : ℝ → ℝ≥0∞), IsMuckenhouptWeight (volume : Measure ℝ) 2 w →
      ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) * w x < ∞ →
      ∫⁻ x, ‖hilbertTransform F x‖ₑ ^ (2 : ℝ) * w x < ∞ := by
    intro w hw hFin
    have hb := hC w hw F
    have hκ : muckenhouptConst (volume : Measure ℝ) 2 w < ∞ :=
      (isMuckenhouptWeight_iff.mp hw).2.2
    have hrhs : (C : ℝ≥0∞) * muckenhouptConst (volume : Measure ℝ) 2 w *
        (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) < ∞ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hκ)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hFin.ne)
    have hlhs := hb.trans_lt hrhs
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlhs
    exact lt_irrefl ∞ hlhs
  have hHw₁ : ∫⁻ x, ‖hilbertTransform F x‖ₑ ^ (2 : ℝ) * w₁ x < ∞ :=
    h_out_fin w₁ hw₁
      (tricomi_weighted_input_lintegral_lt_top hχ (tricomiInputMemLp hχ) (Or.inl rfl))
  have hHw₂ : ∫⁻ x, ‖hilbertTransform F x‖ₑ ^ (2 : ℝ) * w₂ x < ∞ := by
    refine h_out_fin w₂ hw₂ ?_
    have heq : (fun x : ℝ ↦ ‖F x‖ₑ ^ (2 : ℝ) * w₂ x) =
        fun x : ℝ ↦ ‖F x‖ₑ ^ (2 : ℝ) * realPowerWeight (-1 / 2) (x + -1) := by
      ext x; simp [w₂, sub_eq_add_neg]
    rw [heq]
    exact tricomi_weighted_input_lintegral_lt_top hχ (tricomiInputMemLp hχ) (Or.inr rfl)
  have hjacobi : ∫⁻ s in Set.Ioo (-1 : ℝ) 1,
      ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 - s ^ 2) ^ (-1 / 2 : ℝ)) < ∞ := by
    have hpt : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 - s ^ 2) ^ (-1 / 2 : ℝ)) ≤
          ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * w₁ s + ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * w₂ s := by
      intro s hs
      rw [← mul_add]
      refine mul_le_mul_right ?_ _
      have h1p : 0 < s + 1 := by linarith [hs.1]
      have h1m : 0 < 1 - s := by linarith [hs.2]
      have hfac : 1 - s ^ 2 = (s + 1) * (1 - s) := by ring
      dsimp [w₁, w₂]
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_pos h1p,
        show |s - 1| = 1 - s by rw [abs_of_neg (by linarith [hs.2])]; ring,
        ENNReal.ofReal_rpow_of_pos h1p, ENNReal.ofReal_rpow_of_pos h1m,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hfac, Real.mul_rpow h1p.le h1m.le]
      rcases le_or_gt s 0 with hs0 | hs0
      · have hle1 : (1 - s) ^ (-1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        nlinarith [Real.rpow_nonneg h1p.le (-1 / 2 : ℝ), Real.rpow_nonneg h1m.le (-1 / 2 : ℝ)]
      · have hle1 : (s + 1) ^ (-1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        nlinarith [Real.rpow_nonneg h1p.le (-1 / 2 : ℝ), Real.rpow_nonneg h1m.le (-1 / 2 : ℝ)]
    have hmeas1 : AEMeasurable (fun s : ℝ ↦ ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * w₁ s)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      (((Lp.aestronglyMeasurable (hilbertTransform F)).eNorm.pow_const _).mul
        ((measurable_realPowerWeight (-1 / 2)).comp
          (measurable_id.add measurable_const)).aemeasurable).restrict
    calc ∫⁻ s in Set.Ioo (-1 : ℝ) 1,
            ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 - s ^ 2) ^ (-1 / 2 : ℝ))
        ≤ ∫⁻ s in Set.Ioo (-1 : ℝ) 1,
            (‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * w₁ s + ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * w₂ s) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = (∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * w₁ s) +
            (∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * w₂ s) :=
          lintegral_add_left' hmeas1 _
      _ < ∞ :=
          ENNReal.add_lt_top.mpr ⟨(setLIntegral_le_lintegral _ _).trans_lt hHw₁,
            (setLIntegral_le_lintegral _ _).trans_lt hHw₂⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have h2q_pos : 0 < 2 - q := by linarith
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹ * (hilbertTransform F s).re)
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ((by fun_prop : Measurable fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹).aestronglyMeasurable).mul
      (Complex.continuous_re.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (hilbertTransform F)).restrict)
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  let r₁ : ℝ := 2 / q
  let r₂ : ℝ := 2 / (2 - q)
  have hconj : r₁.HolderConjugate r₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [r₁]; rw [one_lt_div hq_pos]; linarith
    · dsimp [r₁, r₂]; field_simp [hq_pos.ne', h2q_pos.ne']; ring
  let A : ℝ → ℝ≥0∞ := fun s ↦
    (‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 - s ^ 2) ^ (-1 / 2 : ℝ))) ^ (q / 2)
  let B : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-q / 4))
  have hA_meas : AEMeasurable A (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (((Lp.aestronglyMeasurable (hilbertTransform F)).eNorm.pow_const _).mul
      (by fun_prop : Measurable fun s : ℝ ↦
        ENNReal.ofReal ((1 - s ^ 2) ^ (-1 / 2 : ℝ))).aemeasurable).pow_const _ |>.restrict
  have hB_meas : AEMeasurable B (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-q / 4))).aemeasurable
  have hpt_AB : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      ‖(Real.sqrt (1 - s ^ 2))⁻¹ * (hilbertTransform F s).re‖ₑ ^ q ≤ A s * B s := by
    intro s hs
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hprod_le : ‖(Real.sqrt (1 - s ^ 2))⁻¹ * (hilbertTransform F s).re‖ₑ ≤
        ‖hilbertTransform F s‖ₑ * ENNReal.ofReal ((1 - s ^ 2) ^ (-1 / 2 : ℝ)) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_comm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1s.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]
      exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Real.rpow_nonneg h1s.le _)
    have hpow_le := ENNReal.rpow_le_rpow hprod_le hq_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le] at hpow_le
    refine hpow_le.trans_eq ?_
    dsimp [A, B]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (q / 2) = q by ring, mul_assoc,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h1s (-1 / 2 : ℝ)) (p := q),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h1s (-1 / 2 : ℝ)) (p := q / 2),
      ← Real.rpow_mul h1s.le, ← Real.rpow_mul h1s.le,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h1s]
    congr 3; ring
  have hA_fin : (∫⁻ s in Set.Ioo (-1 : ℝ) 1, A s ^ r₁) ^ (1 / r₁) < ∞ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    have heq : (fun s : ℝ ↦ A s ^ r₁) = fun s : ℝ ↦
        ‖hilbertTransform F s‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 - s ^ 2) ^ (-1 / 2 : ℝ)) := by
      ext s; dsimp [A, r₁]
      rw [← ENNReal.rpow_mul, show q / 2 * (2 / q) = 1 by field_simp [hq_pos.ne'],
        ENNReal.rpow_one]
    rwa [heq]
  have hB_fin : (∫⁻ s in Set.Ioo (-1 : ℝ) 1, B s ^ r₂) ^ (1 / r₂) < ∞ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    let α : ℝ := -q / (2 * (2 - q))
    have hα_gt : -1 < α := by dsimp [α]; rw [lt_div_iff₀ (by positivity)]; linarith
    have hα_neg : α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hB_eq : ∫⁻ s in Set.Ioo (-1 : ℝ) 1, B s ^ r₂ =
        ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ α) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hgt : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      dsimp [B, r₂, α]
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hgt _), ← Real.rpow_mul hgt.le]
      congr 2; field_simp [h2q_pos.ne']; ring
    rw [hB_eq]; exact lintegral_one_sub_sq_rpow_Ioo_lt_top hα_gt hα_neg
  calc ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖(Real.sqrt (1 - s ^ 2))⁻¹ * (hilbertTransform F s).re‖ₑ ^ q
      ≤ ∫⁻ s in Set.Ioo (-1 : ℝ) 1, A s * B s := setLIntegral_mono' measurableSet_Ioo hpt_AB
    _ ≤ (∫⁻ s in Set.Ioo (-1 : ℝ) 1, A s ^ r₁) ^ (1 / r₁) *
          (∫⁻ s in Set.Ioo (-1 : ℝ) 1, B s ^ r₂) ^ (1 / r₂) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hconj hA_meas hB_meas
    _ < ∞ := ENNReal.mul_lt_top hA_fin hB_fin

/-- The Tricomi weighted Hilbert transform `s ↦ (1 - s²)^{-1/2} * Re(H(f)(s))` in `L^q((-1, 1); ℝ)`
for `χ ∈ L²((-1, 1); ℝ)` and `1 < q < 4 / 3`. -/
noncomputable def tricomiWeightedHilbertLp (χ : ℝ → ℝ)
    (hχ : MemLp χ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (q : ℝ) (hq1 : 1 < q) (hq2 : q < 4 / 3) :
    Lp ℝ (ENNReal.ofReal q) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  (memLp_tricomiWeightedHilbert_of_memLp_two hχ hq1 hq2).toLp _

/-- Definitional unfolding of `MeasureTheory.tricomiWeightedHilbertLp`. -/
theorem tricomiWeightedHilbertLp_def (χ : ℝ → ℝ)
    (hχ : MemLp χ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (q : ℝ) (hq1 : 1 < q) (hq2 : q < 4 / 3) :
    tricomiWeightedHilbertLp χ hχ q hq1 hq2 =
      (memLp_tricomiWeightedHilbert_of_memLp_two hχ hq1 hq2).toLp _ := rfl

/-- Almost-everywhere representative of `tricomiWeightedHilbertLp χ hχ q hq1 hq2` on `(-1, 1)`. -/
theorem coeFn_tricomiWeightedHilbertLp (χ : ℝ → ℝ)
    (hχ : MemLp χ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (q : ℝ) (hq1 : 1 < q) (hq2 : q < 4 / 3) :
    (tricomiWeightedHilbertLp χ hχ q hq1 hq2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹ *
        (hilbertTransform ((tricomiInputMemLp hχ).toLp _) s).re :=
  (memLp_tricomiWeightedHilbert_of_memLp_two hχ hq1 hq2).coeFn_toLp

/-- Non-degenerate witness on `(-1, 1)`: for `χ ≡ 1` in `L²((-1, 1); ℝ)` and `q = 5 / 4`,
`tricomiWeightedHilbertLp` is well-defined in `L^{5/4}((-1, 1); ℝ)`. -/
noncomputable def tricomiWeightedHilbertLpConstOne :
    Lp ℝ (ENNReal.ofReal (5 / 4 : ℝ)) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  tricomiWeightedHilbertLp (fun _ : ℝ ↦ (1 : ℝ)) (memLp_const (1 : ℝ)) (5 / 4 : ℝ)
    (by norm_num) (by norm_num)

end TricomiWeightedLp
end MeasureTheory
