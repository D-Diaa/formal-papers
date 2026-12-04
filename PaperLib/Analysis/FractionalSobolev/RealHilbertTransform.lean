module

public import PaperLib.Analysis.FractionalSobolev.MixedOperator
public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import PaperLib.Analysis.Sobolev.RealLineH2
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Real-Valued Hilbert Transform, Half-Laplacian on `H¹(ℝ)`, and Schur's Test

This module develops the real-valued `L²(ℝ)` Hilbert transform, its isometric lift to whole-line
Sobolev spaces `W^{k,2}(ℝ)`, the one-dimensional half-Laplacian `(-Δ)^{1/2} = H ∘ ∂_x` bridging
`W1p` (`H¹(ℝ)`) with `RealFracSobolev ℝ (1 / 2)` (`H^{1/2}(ℝ)`), and the universe-polymorphic
bilinear `L²` Schur test on `σ`-finite product measure spaces.

## Main declarations

* `MeasureTheory.realHilbertTransform`, `MeasureTheory.realHilbertTransformCLM`: isometric
  equivalence `H : L²(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)` with Fourier symbol `-i sgn(ξ)`, anti-involution `H² = -id`,
  skew-adjointness, off-support kernel `(π(x - y))⁻¹`, and translation/dilation/reflection laws.
* `MeasureTheory.wkpHilbertTransform`: isometric Sobolev lift `W^{k,2}(ℝ) →L[ℝ] W^{k,2}(ℝ)`
  commuting with weak spatial differentiation.
* `MeasureTheory.fracDerivOne1D`: the 1D fractional derivative `H ∘ ∂_x : H¹(ℝ) →L[ℝ] L²(ℝ)` with
  Fourier symbol `2π|ξ|` and exact `H^{1/2}(ℝ)` Dirichlet-form pairing.
* `MeasureTheory.abs_integral_bilin_le_of_lintegral_schur`,
  `MeasureTheory.abs_integral_bilin_le_of_schur`: universe-polymorphic bilinear `L²` Schur test.
-/

public section
noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

local instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Real-Valued `L²(ℝ)` Hilbert Transform, Symmetries, and `W^{k,2}(ℝ)` Lift -/

section RealHilbertTransform

private def fourierRealCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ

private lemma fourierRealCLM_apply (h : Lp ℂ 2 (volume : Measure ℝ)) : fourierRealCLM h = 𝓕 h := rfl

private def negLpCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : ℝ → ℝ)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap.restrictScalars ℝ

private lemma coeFn_negLpCLM (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (negLpCLM h : ℝ → ℂ) =ᵐ[volume] fun x ↦ h (-x) :=
  Lp.coeFn_compMeasurePreserving h (Measure.measurePreserving_neg volume)

private lemma ae_comp_smul_real {α : Type*} {c : ℝ} (hc : c ≠ 0) {f g : ℝ → α}
    (h : f =ᵐ[volume] g) : (fun x : ℝ ↦ f (c • x)) =ᵐ[volume] fun x : ℝ ↦ g (c • x) :=
  (QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul c)
    (Measure.map_addHaar_smul volume hc).le).ae_eq_comp h

private lemma ae_comp_neg_real {α : Type*} {f g : ℝ → α} (h : f =ᵐ[volume] g) :
    (fun x : ℝ ↦ f (-x)) =ᵐ[volume] fun x : ℝ ↦ g (-x) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h

private lemma clm_eq_of_schwartz_ae
    {A B : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ φ : 𝓢(ℝ, ℂ), (A (φ.toLp 2) : ℝ → ℂ) =ᵐ[volume] (B (φ.toLp 2) : ℝ → ℂ))
    (f : Lp ℂ 2 (volume : Measure ℝ)) : A f = B f :=
  DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq A.continuous B.continuous) fun φ ↦ Lp.ext (h φ)

private lemma coeFn_fourier_of_integrable {v : Lp ℂ 2 (volume : Measure ℝ)} {g : ℝ → ℂ}
    (hg : Integrable g volume) (hvg : (v : ℝ → ℂ) =ᵐ[volume] g) :
    ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 g := by
  have hloc : LocallyIntegrable (𝓕 g) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hg).locallyIntegrable
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 v) hloc fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq v, Lp.fourier_toTemperedDistribution_apply v hg hvg φ]

private lemma coeFn_fourier_schwartz_toLp (φ : 𝓢(ℝ, ℂ)) :
    ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (𝓕 φ : 𝓢(ℝ, ℂ)) ξ := by
  rw [SchwartzMap.toLp_fourier_eq]; exact (𝓕 φ : 𝓢(ℝ, ℂ)).coeFn_toLp 2 volume

private lemma rieszSymbol_real_one (ξ : ℝ) :
    rieszSymbol (1 : ℝ) ξ = -Complex.I * ((ξ / |ξ| : ℝ) : ℂ) := by
  rw [rieszSymbol_apply]; simp [RCLike.inner_apply, Real.norm_eq_abs]

private lemma rieszSymbol_real_one_neg (ξ : ℝ) :
    rieszSymbol (1 : ℝ) (-ξ) = -rieszSymbol (1 : ℝ) ξ := by
  rw [rieszSymbol_real_one, rieszSymbol_real_one, abs_neg, neg_div, Complex.ofReal_neg, mul_neg]

private lemma rieszSymbol_real_one_hermitian :
    (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (rieszSymbol (1 : ℝ) ξ) :=
  .of_forall fun ξ ↦ by dsimp only; rw [rieszSymbol_real_one_neg, star_rieszSymbol]

private lemma rieszSymbol_real_one_bound : ∀ᵐ ξ ∂(volume : Measure ℝ),
    ‖rieszSymbol (1 : ℝ) ξ‖ ≤ 1 * (1 + (2 * Real.pi * ξ) ^ 2) ^ (((0 : ℤ) : ℝ) / 2) :=
  .of_forall fun ξ ↦ by simpa using norm_rieszSymbol_le (1 : ℝ) ξ

/-- Lift of the real Hilbert transform to `W^{k,2}(ℝ)` with Fourier symbol `-i sgn(ξ)`. -/
def wkpHilbertTransform (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
  wkpFourierMultiplier (d := 0) (by omega) (measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable
    rieszSymbol_real_one_hermitian zero_le_one rieszSymbol_real_one_bound

/-- Fourier symbol characterization of `wkpHilbertTransform` on `W^{k,2}(ℝ)`. -/
theorem wkpFourier1D_wkpHilbertTransform_ae (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D k (wkpHilbertTransform k u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ rieszSymbol (1 : ℝ) ξ * wkpFourier1D k u ξ :=
  wkpFourier1D_wkpFourierMultiplier_ae (d := 0) (by omega)
    (measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable
    rieszSymbol_real_one_hermitian zero_le_one rieszSymbol_real_one_bound u

private lemma coeFn_fourier_hilbertTransform (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ((𝓕 (hilbertTransform h) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ rieszSymbol (1 : ℝ) ξ • (𝓕 h : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  rw [hilbertTransform_def, fourier_rieszTransform]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (rieszSymbolLp (1 : ℝ)) (𝓕 h),
    coeFn_rieszSymbolLp (1 : ℝ)] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2]

private lemma norm_ofReal_compLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx]

private lemma re_compLp_ofReal_compLp (u : Lp ℝ 2 (volume : Measure ℝ)) :
    Complex.reCLM.compLp (Complex.ofRealCLM.compLp u) = u := Lp.ext <| by
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp u),
    Complex.ofRealCLM.coeFn_compLp u] with x h1 h2
  rw [h1, h2, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]

private lemma eq_of_ofReal_compLp_eq {f g : Lp ℝ 2 (volume : Measure ℝ)}
    (h : Complex.ofRealCLM.compLp f = Complex.ofRealCLM.compLp g) : f = g := by
  rw [← re_compLp_ofReal_compLp f, ← re_compLp_ofReal_compLp g, h]

private def realHilbertTransformAux :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (Complex.reCLM.compLpL 2 (volume : Measure ℝ)).comp
    ((hilbertTransform.restrictScalars ℝ).comp (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)))

private lemma ofReal_realHilbertTransformAux (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Complex.ofRealCLM.compLp (realHilbertTransformAux f) =
      hilbertTransform (Complex.ofRealCLM.compLp f) := by
  let u0 : Wkp (volume : Measure ℝ) ⊤ 2 0 :=
    (castLpₗᵢ (𝕜 := ℝ) (by simp : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) =
      volume)).symm f
  have hu0 : wkpValue1D 0 u0 = f := by
    rw [wkpValue1D_def, Wkp.value_zero]; exact LinearIsometryEquiv.apply_symm_apply _ f
  have hreal : Complex.ofRealCLM.compLp (wkpValue1D 0 (wkpHilbertTransform 0 u0)) =
      hilbertTransform (Complex.ofRealCLM.compLp f) := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective; apply Lp.ext
    have hL := wkpFourier1D_wkpHilbertTransform_ae 0 u0
    rw [wkpFourier1D_def, wkpFourier1D_def, hu0] at hL
    filter_upwards [hL, coeFn_fourier_hilbertTransform (Complex.ofRealCLM.compLp f)] with ξ h1 h2
    exact h1.trans (h2.trans (smul_eq_mul _ _)).symm
  have hre : realHilbertTransformAux f = wkpValue1D 0 (wkpHilbertTransform 0 u0) := by
    change Complex.reCLM.compLp (hilbertTransform (Complex.ofRealCLM.compLp f)) = _
    rw [← hreal, re_compLp_ofReal_compLp]
  rw [hre, hreal]

private lemma realHilbertTransformAux_comp_self (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realHilbertTransformAux (realHilbertTransformAux f) = -f := by
  apply eq_of_ofReal_compLp_eq
  rw [ofReal_realHilbertTransformAux, ofReal_realHilbertTransformAux,
    show hilbertTransform (hilbertTransform (Complex.ofRealCLM.compLp f)) =
      (hilbertTransform ∘L hilbertTransform) (Complex.ofRealCLM.compLp f) from rfl,
    hilbertTransform_comp_hilbertTransform, neg_apply, ContinuousLinearMap.id_apply]
  exact (map_neg (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)) f).symm

private lemma norm_realHilbertTransformAux (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖realHilbertTransformAux f‖ = ‖f‖ := by
  rw [← norm_ofReal_compLp (realHilbertTransformAux f), ofReal_realHilbertTransformAux,
    norm_hilbertTransform_apply, norm_ofReal_compLp]

/-- The **real-valued Hilbert transform** `H : L²(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)` on `Lp ℝ 2 volume`,
characterized on the Fourier side by `-i sgn(ξ)` and off compact supports by `(π (x - y))⁻¹`. -/
def realHilbertTransform : Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun := realHilbertTransformAux
  invFun := -realHilbertTransformAux
  left_inv f := by simp [realHilbertTransformAux_comp_self]
  right_inv f := by simp [realHilbertTransformAux_comp_self]
  map_add' := map_add realHilbertTransformAux
  map_smul' := map_smul realHilbertTransformAux
  norm_map' := norm_realHilbertTransformAux

/-- Continuous linear map wrapper `L²(ℝ) →L[ℝ] L²(ℝ)` for `MeasureTheory.realHilbertTransform`. -/
def realHilbertTransformCLM : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  realHilbertTransform.toLinearIsometry.toContinuousLinearMap

@[simp] theorem realHilbertTransformCLM_apply (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realHilbertTransformCLM f = realHilbertTransform f := by rfl

/-- Complexifying `realHilbertTransform f` yields `hilbertTransform` of the complexification. -/
theorem ofReal_realHilbertTransform (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Complex.ofRealCLM.compLp (realHilbertTransform f) =
      hilbertTransform (Complex.ofRealCLM.compLp f) := ofReal_realHilbertTransformAux f

/-- Fourier multiplier formula `𝓕(H f)(ξ) = (-i ξ / |ξ|) • 𝓕f(ξ)` almost everywhere on `ℝ`. -/
theorem fourier_realHilbertTransform_ae (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (FourierTransform.fourier (Complex.ofRealCLM.compLp (realHilbertTransform f)) :
      Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (-Complex.I * ((ξ / |ξ| : ℝ) : ℂ)) •
        (FourierTransform.fourier (Complex.ofRealCLM.compLp f) :
          Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  rw [ofReal_realHilbertTransform]
  exact (coeFn_fourier_hilbertTransform (Complex.ofRealCLM.compLp f)).mono fun ξ hξ ↦ by
    dsimp only at hξ ⊢; rw [hξ, rieszSymbol_real_one]

/-- Anti-involution identity `H(H f) = -f` on `L²(ℝ)`. -/
@[simp] theorem realHilbertTransform_realHilbertTransform (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realHilbertTransform (realHilbertTransform f) = -f := realHilbertTransformAux_comp_self f

@[simp] theorem realHilbertTransform_symm_apply (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realHilbertTransform.symm f = -realHilbertTransform f := by rfl

/-- Skew-adjointness of the real Hilbert transform: `⟪H f, g⟫_ℝ = -⟪f, H g⟫_ℝ`. -/
theorem inner_realHilbertTransform_left (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (realHilbertTransform f) g = -inner ℝ f (realHilbertTransform g) := by
  have h := realHilbertTransform.inner_map_map f (realHilbertTransform g)
  rw [realHilbertTransform_realHilbertTransform, inner_neg_right] at h; linarith

/-- Every `f ∈ L²(ℝ)` is orthogonal to its Hilbert transform: `⟪H f, f⟫_ℝ = 0`. -/
@[simp] theorem inner_realHilbertTransform_self (f : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (realHilbertTransform f) f = 0 := by
  have h := inner_realHilbertTransform_left f f; rw [real_inner_comm] at h ⊢; linarith

/-- Off-support singular integral formula: if `f ∈ L²(ℝ)` vanishes a.e. outside a compact set `s`,
then `H f (x) = ∫ y, (π (x - y))⁻¹ f(y)` for almost every `x ∉ s`. -/
theorem ae_realHilbertTransform_eq_integral (f : Lp ℝ 2 (volume : Measure ℝ)) {s : Set ℝ}
    (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → realHilbertTransform f x = ∫ y, (Real.pi * (x - y))⁻¹ * f y := by
  set fC := Complex.ofRealCLM.compLp f
  have hfC : ∀ᵐ x, x ∉ s → fC x = 0 := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f, hf] with x hx hfx hxs
    rw [hx, Complex.ofRealCLM_apply, hfx hxs, Complex.ofReal_zero]
  filter_upwards [ae_hilbertTransform_eq_integral fC hs hfC,
    Complex.ofRealCLM.coeFn_compLp (realHilbertTransform f),
    EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ))
      (ofReal_realHilbertTransform f))] with x hx hcoe heq hxs
  apply Complex.ofReal_injective
  have h1 : ((realHilbertTransform f x : ℝ) : ℂ) = hilbertTransform fC x := by
    rw [← Complex.ofRealCLM_apply, ← hcoe]; exact heq
  rw [h1, hx hxs]
  refine (integral_congr_ae ((Complex.ofRealCLM.coeFn_compLp f).mono fun y hy ↦ ?_)).trans
    integral_ofReal
  rw [hy, Complex.ofRealCLM_apply, Complex.real_smul]; push_cast; rfl

private lemma fourier_negLpCLM (h : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (negLpCLM h) = negLpCLM (𝓕 h) := by
  refine clm_eq_of_schwartz_ae (A := fourierRealCLM.comp negLpCLM)
    (B := negLpCLM.comp fourierRealCLM) (fun φ ↦ ?_) h
  simp only [ContinuousLinearMap.comp_apply, fourierRealCLM_apply]
  have hφ_neg : (negLpCLM (φ.toLp 2) : ℝ → ℂ) =ᵐ[volume] fun x ↦ φ (-x) :=
    (coeFn_negLpCLM (φ.toLp 2)).trans
      (ae_comp_neg_real (φ.coeFn_toLp 2 volume : (φ.toLp 2 volume : ℝ → ℂ) =ᵐ[volume] ⇑φ))
  filter_upwards [coeFn_fourier_of_integrable φ.integrable.comp_neg hφ_neg,
    coeFn_negLpCLM (𝓕 (φ.toLp 2)), ae_comp_neg_real (coeFn_fourier_schwartz_toLp φ)]
    with ξ h1 h2 h3
  rw [h1, h2, h3]; exact Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (φ : ℝ → ℂ) ξ

private lemma fourier_comp_add_right_real (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ f (t + a)) ξ = (Real.fourierChar (a * ξ) : ℂ) * 𝓕 f ξ := by
  rw [Real.fourier_eq, Real.fourier_eq,
    ← MeasureTheory.integral_add_right_eq_self (fun y : ℝ ↦ Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y) a,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change Real.fourierChar (-⟪x, ξ⟫_ℝ) • f (x + a) =
    (Real.fourierChar (a * ξ) : ℂ) * (Real.fourierChar (-⟪x + a, ξ⟫_ℝ) • f (x + a))
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
    ← Real.fourierChar.map_add_eq_mul]
  congr 3; simp [RCLike.inner_apply]; ring

private lemma fourier_translateLp_ae (a : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ((𝓕 (Measure.translateLp volume 2 a h) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.fourierChar (a * ξ) : ℂ) * (𝓕 h : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  have hm_mem : MemLp (fun ξ : ℝ ↦ (Real.fourierChar (a * ξ) : ℂ)) ∞ volume :=
    memLp_top_of_bound (by fun_prop) 1 (.of_forall fun ξ ↦ by simp)
  let mLp : Lp ℂ ∞ (volume : Measure ℝ) := hm_mem.toLp _
  have hop : 𝓕 (Measure.translateLp volume 2 a h) = mLp • 𝓕 h := by
    rw [← Lp.fourier_fourierMultiplierCLM mLp h]
    let A : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
      fourierRealCLM.comp (Measure.translateLp volume 2 a).toLinearIsometry.toContinuousLinearMap
    let B : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
      fourierRealCLM.comp ((Lp.fourierMultiplierCLM ℂ mLp).restrictScalars ℝ)
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) h
      (isClosed_eq A.continuous B.continuous) fun φ ↦ ?_
    let u : Lp ℂ 2 (volume : Measure ℝ) := φ.toLp 2 volume
    refine (?_ : 𝓕 (Measure.translateLp volume 2 a u) = mLp • 𝓕 u).trans
      (Lp.fourier_fourierMultiplierCLM mLp u).symm
    apply Lp.ext
    have htr_ae : (Measure.translateLp volume 2 a u : ℝ → ℂ) =ᵐ[volume] fun x ↦ φ (x + a) :=
      (Measure.coeFn_translateLp a u).trans
        ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2 volume : (u : ℝ → ℂ) =ᵐ[volume] ⇑φ))
    filter_upwards [coeFn_fourier_of_integrable (φ.integrable.comp_add_right a) htr_ae,
      Lp.coeFn_lpSMul (r := 2) mLp (𝓕 u), hm_mem.coeFn_toLp,
      coeFn_fourier_schwartz_toLp φ] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply', h3, h4, smul_eq_mul]
    exact fourier_comp_add_right_real a (φ : ℝ → ℂ) ξ
  rw [hop]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) mLp (𝓕 h), hm_mem.coeFn_toLp] with ξ ha hb
  rw [ha, Pi.smul_apply', hb, smul_eq_mul]

/-- **Translation invariance** of `realHilbertTransform`: `H (τ_a f) = τ_a (H f)`. -/
theorem realHilbertTransform_translateLp (a : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realHilbertTransform (Measure.translateLp volume 2 a f) =
      Measure.translateLp volume 2 a (realHilbertTransform f) := by
  have hofReal : ∀ g : Lp ℝ 2 (volume : Measure ℝ),
      Complex.ofRealCLM.compLp (Measure.translateLp volume 2 a g) =
        Measure.translateLp volume 2 a (Complex.ofRealCLM.compLp g) := fun g ↦ Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Measure.translateLp volume 2 a g),
      Measure.coeFn_translateLp a g, Measure.coeFn_translateLp a (Complex.ofRealCLM.compLp g),
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
        (Complex.ofRealCLM.coeFn_compLp g)] with x h1 h2 h3 h4
    rw [h1, h2, h3]; exact h4.symm
  apply eq_of_ofReal_compLp_eq
  rw [ofReal_realHilbertTransform, hofReal, hofReal, ofReal_realHilbertTransform]
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  set fC := Complex.ofRealCLM.compLp f
  change 𝓕 (hilbertTransform (Measure.translateLp volume 2 a fC)) =
    𝓕 (Measure.translateLp volume 2 a (hilbertTransform fC))
  apply Lp.ext
  filter_upwards [coeFn_fourier_hilbertTransform (Measure.translateLp volume 2 a fC),
    fourier_translateLp_ae a fC, fourier_translateLp_ae a (hilbertTransform fC),
    coeFn_fourier_hilbertTransform fC] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, smul_eq_mul]; ring

private lemma fourier_dilateLp {c : ℝ} (hc : 0 < c) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (Measure.dilateLp volume 2 c hc h) =
      Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) (𝓕 h) := by
  let DL : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Measure.dilateLp volume 2 c hc).toLinearIsometry.toContinuousLinearMap
  let DR : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc)).toLinearIsometry.toContinuousLinearMap
  refine clm_eq_of_schwartz_ae (A := fourierRealCLM.comp DL) (B := DR.comp fourierRealCLM)
    (fun φ ↦ ?_) h
  simp only [ContinuousLinearMap.comp_apply, fourierRealCLM_apply]
  have h_int : Integrable (fun x : ℝ ↦ c ^ (-(1 / 2 : ℝ)) • (φ (c⁻¹ • x) : ℂ)) volume :=
    (φ.integrable.comp_smul (inv_ne_zero hc.ne')).smul (c ^ (-(1 / 2 : ℝ)))
  have hcoe_dl : (DL (φ.toLp 2) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ c ^ (-(1 / 2 : ℝ)) • (φ (c⁻¹ • x) : ℂ) := by
    filter_upwards [Measure.coeFn_dilateLp hc (φ.toLp 2), ae_comp_smul_real (inv_ne_zero hc.ne')
      (φ.coeFn_toLp 2 volume : (φ.toLp 2 volume : ℝ → ℂ) =ᵐ[volume] ⇑φ)] with x h1 h2
    simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat] at h1
    exact h1.trans (congrArg _ h2)
  filter_upwards [coeFn_fourier_of_integrable h_int hcoe_dl,
    Measure.coeFn_dilateLp (inv_pos.2 hc) (𝓕 (φ.toLp 2)),
    ae_comp_smul_real hc.ne' (coeFn_fourier_schwartz_toLp φ)] with ξ h1 h2 h3
  simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, inv_inv] at h2
  change ((𝓕 (DL (φ.toLp 2)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ =
    ((Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) (𝓕 (φ.toLp 2)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ
  rw [h1, h2, h3]
  have hsmul : 𝓕 (fun x : ℝ ↦ c ^ (-(1 / 2 : ℝ)) • (φ (c⁻¹ • x) : ℂ)) ξ =
      c ^ (-(1 / 2 : ℝ)) • 𝓕 (fun x : ℝ ↦ (φ (c⁻¹ • x) : ℂ)) ξ := by
    simp only [Real.fourier_eq, Complex.real_smul]; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [Circle.smul_def]; ring)
  rw [hsmul, TauCeti.fourier_comp_smul (φ : ℝ → ℂ) c⁻¹ ξ]
  simp only [Module.finrank_self, pow_one, inv_inv, abs_inv, abs_of_pos hc, smul_smul]
  congr 1; rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_neg]
  conv_lhs => enter [2]; rw [← Real.rpow_one c]
  rw [← Real.rpow_add hc]; norm_num

/-- **Positive dilation invariance** of `realHilbertTransform`: `H (D_c f) = D_c (H f)` (`c > 0`),
where `D_c = Measure.dilateLp volume 2 c hc` is the isometric `L²(ℝ)` dilation. -/
theorem realHilbertTransform_dilateLp {c : ℝ} (hc : 0 < c) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realHilbertTransform (Measure.dilateLp volume 2 c hc f) =
      Measure.dilateLp volume 2 c hc (realHilbertTransform f) := by
  have hofReal : ∀ g : Lp ℝ 2 (volume : Measure ℝ),
      Complex.ofRealCLM.compLp (Measure.dilateLp volume 2 c hc g) =
        Measure.dilateLp volume 2 c hc (Complex.ofRealCLM.compLp g) := fun g ↦ Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Measure.dilateLp volume 2 c hc g),
      Measure.coeFn_dilateLp hc g, Measure.coeFn_dilateLp hc (Complex.ofRealCLM.compLp g),
      ae_comp_smul_real (inv_ne_zero hc.ne') (Complex.ofRealCLM.coeFn_compLp g)]
      with x h1 h2 h3 h4
    rw [h1, Complex.ofRealCLM_apply, h2, h3, h4, Complex.ofRealCLM_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul]
  apply eq_of_ofReal_compLp_eq
  rw [ofReal_realHilbertTransform, hofReal, hofReal, ofReal_realHilbertTransform]
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  set fC := Complex.ofRealCLM.compLp f
  change 𝓕 (hilbertTransform (Measure.dilateLp volume 2 c hc fC)) =
    𝓕 (Measure.dilateLp volume 2 c hc (hilbertTransform fC))
  rw [fourier_dilateLp hc]; apply Lp.ext
  filter_upwards [coeFn_fourier_hilbertTransform (Measure.dilateLp volume 2 c hc fC),
    EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) (fourier_dilateLp hc fC)),
    Measure.coeFn_dilateLp (inv_pos.2 hc) (𝓕 fC),
    Measure.coeFn_dilateLp (inv_pos.2 hc) (𝓕 (hilbertTransform fC)),
    ae_comp_smul_real hc.ne' (coeFn_fourier_hilbertTransform fC)] with ξ h1 h2 h3 h4 h5
  simp only [inv_inv] at h3 h4; rw [h1, h2, h3, h4, h5, rieszSymbol_smul_right hc, smul_comm]

/-- Pointwise a.e. positive scaling invariance: if `c > 0` and `fc(x) = f(c x)` a.e., then
`(H fc)(x) = (H f)(c x)` almost everywhere. -/
theorem ae_realHilbertTransform_comp_mul {c : ℝ} (hc : 0 < c)
    (f fc : Lp ℝ 2 (volume : Measure ℝ)) (hfc : (fc : ℝ → ℝ) =ᵐ[volume] fun x ↦ f (c * x)) :
    (realHilbertTransform fc : ℝ → ℝ) =ᵐ[volume] fun x ↦ realHilbertTransform f (c * x) := by
  have hscale : ∀ g : Lp ℝ 2 (volume : Measure ℝ),
      ((c ^ (-(1 / 2 : ℝ)) • Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) g :
        Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] fun x ↦ g (c * x) := fun g ↦ by
    filter_upwards [Lp.coeFn_smul (c ^ (-(1 / 2 : ℝ)))
      (Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) g), Measure.coeFn_dilateLp (inv_pos.2 hc) g]
      with x h1 h2
    simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, inv_inv] at h2
    rw [h1, Pi.smul_apply, h2, smul_smul, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
      neg_neg, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_smul, smul_eq_mul]
  rw [Lp.ext (hfc.trans (hscale f).symm), map_smul, realHilbertTransform_dilateLp]
  exact hscale (realHilbertTransform f)

/-- **Reflection anti-commutation**: precomposing with `x ↦ -x` negates `realHilbertTransform`. -/
theorem realHilbertTransform_compMeasurePreserving_neg (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realHilbertTransform (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f)
      = -Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume)
          (realHilbertTransform f) := by
  have hofReal : ∀ g : Lp ℝ 2 (volume : Measure ℝ),
      Complex.ofRealCLM.compLp
        (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) g) =
        negLpCLM (Complex.ofRealCLM.compLp g) := fun g ↦ Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp
        (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) g),
      Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg volume),
      coeFn_negLpCLM (Complex.ofRealCLM.compLp g),
      ae_comp_neg_real (Complex.ofRealCLM.coeFn_compLp g)] with x h1 h2 h3 h4
    rw [h1, Complex.ofRealCLM_apply, h2, h3, h4]; rfl
  apply eq_of_ofReal_compLp_eq
  rw [ofReal_realHilbertTransform, hofReal,
    show Complex.ofRealCLM.compLp (-Lp.compMeasurePreserving Neg.neg _ (realHilbertTransform f)) =
      -Complex.ofRealCLM.compLp (Lp.compMeasurePreserving Neg.neg _ (realHilbertTransform f)) from
      map_neg (Complex.ofRealCLM.compLpL 2 volume) _,
    hofReal, ofReal_realHilbertTransform]
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective; rw [map_neg]
  set fC := Complex.ofRealCLM.compLp f
  change 𝓕 (hilbertTransform (negLpCLM fC)) = -𝓕 (negLpCLM (hilbertTransform fC))
  rw [fourier_negLpCLM]; apply Lp.ext
  filter_upwards [coeFn_fourier_hilbertTransform (negLpCLM fC),
    EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) (fourier_negLpCLM fC)),
    coeFn_negLpCLM (𝓕 fC), Lp.coeFn_neg (negLpCLM (𝓕 (hilbertTransform fC))),
    coeFn_negLpCLM (𝓕 (hilbertTransform fC)),
    ae_comp_neg_real (coeFn_fourier_hilbertTransform fC)] with ξ h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, Pi.neg_apply, h5, h6, rieszSymbol_real_one_neg, neg_smul, neg_neg]

end RealHilbertTransform

/-! ### 2. Higher-Order Sobolev Properties and 1D Fractional Derivative -/

section SobolevAndFracDeriv

private lemma wkpFourier1D_injective (k : ℕ) : Function.Injective (wkpFourier1D k) := fun u v h ↦ by
  rw [wkpFourier1D_def, wkpFourier1D_def] at h
  exact wkpValue1D_injective k (eq_of_ofReal_compLp_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).injective h))

/-- The `L²(ℝ)` value of `wkpHilbertTransform k u` is `realHilbertTransform (wkpValue1D k u)`. -/
@[simp] theorem wkpValue1D_wkpHilbertTransform (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpValue1D k (wkpHilbertTransform k u) = realHilbertTransform (wkpValue1D k u) := by
  apply eq_of_ofReal_compLp_eq; apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective; apply Lp.ext
  have hL := wkpFourier1D_wkpHilbertTransform_ae k u
  rw [wkpFourier1D_def, wkpFourier1D_def] at hL
  filter_upwards [hL, fourier_realHilbertTransform_ae (wkpValue1D k u)] with ξ h1 h2
  change _ = (𝓕 (Complex.ofRealCLM.compLp (realHilbertTransform (wkpValue1D k u))) :
    Lp ℂ 2 volume) ξ
  rw [h1, h2, ← rieszSymbol_real_one, smul_eq_mul]; rfl

/-- `wkpHilbertTransform` commutes with the weak spatial derivative `wkpDeriv1D`. -/
theorem wkpDeriv1D_wkpHilbertTransform (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpDeriv1D k (wkpHilbertTransform (k + 1) u) = wkpHilbertTransform k (wkpDeriv1D k u) := by
  apply wkpFourier1D_injective k; apply Lp.ext
  filter_upwards [wkpFourier1D_wkpDeriv1D_ae k (wkpHilbertTransform (k + 1) u),
    wkpFourier1D_wkpHilbertTransform_ae (k + 1) u,
    wkpFourier1D_wkpHilbertTransform_ae k (wkpDeriv1D k u),
    wkpFourier1D_wkpDeriv1D_ae k u] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

/-- Anti-involution `wkpHilbertTransform k (wkpHilbertTransform k u) = -u` on `W^{k,2}(ℝ)`. -/
@[simp] theorem wkpHilbertTransform_wkpHilbertTransform (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpHilbertTransform k (wkpHilbertTransform k u) = -u := by
  apply wkpValue1D_injective k
  rw [wkpValue1D_wkpHilbertTransform, wkpValue1D_wkpHilbertTransform,
    realHilbertTransform_realHilbertTransform, map_neg]

private lemma wkpIterDeriv1D_wkpHilbertTransform :
    ∀ (j k : ℕ) (hjk : j ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 k),
      wkpIterDeriv1D j k hjk (wkpHilbertTransform k u) =
        realHilbertTransform (wkpIterDeriv1D j k hjk u)
  | 0, _, _, _ => by simp [wkpIterDeriv1D_zero]
  | j + 1, k + 1, hjk, u => by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpDeriv1D_wkpHilbertTransform]
      exact wkpIterDeriv1D_wkpHilbertTransform j k (Nat.le_of_succ_le_succ hjk) (wkpDeriv1D k u)

/-- `wkpHilbertTransform k` preserves the canonical `W^{k,2}(ℝ)` norm isometrically. -/
@[simp] theorem norm_wkpHilbertTransform (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpHilbertTransform k u‖ = ‖u‖ := by
  have hsq : ‖wkpHilbertTransform k u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_wkp_eq_sum_iterDeriv1D k (wkpHilbertTransform k u),
      norm_sq_wkp_eq_sum_iterDeriv1D k u]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [wkpIterDeriv1D_wkpHilbertTransform, LinearIsometryEquiv.norm_map]
  nlinarith [norm_nonneg (wkpHilbertTransform k u), norm_nonneg u]

/-- The one-dimensional fractional derivative `(-Δ)^{1/2} = H ∘ ∂_x : H¹(ℝ) →L[ℝ] L²(ℝ)`, defined
as the real Hilbert transform of the weak first derivative `TauCeti.h1DerivL`. -/
def fracDerivOne1D : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  realHilbertTransformCLM.comp h1DerivL

/-- Definitional formula for `MeasureTheory.fracDerivOne1D`. -/
theorem fracDerivOne1D_def : fracDerivOne1D = realHilbertTransformCLM.comp h1DerivL := by rfl

/-- Pointwise operator application of `MeasureTheory.fracDerivOne1D`. -/
theorem fracDerivOne1D_apply (u : W1p (volume : Measure ℝ) ⊤ 2) :
    fracDerivOne1D u = realHilbertTransform (h1DerivL u) := by rfl

private lemma h1ValueL_eq_toLp_half (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1ValueL u =
      (W1p.toRealFracSobolev (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num) u).toLp :=
  Lp.ext (.of_forall fun x ↦ (coeFn_h1ValueL u x).trans
    (W1p.toLp_toRealFracSobolev_apply (by norm_num) (by norm_num) u x).symm)

/-- Fourier multiplier formula `𝓕(H u')(ξ) = (2π |ξ|) • 𝓕u(ξ)` almost everywhere on `ℝ`. -/
theorem fourier_fracDerivOne1D_ae (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (FourierTransform.fourier (Complex.ofRealCLM.compLp (fracDerivOne1D u)) :
      Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((2 * Real.pi * |ξ| : ℝ) : ℂ) •
        (W1p.toRealFracSobolevOne u).fourierLp ξ := by
  rw [fracDerivOne1D_apply]
  let u' : Wkp (volume : Measure ℝ) ⊤ 2 1 := u
  have hval : wkpValue1D 1 u' = (W1p.toRealFracSobolevOne u).toLp := Lp.ext (.of_forall fun x ↦ by
    rw [coeFn_wkpValue1D, Wkp.value_one, W1p.toLp_toRealFracSobolevOne_apply])
  have hder : wkpValue1D 0 (wkpDeriv1D 0 u') = h1DerivL u := Lp.ext (.of_forall fun x ↦ by
    rw [coeFn_wkpValue1D, value_wkpDeriv1D 0 u', Wkp.firstOrder_zero, coeFn_h1DerivL])
  have hderiv_four : (𝓕 (Complex.ofRealCLM.compLp (h1DerivL u)) :
      Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * ξ) * (W1p.toRealFracSobolevOne u).fourierLp ξ := by
    have h := wkpFourier1D_wkpDeriv1D_ae 0 u'
    rw [wkpFourier1D_def, hder, wkpFourier1D_def, hval] at h
    have h' : (𝓕 (Complex.ofRealCLM.compLp (h1DerivL u)) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * ξ) *
          (𝓕 (Complex.ofRealCLM.compLp (W1p.toRealFracSobolevOne u).toLp) :
            Lp ℂ 2 (volume : Measure ℝ)) ξ := h
    rwa [← RealFracSobolev.fourierLp_def] at h'
  filter_upwards [fourier_realHilbertTransform_ae (h1DerivL u), hderiv_four] with ξ h1 h2
  rw [h1, h2, smul_eq_mul, smul_eq_mul, ← mul_assoc]; congr 1
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hsq : ξ / |ξ| * ξ = |ξ| := by
      rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hξ)]
    calc (-Complex.I * ((ξ / |ξ| : ℝ) : ℂ)) * (2 * ↑Real.pi * Complex.I * ↑ξ)
        = (-(Complex.I ^ 2)) * (2 * ↑Real.pi * (((ξ / |ξ|) * ξ : ℝ) : ℂ)) := by push_cast; ring
      _ = ((2 * Real.pi * |ξ| : ℝ) : ℂ) := by simp [Complex.I_sq, hsq]

private lemma inner_real_lp_eq_re_inner_fourier (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ f g = RCLike.re (inner ℂ (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure ℝ))
      (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [Lp.inner_fourier_eq, L2.inner_def, L2.inner_def, RCLike.re_to_complex]
  change _ = Complex.reCLM (∫ x : ℝ, ⟪(Complex.ofRealCLM.compLp f : Lp ℂ 2 volume) x,
    (Complex.ofRealCLM.compLp g : Lp ℂ 2 volume) x⟫_ℂ)
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g] with x hf hg
  simp [hf, hg, Complex.reCLM_apply, RCLike.inner_apply, mul_comm]

/-- Pairing identity `⟪v, H u'⟫_{L²} = B_{1/2}(v, u)` for `v ∈ H^{1/2}(ℝ)` and `u ∈ H¹(ℝ)`. -/
theorem inner_toLp_fracDerivOne1D (v : RealFracSobolev ℝ (1 / 2))
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ v.toLp (fracDerivOne1D u) =
      v.fracDirichletForm (W1p.toRealFracSobolev (by norm_num) (by norm_num) u) := by
  set uHalf := W1p.toRealFracSobolev (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num) u
  rw [inner_real_lp_eq_re_inner_fourier, ← RealFracSobolev.fourierLp_def, L2.inner_def,
    RCLike.re_to_complex]
  change Complex.reCLM (∫ ξ : ℝ, ⟪v.fourierLp ξ,
    (𝓕 (Complex.ofRealCLM.compLp (fracDerivOne1D u)) : Lp ℂ 2 volume) ξ⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _),
    RealFracSobolev.fracDirichletForm_eq_integral (by norm_num : (0 : ℝ) ≤ 1 / 2) v uHalf]
  refine integral_congr_ae ?_
  filter_upwards [fourier_fracDerivOne1D_ae u] with ξ hξ
  dsimp only [Complex.reCLM_apply]
  rw [hξ, W1p.fourierLp_toRealFracSobolev (by norm_num) (by norm_num) u,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.norm_eq_abs,
    RCLike.inner_apply, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul]
  congr 1; rw [← Complex.conj_re, map_mul, Complex.star_def, starRingEnd_self_apply, mul_comm]

/-- Quadratic identity `⟪u, H u'⟫_{L²} = |u|_{H^{1/2}}²` for every `u ∈ H¹(ℝ)`. -/
theorem inner_h1ValueL_fracDerivOne1D_self (u : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (h1ValueL u) (fracDerivOne1D u) =
      (W1p.toRealFracSobolev (s := 1 / 2) (by norm_num) (by norm_num) u).fracSeminormSq := by
  rw [h1ValueL_eq_toLp_half u, inner_toLp_fracDerivOne1D, RealFracSobolev.fracSeminormSq_def]

/-- Symmetry of the fractional derivative pairing: `⟪H u', v⟫_{L²} = ⟪u, H v'⟫_{L²}`. -/
theorem inner_fracDerivOne1D_symm (u v : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (fracDerivOne1D u) (h1ValueL v) = inner ℝ (h1ValueL u) (fracDerivOne1D v) := by
  rw [real_inner_comm, h1ValueL_eq_toLp_half v, h1ValueL_eq_toLp_half u, inner_toLp_fracDerivOne1D,
    inner_toLp_fracDerivOne1D, RealFracSobolev.fracDirichletForm_symm]

/-- Orthogonality between `(-Δ)^{1/2} u` and `u'` in `L²(ℝ)`: `⟪H u', u'⟫_{L²} = 0`. -/
theorem inner_fracDerivOne1D_h1DerivL_self (u : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (fracDerivOne1D u) (h1DerivL u) = 0 := by
  rw [fracDerivOne1D_apply, inner_realHilbertTransform_self]

end SobolevAndFracDeriv

/-! ### 3. Universe-Polymorphic Bilinear `L²` Schur Test -/

section SchurTest

private lemma rpow_half_mul_self_ennreal (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
  rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma rpow_iterated_lintegral_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {K : X → Y → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hK_left : ∀ᵐ x ∂μ, AEStronglyMeasurable (K x) ν)
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ ENNReal.ofReal M) (f : Lp ℝ 2 μ) :
    (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f x‖ₑ ^ (2 : ℝ) ∂ν) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt M) * ‖f‖ₑ := by
  have hle : ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f x‖ₑ ^ (2 : ℝ) ∂ν) ∂μ ≤
      ENNReal.ofReal M * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [← lintegral_const_mul'' _ ((Lp.aestronglyMeasurable f).eNorm.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [hK_left, hrow] with x hx_meas hx_row
    rw [lintegral_mul_const'' _ hx_meas.eNorm]; gcongr
  calc (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f x‖ₑ ^ (2 : ℝ) ∂ν) ∂μ) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal M * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = ENNReal.ofReal M ^ (1 / 2 : ℝ) * (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Real.sqrt M) * ‖f‖ₑ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by positivity), ← Real.sqrt_eq_rpow,
          Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat]

/-- **Universe-polymorphic `L²` Schur test** (`lintegral` row/column formulation): if `K` is an
`(μ.prod ν)`-a.e. strongly measurable real kernel on `σ`-finite measure spaces `(X, μ)` and
`(Y, ν)` with `∫⁻ y, ‖K x y‖ₑ ∂ν ≤ ENNReal.ofReal M₁` a.e. and
`∫⁻ x, ‖K x y‖ₑ ∂μ ≤ ENNReal.ofReal M₂` a.e., then `(x, y) ↦ K x y * f x * g y` is
`(μ.prod ν)`-integrable and `|∫ x, (∫ y, K x y * f x * g y ∂ν) ∂μ| ≤ √M₁ * √M₂ * ‖f‖ * ‖g‖`. -/
theorem abs_integral_bilin_le_of_lintegral_schur {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SigmaFinite μ] [SigmaFinite ν] {K : X → Y → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ ENNReal.ofReal M₁)
    (hcol : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ ENNReal.ofReal M₂)
    (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    Integrable (fun p : X × Y ↦ K p.1 p.2 * f p.1 * g p.2) (μ.prod ν) ∧
      |∫ x, (∫ y, K x y * f x * g y ∂ν) ∂μ| ≤ Real.sqrt M₁ * Real.sqrt M₂ * ‖f‖ * ‖g‖ := by
  have hf_meas : AEStronglyMeasurable (fun p : X × Y ↦ f p.1) (μ.prod ν) :=
    (Lp.aestronglyMeasurable f).comp_fst
  have hg_meas : AEStronglyMeasurable (fun p : X × Y ↦ g p.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable g).comp_snd
  let F : X × Y → ℝ≥0∞ := fun p ↦ ‖K p.1 p.2‖ₑ ^ (1 / 2 : ℝ) * ‖f p.1‖ₑ
  let G : X × Y → ℝ≥0∞ := fun p ↦ ‖K p.1 p.2‖ₑ ^ (1 / 2 : ℝ) * ‖g p.2‖ₑ
  have hpt : ∀ p : X × Y, ‖K p.1 p.2 * f p.1 * g p.2‖ₑ = F p * G p := fun p ↦ by
    conv_lhs => rw [eNorm_mul, eNorm_mul, ← rpow_half_mul_self_ennreal ‖K p.1 p.2‖ₑ]
    dsimp only [F, G]; ac_rfl
  have hF_sq : ∀ p : X × Y, F p ^ (2 : ℝ) = ‖K p.1 p.2‖ₑ * ‖f p.1‖ₑ ^ (2 : ℝ) := fun p ↦ by
    dsimp only [F]; rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul]; norm_num
  have hG_sq : ∀ p : X × Y, G p ^ (2 : ℝ) = ‖K p.1 p.2‖ₑ * ‖g p.2‖ₑ ^ (2 : ℝ) := fun p ↦ by
    dsimp only [G]; rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul]; norm_num
  have hF_bound : (∫⁻ p, F p ^ (2 : ℝ) ∂(μ.prod ν)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt M₁) * ‖f‖ₑ := by
    simp_rw [hF_sq]
    rw [lintegral_prod (fun p : X × Y ↦ ‖K p.1 p.2‖ₑ * ‖f p.1‖ₑ ^ (2 : ℝ))
      (hK_meas.eNorm.mul (hf_meas.eNorm.pow_const 2))]
    exact rpow_iterated_lintegral_le hM₁ hK_meas.prodMk_left hrow f
  have hG_bound : (∫⁻ p, G p ^ (2 : ℝ) ∂(μ.prod ν)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt M₂) * ‖g‖ₑ := by
    simp_rw [hG_sq]
    rw [lintegral_prod_symm (fun p : X × Y ↦ ‖K p.1 p.2‖ₑ * ‖g p.2‖ₑ ^ (2 : ℝ))
      (hK_meas.eNorm.mul (hg_meas.eNorm.pow_const 2))]
    exact rpow_iterated_lintegral_le (K := fun y x ↦ K x y) hM₂ hK_meas.prodMk_right hcol g
  have hlin_le : ∫⁻ p, ‖K p.1 p.2 * f p.1 * g p.2‖ₑ ∂(μ.prod ν) ≤
      ENNReal.ofReal (Real.sqrt M₁ * Real.sqrt M₂ * ‖f‖ * ‖g‖) := by
    simp_rw [hpt]
    calc ∫⁻ p, F p * G p ∂(μ.prod ν)
        ≤ (∫⁻ p, F p ^ (2 : ℝ) ∂(μ.prod ν)) ^ (1 / 2 : ℝ) *
            (∫⁻ p, G p ^ (2 : ℝ) ∂(μ.prod ν)) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod ν) Real.HolderConjugate.two_two
            ((hK_meas.eNorm.pow_const (1 / 2 : ℝ)).mul hf_meas.eNorm)
            ((hK_meas.eNorm.pow_const (1 / 2 : ℝ)).mul hg_meas.eNorm)
      _ ≤ (ENNReal.ofReal (Real.sqrt M₁) * ‖f‖ₑ) * (ENNReal.ofReal (Real.sqrt M₂) * ‖g‖ₑ) :=
          mul_le_mul' hF_bound hG_bound
      _ = ENNReal.ofReal (Real.sqrt M₁ * Real.sqrt M₂ * ‖f‖ * ‖g‖) := by
          rw [← ofReal_norm f, ← ofReal_norm g, ← ENNReal.ofReal_mul (Real.sqrt_nonneg M₁),
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg M₂), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hInt : Integrable (fun p : X × Y ↦ K p.1 p.2 * f p.1 * g p.2) (μ.prod ν) :=
    ⟨(hK_meas.mul hf_meas).mul hg_meas, hlin_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hInt, ?_⟩
  rw [← integral_prod _ hInt, ← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans hlin_le

/-- **Universe-polymorphic `L²` Schur test** (Bochner-integral row/column formulation): if `K` is
an `(μ.prod ν)`-a.e. strongly measurable real kernel on `σ`-finite measure spaces `(X, μ)` and
`(Y, ν)` whose rows `y ↦ K x y` are `ν`-integrable with `∫ y, |K x y| ∂ν ≤ M₁` a.e. and whose
columns `x ↦ K x y` are `μ`-integrable with `∫ x, |K x y| ∂μ ≤ M₂` a.e., then
`(x, y) ↦ K x y * f x * g y` is `(μ.prod ν)`-integrable and
`|∫ x, (∫ y, K x y * f x * g y ∂ν) ∂μ| ≤ √M₁ * √M₂ * ‖f‖ * ‖g‖`. -/
theorem abs_integral_bilin_le_of_schur {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SigmaFinite μ] [SigmaFinite ν] {K : X → Y → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    (hrow_int : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y) ν)
    (hrow : ∀ᵐ x ∂μ, ∫ y, |K x y| ∂ν ≤ M₁)
    (hcol_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y) μ)
    (hcol : ∀ᵐ y ∂ν, ∫ x, |K x y| ∂μ ≤ M₂)
    (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    Integrable (fun p : X × Y ↦ K p.1 p.2 * f p.1 * g p.2) (μ.prod ν) ∧
      |∫ x, (∫ y, K x y * f x * g y ∂ν) ∂μ| ≤ Real.sqrt M₁ * Real.sqrt M₂ * ‖f‖ * ‖g‖ := by
  refine abs_integral_bilin_le_of_lintegral_schur hM₁ hM₂ hK_meas ?_ ?_ f g
  · filter_upwards [hrow_int, hrow] with x hx_int hx_le
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hx_int]
    simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hx_le
  · filter_upwards [hcol_int, hcol] with y hy_int hy_le
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hy_int]
    simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hy_le

end SchurTest

end MeasureTheory
