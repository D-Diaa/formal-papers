module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Convolution

import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Plancherel–Young $L^1 * L^2$ Convolution and Hermitian-Symmetric Real Multipliers

This module establishes the Fourier-analytic convolution theorem for $L^1 * L^2$ and the isometric
real-to-complex Hilbert subspace bridge for Hermitian-symmetric Fourier multipliers:

1. **$L^1 \cap L^2$ compatibility and Plancherel--Young convolution**:
   - `MeasureTheory.Lp.coeFn_fourier_of_integrable`: for $v \in L^2(E, F)$ agreeing almost
     everywhere with an integrable function $f \in L^1(E, F)$, the Plancherel $L^2$ Fourier
     transform $\mathcal{F} v$ agrees almost everywhere with the classical continuous Fourier
     integral $\mathcal{F} f$;
   - `MeasureTheory.Lp.coeFn_fourierInv_of_integrable`: the corresponding statement for
     $\mathcal{F}^{-1} v$;
   - `MeasureTheory.Lp.fourier_convolutionLp_complex`: for $k \in L^1(E, \mathbb{R})$ and
     $u \in L^2(E, \mathbb{C})$, the Bochner--Young convolution `TauCeti.convolutionLp` satisfies
     $\mathcal{F}(k * u)(\xi) = \widehat{k}(\xi) (\mathcal{F} u)(\xi)$ for almost every
     $\xi \in E$, where $\widehat{k}(\xi) = \int_E e^{-2\pi i \langle x, \xi \rangle} k(x)\,dx$.
2. **Real-to-complex $L^2$ bridge and Hermitian-symmetric multipliers**:
   - `MeasureTheory.Lp.ofRealL2CLM` / `MeasureTheory.Lp.reL2CLM`: isometric real-linear embedding
     $L^2(\mu, \mathbb{R}) \to L^2(\mu, \mathbb{C})$ and real-part retraction;
   - `MeasureTheory.Lp.fourier_star_ae_eq_star_neg` and
     `MeasureTheory.Lp.fourierInv_star_ae_eq_star_neg`: Fourier conjugation symmetry on
     $L^2(E, \mathbb{C})$;
   - `MeasureTheory.Lp.ae_im_eq_zero_of_fourierInv_hermitian_mul`: any (possibly unbounded)
     multiplier $m : E \to \mathbb{C}$ satisfying $m(-\xi) = \overline{m(\xi)}$ a.e. maps
     $\iota_{\mathbb{R}} u$ (when $m \cdot \mathcal{F}(\iota_{\mathbb{R}} u) \in L^2$) to a
     vector whose inverse Fourier transform has vanishing imaginary part a.e.

## Main declarations

* `MeasureTheory.Lp.coeFn_fourier_of_integrable`,
  `MeasureTheory.Lp.coeFn_fourierInv_of_integrable`: $L^1 \cap L^2$ Fourier integral formulas.
* `MeasureTheory.Lp.fourier_convolutionLp_complex`,
  `MeasureTheory.Lp.fourier_convolutionLp_real`: $L^1 * L^2$ Fourier convolution identities for
  `TauCeti.convolutionLp`.
* `MeasureTheory.Lp.ofRealL2CLM`, `MeasureTheory.Lp.reL2CLM`,
  `MeasureTheory.Lp.norm_ofRealL2CLM`, `MeasureTheory.Lp.inner_ofRealL2CLM`,
  `MeasureTheory.Lp.exists_ofRealL2CLM_eq_iff`: real-to-complex isometric retraction API on $L^2$.
* `MeasureTheory.Lp.fourier_star_ae_eq_star_neg`,
  `MeasureTheory.Lp.fourierInv_star_ae_eq_star_neg`,
  `MeasureTheory.Lp.ae_im_eq_zero_iff_hermitian_fourier`,
  `MeasureTheory.Lp.ae_im_eq_zero_of_fourierInv_hermitian_mul`,
  `MeasureTheory.Lp.ofRealL2CLM_reL2CLM_fourierInv_hermitian_mul_eq`: Hermitian-symmetry reality
  preservation.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace ComplexConjugate Convolution

namespace MeasureTheory.Lp

/-! ### 1. Compatibility of $L^2$ and $L^1$ Fourier Transforms -/

section L1L2Fourier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- If $v \in L^2(E, F)$ agrees almost everywhere with an integrable function $f : E \to F$, then
its Plancherel $L^2$ Fourier transform $\mathcal{F} v$ agrees almost everywhere with the classical
continuous Fourier integral $\mathcal{F} f$. -/
theorem coeFn_fourier_of_integrable (v : Lp F 2 (volume : Measure E)) {f : E → F}
    (hf : Integrable f volume) (hvf : v =ᵐ[volume] f) :
    ((𝓕 v : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) := hf.continuous_fourier
  refine ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕 v : Lp F 2 (volume : Measure E)) hcont.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq]
  exact Lp.fourier_toTemperedDistribution_apply v hf hvf φ

/-- If $v \in L^2(E, F)$ agrees almost everywhere with an integrable function $f : E \to F$, then
its inverse Plancherel $L^2$ Fourier transform $\mathcal{F}^{-1} v$ agrees almost everywhere with
the classical continuous inverse Fourier integral $\mathcal{F}^{-1} f$. -/
theorem coeFn_fourierInv_of_integrable (v : Lp F 2 (volume : Measure E)) {f : E → F}
    (hf : Integrable f volume) (hvf : v =ᵐ[volume] f) :
    ((𝓕⁻ v : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume] 𝓕⁻ f := by
  have hcont : Continuous (𝓕⁻ f) := hf.continuous_fourierInv
  refine ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕⁻ v : Lp F 2 (volume : Measure E)) hcont.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply v hf hvf φ

end L1L2Fourier

/-! ### 2. Real-to-Complex Isometric Bridge and Fourier Conjugation Symmetry on $L^2$ -/

section RealComplexBridge

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Canonical real-linear isometric embedding $\iota_{\mathbb{R}} : L^2(\mu, \mathbb{R}) \to
L^2(\mu, \mathbb{C})$ induced by `Complex.ofRealCLM`. -/
def ofRealL2CLM (μ : Measure α) : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLpL 2 μ

/-- Canonical real-part retraction $\mathrm{Re} : L^2(\mu, \mathbb{C}) \to
L^2(\mu, \mathbb{R})$ induced by `Complex.reCLM`. -/
def reL2CLM (μ : Measure α) : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.reCLM.compLpL 2 μ

/-- Definitional unfolding of `ofRealL2CLM`. -/
theorem ofRealL2CLM_def (μ : Measure α) :
    ofRealL2CLM μ = Complex.ofRealCLM.compLpL 2 μ := by rfl

/-- Definitional unfolding of `reL2CLM`. -/
theorem reL2CLM_def (μ : Measure α) :
    reL2CLM μ = Complex.reCLM.compLpL 2 μ := by rfl

/-- Almost everywhere pointwise formula for `ofRealL2CLM`. -/
theorem coeFn_ofRealL2CLM (u : Lp ℝ 2 μ) :
    (ofRealL2CLM μ u : α → ℂ) =ᵐ[μ] fun x ↦ (u x : ℂ) := by
  exact Complex.ofRealCLM.coeFn_compLp u

/-- Almost everywhere pointwise formula for `reL2CLM`. -/
theorem coeFn_reL2CLM (w : Lp ℂ 2 μ) :
    (reL2CLM μ w : α → ℝ) =ᵐ[μ] fun x ↦ (w x).re := by
  exact Complex.reCLM.coeFn_compLp w

/-- Retraction identity $\mathrm{Re}(\iota_{\mathbb{R}} u) = u$. -/
@[simp]
theorem reL2CLM_ofRealL2CLM (u : Lp ℝ 2 μ) : reL2CLM μ (ofRealL2CLM μ u) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reL2CLM (ofRealL2CLM μ u), coeFn_ofRealL2CLM u] with x h1 h2
  rw [h1, h2, Complex.ofReal_re]

/-- `ofRealL2CLM` is injective. -/
theorem ofRealL2CLM_injective : Function.Injective (ofRealL2CLM μ) :=
  fun _ _ h ↦ by simpa only [reL2CLM_ofRealL2CLM] using congrArg (reL2CLM μ) h

/-- Norm isometry $\|\iota_{\mathbb{R}} u\|_{L^2(\mathbb{C})} = \|u\|_{L^2(\mathbb{R})}$. -/
@[simp]
theorem norm_ofRealL2CLM (u : Lp ℝ 2 μ) : ‖ofRealL2CLM μ u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_ofRealL2CLM u] with x hx
  rw [hx, Complex.norm_real]

/-- Compatibility of `L²` inner products under $\iota_{\mathbb{R}}$. -/
@[simp]
theorem inner_ofRealL2CLM (u v : Lp ℝ 2 μ) :
    ⟪ofRealL2CLM μ u, ofRealL2CLM μ v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofRealL2CLM u, coeFn_ofRealL2CLM v] with x hu hv
  simp [hu, hv, RCLike.inner_apply]

/-- A complex $L^2$ function lies in the range of $\iota_{\mathbb{R}}$ iff its imaginary part
vanishes almost everywhere. -/
theorem exists_ofRealL2CLM_eq_iff (w : Lp ℂ 2 μ) :
    (∃ u : Lp ℝ 2 μ, ofRealL2CLM μ u = w) ↔ ∀ᵐ x ∂μ, (w x).im = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    filter_upwards [coeFn_ofRealL2CLM u] with x hx
    rw [hx, Complex.ofReal_im]
  · intro him
    refine ⟨reL2CLM μ w, Lp.ext ?_⟩
    filter_upwards [coeFn_ofRealL2CLM (reL2CLM μ w), coeFn_reL2CLM w, him] with x h1 h2 h3
    rw [h1, h2]
    exact Complex.ext rfl h3.symm

/-- Explicit recovery `ofRealL2CLM μ (reL2CLM μ w) = w` from a.e. vanishing imaginary part. -/
theorem ofRealL2CLM_reL2CLM_of_ae_im_eq_zero {w : Lp ℂ 2 μ} (hw : ∀ᵐ x ∂μ, (w x).im = 0) :
    ofRealL2CLM μ (reL2CLM μ w) = w := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ofRealL2CLM (reL2CLM μ w), coeFn_reL2CLM w, hw] with x h1 h2 h3
  rw [h1, h2]
  exact Complex.ext rfl h3.symm

end RealComplexBridge

section FourierConjugationAndHermitian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem continuous_star_l2_local :
    Continuous (star : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) :=
  (Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal <|
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (star g) (star f), Lp.coeFn_star g, Lp.coeFn_star f,
      Lp.coeFn_sub g f] with x h₁ h₂ h₃ h₄
    have hlhs : (↑(star g - star f) : E → ℂ) x = star (g x) - star (f x) := by
      simpa [Pi.sub_apply, Pi.star_apply, h₂, h₃] using h₁
    have hrhs : (↑(g - f) : E → ℂ) x = g x - f x := by
      simpa [Pi.sub_apply] using h₄
    rw [neg_add_eq_sub, neg_add_eq_sub, hlhs, hrhs, ← star_sub, norm_star]).continuous

/-- Fourier transform conjugation identity $\mathcal{F}(\overline{w})(\xi) =
\overline{(\mathcal{F} w)(-\xi)}$ a.e. on $L^2(E, \mathbb{C})$. -/
theorem fourier_star_ae_eq_star_neg (w : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ star ((𝓕 w : Lp ℂ 2 (volume : Measure E)) (-ξ)) := by
  let negL2 := Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := ℂ) ℂ
    (fun x : E ↦ -x) (Measure.measurePreserving_neg volume)
  have hneg : ∀ h : Lp ℂ 2 (volume : Measure E), (negL2 h : E → ℂ) =ᵐ[volume] fun ξ ↦ h (-ξ) :=
    fun h ↦ Lp.coeFn_compMeasurePreserving h (Measure.measurePreserving_neg volume)
  have heq : 𝓕 (star w) = star (negL2 (𝓕 w)) := by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) w
      (isClosed_eq ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp continuous_star_l2_local)
        (continuous_star_l2_local.comp
          (negL2.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)))
      fun φ ↦ ?_
    have hstar_sch : star ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ) =
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2 (volume : Measure E) :=
      Lp.ext <| by
        filter_upwards [Lp.coeFn_star (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
          (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap).coeFn_toLp 2 volume] with x h₁ h₂ h₃
        rw [SchwartzMap.toLpCLM_apply, h₁, Pi.star_apply, h₂, h₃]
        rfl
    rw [hstar_sch, SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [(𝓕 (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)).coeFn_toLp 2 volume,
      Lp.coeFn_star (negL2 ((𝓕 φ).toLp 2 volume)), hneg ((𝓕 φ).toLp 2 volume),
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        ((𝓕 φ).coeFn_toLp 2 volume)] with ξ h₁ h₂ h₃ h₄
    dsimp only [Function.comp_apply] at h₄
    rw [h₁, h₂, Pi.star_apply, h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_eq', Real.fourier_eq', Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.postcompCLM_apply, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, inner_neg_right, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  rw [heq]
  filter_upwards [Lp.coeFn_star (negL2 (𝓕 w)), hneg (𝓕 w)] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂]

/-- Inverse Fourier transform conjugation identity $\mathcal{F}^{-1}(\overline{w})(x) =
\overline{(\mathcal{F}^{-1} w)(-x)}$ a.e. on $L^2(E, \mathbb{C})$. -/
theorem fourierInv_star_ae_eq_star_neg (w : Lp ℂ 2 (volume : Measure E)) :
    (𝓕⁻ (star w) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun x : E ↦ star ((𝓕⁻ w : Lp ℂ 2 (volume : Measure E)) (-x)) := by
  let negL2 := Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := ℂ) ℂ
    (fun x : E ↦ -x) (Measure.measurePreserving_neg volume)
  have hneg : ∀ h : Lp ℂ 2 (volume : Measure E), (negL2 h : E → ℂ) =ᵐ[volume] fun x ↦ h (-x) :=
    fun h ↦ Lp.coeFn_compMeasurePreserving h (Measure.measurePreserving_neg volume)
  have hinv_eq_neg : ∀ u : Lp ℂ 2 (volume : Measure E),
      (𝓕⁻ u : Lp ℂ 2 (volume : Measure E)) = negL2 (𝓕 u) := fun u ↦ by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) u
      (isClosed_eq (Lp.fourierTransformₗᵢ E ℂ).symm.continuous
        (negL2.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous))
      fun φ ↦ ?_
    rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [(𝓕⁻ φ).coeFn_toLp 2 volume, hneg ((𝓕 φ).toLp 2 volume),
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        ((𝓕 φ).coeFn_toLp 2 volume)] with x h₁ h₂ h₃
    dsimp only [Function.comp_apply] at h₃
    rw [h₁, h₂, h₃, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      SchwartzMap.fourier_coe]
  have hqmp := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  rw [hinv_eq_neg (star w), hinv_eq_neg w]
  filter_upwards [hneg (𝓕 (star w)), hqmp.ae_eq_comp (fourier_star_ae_eq_star_neg w),
    hqmp.ae_eq_comp (hneg (𝓕 w))] with x h₁ h₂ h₃
  dsimp only [Function.comp_apply] at h₂ h₃
  rw [neg_neg] at h₂ h₃
  rw [h₁, h₂, h₃]

/-- A function $w \in L^2(E, \mathbb{C})$ has almost everywhere zero imaginary part iff its
Fourier transform satisfies $(\mathcal{F} w)(-\xi) = \overline{(\mathcal{F} w)(\xi)}$ a.e. -/
theorem ae_im_eq_zero_iff_hermitian_fourier (w : Lp ℂ 2 (volume : Measure E)) :
    (∀ᵐ x ∂(volume : Measure E), (w x).im = 0) ↔
      ∀ᵐ ξ ∂(volume : Measure E),
        (𝓕 w : Lp ℂ 2 (volume : Measure E)) (-ξ) =
          star ((𝓕 w : Lp ℂ 2 (volume : Measure E)) ξ) := by
  have hstar_iff : star w = w ↔ ∀ᵐ x ∂(volume : Measure E), (w x).im = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext ?_⟩
    · filter_upwards [Lp.coeFn_star w] with x hx
      have him := congrArg Complex.im
        (show star (w x) = w x by rw [← Pi.star_apply, ← hx, h])
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    · filter_upwards [Lp.coeFn_star w, h] with x hx him
      rw [hx, Pi.star_apply, Complex.star_def]
      exact Complex.conj_eq_iff_im.2 him
  rw [← hstar_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (Lp.fourierTransformₗᵢ E ℂ).injective <|
    show (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) = 𝓕 w from Lp.ext ?_⟩
  · have hF : (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) = (𝓕 w : Lp ℂ 2 volume) := by rw [h]
    have hqmp := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    have hneg := hqmp.ae_eq_comp (fourier_star_ae_eq_star_neg w)
    have hnegF := hqmp.ae_eq_comp
      (show (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] (𝓕 w : Lp ℂ 2 volume) by
        rw [hF])
    filter_upwards [hneg, hnegF] with ξ h₁ h₂
    dsimp only [Function.comp_apply] at h₁ h₂
    rw [neg_neg] at h₁
    exact h₂.symm.trans h₁
  · have hqmp := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    filter_upwards [fourier_star_ae_eq_star_neg w, hqmp.ae_eq_comp h] with ξ h₁ h₂
    dsimp only [Function.comp_apply] at h₂
    rw [neg_neg] at h₂
    exact h₁.trans h₂.symm

/-- A Hermitian-symmetric multiplier $m$ satisfying $m(-\xi) = \overline{m(\xi)}$ a.e. maps any
real $L^2$ function (whenever $m \cdot \mathcal{F}(\iota_{\mathbb{R}} u) \in L^2$) to a vector
whose inverse Fourier transform has vanishing imaginary part almost everywhere. -/
theorem ae_im_eq_zero_of_fourierInv_hermitian_mul {m : E → ℂ}
    (hm : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = star (m ξ))
    {u : Lp ℝ 2 (volume : Measure E)} {h : Lp ℂ 2 (volume : Measure E)}
    (hh : (h : E → ℂ) =ᵐ[volume] fun ξ ↦
      m ξ * ((𝓕 (ofRealL2CLM volume u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) :
    ∀ᵐ x ∂(volume : Measure E), ((𝓕⁻ h : Lp ℂ 2 (volume : Measure E)) x).im = 0 := by
  have hu_im : ∀ᵐ x ∂(volume : Measure E), ((ofRealL2CLM volume u : E → ℂ) x).im = 0 :=
    (exists_ofRealL2CLM_eq_iff _).mp ⟨u, rfl⟩
  have hu_symm := (ae_im_eq_zero_iff_hermitian_fourier (ofRealL2CLM volume u)).mp hu_im
  rw [ae_im_eq_zero_iff_hermitian_fourier, FourierTransform.fourier_fourierInv_eq]
  have hqmp := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  have hh_neg := hqmp.ae_eq_comp hh
  filter_upwards [hm, hu_symm, hh, hh_neg] with ξ hmξ huξ hh₁ hh₂
  dsimp only [Function.comp_apply] at hh₂
  rw [hh₂, hh₁, hmξ, huξ, star_mul', mul_comm]

/-- Re-embedding `reL2CLM` of `𝓕⁻ h` recovers `𝓕⁻ h` under the Hermitian-symmetry hypothesis. -/
theorem ofRealL2CLM_reL2CLM_fourierInv_hermitian_mul_eq {m : E → ℂ}
    (hm : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = star (m ξ))
    {u : Lp ℝ 2 (volume : Measure E)} {h : Lp ℂ 2 (volume : Measure E)}
    (hh : (h : E → ℂ) =ᵐ[volume] fun ξ ↦
      m ξ * ((𝓕 (ofRealL2CLM volume u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) :
    ofRealL2CLM volume (reL2CLM volume (𝓕⁻ h)) = 𝓕⁻ h :=
  ofRealL2CLM_reL2CLM_of_ae_im_eq_zero (ae_im_eq_zero_of_fourierInv_hermitian_mul hm hh)

end FourierConjugationAndHermitian

/-! ### 3. Plancherel–Young $L^1 * L^2$ Convolution Theorem -/

section ConvolutionFourier

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For an integrable real kernel $k \in L^1(E, \mathbb{R})$ and $u \in L^2(E, \mathbb{C})$, the
$L^2$ Fourier transform of the Young convolution $k * u = \mathrm{convolutionLp}\,k\,u$ equals
$\widehat{k}(\xi) (\mathcal{F} u)(\xi)$ almost everywhere on $E$, where
$\widehat{k}(\xi) = \int_E e^{-2\pi i \langle x, \xi \rangle} k(x)\,dx$. -/
theorem fourier_convolutionLp_complex {k : E → ℝ} (hk : Integrable k (volume : Measure E))
    (u : Lp ℂ 2 (volume : Measure E)) :
    ((𝓕 (convolutionLp (F := ℂ) ENNReal.ofNat_ne_top k volume u) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ 𝓕 (fun x ↦ (k x : ℂ)) ξ *
        ((𝓕 u : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  have hkc : Integrable (fun x ↦ (k x : ℂ)) (volume : Measure E) := hk.ofReal
  have hk_bound : ∀ ξ : E, ‖𝓕 (fun x ↦ (k x : ℂ)) ξ‖ ≤ ∫ x, ‖k x‖ := fun ξ ↦ by
    calc
      ‖𝓕 (fun x ↦ (k x : ℂ)) ξ‖ ≤ ∫ x, ‖(k x : ℂ)‖ := Real.norm_fourier_le_integral_norm _ _
      _ = ∫ x, ‖k x‖ := by simp [Complex.norm_real]
  let lhsCLM : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ ∘L
      convolutionLp (F := ℂ) ENNReal.ofNat_ne_top k volume
  let mSymbol : Lp ℂ ∞ (volume : Measure E) :=
    (memLp_top_of_bound hkc.continuous_fourier.aestronglyMeasurable (∫ x, ‖k x‖)
      (ae_of_all _ hk_bound)).toLp
  let rhsCLM : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 mSymbol).restrictScalars ℝ ∘L
      (Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hhold : ∀ v : Lp ℂ 2 (volume : Measure E),
      (rhsCLM v : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ (mSymbol : E → ℂ) ξ * ((𝓕 v : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ :=
    fun v ↦ (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) mSymbol
      (𝓕 v : Lp ℂ 2 (volume : Measure E))
  have hm_ae : (mSymbol : E → ℂ) =ᵐ[volume] fun ξ : E ↦ 𝓕 (fun x ↦ (k x : ℂ)) ξ :=
    MemLp.coeFn_toLp _
  have hclm_eq : lhsCLM = rhsCLM := by
    apply DFunLike.coe_injective
    have hext := DenseRange.equalizer
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top)
      lhsCLM.continuous rhsCLM.continuous
    refine hext (funext fun φ ↦ ?_)
    change lhsCLM (φ.toLp 2 volume) = rhsCLM (φ.toLp 2 volume)
    have hconv_ae :=
      convolutionLp_ae_eq_convolution (F := ℂ) (p := 2) ENNReal.ofNat_ne_top hk (φ.memLp 2 volume)
    have hconv_integrand :
        (convolutionLp (F := ℂ) ENNReal.ofNat_ne_top k volume (φ.toLp 2 volume) : E → ℂ) =ᵐ[volume]
          (fun x ↦ (k x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (⇑φ : E → ℂ) := by
      filter_upwards [hconv_ae] with x hx
      rw [show φ.toLp 2 volume = (φ.memLp 2 volume).toLp ⇑φ from rfl, hx,
        MeasureTheory.convolution_def, MeasureTheory.convolution_def]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [Complex.real_smul]
    have hconv_int :
        Integrable ((fun x ↦ (k x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (⇑φ : E → ℂ)) volume :=
      hkc.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (φ.integrable (μ := volume))
    have hL_ae := Lp.coeFn_fourier_of_integrable
      (convolutionLp (F := ℂ) ENNReal.ofNat_ne_top k volume (φ.toLp 2 volume))
      hconv_int hconv_integrand
    have hR_ae : (rhsCLM (φ.toLp 2 volume) : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ 𝓕 (fun x ↦ (k x : ℂ)) ξ * ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) ξ := by
      have hFφ : ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
          ⇑(𝓕 φ : 𝓢(E, ℂ)) := by
        rw [SchwartzMap.toLp_fourier_eq]
        exact (𝓕 φ).coeFn_toLp 2 volume
      filter_upwards [hhold (φ.toLp 2 volume), hm_ae, hFφ] with ξ h1 h2 h3
      rw [h1, h2, h3]
    refine Lp.ext ?_
    filter_upwards [hL_ae, hR_ae] with ξ h1 h2
    rw [show lhsCLM (φ.toLp 2 volume) =
        𝓕 (convolutionLp (F := ℂ) ENNReal.ofNat_ne_top k volume (φ.toLp 2 volume)) from rfl,
      h1, h2, Real.fourier_mul_convolution_eq hkc (φ.integrable (μ := volume)) ξ,
      SchwartzMap.fourier_coe]
  have hLp := congrFun (congrArg DFunLike.coe hclm_eq) u
  have hl_ae : (lhsCLM u : E → ℂ) =
      ((𝓕 (convolutionLp (F := ℂ) ENNReal.ofNat_ne_top k volume u) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) := rfl
  rw [← hl_ae, hLp]
  filter_upwards [hhold u, hm_ae] with ξ h1 h2
  rw [h1, h2]

/-- Real-valued version of `fourier_convolutionLp_complex`: for $k \in L^1(E, \mathbb{R})$ and
$u \in L^2(E, \mathbb{R})$, the complexified Young convolution $\iota_{\mathbb{R}}(k * u)$
transforms on the Fourier side to $\widehat{k}(\xi) \mathcal{F}(\iota_{\mathbb{R}} u)(\xi)$ a.e. -/
theorem fourier_convolutionLp_real {k : E → ℝ} (hk : Integrable k (volume : Measure E))
    (u : Lp ℝ 2 (volume : Measure E)) :
    ((𝓕 (Lp.ofRealL2CLM volume (convolutionLp (F := ℝ) ENNReal.ofNat_ne_top k volume u)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ 𝓕 (fun x ↦ (k x : ℂ)) ξ *
        ((𝓕 (Lp.ofRealL2CLM volume u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  have heq : Lp.ofRealL2CLM volume (convolutionLp (F := ℝ) ENNReal.ofNat_ne_top k volume u) =
      convolutionLp (F := ℂ) ENNReal.ofNat_ne_top k volume (Lp.ofRealL2CLM volume u) := by
    rw [convolutionLp_apply ENNReal.ofNat_ne_top hk u,
      convolutionLp_apply ENNReal.ofNat_ne_top hk (Lp.ofRealL2CLM volume u)]
    rw [← (Lp.ofRealL2CLM (volume : Measure E)).integral_comp_comm
      (integrable_smul_translateLp ENNReal.ofNat_ne_top hk u)]
    congr 1
    ext1 y
    rw [ContinuousLinearMap.map_smul]
    congr 1
    rw [Lp.ofRealL2CLM_def]
    exact Complex.ofRealCLM.compLpL_translateLp (-y) u
  rw [heq]
  exact fourier_convolutionLp_complex hk (Lp.ofRealL2CLM volume u)

end ConvolutionFourier

end MeasureTheory.Lp

end
