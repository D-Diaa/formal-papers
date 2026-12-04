module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Fourier.LittlewoodPaley
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# One-Dimensional Dyadic Fourier Multipliers

This module builds the Hilbert-space-valued one-dimensional Fourier multiplier machinery forming
the engine behind the $d$-dimensional sharp dyadic Littlewood–Paley and Marcinkiewicz multiplier
inequalities:

1. **General $L^2$ Fourier multiplier commutation**: post-composition by any continuous
   $\mathbb{C}$-linear map $L : F \to_L G$ commutes with the $L^2$ Fourier transform and with
   every $L^2$ Fourier multiplier `MeasureTheory.Lp.fourierMultiplierCLM`, and `𝓕⁻` agrees almost
   everywhere with the inverse Fourier integral on $L^1 \cap L^2$.
2. **One-dimensional half-line and interval projections**: expressing the frequency projection
   $P_{(0, \infty)}$ via the one-dimensional Riesz (Hilbert) transform and conjugating by
   frequency modulation yields vector-valued $L^p$ bounds on $\ell^2(\mathbb{N}, G)$ for finite
   families of arbitrary half-lines $(a_i, \infty)$ and intervals $(a_i, b_i]$ with constants
   independent of the cutoffs and cardinality.
3. **One-dimensional sharp dyadic Littlewood–Paley**: dilating `TauCeti`'s inhomogeneous smooth
   Littlewood–Paley inequality gives the homogeneous smooth inequality on $\mathbb{Z}$, and
   combining it with the vector-valued interval projection bound gives the one-dimensional sharp
   dyadic Littlewood–Paley forward inequality for every complex Hilbert space $F$ and
   $1 < p < \infty$.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace SchwartzMap
  RealInnerProductSpace

namespace TauCeti.PDE

/-! ### General $L^2$ Fourier Transform and Multiplier Helpers -/

section L2FourierHelpers

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private lemma eLpNorm_eq_of_ae_enorm_eq {α ε₁ ε₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace ε₁] [ContinuousENorm ε₁] [TopologicalSpace ε₂] [ContinuousENorm ε₂]
    {f : α → ε₁} {g : α → ε₂} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm g p μ :=
  le_antisymm (eLpNorm_mono_eNorm_ae hf (h.mono fun _ hx ↦ hx.le))
    (eLpNorm_mono_eNorm_ae hg (h.mono fun _ hx ↦ hx.ge))

private lemma schwartz_fourier_postcompCLM_apply (L : F →L[ℂ] G) (φ : 𝓢(E, F)) (ξ : E) :
    𝓕 (SchwartzMap.postcompCLM L φ) ξ = L (𝓕 φ ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← L.integral_comp_comm]
  · simp [Circle.smul_def]
  · refine φ.integrable.norm.mono' ?_ (.of_forall fun v ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp
        ((continuous_id.inner continuous_const).neg)).smul φ.continuous).aestronglyMeasurable
    · simp [Circle.norm_smul]

omit [CompleteSpace F] [CompleteSpace G] in
private lemma compLpL_toLp_schwartz (L : F →L[ℂ] G) (φ : 𝓢(E, F)) :
    L.compLpL 2 (volume : Measure E) (φ.toLp 2) = (SchwartzMap.postcompCLM L φ).toLp 2 := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (φ.toLp 2), φ.coeFn_toLp 2,
    (SchwartzMap.postcompCLM L φ).coeFn_toLp 2] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- Post-composition by a continuous $\mathbb{C}$-linear map commutes with the $L^2$ Fourier
transform. -/
theorem compLpL_fourier_eq (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    L.compLpL 2 (volume : Measure E) (𝓕 f) = 𝓕 (L.compLpL 2 (volume : Measure E) f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · exact isClosed_eq
      ((L.compLpL 2 (volume : Measure E)).continuous.comp (Lp.fourierTransformₗᵢ E F).continuous)
      ((Lp.fourierTransformₗᵢ E G).continuous.comp (L.compLpL 2 (volume : Measure E)).continuous)
  · change L.compLpL 2 volume (𝓕 (φ.toLp 2)) = 𝓕 (L.compLpL 2 volume (φ.toLp 2))
    rw [SchwartzMap.toLp_fourier_eq, compLpL_toLp_schwartz, compLpL_toLp_schwartz,
      SchwartzMap.toLp_fourier_eq]
    congr 1
    ext ξ
    exact (schwartz_fourier_postcompCLM_apply L φ ξ).symm

/-- Post-composition by a continuous $\mathbb{C}$-linear map commutes with the $L^2$ inverse
Fourier transform. -/
theorem compLpL_fourierInv_eq (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    L.compLpL 2 (volume : Measure E) (𝓕⁻ f) = 𝓕⁻ (L.compLpL 2 (volume : Measure E) f) := by
  apply (Lp.fourierTransformₗᵢ E G).injective
  change 𝓕 (L.compLpL 2 (volume : Measure E) (𝓕⁻ f)) = 𝓕 (𝓕⁻ (L.compLpL 2 (volume : Measure E) f))
  rw [← compLpL_fourier_eq, FourierTransform.fourier_fourierInv_eq,
    FourierTransform.fourier_fourierInv_eq]

/-- Post-composition by a continuous $\mathbb{C}$-linear map commutes with every $L^2$ Fourier
multiplier. -/
theorem compLpL_fourierMultiplierCLM (L : F →L[ℂ] G) (m : Lp ℂ ∞ (volume : Measure E))
    (f : Lp F 2 (volume : Measure E)) :
    L.compLpL 2 (volume : Measure E) (Lp.fourierMultiplierCLM F m f) =
      Lp.fourierMultiplierCLM G m (L.compLpL 2 (volume : Measure E) f) := by
  rw [Lp.fourierMultiplierCLM_apply, Lp.fourierMultiplierCLM_apply, compLpL_fourierInv_eq,
    ← compLpL_fourier_eq]
  congr 1
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (m • 𝓕 f : Lp F 2 (volume : Measure E)),
    Lp.coeFn_lpSMul (r := 2) m (𝓕 f),
    Lp.coeFn_lpSMul (r := 2) m (L.compLpL 2 (volume : Measure E) (𝓕 f)),
    L.coeFn_compLpL (𝓕 f)] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', map_smul, h3, Pi.smul_apply', h4]

/-- On $L^2(E, F)$, the inverse Fourier transform is the reflection of the Fourier transform. -/
theorem fourierInv_eq_compMeasurePreserving_neg (f : Lp F 2 (volume : Measure E)) :
    𝓕⁻ f = Lp.compMeasurePreserving (fun x : E ↦ -x) (Measure.measurePreserving_neg volume)
      (𝓕 f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · exact isClosed_eq (Lp.fourierTransformₗᵢ E F).symm.continuous
      ((Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (E := F) (p := 2) (fun x : E ↦ -x)
        (Measure.measurePreserving_neg volume)).continuous.comp
        (Lp.fourierTransformₗᵢ E F).continuous)
  · change 𝓕⁻ (φ.toLp 2) =
      Lp.compMeasurePreserving (fun x : E ↦ -x) (Measure.measurePreserving_neg volume)
        (𝓕 (φ.toLp 2))
    rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕⁻ φ).coeFn_toLp 2,
      Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2) (Measure.measurePreserving_neg volume),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        ((𝓕 φ).coeFn_toLp 2)] with x h1 h2 h3
    rw [h1, h2, h3, Function.comp_apply, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq_fourier_neg]

/-- On $L^1 \cap L^2$, the $L^2$ inverse Fourier transform agrees almost everywhere with the
inverse Fourier integral. -/
theorem coeFn_fourierInv_toLp {f : E → F} (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕⁻ (hf₂.toLp f) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ f := by
  rw [fourierInv_eq_compMeasurePreserving_neg]
  filter_upwards [Lp.coeFn_compMeasurePreserving (𝓕 (hf₂.toLp f))
      (Measure.measurePreserving_neg volume),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      (hf.coeFn_fourier_toLp hf₂)] with x h1 h2
  rw [h1, h2, Function.comp_apply, Real.fourierInv_eq_fourier_neg]

/-- For a Schwartz function $\varphi$ and a bounded symbol $m$, the $L^2$ multiplier agrees almost
everywhere with the inverse Fourier integral $\mathcal{F}^{-1}[m \mathcal{F}\varphi]$. -/
theorem coeFn_fourierMultiplierCLM_schwartz {m : Lp ℂ ∞ (volume : Measure E)} {m' : E → ℂ}
    (hm : (m : E → ℂ) =ᵐ[volume] m') (φ : 𝓢(E, F))
    (hint : Integrable (fun ξ ↦ m' ξ • 𝓕 φ ξ) volume) :
    ⇑(Lp.fourierMultiplierCLM F m (φ.toLp 2)) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m' ξ • 𝓕 φ ξ) := by
  have hmem : MemLp (fun ξ ↦ m' ξ • 𝓕 φ ξ) 2 volume := by
    have hEq : (m • 𝓕 (φ.toLp 2) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ m' ξ • 𝓕 φ ξ := by
      rw [SchwartzMap.toLp_fourier_eq]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) m ((𝓕 φ).toLp 2), hm,
        (𝓕 φ).coeFn_toLp 2] with ξ h1 h2 h3
      rw [h1, Pi.smul_apply', h2, h3]
    exact (Lp.memLp _).ae_eq hEq
  have hlp : (m • 𝓕 (φ.toLp 2) : Lp F 2 (volume : Measure E)) = hmem.toLp _ := by
    apply Lp.ext
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) m ((𝓕 φ).toLp 2), hm, (𝓕 φ).coeFn_toLp 2,
      hmem.coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4]
  rw [Lp.fourierMultiplierCLM_apply, hlp]
  exact coeFn_fourierInv_toLp hint hmem

end L2FourierHelpers

/-! ### One-Dimensional Modulation, Half-Line Projections, and Vector-Valued Bounds -/

section OneDimProjections

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Indicator symbol of a measurable set $S \subseteq E$ in $L^\infty(E; \mathbb{C})$. -/
def indicatorSymbolLp {E : Type*} [MeasureSpace E]
    (S : Set E) (hS : MeasurableSet S) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_of_bound ((measurable_const.indicator hS).aestronglyMeasurable) 1
    (.of_forall fun ξ ↦ by
      by_cases h : ξ ∈ S <;> simp [h])).toLp
    (S.indicator fun _ ↦ (1 : ℂ))

theorem coeFn_indicatorSymbolLp {E : Type*} [MeasureSpace E]
    (S : Set E) (hS : MeasurableSet S) :
    (indicatorSymbolLp S hS : E → ℂ) =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℂ)) :=
  MemLp.coeFn_toLp _

variable (F) in
/-- One-dimensional frequency projection onto the half-line $(a, \infty)$. -/
def halfLineProj1D (a : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM F (indicatorSymbolLp (Ioi a) measurableSet_Ioi)

@[simp]
lemma halfLineProj1D_def (a : ℝ) :
    halfLineProj1D F a =
      Lp.fourierMultiplierCLM F (indicatorSymbolLp (Ioi a) measurableSet_Ioi) := by
  simp [halfLineProj1D]

variable (F) in
/-- One-dimensional frequency projection onto the half-open interval $(a, b]$. -/
def intervalProj1D (a b : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM F (indicatorSymbolLp (Ioc a b) measurableSet_Ioc)

/-- The half-line projection $P_{(0, \infty)}$ equals $\frac{1}{2}(I + i R_1)$ via the
one-dimensional Riesz (Hilbert) transform $R_1$. -/
theorem halfLineProj1D_zero_eq_riesz :
    halfLineProj1D F 0 =
      ((2 : ℂ)⁻¹) • (ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) +
        Complex.I • TauCeti.rieszTransform F (1 : ℝ)) := by
  let oneSym : Lp ℂ ∞ (volume : Measure ℝ) := indicatorSymbolLp Set.univ MeasurableSet.univ
  have hone_ae : (oneSym : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_indicatorSymbolLp (Set.univ : Set ℝ) MeasurableSet.univ] with ξ hξ
    simpa using hξ
  have hsym : indicatorSymbolLp (Ioi (0 : ℝ)) measurableSet_Ioi =
      ((2 : ℂ)⁻¹) • (oneSym + Complex.I • TauCeti.rieszSymbolLp (1 : ℝ)) := by
    apply Lp.ext
    filter_upwards [coeFn_indicatorSymbolLp (Ioi (0 : ℝ)) measurableSet_Ioi,
      Lp.coeFn_smul ((2 : ℂ)⁻¹) (oneSym + Complex.I • TauCeti.rieszSymbolLp (1 : ℝ)),
      Lp.coeFn_add oneSym (Complex.I • TauCeti.rieszSymbolLp (1 : ℝ)),
      hone_ae,
      Lp.coeFn_smul Complex.I (TauCeti.rieszSymbolLp (1 : ℝ)),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
      Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with ξ h1 h2 h3 h4 h5 h6 hne
    rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply, h6]
    simp only [smul_eq_mul, TauCeti.rieszSymbol_apply, RCLike.inner_apply, conj_trivial,
      one_mul, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ξ ∉ Ioi (0 : ℝ) := not_lt.2 hlt.le
      rw [Set.indicator_of_notMem hnot, abs_of_neg hlt, div_neg, div_self hne]
      push_cast
      have hI : Complex.I * (-Complex.I * -1) = -1 := by
        calc Complex.I * (-Complex.I * -1) = Complex.I * Complex.I := by ring
          _ = -1 := Complex.I_mul_I
      rw [hI]
      ring
    · have hmem : ξ ∈ Ioi (0 : ℝ) := hgt
      rw [Set.indicator_of_mem hmem, abs_of_pos hgt, div_self hne]
      push_cast
      have hI : Complex.I * (-Complex.I * 1) = 1 := by
        calc Complex.I * (-Complex.I * 1) = -(Complex.I * Complex.I) := by ring
          _ = 1 := by rw [Complex.I_mul_I, neg_neg]
      rw [hI]
      ring
  have hone : Lp.fourierMultiplierCLM F oneSym =
      ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) hone_ae, one_smul]
  rw [halfLineProj1D, hsym, Lp.fourierMultiplierCLM_smul, Lp.fourierMultiplierCLM_add,
    Lp.fourierMultiplierCLM_smul, hone, TauCeti.rieszTransform_def]

/-- $L^p$ boundedness of the one-dimensional projection $P_{(0, \infty)}$ for any complex Hilbert
space $F$ and $1 < p < \infty$. -/
theorem exists_eLpNorm_halfLineProj1D_zero_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (halfLineProj1D F 0 f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := ℝ) (F := F) hp hp_top
  refine ⟨1 + C, fun f ↦ ?_⟩
  have hrepr : halfLineProj1D F 0 f =
      ((2 : ℂ)⁻¹) • (f + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f) := by
    rw [halfLineProj1D_zero_eq_riesz]
    simp
  have hae : (halfLineProj1D F 0 f : ℝ → F) =ᵐ[volume]
      ((2 : ℂ)⁻¹) • (fun x ↦ f x + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f x) := by
    rw [hrepr]
    filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹) (f + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f),
      Lp.coeFn_add f (Complex.I • TauCeti.rieszTransform F (1 : ℝ) f),
      Lp.coeFn_smul Complex.I (TauCeti.rieszTransform F (1 : ℝ) f)] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, Pi.smul_apply]
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]
  have hhalf : ‖((2 : ℂ)⁻¹)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_ofNat]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  have hadd : eLpNorm (fun x ↦ f x + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f x) p volume ≤
      eLpNorm f p volume + eLpNorm (TauCeti.rieszTransform F (1 : ℝ) f) p volume := by
    change eLpNorm ((f : ℝ → F) + Complex.I • (TauCeti.rieszTransform F (1 : ℝ) f : ℝ → F)) p
      volume ≤ _
    refine (eLpNorm_add_le hp.le).trans_eq ?_
    congr 1
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  calc ‖((2 : ℂ)⁻¹)‖ₑ *
        eLpNorm (fun x ↦ f x + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f x) p volume
      ≤ 1 * (eLpNorm f p volume + eLpNorm (TauCeti.rieszTransform F (1 : ℝ) f) p volume) := by
        gcongr
    _ ≤ eLpNorm f p volume + C * eLpNorm f p volume := by
        rw [one_mul]
        gcongr
        simpa using hC (1 : ℝ) f
    _ = ↑(1 + C) * eLpNorm f p volume := by
        push_cast
        ring

private def modCharLp (a : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound
    ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable) 1
    (.of_forall fun x ↦ le_of_eq (Circle.norm_coe (𝐞 (a * x))))).toLp
    (fun x ↦ (𝐞 (a * x) : ℂ))

private lemma coeFn_modCharLp (a : ℝ) :
    (modCharLp a : ℝ → ℂ) =ᵐ[volume] fun x ↦ (𝐞 (a * x) : ℂ) :=
  MemLp.coeFn_toLp _

variable (F) in
private def modulateLp1D (a : ℝ) :
    Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holderL volume ∞ 2 2 (modCharLp a)

omit [CompleteSpace F] in
private lemma coeFn_modulateLp1D (a : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    (modulateLp1D F a f : ℝ → F) =ᵐ[volume] fun x ↦ (𝐞 (a * x) : ℂ) • f x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).coeFn_holder
      (r := 2) (modCharLp a) f, coeFn_modCharLp a] with x h1 h2
  simp [modulateLp1D, h1, h2]

omit [CompleteSpace F] in
private lemma enorm_modulateLp1D_ae (a : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), ‖modulateLp1D F a f x‖ₑ = ‖f x‖ₑ := by
  filter_upwards [coeFn_modulateLp1D a f] with x hx
  rw [hx, eNorm_smul, ← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one, one_mul]

private lemma fourier_modulateLp1D (a : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (modulateLp1D F a f) =
      Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - a)
        (measurePreserving_sub_right volume a) (𝓕 f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ ℝ F).continuous.comp (modulateLp1D F a).continuous)
      ((Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (E := F) (p := 2) (fun ξ : ℝ ↦ ξ - a)
        (measurePreserving_sub_right volume a)).continuous.comp
        (Lp.fourierTransformₗᵢ ℝ F).continuous)
  · have hint : Integrable (fun x : ℝ ↦ (𝐞 (a * x) : ℂ) • φ x) volume := by
      refine φ.integrable.norm.mono' ?_ (.of_forall fun x ↦ ?_)
      · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.mul continuous_id))).smul φ.continuous).aestronglyMeasurable
      · rw [norm_smul, Circle.norm_coe, one_mul]
    have hmem : MemLp (fun x : ℝ ↦ (𝐞 (a * x) : ℂ) • φ x) 2 volume := by
      refine (Lp.memLp (modulateLp1D F a (φ.toLp 2))).ae_eq ?_
      filter_upwards [coeFn_modulateLp1D a (φ.toLp 2), φ.coeFn_toLp 2] with x h1 h2
      rw [h1, h2]
    have hlp : modulateLp1D F a (φ.toLp 2) = hmem.toLp _ := by
      apply Lp.ext
      filter_upwards [coeFn_modulateLp1D a (φ.toLp 2), φ.coeFn_toLp 2, hmem.coeFn_toLp]
        with x h1 h2 h3
      rw [h1, h2, h3]
    change 𝓕 (modulateLp1D F a (φ.toLp 2)) =
      Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - a) (measurePreserving_sub_right volume a)
        (𝓕 (φ.toLp 2))
    apply Lp.ext
    rw [hlp, SchwartzMap.toLp_fourier_eq]
    filter_upwards [hint.coeFn_fourier_toLp hmem,
      Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2) (measurePreserving_sub_right volume a),
      (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
        ((𝓕 φ).coeFn_toLp 2)] with ξ h1 h2 h3
    rw [h1, h2, h3, Function.comp_apply, SchwartzMap.fourier_coe]
    have hmod := TauCeti.fourier_fourierChar_smul (E := ℝ) (F := F) (φ : ℝ → F) a ξ
    convert hmod using 2
    ext x
    simp [Circle.smul_def]

private lemma halfLineProj1D_eq_modulate (a : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    halfLineProj1D F a f = modulateLp1D F a (halfLineProj1D F 0 (modulateLp1D F (-a) f)) := by
  apply (Lp.fourierTransformₗᵢ ℝ F).injective
  change 𝓕 (halfLineProj1D F a f) =
    𝓕 (modulateLp1D F a (halfLineProj1D F 0 (modulateLp1D F (-a) f)))
  rw [halfLineProj1D, Lp.fourier_fourierMultiplierCLM, fourier_modulateLp1D, halfLineProj1D,
    Lp.fourier_fourierMultiplierCLM, fourier_modulateLp1D]
  apply Lp.ext
  have hmp_sub := measurePreserving_sub_right (volume : Measure ℝ) a
  have hmp_add := measurePreserving_sub_right (volume : Measure ℝ) (-a)
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (indicatorSymbolLp (Ioi a) measurableSet_Ioi) (𝓕 f),
    coeFn_indicatorSymbolLp (Ioi a) measurableSet_Ioi,
    Lp.coeFn_compMeasurePreserving
      ((indicatorSymbolLp (Ioi (0 : ℝ)) measurableSet_Ioi) •
        Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - -a) hmp_add (𝓕 f) : Lp F 2 (volume : Measure ℝ))
      hmp_sub,
    hmp_sub.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_lpSMul (r := 2) (indicatorSymbolLp (Ioi (0 : ℝ)) measurableSet_Ioi)
        (Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - -a) hmp_add (𝓕 f))),
    hmp_sub.quasiMeasurePreserving.ae_eq_comp
      (coeFn_indicatorSymbolLp (Ioi (0 : ℝ)) measurableSet_Ioi),
    hmp_sub.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving (𝓕 f) hmp_add)] with ξ h1 h2 h3 h4 h5 h6
  simp only [Function.comp_apply] at h3 h4 h5 h6
  rw [h1, Pi.smul_apply', h2, h3, h4, Pi.smul_apply', h5, h6]
  simp only [sub_neg_eq_add, sub_add_cancel]
  have hiff : ξ ∈ Ioi a ↔ ξ - a ∈ Ioi (0 : ℝ) := by simp [sub_pos]
  by_cases h : ξ ∈ Ioi a
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.2 h)]

/-- Vector-valued one-dimensional half-line projection bound: for any complex Hilbert space $G$
and $1 < p < \infty$, there exists $C$ independent of the cardinality $n$ and the cutoffs $a_i$
such that
$\bigl\|\bigl(\sum_i \|P_{(a_i, \infty)} g_i\|^2\bigr)^{1/2}\bigr\|_p \le
C \bigl\|\bigl(\sum_i \|g_i\|^2\bigr)^{1/2}\bigr\|_p$. -/
theorem exists_eLpNorm_vector_halfLineProj1D_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (a : Fin n → ℝ) (g : Fin n → Lp G 2 (volume : Measure ℝ)),
      eLpNorm (fun x ↦ (∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤
        C * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  let H := lp (fun _ : ℕ ↦ G) 2
  obtain ⟨C, hC⟩ := exists_eLpNorm_halfLineProj1D_zero_le (F := H) hp hp_top
  refine ⟨C, fun n a g ↦ ?_⟩
  let emb : ℕ → G →L[ℂ] H := fun k ↦ lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ G) 2 k
  let finVec : Lp H 2 (volume : Measure ℝ) :=
    ∑ i : Fin n, (emb i.1).compLpL 2 volume (modulateLp1D G (-a i) (g i))
  have hout : halfLineProj1D H 0 finVec =
      ∑ i : Fin n, (emb i.1).compLpL 2 volume
        (halfLineProj1D G 0 (modulateLp1D G (-a i) (g i))) := by
    simp only [finVec, map_sum, halfLineProj1D]
    exact Finset.sum_congr rfl fun i _ ↦ (compLpL_fourierMultiplierCLM (emb i.1) _ _).symm
  have hae_in : ∀ᵐ x ∂(volume : Measure ℝ),
      ‖finVec x‖ₑ = (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    have hcoord : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin n,
        ((emb i.1).compLpL 2 volume (modulateLp1D G (-a i) (g i))) x =
          lp.single 2 i.1 (modulateLp1D G (-a i) (g i) x) :=
      ae_all_iff.2 fun i ↦ ((emb i.1).coeFn_compLpL _).mono fun x hx ↦ hx
    have hmod : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin n,
        ‖modulateLp1D G (-a i) (g i) x‖ₑ = ‖g i x‖ₑ :=
      ae_all_iff.2 fun i ↦ enorm_modulateLp1D_ae (-a i) (g i)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i : Fin n ↦ (emb i.1).compLpL 2 volume (modulateLp1D G (-a i) (g i))),
      hcoord, hmod] with x hsum hc hm
    rw [show finVec x = ∑ i : Fin n, lp.single 2 i.1 (modulateLp1D G (-a i) (g i) x) by
      rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ hc i]
    have hsum_nat : ∑ i : Fin n, lp.single (E := fun _ : ℕ ↦ G) 2 i.1
          (modulateLp1D G (-a i) (g i) x) =
        ∑ k ∈ Finset.range n, lp.single (E := fun _ : ℕ ↦ G) 2 k
          (if hk : k < n then modulateLp1D G (-a ⟨k, hk⟩) (g ⟨k, hk⟩) x else 0) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_nat, lp.enorm_sum_single]
    congr 1
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [hm ⟨k, hk⟩]
    · simp
  have hae_out : ∀ᵐ x ∂(volume : Measure ℝ),
      ‖halfLineProj1D H 0 finVec x‖ₑ =
        (∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    have hcoord : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin n,
        ((emb i.1).compLpL 2 volume (halfLineProj1D G 0 (modulateLp1D G (-a i) (g i)))) x =
          lp.single 2 i.1 (halfLineProj1D G 0 (modulateLp1D G (-a i) (g i)) x) :=
      ae_all_iff.2 fun i ↦ ((emb i.1).coeFn_compLpL _).mono fun x hx ↦ hx
    have hmod : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin n,
        ‖halfLineProj1D G (a i) (g i) x‖ₑ =
          ‖halfLineProj1D G 0 (modulateLp1D G (-a i) (g i)) x‖ₑ :=
      ae_all_iff.2 fun i ↦ by
        rw [halfLineProj1D_eq_modulate (a i) (g i)]
        exact enorm_modulateLp1D_ae (a i) _
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i : Fin n ↦
          (emb i.1).compLpL 2 volume (halfLineProj1D G 0 (modulateLp1D G (-a i) (g i)))),
      hcoord, hmod] with x hsum hc hm
    rw [hout, show (∑ i : Fin n, (emb i.1).compLpL 2 volume
          (halfLineProj1D G 0 (modulateLp1D G (-a i) (g i)))) x =
        ∑ i : Fin n, lp.single 2 i.1 (halfLineProj1D G 0 (modulateLp1D G (-a i) (g i)) x) by
      rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ hc i]
    have hsum_nat : ∑ i : Fin n, lp.single (E := fun _ : ℕ ↦ G) 2 i.1
          (halfLineProj1D G 0 (modulateLp1D G (-a i) (g i)) x) =
        ∑ k ∈ Finset.range n, lp.single (E := fun _ : ℕ ↦ G) 2 k
          (if hk : k < n then halfLineProj1D G 0 (modulateLp1D G (-a ⟨k, hk⟩) (g ⟨k, hk⟩)) x
            else 0) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_nat, lp.enorm_sum_single]
    congr 1
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [hm ⟨k, hk⟩]
    · simp
  have hmeas_out : AEStronglyMeasurable
      (fun x ↦ (∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hmeas_in : AEStronglyMeasurable
      (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hL : eLpNorm (fun x ↦ (∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
      volume = eLpNorm (halfLineProj1D H 0 finVec) p volume :=
    eLpNorm_eq_of_ae_enorm_eq hmeas_out (Lp.aestronglyMeasurable _)
      (hae_out.mono fun x hx ↦ by rw [eNorm_eq_self, hx]) p
  have hR : eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
      eLpNorm finVec p volume :=
    eLpNorm_eq_of_ae_enorm_eq hmeas_in (Lp.aestronglyMeasurable _)
      (hae_in.mono fun x hx ↦ by rw [eNorm_eq_self, hx]) p
  rw [hL, hR]
  exact hC finVec

private lemma intervalProj1D_eq_sub {a b : ℝ} (hab : a ≤ b) :
    intervalProj1D F a b = halfLineProj1D F a - halfLineProj1D F b := by
  have hsym : indicatorSymbolLp (Ioc a b) measurableSet_Ioc =
      indicatorSymbolLp (Ioi a) measurableSet_Ioi -
        indicatorSymbolLp (Ioi b) measurableSet_Ioi := by
    apply Lp.ext
    filter_upwards [coeFn_indicatorSymbolLp (Ioc a b) measurableSet_Ioc,
      Lp.coeFn_sub (indicatorSymbolLp (Ioi a) measurableSet_Ioi)
        (indicatorSymbolLp (Ioi b) measurableSet_Ioi),
      coeFn_indicatorSymbolLp (Ioi a) measurableSet_Ioi,
      coeFn_indicatorSymbolLp (Ioi b) measurableSet_Ioi] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
    by_cases ha : ξ ∈ Ioi a <;> by_cases hb : ξ ∈ Ioi b
    · have hnot : ξ ∉ Ioc a b := fun h ↦ not_lt.2 h.2 hb
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    · have hmem : ξ ∈ Ioc a b := ⟨ha, not_lt.1 hb⟩
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem ha, Set.indicator_of_notMem hb]
    · exfalso; exact ha (hab.trans_lt hb)
    · have hnot : ξ ∉ Ioc a b := fun h ↦ ha h.1
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
  rw [intervalProj1D, halfLineProj1D, halfLineProj1D, hsym, sub_eq_add_neg,
    Lp.fourierMultiplierCLM_add, ← neg_one_smul ℂ (indicatorSymbolLp (Ioi b) measurableSet_Ioi),
    Lp.fourierMultiplierCLM_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma ennreal_add_sq_le_four_mul (u v : ℝ≥0∞) :
    (u + v) ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) := by
  have hmax : u + v ≤ 2 * max u v := by
    calc u + v ≤ max u v + max u v := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max u v := by ring
  calc (u + v) ^ 2 ≤ (2 * max u v) ^ 2 := by gcongr
    _ = 4 * (max u v) ^ 2 := by ring
    _ ≤ 4 * (u ^ 2 + v ^ 2) := by
      gcongr
      rcases le_total u v with h | h
      · rw [max_eq_right h]; exact le_add_left le_rfl
      · rw [max_eq_left h]; exact le_add_right le_rfl

private lemma ennreal_rpow_half_add_le (A B : ℝ≥0∞) :
    (A + B) ^ (2⁻¹ : ℝ) ≤ 2 * (A ^ (2⁻¹ : ℝ) + B ^ (2⁻¹ : ℝ)) := by
  have h1 : A + B ≤ 4 * max A B := by
    calc A + B ≤ max A B + max A B := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max A B := by ring
      _ ≤ 4 * max A B := by gcongr; norm_num
  have h4 : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num,
      ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
  calc (A + B) ^ (2⁻¹ : ℝ) ≤ (4 * max A B) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = 2 * (max A B) ^ (2⁻¹ : ℝ) := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h4]
    _ ≤ 2 * (A ^ (2⁻¹ : ℝ) + B ^ (2⁻¹ : ℝ)) := by
      gcongr
      rcases le_total A B with h | h
      · rw [max_eq_right h]; exact le_add_left le_rfl
      · rw [max_eq_left h]; exact le_add_right le_rfl

/-- Vector-valued one-dimensional interval projection bound for arbitrary intervals $(a_i, b_i]$
with $a_i \le b_i$. -/
theorem exists_eLpNorm_vector_intervalProj1D_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (a b : Fin n → ℝ) (_ : ∀ i, a i ≤ b i)
      (g : Fin n → Lp G 2 (volume : Measure ℝ)),
      eLpNorm (fun x ↦ (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤
        C * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_vector_halfLineProj1D_le (G := G) hp hp_top
  refine ⟨8 * C, fun n a b hab g ↦ ?_⟩
  let A : ℝ → ℝ≥0∞ := fun x ↦ (∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  let B : ℝ → ℝ≥0∞ := fun x ↦ (∑ i : Fin n, ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hmeas_lhs : AEStronglyMeasurable
      (fun x ↦ (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hmeasA : AEStronglyMeasurable A volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hmeasB : AEStronglyMeasurable B volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        4 * (A x + B x) := by
    have hsub : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin n,
        intervalProj1D G (a i) (b i) (g i) x =
          halfLineProj1D G (a i) (g i) x - halfLineProj1D G (b i) (g i) x :=
      ae_all_iff.2 fun i ↦ by
        rw [intervalProj1D_eq_sub (hab i), sub_apply]
        exact Lp.coeFn_sub _ _
    filter_upwards [hsub] with x hx
    have hsum : ∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2 ≤
        4 * ((∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) +
          (∑ i : Fin n, ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hx i]
      calc ‖halfLineProj1D G (a i) (g i) x - halfLineProj1D G (b i) (g i) x‖ₑ ^ 2
          ≤ (‖halfLineProj1D G (a i) (g i) x‖ₑ + ‖halfLineProj1D G (b i) (g i) x‖ₑ) ^ 2 := by
            gcongr; exact eNorm_sub_le
        _ ≤ 4 * (‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2 +
              ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2) := ennreal_add_sq_le_four_mul _ _
    have h4 : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
      rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
    calc (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
        ≤ (4 * ((∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) +
            (∑ i : Fin n, ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2))) ^ (2⁻¹ : ℝ) :=
          ENNReal.rpow_le_rpow hsum (by norm_num)
      _ = 2 * ((∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) +
            (∑ i : Fin n, ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2)) ^ (2⁻¹ : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h4]
      _ ≤ 2 * (2 * (A x + B x)) := by gcongr; exact ennreal_rpow_half_add_le _ _
      _ = 4 * (A x + B x) := by ring
  calc eLpNorm (fun x ↦ (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume
      ≤ eLpNorm (fun x ↦ (4 : ℝ≥0∞) * (A x + B x)) p volume :=
        eLpNorm_mono_eNorm_ae hmeas_lhs (hae.mono fun x hx ↦ by simpa using hx)
    _ = 4 * eLpNorm (A + B) p volume :=
        eLpNorm_const_mul_ennreal (hmeasA.add hmeasB)
    _ ≤ 4 * (eLpNorm A p volume + eLpNorm B p volume) := by
        gcongr
        exact eLpNorm_add_le hp.le
    _ ≤ 4 * (C * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume +
          C * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) := by
        gcongr
        · exact hC n a g
        · exact hC n b g
    _ = ↑(8 * C) * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
        push_cast
        ring

end OneDimProjections

/-! ### One-Dimensional Sharp Dyadic Littlewood–Paley Forward Inequality -/

section OneDimSharpDyadicLP

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma fourier_dilateLp1D {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (Measure.dilateLp (volume : Measure ℝ) 2 r hr f) =
      Measure.dilateLp (volume : Measure ℝ) 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ ℝ F).continuous.comp (Measure.dilateLp volume 2 r hr).continuous)
      ((Measure.dilateLp volume 2 r⁻¹ (inv_pos.2 hr)).continuous.comp
        (Lp.fourierTransformₗᵢ ℝ F).continuous)
  · let g : ℝ → F := fun x ↦ r ^ (-(2⁻¹ : ℝ)) • φ (r⁻¹ * x)
    have hg_int : Integrable g volume :=
      ((φ.integrable (μ := volume)).comp_mul_left' (inv_ne_zero hr.ne')).smul _
    have hg_mem : MemLp g 2 volume := by
      refine (Lp.memLp (Measure.dilateLp volume 2 r hr (φ.toLp 2))).ae_eq ?_
      filter_upwards [Measure.coeFn_dilateLp hr (φ.toLp 2),
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hr.ne')).ae_eq_comp
          (φ.coeFn_toLp 2)] with x h1 h2
      simp only [Function.comp_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      simp [g, Module.finrank_self]
    have hlp : Measure.dilateLp volume 2 r hr (φ.toLp 2) = hg_mem.toLp g := by
      apply Lp.ext
      filter_upwards [Measure.coeFn_dilateLp hr (φ.toLp 2),
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hr.ne')).ae_eq_comp
          (φ.coeFn_toLp 2), hg_mem.coeFn_toLp] with x h1 h2 h3
      simp only [Function.comp_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, h3]
      simp [g, Module.finrank_self]
    change 𝓕 (Measure.dilateLp volume 2 r hr (φ.toLp 2)) =
      Measure.dilateLp volume 2 r⁻¹ (inv_pos.2 hr) (𝓕 (φ.toLp 2))
    apply Lp.ext
    rw [hlp, SchwartzMap.toLp_fourier_eq]
    filter_upwards [hg_int.coeFn_fourier_toLp hg_mem,
      Measure.coeFn_dilateLp (inv_pos.2 hr) ((𝓕 φ).toLp 2),
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (inv_ne_zero (inv_pos.2 hr).ne')).ae_eq_comp ((𝓕 φ).coeFn_toLp 2)] with ξ h1 h2 h3
    simp only [Function.comp_apply, smul_eq_mul, inv_inv] at h2 h3
    rw [h1, h2, h3, Module.finrank_self, ENNReal.toReal_ofNat, Nat.cast_one, one_div,
      Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
    have hF : 𝓕 g ξ = r ^ (-(2⁻¹ : ℝ)) • (|r⁻¹ ^ 1|⁻¹ • 𝓕 (φ : ℝ → F) ((r⁻¹)⁻¹ • ξ)) := by
      have hsc := TauCeti.fourier_comp_smul (E := ℝ) (F := F) (φ : ℝ → F) r⁻¹ ξ
      rw [Module.finrank_self] at hsc
      simp only [g, Real.fourier_eq, smul_eq_mul] at hsc ⊢
      have hcomm : ∫ x : ℝ, 𝐞 (-inner ℝ x ξ) • (r ^ (-(2⁻¹ : ℝ)) • φ (r⁻¹ * x)) =
          r ^ (-(2⁻¹ : ℝ)) • ∫ x : ℝ, 𝐞 (-inner ℝ x ξ) • φ (r⁻¹ * x) := by
        rw [← integral_smul]
        congr 1 with x
        rw [smul_comm]
      rw [hcomm, ← hsc]
    rw [hF, SchwartzMap.fourier_coe]
    simp only [pow_one, abs_inv, abs_of_pos hr, inv_inv, smul_smul, smul_eq_mul]
    congr 1
    calc r ^ (-(2⁻¹ : ℝ)) * r = r ^ (-(2⁻¹ : ℝ)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (-(2⁻¹ : ℝ) + 1) := (Real.rpow_add hr _ _).symm
      _ = r ^ (2⁻¹ : ℝ) := by norm_num

private lemma dilateLp1D_fourierMultiplierCLM {r : ℝ} (hr : 0 < r)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) (f : Lp F 2 (volume : Measure ℝ)) :
    Measure.dilateLp (volume : Measure ℝ) 2 r hr (Lp.fourierMultiplierCLM F m f) =
      Lp.fourierMultiplierCLM F (Measure.dilateLp (volume : Measure ℝ) ∞ r⁻¹ (inv_pos.2 hr) m)
        (Measure.dilateLp (volume : Measure ℝ) 2 r hr f) := by
  apply (Lp.fourierTransformₗᵢ ℝ F).injective
  change 𝓕 (Measure.dilateLp volume 2 r hr (Lp.fourierMultiplierCLM F m f)) =
    𝓕 (Lp.fourierMultiplierCLM F (Measure.dilateLp volume ∞ r⁻¹ (inv_pos.2 hr) m)
      (Measure.dilateLp volume 2 r hr f))
  rw [fourier_dilateLp1D hr, Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM,
    fourier_dilateLp1D hr]
  apply Lp.ext
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hr'.ne')
  filter_upwards [Measure.coeFn_dilateLp hr' (m • 𝓕 f : Lp F 2 (volume : Measure ℝ)),
    hqmp.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) m (𝓕 f)),
    Lp.coeFn_lpSMul (r := 2) (Measure.dilateLp volume ∞ r⁻¹ hr' m)
      (Measure.dilateLp volume 2 r⁻¹ hr' (𝓕 f)),
    Measure.coeFn_dilateLp hr' m,
    Measure.coeFn_dilateLp hr' (𝓕 f)] with ξ h1 h2 h3 h4 h5
  simp only [Function.comp_apply, Module.finrank_self, ENNReal.toReal_top, div_zero, neg_zero,
    Real.rpow_zero, one_smul] at h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply', h3, Pi.smul_apply', h4, h5, smul_comm]

private def unitBump1D : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def homSmoothSymbolLp (k : ℤ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      (unitBump1D.contDiff_littlewoodPaley (n := ⊤) k).continuous).aestronglyMeasurable 2
    (.of_forall fun ξ ↦ by
      rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
        ContDiffBump.littlewoodPaley_apply]
      have h1 : |unitBump1D (((2 : ℝ) ^ k)⁻¹ • ξ)| ≤ 1 := by
        rw [abs_of_nonneg unitBump1D.nonneg]; exact unitBump1D.le_one
      have h2 : |unitBump1D (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)| ≤ 1 := by
        rw [abs_of_nonneg unitBump1D.nonneg]; exact unitBump1D.le_one
      linarith [abs_sub (unitBump1D (((2 : ℝ) ^ k)⁻¹ • ξ))
        (unitBump1D (((2 : ℝ) ^ (k - 1))⁻¹ • ξ))])).toLp
    (fun ξ ↦ (unitBump1D.littlewoodPaley k ξ : ℂ))

private lemma coeFn_homSmoothSymbolLp (k : ℤ) :
    (homSmoothSymbolLp k : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ (unitBump1D.littlewoodPaley k ξ : ℂ) :=
  MemLp.coeFn_toLp _

private def inhomSmoothSymbolLp (j : ℕ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      (unitBump1D.contDiff_inhomogeneousLittlewoodPaley (n := ⊤) j).continuous).aestronglyMeasurable
    2 (.of_forall fun ξ ↦ by
      rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
      rcases j with _ | j
      · rw [ContDiffBump.inhomogeneousLittlewoodPaley_zero, abs_of_nonneg unitBump1D.nonneg]
        linarith [unitBump1D.le_one (x := ξ)]
      · rw [ContDiffBump.inhomogeneousLittlewoodPaley_succ, ContDiffBump.littlewoodPaley_apply]
        have h1 : |unitBump1D (((2 : ℝ) ^ ((j + 1 : ℕ) : ℤ))⁻¹ • ξ)| ≤ 1 := by
          rw [abs_of_nonneg unitBump1D.nonneg]; exact unitBump1D.le_one
        have h2 : |unitBump1D (((2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 1))⁻¹ • ξ)| ≤ 1 := by
          rw [abs_of_nonneg unitBump1D.nonneg]; exact unitBump1D.le_one
        linarith [abs_sub (unitBump1D (((2 : ℝ) ^ ((j + 1 : ℕ) : ℤ))⁻¹ • ξ))
          (unitBump1D (((2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 1))⁻¹ • ξ))])).toLp
    (fun ξ ↦ (unitBump1D.inhomogeneousLittlewoodPaley j ξ : ℂ))

private lemma coeFn_inhomSmoothSymbolLp (j : ℕ) :
    (inhomSmoothSymbolLp j : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (unitBump1D.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
  MemLp.coeFn_toLp _

private lemma exists_eLpNorm_homSmoothLP1D_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (fun x ↦ (∑' k : ℤ,
          ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le
    (V := ℝ) (F := F) unitBump1D hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  let S : ℕ → ℝ → ℝ≥0∞ := fun N x ↦
    (∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
      ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hmeasS : ∀ N, AEMeasurable (S N) volume := fun N ↦
    (Finset.aemeasurable_fun_sum _ fun k _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hmonoS : Monotone (fun N x ↦ S N x) := fun N₁ N₂ hN x ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset
      (Finset.Ioc_subset_Ioc (by omega) (by omega))) (by norm_num)
  have hsup : ∀ x, (∑' k : ℤ,
        ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
      ⨆ N : ℕ, S N x := fun x ↦ by
    rw [← ENNReal.iSup_rpow_of_pos (by norm_num)]
    congr 1
    rw [tsum_eq_iSup_sum]
    refine le_antisymm (iSup_le fun s ↦ ?_)
      (iSup_le fun N ↦ le_iSup (fun s : Finset ℤ ↦ ∑ k ∈ s,
        ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2)
        (Finset.Ioc (-(N : ℤ)) (N : ℤ)))
    let M : ℕ := s.sup (fun k ↦ k.natAbs + 1)
    refine le_trans (Finset.sum_le_sum_of_subset ?_)
      (le_iSup (fun N : ℕ ↦ ∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
        ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) M)
    intro k hk
    have hle : k.natAbs + 1 ≤ M := Finset.le_sup (f := fun k : ℤ ↦ k.natAbs + 1) hk
    rw [Finset.mem_Ioc]
    omega
  simp_rw [hsup]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm hmeasS (.of_forall fun x a b hab ↦ hmonoS hab x)]
  refine iSup_le fun N ↦ ?_
  let r : ℝ := (2 : ℝ) ^ N
  have hr : 0 < r := by positivity
  let g : Lp F 2 (volume : Measure ℝ) := Measure.dilateLp volume 2 r⁻¹ (inv_pos.2 hr) f
  have hfg : Measure.dilateLp volume 2 r hr g = f := by
    simp only [g, ← Measure.dilateLp_symm hr, LinearIsometryEquiv.apply_symm_apply]
  have hshift : ∀ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
      Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f =
        Measure.dilateLp volume 2 r hr
          (Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp (k + N).toNat) g) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hsym : Measure.dilateLp (volume : Measure ℝ) ∞ r⁻¹ (inv_pos.2 hr)
        (inhomSmoothSymbolLp (k + N).toNat) = homSmoothSymbolLp k := by
      apply Lp.ext
      have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (inv_ne_zero (inv_pos.2 hr).ne')
      filter_upwards [Measure.coeFn_dilateLp (inv_pos.2 hr) (inhomSmoothSymbolLp (k + N).toNat),
        hqmp.ae_eq_comp (coeFn_inhomSmoothSymbolLp (k + N).toNat),
        coeFn_homSmoothSymbolLp k] with ξ h1 h2 h3
      simp only [Function.comp_apply, Module.finrank_self, ENNReal.toReal_top, div_zero, neg_zero,
        Real.rpow_zero, one_smul, inv_inv] at h1 h2
      rw [h1, h2, h3]
      congr 1
      have hne : (k + N).toNat ≠ 0 := by omega
      rw [unitBump1D.inhomogeneousLittlewoodPaley_of_ne_zero hne,
        ContDiffBump.littlewoodPaley_apply, ContDiffBump.littlewoodPaley_apply]
      have hcast : ((k + N).toNat : ℤ) = k + N := Int.toNat_of_nonneg (by omega)
      rw [hcast]
      have hpow1 : ((2 : ℝ) ^ (k + N))⁻¹ • (r • ξ) = ((2 : ℝ) ^ k)⁻¹ • ξ := by
        simp only [r, smul_eq_mul, ← mul_assoc]
        congr 1
        rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero N two_ne_zero), mul_one]
      have hpow2 : ((2 : ℝ) ^ (k + N - 1))⁻¹ • (r • ξ) = ((2 : ℝ) ^ (k - 1))⁻¹ • ξ := by
        simp only [r, smul_eq_mul, ← mul_assoc]
        congr 1
        rw [show k + (N : ℤ) - 1 = (k - 1) + N by omega, zpow_add₀ two_ne_zero, zpow_natCast,
          mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero N two_ne_zero), mul_one]
      rw [hpow1, hpow2]
    rw [dilateLp1D_fourierMultiplierCLM hr, hsym, hfg]
  let T : ℝ → ℝ≥0∞ := fun x ↦
    (∑' j : ℕ, ‖Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hmeasT : AEMeasurable T volume :=
    (AEMeasurable.tsum fun j ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hS_le : ∀ᵐ x ∂(volume : Measure ℝ),
      S N x ≤ ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) * T (r⁻¹ • x) := by
    have hcoe : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
        ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ =
          ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) *
            ‖Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp (k + N).toNat) g (r⁻¹ • x)‖ₑ := by
      have hball : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k ∈ (Finset.Ioc (-(N : ℤ)) (N : ℤ) : Set ℤ),
          ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ =
            ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) *
              ‖Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp (k + N).toNat) g (r⁻¹ • x)‖ₑ := by
        rw [ae_ball_iff (Finset.countable_toSet _)]
        intro k hk
        rw [Finset.mem_coe] at hk
        rw [hshift k hk]
        filter_upwards [Measure.coeFn_dilateLp hr
            (Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp (k + N).toNat) g)] with x hx
        rw [hx, Module.finrank_self, ENNReal.toReal_ofNat, Nat.cast_one, one_div, eNorm_smul,
          Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _)]
      exact hball.mono fun x hx k hk ↦ hx k (Finset.mem_coe.2 hk)
    filter_upwards [hcoe] with x hx
    have hsum_le : ∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
          ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2 ≤
        (ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ)))) ^ 2 *
          ∑' j : ℕ, ‖Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp j) g (r⁻¹ • x)‖ₑ ^ 2 := by
      have hrew : ∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
            ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2 =
          (ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ)))) ^ 2 *
            ∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
              ‖Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp (k + N).toNat) g (r⁻¹ • x)‖ₑ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hx k hk, mul_pow]
      rw [hrew]
      gcongr
      have hinj : Set.InjOn (fun k : ℤ ↦ (k + N).toNat) (Finset.Ioc (-(N : ℤ)) (N : ℤ)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb
        have ha' : ((a + N).toNat : ℤ) = a + N := Int.toNat_of_nonneg (by omega)
        have hb' : ((b + N).toNat : ℤ) = b + N := Int.toNat_of_nonneg (by omega)
        have heq : ((a + N).toNat : ℤ) = ((b + N).toNat : ℤ) := congrArg Nat.cast hab
        omega
      rw [← Finset.sum_image (f := fun j : ℕ ↦
        ‖Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp j) g (r⁻¹ • x)‖ₑ ^ 2) hinj]
      exact sum_le_tsum _
    calc S N x ≤ ((ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ)))) ^ 2 *
            ∑' j : ℕ, ‖Lp.fourierMultiplierCLM F (inhomSmoothSymbolLp j) g (r⁻¹ • x)‖ₑ ^ 2) ^
              (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hsum_le (by norm_num)
      _ = ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) * T (r⁻¹ • x) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          simp [T]
  have hCg : eLpNorm T p volume ≤ C * eLpNorm g p volume :=
    hC inhomSmoothSymbolLp coeFn_inhomSmoothSymbolLp g
  have hge : eLpNorm g p volume =
      ENNReal.ofReal (r ^ (2⁻¹ - 1 / p.toReal)) * eLpNorm f p volume := by
    have haeg : ∀ᵐ x ∂(volume : Measure ℝ),
        ‖g x‖ₑ = ENNReal.ofReal (r ^ (2⁻¹ : ℝ)) * ‖f (r • x)‖ₑ := by
      filter_upwards [Measure.coeFn_dilateLp (inv_pos.2 hr) f] with x hx
      rw [hx, Module.finrank_self, ENNReal.toReal_ofNat, Nat.cast_one, one_div, inv_inv,
        eNorm_smul, Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv,
        Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _)]
    have hmeas_fn : AEMeasurable (fun x : ℝ ↦ ‖f (r • x)‖ₑ) volume :=
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume hr.ne')).eNorm
    have hmeas_rhs : AEStronglyMeasurable
        (fun x : ℝ ↦ ENNReal.ofReal (r ^ (2⁻¹ : ℝ)) * ‖f (r • x)‖ₑ) volume :=
      (hmeas_fn.const_mul _).aestronglyMeasurable
    rw [eLpNorm_eq_of_ae_enorm_eq (Lp.aestronglyMeasurable g) hmeas_rhs
        (haeg.mono fun x hx ↦ by rw [hx, eNorm_eq_self]) p]
    have hsmul : eLpNorm (fun x : ℝ ↦ ENNReal.ofReal (r ^ (2⁻¹ : ℝ)) * ‖f (r • x)‖ₑ) p volume =
        ENNReal.ofReal (r ^ (2⁻¹ : ℝ)) * eLpNorm (fun x : ℝ ↦ ‖f ((r⁻¹)⁻¹ • x)‖ₑ) p volume := by
      simpa [inv_inv] using
        eLpNorm_const_mul_ennreal (c := ENNReal.ofReal (r ^ (2⁻¹ : ℝ)))
          (p := p) (μ := volume) hmeas_fn.aestronglyMeasurable
    rw [hsmul, Measure.eLpNorm_comp_inv_smul volume (fun x ↦ ‖f x‖ₑ) (inv_ne_zero hr.ne') p,
      Module.finrank_self, Nat.cast_one, abs_of_pos (inv_pos.2 hr), Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, eLpNorm_eNorm (f : ℝ → F) (Lp.aestronglyMeasurable f), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, sub_eq_add_neg]
  have hcancel : ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) * ENNReal.ofReal (r ^ (1 / p.toReal)) *
      ENNReal.ofReal (r ^ (2⁻¹ - 1 / p.toReal)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _)),
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    have hzero : -(2⁻¹ : ℝ) + 1 / p.toReal + (2⁻¹ - 1 / p.toReal) = 0 := by ring
    rw [hzero, Real.rpow_zero, ENNReal.ofReal_one]
  have hmeasT_sc : AEStronglyMeasurable (fun x : ℝ ↦ T (r⁻¹ • x)) volume :=
    (hmeasT.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr.ne'))).aestronglyMeasurable
  calc eLpNorm (S N) p volume
      ≤ eLpNorm (fun x ↦ ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) * T (r⁻¹ • x)) p volume :=
        eLpNorm_mono_eNorm_ae (hmeasS N).aestronglyMeasurable
          (hS_le.mono fun x hx ↦ by simpa using hx)
    _ = ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) * eLpNorm (fun x ↦ T (r⁻¹ • x)) p volume :=
        eLpNorm_const_mul_ennreal hmeasT_sc
    _ = ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) *
          (ENNReal.ofReal (r ^ (1 / p.toReal)) * eLpNorm T p volume) := by
        rw [Measure.eLpNorm_comp_inv_smul volume T hr.ne' p, Module.finrank_self, Nat.cast_one,
          abs_of_pos hr]
    _ ≤ ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) *
          (ENNReal.ofReal (r ^ (1 / p.toReal)) * (C * eLpNorm g p volume)) := by gcongr
    _ = (ENNReal.ofReal (r ^ (-(2⁻¹ : ℝ))) * ENNReal.ofReal (r ^ (1 / p.toReal)) *
          ENNReal.ofReal (r ^ (2⁻¹ - 1 / p.toReal))) * (C * eLpNorm f p volume) := by
        rw [hge]; ring
    _ = C * eLpNorm f p volume := by rw [hcancel, one_mul]

/-- The one-dimensional sharp dyadic interval indexed by $(k, \sigma) \in \mathbb{Z} \times
\mathrm{Bool}$: $(2^k, 2^{k+1}]$ when $\sigma = \mathrm{true}$, and $[-2^{k+1}, -2^k)$ when
$\sigma = \mathrm{false}$. These form a pairwise disjoint partition of $\mathbb{R} \setminus \{0\}$.
-/
def dyadicInterval1D (ι : ℤ × Bool) : Set ℝ :=
  if ι.2 then Ioc ((2 : ℝ) ^ ι.1) ((2 : ℝ) ^ (ι.1 + 1))
  else Ico (-((2 : ℝ) ^ (ι.1 + 1))) (-((2 : ℝ) ^ ι.1))

@[simp]
lemma dyadicInterval1D_true (k : ℤ) :
    dyadicInterval1D (k, true) = Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
  simp [dyadicInterval1D]

@[simp]
lemma dyadicInterval1D_false (k : ℤ) :
    dyadicInterval1D (k, false) = Ico (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)) := by
  simp [dyadicInterval1D]

lemma measurableSet_dyadicInterval1D (ι : ℤ × Bool) : MeasurableSet (dyadicInterval1D ι) := by
  rcases ι with ⟨k, _ | _⟩
  · rw [dyadicInterval1D_false]; exact measurableSet_Ico
  · rw [dyadicInterval1D_true]; exact measurableSet_Ioc

lemma pairwiseDisjoint_dyadicInterval1D : Pairwise (Function.onFun Disjoint dyadicInterval1D) := by
  intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rcases b₁, b₂ with ⟨_ | _, _ | _⟩
  · simp only [dyadicInterval1D_false, mem_Ico] at hx₁ hx₂
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by simp [h])
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
  · simp only [dyadicInterval1D_false, dyadicInterval1D_true, mem_Ico, mem_Ioc] at hx₁ hx₂
    have h1 : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos two_pos _
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k₂ := zpow_pos two_pos _
    linarith
  · simp only [dyadicInterval1D_false, dyadicInterval1D_true, mem_Ico, mem_Ioc] at hx₁ hx₂
    have h1 : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos two_pos _
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k₂ := zpow_pos two_pos _
    linarith
  · simp only [dyadicInterval1D_true, mem_Ioc] at hx₁ hx₂
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by simp [h])
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith

lemma exists_unique_mem_dyadicInterval1D {x : ℝ} (hx : x ≠ 0) :
    ∃! ι : ℤ × Bool, x ∈ dyadicInterval1D ι := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow (neg_pos.2 hlt) one_lt_two
    have hmem : x ∈ dyadicInterval1D (k, false) := by
      rw [dyadicInterval1D_false, mem_Ico]
      exact ⟨by linarith, by linarith⟩
    refine ⟨(k, false), hmem, fun ι hι ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicInterval1D hne) hι hmem
  · obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow hgt one_lt_two
    have hmem : x ∈ dyadicInterval1D (k, true) := by
      rw [dyadicInterval1D_true, mem_Ioc]
      exact ⟨hk1, hk2⟩
    refine ⟨(k, true), hmem, fun ι hι ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicInterval1D hne) hι hmem

lemma mem_dyadicInterval1D_ne_zero {ι : ℤ × Bool} {x : ℝ} (hx : x ∈ dyadicInterval1D ι) :
    x ≠ 0 := by
  rcases ι with ⟨k, _ | _⟩
  · simp only [dyadicInterval1D_false, mem_Ico] at hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos _
    linarith
  · simp only [dyadicInterval1D_true, mem_Ioc] at hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos _
    linarith

variable (F) in
/-- One-dimensional sharp dyadic frequency projection $S_\iota$ onto `dyadicInterval1D ι`. -/
def sharpDyadic1D (ι : ℤ × Bool) :
    Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM F (indicatorSymbolLp (dyadicInterval1D ι)
    (measurableSet_dyadicInterval1D ι))

variable (F) in
@[simp]
lemma sharpDyadic1D_def (ι : ℤ × Bool) :
    sharpDyadic1D F ι =
      Lp.fourierMultiplierCLM F (indicatorSymbolLp (dyadicInterval1D ι)
        (measurableSet_dyadicInterval1D ι)) := by
  simp [sharpDyadic1D]

private lemma sharpDyadic1D_eq_intervalProj1D (ι : ℤ × Bool) :
    sharpDyadic1D F ι =
      if ι.2 then intervalProj1D F ((2 : ℝ) ^ ι.1) ((2 : ℝ) ^ (ι.1 + 1))
      else intervalProj1D F (-((2 : ℝ) ^ (ι.1 + 1))) (-((2 : ℝ) ^ ι.1)) := by
  rcases ι with ⟨k, _ | _⟩
  · simp only [sharpDyadic1D, intervalProj1D, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply Lp.ext
    filter_upwards [coeFn_indicatorSymbolLp (dyadicInterval1D (k, false))
        (measurableSet_dyadicInterval1D (k, false)),
      coeFn_indicatorSymbolLp (Ioc (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k))) measurableSet_Ioc,
      Measure.ae_ne (volume : Measure ℝ) (-((2 : ℝ) ^ (k + 1))),
      Measure.ae_ne (volume : Measure ℝ) (-((2 : ℝ) ^ k))] with ξ h1 h2 hne1 hne2
    rw [h1, h2, dyadicInterval1D_false]
    have hiff : ξ ∈ Ico (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)) ↔
        ξ ∈ Ioc (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)) := by
      simp only [mem_Ico, mem_Ioc]
      constructor <;> rintro ⟨ha, hb⟩
      · exact ⟨lt_of_le_of_ne ha (Ne.symm hne1), hb.le⟩
      · exact ⟨ha.le, lt_of_le_of_ne hb hne2⟩
    by_cases h : ξ ∈ Ico (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.2 h)]
  · rfl

private lemma sharpDyadic1D_eq_comp_smooth (ι : ℤ × Bool) (f : Lp F 2 (volume : Measure ℝ)) :
    sharpDyadic1D F ι f =
      sharpDyadic1D F ι
        (Lp.fourierMultiplierCLM F (homSmoothSymbolLp ι.1) f +
          Lp.fourierMultiplierCLM F (homSmoothSymbolLp (ι.1 + 1)) f) := by
  rw [← add_apply, ← Lp.fourierMultiplierCLM_add, sharpDyadic1D,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  congr 2
  apply Lp.ext
  filter_upwards [coeFn_indicatorSymbolLp (dyadicInterval1D ι) (measurableSet_dyadicInterval1D ι),
    Lp.coeFn_lpSMul (r := ∞)
      (indicatorSymbolLp (dyadicInterval1D ι) (measurableSet_dyadicInterval1D ι))
      (homSmoothSymbolLp ι.1 + homSmoothSymbolLp (ι.1 + 1)),
    Lp.coeFn_add (homSmoothSymbolLp ι.1) (homSmoothSymbolLp (ι.1 + 1)),
    coeFn_homSmoothSymbolLp ι.1, coeFn_homSmoothSymbolLp (ι.1 + 1)] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply', h1, h3, Pi.add_apply, h4, h5, smul_eq_mul]
  by_cases hmem : ξ ∈ dyadicInterval1D ι
  · rw [Set.indicator_of_mem hmem, one_mul]
    have habs : (2 : ℝ) ^ ι.1 ≤ |ξ| ∧ |ξ| ≤ (2 : ℝ) ^ (ι.1 + 1) := by
      rcases ι with ⟨k, _ | _⟩
      · simp only [dyadicInterval1D_false, mem_Ico] at hmem
        have hneg : ξ < 0 := hmem.2.trans (neg_lt_zero.2 (zpow_pos two_pos k))
        rw [abs_of_neg hneg]
        exact ⟨by linarith, by linarith⟩
      · simp only [dyadicInterval1D_true, mem_Ioc] at hmem
        have hpos : 0 < ξ := (zpow_pos two_pos k).trans hmem.1
        rw [abs_of_pos hpos]
        exact ⟨hmem.1.le, hmem.2⟩
    have hsum : unitBump1D.littlewoodPaley ι.1 ξ + unitBump1D.littlewoodPaley (ι.1 + 1) ξ = 1 := by
      have htel : unitBump1D.littlewoodPaley ι.1 ξ + unitBump1D.littlewoodPaley (ι.1 + 1) ξ =
          unitBump1D (((2 : ℝ) ^ (ι.1 + 1))⁻¹ • ξ) - unitBump1D (((2 : ℝ) ^ (ι.1 - 1))⁻¹ • ξ) := by
        simp only [ContDiffBump.littlewoodPaley_apply, add_sub_cancel_right]
        ring
      rw [htel]
      have h_in : unitBump1D (((2 : ℝ) ^ (ι.1 + 1))⁻¹ • ξ) = 1 := by
        apply unitBump1D.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_of_pos (zpow_pos two_pos _)]
        change ((2 : ℝ) ^ (ι.1 + 1))⁻¹ * |ξ| ≤ 1
        rw [inv_mul_le_iff₀ (zpow_pos two_pos _), mul_one]
        exact habs.2
      have h_out : unitBump1D (((2 : ℝ) ^ (ι.1 - 1))⁻¹ • ξ) = 0 := by
        apply unitBump1D.zero_of_le_dist
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_of_pos (zpow_pos two_pos _)]
        change (2 : ℝ) ≤ ((2 : ℝ) ^ (ι.1 - 1))⁻¹ * |ξ|
        rw [le_inv_mul_iff₀ (zpow_pos two_pos _)]
        have hpow : (2 : ℝ) ^ (ι.1 - 1) * 2 = (2 : ℝ) ^ ι.1 := by
          rw [zpow_sub_one₀ (two_ne_zero (α := ℝ)), mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
        linarith [habs.1]
      rw [h_in, h_out, sub_zero]
    rw [← Complex.ofReal_add, hsum, Complex.ofReal_one]
  · rw [Set.indicator_of_notMem hmem, zero_mul]

/-- **One-dimensional sharp dyadic Littlewood–Paley forward inequality** for any complex Hilbert
space $F$ and $1 < p < \infty$:
$\bigl\|\bigl(\sum_{\iota \in \mathbb{Z} \times \mathrm{Bool}} \|S_\iota f\|^2\bigr)^{1/2}\bigr\|_p
\le C \|f\|_p$. -/
theorem exists_eLpNorm_sharpDyadic1D_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (fun x ↦ (∑' ι : ℤ × Bool, ‖sharpDyadic1D F ι f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C_I, hC_I⟩ := exists_eLpNorm_vector_intervalProj1D_le (G := F) hp hp_top
  obtain ⟨C_LP, hC_LP⟩ := exists_eLpNorm_homSmoothLP1D_le (F := F) hp hp_top
  refine ⟨4 * C_I * C_LP, fun f ↦ ?_⟩
  let S : ℕ → ℝ → ℝ≥0∞ := fun N x ↦
    (∑ ι ∈ (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.univ : Finset Bool),
      ‖sharpDyadic1D F ι f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hmeasS : ∀ N, AEMeasurable (S N) volume := fun N ↦
    (Finset.aemeasurable_fun_sum _ fun ι _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hmonoS : Monotone (fun N x ↦ S N x) := fun N₁ N₂ hN x ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset
      (Finset.product_subset_product (Finset.Ioc_subset_Ioc (by omega) (by omega))
        Finset.Subset.rfl)) (by norm_num)
  have hsup : ∀ x, (∑' ι : ℤ × Bool, ‖sharpDyadic1D F ι f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
      ⨆ N : ℕ, S N x := fun x ↦ by
    rw [← ENNReal.iSup_rpow_of_pos (by norm_num)]
    congr 1
    rw [tsum_eq_iSup_sum]
    refine le_antisymm (iSup_le fun s ↦ ?_)
      (iSup_le fun N ↦ le_iSup (fun s : Finset (ℤ × Bool) ↦ ∑ ι ∈ s,
        ‖sharpDyadic1D F ι f x‖ₑ ^ 2)
        ((Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.univ : Finset Bool)))
    let M : ℕ := s.sup (fun ι ↦ ι.1.natAbs + 1)
    refine le_trans (Finset.sum_le_sum_of_subset ?_)
      (le_iSup (fun N : ℕ ↦ ∑ ι ∈ (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ,
        ‖sharpDyadic1D F ι f x‖ₑ ^ 2) M)
    intro ι hι
    have hle : ι.1.natAbs + 1 ≤ M := Finset.le_sup (f := fun ι : ℤ × Bool ↦ ι.1.natAbs + 1) hι
    rw [Finset.mem_product]
    refine ⟨Finset.mem_Ioc.2 (by omega), Finset.mem_univ _⟩
  simp_rw [hsup]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm hmeasS (.of_forall fun x a b hab ↦ hmonoS hab x)]
  refine iSup_le fun N ↦ ?_
  let s : Finset (ℤ × Bool) := (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let a : Fin s.card → ℝ := fun i ↦
    if (e i).1.2 then (2 : ℝ) ^ (e i).1.1 else -((2 : ℝ) ^ ((e i).1.1 + 1))
  let b : Fin s.card → ℝ := fun i ↦
    if (e i).1.2 then (2 : ℝ) ^ ((e i).1.1 + 1) else -((2 : ℝ) ^ (e i).1.1)
  have hab : ∀ i, a i ≤ b i := fun i ↦ by
    dsimp [a, b]
    split_ifs
    · exact zpow_le_zpow_right₀ one_le_two (by omega)
    · exact neg_le_neg (zpow_le_zpow_right₀ one_le_two (by omega))
  let g : Fin s.card → Lp F 2 (volume : Measure ℝ) := fun i ↦
    Lp.fourierMultiplierCLM F (homSmoothSymbolLp (e i).1.1) f +
      Lp.fourierMultiplierCLM F (homSmoothSymbolLp ((e i).1.1 + 1)) f
  have hS_eq : S N = fun x ↦
      (∑ i : Fin s.card, ‖intervalProj1D F (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    ext x
    simp only [S]
    congr 1
    rw [← Finset.sum_coe_sort s (fun ι ↦ ‖sharpDyadic1D F ι f x‖ₑ ^ 2),
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hproj : sharpDyadic1D F (e i).1 f = intervalProj1D F (a i) (b i) (g i) := by
      rw [sharpDyadic1D_eq_comp_smooth (e i).1 f, sharpDyadic1D_eq_intervalProj1D (e i).1]
      dsimp [a, b, g]
      cases (e i).1.2 <;> rfl
    rw [hproj]
  have hbound_g : ∀ᵐ x ∂(volume : Measure ℝ),
      (∑ i : Fin s.card, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        4 * (∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    have hadd : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin s.card,
        g i x = Lp.fourierMultiplierCLM F (homSmoothSymbolLp (e i).1.1) f x +
          Lp.fourierMultiplierCLM F (homSmoothSymbolLp ((e i).1.1 + 1)) f x :=
      ae_all_iff.2 fun i ↦ Lp.coeFn_add _ _
    filter_upwards [hadd] with x hx
    have hsum : ∑ i : Fin s.card, ‖g i x‖ₑ ^ 2 ≤
        16 * ∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2 := by
      have hstep1 : ∑ i : Fin s.card, ‖g i x‖ₑ ^ 2 ≤
          4 * (∑ ι ∈ s, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp ι.1) f x‖ₑ ^ 2 +
            ∑ ι ∈ s, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp (ι.1 + 1)) f x‖ₑ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_coe_sort s,
          ← Equiv.sum_comp e]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hx i]
        calc ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp (e i).1.1) f x +
              Lp.fourierMultiplierCLM F (homSmoothSymbolLp ((e i).1.1 + 1)) f x‖ₑ ^ 2
            ≤ (‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp (e i).1.1) f x‖ₑ +
                ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp ((e i).1.1 + 1)) f x‖ₑ) ^ 2 := by
              gcongr; exact eNorm_add_le _ _
          _ ≤ 4 * (‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp (e i).1.1) f x‖ₑ ^ 2 +
                ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp ((e i).1.1 + 1)) f x‖ₑ ^ 2) :=
              ennreal_add_sq_le_four_mul _ _
      have hterm1 : ∑ ι ∈ s, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp ι.1) f x‖ₑ ^ 2 ≤
          2 * ∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2 := by
        have hrew : ∑ ι ∈ s, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp ι.1) f x‖ₑ ^ 2 =
            2 * ∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
              ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2 := by
          rw [show s = (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ from rfl,
            Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hrew]
        gcongr
        exact sum_le_tsum (α := ℝ≥0∞) _
      have hterm2 : ∑ ι ∈ s, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp (ι.1 + 1)) f x‖ₑ ^ 2 ≤
          2 * ∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2 := by
        have hrew : ∑ ι ∈ s, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp (ι.1 + 1)) f x‖ₑ ^ 2 =
            2 * ∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ),
              ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp (k + 1)) f x‖ₑ ^ 2 := by
          rw [show s = (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ from rfl,
            Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hrew]
        gcongr
        have hinj : Function.Injective (fun k : ℤ ↦ k + 1) := fun k₁ k₂ h ↦ by
          dsimp at h; omega
        rw [← Finset.sum_image (f := fun k : ℤ ↦
          ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2)
          (fun k₁ _ k₂ _ h ↦ hinj h)]
        exact sum_le_tsum (α := ℝ≥0∞) _
      calc ∑ i : Fin s.card, ‖g i x‖ₑ ^ 2
          ≤ 4 * (2 * ∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2 +
              2 * ∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) :=
            hstep1.trans (by gcongr)
        _ = 16 * ∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2 := by ring
    have h16 : (16 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 4 := by
      rw [show (16 : ℝ≥0∞) = (4 : ℝ≥0∞) ^ (2 : ℝ) by norm_num,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
    calc (∑ i : Fin s.card, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
        ≤ (16 * ∑' k : ℤ,
            ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) :=
          ENNReal.rpow_le_rpow hsum (by norm_num)
      _ = 4 * (∑' k : ℤ,
            ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h16]
  have hmeas_g : AEStronglyMeasurable
      (fun x ↦ (∑ i : Fin s.card, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hmeas_hom : AEStronglyMeasurable
      (fun x ↦ (∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
      volume :=
    ((AEMeasurable.tsum fun k ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  calc eLpNorm (S N) p volume
      ≤ C_I * eLpNorm (fun x ↦ (∑ i : Fin s.card, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
        rw [hS_eq]; exact hC_I s.card a b hab g
    _ ≤ C_I * eLpNorm (fun x ↦ (4 : ℝ≥0∞) *
          (∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume := by
        gcongr
        exact eLpNorm_mono_eNorm_ae hmeas_g (hbound_g.mono fun x hx ↦ by simpa using hx)
    _ = C_I * (4 * eLpNorm (fun x ↦
          (∑' k : ℤ, ‖Lp.fourierMultiplierCLM F (homSmoothSymbolLp k) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume) := by
        congr 1
        exact eLpNorm_const_mul_ennreal hmeas_hom
    _ ≤ C_I * (4 * (C_LP * eLpNorm f p volume)) := by gcongr; exact hC_LP f
    _ = ↑(4 * C_I * C_LP) * eLpNorm f p volume := by push_cast; ring

end OneDimSharpDyadicLP

end TauCeti.PDE


