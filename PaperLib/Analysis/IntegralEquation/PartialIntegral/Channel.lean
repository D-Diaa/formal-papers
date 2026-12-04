module

public import PaperLib.Analysis.IntegralEquation.PartialIntegral.Operators
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic

import PaperLib.Analysis.IntegralEquation.PartialIntegral.TensorSum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Fiber Operators, Channel Resolvents, and Channel Spectra on Product $L^2$ Spaces

Fiber-operator analysis, norm continuity without metric assumptions, disjoint Borel
step-approximation of channel resolvents, exact channel spectra, and absence of discrete spectra
for channel operators $W_1 = M_{k_0} - (K_1 \mathbin{\widehat{\otimes}} I)$ and
$W_2 = M_{k_0} - (I \mathbin{\widehat{\otimes}} K_2)$ on $L^2(\nu_1 \otimes \nu_2; \mathbb{C})$
over compact topological measure spaces.

## Main declarations

- **Fiber potentials & operators**: `fiberPotentialLeft`, `fiberPotentialRight`,
  `continuous_fiberPotentialLeft`, `continuous_fiberPotentialRight`, `fiberOpLeft`,
  `fiberOpRight`, `adjoint_fiberOpLeft`, `adjoint_fiberOpRight`, `isSelfAdjoint_fiberOpLeft`,
  `isSelfAdjoint_fiberOpRight`, `norm_fiberOpLeft_sub_le`, `norm_fiberOpRight_sub_le`,
  `continuous_fiberOpLeft`, `continuous_fiberOpRight`, `continuous_ringInverse_fiberOpLeft_sub`,
  `continuous_ringInverse_fiberOpRight_sub`, `exists_bound_ringInverse_fiberOpLeft_sub`.
- **Step-approximation & channel spectra**: `isUnit_channelLeftCLM_sub_of_notMem_iUnion`,
  `spectrum_channelLeftCLM_subset_iUnion`, `exists_step_approx_resolvent_channelLeftCLM`,
  `iUnion_spectrum_fiberOpLeft_subset_channelLeftCLM`, `spectrum_channelLeftCLM`,
  `spectrum_channelRightCLM`, `spectrum_continuousRealMulCLM_subset_channelLeftCLM`,
  `spectrum_continuousRealMulCLM_subset_channelRightCLM`.
- **Empty discrete spectrum under `IsAtomless`**: `not_finiteDimensional_ker_channelLeftCLM`,
  `not_finiteDimensional_ker_channelRightCLM`, `essentialSpectrum_channelLeftCLM_eq_spectrum`,
  `discreteSpectrum_channelLeftCLM_eq_empty`, `essentialSpectrum_channelRightCLM_eq_spectrum`,
  `discreteSpectrum_channelRightCLM_eq_empty`.
- **Non-vacuity witnesses**: `witness_unitIcc_channelLeftCLM_spectrum_and_discreteSpectrum`,
  `witness_atomic_channelRightCLM_discreteSpectrum`.
-/

public section

noncomputable section

open Function Filter Set PaperLib.MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Auxiliary operator, measure, and swap-conjugation helpers -/

section AuxHelpers

private lemma isUnit_sub_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (z : ℂ) :
    IsUnit (T - z • (1 : E →L[ℂ] E)) ↔ z ∉ spectrum ℂ T := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

private lemma exists_unit_norm_sub_smul_lt_of_mem_spectrum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z ∈ spectrum ℂ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : H, ‖f‖ = 1 ∧ ‖(T - z • (1 : H →L[ℂ] H)) f‖ < ε := by
  by_contra hall; push Not at hall
  let A : H →L[ℂ] H := T - z • (1 : H →L[ℂ] H)
  have hbound (x : H) : ε * ‖x‖ ≤ ‖A x‖ := by
    by_cases hx0 : x = 0; · simp [hx0]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hAu := hall (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne'])
    rw [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hAu
    exact (le_inv_mul_iff₀' hpos).mp hAu
  have hz_star : star z = z := by
    have hzr := hT.mem_spectrum_eq_re hz
    conv_lhs => rw [hzr]
    rw [Complex.star_def, Complex.conj_ofReal, ← hzr]
  have hAsa : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff, star_sub, hT.star_eq, star_smul, star_one, hz_star]
  let c : ℝ≥0 := ⟨ε, hε.le⟩
  have hanti : AntilipschitzWith c⁻¹ A := A.antilipschitz_of_bound (K := c⁻¹) fun x ↦ by
    rw [NNReal.coe_inv, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < c from hε), mul_comm]
    exact hbound x
  have hunit : IsUnit A := by
    rw [ContinuousLinearMap.isUnit_iff_bijective,
      ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
    refine ⟨?_, ⟨c⁻¹, hanti⟩⟩
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    have hAx0 : A x = 0 := inner_self_eq_zero.mp <| by
      have h1 : ⟪A (A x), x⟫_ℂ = 0 := hx (A (A x)) ⟨A x, rfl⟩
      rwa [← ContinuousLinearMap.adjoint_inner_right, hAsa.adjoint_eq] at h1
    exact norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by simpa [hAx0] using hbound x) hε) (norm_nonneg x))
  exact ((isUnit_sub_smul_iff T z).mp hunit) hz

private lemma exists_unit_indicator_supported_in {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {s : Set Ω} (hs : MeasurableSet s) (hpos : 0 < μ s) :
    ∃ g : Lp ℂ 2 μ, ‖g‖ = 1 ∧ ∀ᵐ y ∂μ, y ∉ s → g y = 0 := by
  obtain ⟨t, htm, hts, ht_pos, ht_fin⟩ := IsSemifinite.exists_pos_lt_top hs hpos
  let g₀ : Lp ℂ 2 μ := indicatorConstLp 2 htm ht_fin.ne (1 : ℂ)
  have hg₀_pos : 0 < ‖g₀‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos ht_pos.ne' ht_fin.ne) _
  refine ⟨((‖g₀‖⁻¹ : ℝ) : ℂ) • g₀, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le),
      inv_mul_cancel₀ hg₀_pos.ne']
  · filter_upwards [Lp.coeFn_smul ((‖g₀‖⁻¹ : ℝ) : ℂ) g₀,
      indicatorConstLp_coeFn (p := 2) (hs := htm) (hμs := ht_fin.ne) (c := (1 : ℂ))]
      with y hsm hind hys
    rw [hsm, Pi.smul_apply, hind, Set.indicator_of_notMem (fun h ↦ hys (hts h)), smul_zero]

private lemma opensMeasurableSpace_prod_swap {Ω₁ Ω₂ : Type*}
    [TopologicalSpace Ω₁] [TopologicalSpace Ω₂] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [OpensMeasurableSpace (Ω₁ × Ω₂)] : OpensMeasurableSpace (Ω₂ × Ω₁) where
  borel_le := MeasurableSpace.generateFrom_le fun U hU ↦ by
    simpa [Set.preimage_preimage] using measurable_swap (hU.preimage continuous_swap).measurableSet

private lemma isOpenPosMeasure_prod {Ω₁ Ω₂ : Type*}
    [TopologicalSpace Ω₁] [TopologicalSpace Ω₂] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₂]
    [ν₁.IsOpenPosMeasure] [ν₂.IsOpenPosMeasure] : (ν₁.prod ν₂).IsOpenPosMeasure where
  open_pos := by
    rintro U hU ⟨⟨x, y⟩, hxy⟩
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.mp hU x y hxy
    have hprod_pos : (ν₁.prod ν₂) (u ×ˢ v) ≠ 0 := by
      rw [Measure.prod_prod]
      exact mul_ne_zero (hu.measure_ne_zero ν₁ ⟨x, hxu⟩) (hv.measure_ne_zero ν₂ ⟨y, hyv⟩)
    exact ne_of_gt ((pos_iff_ne_zero.mpr hprod_pos).trans_le (measure_mono huv))

private def swapProdIso {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂] :
    Lp ℂ 2 (ν₁.prod ν₂) ≃ₗᵢ[ℂ] Lp ℂ 2 (ν₂.prod ν₁) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁))
    (Measure.measurePreserving_swap (μ := ν₁) (ν := ν₂))
    (.of_forall fun _ ↦ rfl)

private lemma prodMul_clm_ext {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {T₁ T₂ : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂)}
    (h : ∀ f g, T₁ (Lp.prodMul f g) = T₂ (Lp.prodMul f g)) : T₁ = T₂ := by
  let U := (HilbertTensor.fubiniIsometry ℂ ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap
  have hc : T₁ ∘L U = T₂ ∘L U := HilbertTensor.hom_ext fun f g ↦ by
    change T₁ (HilbertTensor.fubiniIsometry ℂ ν₁ ν₂ (HilbertTensor.tmul ℂ f g)) =
      T₂ (HilbertTensor.fubiniIsometry ℂ ν₁ ν₂ (HilbertTensor.tmul ℂ f g))
    rw [HilbertTensor.fubiniIsometry_tmul]; exact h f g
  exact ContinuousLinearMap.ext fun F ↦ by
    simpa [U] using DFunLike.congr_fun hc ((HilbertTensor.fubiniIsometry ℂ ν₁ ν₂).symm F)

private lemma swapProdIso_prodMul {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (f : Lp ℂ 2 ν₁) (g : Lp ℂ 2 ν₂) :
    swapProdIso ν₁ ν₂ (Lp.prodMul f g) = Lp.prodMul g f := Lp.ext <| by
  have hmp := (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁)).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁))
      (Measure.measurePreserving_swap (μ := ν₁) (ν := ν₂))
      (.of_forall fun _ ↦ rfl) (Lp.prodMul f g),
    hmp.ae_eq_comp (Lp.coeFn_prodMul f g), Lp.coeFn_prodMul g f] with p h1 h2 h3
  have h1' : (swapProdIso ν₁ ν₂ (Lp.prodMul f g) : Ω₂ × Ω₁ → ℂ) p = Lp.prodMul f g p.swap := h1
  have h2' : Lp.prodMul f g p.swap = f p.2 * g p.1 := h2
  rw [h1', h3, h2', mul_comm]

private lemma swapProdIso_conj_partialRightCLM {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    (swapProdIso ν₁ ν₂).conjStarAlgEquiv (partialRightCLM ν₁ K₂) = partialLeftCLM ν₁ K₂ :=
  prodMul_clm_ext fun g f ↦ by
    have hsymm := (swapProdIso ν₁ ν₂).symm_apply_eq.mpr (swapProdIso_prodMul ν₁ ν₂ f g).symm
    change swapProdIso ν₁ ν₂ (partialRightCLM ν₁ K₂ ((swapProdIso ν₁ ν₂).symm (Lp.prodMul g f))) = _
    rw [hsymm, partialRightCLM_prodMul, swapProdIso_prodMul, partialLeftCLM_prodMul]

private def swapPotential {Ω₁ Ω₂ : Type*} [TopologicalSpace Ω₁] [TopologicalSpace Ω₂]
    (k₀ : C(Ω₁ × Ω₂, ℝ)) : C(Ω₂ × Ω₁, ℝ) :=
  k₀.comp ⟨Prod.swap, continuous_swap⟩

private lemma swapProdIso_conj_continuousRealMulCLM {Ω₁ Ω₂ : Type*}
    [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁]
    [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂]
    [OpensMeasurableSpace (Ω₁ × Ω₂)] [OpensMeasurableSpace (Ω₂ × Ω₁)]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (k₀ : C(Ω₁ × Ω₂, ℝ)) :
    (swapProdIso ν₁ ν₂).conjStarAlgEquiv (continuousRealMulCLM (ν₁.prod ν₂) k₀) =
      continuousRealMulCLM (ν₂.prod ν₁) (swapPotential k₀) := by
  refine ContinuousLinearMap.ext fun G ↦ Lp.ext ?_
  have hmp := (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁)).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁))
      (Measure.measurePreserving_swap (μ := ν₁) (ν := ν₂))
      (.of_forall fun _ ↦ rfl)
      (continuousRealMulCLM (ν₁.prod ν₂) k₀ ((swapProdIso ν₁ ν₂).symm G)),
    hmp.ae_eq_comp (continuousRealMulCLM_ae (ν₁.prod ν₂) k₀ ((swapProdIso ν₁ ν₂).symm G)),
    hmp.ae_eq_comp (Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
      (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁))
      (Measure.measurePreserving_swap (μ := ν₁) (ν := ν₂))
      (.of_forall fun _ ↦ rfl) G),
    continuousRealMulCLM_ae (ν₂.prod ν₁) (swapPotential k₀) G] with p h1 h2 h3 h4
  have h1' : (((swapProdIso ν₁ ν₂).conjStarAlgEquiv
      (continuousRealMulCLM (ν₁.prod ν₂) k₀)) G : Ω₂ × Ω₁ → ℂ) p =
      (continuousRealMulCLM (ν₁.prod ν₂) k₀ ((swapProdIso ν₁ ν₂).symm G)) p.swap := h1
  have h2' : (continuousRealMulCLM (ν₁.prod ν₂) k₀ ((swapProdIso ν₁ ν₂).symm G)) p.swap =
      (k₀ p.swap : ℂ) * ((swapProdIso ν₁ ν₂).symm G) p.swap := h2
  have h3' : ((swapProdIso ν₁ ν₂).symm G : Ω₁ × Ω₂ → ℂ) p.swap = G p := h3
  rw [h1', h4, h2', h3']; rfl

private lemma swapProdIso_conj_channelRightCLM {Ω₁ Ω₂ : Type*}
    [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁]
    [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂]
    [OpensMeasurableSpace (Ω₁ × Ω₂)] [OpensMeasurableSpace (Ω₂ × Ω₁)]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (k₀ : C(Ω₁ × Ω₂, ℝ)) (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    (swapProdIso ν₁ ν₂).conjStarAlgEquiv (channelRightCLM ν₁ ν₂ k₀ K₂) =
      channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ := by
  rw [channelRightCLM_def, channelLeftCLM_def, map_sub,
    swapProdIso_conj_continuousRealMulCLM, swapProdIso_conj_partialRightCLM]

private lemma spectrum_eq_of_conj {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {A : E →L[ℂ] E} {B : F →L[ℂ] F} (h : e.conjStarAlgEquiv A = B) :
    spectrum ℂ A = spectrum ℂ B := by
  rw [← h]; exact (AlgEquiv.spectrum_eq e.conjStarAlgEquiv.toAlgEquiv A).symm

private lemma ring_mul_sub_proj {R : Type*} [Ring R] {L L_i r P : R} (hr : L_i * r = 1) :
    L * (r * P) - P = (L - L_i) * r * P := by
  rw [sub_mul, hr, sub_mul, one_mul, mul_assoc]

private lemma ring_proj_mul_sub {R : Type*} [Ring R] {L L_i r P : R}
    (hcomm : Commute L P) (hr : r * L_i = 1) :
    r * P * L - P = r * (L - L_i) * P := by
  rw [mul_assoc, ← hcomm.eq, ← mul_assoc, mul_sub, sub_mul, hr, one_mul]

end AuxHelpers

/-! ### Fiber potentials, fiber operators, and norm continuity -/

section FiberOperators

variable {Ω₁ Ω₂ : Type*} [TopologicalSpace Ω₁] [TopologicalSpace Ω₂]

/-- Left fiber potential $x \mapsto k_0(x, y)$ in $C(\Omega_1, \mathbb{R})$. -/
def fiberPotentialLeft (k₀ : C(Ω₁ × Ω₂, ℝ)) (y : Ω₂) : C(Ω₁, ℝ) :=
  ⟨fun x ↦ k₀ (x, y), k₀.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Definitional unfolding of `fiberPotentialLeft`. -/
theorem fiberPotentialLeft_def (k₀ : C(Ω₁ × Ω₂, ℝ)) (y : Ω₂) :
    fiberPotentialLeft k₀ y =
      ⟨fun x ↦ k₀ (x, y), k₀.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by rfl

@[simp, grind =] theorem fiberPotentialLeft_apply (k₀ : C(Ω₁ × Ω₂, ℝ)) (y : Ω₂) (x : Ω₁) :
    fiberPotentialLeft k₀ y x = k₀ (x, y) := by rfl

/-- Right fiber potential $y \mapsto k_0(x, y)$ in $C(\Omega_2, \mathbb{R})$. -/
def fiberPotentialRight (k₀ : C(Ω₁ × Ω₂, ℝ)) (x : Ω₁) : C(Ω₂, ℝ) :=
  ⟨fun y ↦ k₀ (x, y), k₀.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Definitional unfolding of `fiberPotentialRight`. -/
theorem fiberPotentialRight_def (k₀ : C(Ω₁ × Ω₂, ℝ)) (x : Ω₁) :
    fiberPotentialRight k₀ x =
      ⟨fun y ↦ k₀ (x, y), k₀.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by rfl

@[simp, grind =] theorem fiberPotentialRight_apply (k₀ : C(Ω₁ × Ω₂, ℝ)) (x : Ω₁) (y : Ω₂) :
    fiberPotentialRight k₀ x y = k₀ (x, y) := by rfl

private lemma fiberPotentialRight_eq_swap (k₀ : C(Ω₁ × Ω₂, ℝ)) (x : Ω₁) :
    fiberPotentialRight k₀ x = fiberPotentialLeft (swapPotential k₀) x := by rfl

/-- For compact `Ω₁`, `y ↦ fiberPotentialLeft k₀ y` is continuous into `C(Ω₁, ℝ)`. -/
theorem continuous_fiberPotentialLeft [CompactSpace Ω₁] (k₀ : C(Ω₁ × Ω₂, ℝ)) :
    Continuous (fiberPotentialLeft k₀) := by
  rw [continuous_iff_continuousAt]; intro y₀
  rw [Metric.continuousAt_iff']; intro ε hε
  let W : Set (Ω₁ × Ω₂) := {p | |k₀ p - k₀ (p.1, y₀)| < ε / 2}
  have hW_open : IsOpen W := isOpen_lt
    ((k₀.continuous.sub (k₀.continuous.comp (continuous_fst.prodMk continuous_const))).abs)
    continuous_const
  have hsub : (Set.univ : Set Ω₁) ×ˢ ({y₀} : Set Ω₂) ⊆ W := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    have hy0 : y = y₀ := Set.mem_singleton_iff.mp hy
    change |k₀ (x, y) - k₀ (x, y₀)| < ε / 2
    rw [hy0]; simpa using half_pos hε
  obtain ⟨U, V, -, hV_open, hU_univ, hy₀V, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hsub
  refine Filter.mem_of_superset (hV_open.mem_nhds (hy₀V rfl)) fun y hyV ↦ ?_
  change dist (fiberPotentialLeft k₀ y) (fiberPotentialLeft k₀ y₀) < ε; rw [dist_eq_norm]
  have hle : ‖fiberPotentialLeft k₀ y - fiberPotentialLeft k₀ y₀‖ ≤ ε / 2 :=
    (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x ↦
      (show |k₀ (x, y) - k₀ (x, y₀)| < ε / 2 from hUV ⟨hU_univ (Set.mem_univ x), hyV⟩).le
  linarith

/-- For compact `Ω₂`, `x ↦ fiberPotentialRight k₀ x` is continuous into `C(Ω₂, ℝ)`. -/
theorem continuous_fiberPotentialRight [CompactSpace Ω₂] (k₀ : C(Ω₁ × Ω₂, ℝ)) :
    Continuous (fiberPotentialRight k₀) :=
  continuous_fiberPotentialLeft (swapPotential k₀)

section FiberOps
variable [CompactSpace Ω₁] [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]

/-- Left fiber operator $h_1(y) = M_{k_0(\cdot, y)} - K_1$ on $L^2(\nu_1; \mathbb{C})$. -/
def fiberOpLeft (ν₁ : Measure Ω₁) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (y : Ω₂) : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁ :=
  continuousRealMulCLM ν₁ (fiberPotentialLeft k₀ y) - K₁

/-- Definitional unfolding of `fiberOpLeft`. -/
theorem fiberOpLeft_def (ν₁ : Measure Ω₁) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (y : Ω₂) :
    fiberOpLeft ν₁ k₀ K₁ y = continuousRealMulCLM ν₁ (fiberPotentialLeft k₀ y) - K₁ := by rfl

@[simp, grind =] theorem adjoint_fiberOpLeft (ν₁ : Measure Ω₁) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (y : Ω₂) :
    (fiberOpLeft ν₁ k₀ K₁ y).adjoint = fiberOpLeft ν₁ k₀ K₁.adjoint y := by
  rw [fiberOpLeft_def, map_sub, adjoint_continuousRealMulCLM, fiberOpLeft_def]

/-- `fiberOpLeft` is self-adjoint whenever `K₁` is self-adjoint. -/
theorem isSelfAdjoint_fiberOpLeft (ν₁ : Measure Ω₁) (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsSelfAdjoint K₁) (y : Ω₂) :
    IsSelfAdjoint (fiberOpLeft ν₁ k₀ K₁ y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_fiberOpLeft, hK₁.adjoint_eq]

/-- Operator-norm Lipschitz bound for `fiberOpLeft`. -/
theorem norm_fiberOpLeft_sub_le (ν₁ : Measure Ω₁) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (y y' : Ω₂) :
    ‖fiberOpLeft ν₁ k₀ K₁ y - fiberOpLeft ν₁ k₀ K₁ y'‖ ≤
      ‖fiberPotentialLeft k₀ y - fiberPotentialLeft k₀ y'‖ := by
  rw [show fiberOpLeft ν₁ k₀ K₁ y - fiberOpLeft ν₁ k₀ K₁ y' =
      continuousRealMulCLM ν₁ (fiberPotentialLeft k₀ y - fiberPotentialLeft k₀ y') by
    rw [fiberOpLeft_def, fiberOpLeft_def, continuousRealMulCLM_sub]; abel]
  exact norm_continuousRealMulCLM_le ν₁ _

/-- Operator-norm continuity of `y ↦ fiberOpLeft ν₁ k₀ K₁ y`. -/
theorem continuous_fiberOpLeft (ν₁ : Measure Ω₁) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) : Continuous (fiberOpLeft ν₁ k₀ K₁) := by
  rw [continuous_iff_continuousAt]; intro y₀
  rw [Metric.continuousAt_iff']; intro ε hε
  refine Filter.mem_of_superset
    (Metric.continuousAt_iff'.mp (continuous_fiberPotentialLeft k₀).continuousAt ε hε) fun y hy ↦ ?_
  change dist (fiberOpLeft ν₁ k₀ K₁ y) (fiberOpLeft ν₁ k₀ K₁ y₀) < ε
  change dist (fiberPotentialLeft k₀ y) (fiberPotentialLeft k₀ y₀) < ε at hy
  rw [dist_eq_norm] at hy ⊢; exact (norm_fiberOpLeft_sub_le ν₁ k₀ K₁ y y₀).trans_lt hy

/-- Continuity of `y ↦ Ring.inverse (fiberOpLeft ν₁ k₀ K₁ y - z • 1)` away from fiber spectra. -/
theorem continuous_ringInverse_fiberOpLeft_sub (ν₁ : Measure Ω₁) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) {z : ℂ}
    (hz : z ∉ ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) :
    Continuous (fun y : Ω₂ ↦
      Ring.inverse (fiberOpLeft ν₁ k₀ K₁ y - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))) := by
  rw [continuous_iff_continuousAt]; intro y₀
  obtain ⟨u, hu⟩ := (isUnit_sub_smul_iff (fiberOpLeft ν₁ k₀ K₁ y₀) z).mpr
    fun h ↦ hz (Set.mem_iUnion.mpr ⟨y₀, h⟩)
  have hinv : ContinuousAt Ring.inverse (fiberOpLeft ν₁ k₀ K₁ y₀ - z • 1) := by
    rw [← hu]; exact NormedRing.inverse_continuousAt u
  have hshift : Continuous (fun y : Ω₂ ↦
      fiberOpLeft ν₁ k₀ K₁ y - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁)) :=
    (continuous_fiberOpLeft ν₁ k₀ K₁).sub continuous_const
  exact ContinuousAt.comp (g := Ring.inverse) hinv hshift.continuousAt

/-- Uniform norm bound on the fiberwise resolvent over compact `Ω₂`. -/
theorem exists_bound_ringInverse_fiberOpLeft_sub [CompactSpace Ω₂]
    (ν₁ : Measure Ω₁) (k₀ : C(Ω₁ × Ω₂, ℝ)) (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) {z : ℂ}
    (hz : z ∉ ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Ω₂,
      ‖Ring.inverse (fiberOpLeft ν₁ k₀ K₁ y - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_ringInverse_fiberOpLeft_sub ν₁ k₀ K₁ hz).continuousOn
  exact ⟨max C 0, le_max_right C 0, fun y ↦ (hC y (Set.mem_univ y)).trans (le_max_left C 0)⟩

end FiberOps

section FiberOpsRight
variable [CompactSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂]

/-- Right fiber operator $h_2(x) = M_{k_0(x, \cdot)} - K_2$ on $L^2(\nu_2; \mathbb{C})$. -/
def fiberOpRight (ν₂ : Measure Ω₂) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) (x : Ω₁) : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂ :=
  continuousRealMulCLM ν₂ (fiberPotentialRight k₀ x) - K₂

/-- Definitional unfolding of `fiberOpRight`. -/
theorem fiberOpRight_def (ν₂ : Measure Ω₂) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) (x : Ω₁) :
    fiberOpRight ν₂ k₀ K₂ x = continuousRealMulCLM ν₂ (fiberPotentialRight k₀ x) - K₂ := by rfl

private lemma fiberOpRight_eq_swap (ν₂ : Measure Ω₂) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) (x : Ω₁) :
    fiberOpRight ν₂ k₀ K₂ x = fiberOpLeft ν₂ (swapPotential k₀) K₂ x := by rfl

@[simp, grind =] theorem adjoint_fiberOpRight (ν₂ : Measure Ω₂) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) (x : Ω₁) :
    (fiberOpRight ν₂ k₀ K₂ x).adjoint = fiberOpRight ν₂ k₀ K₂.adjoint x :=
  adjoint_fiberOpLeft ν₂ (swapPotential k₀) K₂ x

/-- `fiberOpRight` is self-adjoint whenever `K₂` is self-adjoint. -/
theorem isSelfAdjoint_fiberOpRight (ν₂ : Measure Ω₂) (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsSelfAdjoint K₂) (x : Ω₁) :
    IsSelfAdjoint (fiberOpRight ν₂ k₀ K₂ x) :=
  isSelfAdjoint_fiberOpLeft ν₂ (swapPotential k₀) hK₂ x

/-- Operator-norm Lipschitz bound for `fiberOpRight`. -/
theorem norm_fiberOpRight_sub_le (ν₂ : Measure Ω₂) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) (x x' : Ω₁) :
    ‖fiberOpRight ν₂ k₀ K₂ x - fiberOpRight ν₂ k₀ K₂ x'‖ ≤
      ‖fiberPotentialRight k₀ x - fiberPotentialRight k₀ x'‖ :=
  norm_fiberOpLeft_sub_le ν₂ (swapPotential k₀) K₂ x x'

/-- Operator-norm continuity of `x ↦ fiberOpRight ν₂ k₀ K₂ x`. -/
theorem continuous_fiberOpRight (ν₂ : Measure Ω₂) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) : Continuous (fiberOpRight ν₂ k₀ K₂) :=
  continuous_fiberOpLeft ν₂ (swapPotential k₀) K₂

/-- Continuity of the right fiberwise resolvent away from fiber spectra. -/
theorem continuous_ringInverse_fiberOpRight_sub (ν₂ : Measure Ω₂) (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) {z : ℂ}
    (hz : z ∉ ⋃ x : Ω₁, spectrum ℂ (fiberOpRight ν₂ k₀ K₂ x)) :
    Continuous (fun x : Ω₁ ↦
      Ring.inverse (fiberOpRight ν₂ k₀ K₂ x - z • (1 : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂))) :=
  continuous_ringInverse_fiberOpLeft_sub ν₂ (swapPotential k₀) K₂ hz

end FiberOpsRight

end FiberOperators

/-! ### Step-approximation of channel resolvents and exact channel spectra -/

section IndicatorHelpers

private def indicatorLpTop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) : Lp ℂ ∞ μ :=
  (memLp_top_of_bound (aestronglyMeasurable_const.indicator hs) (1 : ℝ)
    (.of_forall fun y ↦ by by_cases hy : y ∈ s <;> simp [hy])).toLp
    (Set.indicator s (fun _ ↦ (1 : ℂ)))

private lemma coeFn_indicatorLpTop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) :
    (indicatorLpTop μ hs : Ω → ℂ) =ᵐ[μ] Set.indicator s (fun _ ↦ (1 : ℂ)) :=
  MemLp.coeFn_toLp _

private lemma fiberProj_adj {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    {s : Set Ω₂} (hs : MeasurableSet s) :
    (fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ hs)).adjoint =
      fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ hs) := by
  rw [adjoint_fiberMulRightCLM]
  congr 1; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (indicatorLpTop ν₂ hs), coeFn_indicatorLpTop ν₂ hs] with y hst hi
  rw [hst, Pi.star_apply, hi]; by_cases hy : y ∈ s <;> simp [hy]

private lemma fiberProj_idem {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    {s : Set Ω₂} (hs : MeasurableSet s) :
    fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ hs) ∘L fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ hs) =
      fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ hs) := by
  rw [fiberMulRightCLM_def, ← partialRightCLM_comp,
    Lp.multiplicationOperator_comp_multiplicationOperator]
  congr 2; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_mul (indicatorLpTop ν₂ hs) (indicatorLpTop ν₂ hs),
    coeFn_indicatorLpTop ν₂ hs] with y hm hi
  rw [hm, Pi.mul_apply, hi]; by_cases hy : y ∈ s <;> simp [hy]

private lemma fiberProj_orth {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    {s t : Set Ω₂} (hs : MeasurableSet s) (ht : MeasurableSet t) (hdisj : Disjoint s t) :
    fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ hs) ∘L fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ ht) =
      0 := by
  rw [fiberMulRightCLM_def, fiberMulRightCLM_def, ← partialRightCLM_comp,
    Lp.multiplicationOperator_comp_multiplicationOperator]
  have h0 : indicatorLpTop ν₂ hs * indicatorLpTop ν₂ ht = 0 := Lp.ext <| by
    filter_upwards [Lp.coeFn_mul (indicatorLpTop ν₂ hs) (indicatorLpTop ν₂ ht),
      coeFn_indicatorLpTop ν₂ hs, coeFn_indicatorLpTop ν₂ ht, Lp.coeFn_zero ℂ ∞ ν₂]
      with y hm hi hj hz
    rw [hm, Pi.mul_apply, hi, hj, hz, Pi.zero_apply]
    by_cases hy : y ∈ s; · simp [hy, Set.disjoint_left.mp hdisj hy]
    · simp [hy]
  rw [h0, Lp.multiplicationOperator_zero, partialRightCLM_zero]

private lemma sum_fiberMulRight_indicator_eq_one {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] {m : ℕ} {A : Fin m → Set Ω₂}
    (hAm : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A))
    (hcov : ⋃ i, A i = Set.univ) :
    ∑ i : Fin m, fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i)) = 1 := by
  have hsum_fn : ∀ (s : Finset (Fin m)),
      ∀ᵐ y ∂ν₂, (∑ i ∈ s, indicatorLpTop ν₂ (hAm i) : Lp ℂ ∞ ν₂) y =
        ∑ i ∈ s, (indicatorLpTop ν₂ (hAm i) : Ω₂ → ℂ) y := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℂ ∞ ν₂] with y hy; simpa using hy
    | insert a t hat ih =>
      filter_upwards [Lp.coeFn_add (indicatorLpTop ν₂ (hAm a)) (∑ i ∈ t, indicatorLpTop ν₂ (hAm i)),
        ih] with y hadd ht
      rw [Finset.sum_insert hat, hadd, Pi.add_apply, ht, Finset.sum_insert hat]
  have hsum_top : ∑ i : Fin m, indicatorLpTop ν₂ (hAm i) = (1 : Lp ℂ ∞ ν₂) := Lp.ext <| by
    filter_upwards [hsum_fn Finset.univ, ae_all_iff.mpr fun i ↦ coeFn_indicatorLpTop ν₂ (hAm i),
      Lp.coeFn_one (E := ℂ) (μ := ν₂)] with y hsum hall' h1
    rw [hsum, h1, Pi.one_apply]
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ y)
    rw [Finset.sum_eq_single i₀]
    · simp [hall' i₀, hi₀]
    · intro j _ hjne
      rw [hall' j, Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hjne.symm) hi₀)]
    · intro hni; exact absurd (Finset.mem_univ i₀) hni
  have hlin : ∀ s : Finset (Fin m),
      ∑ i ∈ s, fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i)) =
        fiberMulRightCLM ν₁ ν₂ (∑ i ∈ s, indicatorLpTop ν₂ (hAm i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [fiberMulRightCLM_def]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, ih, fiberMulRightCLM_def,
        fiberMulRightCLM_def, fiberMulRightCLM_def, ← partialRightCLM_add,
        ← Lp.multiplicationOperator_add]
  rw [hlin Finset.univ, hsum_top, fiberMulRightCLM_def,
    show Lp.multiplicationOperator (E := ℂ) (1 : Lp ℂ ∞ ν₂) = .id ℂ (Lp ℂ 2 ν₂) by
      simpa [ContinuousLinearMap.one_def] using
        Lp.multiplicationOperator_algebraMap (E := ℂ) (μ := ν₂) (1 : ℂ),
    partialRightCLM_id]; rfl

private lemma norm_sum_sq_of_pairwise_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} {v : Fin m → H} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i : Fin m, v i‖ ^ 2 = ∑ i : Fin m, ‖v i‖ ^ 2 := by
  have hinner : ⟪∑ i : Fin m, v i, ∑ j : Fin m, v j⟫_ℂ =
      ∑ i : Fin m, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · simp [inner_self_eq_norm_sq_to_K]
    · intro j _ hji; exact horth hji.symm
    · intro hni; exact absurd (Finset.mem_univ i) hni
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
  change (∑ i : Fin m, ((‖v i‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

private lemma norm_sum_comp_proj_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] {m : ℕ} {A : Fin m → Set Ω₂}
    (hAm : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A))
    (hcov : ⋃ i, A i = Set.univ)
    (D : Fin m → Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))
    (hcomm : ∀ i j, Commute (D i) (fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm j))))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i (F : Lp ℂ 2 (ν₁.prod ν₂)),
      ‖D i (fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i)) F)‖ ≤
        C * ‖fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i)) F‖) :
    ‖∑ i : Fin m, D i ∘L fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i))‖ ≤ C := by
  let P (i : Fin m) := fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i))
  have hP_sum : ∑ i : Fin m, P i = 1 := sum_fiberMulRight_indicator_eq_one ν₁ ν₂ hAm hdisj hcov
  have horth_app {i j : Fin m} (hij : i ≠ j) (x y : Lp ℂ 2 (ν₁.prod ν₂)) :
      ⟪P i x, P j y⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, fiberProj_adj,
      show P i (P j y) = (P i ∘L P j) y from rfl,
      fiberProj_orth ν₁ ν₂ (hAm i) (hAm j) (hdisj hij), zero_apply, inner_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun F ↦ ?_
  have hnormF_sq : ∑ i : Fin m, ‖P i F‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [← norm_sum_sq_of_pairwise_orthogonal (fun i j hij ↦ horth_app hij F F)]
    have hsumF : ∑ i : Fin m, P i F = F := by simpa [sum_apply] using DFunLike.congr_fun hP_sum F
    rw [hsumF]
  have hfix (i : Fin m) : P i (D i (P i F)) = D i (P i F) := by
    have hc := DFunLike.congr_fun (hcomm i i).eq (P i F)
    have hid := DFunLike.congr_fun (fiberProj_idem ν₁ ν₂ (hAm i)) F
    change D i (P i (P i F)) = P i (D i (P i F)) at hc
    change P i (P i F) = P i F at hid; rw [← hc, hid]
  have horth_DF : Pairwise fun i j ↦ ⟪D i (P i F), D j (P j F)⟫_ℂ = 0 := fun i j hij ↦ by
    dsimp only; rw [← hfix i, ← hfix j]; exact horth_app hij _ _
  have hsq : ‖(∑ i : Fin m, D i ∘L P i) F‖ ^ 2 ≤ (C * ‖F‖) ^ 2 := by
    rw [sum_apply]; change ‖∑ i : Fin m, D i (P i F)‖ ^ 2 ≤ _
    rw [norm_sum_sq_of_pairwise_orthogonal horth_DF]
    calc ∑ i : Fin m, ‖D i (P i F)‖ ^ 2
        ≤ ∑ i : Fin m, (C * ‖P i F‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hbound i F) 2
      _ = C ^ 2 * ∑ i : Fin m, ‖P i F‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (C * ‖F‖) ^ 2 := by rw [hnormF_sq, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg F))).mp hsq

private lemma partialLeftCLM_continuousRealMulCLM {Ω₁ Ω₂ : Type*}
    [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]
    [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace (Ω₁ × Ω₂)]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂] (g : C(Ω₁, ℝ)) :
    partialLeftCLM ν₂ (continuousRealMulCLM ν₁ g) =
      continuousRealMulCLM (ν₁.prod ν₂) (g.comp ContinuousMap.fst) := by
  refine ContinuousLinearMap.ext fun F ↦ Lp.ext ?_
  rw [show partialLeftCLM ν₂ (continuousRealMulCLM ν₁ g) =
      fiberMulLeftCLM ν₁ ν₂ (continuousRealToLpTop ν₁ g) by
    rw [fiberMulLeftCLM_def, continuousRealMulCLM_def]]
  filter_upwards [fiberMulLeftCLM_ae ν₁ ν₂ (continuousRealToLpTop ν₁ g) F,
    (Measure.quasiMeasurePreserving_fst (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
      (coeFn_continuousRealToLpTop ν₁ g),
    continuousRealMulCLM_ae (ν₁.prod ν₂) (g.comp ContinuousMap.fst) F] with p hp1 hp2 hp3
  have hp2' : (continuousRealToLpTop ν₁ g : Ω₁ → ℂ) p.1 = (g p.1 : ℂ) := hp2
  rw [hp1, hp3, hp2']; rfl

end IndicatorHelpers

section ChannelResolvent

variable {Ω₁ Ω₂ : Type*}
  [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]
  [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂]
  [OpensMeasurableSpace (Ω₁ × Ω₂)]

private lemma exists_disjoint_open_cover_osc {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {k₀ : C(α × β, ℝ)} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (y : Fin m → β) (A : Fin m → Set β),
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ ⋃ i, A i = Set.univ ∧
      ∀ i, ∀ q ∈ A i, ‖fiberPotentialLeft k₀ q - fiberPotentialLeft k₀ (y i)‖ < δ := by
  let U (y₀ : β) : Set β := {q | ‖fiberPotentialLeft k₀ q - fiberPotentialLeft k₀ y₀‖ < δ}
  have hU_open (y₀ : β) : IsOpen (U y₀) :=
    isOpen_lt ((continuous_fiberPotentialLeft k₀).sub continuous_const).norm continuous_const
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open fun q _ ↦
    Set.mem_iUnion.mpr ⟨q, by simpa [U] using hδ⟩
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let y (i : Fin t.card) : β := (e i).1
  let A (i : Fin t.card) : Set β := U (y i) \ ⋃ (j : Fin t.card) (_ : j < i), U (y j)
  refine ⟨t.card, y, A, fun i ↦ (hU_open (y i)).measurableSet.diff
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hU_open (y j)).measurableSet),
    fun i j hij ↦ ?_, Set.eq_univ_of_forall fun q ↦ ?_, fun i q hq ↦ hq.1⟩
  · wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Set.disjoint_left.mpr fun q hqi hqj ↦ hqj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hqi.1⟩)
  · obtain ⟨y₀, hy₀t, hqy₀⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ q))
    let S : Finset (Fin t.card) := Finset.univ.filter fun i ↦ q ∈ U (y i)
    have hS_ne : S.Nonempty := ⟨e.symm ⟨y₀, hy₀t⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [y] using hqy₀⟩⟩
    refine Set.mem_iUnion.mpr ⟨S.min' hS_ne, (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2,
      fun hprev ↦ ?_⟩
    obtain ⟨j, hji, hqj⟩ := Set.mem_iUnion₂.mp hprev
    exact (not_le_of_gt hji) (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hqj⟩))

private lemma norm_channelLeft_sub_fiber_le_of_ae_vanish (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ)) (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁)
    (z : ℂ) (y₀ : Ω₂) {V : Set Ω₂} {δ : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ q ∈ V, ‖fiberPotentialLeft k₀ q - fiberPotentialLeft k₀ y₀‖ ≤ δ)
    {F : Lp ℂ 2 (ν₁.prod ν₂)} (hF_vanish : ∀ᵐ p : Ω₁ × Ω₂ ∂(ν₁.prod ν₂), p.2 ∉ V → F p = 0) :
    ‖((channelLeftCLM ν₁ ν₂ k₀ K₁ - z • (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))) -
        partialLeftCLM ν₂ (fiberOpLeft ν₁ k₀ K₁ y₀ - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))) F‖ ≤
      δ * ‖F‖ := by
  have heq : (channelLeftCLM ν₁ ν₂ k₀ K₁ -
      z • (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))) -
      partialLeftCLM ν₂ (fiberOpLeft ν₁ k₀ K₁ y₀ - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁)) =
      continuousRealMulCLM (ν₁.prod ν₂)
        (k₀ - (fiberPotentialLeft k₀ y₀).comp ContinuousMap.fst) := by
    rw [channelLeftCLM_def, fiberOpLeft_def, partialLeftCLM_sub, partialLeftCLM_sub,
      partialLeftCLM_continuousRealMulCLM, partialLeftCLM_smul, continuousRealMulCLM_sub]
    have hid : partialLeftCLM (𝕜 := ℂ) (ν₁ := ν₁) ν₂ (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) = 1 :=
      partialLeftCLM_id
    rw [hid]; abel
  rw [heq]
  have hpt : ∀ᵐ p ∂(ν₁.prod ν₂),
      ‖(continuousRealMulCLM (ν₁.prod ν₂)
          (k₀ - (fiberPotentialLeft k₀ y₀).comp ContinuousMap.fst) F) p‖ ≤
        ‖((δ : ℂ) • F) p‖ := by
    filter_upwards [continuousRealMulCLM_ae (ν₁.prod ν₂) _ F, Lp.coeFn_smul (δ : ℂ) F,
      hF_vanish] with p hmul hsmul hvan
    rw [hmul, hsmul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hδ]
    by_cases hp : p.2 ∈ V
    · exact mul_le_mul_of_nonneg_right ((ContinuousMap.norm_coe_le_norm
        (fiberPotentialLeft k₀ p.2 - fiberPotentialLeft k₀ y₀) p.1).trans (hosc p.2 hp))
        (norm_nonneg _)
    · rw [hvan hp, norm_zero, mul_zero, mul_zero]
  calc ‖continuousRealMulCLM (ν₁.prod ν₂) _ F‖ ≤ ‖(δ : ℂ) • F‖ := Lp.norm_le_norm_of_ae_le hpt
    _ = δ * ‖F‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]

/-- Norm estimate for `(channelLeftCLM - z • 1) (Lp.prodMul f g)` when `g` is supported in a
neighborhood `V` of `y₀` of fiber oscillation at most `δ`. -/
theorem norm_channelLeftCLM_sub_smul_prodMul_le (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ)) (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁)
    (z : ℂ) (y₀ : Ω₂) {V : Set Ω₂} {δ : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ q ∈ V, ‖fiberPotentialLeft k₀ q - fiberPotentialLeft k₀ y₀‖ ≤ δ)
    (f : Lp ℂ 2 ν₁) (g : Lp ℂ 2 ν₂) (hg_supp : ∀ᵐ y ∂ν₂, y ∉ V → g y = 0) :
    ‖(channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) (Lp.prodMul f g)‖ ≤
      δ * (‖f‖ * ‖g‖) + ‖(fiberOpLeft ν₁ k₀ K₁ y₀ - z • 1) f‖ * ‖g‖ := by
  let L := channelLeftCLM ν₁ ν₂ k₀ K₁ - z • (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))
  let L₀ := partialLeftCLM ν₂ (fiberOpLeft ν₁ k₀ K₁ y₀ - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))
  have hvan : ∀ᵐ p : Ω₁ × Ω₂ ∂(ν₁.prod ν₂), p.2 ∉ V → (Lp.prodMul f g) p = 0 := by
    filter_upwards [Lp.coeFn_prodMul f g,
      (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually hg_supp]
      with p hprod hsupp hpV
    rw [hprod, hsupp hpV, mul_zero]
  have h1 := norm_channelLeft_sub_fiber_le_of_ae_vanish ν₁ ν₂ k₀ K₁ z y₀ hδ hosc hvan
  rw [Lp.norm_prodMul] at h1
  have h2 : ‖L₀ (Lp.prodMul f g)‖ = ‖(fiberOpLeft ν₁ k₀ K₁ y₀ - z • 1) f‖ * ‖g‖ := by
    rw [partialLeftCLM_prodMul, Lp.norm_prodMul]
  have hsplit : L (Lp.prodMul f g) = (L - L₀) (Lp.prodMul f g) + L₀ (Lp.prodMul f g) := by
    simp [sub_apply]
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add h1 h2.le)

variable [OpensMeasurableSpace Ω₂]

private lemma exists_step_approx_of_pos (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) {z : ℂ}
    (hz : z ∉ ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (y : Fin m → Ω₂) (A : Fin m → Set Ω₂) (hAm : ∀ i, MeasurableSet (A i)),
      let r₁ (q : Ω₂) :=
        Ring.inverse (fiberOpLeft ν₁ k₀ K₁ q - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))
      let S := ∑ i : Fin m,
        partialLeftCLM ν₂ (r₁ (y i)) ∘L fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i))
      let L := channelLeftCLM ν₁ ν₂ k₀ K₁ -
        z • (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))
      ‖L ∘L S - 1‖ ≤ ε ∧ ‖S ∘L L - 1‖ ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_ringInverse_fiberOpLeft_sub ν₁ k₀ K₁ hz
  let δ : ℝ := ε / (M + 1); have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨m, y, A, hAm, hdisj, hcov, hosc⟩ := exists_disjoint_open_cover_osc (k₀ := k₀) hδ
  let r₁ (q : Ω₂) :=
    Ring.inverse (fiberOpLeft ν₁ k₀ K₁ q - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))
  let P (i : Fin m) := fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i))
  let L := channelLeftCLM ν₁ ν₂ k₀ K₁ - z • (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))
  let L_i (i : Fin m) :=
    partialLeftCLM ν₂ (fiberOpLeft ν₁ k₀ K₁ (y i) - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))
  have hunit (q : Ω₂) : IsUnit (fiberOpLeft ν₁ k₀ K₁ q - z • 1) :=
    (isUnit_sub_smul_iff _ z).mpr fun h ↦ hz (Set.mem_iUnion.mpr ⟨q, h⟩)
  have hcomm_L (j : Fin m) : Commute L (P j) :=
    (commute_channelLeftCLM_fiberMulRightCLM ν₁ ν₂ k₀ K₁ _).sub_left
      (Commute.smul_left (Commute.one_left _) _)
  have hcomm_pl (T : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (j : Fin m) :
      Commute (partialLeftCLM ν₂ T) (P j) := by
    rw [show P j = partialRightCLM ν₁ (Lp.multiplicationOperator (indicatorLpTop ν₂ (hAm j))) from
      fiberMulRightCLM_def _ _ _]
    exact commute_partialLeftCLM_partialRightCLM _ _
  have hP_sum : ∑ i : Fin m, P i = 1 := sum_fiberMulRight_indicator_eq_one ν₁ ν₂ hAm hdisj hcov
  have hδM : δ * M ≤ ε := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have hvan (i : Fin m) (G : Lp ℂ 2 (ν₁.prod ν₂)) :
      ∀ᵐ p : Ω₁ × Ω₂ ∂(ν₁.prod ν₂), p.2 ∉ A i → (P i G) p = 0 := by
    filter_upwards [fiberMulRightCLM_ae ν₁ ν₂ (indicatorLpTop ν₂ (hAm i)) G,
      (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
        (coeFn_indicatorLpTop ν₂ (hAm i))] with p hPG hind hpA
    have hind' : (indicatorLpTop ν₂ (hAm i) : Ω₂ → ℂ) p.2 = 0 := by
      change (indicatorLpTop ν₂ (hAm i) : Ω₂ → ℂ) p.2 =
        Set.indicator (A i) (fun _ ↦ (1 : ℂ)) p.2 at hind
      rw [hind, Set.indicator_of_notMem hpA]
    rw [hPG, hind', zero_mul]
  refine ⟨m, y, A, hAm, ?_, ?_⟩
  · have hr_right (i : Fin m) : L_i i * partialLeftCLM ν₂ (r₁ (y i)) = 1 := by
      change partialLeftCLM ν₂ _ ∘L partialLeftCLM ν₂ _ = 1; rw [← partialLeftCLM_comp]
      change partialLeftCLM ν₂ ((fiberOpLeft ν₁ k₀ K₁ (y i) - z • 1) * r₁ (y i)) = 1
      rw [Ring.mul_inverse_cancel _ (hunit (y i))]; exact partialLeftCLM_id
    have hrewrite : L ∘L (∑ i : Fin m, partialLeftCLM ν₂ (r₁ (y i)) ∘L P i) - 1 =
        ∑ i : Fin m, ((L - L_i i) ∘L partialLeftCLM ν₂ (r₁ (y i))) ∘L P i := by
      change L * (∑ i : Fin m, partialLeftCLM ν₂ (r₁ (y i)) * P i) - 1 = _
      rw [Finset.mul_sum]; conv_lhs => rw [← hP_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ ring_mul_sub_proj (hr_right i)
    rw [hrewrite]
    refine (norm_sum_comp_proj_le ν₁ ν₂ hAm hdisj hcov
      (fun i ↦ (L - L_i i) ∘L partialLeftCLM ν₂ (r₁ (y i)))
      (fun i j ↦ ((hcomm_L j).sub_left (hcomm_pl _ j)).mul_left (hcomm_pl _ j))
      (mul_nonneg hδ.le hM0) fun i F ↦ ?_).trans hδM
    have hpf : partialLeftCLM ν₂ (r₁ (y i)) (P i F) =
        P i (partialLeftCLM ν₂ (r₁ (y i)) (P i F)) := by
      have hc := DFunLike.congr_fun (hcomm_pl (r₁ (y i)) i).eq (P i F)
      have hid := DFunLike.congr_fun (fiberProj_idem ν₁ ν₂ (hAm i)) F
      change partialLeftCLM ν₂ (r₁ (y i)) (P i (P i F)) =
        P i (partialLeftCLM ν₂ (r₁ (y i)) (P i F)) at hc
      change P i (P i F) = P i F at hid; rw [← hc, hid]
    rw [ContinuousLinearMap.comp_apply, hpf]
    calc ‖(L - L_i i) (P i (partialLeftCLM ν₂ (r₁ (y i)) (P i F)))‖
        ≤ δ * ‖P i (partialLeftCLM ν₂ (r₁ (y i)) (P i F))‖ :=
          norm_channelLeft_sub_fiber_le_of_ae_vanish ν₁ ν₂ k₀ K₁ z (y i) hδ.le
            (fun q hq ↦ (hosc i q hq).le) (hvan i _)
      _ = δ * ‖partialLeftCLM ν₂ (r₁ (y i)) (P i F)‖ := by rw [← hpf]
      _ ≤ (δ * M) * ‖P i F‖ := by
          have h1 := ((partialLeftCLM ν₂ (r₁ (y i))).le_opNorm (P i F)).trans
            (mul_le_mul_of_nonneg_right ((norm_partialLeftCLM_le _).trans (hM (y i)))
              (norm_nonneg _))
          linarith [mul_le_mul_of_nonneg_left h1 hδ.le]
  · have hr_left (i : Fin m) : partialLeftCLM ν₂ (r₁ (y i)) * L_i i = 1 := by
      change partialLeftCLM ν₂ _ ∘L partialLeftCLM ν₂ _ = 1; rw [← partialLeftCLM_comp]
      change partialLeftCLM ν₂ (r₁ (y i) * (fiberOpLeft ν₁ k₀ K₁ (y i) - z • 1)) = 1
      rw [Ring.inverse_mul_cancel _ (hunit (y i))]; exact partialLeftCLM_id
    have hrewrite : (∑ i : Fin m, partialLeftCLM ν₂ (r₁ (y i)) ∘L P i) ∘L L - 1 =
        ∑ i : Fin m, (partialLeftCLM ν₂ (r₁ (y i)) ∘L (L - L_i i)) ∘L P i := by
      change (∑ i : Fin m, partialLeftCLM ν₂ (r₁ (y i)) * P i) * L - 1 = _
      rw [Finset.sum_mul]; conv_lhs => rw [← hP_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ ring_proj_mul_sub (hcomm_L i) (hr_left i)
    rw [hrewrite]
    refine (norm_sum_comp_proj_le ν₁ ν₂ hAm hdisj hcov
      (fun i ↦ partialLeftCLM ν₂ (r₁ (y i)) ∘L (L - L_i i))
      (fun i j ↦ (hcomm_pl _ j).mul_left ((hcomm_L j).sub_left (hcomm_pl _ j)))
      (mul_nonneg hM0 hδ.le) fun i F ↦ ?_).trans (by rw [mul_comm]; exact hδM)
    calc ‖partialLeftCLM ν₂ (r₁ (y i)) ((L - L_i i) (P i F))‖
        ≤ ‖partialLeftCLM ν₂ (r₁ (y i))‖ * ‖(L - L_i i) (P i F)‖ :=
          (partialLeftCLM ν₂ (r₁ (y i))).le_opNorm _
      _ ≤ M * (δ * ‖P i F‖) := mul_le_mul ((norm_partialLeftCLM_le _).trans (hM (y i)))
          (norm_channelLeft_sub_fiber_le_of_ae_vanish ν₁ ν₂ k₀ K₁ z (y i) hδ.le
            (fun q hq ↦ (hosc i q hq).le) (hvan i F)) (norm_nonneg _) hM0
      _ = (M * δ) * ‖P i F‖ := by ring

/-- If `z ∉ ⋃ y, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)`, then `channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1`
is invertible. -/
theorem isUnit_channelLeftCLM_sub_of_notMem_iUnion (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) {z : ℂ}
    (hz : z ∉ ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) :
    IsUnit (channelLeftCLM ν₁ ν₂ k₀ K₁ -
      z • (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))) := by
  obtain ⟨m, y, A, hAm, hLS, hSL⟩ :=
    exists_step_approx_of_pos ν₁ ν₂ k₀ K₁ hz (by norm_num : (0 : ℝ) < 1 / 2)
  set r₁ := fun q : Ω₂ ↦
    Ring.inverse (fiberOpLeft ν₁ k₀ K₁ q - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))
  set S := ∑ i : Fin m,
    partialLeftCLM ν₂ (r₁ (y i)) ∘L fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm i))
  set L := channelLeftCLM ν₁ ν₂ k₀ K₁ - z • (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))
  let uR := Units.oneSub (1 - L * S) (by rw [norm_sub_rev]; exact hLS.trans_lt (by norm_num))
  let uL := Units.oneSub (1 - S * L) (by rw [norm_sub_rev]; exact hSL.trans_lt (by norm_num))
  have hright : L * (S * uR.inv) = 1 := by
    rw [← mul_assoc, show L * S = uR.val by simp [uR]]; exact uR.val_inv
  have hleft : (uL.inv * S) * L = 1 := by
    rw [mul_assoc, show S * L = uL.val by simp [uL]]; exact uL.inv_val
  have heq_inv : uL.inv * S = S * uR.inv := calc
    uL.inv * S = (uL.inv * S) * (L * (S * uR.inv)) := by rw [hright, mul_one]
    _ = ((uL.inv * S) * L) * (S * uR.inv) := by simp only [mul_assoc]
    _ = S * uR.inv := by rw [hleft, one_mul]
  exact ⟨⟨L, S * uR.inv, hright, heq_inv ▸ hleft⟩, rfl⟩

/-- The spectrum of `channelLeftCLM` is contained in the union of the fiber spectra. -/
theorem spectrum_channelLeftCLM_subset_iUnion (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) :
    spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) ⊆
      ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y) := fun z hz ↦ by
  by_contra hnot
  exact ((isUnit_sub_smul_iff _ z).mp
    (isUnit_channelLeftCLM_sub_of_notMem_iUnion ν₁ ν₂ k₀ K₁ hnot)) hz

/-- Operator-norm step-approximation of the channel resolvent `R₁ = (W₁ - z)⁻¹`. -/
theorem exists_step_approx_resolvent_channelLeftCLM (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) {z : ℂ}
    (hz : z ∉ ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) :
    ∃ (m : ℕ → ℕ) (y : ∀ n, Fin (m n) → Ω₂) (A : ∀ n, Fin (m n) → Set Ω₂)
      (χ : ∀ n, Fin (m n) → Lp ℂ ∞ ν₂),
      (∀ n i, MeasurableSet (A n i) ∧
        (χ n i : Ω₂ → ℂ) =ᵐ[ν₂] Set.indicator (A n i) (fun _ ↦ (1 : ℂ))) ∧
      Tendsto (fun n ↦ ∑ i : Fin (m n),
        partialLeftCLM ν₂ (Ring.inverse (fiberOpLeft ν₁ k₀ K₁ (y n i) - z • 1)) ∘L
          fiberMulRightCLM ν₁ ν₂ (χ n i))
        atTop (𝓝 (Ring.inverse (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1))) := by
  have hLunit := isUnit_channelLeftCLM_sub_of_notMem_iUnion ν₁ ν₂ k₀ K₁ hz
  let L := channelLeftCLM ν₁ ν₂ k₀ K₁ - z • (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))
  let R₁ := Ring.inverse L
  choose m y A hAm _ hSL using fun n : ℕ ↦
    exists_step_approx_of_pos ν₁ ν₂ k₀ K₁ hz (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  refine ⟨m, y, A, fun n i ↦ indicatorLpTop ν₂ (hAm n i),
    fun n i ↦ ⟨hAm n i, coeFn_indicatorLpTop ν₂ (hAm n i)⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ‖R₁‖)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · let S := ∑ i : Fin (m n),
      partialLeftCLM ν₂ (Ring.inverse (fiberOpLeft ν₁ k₀ K₁ (y n i) - z • 1)) ∘L
        fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm n i))
    have hdiff : S - R₁ = (S * L - 1) * R₁ := by
      rw [sub_mul, mul_assoc, Ring.mul_inverse_cancel L hLunit, mul_one, one_mul]
    exact (hdiff ▸ norm_mul_le (S * L - 1) R₁).trans
      (mul_le_mul_of_nonneg_right (hSL n) (norm_nonneg R₁))
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
      (tendsto_const_nhds (x := ‖R₁‖))

/-- Every fiber spectral point lies in the spectrum of `channelLeftCLM` when `ν₂` is open-positive
and `K₁` is self-adjoint. -/
theorem iUnion_spectrum_fiberOpLeft_subset_channelLeftCLM (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [ν₂.IsOpenPosMeasure] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsSelfAdjoint K₁) :
    ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y) ⊆ spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) := by
  intro z hz; obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion.mp hz; by_contra hnot
  obtain ⟨u, hu⟩ := (isUnit_sub_smul_iff (channelLeftCLM ν₁ ν₂ k₀ K₁) z).mpr hnot
  let B := u.inv; let ε : ℝ := 1 / (4 * (‖B‖ + 1)); have hε : 0 < ε := by positivity
  obtain ⟨f, hf1, hflt⟩ := exists_unit_norm_sub_smul_lt_of_mem_spectrum
    (isSelfAdjoint_fiberOpLeft ν₁ k₀ hK₁ y₀) hy₀ hε
  let V : Set Ω₂ := {q | ‖fiberPotentialLeft k₀ q - fiberPotentialLeft k₀ y₀‖ < ε}
  have hV_open : IsOpen V :=
    isOpen_lt ((continuous_fiberPotentialLeft k₀).sub continuous_const).norm continuous_const
  obtain ⟨g, hg1, hg_supp⟩ := exists_unit_indicator_supported_in (μ := ν₂) hV_open.measurableSet
    (hV_open.measure_pos ν₂ ⟨y₀, by simpa [V] using hε⟩)
  let F := Lp.prodMul f g
  have hLF : ‖(channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) F‖ < 2 * ε := by
    have hle := norm_channelLeftCLM_sub_smul_prodMul_le ν₁ ν₂ k₀ K₁ z y₀ hε.le
      (fun _ hq ↦ le_of_lt hq) f g hg_supp
    rw [hf1, hg1, mul_one, mul_one] at hle; linarith
  have hrec : B ((channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) F) = F := by
    have := DFunLike.congr_fun u.inv_val F; rwa [hu] at this
  have h1 : (1 : ℝ) ≤ ‖B‖ * (2 * ε) := calc
    (1 : ℝ) = ‖F‖ := by rw [Lp.norm_prodMul, hf1, hg1, mul_one]
    _ = ‖B ((channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) F)‖ := by rw [hrec]
    _ ≤ ‖B‖ * ‖(channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) F‖ := B.le_opNorm _
    _ ≤ ‖B‖ * (2 * ε) := mul_le_mul_of_nonneg_left hLF.le (norm_nonneg B)
  have hposB : (0 : ℝ) < ‖B‖ + 1 := by positivity
  have hlt1 : ‖B‖ * (2 * ε) < 1 := by
    dsimp only [ε]
    rw [show ‖B‖ * (2 * (1 / (4 * (‖B‖ + 1)))) = ‖B‖ / (2 * (‖B‖ + 1)) by field_simp; ring,
      div_lt_one (by linarith)]
    linarith [norm_nonneg B]
  linarith

/-- **Exact spectrum of the left channel operator**: for open-positive `ν₂` and self-adjoint `K₁`,
$\sigma(W_1) = \bigcup_{y \in \Omega_2} \sigma(h_1(y))$. -/
theorem spectrum_channelLeftCLM (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [ν₂.IsOpenPosMeasure] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsSelfAdjoint K₁) :
    spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) =
      ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y) :=
  Set.Subset.antisymm (spectrum_channelLeftCLM_subset_iUnion ν₁ ν₂ k₀ K₁)
    (iUnion_spectrum_fiberOpLeft_subset_channelLeftCLM ν₁ ν₂ k₀ hK₁)

/-- **Exact spectrum of the right channel operator**: for open-positive `ν₁` and self-adjoint `K₂`,
$\sigma(W_2) = \bigcup_{x \in \Omega_1} \sigma(h_2(x))$. -/
theorem spectrum_channelRightCLM (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [ν₁.IsOpenPosMeasure] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsSelfAdjoint K₂) :
    spectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) =
      ⋃ x : Ω₁, spectrum ℂ (fiberOpRight ν₂ k₀ K₂ x) := by
  have : OpensMeasurableSpace (Ω₂ × Ω₁) := opensMeasurableSpace_prod_swap
  rw [spectrum_eq_of_conj (swapProdIso ν₁ ν₂) (swapProdIso_conj_channelRightCLM ν₁ ν₂ k₀ K₂),
    spectrum_channelLeftCLM ν₂ ν₁ (swapPotential k₀) hK₂]
  simp_rw [fiberOpRight_eq_swap]

/-- For compact self-adjoint `K₁` and atomless open-positive `ν₁` with open-positive `ν₂`,
$\sigma(M_{k_0}) \subseteq \sigma(W_1)$. -/
theorem spectrum_continuousRealMulCLM_subset_channelLeftCLM (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [IsAtomless ν₁]
    [ν₁.IsOpenPosMeasure] [ν₂.IsOpenPosMeasure] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁) :
    spectrum ℂ (continuousRealMulCLM (ν₁.prod ν₂) k₀) ⊆
      spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) := by
  have : (ν₁.prod ν₂).IsOpenPosMeasure := isOpenPosMeasure_prod ν₁ ν₂
  rw [spectrum_continuousRealMulCLM (ν₁.prod ν₂) k₀, spectrum_channelLeftCLM ν₁ ν₂ k₀ hsa₁]
  rintro _ ⟨_, ⟨⟨x, y⟩, rfl⟩, rfl⟩
  refine Set.mem_iUnion.mpr ⟨y, ContinuousLinearMap.essentialSpectrum_subset_spectrum _ ?_⟩
  have hnegK : IsCompactOperator (-K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) := by
    simpa only [FunLike.coe_neg] using hK₁.neg
  rw [show fiberOpLeft ν₁ k₀ K₁ y = continuousRealMulCLM ν₁ (fiberPotentialLeft k₀ y) + (-K₁) by
      rw [fiberOpLeft_def, sub_eq_add_neg],
    ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator _ hnegK,
    essentialSpectrum_continuousRealMulCLM ν₁ (fiberPotentialLeft k₀ y)]
  exact ⟨k₀ (x, y), ⟨x, rfl⟩, rfl⟩

/-- For compact self-adjoint `K₂` and atomless open-positive `ν₂` with open-positive `ν₁`,
$\sigma(M_{k_0}) \subseteq \sigma(W_2)$. -/
theorem spectrum_continuousRealMulCLM_subset_channelRightCLM (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [IsAtomless ν₂]
    [ν₁.IsOpenPosMeasure] [ν₂.IsOpenPosMeasure] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    spectrum ℂ (continuousRealMulCLM (ν₁.prod ν₂) k₀) ⊆
      spectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) := by
  have : OpensMeasurableSpace (Ω₂ × Ω₁) := opensMeasurableSpace_prod_swap
  rw [spectrum_eq_of_conj (swapProdIso ν₁ ν₂) (swapProdIso_conj_continuousRealMulCLM ν₁ ν₂ k₀),
    spectrum_eq_of_conj (swapProdIso ν₁ ν₂) (swapProdIso_conj_channelRightCLM ν₁ ν₂ k₀ K₂)]
  exact spectrum_continuousRealMulCLM_subset_channelLeftCLM ν₂ ν₁ (swapPotential k₀) hK₂ hsa₂

end ChannelResolvent

/-! ### Infinite eigenspace multiplicity and empty discrete spectrum of channel operators -/

section ChannelDiscreteEmpty

variable {Ω₁ Ω₂ : Type*}
  [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁]
  [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂]
  [OpensMeasurableSpace (Ω₁ × Ω₂)]

/-- If `ν₂` is atomless, every nontrivial eigenspace of `channelLeftCLM ν₁ ν₂ k₀ K₁` is
infinite-dimensional. -/
theorem not_finiteDimensional_ker_channelLeftCLM (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [IsAtomless ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) {z : ℂ}
    {f : Lp ℂ 2 (ν₁.prod ν₂)} (hf0 : f ≠ 0)
    (hfker : f ∈ (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1).ker) :
    ¬ FiniteDimensional ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1).ker := by
  intro _
  let f₀ : Ω₁ × Ω₂ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_sm : StronglyMeasurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hf₀_ae : (f : Ω₁ × Ω₂ → ℂ) =ᵐ[ν₁.prod ν₂] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hgnorm_meas : Measurable (fun p : Ω₁ × Ω₂ ↦ ‖f₀ p‖ₑ) := hf₀_sm.eNorm
  let φ : Ω₂ → ℝ≥0∞ := fun y ↦ ∫⁻ x, ‖f₀ (x, y)‖ₑ ∂ν₁
  have hφ_meas : Measurable φ := hgnorm_meas.lintegral_prod_left
  let s : Set Ω₂ := {y | 0 < φ y}
  have hs_meas : MeasurableSet s := measurableSet_lt measurable_const hφ_meas
  have hs_pos : 0 < ν₂ s := by
    by_contra h0
    have hφ_ae : φ =ᵐ[ν₂] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (fun y hy ↦ pos_iff_ne_zero.mpr hy)
        (le_antisymm (not_lt.mp h0) bot_le)
    have hint0 : ∫⁻ p, ‖f₀ p‖ₑ ∂(ν₁.prod ν₂) = 0 := by
      rw [lintegral_prod_symm _ hgnorm_meas.aemeasurable]
      change ∫⁻ y, φ y ∂ν₂ = 0; rw [lintegral_congr_ae hφ_ae]; simp
    refine hf0 (Lp.ext ?_)
    filter_upwards [hf₀_ae, (lintegral_eq_zero_iff hgnorm_meas).mp hint0,
      Lp.coeFn_zero ℂ 2 (ν₁.prod ν₂)] with p hp1 hp2 hp3
    rw [hp1, hp3, Pi.zero_apply]; exact eNorm_eq_zero.mp hp2
  obtain ⟨A, hAm, hAs, hdisj, hmeas⟩ := exists_pairwiseDisjoint_pos_measure_subset hs_meas hs_pos
  let P (n : ℕ) := fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm n))
  let u (n : ℕ) := P n f
  have hu_ker (n : ℕ) : u n ∈ (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1).ker := by
    rw [LinearMap.mem_ker]
    have hcomm := (commute_channelLeftCLM_fiberMulRightCLM ν₁ ν₂ k₀ K₁
      (indicatorLpTop ν₂ (hAm n))).sub_left (Commute.smul_left (Commute.one_left (P n)) z)
    have heq := DFunLike.congr_fun hcomm.eq f
    change (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) (P n f) =
      P n ((channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) f) at heq
    have hf0' : (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) f = 0 := LinearMap.mem_ker.mp hfker
    change (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) (P n f) = 0
    rw [heq, hf0', map_zero]
  have hu_ne (n : ℕ) : u n ≠ 0 := fun hz ↦ by
    have hae_ind : ∀ᵐ p ∂(ν₁.prod ν₂), p.2 ∈ A n → f₀ p = 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (ν₁.prod ν₂),
        fiberMulRightCLM_ae ν₁ ν₂ (indicatorLpTop ν₂ (hAm n)) f, hf₀_ae,
        (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).tendsto_ae.eventually
          (coeFn_indicatorLpTop ν₂ (hAm n))] with p hp0 huf hf0e hind hpA
      have h1 : (indicatorLpTop ν₂ (hAm n) : Ω₂ → ℂ) p.2 = 1 := by
        change (indicatorLpTop ν₂ (hAm n) : Ω₂ → ℂ) p.2 =
          Set.indicator (A n) (fun _ ↦ (1 : ℂ)) p.2 at hind
        rw [hind, Set.indicator_of_mem hpA]
      have hu0 : (u n : Ω₁ × Ω₂ → ℂ) p = 0 := by rw [hz, hp0]; rfl
      rw [huf, h1, one_mul, hf0e] at hu0; exact hu0
    have hmeas_ind : Measurable (fun p : Ω₁ × Ω₂ ↦
        Set.indicator (A n) (fun _ ↦ (1 : ℝ≥0∞)) p.2 * ‖f₀ p‖ₑ) :=
      ((measurable_const.indicator (hAm n)).comp measurable_snd).mul hgnorm_meas
    have hprod0 : ∫⁻ p, Set.indicator (A n) (fun _ ↦ (1 : ℝ≥0∞)) p.2 * ‖f₀ p‖ₑ ∂(ν₁.prod ν₂) = 0 :=
      (lintegral_eq_zero_iff hmeas_ind).mpr <| hae_ind.mono fun p hp ↦ by
        by_cases hpA : p.2 ∈ A n <;> simp [hpA, hp]
    rw [lintegral_prod_symm _ hmeas_ind.aemeasurable] at hprod0
    have heq_in (y : Ω₂) :
        (∫⁻ x, Set.indicator (A n) (fun _ ↦ (1 : ℝ≥0∞)) y * ‖f₀ (x, y)‖ₑ ∂ν₁) =
          Set.indicator (A n) φ y := by by_cases hy : y ∈ A n <;> simp [hy, φ]
    simp_rw [heq_in] at hprod0; rw [lintegral_indicator (hAm n)] at hprod0
    have hpos_int : 0 < ∫⁻ y in A n, φ y ∂ν₂ :=
      (setLIntegral_pos_iff hφ_meas).mpr <| by
        rw [Set.inter_eq_right.mpr fun y hy ↦ (hAs n hy).ne']; exact (hmeas n).1
    exact hpos_int.ne' hprod0
  have hu_orth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℂ = 0 := fun m n hmn ↦ by
    dsimp only [u, P]
    rw [← ContinuousLinearMap.adjoint_inner_right, fiberProj_adj,
      show fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm m))
        (fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm n)) f) =
        (fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm m)) ∘L
          fiberMulRightCLM ν₁ ν₂ (indicatorLpTop ν₂ (hAm n))) f from rfl,
      fiberProj_orth ν₁ ν₂ (hAm m) (hAm n) (hdisj hmn), zero_apply, inner_zero_right]
  let v : ℕ → Lp ℂ 2 (ν₁.prod ν₂) := fun n ↦ ((‖u n‖⁻¹ : ℝ) : ℂ) • u n
  have hv_ortho : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun m n ↦ by
    by_cases hmn : m = n
    · subst hmn; have hpos : 0 < ‖u m‖ := norm_pos_iff.mpr (hu_ne m)
      have hn1 : ‖v m‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      simp [inner_self_eq_norm_sq_to_K, hn1]
    · simp [v, hmn, inner_smul_left, inner_smul_right, hu_orth hmn]
  let w : ℕ → (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1).ker :=
    fun n ↦ ⟨v n, Submodule.smul_mem _ _ (hu_ker n)⟩
  have hw_lin : LinearIndependent ℂ w :=
    hv_ortho.linearIndependent.of_comp (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1).ker.subtype
  have : Finite ℕ := hw_lin.finite
  exact _root_.not_finite ℕ

/-- If `ν₁` is atomless, every nontrivial eigenspace of `channelRightCLM ν₁ ν₂ k₀ K₂` is
infinite-dimensional. -/
theorem not_finiteDimensional_ker_channelRightCLM (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [IsAtomless ν₁] (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) {z : ℂ}
    {f : Lp ℂ 2 (ν₁.prod ν₂)} (hf0 : f ≠ 0)
    (hfker : f ∈ (channelRightCLM ν₁ ν₂ k₀ K₂ - z • 1).ker) :
    ¬ FiniteDimensional ℂ (channelRightCLM ν₁ ν₂ k₀ K₂ - z • 1).ker := by
  have : OpensMeasurableSpace (Ω₂ × Ω₁) := opensMeasurableSpace_prod_swap
  intro _; let e := swapProdIso ν₁ ν₂
  have hconj := swapProdIso_conj_channelRightCLM ν₁ ν₂ k₀ K₂
  have hgker : e f ∈ (channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ - z • 1).ker := by
    rw [LinearMap.mem_ker]
    have hf' : channelRightCLM ν₁ ν₂ k₀ K₂ f - z • f = 0 := LinearMap.mem_ker.mp hfker
    change channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ (e f) - z • e f = 0
    rw [← hconj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply,
      ← map_smul, ← map_sub, hf', map_zero]
  refine not_finiteDimensional_ker_channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂
    (fun h ↦ hf0 (e.injective (by simpa using h))) hgker ?_
  let φ : (channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ - z • 1).ker →ₗ[ℂ]
      (channelRightCLM ν₁ ν₂ k₀ K₂ - z • 1).ker :=
    { toFun := fun x ↦ ⟨e.symm x.1, by
        rw [LinearMap.mem_ker]
        have hstep : channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ x.1 =
            e (channelRightCLM ν₁ ν₂ k₀ K₂ (e.symm x.1)) := by
          simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
            (DFunLike.congr_fun hconj x.1).symm
        have hx : channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ x.1 - z • x.1 = 0 :=
          LinearMap.mem_ker.mp x.2
        have h1 : e (channelRightCLM ν₁ ν₂ k₀ K₂ (e.symm x.1) - z • e.symm x.1) = 0 := by
          rw [map_sub, map_smul, e.apply_symm_apply, ← hstep]; exact hx
        exact e.injective (by simpa using h1)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  exact FiniteDimensional.of_injective φ fun x y hxy ↦
    Subtype.ext (e.symm.injective (congrArg Subtype.val hxy))

/-- Under `[IsAtomless ν₂]` and `IsSelfAdjoint K₁`, every spectral value of `channelLeftCLM` lies
in its essential spectrum. -/
theorem essentialSpectrum_channelLeftCLM_eq_spectrum (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [IsAtomless ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsSelfAdjoint K₁) :
    ContinuousLinearMap.essentialSpectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) =
      spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) := by
  refine Set.Subset.antisymm (ContinuousLinearMap.essentialSpectrum_subset_spectrum _) fun z hz ↦ ?_
  by_contra hnot
  have hsa := isSelfAdjoint_channelLeftCLM ν₁ ν₂ k₀ hK₁
  have hfin := ((ContinuousLinearMap.mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint
    hsa).mp ⟨hz, hnot⟩).2.2
  have := ContinuousLinearMap.nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hsa ⟨hz, hnot⟩
  obtain ⟨⟨f, hfker⟩, hfne⟩ := exists_ne (0 : (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1).ker)
  exact not_finiteDimensional_ker_channelLeftCLM ν₁ ν₂ k₀ K₁
    (fun h0 ↦ hfne (Subtype.ext h0)) hfker hfin

/-- Under `[IsAtomless ν₂]` and `IsSelfAdjoint K₁`, `channelLeftCLM` has empty discrete spectrum. -/
theorem discreteSpectrum_channelLeftCLM_eq_empty (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [IsAtomless ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsSelfAdjoint K₁) :
    ContinuousLinearMap.discreteSpectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) = ∅ := by
  rw [ContinuousLinearMap.discreteSpectrum_def,
    essentialSpectrum_channelLeftCLM_eq_spectrum ν₁ ν₂ k₀ hK₁, Set.sdiff_self]

/-- Under `[IsAtomless ν₁]` and `IsSelfAdjoint K₂`, every spectral value of `channelRightCLM` lies
in its essential spectrum. -/
theorem essentialSpectrum_channelRightCLM_eq_spectrum (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [IsAtomless ν₁] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) =
      spectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) := by
  have : OpensMeasurableSpace (Ω₂ × Ω₁) := opensMeasurableSpace_prod_swap
  have hconj := swapProdIso_conj_channelRightCLM ν₁ ν₂ k₀ K₂
  rw [← ContinuousLinearMap.essentialSpectrum_conj (swapProdIso ν₁ ν₂), hconj,
    essentialSpectrum_channelLeftCLM_eq_spectrum ν₂ ν₁ (swapPotential k₀) hK₂,
    ← spectrum_eq_of_conj (swapProdIso ν₁ ν₂) hconj]

/-- Under `[IsAtomless ν₁]` and `IsSelfAdjoint K₂`, `channelRightCLM` has empty discrete
spectrum. -/
theorem discreteSpectrum_channelRightCLM_eq_empty (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] [IsAtomless ν₁] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.discreteSpectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) = ∅ := by
  rw [ContinuousLinearMap.discreteSpectrum_def,
    essentialSpectrum_channelRightCLM_eq_spectrum ν₁ ν₂ k₀ hK₂, Set.sdiff_self]

end ChannelDiscreteEmpty

/-! ### Non-vacuity positive and negative channel witnesses -/

section ChannelWitnesses

private lemma isCompactOperator_smulRight_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : H) :
    IsCompactOperator ((innerSL ℂ e).smulRight e) := by
  have hle : LinearMap.range (((innerSL ℂ e).smulRight e) : H →ₗ[ℂ] H) ≤ Submodule.span ℂ {e} := by
    rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have : FiniteDimensional ℂ (Submodule.span ℂ ({e} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e)
  have : FiniteDimensional ℂ (LinearMap.range (((innerSL ℂ e).smulRight e) : H →ₗ[ℂ] H)) :=
    Submodule.finiteDimensional_of_le hle
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp inferInstance)

private lemma isSelfAdjoint_smulRight_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) :
    IsSelfAdjoint ((innerSL ℂ e).smulRight e) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change ⟪⟪e, x⟫_ℂ • e, y⟫_ℂ = ⟪x, ⟪e, y⟫_ℂ • e⟫_ℂ
    simp only [inner_smul_left, inner_smul_right, inner_conj_symm]; ring

private lemma spectrum_neg_smulRight_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {e : H} (he : ‖e‖ = 1) :
    spectrum ℂ (-((innerSL ℂ e).smulRight e)) = ({-1, 0} : Set ℂ) := by
  let P : H →L[ℂ] H := (innerSL ℂ e).smulRight e
  have hPe : P e = e := by change ⟪e, e⟫_ℂ • e = e; simp [inner_self_eq_norm_sq_to_K, he]
  have hPP : P * P = P := ContinuousLinearMap.ext fun x ↦ by
    change ⟪e, ⟪e, x⟫_ℂ • e⟫_ℂ • e = ⟪e, x⟫_ℂ • e
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he]; simp
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz; by_contra hnot; push Not at hnot; rcases hnot with ⟨hzn1, hz0⟩
    have hz1 : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_of_add_eq_zero_left h)
    let A : H →L[ℂ] H := z • 1 + P
    let B : H →L[ℂ] H := z⁻¹ • 1 - (z * (z + 1))⁻¹ • P
    have hc1 : z⁻¹ - z * (z * (z + 1))⁻¹ - (z * (z + 1))⁻¹ = 0 := by field_simp [hz0, hz1]; ring
    have hc2 : z⁻¹ - (z * (z + 1))⁻¹ * z - (z * (z + 1))⁻¹ = 0 := by field_simp [hz0, hz1]; ring
    have hAB : A * B = 1 := ContinuousLinearMap.ext fun x ↦ by
      change z • (z⁻¹ • x - (z * (z + 1))⁻¹ • P x) + P (z⁻¹ • x - (z * (z + 1))⁻¹ • P x) = x
      rw [map_sub, map_smul, map_smul, show P (P x) = P x from DFunLike.congr_fun hPP x,
        smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul, smul_smul]
      rw [show x - (z * (z * (z + 1))⁻¹) • P x + (z⁻¹ • P x - (z * (z + 1))⁻¹ • P x) =
          x + (z⁻¹ - z * (z * (z + 1))⁻¹ - (z * (z + 1))⁻¹) • P x by module, hc1, zero_smul,
        add_zero]
    have hBA : B * A = 1 := ContinuousLinearMap.ext fun x ↦ by
      change z⁻¹ • (z • x + P x) - (z * (z + 1))⁻¹ • P (z • x + P x) = x
      rw [map_add, map_smul, show P (P x) = P x from DFunLike.congr_fun hPP x,
        smul_add, smul_smul, inv_mul_cancel₀ hz0, one_smul, smul_add, smul_smul]
      rw [show x + z⁻¹ • P x - (((z * (z + 1))⁻¹ * z) • P x + (z * (z + 1))⁻¹ • P x) =
          x + (z⁻¹ - (z * (z + 1))⁻¹ * z - (z * (z + 1))⁻¹) • P x by module, hc2, zero_smul,
        add_zero]
    exact (spectrum.mem_iff.mp hz) ⟨⟨A, B, hAB, hBA⟩, by
      rw [Algebra.algebraMap_eq_smul_one, sub_neg_eq_add]⟩
  · rintro (rfl | rfl)
    · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
      have he0 : ((-1 : ℂ) • (1 : H →L[ℂ] H) - (-P)) e =
          ((-1 : ℂ) • (1 : H →L[ℂ] H) - (-P)) 0 := by
        rw [map_zero, sub_neg_eq_add, add_apply, smul_apply, one_apply_eq_self, hPe, neg_one_smul,
          neg_add_cancel]
      have : e = 0 := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1 he0
      rw [this, norm_zero] at he; norm_num at he
    · exact ContinuousLinearMap.zero_mem_spectrum_of_isCompactOperator_not_finiteDimensional hinf
        (by simpa only [FunLike.coe_neg] using (isCompactOperator_smulRight_innerSL e).neg)

/-- Positive non-vacuity channel witness on compact `[0, 1] × [0, 1]` with `unitIccSubtypeMeasure`:
for $k_0 = 0$ and $K_1 = P_{\mathbf{1}}$, $\sigma(W_1) = \sigma_{\mathrm{ess}}(W_1) = \{-1, 0\}$
and $\sigma_d(W_1) = \emptyset$. -/
theorem witness_unitIcc_channelLeftCLM_spectrum_and_discreteSpectrum :
    let μ := unitIccSubtypeMeasure
    let e₀ : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)
    let K₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (innerSL ℂ e₀).smulRight e₀
    let W₁ := channelLeftCLM μ μ (0 : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) K₁
    spectrum ℂ W₁ = ({-1, 0} : Set ℂ) ∧
      ContinuousLinearMap.essentialSpectrum ℂ W₁ = ({-1, 0} : Set ℂ) ∧
      ContinuousLinearMap.discreteSpectrum ℂ W₁ = ∅ := by
  intro μ e₀ K₁ W₁
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul, probReal_univ]
    norm_num
  have : NeZero μ := ⟨fun h ↦ by have := measure_univ (μ := μ); rw [h] at this; simp at this⟩
  have hinf : ¬ FiniteDimensional ℂ (Lp ℂ 2 μ) := not_finiteDimensional_lp_two_of_isAtomless ℂ
  have hsa : IsSelfAdjoint K₁ := isSelfAdjoint_smulRight_innerSL e₀
  have hspec : spectrum ℂ W₁ = ({-1, 0} : Set ℂ) := by
    rw [spectrum_channelLeftCLM μ μ 0 hsa]
    have hfib (y : Set.Icc (0 : ℝ) 1) :
        fiberOpLeft μ (0 : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) K₁ y = -K₁ := by
      rw [fiberOpLeft_def, show fiberPotentialLeft (0 : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))
        y = 0 by ext; rfl, continuousRealMulCLM_zero, zero_sub]
    have heq : (fun y : Set.Icc (0 : ℝ) 1 ↦ spectrum ℂ (fiberOpLeft μ
        (0 : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) K₁ y)) = fun _ ↦ ({-1, 0} : Set ℂ) :=
      funext fun y ↦ by rw [hfib y, spectrum_neg_smulRight_innerSL hinf he₀]
    rw [heq, Set.iUnion_const]
  exact ⟨hspec,
    (essentialSpectrum_channelLeftCLM_eq_spectrum μ μ 0 hsa).trans hspec,
    discreteSpectrum_channelLeftCLM_eq_empty μ μ 0 hsa⟩

/-- Negative sharpness witness without `IsAtomless`: on `Fin 1 × [0, 1]` with atomic `δ₀` and
atomless `μ`, the channel operator $W_2$ for $k_0 = 0, K_2 = P_{\mathbf{1}}$ has nonempty discrete
spectrum $\sigma_d(W_2) = \{-1\}$. -/
theorem witness_atomic_channelRightCLM_discreteSpectrum :
    let δ₀ : Measure (Fin 1) := Measure.dirac 0
    let μ := unitIccSubtypeMeasure
    let e₀ : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)
    let K₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (innerSL ℂ e₀).smulRight e₀
    let W₂ := channelRightCLM δ₀ μ (0 : C(Fin 1 × Set.Icc (0 : ℝ) 1, ℝ)) K₂
    ¬ IsAtomless δ₀ ∧
      spectrum ℂ W₂ = ({-1, 0} : Set ℂ) ∧
      ContinuousLinearMap.essentialSpectrum ℂ W₂ = ({0} : Set ℂ) ∧
      ContinuousLinearMap.discreteSpectrum ℂ W₂ = ({-1} : Set ℂ) := by
  intro δ₀ μ e₀ K₂ W₂
  have hnot_atom : ¬ IsAtomless δ₀ := fun h ↦ by
    have h0 : δ₀ ({(0 : Fin 1)} : Set (Fin 1)) = 0 :=
      @IsAtomless.measure_singleton_eq_zero _ _ _ h 0 (measurableSet_singleton 0)
    have h1 : δ₀ ({(0 : Fin 1)} : Set (Fin 1)) = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_singleton (0 : Fin 1))
    exact one_ne_zero (h1.symm.trans h0)
  have : δ₀.IsOpenPosMeasure := ⟨fun U _ ⟨x, hx⟩ ↦ by
    rw [Fin.eq_zero x] at hx
    simp [δ₀, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := U)), hx]⟩
  have : NeZero δ₀ := ⟨fun h ↦ by have := measure_univ (μ := δ₀); rw [h] at this; simp at this⟩
  have : NeZero μ := ⟨fun h ↦ by have := measure_univ (μ := μ); rw [h] at this; simp at this⟩
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul, probReal_univ]
    norm_num
  have hinf_μ : ¬ FiniteDimensional ℂ (Lp ℂ 2 μ) := not_finiteDimensional_lp_two_of_isAtomless ℂ
  have hfin_δ : FiniteDimensional ℂ (Lp ℂ 2 δ₀) := by
    have hae_pt {p : Fin 1 → Prop} (hp : ∀ᵐ i ∂δ₀, p i) (i : Fin 1) : p i := by
      rw [Fin.eq_zero i]; by_contra hne
      have hnull := measure_mono_null (fun j hj ↦ by rwa [Set.mem_singleton_iff.mp hj])
        (ae_iff.mp hp)
      simp [δ₀] at hnull
    let ev : Lp ℂ 2 δ₀ →ₗ[ℂ] (Fin 1 → ℂ) :=
      { toFun := fun f i ↦ f i
        map_add' := fun f₁ f₂ ↦ funext fun i ↦ hae_pt (Lp.coeFn_add f₁ f₂) i
        map_smul' := fun c f ↦ funext fun i ↦ hae_pt (Lp.coeFn_smul c f) i }
    exact FiniteDimensional.of_injective ev fun f₁ f₂ h ↦ Lp.ext <| .of_forall fun i ↦ congrFun h i
  have hinf_prod : ¬ FiniteDimensional ℂ (Lp ℂ 2 (δ₀.prod μ)) := by
    intro _
    obtain ⟨f, hf1, -⟩ := exists_unit_indicator_supported_in (μ := δ₀) MeasurableSet.univ
      (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne δ₀)))
    obtain ⟨g, hg, -⟩ := exists_orthonormal_supported_in (μ := μ) ℂ MeasurableSet.univ
      (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)))
    have hu : Orthonormal ℂ (fun n ↦ Lp.prodMul f (g n)) := orthonormal_iff_ite.mpr fun m n ↦ by
      rw [Lp.inner_prodMul, inner_self_eq_norm_sq_to_K, hf1]; simp [orthonormal_iff_ite.mp hg m n]
    have : Finite ℕ := hu.linearIndependent.finite
    exact _root_.not_finite ℕ
  have hW₂_comp : IsCompactOperator W₂ := by
    rw [show W₂ = -partialRightCLM δ₀ K₂ by
      dsimp only [W₂]; rw [channelRightCLM_def, continuousRealMulCLM_zero, zero_sub]]
    refine IsCompactOperator.neg ?_
    rw [partialRightCLM_def]
    exact ((HilbertTensor.isCompactOperator_mapL_of_isCompactOperator_right_finiteDimensional
      (.id ℂ (Lp ℂ 2 δ₀)) (isCompactOperator_smulRight_innerSL e₀)).comp_clm _).clm_comp _
  have hess_W₂ : ContinuousLinearMap.essentialSpectrum ℂ W₂ = ({0} : Set ℂ) :=
    ContinuousLinearMap.essentialSpectrum_eq_singleton_zero_of_isCompactOperator hinf_prod hW₂_comp
  have hspec_W₂ : spectrum ℂ W₂ = ({-1, 0} : Set ℂ) := by
    rw [spectrum_channelRightCLM δ₀ μ 0 (isSelfAdjoint_smulRight_innerSL e₀)]
    have hfib (x : Fin 1) :
        fiberOpRight μ (0 : C(Fin 1 × Set.Icc (0 : ℝ) 1, ℝ)) K₂ x = -K₂ := by
      rw [fiberOpRight_def, show fiberPotentialRight (0 : C(Fin 1 × Set.Icc (0 : ℝ) 1, ℝ)) x = 0 by
        ext; rfl, continuousRealMulCLM_zero, zero_sub]
    have heq : (fun x : Fin 1 ↦ spectrum ℂ (fiberOpRight μ
        (0 : C(Fin 1 × Set.Icc (0 : ℝ) 1, ℝ)) K₂ x)) = fun _ ↦ ({-1, 0} : Set ℂ) :=
      funext fun x ↦ by rw [hfib x, spectrum_neg_smulRight_innerSL hinf_μ he₀]
    rw [heq, Set.iUnion_const]
  have hdisc_W₂ : ContinuousLinearMap.discreteSpectrum ℂ W₂ = ({-1} : Set ℂ) := by
    rw [ContinuousLinearMap.discreteSpectrum_def, hspec_W₂, hess_W₂]
    ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, by simp [h]⟩⟩
  exact ⟨hnot_atom, hspec_W₂, hess_W₂, hdisc_W₂⟩

end ChannelWitnesses

end MeasureTheory
