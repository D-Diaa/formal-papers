module

public import PaperLib.Analysis.IntegralEquation.PartialIntegral.Channel

import PaperLib.Analysis.IntegralEquation.PartialIntegral.TensorSum
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Weinberg--Faddeev Essential Spectrum Theorem for Three-Particle Model Hamiltonians

Parametrix compactness of cross-products $T_2 (W_1 - z)^{-1} T_1$ and $T_1 (W_1 - z)^{-1} T_2$,
the Weinberg--Faddeev / Hunziker--van Winter--Zhislin essential spectrum theorem for
three-particle model Hamiltonians $H = H_0 - (T_1 + T_2)$ on $L^2(\nu_1 \otimes \nu_2; \mathbb{C})$
over compact topological measure spaces without metric assumptions, lower-edge minimum and
dichotomy formulas, and positive/negative sharpness witnesses.

## Main declarations

- **Parametrix compactness**:
  `isCompactOperator_partialRightCLM_resolvent_partialLeftCLM`,
  `isCompactOperator_partialLeftCLM_resolvent_partialRightCLM`.
- **Weinberg--Faddeev / HVZ essential spectrum**:
  `essentialSpectrum_threeParticleModelCLM_subset_iUnion`,
  `essentialSpectrum_threeParticleModelCLM_subset`,
  `spectrum_channelLeftCLM_subset_essentialSpectrum_threeParticleModelCLM`,
  `spectrum_channelRightCLM_subset_essentialSpectrum_threeParticleModelCLM`,
  `essentialSpectrum_threeParticleModelCLM`,
  `essentialSpectrum_threeParticleModelCLM_eq_union_channels`,
  `essentialInf_threeParticleModelCLM_eq_min`,
  `essentialInf_threeParticleModelCLM_dichotomy`.
- **Witnesses**:
  `witness_unitIcc_threeParticleModelCLM_essentialSpectrum`,
  `witness_atomic_channel_discreteSpectrum_and_essentialSpectrum`.
-/

public section

noncomputable section

open Function Filter Set PaperLib.MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Auxiliary operator, swap-conjugation, and Banach-algebra helpers -/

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

private lemma tendsto_norm_apply_zero_of_isCompactOperator_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) {g : ℕ → H} (hg : Orthonormal ℂ g) :
    Tendsto (fun n ↦ ‖K (g n)‖) atTop (𝓝 0) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hstep (n : ℕ) : ∃ k ≥ n, ε ≤ ‖K (g k)‖ :=
    let ⟨k, hkn, hk⟩ := hfreq n
    ⟨k, hkn, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) fun _ m ↦ Classical.choose (hstep (m + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hstep (φ n + 1))).1
  have hφ_ge (n : ℕ) : ε ≤ ‖K (g (φ n))‖ := by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ k => exact (Classical.choose_spec (hstep (φ k + 1))).2
  obtain ⟨y, ψ, hψ_mono, hy_lim⟩ :=
    hK.exists_subseq_tendsto (u := fun n ↦ g (φ n)) (R := 1) (fun n ↦ (hg.1 (φ n)).le)
  have hinner_lim : Tendsto (fun k ↦ ⟪y, K (g (φ (ψ k)))⟫_ℂ) atTop (𝓝 ⟪y, y⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto y).comp hy_lim
  have hinner_zero : Tendsto (fun k ↦ ⟪y, K (g (φ (ψ k)))⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq (k : ℕ) : ‖⟪y, K (g (φ (ψ k)))⟫_ℂ‖ = ‖⟪g (φ (ψ k)), K.adjoint y⟫_ℂ‖ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
    simp_rw [heq]
    have hweak : Tendsto (fun n ↦ ‖⟪g n, K.adjoint y⟫_ℂ‖) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp
          (hg.inner_products_summable (K.adjoint y)).tendsto_atTop_zero
    exact hweak.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hy0 : y = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique hinner_lim hinner_zero)
  rw [hy0] at hy_lim
  linarith [ge_of_tendsto' (tendsto_zero_iff_norm_tendsto_zero.mp hy_lim) fun k ↦ hφ_ge (ψ k)]

private lemma opensMeasurableSpace_prod_swap {Ω₁ Ω₂ : Type*}
    [TopologicalSpace Ω₁] [TopologicalSpace Ω₂] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [OpensMeasurableSpace (Ω₁ × Ω₂)] : OpensMeasurableSpace (Ω₂ × Ω₁) where
  borel_le := MeasurableSpace.generateFrom_le fun U hU ↦ by
    simpa [Set.preimage_preimage] using measurable_swap (hU.preimage continuous_swap).measurableSet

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

private lemma swapProdIso_conj_partialLeftCLM {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) :
    (swapProdIso ν₁ ν₂).conjStarAlgEquiv (partialLeftCLM ν₂ K₁) = partialRightCLM ν₂ K₁ :=
  prodMul_clm_ext fun g f ↦ by
    have hsymm := (swapProdIso ν₁ ν₂).symm_apply_eq.mpr (swapProdIso_prodMul ν₁ ν₂ f g).symm
    change swapProdIso ν₁ ν₂ (partialLeftCLM ν₂ K₁ ((swapProdIso ν₁ ν₂).symm (Lp.prodMul g f))) = _
    rw [hsymm, partialLeftCLM_prodMul, swapProdIso_prodMul, partialRightCLM_prodMul]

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

private lemma swapProdIso_conj_threeParticleModelCLM {Ω₁ Ω₂ : Type*}
    [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁]
    [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂]
    [OpensMeasurableSpace (Ω₁ × Ω₂)] [OpensMeasurableSpace (Ω₂ × Ω₁)]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (k₀ : C(Ω₁ × Ω₂, ℝ))
    (K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁) (K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂) :
    (swapProdIso ν₁ ν₂).conjStarAlgEquiv (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) =
      threeParticleModelCLM ν₂ ν₁ (swapPotential k₀) K₂ K₁ := by
  rw [threeParticleModelCLM_def, threeParticleModelCLM_def, partialSumCLM_def, partialSumCLM_def,
    map_sub, map_add, swapProdIso_conj_continuousRealMulCLM, swapProdIso_conj_partialLeftCLM,
    swapProdIso_conj_partialRightCLM, add_comm]

private lemma spectrum_eq_of_conj {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {A : E →L[ℂ] E} {B : F →L[ℂ] F} (h : e.conjStarAlgEquiv A = B) :
    spectrum ℂ A = spectrum ℂ B := by
  rw [← h]; exact (AlgEquiv.spectrum_eq e.conjStarAlgEquiv.toAlgEquiv A).symm

private lemma isCompactOperator_fubini_conj {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂]
    {A : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hA : IsCompactOperator A)
    {B : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hB : IsCompactOperator B) :
    IsCompactOperator
      ((HilbertTensor.fubiniIsometry ℂ ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        HilbertTensor.mapL A B ∘L
        (HilbertTensor.fubiniIsometry ℂ ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        := by
  let U := (HilbertTensor.fubiniIsometry ℂ ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap
  let Uinv :=
    (HilbertTensor.fubiniIsometry ℂ ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact ((HilbertTensor.isCompactOperator_mapL hA hB).comp_clm Uinv).clm_comp U

private lemma isCompactOperator_sum_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {T : Fin m → E →L[ℂ] E} (hT : ∀ i, IsCompactOperator (T i)) :
    IsCompactOperator (∑ i : Fin m, T i : E →L[ℂ] E) := by
  have hgen (s : Finset (Fin m)) : IsCompactOperator (∑ i ∈ s, T i : E →L[ℂ] E) := by
    induction s using Finset.induction_on with
    | empty => simpa using (isCompactOperator_zero (M₁ := E) (M₂ := E))
    | insert a t hat ih =>
      rw [Finset.sum_insert hat]; simpa only [FunLike.coe_add] using (hT a).add ih
  exact hgen Finset.univ

private lemma isCompactOperator_conj_equiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {T : F →L[ℂ] F} (hT : IsCompactOperator T) :
    IsCompactOperator (e.symm.conjStarAlgEquiv T) := by
  let L₁ : F →L[ℂ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ : E →L[ℂ] F := e.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : e.symm.conjStarAlgEquiv T = L₁.comp (T.comp L₂) := by
    ext x; simp [L₁, L₂, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [heq]; exact (hT.comp_clm L₂).clm_comp L₁

private lemma conj_ringInverse_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {A : E →L[ℂ] E} (hA : IsUnit A) :
    e.conjStarAlgEquiv (Ring.inverse A) = Ring.inverse (e.conjStarAlgEquiv A) := by
  obtain ⟨u, rfl⟩ := hA
  have h1 : e.conjStarAlgEquiv u.val * e.conjStarAlgEquiv u.inv = 1 := by
    rw [← map_mul, u.val_inv, map_one]
  have h2 : e.conjStarAlgEquiv u.inv * e.conjStarAlgEquiv u.val = 1 := by
    rw [← map_mul, u.inv_val, map_one]
  rw [Ring.inverse_unit u]
  let v : (F →L[ℂ] F)ˣ := ⟨e.conjStarAlgEquiv u.val, e.conjStarAlgEquiv u.inv, h1, h2⟩
  exact (Ring.inverse_unit v).symm

/-- Abstract ring-level Weinberg--Faddeev parametrix identities for
$A = A_0 - T_1 - T_2$, $A_1 = A_0 - T_1$, $A_2 = A_0 - T_2$, and $P = R_1 + R_2 - R_0$. -/
private lemma ring_parametrix_identities {R : Type*} [Ring R]
    {A₀ A₁ A₂ T₁ T₂ : R} (h0 : IsUnit A₀) (h1 : IsUnit A₁) (h2 : IsUnit A₂)
    (h01 : A₀ - A₁ = T₁) (h02 : A₀ - A₂ = T₂) :
    let A := A₀ - T₁ - T₂
    let R₀ := Ring.inverse A₀
    let R₁ := Ring.inverse A₁
    let R₂ := Ring.inverse A₂
    let P := R₁ + R₂ - R₀
    A * P - 1 = -(T₂ * R₁ * T₁) * R₀ - (T₁ * R₂ * T₂) * R₀ ∧
      P * A - 1 = -R₀ * (T₁ * R₁ * T₂) - R₀ * (T₂ * R₂ * T₁) := by
  intro A R₀ R₁ R₂ P
  have hR₁_right : R₁ - R₀ = R₁ * T₁ * R₀ := by
    rw [← h01, mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel A₀ h0, mul_one,
      Ring.inverse_mul_cancel A₁ h1, one_mul]
  have hR₁_left : R₁ - R₀ = R₀ * T₁ * R₁ := by
    rw [← h01, mul_sub, sub_mul, Ring.inverse_mul_cancel A₀ h0, one_mul, mul_assoc,
      Ring.mul_inverse_cancel A₁ h1, mul_one]
  have hR₂_right : R₂ - R₀ = R₂ * T₂ * R₀ := by
    rw [← h02, mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel A₀ h0, mul_one,
      Ring.inverse_mul_cancel A₂ h2, one_mul]
  have hR₂_left : R₂ - R₀ = R₀ * T₂ * R₂ := by
    rw [← h02, mul_sub, sub_mul, Ring.inverse_mul_cancel A₀ h0, one_mul, mul_assoc,
      Ring.mul_inverse_cancel A₂ h2, mul_one]
  have hA1 : A = A₁ - T₂ := by dsimp only [A]; rw [← h01]; abel
  have hA2 : A = A₂ - T₁ := by dsimp only [A]; rw [← h02]; abel
  constructor
  · have hAR₁ : A * R₁ = 1 - T₂ * R₁ := by rw [hA1, sub_mul, Ring.mul_inverse_cancel A₁ h1]
    have hAR₂ : A * R₂ = 1 - T₁ * R₂ := by rw [hA2, sub_mul, Ring.mul_inverse_cancel A₂ h2]
    have hAR₀ : A * R₀ = 1 - T₁ * R₀ - T₂ * R₀ := by
      dsimp only [A]; rw [sub_mul, sub_mul, Ring.mul_inverse_cancel A₀ h0]
    have hstep : A * P - 1 = -(T₂ * (R₁ - R₀)) - T₁ * (R₂ - R₀) := by
      dsimp only [P]; rw [mul_sub, mul_add, hAR₁, hAR₂, hAR₀, mul_sub, mul_sub]; abel
    rw [hstep, hR₁_right, hR₂_right]; simp only [mul_assoc, neg_mul]
  · have hR₁A : R₁ * A = 1 - R₁ * T₂ := by rw [hA1, mul_sub, Ring.inverse_mul_cancel A₁ h1]
    have hR₂A : R₂ * A = 1 - R₂ * T₁ := by rw [hA2, mul_sub, Ring.inverse_mul_cancel A₂ h2]
    have hR₀A : R₀ * A = 1 - R₀ * T₁ - R₀ * T₂ := by
      dsimp only [A]; rw [mul_sub, mul_sub, Ring.inverse_mul_cancel A₀ h0]
    have hstep : P * A - 1 = -(R₁ - R₀) * T₂ - (R₂ - R₀) * T₁ := by
      dsimp only [P]; rw [sub_mul, add_mul, hR₁A, hR₂A, hR₀A, neg_mul, sub_mul, sub_mul]; abel
    rw [hstep, hR₁_left, hR₂_left]; simp only [mul_assoc, neg_mul]

private lemma not_finiteDimensional_lp_two_prod_of_isAtomless_right
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₁ : Measure α) (ν₂ : Measure β) [SigmaFinite ν₁] [SigmaFinite ν₂]
    [NeZero ν₁] [IsAtomless ν₂] [NeZero ν₂] :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (ν₁.prod ν₂)) := by
  intro _
  obtain ⟨t, htm, -, ht_pos, ht_fin⟩ := IsSemifinite.exists_pos_lt_top MeasurableSet.univ
    (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne ν₁)))
  let f₀ : Lp ℂ 2 ν₁ := indicatorConstLp 2 htm ht_fin.ne (1 : ℂ)
  have hf₀_pos : 0 < ‖f₀‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos ht_pos.ne' ht_fin.ne) _
  let f : Lp ℂ 2 ν₁ := ((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀
  have hf1 : ‖f‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le),
      inv_mul_cancel₀ hf₀_pos.ne']
  obtain ⟨g, hg, -⟩ := exists_orthonormal_supported_in (μ := ν₂) ℂ MeasurableSet.univ
    (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne ν₂)))
  have hu : Orthonormal ℂ (fun n ↦ Lp.prodMul f (g n)) := orthonormal_iff_ite.mpr fun m n ↦ by
    rw [Lp.inner_prodMul, inner_self_eq_norm_sq_to_K, hf1]; simp [orthonormal_iff_ite.mp hg m n]
  have : Finite ℕ := hu.linearIndependent.finite
  exact _root_.not_finite ℕ

end AuxHelpers

/-! ### Parametrix compactness and Weinberg--Faddeev essential spectrum theorem -/

section WeinbergFaddeev

variable {Ω₁ Ω₂ : Type*}
  [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]
  [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂]
  [OpensMeasurableSpace (Ω₁ × Ω₂)]

private lemma isCompactOperator_partial_comp_resolvent_aux (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [SigmaFinite ν₁] [SigmaFinite ν₂] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂)
    {z : ℂ} (hz : z ∉ ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) :
    let R₁ := Ring.inverse (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1)
    IsCompactOperator (partialRightCLM ν₁ K₂ * R₁ * partialLeftCLM ν₂ K₁) ∧
      IsCompactOperator (partialLeftCLM ν₂ K₁ * R₁ * partialRightCLM ν₁ K₂) := by
  obtain ⟨m, y, A, χ, -, htend⟩ := exists_step_approx_resolvent_channelLeftCLM ν₁ ν₂ k₀ K₁ hz
  let U := (HilbertTensor.fubiniIsometry ℂ ν₁ ν₂).toContinuousLinearEquiv.toContinuousLinearMap
  let Uinv :=
    (HilbertTensor.fubiniIsometry ℂ ν₁ ν₂).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let r₁ (q : Ω₂) := Ring.inverse (fiberOpLeft ν₁ k₀ K₁ q - z • (1 : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁))
  let S (n : ℕ) := ∑ i : Fin (m n),
    partialLeftCLM ν₂ (r₁ (y n i)) * fiberMulRightCLM ν₁ ν₂ (χ n i)
  have htend' : Tendsto S atTop (𝓝 (Ring.inverse (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1))) := htend
  constructor
  · have ht : Tendsto (fun n ↦ partialRightCLM ν₁ K₂ * S n * partialLeftCLM ν₂ K₁) atTop
        (𝓝 (partialRightCLM ν₁ K₂ * Ring.inverse (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) *
          partialLeftCLM ν₂ K₁)) :=
      (((continuous_const.mul continuous_id).mul continuous_const).tendsto _).comp htend'
    refine isCompactOperator_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    have hsum : partialRightCLM ν₁ K₂ * S n * partialLeftCLM ν₂ K₁ =
        ∑ i : Fin (m n), partialRightCLM ν₁ K₂ *
          (partialLeftCLM ν₂ (r₁ (y n i)) * fiberMulRightCLM ν₁ ν₂ (χ n i)) *
          partialLeftCLM ν₂ K₁ := by dsimp only [S]; rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum]
    refine isCompactOperator_sum_fin fun i ↦ ?_
    have heq : partialRightCLM ν₁ K₂ *
        (partialLeftCLM ν₂ (r₁ (y n i)) * fiberMulRightCLM ν₁ ν₂ (χ n i)) *
        partialLeftCLM ν₂ K₁ = U ∘L HilbertTensor.mapL (r₁ (y n i) * K₁)
          (K₂ * Lp.multiplicationOperator (χ n i)) ∘L Uinv := prodMul_clm_ext fun f g ↦ by
      simp [U, Uinv, ContinuousLinearMap.mul_def, fiberMulRightCLM_def]
    rw [heq]; exact isCompactOperator_fubini_conj ν₁ ν₂ (hK₁.mul_left _) (hK₂.mul_right _)
  · have ht : Tendsto (fun n ↦ partialLeftCLM ν₂ K₁ * S n * partialRightCLM ν₁ K₂) atTop
        (𝓝 (partialLeftCLM ν₂ K₁ * Ring.inverse (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) *
          partialRightCLM ν₁ K₂)) :=
      (((continuous_const.mul continuous_id).mul continuous_const).tendsto _).comp htend'
    refine isCompactOperator_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    have hsum : partialLeftCLM ν₂ K₁ * S n * partialRightCLM ν₁ K₂ =
        ∑ i : Fin (m n), partialLeftCLM ν₂ K₁ *
          (partialLeftCLM ν₂ (r₁ (y n i)) * fiberMulRightCLM ν₁ ν₂ (χ n i)) *
          partialRightCLM ν₁ K₂ := by dsimp only [S]; rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum]
    refine isCompactOperator_sum_fin fun i ↦ ?_
    have heq : partialLeftCLM ν₂ K₁ *
        (partialLeftCLM ν₂ (r₁ (y n i)) * fiberMulRightCLM ν₁ ν₂ (χ n i)) *
        partialRightCLM ν₁ K₂ = U ∘L HilbertTensor.mapL (K₁ * r₁ (y n i))
          (Lp.multiplicationOperator (χ n i) * K₂) ∘L Uinv := prodMul_clm_ext fun f g ↦ by
      simp [U, Uinv, ContinuousLinearMap.mul_def, fiberMulRightCLM_def]
    rw [heq]; exact isCompactOperator_fubini_conj ν₁ ν₂ (hK₁.mul_right _) (hK₂.mul_left _)

/-- **Weinberg--Faddeev cross-product compactness (right-left order)**:
$T_2 (W_1 - z)^{-1} T_1$ is compact whenever $K_1, K_2$ are compact and
$z \notin \bigcup_y \sigma(h_1(y))$. -/
theorem isCompactOperator_partialRightCLM_resolvent_partialLeftCLM
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (k₀ : C(Ω₁ × Ω₂, ℝ)) {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂)
    {z : ℂ} (hz : z ∉ ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) :
    IsCompactOperator (partialRightCLM ν₁ K₂ ∘L
      Ring.inverse (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) ∘L partialLeftCLM ν₂ K₁) :=
  (isCompactOperator_partial_comp_resolvent_aux ν₁ ν₂ k₀ hK₁ hK₂ hz).1

/-- **Weinberg--Faddeev cross-product compactness (left-right order)**:
$T_1 (W_1 - z)^{-1} T_2$ is compact whenever $K_1, K_2$ are compact and
$z \notin \bigcup_y \sigma(h_1(y))$. -/
theorem isCompactOperator_partialLeftCLM_resolvent_partialRightCLM
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (k₀ : C(Ω₁ × Ω₂, ℝ)) {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂)
    {z : ℂ} (hz : z ∉ ⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) :
    IsCompactOperator (partialLeftCLM ν₂ K₁ ∘L
      Ring.inverse (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) ∘L partialRightCLM ν₁ K₂) :=
  (isCompactOperator_partial_comp_resolvent_aux ν₁ ν₂ k₀ hK₁ hK₂ hz).2

/-- **Weinberg--Faddeev upper inclusion (general, without `IsAtomless`/`IsOpenPosMeasure`/
self-adjointness)**: via the parametrix $P = R_1 + R_2 - R_0$ and Atkinson's theorem. -/
theorem essentialSpectrum_threeParticleModelCLM_subset_iUnion
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) ⊆
      spectrum ℂ (continuousRealMulCLM (ν₁.prod ν₂) k₀) ∪
        (⋃ y : Ω₂, spectrum ℂ (fiberOpLeft ν₁ k₀ K₁ y)) ∪
        (⋃ x : Ω₁, spectrum ℂ (fiberOpRight ν₂ k₀ K₂ x)) := by
  intro z hz; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨⟨hz0, hz1⟩, hz2⟩
  let H₀ := continuousRealMulCLM (ν₁.prod ν₂) k₀
  let T₁ := partialLeftCLM ν₂ K₁; let T₂ := partialRightCLM ν₁ K₂
  let A₀ : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) := H₀ - z • 1
  let A₁ : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) := channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1
  let A₂ : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) := channelRightCLM ν₁ ν₂ k₀ K₂ - z • 1
  let A : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂) :=
    threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂ - z • 1
  have hA₀ : IsUnit A₀ := (isUnit_sub_smul_iff H₀ z).mpr hz0
  have hA₁ : IsUnit A₁ := isUnit_channelLeftCLM_sub_of_notMem_iUnion ν₁ ν₂ k₀ K₁ hz1
  have : OpensMeasurableSpace (Ω₂ × Ω₁) := opensMeasurableSpace_prod_swap
  have hfib_swap (x : Ω₁) : fiberOpRight ν₂ k₀ K₂ x = fiberOpLeft ν₂ (swapPotential k₀) K₂ x := by
    rw [fiberOpRight_def, fiberOpLeft_def]
    congr 2; ext y; simp [swapPotential]
  have hz2' : z ∉ ⋃ x : Ω₁, spectrum ℂ (fiberOpLeft ν₂ (swapPotential k₀) K₂ x) := by
    simpa only [← hfib_swap] using hz2
  let e := swapProdIso ν₁ ν₂
  have hback (X : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂)) :
      X = e.symm.conjStarAlgEquiv (e.conjStarAlgEquiv X) :=
    ContinuousLinearMap.ext fun F ↦ by simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have hA₂_conj : e.conjStarAlgEquiv A₂ = channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ - z • 1 := by
    dsimp only [A₂]; rw [map_sub, swapProdIso_conj_channelRightCLM, map_smul, map_one]
  have hA₂ : IsUnit A₂ := by
    rw [hback A₂, hA₂_conj]
    exact (isUnit_channelLeftCLM_sub_of_notMem_iUnion ν₂ ν₁ (swapPotential k₀) K₂ hz2').map
      e.symm.conjStarAlgEquiv.toMonoidHom
  let R₀ := Ring.inverse A₀; let R₁ := Ring.inverse A₁; let R₂ := Ring.inverse A₂
  have hA01 : A₀ - A₁ = T₁ := by dsimp only [A₀, A₁, H₀, T₁]; rw [channelLeftCLM_def]; abel
  have hA02 : A₀ - A₂ = T₂ := by dsimp only [A₀, A₂, H₀, T₂]; rw [channelRightCLM_def]; abel
  have hA_eq : A = A₀ - T₁ - T₂ := by
    dsimp only [A, A₀, H₀, T₁, T₂]; rw [threeParticleModelCLM_def, partialSumCLM_def]; abel
  have ⟨hAP, hPA⟩ := ring_parametrix_identities hA₀ hA₁ hA₂ hA01 hA02
  rw [← hA_eq] at hAP hPA
  let P := R₁ + R₂ - R₀
  have ⟨hC1, hC1'⟩ := isCompactOperator_partial_comp_resolvent_aux ν₁ ν₂ k₀ hK₁ hK₂ hz1
  have ⟨hC2_raw, hC2'_raw⟩ :=
    isCompactOperator_partial_comp_resolvent_aux ν₂ ν₁ (swapPotential k₀) hK₂ hK₁ hz2'
  have hR₂_conj : e.conjStarAlgEquiv R₂ =
      Ring.inverse (channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ - z • 1) := by
    rw [conj_ringInverse_eq e hA₂, hA₂_conj]
  have hC2 : IsCompactOperator (T₁ * R₂ * T₂) := by
    have hm : e.conjStarAlgEquiv (T₁ * R₂ * T₂) =
        partialRightCLM ν₂ K₁ * Ring.inverse (channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ - z • 1) *
          partialLeftCLM ν₁ K₂ := by
      rw [map_mul, map_mul, swapProdIso_conj_partialLeftCLM, hR₂_conj,
        swapProdIso_conj_partialRightCLM]
    rw [hback (T₁ * R₂ * T₂), hm]; exact isCompactOperator_conj_equiv e hC2_raw
  have hC2' : IsCompactOperator (T₂ * R₂ * T₁) := by
    have hm : e.conjStarAlgEquiv (T₂ * R₂ * T₁) =
        partialLeftCLM ν₁ K₂ * Ring.inverse (channelLeftCLM ν₂ ν₁ (swapPotential k₀) K₂ - z • 1) *
          partialRightCLM ν₂ K₁ := by
      rw [map_mul, map_mul, swapProdIso_conj_partialRightCLM, hR₂_conj,
        swapProdIso_conj_partialLeftCLM]
    rw [hback (T₂ * R₂ * T₁), hm]; exact isCompactOperator_conj_equiv e hC2'_raw
  have hcomp_right :
      IsCompactOperator (A.comp P - (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))) := by
    rw [← ContinuousLinearMap.mul_def, hAP, FunLike.coe_sub]
    have hneg : IsCompactOperator (-(T₂ * R₁ * T₁)) := by
      simpa only [FunLike.coe_neg] using hC1.neg
    exact (hneg.mul_right R₀).sub (hC2.mul_right R₀)
  have hcomp_left :
      IsCompactOperator (P.comp A - (1 : Lp ℂ 2 (ν₁.prod ν₂) →L[ℂ] Lp ℂ 2 (ν₁.prod ν₂))) := by
    rw [← ContinuousLinearMap.mul_def, hPA, FunLike.coe_sub]
    exact (hC1'.mul_left (-R₀)).sub (hC2'.mul_left R₀)
  exact (ContinuousLinearMap.mem_essentialSpectrum_iff.mp hz)
    (ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one hcomp_left hcomp_right)

/-- Under open-positivity and self-adjointness,
$\sigma_{\mathrm{ess}}(H) \subseteq \sigma(H_0) \cup \sigma(W_1) \cup \sigma(W_2)$. -/
theorem essentialSpectrum_threeParticleModelCLM_subset
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    [ν₁.IsOpenPosMeasure] [ν₂.IsOpenPosMeasure] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) ⊆
      spectrum ℂ (continuousRealMulCLM (ν₁.prod ν₂) k₀) ∪
        spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) ∪
        spectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) := by
  rw [spectrum_channelLeftCLM ν₁ ν₂ k₀ hsa₁, spectrum_channelRightCLM ν₁ ν₂ k₀ hsa₂]
  exact essentialSpectrum_threeParticleModelCLM_subset_iUnion ν₁ ν₂ k₀ hK₁ hK₂

private lemma not_isFredholm_of_exists_orthonormal_small {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H}
    (happrox : ∀ ε > 0, ∃ u : ℕ → H, Orthonormal ℂ u ∧ ∀ᶠ n in atTop, ‖A (u n)‖ < ε) :
    ¬ A.IsFredholm := by
  intro hF
  obtain ⟨S, hSA, -⟩ := TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one.mp hF
  let C : H →L[ℂ] H := 1 - S.comp A
  have hC : IsCompactOperator C := by
    have : C = -(S.comp A - 1) := by dsimp only [C]; rw [neg_sub]
    rw [this]; simpa only [FunLike.coe_neg] using hSA.neg
  let ε : ℝ := 1 / (4 * (‖S‖ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨u, hu_orth, hu_small⟩ := happrox ε hε
  have hevC : ∀ᶠ n in atTop, ‖C (u n)‖ < 1 / 4 :=
    (tendsto_order.mp (tendsto_norm_apply_zero_of_isCompactOperator_orthonormal hC hu_orth)).2
      (1 / 4) (by norm_num)
  obtain ⟨n, hnC, hnA⟩ := (hevC.and hu_small).exists
  have hu_eq : u n = C (u n) + S (A (u n)) := by
    change u n = (u n - S (A (u n))) + S (A (u n)); rw [sub_add_cancel]
  have h1 : (1 : ℝ) ≤ ‖C (u n)‖ + ‖S‖ * ε := calc
    (1 : ℝ) = ‖u n‖ := (hu_orth.1 n).symm
    _ = ‖C (u n) + S (A (u n))‖ := by rw [← hu_eq]
    _ ≤ ‖C (u n)‖ + ‖S (A (u n))‖ := norm_add_le _ _
    _ ≤ ‖C (u n)‖ + ‖S‖ * ‖A (u n)‖ := by gcongr; exact S.le_opNorm _
    _ ≤ ‖C (u n)‖ + ‖S‖ * ε := by gcongr
  have hS_bound : ‖S‖ * ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [show ‖S‖ * (1 / (4 * (‖S‖ + 1))) = ‖S‖ / (4 * (‖S‖ + 1)) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [norm_nonneg S]
  linarith

/-- **Weyl / Atkinson lower inclusion (left channel)**: under `[IsAtomless ν₂]` and
`[ν₂.IsOpenPosMeasure]`, if $K_1$ is self-adjoint and $K_2$ is compact, then
$\sigma(W_1) \subseteq \sigma_{\mathrm{ess}}(H)$. -/
theorem spectrum_channelLeftCLM_subset_essentialSpectrum_threeParticleModelCLM
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    [IsAtomless ν₂] [ν₂.IsOpenPosMeasure] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hsa₁ : IsSelfAdjoint K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂) :
    spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) ⊆
      ContinuousLinearMap.essentialSpectrum ℂ (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) := by
  intro z hz; rw [spectrum_channelLeftCLM ν₁ ν₂ k₀ hsa₁] at hz
  obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion.mp hz
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff]
  refine not_isFredholm_of_exists_orthonormal_small fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨f, hf1, hflt⟩ := exists_unit_norm_sub_smul_lt_of_mem_spectrum
    (isSelfAdjoint_fiberOpLeft ν₁ k₀ hsa₁ y₀) hy₀ hε3
  let V : Set Ω₂ := {q | ‖fiberPotentialLeft k₀ q - fiberPotentialLeft k₀ y₀‖ < ε / 3}
  have hV_open : IsOpen V :=
    isOpen_lt ((continuous_fiberPotentialLeft k₀).sub continuous_const).norm continuous_const
  obtain ⟨g, hg_orth, hg_supp⟩ := exists_orthonormal_supported_in (μ := ν₂) ℂ hV_open.measurableSet
    (hV_open.measure_pos ν₂ ⟨y₀, by simpa [V] using hε3⟩)
  refine ⟨fun n ↦ Lp.prodMul f (g n), orthonormal_iff_ite.mpr fun m n ↦ ?_, ?_⟩
  · rw [Lp.inner_prodMul, inner_self_eq_norm_sq_to_K, hf1]
    simp [orthonormal_iff_ite.mp hg_orth m n]
  · have hevK : ∀ᶠ n in atTop, ‖K₂ (g n)‖ < ε / 3 :=
      (tendsto_order.mp (tendsto_norm_apply_zero_of_isCompactOperator_orthonormal hK₂ hg_orth)).2
        (ε / 3) hε3
    have hH_split : threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂ - z • 1 =
        (channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) - partialRightCLM ν₁ K₂ := by
      rw [threeParticleModelCLM_def, channelLeftCLM_def, partialSumCLM_def]; abel
    refine hevK.mono fun n hnK ↦ ?_
    have hW₁_bound : ‖(channelLeftCLM ν₁ ν₂ k₀ K₁ - z • 1) (Lp.prodMul f (g n))‖ < 2 * (ε / 3) := by
      have hle := norm_channelLeftCLM_sub_smul_prodMul_le ν₁ ν₂ k₀ K₁ z y₀ hε3.le
        (fun _ hq ↦ le_of_lt hq) f (g n) (hg_supp n)
      rw [hf1, hg_orth.1 n, mul_one, mul_one] at hle; linarith
    have hT₂_bound : ‖partialRightCLM ν₁ K₂ (Lp.prodMul f (g n))‖ < ε / 3 := by
      rw [partialRightCLM_prodMul, Lp.norm_prodMul, hf1, one_mul]; exact hnK
    rw [hH_split, sub_apply]
    exact (norm_sub_le _ _).trans_lt (by linarith)

/-- **Weyl / Atkinson lower inclusion (right channel)**: under `[IsAtomless ν₁]` and
`[ν₁.IsOpenPosMeasure]`, if $K_1$ is compact and $K_2$ is self-adjoint, then
$\sigma(W_2) \subseteq \sigma_{\mathrm{ess}}(H)$. -/
theorem spectrum_channelRightCLM_subset_essentialSpectrum_threeParticleModelCLM
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    [IsAtomless ν₁] [ν₁.IsOpenPosMeasure] (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hsa₂ : IsSelfAdjoint K₂) :
    spectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) ⊆
      ContinuousLinearMap.essentialSpectrum ℂ (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) := by
  have : OpensMeasurableSpace (Ω₂ × Ω₁) := opensMeasurableSpace_prod_swap
  rw [spectrum_eq_of_conj (swapProdIso ν₁ ν₂) (swapProdIso_conj_channelRightCLM ν₁ ν₂ k₀ K₂),
    ← ContinuousLinearMap.essentialSpectrum_conj (swapProdIso ν₁ ν₂),
    swapProdIso_conj_threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂]
  exact spectrum_channelLeftCLM_subset_essentialSpectrum_threeParticleModelCLM
    ν₂ ν₁ (swapPotential k₀) hsa₂ hK₁

/-- **Weinberg--Faddeev essential spectrum theorem (full three-term union)**:
$\sigma_{\mathrm{ess}}(H) = \sigma(H_0) \cup \sigma(W_1) \cup \sigma(W_2)$. -/
theorem essentialSpectrum_threeParticleModelCLM
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    [IsAtomless ν₁] [IsAtomless ν₂] [ν₁.IsOpenPosMeasure] [ν₂.IsOpenPosMeasure]
    (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) =
      spectrum ℂ (continuousRealMulCLM (ν₁.prod ν₂) k₀) ∪
        spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) ∪
        spectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) := by
  refine Set.Subset.antisymm
    (essentialSpectrum_threeParticleModelCLM_subset ν₁ ν₂ k₀ hK₁ hsa₁ hK₂ hsa₂) ?_
  have h1 := spectrum_channelLeftCLM_subset_essentialSpectrum_threeParticleModelCLM
    ν₁ ν₂ k₀ hsa₁ hK₂
  have h2 := spectrum_channelRightCLM_subset_essentialSpectrum_threeParticleModelCLM
    ν₁ ν₂ k₀ hK₁ hsa₂
  exact Set.union_subset (Set.union_subset
    ((spectrum_continuousRealMulCLM_subset_channelLeftCLM ν₁ ν₂ k₀ hK₁ hsa₁).trans h1) h1) h2

/-- **Weinberg--Faddeev essential spectrum theorem (two-channel form)**:
$\sigma_{\mathrm{ess}}(H) = \sigma(W_1) \cup \sigma(W_2)$. -/
theorem essentialSpectrum_threeParticleModelCLM_eq_union_channels
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    [IsAtomless ν₁] [IsAtomless ν₂] [ν₁.IsOpenPosMeasure] [ν₂.IsOpenPosMeasure]
    (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) =
      spectrum ℂ (channelLeftCLM ν₁ ν₂ k₀ K₁) ∪ spectrum ℂ (channelRightCLM ν₁ ν₂ k₀ K₂) := by
  rw [essentialSpectrum_threeParticleModelCLM ν₁ ν₂ k₀ hK₁ hsa₁ hK₂ hsa₂,
    Set.union_eq_right.mpr (spectrum_continuousRealMulCLM_subset_channelLeftCLM ν₁ ν₂ k₀ hK₁ hsa₁)]

/-- **Bottom of the essential spectrum (HVZ minimum formula)**:
$E_{\min}(H) = \min(E_{\min}(W_1), E_{\min}(W_2))$. -/
theorem essentialInf_threeParticleModelCLM_eq_min
    [Nonempty Ω₁] [Nonempty Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    [IsAtomless ν₁] [IsAtomless ν₂] [ν₁.IsOpenPosMeasure] [ν₂.IsOpenPosMeasure]
    (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialInf (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) =
      min (ContinuousLinearMap.essentialInf (channelLeftCLM ν₁ ν₂ k₀ K₁))
        (ContinuousLinearMap.essentialInf (channelRightCLM ν₁ ν₂ k₀ K₂)) := by
  have : NeZero ν₁ := ⟨fun h ↦ isOpen_univ.measure_ne_zero ν₁ Set.univ_nonempty (by simp [h])⟩
  have : NeZero ν₂ := ⟨fun h ↦ isOpen_univ.measure_ne_zero ν₂ Set.univ_nonempty (by simp [h])⟩
  have hinf := not_finiteDimensional_lp_two_prod_of_isAtomless_right ν₁ ν₂
  let W₁ := channelLeftCLM ν₁ ν₂ k₀ K₁; let W₂ := channelRightCLM ν₁ ν₂ k₀ K₂
  let H := threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂
  have hreal : ContinuousLinearMap.realEssentialSpectrum H =
      ContinuousLinearMap.realEssentialSpectrum W₁ ∪
        ContinuousLinearMap.realEssentialSpectrum W₂ := by
    ext x; simp only [ContinuousLinearMap.mem_realEssentialSpectrum_iff, Set.mem_union]
    rw [essentialSpectrum_threeParticleModelCLM_eq_union_channels ν₁ ν₂ k₀ hK₁ hsa₁ hK₂ hsa₂,
      essentialSpectrum_channelLeftCLM_eq_spectrum ν₁ ν₂ k₀ hsa₁,
      essentialSpectrum_channelRightCLM_eq_spectrum ν₁ ν₂ k₀ hsa₂]
    rfl
  rw [ContinuousLinearMap.essentialInf_def, ContinuousLinearMap.essentialInf_def,
    ContinuousLinearMap.essentialInf_def, hreal]
  exact csInf_union
    (ContinuousLinearMap.bddBelow_realEssentialSpectrum W₁)
    (ContinuousLinearMap.realEssentialSpectrum_nonempty hinf
      (isSelfAdjoint_channelLeftCLM ν₁ ν₂ k₀ hsa₁))
    (ContinuousLinearMap.bddBelow_realEssentialSpectrum W₂)
    (ContinuousLinearMap.realEssentialSpectrum_nonempty hinf
      (isSelfAdjoint_channelRightCLM ν₁ ν₂ k₀ hsa₂))

/-- **Lower-edge dichotomy**: $E_{\min}(H) = E_{\min}(W_1)$ or $E_{\min}(H) = E_{\min}(W_2)$. -/
theorem essentialInf_threeParticleModelCLM_dichotomy
    [Nonempty Ω₁] [Nonempty Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [SigmaFinite ν₁] [SigmaFinite ν₂]
    [IsAtomless ν₁] [IsAtomless ν₂] [ν₁.IsOpenPosMeasure] [ν₂.IsOpenPosMeasure]
    (k₀ : C(Ω₁ × Ω₂, ℝ))
    {K₁ : Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁} (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    {K₂ : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂} (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialInf (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) =
        ContinuousLinearMap.essentialInf (channelLeftCLM ν₁ ν₂ k₀ K₁) ∨
      ContinuousLinearMap.essentialInf (threeParticleModelCLM ν₁ ν₂ k₀ K₁ K₂) =
        ContinuousLinearMap.essentialInf (channelRightCLM ν₁ ν₂ k₀ K₂) := by
  rw [essentialInf_threeParticleModelCLM_eq_min ν₁ ν₂ k₀ hK₁ hsa₁ hK₂ hsa₂]; exact min_choice _ _

end WeinbergFaddeev

/-! ### Non-vacuity positive and negative sharpness witnesses -/

section Witnesses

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

/-- Positive non-vacuity witness on compact `[0, 1] × [0, 1]` with `unitIccSubtypeMeasure`:
$k_0 = 0$, $K_1 = P_{\mathbf{1}}$, $K_2 = 0$ gives $\sigma_{\mathrm{ess}}(H) = \{-1, 0\}$ and
$E_{\min}(H) = -1$. -/
theorem witness_unitIcc_threeParticleModelCLM_essentialSpectrum :
    let μ := unitIccSubtypeMeasure
    let e₀ : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)
    let K₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (innerSL ℂ e₀).smulRight e₀
    let H := threeParticleModelCLM μ μ (0 : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) K₁ 0
    ContinuousLinearMap.essentialSpectrum ℂ H = ({-1, 0} : Set ℂ) ∧
      ContinuousLinearMap.essentialInf H = -1 := by
  intro μ e₀ K₁ H
  have : NeZero μ := ⟨fun h ↦ by have := measure_univ (μ := μ); rw [h] at this; simp at this⟩
  have hinf : ¬ FiniteDimensional ℂ (Lp ℂ 2 μ) := not_finiteDimensional_lp_two_of_isAtomless ℂ
  have hW₁ : spectrum ℂ (channelLeftCLM μ μ 0 K₁) = ({-1, 0} : Set ℂ) :=
    witness_unitIcc_channelLeftCLM_spectrum_and_discreteSpectrum.1
  have h0sa : IsSelfAdjoint (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mpr (map_zero _)
  have hW₂ : spectrum ℂ (channelRightCLM μ μ 0 (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) = ({0} : Set ℂ) := by
    rw [spectrum_channelRightCLM μ μ 0 h0sa]
    have hfib (x : Set.Icc (0 : ℝ) 1) :
        fiberOpRight μ (0 : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) 0 x = 0 := by
      rw [fiberOpRight_def,
        show fiberPotentialRight (0 : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) x = 0 by
          ext; simp,
        continuousRealMulCLM_zero, sub_zero]
    have : Nontrivial (Lp ℂ 2 μ) := not_subsingleton_iff_nontrivial.mp fun _ ↦ hinf inferInstance
    simp_rw [hfib, spectrum.zero_eq]; exact Set.iUnion_const _
  have hess : ContinuousLinearMap.essentialSpectrum ℂ H = ({-1, 0} : Set ℂ) := by
    rw [essentialSpectrum_threeParticleModelCLM_eq_union_channels μ μ 0
        (isCompactOperator_smulRight_innerSL e₀) (isSelfAdjoint_smulRight_innerSL e₀)
        isCompactOperator_zero h0sa, hW₁, hW₂]
    exact Set.union_eq_left.mpr (by simp)
  refine ⟨hess, ?_⟩
  have hreal : ContinuousLinearMap.realEssentialSpectrum H = ({-1, 0} : Set ℝ) := by
    ext x; rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff, hess]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h | h)
    · exact Or.inl (Complex.ofReal_injective (by simpa using h))
    · exact Or.inr (Complex.ofReal_injective (by simpa using h))
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  rw [ContinuousLinearMap.essentialInf_def, hreal, csInf_pair]; norm_num

/-- Negative sharpness witness without `IsAtomless`: on `Fin 1 × [0, 1]` with
`δ₀ := Measure.dirac 0` and `μ := unitIccSubtypeMeasure`, $k_0 = 0, K_1 = 0, K_2 = P_{\mathbf{1}}$
yields $\sigma_d(W_2) = \{-1\}$ and
$\sigma_{\mathrm{ess}}(H) = \{0\} \ne \sigma(H_0) \cup \sigma(W_1) \cup \sigma(W_2)$. -/
theorem witness_atomic_channel_discreteSpectrum_and_essentialSpectrum :
    let δ₀ : Measure (Fin 1) := Measure.dirac 0
    let μ := unitIccSubtypeMeasure
    let e₀ : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)
    let K₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (innerSL ℂ e₀).smulRight e₀
    let k₀ : C(Fin 1 × Set.Icc (0 : ℝ) 1, ℝ) := 0
    let H₀ := continuousRealMulCLM (δ₀.prod μ) k₀
    let W₁ := channelLeftCLM δ₀ μ k₀ 0
    let W₂ := channelRightCLM δ₀ μ k₀ K₂
    let H := threeParticleModelCLM δ₀ μ k₀ 0 K₂
    ¬ IsAtomless δ₀ ∧
      ContinuousLinearMap.discreteSpectrum ℂ W₂ = ({-1} : Set ℂ) ∧
      ContinuousLinearMap.essentialSpectrum ℂ H = ({0} : Set ℂ) ∧
      ContinuousLinearMap.essentialSpectrum ℂ H ≠
        spectrum ℂ H₀ ∪ spectrum ℂ W₁ ∪ spectrum ℂ W₂ := by
  intro δ₀ μ e₀ K₂ k₀ H₀ W₁ W₂ H
  obtain ⟨hnot_atom, hspec_W₂, hess_W₂, hdisc_W₂⟩ :=
    witness_atomic_channelRightCLM_discreteSpectrum
  have hH_eq_W₂ : H = W₂ := by
    dsimp only [H, W₂]
    rw [threeParticleModelCLM_def, channelRightCLM_def, partialSumCLM_def, partialLeftCLM_zero,
      zero_add]
  have hess_H : ContinuousLinearMap.essentialSpectrum ℂ H = ({0} : Set ℂ) := hH_eq_W₂ ▸ hess_W₂
  have hne : ContinuousLinearMap.essentialSpectrum ℂ H ≠
      spectrum ℂ H₀ ∪ spectrum ℂ W₁ ∪ spectrum ℂ W₂ := fun heq ↦ by
    have hmem : (-1 : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ H := by
      rw [heq]; exact Or.inr (by rw [hspec_W₂]; exact Or.inl rfl)
    rw [hess_H, Set.mem_singleton_iff] at hmem; norm_num at hmem
  exact ⟨hnot_atom, hdisc_W₂, hess_H, hne⟩

end Witnesses

end MeasureTheory
