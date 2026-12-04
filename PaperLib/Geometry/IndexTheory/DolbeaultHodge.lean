/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultHilbert
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology

import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Dolbeault Hodge Theory, Compact Resolvent, and Smooth Spectral Decomposition

Proves compactness of the Dolbeault resolvent `R_{q, ε} = (I + ε Δ_q)⁻¹`, global smooth
elliptic regularity, uniform pointwise Sobolev bounds for `R_{q, ε}^{n + 1}`, smooth orthonormal
spectral decomposition of `DolbeaultL2`, Hodge decomposition, and finite-dimensionality of
Dolbeault cohomology `H^{0, q}(M; ℂ)`:

1. **Resolvent compactness (`ResolventCompact`)**: upper bounds on `chartMetricOp`, reverse `L²`
   localization bound `‖smulFunL2 θ u‖ ≤ C ‖chartLocL2 η u‖`, Rellich compactness of
   `chartLocL2 χ ∘ R_{q, ε}`, and finite partition-of-unity assembly giving
   `isCompactOperator_dolbeaultResolvent`.
2. **Global smoothness and quantitative `C⁰` bounds (`GlobalRegularity`)**: partition-of-unity
   smoothness theorem `exists_smooth_of_forall_chartLocL2_memSobolev`, smoothness of resolvent
   powers `resolventPowSmooth`, and uniform pointwise bound `exists_resolventPow_pointwise_bound`
   for `R_{q, ε}^{n + 1}`.
3. **Spectral decomposition and Hodge theory (`SpectralHodge`)**: smooth orthonormal eigenbasis
   `exists_dolbeault_spectral_basis`, discrete spectrum (`Set.Finite {i | λ_i ≤ R}`), smooth
   Green operator and Hodge decomposition `exists_hodge_decomposition`,
   `harmonicEquivDolbeaultCohomology`, and `finiteDimensional_dolbeaultCohomology_zero`.
-/

public section

noncomputable section

open Bundle ComplexConjugate Filter MeasureTheory Set TemperedDistribution Topology
open scoped BesselPotentialSpace ContDiff InnerProductSpace Manifold RealInnerProductSpace
  SchwartzMap TauCeti.ComplexManifold TemperedDistribution

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

/-! ### Part 1: Compactness of the Dolbeault Resolvent -/

section ResolventCompact

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Chart pullback of a smooth `(0, q)`-form multiplied by a smooth real function. -/
theorem chartZeroQ_smulFunType {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {q : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartZeroQ eE x₀ (smulFunType θ hθ α) y =
      ((θ (chartPt eE x₀ y) : ℝ) : ℂ) • chartZeroQ eE x₀ α y := by
  rw [chartZeroQ_def, chartZeroQ_def, chartPullbackForm_eq_comp_chartTangentMap eE x₀ _ hy,
    chartPullbackForm_eq_comp_chartTangentMap eE x₀ _ hy]
  have hval : (smulFunType θ hθ α).1.1 (chartPt eE x₀ y) =
      ((θ (chartPt eE x₀ y) : ℝ) : ℂ) • α.1.1 (chartPt eE x₀ y) := by
    rw [coe_smulFunType, coe_smulFunForm, Complex.coe_smul]
  rw [hval]
  have hcomp : ContinuousAlternatingMap.compContinuousLinearMap
      (((θ (chartPt eE x₀ y) : ℝ) : ℂ) • α.1.1 (chartPt eE x₀ y))
      (chartTangentMap eE x₀ y) =
      ((θ (chartPt eE x₀ y) : ℝ) : ℂ) •
        ContinuousAlternatingMap.compContinuousLinearMap
          (α.1.1 (chartPt eE x₀ y)) (chartTangentMap eE x₀ y) := by
    ext v; rfl
  rw [hcomp, map_smul, map_smul]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Uniform upper bound for `chartMetricOp` on a compact subset of `chartDomain`. -/
theorem exists_chartMetricOp_upper_bound {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K)
    (hKU : K ⊆ chartDomain eE x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ v : ↥(zeroQSubmodule n q),
      (⟪v, chartMetricOp eE x₀ q y v⟫_ℂ).re ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_chartMetricOp eE x₀ q).continuousOn.mono hKU)
  refine ⟨max C 0, le_max_right _ _, fun y hy v ↦ ?_⟩
  have hnorm : ‖chartMetricOp eE x₀ q y‖ ≤ max C 0 := (hC y hy).trans (le_max_left _ _)
  calc (⟪v, chartMetricOp eE x₀ q y v⟫_ℂ).re
      ≤ ‖⟪v, chartMetricOp eE x₀ q y v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖chartMetricOp eE x₀ q y v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖chartMetricOp eE x₀ q y‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((chartMetricOp eE x₀ q y).le_opNorm v) (norm_nonneg _)
    _ ≤ ‖v‖ * (max C 0 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
          (norm_nonneg _)
    _ = max C 0 * ‖v‖ ^ 2 := by ring

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Uniform positive lower bound for `haarScale eE * chartVolumeDensity` on a compact subset of
`chartDomain`. -/
theorem exists_chartVolumeDensity_lower_bound {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K)
    (hKU : K ⊆ chartDomain eE x₀) :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K,
      c ≤ haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  by_cases hKne : K.Nonempty
  · have hcont : ContinuousOn (fun y : CoordinateSpace (2 * n) ↦
        haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y)) K := by
      refine continuousOn_const.mul ?_
      have _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
        simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
      have hvol : ContinuousOn (chartVolumeDensity (I := 𝓘(ℝ, E)) x₀)
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
        (contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) x₀).continuousOn
      exact hvol.comp ((contMDiffOn_chartPt eE x₀).continuousOn.mono hKU)
        fun y hy ↦ chartPt_mem_source eE x₀ (hKU hy)
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hKne hcont
    have hpos : 0 < haarScale eE *
        chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y₀) :=
      mul_pos (haarScale_pos eE)
        (chartVolumeDensity_pos (I := 𝓘(ℝ, E)) x₀ (chartPt_mem_source eE x₀ (hKU hy₀)))
    exact ⟨_, hpos, fun y hy ↦ hmin hy⟩
  · exact ⟨1, one_pos, fun y hy ↦ (hKne ⟨y, hy⟩).elim⟩

/-- **Reverse chart `L²` bound**: if `θ` is supported in `(chartAt E x₀).source` and `η = 1` on
the chart image of `tsupport θ`, then `‖smulFunL2 θ u‖ ≤ C * ‖chartLocL2 η u‖` for all
`u ∈ DolbeaultL2`. -/
theorem exists_norm_smulFunL2_le_chartLocL2 {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (hθ_sub : tsupport θ ⊆ (chartAt E x₀).source)
    {η : 𝓢(CoordinateSpace (2 * n), ℂ)}
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hη_one : ∀ y ∈ chartMap eE x₀ '' tsupport θ, η y = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : DolbeaultL2 E M q,
      ‖smulFunL2 θ hθ q u‖ ≤ C * ‖chartLocL2 eE x₀ q η hη hη_sub u‖ := by
  have hθ_comp : IsCompact (tsupport θ) := (isClosed_tsupport θ).isCompact
  have hcm_cont : ContinuousOn (chartMap eE x₀) (tsupport θ) :=
    (continuousOn_chartMap eE x₀).mono hθ_sub
  let K : Set (CoordinateSpace (2 * n)) := chartMap eE x₀ '' tsupport θ
  have hK_comp : IsCompact K := hθ_comp.image_of_continuousOn hcm_cont
  have hK_sub : K ⊆ chartDomain eE x₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact chartMap_mem_chartDomain eE x₀ (hθ_sub hx)
  obtain ⟨MH, hMH_nonneg, hMH⟩ := exists_chartMetricOp_upper_bound eE x₀ q hK_comp hK_sub
  obtain ⟨Mθ, hMθ⟩ := isCompact_univ.exists_bound_of_continuousOn hθ.continuous.continuousOn
  let B : ℝ := max Mθ 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hθB : ∀ x : M, ‖θ x‖ ≤ B := fun x ↦ (hMθ x (mem_univ x)).trans (le_max_left _ _)
  let C : ℝ := √MH * B
  have hC_nonneg : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hB_nonneg
  refine ⟨C, hC_nonneg, fun u ↦ ?_⟩
  refine (denseRange_embedL2 q).induction_on u
    (isClosed_le (smulFunL2 θ hθ q).continuous.norm
      (continuous_const.mul (chartLocL2 eE x₀ q η hη hη_sub).continuous.norm))
    fun α ↦ ?_
  have hsq : ‖smulFunL2 θ hθ q (embedL2 q α)‖ ^ 2 ≤
      (C * ‖chartLocL2 eE x₀ q η hη hη_sub (embedL2 q α)‖) ^ 2 := by
    let α' := smulFunType θ hθ α
    have hsupp_α : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ)
        α'.1.1 ⊆ (chartAt E x₀).source := by
      refine (closure_mono (Function.support_subset_iff'.mpr fun x hx ↦ ?_)).trans hθ_sub
      have hθ0 : θ x = 0 := Function.notMem_support.mp hx
      simp [α', coe_smulFunType, coe_smulFunForm, hθ0]; rfl
    have hcd_s : ContinuousOn (chartZeroQ eE x₀ α') (chartDomain eE x₀) :=
      (contDiffOn_chartZeroQ eE x₀ α').continuousOn
    have hH_s : ContinuousOn (fun y ↦ chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y))
        (chartDomain eE x₀) :=
      (((ContinuousLinearMap.restrictScalarsL ℂ ↥(zeroQSubmodule n q)
          ↥(zeroQSubmodule n q) ℝ ℝ).continuous.comp_continuousOn
        (contDiffOn_chartMetricOp eE x₀ q).continuousOn)).clm_apply hcd_s
    have hzero : ∀ y ∈ chartDomain eE x₀, y ∉ K →
        ⟪chartZeroQ eE x₀ α' y,
          chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ = 0 := by
      intro y hyU hyK
      have hpt : chartPt eE x₀ y ∉ tsupport θ := fun hmem ↦
        hyK ⟨chartPt eE x₀ y, hmem, chartMap_chartPt eE x₀ hyU⟩
      have hθ0 : θ (chartPt eE x₀ y) = 0 := image_eq_zero_of_notMem_tsupport hpt
      rw [chartZeroQ_smulFunType eE x₀ θ hθ α hyU, hθ0, Complex.ofReal_zero, zero_smul,
        inner_zero_left]
    have hint : IntegrableOn (fun y ↦
        ⟪chartZeroQ eE x₀ α' y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ)
        (chartDomain eE x₀) volume := by
      have hcont := (ContinuousOn.inner (𝕜 := ℂ) hcd_s hH_s).mono hK_sub
      rw [← integrable_indicator_iff (isOpen_chartDomain eE x₀).measurableSet]
      refine Integrable.congr
        ((hcont.integrableOn_compact hK_comp).integrable_indicator hK_comp.measurableSet)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hyK : y ∈ K
      · simp [Set.indicator_of_mem hyK, Set.indicator_of_mem (hK_sub hyK)]
      · by_cases hyU : y ∈ chartDomain eE x₀
        · rw [Set.indicator_of_notMem hyK, Set.indicator_of_mem hyU, hzero y hyU hyK]
        · simp [Set.indicator_of_notMem hyK, Set.indicator_of_notMem hyU]
    have hLHS : ‖smulFunL2 θ hθ q (embedL2 q α)‖ ^ 2 =
        ∫ y in chartDomain eE x₀,
          (⟪chartZeroQ eE x₀ α' y,
            chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re := by
      rw [smulFunL2_embedL2, embedL2_norm_sq, ← Complex.ofReal_re (dolbeaultL2NormSq _ _),
        ← dolbeaultL2Inner_self_eq_ofReal,
        dolbeaultL2Inner_eq_setIntegral_chartMetricOp eE x₀ _ _ hsupp_α]
      exact (Complex.reCLM.integral_comp_comm hint).symm
    let fS : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
      (hasCompactSupport_mul_chartZeroQ eE x₀ hη α).toSchwartzMap
        (contDiff_mul_chartZeroQ eE x₀ η hη_sub α)
    have hRHS_norm : ‖chartLocL2 eE x₀ q η hη hη_sub (embedL2 q α)‖ ^ 2 =
        ∫ y, ‖fS y‖ ^ 2 := by
      rw [chartLocL2_embedL2, ← BesselPotentialSpace.norm_toLp_eq,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def]
      have hint2 : Integrable (fun y ↦ ⟪fS.toLp 2 volume y, fS.toLp 2 volume y⟫_ℂ) :=
        L2.integrable_inner _ _
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint2]
      refine integral_congr_ae ((fS.coeFn_toLp 2 volume).mono fun y hy ↦ ?_)
      dsimp only
      rw [hy, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hRHS_int : Integrable (fun y ↦ ‖fS y‖ ^ 2) :=
      (fS.continuous.norm.pow 2).integrable_of_hasCompactSupport
        ((hasCompactSupport_mul_chartZeroQ eE x₀ hη α).mono
          (Function.support_subset_iff'.mpr fun y hy ↦ by
            have h0 : η y • chartZeroQ eE x₀ α y = 0 := Function.notMem_support.mp hy
            change ‖η y • chartZeroQ eE x₀ α y‖ ^ 2 = 0
            rw [h0, norm_zero, zero_pow two_ne_zero]))
    have hpt_le : ∀ y ∈ chartDomain eE x₀,
        (⟪chartZeroQ eE x₀ α' y,
          chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re ≤
          C ^ 2 * ‖fS y‖ ^ 2 := by
      intro y hyU
      by_cases hyK : y ∈ K
      · rw [chartZeroQ_smulFunType eE x₀ θ hθ α hyU]
        have h1 := hMH y hyK (((θ (chartPt eE x₀ y) : ℝ) : ℂ) • chartZeroQ eE x₀ α y)
        have hfS : fS y = chartZeroQ eE x₀ α y := by
          rw [HasCompactSupport.toSchwartzMap_toFun, hη_one y hyK, one_smul]
        rw [norm_smul, Complex.norm_real] at h1
        rw [hfS]
        have hCsq : C ^ 2 = MH * B ^ 2 := by
          dsimp only [C]; rw [mul_pow, Real.sq_sqrt hMH_nonneg]
        rw [hCsq]
        calc (⟪((θ (chartPt eE x₀ y) : ℝ) : ℂ) • chartZeroQ eE x₀ α y,
                chartMetricOp eE x₀ q y
                  (((θ (chartPt eE x₀ y) : ℝ) : ℂ) • chartZeroQ eE x₀ α y)⟫_ℂ).re
            ≤ MH * (‖θ (chartPt eE x₀ y)‖ * ‖chartZeroQ eE x₀ α y‖) ^ 2 := h1
          _ = MH * ‖θ (chartPt eE x₀ y)‖ ^ 2 * ‖chartZeroQ eE x₀ α y‖ ^ 2 := by ring
          _ ≤ MH * B ^ 2 * ‖chartZeroQ eE x₀ α y‖ ^ 2 := by
              gcongr; exact hθB (chartPt eE x₀ y)
      · rw [hzero y hyU hyK, Complex.zero_re]
        positivity
    have hint_lhs : IntegrableOn (fun y ↦
        (⟪chartZeroQ eE x₀ α' y,
          chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re)
        (chartDomain eE x₀) volume :=
      Complex.reCLM.integrable_comp hint
    rw [hLHS, mul_pow, hRHS_norm, ← integral_const_mul]
    calc ∫ y in chartDomain eE x₀,
            (⟪chartZeroQ eE x₀ α' y,
              chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re
        ≤ ∫ y in chartDomain eE x₀, C ^ 2 * ‖fS y‖ ^ 2 :=
          setIntegral_mono_on hint_lhs (hRHS_int.const_mul (C ^ 2)).integrableOn
            (isOpen_chartDomain eE x₀).measurableSet hpt_le
      _ ≤ ∫ y, C ^ 2 * ‖fS y‖ ^ 2 :=
          setIntegral_le_integral (hRHS_int.const_mul (C ^ 2))
            (Filter.Eventually.of_forall fun y ↦ by positivity)
  exact le_of_sq_le_sq hsq (mul_nonneg hC_nonneg (norm_nonneg _))

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [ChartedSpace E M] [TopologicalSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℂ E] [NormedSpace ℂ E] [NormedAddCommGroup E] in
/-- Domination criterion for compact operators into a complete space: if `‖T x‖ ≤ C * ‖S x‖`
and `S` is compact, then `T` is compact. -/
theorem isCompactOperator_of_norm_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : X →L[ℂ] Y} {S : X →L[ℂ] Z} (hS : IsCompactOperator S)
    {C : ℝ} (hC : 0 ≤ C) (hnorm : ∀ x : X, ‖T x‖ ≤ C * ‖S x‖) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall T.toLinearMap one_pos).mpr ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  have htb : TotallyBounded (S '' Metric.closedBall 0 1) :=
    hS.totallyBounded_image_closedBall 1
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded htb (ε / (C + 1)) hδ
  have hchoice : ∀ z ∈ t, ∃ x ∈ Metric.closedBall (0 : X) 1, S x = z :=
    fun z hz ↦ ht_sub hz
  choose g hg_mem hg_eq using hchoice
  let _ : Finite t := ht_fin.to_subtype
  refine ⟨Set.range (fun z : t ↦ T (g z.1 z.2)), Set.finite_range _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hSx : S x ∈ ⋃ z ∈ t, Metric.ball z (ε / (C + 1)) := ht_cov ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hSx
  refine mem_iUnion₂.mpr ⟨T (g z hz), ⟨⟨z, hz⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖T x - T (g z hz)‖ < ε
  rw [← map_sub]
  have hdist : ‖S (x - g z hz)‖ < ε / (C + 1) := by
    rw [map_sub, hg_eq z hz, ← dist_eq_norm]
    exact Metric.mem_ball.mp hxz
  calc ‖T (x - g z hz)‖ ≤ C * ‖S (x - g z hz)‖ := hnorm _
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist.le hC
    _ < (C + 1) * (ε / (C + 1)) := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- `chartLocL2 χ ∘ dolbeaultResolvent` is compact by Rellich's theorem (`H² ↪ H⁰`). -/
theorem isCompactOperator_chartLocL2_comp_dolbeaultResolvent
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {χ : 𝓢(CoordinateSpace (2 * n), ℂ)}
    (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
    (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsCompactOperator
      ((chartLocL2 eE x₀ q χ hχ hχ_sub).comp (dolbeaultResolvent hJ q ε hε)) := by
  obtain ⟨η, hη, hη_sub, hη_one⟩ :=
    exists_schwartz_one_nhds_tsupport_subset eE x₀ hχ hχ_sub
  have hχη : ∀ y, χ y * η y = χ y := fun y ↦ by
    by_cases hy : y ∈ tsupport (χ : CoordinateSpace (2 * n) → ℂ)
    · rw [(hη_one y hy).self_of_nhds, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨C₁, hC₁_nonneg, hlift⟩ :=
    exists_chartLocL2_resolventPow_lift hJ eE x₀ q 1 η hη hη_sub
  let K_op : H^{(2 : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) →L[ℂ]
      H^{(0 : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) ∘L
      BesselPotentialSpace.smulLeftCLM (2 : ℝ) χ
  have hK_comp : IsCompactOperator K_op :=
    BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM χ
      (by norm_num : (0 : ℝ) < 2)
  refine (isCompactOperator_iff_totallyBounded_image_closedBall _ one_pos).mpr ?_
  refine (hK_comp.totallyBounded_image_closedBall (C₁ * ε⁻¹)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  obtain ⟨v, hv_eq, hv_norm⟩ := hlift ε hε hε1 u
  have hv_cast : (2 : ℝ) ≤ (2 * (1 : ℕ) : ℝ) := by norm_num
  let v' : H^{(2 : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
    BesselPotentialSpace.inclusion hv_cast v
  refine ⟨v', ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖v'‖ ≤ ‖v‖ := BesselPotentialSpace.norm_inclusion_apply_le _ _
      _ ≤ C₁ * ε⁻¹ ^ 1 * ‖u‖ := hv_norm
      _ ≤ C₁ * ε⁻¹ * 1 := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_left hu1 (mul_nonneg hC₁_nonneg (inv_nonneg.mpr hε.le))
      _ = C₁ * ε⁻¹ := mul_one _
  · refine BesselPotentialSpace.ext ?_
    change (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (BesselPotentialSpace.smulLeftCLM 2 χ v')).toDistr =
      (chartLocL2 eE x₀ q χ hχ hχ_sub (dolbeaultResolvent hJ q ε hε u)).toDistr
    rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_smulLeftCLM,
      BesselPotentialSpace.toDistr_inclusion]
    have hsmul := smulLeftCLM_chartLocL2 eE x₀ q hχ hχ_sub hη hη_sub hχη
      (dolbeaultResolvent hJ q ε hε u)
    rw [← hsmul, BesselPotentialSpace.toDistr_smulLeftCLM]
    congr 1
    have hv_eq' : BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (1 : ℕ)) v =
        chartLocL2 eE x₀ q η hη hη_sub (dolbeaultResolvent hJ q ε hε u) := by
      simpa [pow_one] using hv_eq
    rw [← hv_eq', BesselPotentialSpace.toDistr_inclusion]

private theorem smulFunL2_partition_sum_eq_id {ι : Type*} [Fintype ι]
    (fb : SmoothBumpCovering ι 𝓘(ℝ, E) M Set.univ) (q : ℕ) :
    ∑ i : ι, smulFunL2 (fb.toSmoothPartitionOfUnity i)
        (fb.toSmoothPartitionOfUnity i).contMDiff q =
      ContinuousLinearMap.id ℂ (DolbeaultL2 E M q) := by
  let ρ := fb.toSmoothPartitionOfUnity
  have h1 : (fun x : M ↦ ∑ i : ι, (ρ i : M → ℝ) x) = fun _ ↦ (1 : ℝ) := by
    funext x
    simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hsum : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x : M ↦ ∑ i : ι, (ρ i : M → ℝ) x) :=
    h1 ▸ contMDiff_const
  rw [← smulFunL2_sum Finset.univ (fun i ↦ (ρ i : M → ℝ))
    (fun i ↦ (ρ i).contMDiff) q hsum]
  refine dolbeaultL2_clm_ext fun α ↦ ?_
  rw [smulFunL2_embedL2, ContinuousLinearMap.id_apply]
  congr 1
  ext x v
  have hx : ∑ i : ι, (ρ i : M → ℝ) x = 1 := congrFun h1 x
  simp [coe_smulFunType, coe_smulFunForm, hx]

/-- **Compactness of the Dolbeault resolvent `R_{q, ε}`** for `0 < ε ≤ 1`. -/
theorem isCompactOperator_dolbeaultResolvent
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsCompactOperator (dolbeaultResolvent hJ q ε hε) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  obtain ⟨ι, _, fb, hsub⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_smoothBumpCovering_isSubordinate
      (I := 𝓘(ℝ, E)) (U := fun x : M ↦ (chartAt E x).source)
      fun x _ ↦ (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  let ρ := fb.toSmoothPartitionOfUnity
  have hρ_sub : ∀ i : ι, tsupport (ρ i : M → ℝ) ⊆ (chartAt E (fb.c i)).source :=
    hsub.toSmoothPartitionOfUnity
  have hterm (i : ι) :
      IsCompactOperator ((smulFunL2 (ρ i) (ρ i).contMDiff q).comp
        (dolbeaultResolvent hJ q ε hε)) := by
    have hK_comp : IsCompact (chartMap eE (fb.c i) '' tsupport (ρ i : M → ℝ)) :=
      ((isClosed_tsupport _).isCompact).image_of_continuousOn
        ((continuousOn_chartMap eE (fb.c i)).mono (hρ_sub i))
    have hK_sub :
        chartMap eE (fb.c i) '' tsupport (ρ i : M → ℝ) ⊆ chartDomain eE (fb.c i) := by
      rintro _ ⟨x, hx, rfl⟩
      exact chartMap_mem_chartDomain eE (fb.c i) (hρ_sub i hx)
    obtain ⟨η, hη, hη_sub, hη_one⟩ :=
      exists_schwartz_one_nhds_tsupport_subset eE (fb.c i) hK_comp hK_sub
    obtain ⟨C, hC_nonneg, hle⟩ := exists_norm_smulFunL2_le_chartLocL2 eE (fb.c i) q (ρ i)
      (ρ i).contMDiff (hρ_sub i) hη hη_sub (fun y hy ↦ (hη_one y hy).self_of_nhds)
    exact isCompactOperator_of_norm_le
      (isCompactOperator_chartLocL2_comp_dolbeaultResolvent hJ eE (fb.c i) q
        hη hη_sub ε hε hε1)
      hC_nonneg fun u ↦ hle (dolbeaultResolvent hJ q ε hε u)
  have hsum_id := smulFunL2_partition_sum_eq_id fb q
  have hR_eq : dolbeaultResolvent hJ q ε hε =
      ∑ i : ι, (smulFunL2 (ρ i) (ρ i).contMDiff q).comp (dolbeaultResolvent hJ q ε hε) := by
    ext u
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    have := congrArg (fun T : DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q ↦
      T (dolbeaultResolvent hJ q ε hε u)) hsum_id
    simpa [FunLike.coe_sum, Finset.sum_apply] using this.symm
  rw [hR_eq]
  have hsum_comp : ∀ s : Finset ι,
      IsCompactOperator (⇑(∑ i ∈ s,
        (smulFunL2 (ρ i) (ρ i).contMDiff q).comp (dolbeaultResolvent hJ q ε hε))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isCompactOperator_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum_comp Finset.univ

end ResolventCompact

/-! ### Part 2: Global Smooth Regularity and Quantitative `C⁰` Bounds -/

section GlobalRegularity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [ChartedSpace E M] [TopologicalSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℂ E] [NormedSpace ℂ E] [NormedAddCommGroup E] in
/-- Bridge from an `H^s` lift of `w : H^0` to `MemSobolev s 2 (w.toLp : 𝓢')` with matching
norm. -/
theorem memSobolev_toLp_of_inclusion_eq {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ} (hs : 0 ≤ s)
    {v : H^{s}(CoordinateSpace m, F)} {w : H^{0}(CoordinateSpace m, F)}
    (hvw : BesselPotentialSpace.inclusion hs v = w) :
    ∃ hw : MemSobolev s 2 ((w.toLp : Lp F 2 (volume : Measure (CoordinateSpace m))) :
        𝓢'(CoordinateSpace m, F)),
      hw.toBesselPotentialSpace = v := by
  have htoDistr : ((w.toLp : Lp F 2 (volume : Measure (CoordinateSpace m))) :
      𝓢'(CoordinateSpace m, F)) = v.toDistr := by
    rw [← BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply,
      ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply,
      ← hvw, BesselPotentialSpace.toDistr_inclusion]
  have hw : MemSobolev s 2 ((w.toLp : Lp F 2 (volume : Measure (CoordinateSpace m))) :
      𝓢'(CoordinateSpace m, F)) := htoDistr ▸ v.memSobolev_toDistr
  refine ⟨hw, BesselPotentialSpace.ext ?_⟩
  rw [MemSobolev.toBesselPotentialSpace_toDistr, htoDistr]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [ChartedSpace E M] [TopologicalSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℂ E] [NormedSpace ℂ E] [NormedAddCommGroup E] in
/-- If `w : H^0` lifts to `H^{2k}` for every `k : ℕ`, then `w.toLp` agrees a.e. with a `C^∞`
function. -/
theorem exists_contDiff_infty_ae_eq_of_forall_lift {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (w : H^{0}(CoordinateSpace m, F))
    (hlift : ∀ k : ℕ, ∃ v : H^{(2 * k : ℝ)}(CoordinateSpace m, F),
      BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) v = w) :
    ∃ g : CoordinateSpace m → F, ContDiff ℝ ∞ g ∧ w.toLp =ᵐ[volume] g := by
  have hC (k : ℕ) :
      ∃ g : CoordinateSpace m → F, ContDiff ℝ k g ∧ w.toLp =ᵐ[volume] g := by
    obtain ⟨v, hv⟩ := hlift (m + k + 1)
    obtain ⟨hw, _⟩ := memSobolev_toLp_of_inclusion_eq (by positivity) hv
    have hdim : Module.finrank ℝ (CoordinateSpace m) + 2 * k <
        2 * (2 * ((m + k + 1 : ℕ) : ℝ)) := by
      rw [finrank_euclideanSpace_fin]
      push_cast
      linarith
    exact hw.exists_contDiff_ae_eq hdim
  obtain ⟨g₀, hg₀_cd, hg₀_ae⟩ := hC 0
  refine ⟨g₀, contDiff_infty.mpr fun k ↦ ?_, hg₀_ae⟩
  obtain ⟨gk, hgk_cd, hgk_ae⟩ := hC k
  have hae : gk =ᵐ[volume] g₀ := hgk_ae.symm.trans hg₀_ae
  have heq : gk = g₀ := (hgk_cd.continuous.ae_eq_iff_eq volume hg₀_cd.continuous).mp hae
  exact heq ▸ hgk_cd

/-- **Global smooth regularity theorem**: if `u ∈ DolbeaultL2` has `H^{2k}` chart localizations
for all charts, all compactly supported cutoffs, and all `k : ℕ`, then `u = embedL2 q α` for a
smooth `(0, q)`-form `α`. -/
theorem exists_smooth_of_forall_chartLocL2_memSobolev {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) {q : ℕ} (u : DolbeaultL2 E M q)
    (hreg : ∀ (x₀ : M) (χ : 𝓢(CoordinateSpace (2 * n), ℂ))
      (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
      (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
      (k : ℕ),
      ∃ v : H^{(2 * k : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
        BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) v =
          chartLocL2 eE x₀ q χ hχ hχ_sub u) :
    ∃ α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q, embedL2 q α = u := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨ι, _, fb, hsub⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_smoothBumpCovering_isSubordinate
      (I := 𝓘(ℝ, E)) (U := fun x : M ↦ (chartAt E x).source)
      fun x _ ↦ (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  let ρ := fb.toSmoothPartitionOfUnity
  have hρ_sub : ∀ i : ι, tsupport (ρ i : M → ℝ) ⊆ (chartAt E (fb.c i)).source :=
    hsub.toSmoothPartitionOfUnity
  have hpiece (i : ι) :
      ∃ αi : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
        ∀ β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
          ⟪embedL2 q β, embedL2 q αi⟫_ℂ =
            ⟪embedL2 q (smulFunType (ρ i) (ρ i).contMDiff β), u⟫_ℂ := by
    let x₀ := fb.c i
    let K : Set (CoordinateSpace (2 * n)) := chartMap eE x₀ '' tsupport (ρ i : M → ℝ)
    have hK_comp : IsCompact K :=
      ((isClosed_tsupport _).isCompact).image_of_continuousOn
        ((continuousOn_chartMap eE x₀).mono (hρ_sub i))
    have hK_sub : K ⊆ chartDomain eE x₀ := by
      rintro _ ⟨x, hx, rfl⟩
      exact chartMap_mem_chartDomain eE x₀ (hρ_sub i hx)
    obtain ⟨χ, hχ, hχ_sub, hχ_one⟩ :=
      exists_schwartz_one_nhds_tsupport_subset eE x₀ hK_comp hK_sub
    obtain ⟨g, hg_cd, hg_ae⟩ :=
      exists_contDiff_infty_ae_eq_of_forall_lift (chartLocL2 eE x₀ q χ hχ hχ_sub u)
        (hreg x₀ χ hχ hχ_sub)
    let f : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) := by
      classical
      exact fun y ↦
        if y ∈ chartDomain eE x₀ then ((ρ i (chartPt eE x₀ y) : ℝ) : ℂ) • g y else 0
    have hf_supp_sub : tsupport f ⊆ K := by
      refine closure_minimal (fun y hy ↦ ?_) hK_comp.isClosed
      by_contra hnot
      have hf0 : f y = 0 := by
        classical
        by_cases hyU : y ∈ chartDomain eE x₀
        · have hpt : chartPt eE x₀ y ∉ tsupport (ρ i : M → ℝ) := fun hmem ↦
            hnot ⟨chartPt eE x₀ y, hmem, chartMap_chartPt eE x₀ hyU⟩
          have hρ0 : ρ i (chartPt eE x₀ y) = 0 := image_eq_zero_of_notMem_tsupport hpt
          simp [f, hyU, hρ0]
        · simp [f, hyU]
      exact hy hf0
    have hf_sub : tsupport f ⊆ chartDomain eE x₀ := hf_supp_sub.trans hK_sub
    have hf_supp : HasCompactSupport f := hK_comp.of_isClosed_subset isClosed_closure hf_supp_sub
    have hf_cd : ContDiff ℝ ∞ f := by
      classical
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hyU : y ∈ chartDomain eE x₀
      · have hρ_chart : ContMDiffAt 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ) ∞
            (fun z ↦ (ρ i : M → ℝ) (chartPt eE x₀ z)) y :=
          ((ρ i).contMDiff.contMDiffAt).comp y
            ((contMDiffOn_chartPt eE x₀).contMDiffAt ((isOpen_chartDomain eE x₀).mem_nhds hyU))
        have hρ_cd : ContDiffAt ℝ ∞ (fun z ↦ ((ρ i (chartPt eE x₀ z) : ℝ) : ℂ)) y :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp y (contMDiffAt_iff_contDiffAt.mp hρ_chart)
        refine (hρ_cd.smul hg_cd.contDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hyU] with z hz
        simp [f, hz]
      · have hnot : y ∉ tsupport f := fun h ↦ hyU (hf_sub h)
        exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot)
    let αi := pushChartZeroQ eE x₀ f hf_cd hf_supp hf_sub
    refine ⟨αi, fun β ↦ ?_⟩
    have hsupp_β : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ)
        (smulFunType (ρ i) (ρ i).contMDiff β).1.1 ⊆ chartPt eE x₀ '' K := by
      have h1 : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ)
          (smulFunType (ρ i) (ρ i).contMDiff β).1.1 ⊆ tsupport (ρ i : M → ℝ) :=
        closure_mono (Function.support_subset_iff'.mpr fun x hx ↦ by
          have hρ0 : ρ i x = 0 := Function.notMem_support.mp hx
          simp [coe_smulFunType, coe_smulFunForm, hρ0]; rfl)
      refine h1.trans fun x hx ↦
        ⟨chartMap eE x₀ x, ⟨x, hx, rfl⟩, chartPt_chartMap eE x₀ (hρ_sub i hx)⟩
    rw [inner_embedL2_eq_chartLocL2 eE x₀ q hχ hχ_sub hK_comp hK_sub
      (fun y hy ↦ (hχ_one y hy).self_of_nhds) _ hsupp_β u]
    rw [embedL2_inner, ← dolbeaultL2Inner_conj_symm,
      dolbeaultL2Inner_pushChartZeroQ_left eE x₀ hf_cd hf_supp hf_sub β, ← integral_conj]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartDomain eE x₀) fun y hy ↦ by
      classical simp [f, hy]]
    refine setIntegral_congr_ae (isOpen_chartDomain eE x₀).measurableSet ?_
    filter_upwards [hg_ae] with y hy hyU
    classical
    simp only [f, hyU, ↓reduceIte,
      chartZeroQ_smulFunType eE x₀ (ρ i) (ρ i).contMDiff β hyU, hy]
    rw [inner_conj_symm, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  choose α_fn hα_fn using hpiece
  refine ⟨∑ i : ι, α_fn i, dolbeaultL2_ext_inner fun β ↦ ?_⟩
  rw [map_sum, inner_sum]
  have hsum_eq : ∑ i : ι, ⟪embedL2 q β, embedL2 q (α_fn i)⟫_ℂ =
      ∑ i : ι, ⟪smulFunL2 (ρ i) (ρ i).contMDiff q (embedL2 q β), u⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smulFunL2_embedL2, hα_fn i β]
  rw [hsum_eq, ← sum_inner]
  have hsum_β : ∑ i : ι, smulFunL2 (ρ i) (ρ i).contMDiff q (embedL2 q β) = embedL2 q β := by
    have h := congrArg (fun T : DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q ↦ T (embedL2 q β))
      (smulFunL2_partition_sum_eq_id fb q)
    simpa [FunLike.coe_sum, Finset.sum_apply] using h
  rw [hsum_β]

/-- Any `u ∈ DolbeaultL2` lying in the range of `R_{q, ε}^k` for every `k : ℕ` is represented
by a smooth `(0, q)`-form. -/
theorem exists_smooth_of_forall_range_resolventPow
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {u : DolbeaultL2 E M q}
    (hrange : ∀ k : ℕ, ∃ w : DolbeaultL2 E M q, (dolbeaultResolvent hJ q ε hε ^ k) w = u) :
    ∃ α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q, embedL2 q α = u := by
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  refine exists_smooth_of_forall_chartLocL2_memSobolev eE u fun x₀ χ hχ hχ_sub k ↦ ?_
  obtain ⟨w, rfl⟩ := hrange k
  obtain ⟨_, _, hlift⟩ := exists_chartLocL2_resolventPow_lift hJ eE x₀ q k χ hχ hχ_sub
  obtain ⟨v, hv, _⟩ := hlift ε hε hε1 w
  exact ⟨v, hv⟩

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The smooth differential operator `I + ε Δ_q` on smooth `(0, q)`-forms. -/
def oneAddSmulLaplacian (q : ℕ) (ε : ℝ) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) 0 q :=
  LinearMap.id + (ε : ℂ) • dolbeaultLaplacian q

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
@[simp]
theorem oneAddSmulLaplacian_apply (q : ℕ) (ε : ℝ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    oneAddSmulLaplacian q ε α = α + (ε : ℂ) • dolbeaultLaplacian q α := by
  rfl

theorem dolbeaultResolvent_pow_oneAddSmulLaplacian_pow
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ (k : ℕ) (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q),
      (dolbeaultResolvent hJ q ε hε ^ k) (embedL2 q ((oneAddSmulLaplacian q ε ^ k) α)) =
        embedL2 q α := by
  intro k
  induction k with
  | zero =>
    intro α; simp
  | succ k ih =>
    intro α
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      pow_succ, mul_apply_eq_comp, ih (oneAddSmulLaplacian q ε α),
      oneAddSmulLaplacian_apply]
    exact dolbeaultResolvent_apply_add_smul_laplacian hJ q ε hε α

/-- For every smooth `(0, q)`-form `α` and every `m : ℕ`, `R_{q, ε}^m (embedL2 q α)` is
represented by a smooth `(0, q)`-form. -/
theorem exists_resolventPow_smooth
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ∃ β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      embedL2 q β = (dolbeaultResolvent hJ q ε hε ^ m) (embedL2 q α) := by
  refine exists_smooth_of_forall_range_resolventPow hJ hε hε1 fun k ↦ ?_
  refine ⟨(dolbeaultResolvent hJ q ε hε ^ m)
    (embedL2 q ((oneAddSmulLaplacian q ε ^ k) α)), ?_⟩
  have hcomm : (dolbeaultResolvent hJ q ε hε ^ k) * (dolbeaultResolvent hJ q ε hε ^ m) =
      (dolbeaultResolvent hJ q ε hε ^ m) * (dolbeaultResolvent hJ q ε hε ^ k) := by
    rw [← pow_add, ← pow_add, add_comm]
  change ((dolbeaultResolvent hJ q ε hε ^ k) * (dolbeaultResolvent hJ q ε hε ^ m))
    (embedL2 q ((oneAddSmulLaplacian q ε ^ k) α)) = _
  rw [hcomm, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    dolbeaultResolvent_pow_oneAddSmulLaplacian_pow hJ q ε hε k α]

/-- Smooth representative of `R_{q, ε}^m (embedL2 q α)` for a smooth `(0, q)`-form `α`. -/
def resolventPowSmooth
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q :=
  Classical.choose (exists_resolventPow_smooth hJ q ε hε hε1 m α)

@[simp]
theorem embedL2_resolventPowSmooth
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    embedL2 q (resolventPowSmooth hJ q ε hε hε1 m α) =
      (dolbeaultResolvent hJ q ε hε ^ m) (embedL2 q α) :=
  Classical.choose_spec (exists_resolventPow_smooth hJ q ε hε hε1 m α)

theorem resolventPowSmooth_add
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    resolventPowSmooth hJ q ε hε hε1 m (α + β) =
      resolventPowSmooth hJ q ε hε hε1 m α + resolventPowSmooth hJ q ε hε hε1 m β := by
  apply embedL2_injective q
  rw [map_add, embedL2_resolventPowSmooth, embedL2_resolventPowSmooth,
    embedL2_resolventPowSmooth, map_add, map_add]

theorem resolventPowSmooth_smul
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) (c : ℂ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    resolventPowSmooth hJ q ε hε hε1 m (c • α) =
      c • resolventPowSmooth hJ q ε hε hε1 m α := by
  apply embedL2_injective q
  rw [map_smul, embedL2_resolventPowSmooth, embedL2_resolventPowSmooth, map_smul, map_smul]

theorem resolventPowSmooth_oneAddSmulLaplacian_pow
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    resolventPowSmooth hJ q ε hε hε1 m ((oneAddSmulLaplacian q ε ^ m) α) = α := by
  apply embedL2_injective q
  rw [embedL2_resolventPowSmooth,
    dolbeaultResolvent_pow_oneAddSmulLaplacian_pow hJ q ε hε m α]

/-- Single-chart quantitative pointwise `C⁰` bound for `resolventPowSmooth` of order `n + 1`. -/
private theorem exists_resolventPow_pointwise_bound_chart
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K)
    (hKU : K ⊆ chartDomain eE x₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
        (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
        (x : M), x ∈ (chartAt E x₀).source → chartMap eE x₀ x ∈ K →
          √(hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q)
            ((resolventPowSmooth hJ q ε hε hε1 (n + 1) α).1.1 x)) ≤
            C * ε⁻¹ ^ (n + 1) * ‖embedL2 q α‖ := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨χ, hχ, hχ_sub, hχ_one⟩ := exists_schwartz_one_nhds_tsupport_subset eE x₀ hK hKU
  obtain ⟨C₁, hC₁_nonneg, hlift⟩ :=
    exists_chartLocL2_resolventPow_lift hJ eE x₀ q (n + 1) χ hχ hχ_sub
  have hdim : Module.finrank ℝ (CoordinateSpace (2 * n)) < 2 * (2 * ((n + 1 : ℕ) : ℝ)) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  obtain ⟨CS, hCS_nonneg, hSob⟩ :=
    exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
      (E := CoordinateSpace (2 * n)) (F := ↥(zeroQSubmodule n q)) hdim
  obtain ⟨MH, hMH_nonneg, hMH⟩ := exists_chartMetricOp_upper_bound eE x₀ q hK hKU
  obtain ⟨cvol, hcvol_pos, hcvol⟩ := exists_chartVolumeDensity_lower_bound eE x₀ hK hKU
  let C : ℝ := √(MH / cvol) * CS * C₁
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun ε hε hε1 α x hx_src hyK ↦ ?_⟩
  let β := resolventPowSmooth hJ q ε hε hε1 (n + 1) α
  obtain ⟨v, hv_eq, hv_norm⟩ := hlift ε hε hε1 (embedL2 q α)
  rw [← embedL2_resolventPowSmooth hJ q ε hε hε1 (n + 1) α] at hv_eq
  obtain ⟨hw, hw_eq⟩ := memSobolev_toLp_of_inclusion_eq (by positivity) hv_eq
  have hae_norm : ∀ᵐ y ∂volume,
      ‖χ y • chartZeroQ eE x₀ β y‖ ≤ CS * ‖v‖ := by
    filter_upwards [hSob hw, chartLocL2_embedL2_toLp eE x₀ q χ hχ hχ_sub β] with y h1 h2
    rw [← h2, ← hw_eq]
    exact h1
  have hcont_g : Continuous (fun y ↦ χ y • chartZeroQ eE x₀ β y) :=
    (contDiff_mul_chartZeroQ eE x₀ χ hχ_sub β).continuous
  have hle_everywhere : ∀ y : CoordinateSpace (2 * n),
      ‖χ y • chartZeroQ eE x₀ β y‖ ≤ CS * ‖v‖ := by
    intro y
    by_contra hlt
    push Not at hlt
    let S_gt : Set (CoordinateSpace (2 * n)) :=
      {z : CoordinateSpace (2 * n) | CS * ‖v‖ < ‖χ z • chartZeroQ eE x₀ β z‖}
    have hopen : IsOpen S_gt := isOpen_lt continuous_const hcont_g.norm
    have hpos : 0 < volume S_gt := hopen.measure_pos volume ⟨y, hlt⟩
    have hzero : volume S_gt = 0 := by
      rw [ae_iff] at hae_norm
      exact measure_mono_null (fun z hz ↦ not_le.mpr hz) hae_norm
    exact hpos.ne' hzero
  let y := chartMap eE x₀ x
  have hyU : y ∈ chartDomain eE x₀ := hKU hyK
  have hpt : chartPt eE x₀ y = x := chartPt_chartMap eE x₀ hx_src
  have hnorm_cz :
      ‖chartZeroQ eE x₀ β y‖ ≤ CS * C₁ * ε⁻¹ ^ (n + 1) * ‖embedL2 q α‖ := by
    have h1 := hle_everywhere y
    rw [(hχ_one y hyK).self_of_nhds, one_smul] at h1
    calc ‖chartZeroQ eE x₀ β y‖ ≤ CS * ‖v‖ := h1
      _ ≤ CS * (C₁ * ε⁻¹ ^ (n + 1) * ‖embedL2 q α‖) :=
          mul_le_mul_of_nonneg_left hv_norm hCS_nonneg
      _ = CS * C₁ * ε⁻¹ ^ (n + 1) * ‖embedL2 q α‖ := by ring
  have hinner := inner_chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y) (chartZeroQ eE x₀ β y)
  dsimp only at hinner
  rw [chartLiftForm_chartZeroQ eE x₀ β hyU, hpt, hermitianFormInner_self_eq_ofReal] at hinner
  have hre :
      (⟪chartZeroQ eE x₀ β y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y)⟫_ℂ).re =
        (haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ x) *
          hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) := by
    rw [hinner, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hvol_le : cvol ≤ haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ x := by
    simpa [hpt] using hcvol y hyK
  have hsq_form : hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) ≤
      (MH / cvol) * ‖chartZeroQ eE x₀ β y‖ ^ 2 := by
    have hnn : 0 ≤ hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) :=
      hermitianFormNormSq_nonneg _
    have h1 : cvol * hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) ≤
        MH * ‖chartZeroQ eE x₀ β y‖ ^ 2 := by
      calc cvol * hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x)
          ≤ (haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ x) *
              hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) :=
            mul_le_mul_of_nonneg_right hvol_le hnn
        _ = (⟪chartZeroQ eE x₀ β y,
              chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y)⟫_ℂ).re := hre.symm
        _ ≤ MH * ‖chartZeroQ eE x₀ β y‖ ^ 2 := hMH y hyK _
    rw [div_mul_eq_mul_div, le_div_iff₀ hcvol_pos, mul_comm _ cvol]
    exact h1
  calc √(hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x))
      ≤ √((MH / cvol) * ‖chartZeroQ eE x₀ β y‖ ^ 2) := Real.sqrt_le_sqrt hsq_form
    _ = √(MH / cvol) * ‖chartZeroQ eE x₀ β y‖ := by
        rw [Real.sqrt_mul (div_nonneg hMH_nonneg hcvol_pos.le), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √(MH / cvol) * (CS * C₁ * ε⁻¹ ^ (n + 1) * ‖embedL2 q α‖) :=
        mul_le_mul_of_nonneg_left hnorm_cz (Real.sqrt_nonneg _)
    _ = C * ε⁻¹ ^ (n + 1) * ‖embedL2 q α‖ := by dsimp only [C]; ring

/-- **Uniform pointwise `C⁰` bound for `R_{q, ε}^{n + 1}`** over all `ε ∈ (0, 1]`, all smooth
`(0, q)`-forms `α`, and all points `x ∈ M`. -/
theorem exists_resolventPow_pointwise_bound
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
        (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (x : M),
        √(hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q)
          ((resolventPowSmooth hJ q ε hε hε1 (Module.finrank ℂ E + 1) α).1.1 x)) ≤
          C * ε⁻¹ ^ (Module.finrank ℂ E + 1) * ‖embedL2 q α‖ := by
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  have hrad (x₀ : M) : ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartMap eE x₀ x₀) r ⊆ chartDomain eE x₀ := by
    obtain ⟨δ, hδ, hsub⟩ :=
      Metric.isOpen_iff.mp (isOpen_chartDomain eE x₀) (chartMap eE x₀ x₀)
        (chartMap_mem_chartDomain eE x₀ (mem_chart_source E x₀))
    exact ⟨δ / 2, half_pos hδ, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hrad
  let U : M → Set M := fun x₀ ↦
    (chartAt E x₀).source ∩ chartMap eE x₀ ⁻¹' Metric.ball (chartMap eE x₀ x₀) (r x₀)
  have hU_nhds (x₀ : M) : U x₀ ∈ 𝓝 x₀ := by
    have hcont : ContinuousAt (chartMap eE x₀) x₀ :=
      (continuousOn_chartMap eE x₀).continuousAt
        ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))
    exact Filter.inter_mem ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))
      (hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ (hr_pos x₀)))
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x₀ _ ↦ hU_nhds x₀)
  have hchart (x₀ : M) := exists_resolventPow_pointwise_bound_chart hJ eE x₀ q
    (isCompact_closedBall (chartMap eE x₀ x₀) (r x₀)) (hr_sub x₀)
  choose C_fn hC_nonneg hC_bound using hchart
  refine ⟨∑ x₀ ∈ s, C_fn x₀, Finset.sum_nonneg fun x₀ _ ↦ hC_nonneg x₀,
    fun ε hε hε1 α x ↦ ?_⟩
  have hx_cov : x ∈ ⋃ x₀ ∈ s, U x₀ := hs (mem_univ x)
  obtain ⟨x₀, hx₀, hx_src, hx_ball⟩ := mem_iUnion₂.mp hx_cov
  have hx_cb : chartMap eE x₀ x ∈ Metric.closedBall (chartMap eE x₀ x₀) (r x₀) :=
    Metric.ball_subset_closedBall hx_ball
  calc √(hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q)
          ((resolventPowSmooth hJ q ε hε hε1 (Module.finrank ℂ E + 1) α).1.1 x))
      ≤ C_fn x₀ * ε⁻¹ ^ (Module.finrank ℂ E + 1) * ‖embedL2 q α‖ :=
        hC_bound x₀ ε hε hε1 α x hx_src hx_cb
    _ ≤ (∑ z ∈ s, C_fn z) * ε⁻¹ ^ (Module.finrank ℂ E + 1) * ‖embedL2 q α‖ := by
        have hle : C_fn x₀ ≤ ∑ z ∈ s, C_fn z :=
          Finset.single_le_sum (fun z _ ↦ hC_nonneg z) hx₀
        have hnn : 0 ≤ ε⁻¹ ^ (Module.finrank ℂ E + 1) * ‖embedL2 q α‖ := by positivity
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hle hnn

end GlobalRegularity

/-! ### Part 3: Smooth Orthonormal Spectral Decomposition and Hodge Theory -/

/-- Smooth harmonic `(0, q)`-forms `ℋ^{0, q}(M) = ker Δ_q`. -/
def dolbeaultHarmonicForms (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (q : ℕ) : Submodule ℂ ((ofComplexManifold E M).typeForms (F := ℂ) 0 q) :=
  LinearMap.ker (dolbeaultLaplacian q)

@[simp]
theorem mem_dolbeaultHarmonicForms {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    α ∈ dolbeaultHarmonicForms E M q ↔ dolbeaultLaplacian q α = 0 := by
  rfl

section SpectralHodge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [ChartedSpace E M] [TopologicalSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℂ E] [NormedSpace ℂ E] [NormedAddCommGroup E] in
/-- Bounded diagonal operator on a Hilbert space with respect to a `HilbertBasis`. -/
private def diagOp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (m : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i, ‖m i‖ ≤ B) : H →L[ℂ] H := by
  have h2 : (0 : ℝ) < ENNReal.toReal 2 := by norm_num
  have hmem (x : H) : Memℓp (fun i ↦ m i * b.repr x i) 2 := by
    rw [memℓp_gen_iff h2]
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
      (((b.repr x).2.summable h2).mul_left (B ^ (2 : ℝ)))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)
  let fLin : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ b.repr.symm ⟨fun i ↦ m i * b.repr x i, hmem x⟩
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        ext i
        change m i * b.repr (x + y) i = m i * b.repr x i + m i * b.repr y i
        rw [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext i
        change m i * b.repr (c • x) i = c * (m i * b.repr x i)
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  refine fLin.mkContinuous B fun x ↦ ?_
  change ‖b.repr.symm ⟨fun i ↦ m i * b.repr x i, hmem x⟩‖ ≤ B * ‖x‖
  rw [LinearIsometryEquiv.norm_map, ← b.repr.norm_map x]
  let z : lp (fun _ : ι ↦ ℂ) 2 := ⟨fun i ↦ m i * b.repr x i, hmem x⟩
  let y : lp (fun _ : ι ↦ ℂ) 2 := b.repr x
  have hsq : ‖z‖ ^ 2 ≤ (B * ‖y‖) ^ 2 := by
    have hz2 := lp.norm_rpow_eq_tsum h2 z
    have hy2 := lp.norm_rpow_eq_tsum h2 y
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hz2 hy2
    rw [hz2, mul_pow, hy2, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i ↦ ?_)
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using z.2.summable h2)
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (y.2.summable h2).mul_left (B ^ 2))
    simp only [z, y, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg _))

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [ChartedSpace E M] [TopologicalSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℂ E] [NormedSpace ℂ E] [NormedAddCommGroup E] in
private theorem diagOp_repr {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (m : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i, ‖m i‖ ≤ B) (x : H) (i : ι) :
    b.repr (diagOp b m hB hm x) i = m i * b.repr x i := by
  simp only [diagOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Smooth orthonormal spectral theorem for the Dolbeault Laplacian `Δ_q`**: there is a Hilbert
basis of `DolbeaultL2 E M q` consisting of smooth eigenforms of `Δ_q` with nonnegative real
eigenvalues accumulating only at `∞`. -/
theorem exists_dolbeault_spectral_basis
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) :
    ∃ (s : Set (DolbeaultL2 E M q)) (b : HilbertBasis s ℂ (DolbeaultL2 E M q))
      (eigenform : s → (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
      (lam : s → ℝ),
      (∀ i : s, embedL2 q (eigenform i) = b i) ∧
      (∀ i : s, 0 ≤ lam i) ∧
      (∀ i : s, dolbeaultLaplacian q (eigenform i) = (lam i : ℂ) • eigenform i) ∧
      (∀ (ε : ℝ) (hε : 0 < ε) (i : s),
        dolbeaultResolvent hJ q ε hε (b i) = (((1 + ε * lam i)⁻¹ : ℝ) : ℂ) • b i) ∧
      (∀ R : ℝ, Set.Finite {i : s | lam i ≤ R}) := by
  let R₁ := dolbeaultResolvent hJ q 1 one_pos
  have hcomp : IsCompactOperator R₁ := isCompactOperator_dolbeaultResolvent hJ q 1 one_pos le_rfl
  have hsymm : (R₁ : DolbeaultL2 E M q →ₗ[ℂ] DolbeaultL2 E M q).IsSymmetric :=
    dolbeaultResolvent_isSymmetric hJ q 1 one_pos
  have hker : LinearMap.ker (R₁ : DolbeaultL2 E M q →ₗ[ℂ] DolbeaultL2 E M q) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (dolbeaultResolvent_injective hJ q 1 one_pos)
  obtain ⟨s, b, nu, hb, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hcomp hsymm hker
  have hRb (i : s) : R₁ (b i) = nu i • b i := by
    have h1 : b i = (i : DolbeaultL2 E M q) := congrFun hb i
    rw [h1]
    exact (hev i).apply_eq_smul
  have hnu_inner (i : s) : nu i = ⟪b i, R₁ (b i)⟫_ℂ := by
    rw [hRb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hnu_real (i : s) : ((nu i).re : ℂ) = nu i := by
    have hconj : starRingEnd ℂ (nu i) = nu i := by
      rw [hnu_inner i, inner_conj_symm]
      exact hsymm (b i) (b i)
    exact Complex.conj_eq_iff_re.mp hconj
  have hnu_pos (i : s) : 0 < (nu i).re := by
    have hnn : 0 ≤ (nu i).re := by
      rw [hnu_inner i]
      exact dolbeaultResolvent_inner_self_nonneg hJ q 1 one_pos (b i)
    refine lt_of_le_of_ne hnn fun h0 ↦ hnu_ne i ?_
    rw [← hnu_real i, ← h0, Complex.ofReal_zero]
  have hnu_le_one (i : s) : (nu i).re ≤ 1 := by
    have h1 : ‖nu i‖ ≤ 1 := by
      calc ‖nu i‖ = ‖nu i‖ * ‖b i‖ := by rw [b.orthonormal.1 i, mul_one]
        _ = ‖nu i • b i‖ := (norm_smul _ _).symm
        _ = ‖R₁ (b i)‖ := by rw [hRb i]
        _ ≤ ‖b i‖ := norm_dolbeaultResolvent_apply_le hJ q 1 one_pos (b i)
        _ = 1 := b.orthonormal.1 i
    exact (Complex.re_le_norm (nu i)).trans h1
  let lam : s → ℝ := fun i ↦ (nu i).re⁻¹ - 1
  have hlam_nonneg (i : s) : 0 ≤ lam i := by
    have h1 : 1 ≤ (nu i).re⁻¹ := (one_le_inv₀ (hnu_pos i)).mpr (hnu_le_one i)
    dsimp only [lam]; linarith
  have hsmooth (i : s) :
      ∃ φ : (ofComplexManifold E M).typeForms (F := ℂ) 0 q, embedL2 q φ = b i := by
    refine exists_smooth_of_forall_range_resolventPow hJ one_pos le_rfl fun k ↦ ?_
    refine ⟨((nu i)⁻¹ ^ k) • b i, ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_smul,
        hRb i, smul_smul, pow_succ, mul_assoc, inv_mul_cancel₀ (hnu_ne i), mul_one]
      exact ih
  choose eigenform heigenform using hsmooth
  have hlap (i : s) : dolbeaultLaplacian q (eigenform i) = (lam i : ℂ) • eigenform i := by
    have h1 := dolbeaultResolvent_apply_add_smul_laplacian hJ q 1 one_pos (eigenform i)
    simp only [Complex.ofReal_one] at h1
    have h2 : R₁ ((nu i)⁻¹ • embedL2 q (eigenform i)) = embedL2 q (eigenform i) := by
      rw [map_smul, heigenform i, hRb i, smul_smul, inv_mul_cancel₀ (hnu_ne i), one_smul]
    have h3 : embedL2 q (eigenform i + (1 : ℂ) • dolbeaultLaplacian q (eigenform i)) =
        embedL2 q ((nu i)⁻¹ • eigenform i) := by
      apply dolbeaultResolvent_injective hJ q 1 one_pos
      rw [h1, map_smul, h2]
    have h4 := embedL2_injective q h3
    rw [one_smul] at h4
    have hsub : dolbeaultLaplacian q (eigenform i) = ((nu i)⁻¹ - 1) • eigenform i := by
      rw [sub_smul, one_smul, ← h4]
      abel
    have hcoef : (nu i)⁻¹ - 1 = (lam i : ℂ) := by
      rw [← hnu_real i, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [hsub, hcoef]
  have hres (ε : ℝ) (hε : 0 < ε) (i : s) :
      dolbeaultResolvent hJ q ε hε (b i) =
        (((1 + ε * lam i)⁻¹ : ℝ) : ℂ) • b i := by
    rw [← heigenform i]
    exact dolbeaultResolvent_apply_eigenform hJ q ε hε (hlam_nonneg i) (hlap i)
  have hfin (R : ℝ) : Set.Finite {i : s | lam i ≤ R} := by
    by_cases hR : R < 0
    · refine Set.finite_empty.subset fun i hi ↦ ?_
      exfalso; linarith [hlam_nonneg i, show lam i ≤ R from hi]
    · push Not at hR
      let δ : ℝ := (1 + R)⁻¹ / 2
      have hδ : 0 < δ := half_pos (inv_pos.mpr (by linarith))
      have htb : TotallyBounded (R₁ '' Metric.closedBall 0 1) :=
        hcomp.totallyBounded_image_closedBall 1
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb δ hδ
      let A : Set s := {i : s | lam i ≤ R}
      have hmem (i : A) : ∃ c ∈ t, R₁ (b i.1) ∈ Metric.ball c δ := by
        have hbi : b i.1 ∈ Metric.closedBall (0 : DolbeaultL2 E M q) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, b.orthonormal.1 i.1]
        have hcov := ht_cov ⟨b i.1, hbi, rfl⟩
        obtain ⟨c, hc1, hc2⟩ := mem_iUnion₂.mp hcov
        exact ⟨c, hc1, hc2⟩
      choose c hc_mem hc_ball using hmem
      let g : A → t := fun i ↦ ⟨c i, hc_mem i⟩
      have hginj : Function.Injective g := by
        intro i j hij
        by_contra hne
        have hne' : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
        have hci : c i = c j := congrArg Subtype.val hij
        have hdist_lt : dist (R₁ (b i.1)) (R₁ (b j.1)) < 2 * δ := by
          have h1 : dist (R₁ (b i.1)) (c i) < δ := Metric.mem_ball.mp (hc_ball i)
          have h2 : dist (R₁ (b j.1)) (c i) < δ := hci ▸ Metric.mem_ball.mp (hc_ball j)
          calc dist (R₁ (b i.1)) (R₁ (b j.1))
              ≤ dist (R₁ (b i.1)) (c i) + dist (c i) (R₁ (b j.1)) := dist_triangle _ _ _
            _ = dist (R₁ (b i.1)) (c i) + dist (R₁ (b j.1)) (c i) := by rw [dist_comm (c i)]
            _ < δ + δ := add_lt_add h1 h2
            _ = 2 * δ := by ring
        have horth : ⟪R₁ (b i.1), R₁ (b j.1)⟫_ℂ = 0 := by
          rw [hRb i.1, hRb j.1, inner_smul_left, inner_smul_right, b.orthonormal.2 hne']
          simp
        have hsq :
            ‖R₁ (b i.1) - R₁ (b j.1)‖ ^ 2 = ‖R₁ (b i.1)‖ ^ 2 + ‖R₁ (b j.1)‖ ^ 2 := by
          rw [norm_sub_sq (𝕜 := ℂ), horth, RCLike.zero_re]
          ring
        have hnorm_ge (k : A) : 2 * δ ≤ ‖R₁ (b k.1)‖ := by
          rw [hRb k.1, norm_smul, b.orthonormal.1 k.1, mul_one, ← hnu_real k.1,
            Complex.norm_real, Real.norm_of_nonneg (hnu_pos k.1).le]
          have h1 : (1 + R)⁻¹ ≤ (1 + lam k.1)⁻¹ :=
            inv_anti₀ (by linarith [hlam_nonneg k.1])
              (by linarith [show lam k.1 ≤ R from k.2])
          have h2 : (1 + lam k.1)⁻¹ = (nu k.1).re := by
            dsimp only [lam]
            rw [add_sub_cancel, inv_inv]
          dsimp only [δ]; linarith
        have hdist_ge : 2 * δ ≤ dist (R₁ (b i.1)) (R₁ (b j.1)) := by
          rw [dist_eq_norm]
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [hsq]
          have h1 := pow_le_pow_left₀ (by positivity) (hnorm_ge i) 2
          have h2 := pow_le_pow_left₀ (by positivity) (hnorm_ge j) 2
          nlinarith
        linarith
      let _ : Finite t := ht_fin.to_subtype
      have _ : Finite A := Finite.of_injective g hginj
      exact Set.toFinite A
  exact ⟨s, b, eigenform, lam, heigenform, hlam_nonneg, hlap, hres, hfin⟩

/-- Harmonic `(0, q)`-forms form a finite-dimensional complex vector space. -/
theorem finiteDimensional_dolbeaultHarmonicForms
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) : FiniteDimensional ℂ (dolbeaultHarmonicForms E M q) := by
  obtain ⟨s, b, eigenform, lam, hemb, _, hlap, _, hfin⟩ :=
    exists_dolbeault_spectral_basis hJ q
  have hZ_fin : Set.Finite {i : s | lam i = 0} :=
    (hfin 0).subset fun i hi ↦ le_of_eq hi
  let Z : Finset s := hZ_fin.toFinset
  let v : Z → dolbeaultHarmonicForms E M q := fun i ↦
    ⟨eigenform i.1, by
      rw [mem_dolbeaultHarmonicForms, hlap i.1]
      have h0 : lam i.1 = 0 := (hZ_fin.mem_toFinset).mp i.2
      simp [h0]⟩
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ v) := by
    intro α
    refine ⟨fun i ↦ b.repr (embedL2 q α.1) i.1, ?_⟩
    apply Subtype.ext
    apply embedL2_injective q
    apply b.repr.injective
    ext j
    have hcomb : (Fintype.linearCombination ℂ v (fun i ↦ b.repr (embedL2 q α.1) i.1)).1 =
        ∑ i : Z, b.repr (embedL2 q α.1) i.1 • eigenform i.1 := by
      simp [Fintype.linearCombination_apply, v]
    classical
    rw [hcomb, map_sum, map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hemb, HilbertBasis.repr_self, lp.coeFn_single]
    by_cases hj : j ∈ Z
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hk
        have hne : j ≠ k.1 := fun h ↦ hk (Subtype.ext h.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        have hne : j ≠ k.1 := fun h ↦ hj (h ▸ k.2)
        simp [Pi.single_eq_of_ne hne]]
      have hlam_ne : lam j ≠ 0 := fun h0 ↦ hj ((hZ_fin.mem_toFinset).mpr h0)
      have hmul0 : (lam j : ℂ) * b.repr (embedL2 q α.1) j = 0 := by
        rw [HilbertBasis.repr_apply_apply, ← hemb j, embedL2_inner]
        have h1 : (lam j : ℂ) * dolbeaultL2Inner (0 + q) (eigenform j).1 α.1.1 =
            dolbeaultL2Inner (0 + q) (dolbeaultLaplacian q (eigenform j)).1 α.1.1 := by
          rw [hlap j, Submodule.coe_smul, dolbeaultL2Inner_smul_left, Complex.conj_ofReal]
        rw [h1, dolbeaultL2Inner_dolbeaultLaplacian_symm hJ,
          (mem_dolbeaultHarmonicForms α.1).mp α.2]
        simp
      exact (mul_eq_zero.mp hmul0).resolve_left (Complex.ofReal_ne_zero.mpr hlam_ne) |>.symm
  exact Module.Finite.of_surjective (Fintype.linearCombination ℂ v) hsurj

/-- **Smooth Hodge decomposition**: every smooth `(0, q)`-form splits as `α = h + Δ_q γ` with `h`
harmonic and `γ` smooth. -/
theorem exists_hodge_decomposition
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ∃ (h γ : (ofComplexManifold E M).typeForms (F := ℂ) 0 q),
      dolbeaultLaplacian q h = 0 ∧ α = h + dolbeaultLaplacian q γ := by
  classical
  obtain ⟨s, b, eigenform, lam, hemb, hlam_nn, hlap, hres, hfin⟩ :=
    exists_dolbeault_spectral_basis hJ q
  have hZ_fin : Set.Finite {i : s | lam i = 0} :=
    (hfin 0).subset fun i hi ↦ le_of_eq hi
  let Z : Finset s := hZ_fin.toFinset
  let m : s → ℂ := fun i ↦ if lam i = 0 then 0 else ((lam i)⁻¹ : ℝ)
  have hB_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : s, ‖m i‖ ≤ B := by
    have hP_fin : Set.Finite {i : s | 0 < lam i ∧ lam i ≤ 1} :=
      (hfin 1).subset fun i hi ↦ hi.2
    let P : Finset s := hP_fin.toFinset
    refine ⟨1 + ∑ i ∈ P, (lam i)⁻¹,
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hlam_nn i)),
      fun i ↦ ?_⟩
    dsimp only [m]
    split_ifs with h0
    · rw [norm_zero]
      exact add_nonneg zero_le_one
        (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hlam_nn j))
    · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hlam_nn i))]
      have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm h0)
      by_cases hle : lam i ≤ 1
      · have hiP : i ∈ P := (hP_fin.mem_toFinset).mpr ⟨hpos, hle⟩
        have h1 : (lam i)⁻¹ ≤ ∑ j ∈ P, (lam j)⁻¹ :=
          Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hlam_nn j)) hiP
        linarith
      · push Not at hle
        have h1 : (lam i)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hle.le
        have hsum : 0 ≤ ∑ j ∈ P, (lam j)⁻¹ :=
          Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hlam_nn j)
        linarith
  obtain ⟨B, hB_nonneg, hm_le⟩ := hB_ex
  let G : DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q := diagOp b m hB_nonneg hm_le
  let R₁ := dolbeaultResolvent hJ q 1 one_pos
  have hR₁_repr (u : DolbeaultL2 E M q) (i : s) :
      b.repr (R₁ u) i = (((1 + lam i)⁻¹ : ℝ) : ℂ) * b.repr u i := by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    have hsymm := dolbeaultResolvent_isSymmetric hJ q 1 one_pos (b i) u
    simp only [ContinuousLinearMap.coe_coe] at hsymm
    rw [← hsymm, hres 1 one_pos i, one_mul, inner_smul_left, Complex.conj_ofReal]
  have hcomm_one (u : DolbeaultL2 E M q) : R₁ (G u) = G (R₁ u) := by
    apply b.repr.injective
    ext i
    rw [hR₁_repr, diagOp_repr, diagOp_repr, hR₁_repr]
    ring
  have hcomm_pow : ∀ (k : ℕ) (u : DolbeaultL2 E M q), (R₁ ^ k) (G u) = G ((R₁ ^ k) u) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ih, hcomm_one]
  obtain ⟨γ, hγ⟩ : ∃ γ : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      embedL2 q γ = G (embedL2 q α) := by
    refine exists_smooth_of_forall_range_resolventPow hJ one_pos le_rfl fun k ↦ ?_
    refine ⟨G (embedL2 q ((oneAddSmulLaplacian q 1 ^ k) α)), ?_⟩
    rw [hcomm_pow, dolbeaultResolvent_pow_oneAddSmulLaplacian_pow hJ q 1 one_pos k α]
  let h : (ofComplexManifold E M).typeForms (F := ℂ) 0 q :=
    ∑ i ∈ Z, b.repr (embedL2 q α) i • eigenform i
  have hh : dolbeaultLaplacian q h = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, hlap i, (hZ_fin.mem_toFinset).mp hi]
    simp
  refine ⟨h, γ, hh, ?_⟩
  apply embedL2_injective q
  apply b.repr.injective
  ext j
  rw [map_add, map_add, lp.coeFn_add, Pi.add_apply]
  have hrepr_h : b.repr (embedL2 q h) j =
      if lam j = 0 then b.repr (embedL2 q α) j else 0 := by
    dsimp only [h]
    rw [map_sum, map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hemb, HilbertBasis.repr_self, lp.coeFn_single]
    by_cases hj : lam j = 0
    · have hjZ : j ∈ Z := (hZ_fin.mem_toFinset).mpr hj
      simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne.symm]
      · intro hnot; exact (hnot hjZ).elim
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : j ≠ k := fun heq ↦ hj (heq ▸ (hZ_fin.mem_toFinset).mp hk)
      simp [Pi.single_eq_of_ne hne]
  have hrepr_lap : b.repr (embedL2 q (dolbeaultLaplacian q γ)) j =
      (lam j : ℂ) * m j * b.repr (embedL2 q α) j := by
    rw [HilbertBasis.repr_apply_apply, ← hemb j, embedL2_inner,
      ← dolbeaultL2Inner_dolbeaultLaplacian_symm hJ, hlap j, Submodule.coe_smul,
      dolbeaultL2Inner_smul_left, Complex.conj_ofReal, ← embedL2_inner, hemb j,
      ← HilbertBasis.repr_apply_apply, hγ, diagOp_repr, mul_assoc]
  rw [hrepr_h, hrepr_lap]
  dsimp only [m]
  by_cases hj : lam j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte, zero_add]
    have hne : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
    rw [Complex.ofReal_inv, mul_inv_cancel₀ hne, one_mul]

private theorem dolbeaultHarmonic_mem_closedForms
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α : dolbeaultHarmonicForms E M q) :
    α.1 ∈ Dolbeault.closedForms E M ℂ 0 q := by
  have hdb : (ofComplexManifold E M).delBarType 0 q α.1 = 0 := by
    cases q with
    | zero =>
      exact (dolbeaultLaplacian_zero_eq_zero_iff hJ α.1).mp
        ((mem_dolbeaultHarmonicForms α.1).mp α.2)
    | succ q' =>
      exact ((dolbeaultLaplacian_succ_eq_zero_iff hJ α.1).mp
        ((mem_dolbeaultHarmonicForms α.1).mp α.2)).1
  rw [Dolbeault.mem_closedForms, ← SmoothAlmostComplexStructure.coe_delBarType, hdb]
  rfl

private def harmonicToCohomology
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) : dolbeaultHarmonicForms E M q →ₗ[ℂ] dolbeaultCohomology E M ℂ 0 q where
  toFun α := dolbeaultCohomology.mk 0 q ⟨α.1, dolbeaultHarmonic_mem_closedForms hJ α⟩
  map_add' _ _ := by rw [← map_add]; rfl
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; rfl

private theorem harmonicToCohomology_bijective
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) : Function.Bijective (harmonicToCohomology hJ q) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro α hα
    have hex : α.1 ∈ Dolbeault.exactForms E M ℂ 0 q :=
      (dolbeaultCohomology.mk_eq_zero_iff 0 q _).mp hα
    apply Subtype.ext
    cases q with
    | zero =>
      rw [Dolbeault.exactForms_zero, Submodule.mem_bot] at hex
      exact hex
    | succ q' =>
      obtain ⟨ψ, hψ⟩ := (Dolbeault.mem_exactForms_succ 0 q' α.1).mp hex
      have hψ' : (ofComplexManifold E M).delBarType 0 q' ψ = α.1 :=
        Subtype.ext (by rw [SmoothAlmostComplexStructure.coe_delBarType]; exact hψ)
      have hadj0 : delBarAdj q' α.1 = 0 :=
        ((dolbeaultLaplacian_succ_eq_zero_iff hJ α.1).mp
          ((mem_dolbeaultHarmonicForms α.1).mp α.2)).2
      have hsq0 : dolbeaultL2NormSq (0 + (q' + 1)) α.1.1 = 0 := by
        have h1 : (dolbeaultL2NormSq (0 + (q' + 1)) α.1.1 : ℂ) = 0 := by
          rw [← dolbeaultL2Inner_self_eq_ofReal, ← hψ',
            dolbeaultL2Inner_eq_delBarAdj_left hJ, hψ', hadj0]
          simp
        exact Complex.ofReal_eq_zero.mp h1
      exact Subtype.ext (dolbeaultL2NormSq_eq_zero.mp hsq0)
  · intro c
    obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective (E := E) (M := M) (F := ℂ) 0 q c
    have hφ_db : (ofComplexManifold E M).delBarType 0 q φ.1 = 0 :=
      Subtype.ext (by
        rw [SmoothAlmostComplexStructure.coe_delBarType]
        exact (Dolbeault.mem_closedForms 0 q φ.1).mp φ.2)
    obtain ⟨h, γ, hh, hsplit⟩ := exists_hodge_decomposition hJ q φ.1
    have hdb_h : (ofComplexManifold E M).delBarType 0 q h = 0 := by
      cases q with
      | zero => exact (dolbeaultLaplacian_zero_eq_zero_iff hJ h).mp hh
      | succ q' => exact ((dolbeaultLaplacian_succ_eq_zero_iff hJ h).mp hh).1
    have hdb_adj0 : delBarAdj q ((ofComplexManifold E M).delBarType 0 q γ) = 0 := by
      have h1 : (ofComplexManifold E M).delBarType 0 q
          (delBarAdj q ((ofComplexManifold E M).delBarType 0 q γ)) = 0 := by
        have hlap_db : (ofComplexManifold E M).delBarType 0 q (dolbeaultLaplacian q γ) = 0 := by
          have h2 := congrArg ((ofComplexManifold E M).delBarType 0 q) hsplit
          rw [map_add, hφ_db, hdb_h] at h2
          exact (zero_add _).symm.trans h2.symm
        cases q with
        | zero => simpa [dolbeaultLaplacian_zero] using hlap_db
        | succ q' =>
          rw [dolbeaultLaplacian_succ, map_add, delBarType_delBarType_eq_zero] at hlap_db
          exact (add_zero _).symm.trans hlap_db
      have hsq0 : dolbeaultL2NormSq (0 + q)
          (delBarAdj q ((ofComplexManifold E M).delBarType 0 q γ)).1 = 0 := by
        have h2 : (dolbeaultL2NormSq (0 + q)
            (delBarAdj q ((ofComplexManifold E M).delBarType 0 q γ)).1 : ℂ) = 0 := by
          rw [← dolbeaultL2Inner_self_eq_ofReal,
            ← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ, h1]
          simp
        exact Complex.ofReal_eq_zero.mp h2
      exact Subtype.ext (dolbeaultL2NormSq_eq_zero.mp hsq0)
    refine ⟨⟨h, hh⟩, ?_⟩
    change dolbeaultCohomology.mk 0 q ⟨h, dolbeaultHarmonic_mem_closedForms hJ ⟨h, hh⟩⟩ =
      dolbeaultCohomology.mk 0 q φ
    rw [dolbeaultCohomology.mk_eq_iff]
    cases q with
    | zero =>
      rw [Dolbeault.exactForms_zero, Submodule.mem_bot]
      have hEq : h = φ.1 := by
        rw [hsplit, dolbeaultLaplacian_zero, hdb_adj0]
        exact (add_zero h).symm
      exact sub_eq_zero.mpr hEq
    | succ q' =>
      rw [Dolbeault.mem_exactForms_succ]
      refine ⟨-(delBarAdj q' γ), ?_⟩
      have hEq : h - φ.1 = -(ofComplexManifold E M).delBarType 0 q' (delBarAdj q' γ) := by
        rw [hsplit, dolbeaultLaplacian_succ, hdb_adj0]
        abel
      have hEq' : (ofComplexManifold E M).delBarType 0 q' (-(delBarAdj q' γ)) = h - φ.1 := by
        rw [map_neg, ← hEq]
      rw [← SmoothAlmostComplexStructure.coe_delBarType]
      exact congrArg Subtype.val hEq'

/-- **Hodge isomorphism**: harmonic `(0, q)`-forms are canonically isomorphic to Dolbeault
cohomology `H^{0, q}(M; ℂ)`. -/
def harmonicEquivDolbeaultCohomology
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) : dolbeaultHarmonicForms E M q ≃ₗ[ℂ] dolbeaultCohomology E M ℂ 0 q :=
  LinearEquiv.ofBijective (harmonicToCohomology hJ q) (harmonicToCohomology_bijective hJ q)

theorem harmonicEquivDolbeaultCohomology_apply
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (α : dolbeaultHarmonicForms E M q)
    (hclosed : α.1 ∈ Dolbeault.closedForms E M ℂ 0 q) :
    harmonicEquivDolbeaultCohomology hJ q α = dolbeaultCohomology.mk 0 q ⟨α.1, hclosed⟩ := by
  rfl

/-- **Finite-dimensionality of Dolbeault cohomology `H^{0, q}(M; ℂ)`** on a compact complex
manifold carrying a compatible Hermitian metric. -/
theorem finiteDimensional_dolbeaultCohomology_zero
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) : FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q) :=
  let _ : FiniteDimensional ℂ (dolbeaultHarmonicForms E M q) :=
    finiteDimensional_dolbeaultHarmonicForms hJ q
  Module.Finite.equiv (harmonicEquivDolbeaultCohomology hJ q)

end SpectralHodge

end TauCeti
