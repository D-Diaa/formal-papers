module

public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarBSymbol
public import PaperLib.Analysis.MicrolocalRadialPropagation.IndicialCalculus

import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Chart Multipliers, Global Agmon Estimates, and Indicial Continuity on $\partial X$

Establishes the analytic foundation for boundary indicial ellipticity on a compact smooth
$(n + 1)$-manifold with boundary $(X, \rho)$ equipped with a collar `c : RhoCollar ρ` and a
`BChartAtlas c`:

1. **Chart multiplication and uniform-in-$\zeta$ Agmon bounds** (`chartMulSchwartz`,
   `chartMulCLM`, `exists_paramSobolevNormSq_chartMulSchwartz_le`): bounded chartwise
   multipliers on `ClosedSobolevSpace` and uniform-in-$\zeta$ parameter-Sobolev bounds for
   compactly supported local diffeomorphism pullbacks and chart localizations.
2. **Global Agmon estimate, large-$|\zeta|$ absorption, continuity, and compact a priori bound**
   (`exists_global_agmon_bdry_estimate`, `exists_large_zeta_param_bound`,
   `continuous_closedDiffOpExtend_mellinNormalOp`, `exists_closedDiffOpExtend_compact_estimate`).

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: uniform Agmon parameter
  estimates and indicial family continuity on $\partial X$.
-/

public section

noncomputable section

open MeasureTheory Real Filter Set Topology Bundle
open scoped ContDiff SchwartzMap InnerProductSpace LineDeriv FourierTransform Manifold
  BesselPotentialSpace

namespace Microlocal

universe u

/-! ### Section 1: Parameter-Sobolev Pullback Bounds and Chart Multipliers -/

section ChartMul

variable {n : ℕ}

/-- Auxiliary nonzero 1D Schwartz bump function used for Agmon product waves. -/
private def agmonUnitBump : 𝓢(ℝ, ℂ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private lemma agmonUnitBump_ne_zero : agmonUnitBump ≠ 0 := by
  intro h0
  have hval : agmonUnitBump 0 = 1 := by
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    change ((b 0 : ℝ) : ℂ) = 1
    rw [h1, Complex.ofReal_one]
  rw [h0] at hval
  norm_num at hval

/-- Uniform-in-$\zeta$ parameter-Sobolev bound for a compactly supported local diffeomorphism
pullback $w \mapsto \eta \cdot (w \circ \Phi)$ via `CylDiffeo.exists_norm_cylPullback_le` and
`AgmonFourier.exists_agmon_norm_bounds`. -/
lemma exists_paramSobolevNormSq_pullback_le (s : ℝ)
    {U V : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
      paramSobolevNormSq s ζ (pullbackSchwartz hU hΦ η hη hηU w) ≤
        C * paramSobolevNormSq s ζ w := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hag⟩ :=
    exists_agmon_norm_bounds (n := n) s agmonUnitBump_ne_zero
  obtain ⟨M, hM0, hcyl⟩ := exists_norm_cylPullback_le s hU hV hΦ hΨ hΦ_maps hΨ_maps
    hΨΦ hΦΨ η hη hηU
  refine ⟨M ^ 2 * c₂ / c₁, by positivity, fun ζ w ↦ ?_⟩
  have hcomm : cylPullbackSchwartz hU hΦ η hη hηU (prodWave ζ agmonUnitBump w) =
      prodWave ζ agmonUnitBump (pullbackSchwartz hU hΦ η hη hηU w) := by
    ext p
    rw [cylPullbackSchwartz_apply, prodWave_apply, pullbackSchwartz_apply]
    change Set.indicator U (fun y ↦ η y * (prodWave ζ agmonUnitBump w) (consCoord (p 0) (Φ y)))
        (tailCoord p) = _
    by_cases hp : tailCoord p ∈ U
    · simp only [Set.indicator_of_mem hp, prodWave_apply, consCoord_zero, tailCoord_consCoord]
      ring
    · simp only [Set.indicator_of_notMem hp, mul_zero]
  have h1 := (hag ζ (pullbackSchwartz hU hΦ η hη hηU w)).1
  have h2 := hcyl (prodWave ζ agmonUnitBump w)
  have h3 := (hag ζ w).2
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
        (prodWave ζ agmonUnitBump (pullbackSchwartz hU hΦ η hη hηU w))‖ ^ 2 ≤
      M ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (prodWave ζ agmonUnitBump w)‖ ^ 2 := by
    rw [← hcomm]
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (cylPullbackSchwartz hU hΦ η hη hηU (prodWave ζ agmonUnitBump w))‖ ^ 2
        ≤ (M * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (prodWave ζ agmonUnitBump w)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = M ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (prodWave ζ agmonUnitBump w)‖ ^ 2 := mul_pow _ _ _
  have htot : c₁ * paramSobolevNormSq s ζ (pullbackSchwartz hU hΦ η hη hηU w) ≤
      M ^ 2 * c₂ * paramSobolevNormSq s ζ w := by
    calc c₁ * paramSobolevNormSq s ζ (pullbackSchwartz hU hΦ η hη hηU w)
        ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (prodWave ζ agmonUnitBump (pullbackSchwartz hU hΦ η hη hηU w))‖ ^ 2 := h1
      _ ≤ M ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (prodWave ζ agmonUnitBump w)‖ ^ 2 := hsq
      _ ≤ M ^ 2 * (c₂ * paramSobolevNormSq s ζ w) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg M)
      _ = M ^ 2 * c₂ * paramSobolevNormSq s ζ w := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
  linarith

/-- Finite-sum Cauchy–Schwarz inequality for `paramSobolevNormSq`. -/
lemma paramSobolevNormSq_sum_le {ι : Type*} (S : Finset ι) (s ζ : ℝ)
    (u : ι → 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    paramSobolevNormSq s ζ (∑ j ∈ S, u j) ≤
      (S.card : ℝ) * ∑ j ∈ S, paramSobolevNormSq s ζ (u j) := by
  rw [paramSobolevNormSq_def]
  simp_rw [paramSobolevNormSq_def]
  rw [← integral_finsetSum S (fun j _ ↦ integrable_paramSobolevIntegrand s ζ (u j)),
    ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun η ↦ by positivity)
    ((integrable_finsetSum S fun j _ ↦
      integrable_paramSobolevIntegrand s ζ (u j)).const_mul (S.card : ℝ))
    (.of_forall fun η ↦ ?_)
  dsimp only
  have hF : 𝓕 (∑ j ∈ S, u j) η = ∑ j ∈ S, 𝓕 (u j) η := by
    have hmap : 𝓕 (∑ j ∈ S, u j) = ∑ j ∈ S, 𝓕 (u j) :=
      map_sum (SchwartzMap.fourierTransformCLM ℂ) u S
    rw [hmap]
    simp only [sum_apply]
  rw [hF]
  have hcs : ‖∑ j ∈ S, 𝓕 (u j) η‖ ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, ‖𝓕 (u j) η‖ ^ 2 := by
    calc ‖∑ j ∈ S, 𝓕 (u j) η‖ ^ 2
        ≤ (∑ j ∈ S, ‖𝓕 (u j) η‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S _) 2
      _ ≤ (S.card : ℝ) * ∑ j ∈ S, ‖𝓕 (u j) η‖ ^ 2 := by
          have h0 : (0 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, (‖𝓕 (u i) η‖ - ‖𝓕 (u j) η‖) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have h1 : ∀ i : ι, ∑ j ∈ S, (‖𝓕 (u i) η‖ - ‖𝓕 (u j) η‖) ^ 2 =
              (S.card : ℝ) * ‖𝓕 (u i) η‖ ^ 2 -
                2 * ‖𝓕 (u i) η‖ * (∑ j ∈ S, ‖𝓕 (u j) η‖) +
                ∑ j ∈ S, ‖𝓕 (u j) η‖ ^ 2 := fun i ↦ by
            simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
          have h2 : ∑ i ∈ S, ∑ j ∈ S, (‖𝓕 (u i) η‖ - ‖𝓕 (u j) η‖) ^ 2 =
              2 * ((S.card : ℝ) * ∑ i ∈ S, ‖𝓕 (u i) η‖ ^ 2 -
                (∑ i ∈ S, ‖𝓕 (u i) η‖) ^ 2) := by
            simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
          linarith
  have hw : 0 ≤ (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s := by positivity
  calc (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * ‖∑ j ∈ S, 𝓕 (u j) η‖ ^ 2
      ≤ (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * ((S.card : ℝ) * ∑ j ∈ S, ‖𝓕 (u j) η‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hw
    _ = (S.card : ℝ) * ∑ j ∈ S, (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 (u j) η‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- Chart-localized smooth multiplication $g \mapsto \chi \cdot (g \circ e_i^{-1})$ as a
$\mathbb{C}$-linear map from $C^\infty(M; \mathbb{C})$ into $\mathcal{S}(\mathbb{R}^n, \mathbb{C})$.
-/
def chartMulSchwartz (cov : ClosedChartCover n M) (i : Fin cov.count)
    (χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target) :
    C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace n, ℂ) where
  toFun g :=
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
    let f : TauCeti.CoordinateSpace n → ℂ := ei.target.indicator fun z ↦ χ z * g (ei.symm z)
    have hcs : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact hχ fun z hz ↦ ?_
      by_contra hnot
      have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hz
      by_cases hzt : z ∈ ei.target
      · simp [f, Set.indicator_of_mem hzt, h0]
      · exact Set.indicator_of_notMem hzt _
    have hsm : ContDiff ℝ ∞ f := by
      have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
        simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center i)
      have hg : ContDiffOn ℝ ∞ (fun z ↦ g (ei.symm z)) ei.target :=
        contMDiffOn_iff_contDiffOn.mp (g.contMDiff.comp_contMDiffOn hsymm)
      refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
      by_cases hzt : z ∈ ei.target
      · have hev : f =ᶠ[𝓝 z] fun y ↦ χ y * g (ei.symm y) :=
          Filter.eventually_of_mem (ei.open_target.mem_nhds hzt) fun y hy ↦
            Set.indicator_of_mem hy _
        exact (χ.smooth'.contDiffAt.mul (hg.contDiffAt (ei.open_target.mem_nhds hzt)))
          |>.congr_of_eventuallyEq hev
      · have hnot : z ∉ tsupport (χ : TauCeti.CoordinateSpace n → ℂ) := fun hm ↦ hzt (hχ_sub hm)
        have hev : f =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
          by_cases hyt : y ∈ ei.target
          · simp [f, Set.indicator_of_mem hyt, h0]
          · exact Set.indicator_of_notMem hyt _
        exact contDiffAt_const.congr_of_eventuallyEq hev
    hcs.toSchwartzMap hsm
  map_add' g₁ g₂ := by
    ext z
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
    change ei.target.indicator (fun y ↦ χ y * (g₁ + g₂) (ei.symm y)) z =
      ei.target.indicator (fun y ↦ χ y * g₁ (ei.symm y)) z +
        ei.target.indicator (fun y ↦ χ y * g₂ (ei.symm y)) z
    by_cases hzt : z ∈ ei.target
    · simp only [Set.indicator_of_mem hzt, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    · simp only [Set.indicator_of_notMem hzt, add_zero]
  map_smul' c g := by
    ext z
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
    change ei.target.indicator (fun y ↦ χ y * (c • g) (ei.symm y)) z =
      c * ei.target.indicator (fun y ↦ χ y * g (ei.symm y)) z
    by_cases hzt : z ∈ ei.target
    · simp only [Set.indicator_of_mem hzt, ContMDiffMap.complex_smul_apply]
      ring
    · simp only [Set.indicator_of_notMem hzt, mul_zero]

@[simp]
lemma chartMulSchwartz_apply (cov : ClosedChartCover n M) (i : Fin cov.count)
    (χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) (z : TauCeti.CoordinateSpace n) :
    chartMulSchwartz cov i χ hχ hχ_sub g z =
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target.indicator
        (fun y ↦ χ y * g ((chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).symm y)) z := by
  simp only [chartMulSchwartz, LinearMap.coe_mk, AddHom.coe_mk]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ z

lemma chartMulSchwartz_smulLeft (cov : ClosedChartCover n M) (i : Fin cov.count)
    (φ χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace n → ℂ))
    (hφ_sub : tsupport (φ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target)
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target)
    (hχ_one : ∀ z ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ), χ z = 1)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ)
        (chartMulSchwartz cov i χ hχ hχ_sub g) =
      chartMulSchwartz cov i φ hφ hφ_sub g := by
  ext z
  rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, chartMulSchwartz_apply,
    chartMulSchwartz_apply, smul_eq_mul]
  set ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
  by_cases hzt : z ∈ ei.target
  · simp only [Set.indicator_of_mem hzt]
    by_cases hφz : z ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ)
    · rw [hχ_one z hφz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hφz, zero_mul, zero_mul]
  · simp only [Set.indicator_of_notMem hzt, mul_zero]

variable [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : M ↦ TangentSpace (𝓡 n) y)]

/-- Volume-weighted chart localization weight $\varphi_i(z) = \chi_i(e_i^{-1}(z))
\sqrt{J_i(z)}$ as a compactly supported Schwartz function on $\mathbb{R}^n$. -/
def closedLocWeight [CompactSpace M] (cov : ClosedChartCover n M) (i : Fin cov.count) :
    𝓢(TauCeti.CoordinateSpace n, ℂ) :=
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
  let f : TauCeti.CoordinateSpace n → ℂ := ei.target.indicator fun z ↦
    ((cov.cutoff i (ei.symm z) * √(closedChartDensity cov i z) : ℝ) : ℂ)
  have hf_zero : ∀ z ∉ closedChartCompact cov i, f z = 0 := fun z hz ↦ by
    by_cases hzt : z ∈ ei.target
    · have hnot : ei.symm z ∉ tsupport (cov.cutoff i : M → ℝ) := fun hm ↦
        hz ⟨ei.symm z, hm, ei.right_inv hzt⟩
      simp [f, Set.indicator_of_mem hzt, image_eq_zero_of_notMem_tsupport hnot]
    · exact Set.indicator_of_notMem hzt _
  have hcs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedChartCompact cov i) hf_zero
  have hsm : ContDiff ℝ ∞ f := by
    have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
      simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center i)
    have hcut : ContDiffOn ℝ ∞ (fun z ↦ cov.cutoff i (ei.symm z)) ei.target :=
      contMDiffOn_iff_contDiffOn.mp ((cov.cutoff i).contMDiff.comp_contMDiffOn hsymm)
    have hon : ContDiffOn ℝ ∞ f ei.target :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hcut.mul (contDiffOn_sqrt_closedChartDensity cov i))).congr
        fun z hz ↦ Set.indicator_of_mem hz _
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hzt : z ∈ ei.target
    · exact hon.contDiffAt (ei.open_target.mem_nhds hzt)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem
          ((isCompact_closedChartCompact cov i).isClosed.isOpen_compl.mem_nhds fun hm ↦
            hzt (closedChartCompact_subset_target cov i hm))
          fun _ hw ↦ hf_zero _ hw)
  hcs.toSchwartzMap hsm

@[simp]
lemma closedLocWeight_apply [CompactSpace M] (cov : ClosedChartCover n M) (i : Fin cov.count)
    (z : TauCeti.CoordinateSpace n) :
    closedLocWeight cov i z =
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target.indicator
        (fun y ↦ ((cov.cutoff i
            ((chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).symm y) *
          √(closedChartDensity cov i y) : ℝ) : ℂ)) z := by
  dsimp only [closedLocWeight]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ z

lemma tsupport_closedLocWeight_subset [CompactSpace M] (cov : ClosedChartCover n M)
    (i : Fin cov.count) :
    tsupport (closedLocWeight cov i : TauCeti.CoordinateSpace n → ℂ) ⊆
      closedChartCompact cov i := by
  refine closure_minimal (fun z hz ↦ ?_) (isCompact_closedChartCompact cov i).isClosed
  by_contra hnot
  apply hz
  rw [closedLocWeight_apply]
  set ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
  by_cases hzt : z ∈ ei.target
  · have hnm : ei.symm z ∉ tsupport (cov.cutoff i : M → ℝ) := fun hm ↦
      hnot ⟨ei.symm z, hm, ei.right_inv hzt⟩
    rw [Set.indicator_of_mem hzt, image_eq_zero_of_notMem_tsupport hnm, zero_mul,
      Complex.ofReal_zero]
  · exact Set.indicator_of_notMem hzt _

lemma hasCompactSupport_closedLocWeight [CompactSpace M] (cov : ClosedChartCover n M)
    (i : Fin cov.count) :
    HasCompactSupport (closedLocWeight cov i : TauCeti.CoordinateSpace n → ℂ) :=
  (isCompact_closedChartCompact cov i).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_closedLocWeight_subset cov i)

lemma closedLocSchwartz_eq_chartMulSchwartz [CompactSpace M] (cov : ClosedChartCover n M)
    (i : Fin cov.count) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    closedLocSchwartz cov i g =
      chartMulSchwartz cov i (closedLocWeight cov i) (hasCompactSupport_closedLocWeight cov i)
        ((tsupport_closedLocWeight_subset cov i).trans (closedChartCompact_subset_target cov i))
        g := by
  ext z
  rw [closedLocSchwartz_apply, chartMulSchwartz_apply]
  set ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
  by_cases hzt : z ∈ ei.target
  · rw [closedLocFun_apply_of_mem cov i g hzt, Set.indicator_of_mem hzt, closedLocWeight_apply,
      Set.indicator_of_mem hzt]
  · rw [closedLocFun_apply_of_notMem cov i g hzt, Set.indicator_of_notMem hzt]

/-- Boundedness and uniform-in-$\zeta$ parameter-Sobolev estimate for `chartMulSchwartz ∘
closedReconFun`. -/
lemma exists_chartMul_recon_CLM_and_param (cov : ClosedChartCover n M)
    (i j : Fin cov.count) (χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target)
    (r : ℝ) :
    ∃ (T : H^{r}(TauCeti.CoordinateSpace n, ℂ) →L[ℂ] H^{r}(TauCeti.CoordinateSpace n, ℂ))
      (C : ℝ), 0 ≤ C ∧
      (∀ w : 𝓢(TauCeti.CoordinateSpace n, ℂ),
        T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2
            (chartMulSchwartz cov i χ hχ hχ_sub (closedReconFun cov j w))) ∧
      (∀ (ζ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
        paramSobolevNormSq r ζ
            (chartMulSchwartz cov i χ hχ hχ_sub (closedReconFun cov j w)) ≤
          C * paramSobolevNormSq r ζ w) := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
  let ej := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center j)
  let U : Set (TauCeti.CoordinateSpace n) := ei.target ∩ ei.symm ⁻¹' ej.source
  let V : Set (TauCeti.CoordinateSpace n) := ej.target ∩ ej.symm ⁻¹' ei.source
  have hU : IsOpen U := ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ej.open_source
  have hV : IsOpen V := ej.continuousOn_symm.isOpen_inter_preimage ej.open_target ei.open_source
  let Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ej ∘ ei.symm
  let Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ei ∘ ej.symm
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
      simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center i)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej ej.source := by
      simpa [extChartAt] using contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := cov.center j)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun z hz ↦ hz.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ V := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm ej.target := by
      simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center j)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei ei.source := by
      simpa [extChartAt] using contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := cov.center i)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun z hz ↦ hz.2)
  have hΦ_maps : MapsTo Φ U V := fun z hz ↦
    ⟨ej.map_source hz.2, by
      simp only [Set.mem_preimage, Φ, Function.comp_apply, ej.left_inv hz.2]
      exact ei.map_target hz.1⟩
  have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
    ⟨ei.map_source hz.2, by
      simp only [Set.mem_preimage, Ψ, Function.comp_apply, ei.left_inv hz.2]
      exact ej.map_target hz.1⟩
  have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, ej.left_inv hz.2, ei.right_inv hz.1]
  have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, ei.left_inv hz.2, ej.right_inv hz.1]
  let K₀ : Set M :=
    (ei.symm '' tsupport (χ : TauCeti.CoordinateSpace n → ℂ)) ∩ tsupport (cov.cutoff j : M → ℝ)
  have hK₀_comp : IsCompact K₀ :=
    (hχ.image_of_continuousOn (ei.continuousOn_symm.mono hχ_sub)).inter_right (isClosed_tsupport _)
  have hK₀_sub : K₀ ⊆ ei.source := by
    rintro _ ⟨⟨z, hz, rfl⟩, _⟩
    exact ei.map_target (hχ_sub hz)
  let K : Set (TauCeti.CoordinateSpace n) := ei '' K₀
  have hK_comp : IsCompact K := hK₀_comp.image_of_continuousOn (ei.continuousOn.mono hK₀_sub)
  have hK_U : K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨ei.map_source (hK₀_sub hy), ?_⟩
    simp only [Set.mem_preimage, ei.left_inv (hK₀_sub hy)]
    exact cov.tsupport_cutoff_subset j hy.2
  let ηFun : TauCeti.CoordinateSpace n → ℂ := U.indicator fun z ↦
    χ z * ((cov.cutoff j (ei.symm z) * (√(closedChartDensity cov j (Φ z)))⁻¹ : ℝ) : ℂ)
  have hη_zero : ∀ z ∉ K, ηFun z = 0 := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · by_cases hχz : z ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ)
      · have hnj : ei.symm z ∉ tsupport (cov.cutoff j : M → ℝ) := fun hm ↦
          hz ⟨ei.symm z, ⟨⟨z, hχz, rfl⟩, hm⟩, ei.right_inv hzU.1⟩
        simp [ηFun, Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hnj]
      · simp [ηFun, Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hχz]
    · exact Set.indicator_of_notMem hzU _
  have hη_cs : HasCompactSupport ηFun := HasCompactSupport.intro hK_comp hη_zero
  have hη_tsub : tsupport ηFun ⊆ U :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hη_zero _ hm)) hK_comp.isClosed).trans
      hK_U
  have hη_cd : ContDiff ℝ ∞ ηFun := by
    have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm U := by
      have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
        simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center i)
      exact h1.mono inter_subset_left
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hc : ContDiffOn ℝ ∞ (fun z ↦ cov.cutoff j (ei.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((cov.cutoff j).contMDiff.comp_contMDiffOn hsymm)
      have hd : ContDiffOn ℝ ∞ (fun z ↦ (√(closedChartDensity cov j (Φ z)))⁻¹) U :=
        ((contDiffOn_inv_sqrt_closedChartDensity cov j).mono inter_subset_left).comp hΦ hΦ_maps
      exact (χ.smooth'.contDiffOn.mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.mul hd))).congr
        fun z hz ↦ Set.indicator_of_mem hz _
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hon.contDiffAt (hU.mem_nhds hz)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hK_U hm))
          fun _ hw ↦ hη_zero _ hw)
  let η : 𝓢(TauCeti.CoordinateSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hη_cs' : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ) := hη_cs
  have hη_U' : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U := hη_tsub
  have hpb_eq : ∀ w : 𝓢(TauCeti.CoordinateSpace n, ℂ),
      pullbackSchwartz hU hΦ η hη_cs' hη_U' w =
        chartMulSchwartz cov i χ hχ hχ_sub (closedReconFun cov j w) := fun w ↦ by
    ext z
    rw [pullbackSchwartz_apply, chartMulSchwartz_apply]
    change U.indicator (fun y ↦ η y * w (Φ y)) z =
      ei.target.indicator (fun y ↦ χ y * closedReconFun cov j w (ei.symm y)) z
    by_cases hzU : z ∈ U
    · have hzt : z ∈ ei.target := hzU.1
      have hzs : ei.symm z ∈ ej.source := hzU.2
      simp only [Set.indicator_of_mem hzU, Set.indicator_of_mem hzt]
      change ηFun z * w (Φ z) = χ z * closedReconFunVal cov j w (ei.symm z)
      rw [closedReconFunVal_apply_of_mem cov j w hzs]
      simp only [ηFun, Set.indicator_of_mem hzU, Φ, Function.comp_apply]
      push_cast
      ring
    · simp only [Set.indicator_of_notMem hzU]
      by_cases hzt : z ∈ ei.target
      · have hns : ei.symm z ∉ ej.source := fun hs ↦ hzU ⟨hzt, hs⟩
        simp only [Set.indicator_of_mem hzt]
        change 0 = χ z * closedReconFunVal cov j w (ei.symm z)
        rw [closedReconFunVal_apply_of_notMem cov j w hns, mul_zero]
      · simp only [Set.indicator_of_notMem hzt]
  obtain ⟨C, hC0, hparam⟩ :=
    exists_paramSobolevNormSq_pullback_le r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη_cs' hη_U'
  refine ⟨compLocalDiffeoCLM r hU hΦ η hη_cs' hη_U', C, hC0, fun w ↦ ?_, fun ζ w ↦ ?_⟩
  · rw [compLocalDiffeoCLM_toBessel r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη_cs' hη_U' w,
      hpb_eq w]
  · rw [← hpb_eq w]
    exact hparam ζ w

/-- Bounded chart-multiplier extension $H^r(M) \to H^r(\mathbb{R}^n)$ for a compactly supported
cutoff $\chi$ inside chart $i$. -/
def chartMulCLM [CompactSpace M] (cov : ClosedChartCover n M) (i : Fin cov.count)
    (χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target)
    (r : ℝ) :
    ClosedSobolevSpace cov r →L[ℂ] H^{r}(TauCeti.CoordinateSpace n, ℂ) :=
  (∑ j : Fin cov.count,
    (exists_chartMul_recon_CLM_and_param cov i j χ hχ hχ_sub r).choose ∘L
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin cov.count ↦ H^{r}(TauCeti.CoordinateSpace n, ℂ)) j)) ∘L
    (closedSobolevSubmodule cov r).subtypeL

lemma chartMulCLM_embedClosedSmooth [CompactSpace M] (cov : ClosedChartCover n M)
    (i : Fin cov.count) (χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target)
    (r : ℝ) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartMulCLM cov i χ hχ hχ_sub r (embedClosedSmooth cov r g) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (chartMulSchwartz cov i χ hχ hχ_sub g) := by
  have hdecomp : chartMulSchwartz cov i χ hχ hχ_sub g =
      ∑ j : Fin cov.count,
        chartMulSchwartz cov i χ hχ hχ_sub (closedReconFun cov j (closedLocSchwartz cov j g)) := by
    have hrec : g = ∑ j : Fin cov.count, closedReconFun cov j (closedLocSchwartz cov j g) :=
      (closedReconSmooth_closedLocSchwartz cov g).symm
    conv_lhs => rw [hrec]
    exact map_sum (chartMulSchwartz cov i χ hχ hχ_sub) _ _
  rw [hdecomp, map_sum]
  simp only [chartMulCLM, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (exists_chartMul_recon_CLM_and_param cov i j χ hχ hχ_sub r).choose_spec.choose_spec.2.1
    (closedLocSchwartz cov j g)

/-- Uniform-in-$\zeta$ parameter-Sobolev bound for `chartMulSchwartz` in terms of
`closedParamNormSq`. -/
lemma exists_paramSobolevNormSq_chartMulSchwartz_le [CompactSpace M] (cov : ClosedChartCover n M)
    (i : Fin cov.count) (χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target)
    (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯),
      paramSobolevNormSq r ζ (chartMulSchwartz cov i χ hχ hχ_sub g) ≤
        C * closedParamNormSq cov r ζ g := by
  choose T Cj hCj0 _ hparam using fun j : Fin cov.count ↦
    exists_chartMul_recon_CLM_and_param cov i j χ hχ hχ_sub r
  let Cmax : ℝ := ∑ j : Fin cov.count, Cj j
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun j _ ↦ hCj0 j
  have hCj_le : ∀ j : Fin cov.count, Cj j ≤ Cmax := fun j ↦
    Finset.single_le_sum (fun k _ ↦ hCj0 k) (Finset.mem_univ j)
  refine ⟨(cov.count : ℝ) * Cmax, by positivity, fun ζ g ↦ ?_⟩
  have hdecomp : chartMulSchwartz cov i χ hχ hχ_sub g =
      ∑ j : Fin cov.count,
        chartMulSchwartz cov i χ hχ hχ_sub (closedReconFun cov j (closedLocSchwartz cov j g)) := by
    have hrec : g = ∑ j : Fin cov.count, closedReconFun cov j (closedLocSchwartz cov j g) :=
      (closedReconSmooth_closedLocSchwartz cov g).symm
    conv_lhs => rw [hrec]
    exact map_sum (chartMulSchwartz cov i χ hχ hχ_sub) _ _
  rw [hdecomp]
  have hsum := paramSobolevNormSq_sum_le Finset.univ r ζ
    (fun j : Fin cov.count ↦
      chartMulSchwartz cov i χ hχ hχ_sub (closedReconFun cov j (closedLocSchwartz cov j g)))
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hstep : ∑ j : Fin cov.count, paramSobolevNormSq r ζ
        (chartMulSchwartz cov i χ hχ hχ_sub (closedReconFun cov j (closedLocSchwartz cov j g))) ≤
      Cmax * closedParamNormSq cov r ζ g := by
    change _ ≤ Cmax * ∑ j : Fin cov.count, paramSobolevNormSq r ζ (closedLocSchwartz cov j g)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ (hparam j ζ (closedLocSchwartz cov j g)).trans ?_
    exact mul_le_mul_of_nonneg_right (hCj_le j) (paramSobolevNormSq_nonneg r ζ _)
  calc paramSobolevNormSq r ζ
        (∑ j : Fin cov.count,
          chartMulSchwartz cov i χ hχ hχ_sub (closedReconFun cov j (closedLocSchwartz cov j g)))
      ≤ (cov.count : ℝ) * ∑ j : Fin cov.count, paramSobolevNormSq r ζ
          (chartMulSchwartz cov i χ hχ hχ_sub
            (closedReconFun cov j (closedLocSchwartz cov j g))) := hsum
    _ ≤ (cov.count : ℝ) * (Cmax * closedParamNormSq cov r ζ g) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
    _ = (cov.count : ℝ) * Cmax * closedParamNormSq cov r ζ g := by ring

/-- Reconstruction `closedReconCLM` is a left inverse on `ClosedSobolevSpace cov r`. -/
lemma closedReconCLM_self [CompactSpace M] (cov : ClosedChartCover n M) (r : ℝ)
    (u : ClosedSobolevSpace cov r) :
    closedReconCLM cov r u.1 = u := by
  have h : (closedReconCLM cov r).comp (closedSobolevSubmodule cov r).subtypeL =
      ContinuousLinearMap.id ℂ (ClosedSobolevSpace cov r) := by
    refine closedSobolev_clm_ext fun g ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      ContinuousLinearMap.id_apply]
    change closedReconCLM cov r
      (WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (closedLocSchwartz cov i g))
      = embedClosedSmooth cov r g
    rw [closedReconCLM_toBessel, closedReconSmooth_closedLocSchwartz]
  exact congrArg (fun L : ClosedSobolevSpace cov r →L[ℂ] ClosedSobolevSpace cov r ↦ L u) h

end ChartMul


/-! ### Section 2: Global Agmon Estimate, Continuity, and Compact A Priori Bound -/

/-- Helper converting pointwise `∀ᶠ z in 𝓝ˢ K, χ z = 1` into an open neighborhood `W` of `K`
inside an open set `U` on which `χ = 1`. -/
lemma exists_open_between_eq_one {d : ℕ} {K U : Set (TauCeti.CoordinateSpace d)}
    (hU : IsOpen U) (hKU : K ⊆ U) {χ : 𝓢(TauCeti.CoordinateSpace d, ℂ)}
    (hχ_eq : ∀ᶠ z in 𝓝ˢ K, χ z = 1) :
    ∃ W : Set (TauCeti.CoordinateSpace d), IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ∀ z ∈ W, χ z = 1 := by
  obtain ⟨S, hS, hS1⟩ := Filter.eventually_iff_exists_mem.mp hχ_eq
  obtain ⟨W₀, hW₀_open, hKW₀, hW₀S⟩ := mem_nhdsSet_iff_exists.mp hS
  exact ⟨W₀ ∩ U, hW₀_open.inter hU, subset_inter hKW₀ hKU, inter_subset_right,
    fun z hz ↦ hS1 z (hW₀S hz.1)⟩

/-- Helper turning nonvanishing of `(N.sliceOp ζ).principalPoly` on a compact set `K` into a
quantitative lower bound `c₀ * ‖η‖ ^ k ≤ ‖(N.sliceOp ζ).principalPoly z η‖`, handling all
dimensions `n ≥ 0` and all orders `k ≥ 0`. -/
lemma exists_sliceOp_elliptic_const {n k : ℕ} (N : CoordDiffOp (n + 1) k) (ζ : ℝ)
    {K : Set (TauCeti.CoordinateSpace n)} (hK : IsCompact K)
    (hell : ∀ z ∈ K, ∀ ξ : TauCeti.CoordinateSpace (n + 1), ξ ≠ 0 →
      N.principalPoly (consCoord 0 z) ξ ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ K, ∀ η : TauCeti.CoordinateSpace n,
      c₀ * ‖η‖ ^ k ≤ ‖(N.sliceOp ζ).principalPoly z η‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  cases k with
  | zero =>
    have hcont : Continuous (fun z : TauCeti.CoordinateSpace n ↦
        ‖(N.sliceOp ζ).principalPoly z 0‖) :=
      ((N.sliceOp ζ).continuous_principalPoly.comp
        (continuous_id.prodMk continuous_const)).norm
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    have hne : (N.sliceOp ζ).principalPoly z₀ 0 ≠ 0 := by
      have h1 : consCoord (1 : ℝ) (0 : TauCeti.CoordinateSpace n) ≠ 0 := by
        intro h0
        have := congrArg (fun p : TauCeti.CoordinateSpace (n + 1) ↦ p 0) h0
        rw [consCoord_zero] at this
        norm_num at this
      have hconst : (N.sliceOp ζ).principalPoly z₀ 0 =
          N.principalPoly (consCoord 0 z₀) (consCoord 1 0) := by
        rw [CoordDiffOp.sliceOp_principalPoly, CoordDiffOp.principalPoly_def,
          CoordDiffOp.principalPoly_def]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp
      rw [hconst]
      exact hell z₀ hz₀ (consCoord 1 0) h1
    refine ⟨‖(N.sliceOp ζ).principalPoly z₀ 0‖, norm_pos_iff.mpr hne, fun z hz η ↦ ?_⟩
    have hη_eq : (N.sliceOp ζ).principalPoly z η = (N.sliceOp ζ).principalPoly z 0 := by
      rw [CoordDiffOp.principalPoly_def, CoordDiffOp.principalPoly_def]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp
    rw [pow_zero, mul_one, hη_eq]
    exact hmin hz
  | succ k =>
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, one_pos, fun z _ η ↦ ?_⟩
      have hη0 : η = 0 := Subsingleton.elim η 0
      rw [hη0, norm_zero, zero_pow (Nat.succ_ne_zero k), mul_zero]
      exact norm_nonneg _
    · have hS_ne : (Metric.sphere (0 : TauCeti.CoordinateSpace n) 1).Nonempty := by
        refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ (1 : ℝ), ?_⟩
        rw [mem_sphere_zero_iff_norm]
        simp [PiLp.norm_single]
      have hKS_comp : IsCompact (K ×ˢ Metric.sphere (0 : TauCeti.CoordinateSpace n) 1) :=
        hK.prod (isCompact_sphere 0 1)
      have hcont : Continuous (fun p : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace n ↦
          ‖(N.sliceOp ζ).principalPoly p.1 p.2‖) :=
        (N.sliceOp ζ).continuous_principalPoly.norm
      obtain ⟨p₀, hp₀, hmin⟩ :=
        hKS_comp.exists_isMinOn (hKne.prod hS_ne) hcont.continuousOn
      have hη₀_ne : p₀.2 ≠ 0 := by
        intro h0
        have hmem := mem_sphere_zero_iff_norm.mp hp₀.2
        rw [h0, norm_zero] at hmem
        norm_num at hmem
      have hc0_ne : consCoord (0 : ℝ) p₀.2 ≠ 0 := by
        intro h0
        apply hη₀_ne
        have h1 := congrArg tailCoord h0
        rw [tailCoord_consCoord] at h1
        ext j
        rw [h1, tailCoord_apply]
        rfl
      have hne : (N.sliceOp ζ).principalPoly p₀.1 p₀.2 ≠ 0 := by
        rw [CoordDiffOp.sliceOp_principalPoly]
        exact hell p₀.1 hp₀.1 _ hc0_ne
      refine ⟨‖(N.sliceOp ζ).principalPoly p₀.1 p₀.2‖, norm_pos_iff.mpr hne, fun z hz η ↦ ?_⟩
      by_cases hη : η = 0
      · rw [hη, norm_zero, zero_pow (Nat.succ_ne_zero k), mul_zero]
        exact norm_nonneg _
      · have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hη
        let η' : TauCeti.CoordinateSpace n := ‖η‖⁻¹ • η
        have hη'_mem : η' ∈ Metric.sphere (0 : TauCeti.CoordinateSpace n) 1 := by
          rw [mem_sphere_zero_iff_norm]
          simp [η', norm_smul, inv_mul_cancel₀ hpos.ne']
        have hmin' : ‖(N.sliceOp ζ).principalPoly p₀.1 p₀.2‖ ≤
            ‖(N.sliceOp ζ).principalPoly z η'‖ :=
          hmin (show (z, η') ∈ K ×ˢ Metric.sphere (0 : TauCeti.CoordinateSpace n) 1
            from ⟨hz, hη'_mem⟩)
        have hhom : (N.sliceOp ζ).principalPoly z η =
            ((‖η‖ ^ (k + 1) : ℝ) : ℂ) * (N.sliceOp ζ).principalPoly z η' := by
          have heq : η = ‖η‖ • η' := by simp [η', smul_smul, mul_inv_cancel₀ hpos.ne']
          conv_lhs => rw [heq]
          rw [CoordDiffOp.principalPoly_smul, Complex.ofReal_pow]
        rw [hhom, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_left hmin' (by positivity)

section GlobalBoundaryElliptic

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- **Global uniform-in-$\zeta$ Agmon elliptic estimate** on $\partial X$: for any
$\mathrm{b}$-elliptic operator $G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$, fixed
$\ell, r \in \mathbb{R}$, there exists $C \ge 0$ (independent of $\zeta \in \mathbb{R}$ and
$g \in C^\infty(\partial X)$) such that
$$\|g\|_{H^r_\zeta(\partial X)}^2 \le C
  \|\widehat{N}_{2\pi\zeta - i\ell}(G) g\|_{H^{r-k}_\zeta(\partial X)}^2
  + C \|g\|_{H^{r-1}_\zeta(\partial X)}^2.$$ -/
theorem exists_global_agmon_bdry_estimate (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (ℓ r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ) (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯),
      closedParamNormSq atlas.bdryCov r ζ g ≤
        C * closedParamNormSq atlas.bdryCov (r - (k : ℝ)) ζ
            (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g) +
        C * closedParamNormSq atlas.bdryCov (r - 1) ζ g := by
  let cov := atlas.bdryCov
  have hchart : ∀ i : Fin cov.count, ∃ Ci : ℝ, 0 ≤ Ci ∧
      ∀ (ζ : ℝ) (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯),
        paramSobolevNormSq r ζ (closedLocSchwartz cov i g) ≤
          Ci * closedParamNormSq cov (r - (k : ℝ)) ζ
              (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g) +
          Ci * closedParamNormSq cov (r - 1) ζ g := by
    intro i
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
    let φ := closedLocWeight cov i
    have hφ_cs : HasCompactSupport (φ : TauCeti.CoordinateSpace n → ℂ) :=
      hasCompactSupport_closedLocWeight cov i
    have hφ_sub : tsupport (φ : TauCeti.CoordinateSpace n → ℂ) ⊆ ei.target :=
      (tsupport_closedLocWeight_subset cov i).trans (closedChartCompact_subset_target cov i)
    obtain ⟨χ, hχ_cs, hχ_sub, hχ_eq⟩ :=
      exists_complex_schwartz_cutoff_between hφ_cs ei.open_target hφ_sub
    obtain ⟨χ', hχ'_cs, hχ'_sub, hχ'_eq⟩ :=
      exists_complex_schwartz_cutoff_between hχ_cs ei.open_target hχ_sub
    obtain ⟨ψ, hψ_cs, hψ_sub, hψ_eq⟩ :=
      exists_complex_schwartz_cutoff_between hχ'_cs ei.open_target hχ'_sub
    obtain ⟨ψ', hψ'_cs, hψ'_sub, hψ'_eq⟩ :=
      exists_complex_schwartz_cutoff_between hψ_cs ei.open_target hψ_sub
    obtain ⟨W, hW_open, hψ_W, hW_sub, hψ'_one⟩ :=
      exists_open_between_eq_one ei.open_target hψ_sub hψ'_eq
    obtain ⟨_, N, _, _, hN_indep, _, _, hsymN, hmelN, _⟩ :=
      exists_collarCoordDiffOp hρ atlas i ℓ ψ' hψ'_cs hψ'_sub hW_open hW_sub hψ'_one hG
    have hell_N : ∀ z ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ),
        ∀ ξ : TauCeti.CoordinateSpace (n + 1), ξ ≠ 0 →
          N.principalPoly (consCoord 0 z) ξ ≠ 0 := by
      intro z hz ξ hξ
      have hzW : z ∈ W := by
        have h1 : z ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ) :=
          subset_tsupport _ (by
            have h1' : χ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ_eq z hz)
            simp [Function.mem_support, h1'])
        have h2 : z ∈ tsupport (χ' : TauCeti.CoordinateSpace n → ℂ) :=
          subset_tsupport _ (by
            have h2' : χ' z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ'_eq z h1)
            simp [Function.mem_support, h2'])
        have h3 : z ∈ tsupport (ψ : TauCeti.CoordinateSpace n → ℂ) :=
          subset_tsupport _ (by
            have h3' : ψ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ_eq z h2)
            simp [Function.mem_support, h3'])
        exact hψ_W h3
      have htail : tailCoord (consCoord (0 : ℝ) z) ∈ W := by rwa [tailCoord_consCoord]
      rw [hsymN htail hξ, tailCoord_consCoord]
      exact homogExt_ne_zero_of_ne_zero (k : ℝ)
        (collarLift_snd_ne_zero hρ atlas i (q := (0, z)) ⟨⟨le_rfl, c.eps_pos⟩, hW_sub hzW⟩ hξ)
        (hell _)
    obtain ⟨Cag, hCag0, hag⟩ := agmon_local_elliptic_estimate N hN_indep φ χ χ'
      hφ_cs hχ_cs hχ_eq hχ'_eq hell_N r
    obtain ⟨C1, hC10, hbd1⟩ :=
      exists_paramSobolevNormSq_chartMulSchwartz_le cov i χ hχ_cs hχ_sub (r - (k : ℝ))
    obtain ⟨C2, hC20, hbd2⟩ :=
      exists_paramSobolevNormSq_chartMulSchwartz_le cov i χ' hχ'_cs hχ'_sub (r - 1)
    refine ⟨max (Cag * C1) (Cag * C2), by positivity, fun ζ g ↦ ?_⟩
    let wψ : 𝓢(TauCeti.CoordinateSpace n, ℂ) := chartMulSchwartz cov i ψ hψ_cs hψ_sub g
    have hφ_wψ : SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) wψ =
        closedLocSchwartz cov i g := by
      rw [closedLocSchwartz_eq_chartMulSchwartz cov i g]
      refine chartMulSchwartz_smulLeft cov i φ ψ hφ_cs hφ_sub hψ_cs hψ_sub (fun z hz ↦ ?_) g
      have hz1 : z ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ) :=
        subset_tsupport _ (by
          have h1' : χ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ_eq z hz)
          simp [Function.mem_support, h1'])
      have hz2 : z ∈ tsupport (χ' : TauCeti.CoordinateSpace n → ℂ) :=
        subset_tsupport _ (by
          have h2' : χ' z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ'_eq z hz1)
          simp [Function.mem_support, h2'])
      exact mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ_eq z hz2)
    have hχ'_wψ : SchwartzMap.smulLeftCLM ℂ (χ' : TauCeti.CoordinateSpace n → ℂ) wψ =
        chartMulSchwartz cov i χ' hχ'_cs hχ'_sub g :=
      chartMulSchwartz_smulLeft cov i χ' ψ hχ'_cs hχ'_sub hψ_cs hψ_sub
        (fun z hz ↦ mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ_eq z hz)) g
    have hχN_wψ : ((hχ_cs.mul_right (f' := (N.sliceOp ζ).applySchwartz wψ)).toSchwartzMap
          (χ.smooth'.mul ((N.sliceOp ζ).contDiff_applySchwartz wψ))) =
        chartMulSchwartz cov i χ hχ_cs hχ_sub
          (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g) := by
      ext z
      rw [HasCompactSupport.toSchwartzMap_toFun, chartMulSchwartz_apply]
      by_cases hz : z ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ)
      · have hzt : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target := hχ_sub hz
        have hz2 : z ∈ tsupport (χ' : TauCeti.CoordinateSpace n → ℂ) :=
          subset_tsupport _ (by
            have h2' : χ' z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ'_eq z hz)
            simp [Function.mem_support, h2'])
        have hzW : z ∈ W := hψ_W (subset_tsupport _ (by
          have h3' : ψ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ_eq z hz2)
          simp [Function.mem_support, h3']))
        have hev : (wψ : TauCeti.CoordinateSpace n → ℂ) =ᶠ[𝓝 z] fun y ↦ g (ei.symm y) := by
          filter_upwards [mem_nhdsSet_iff_forall.mp hψ_eq z hz2, ei.open_target.mem_nhds hzt]
            with y hy1 hy2
          rw [chartMulSchwartz_apply, Set.indicator_of_mem hy2, hy1, one_mul]
        rw [Pi.mul_apply, Set.indicator_of_mem hzt, hmelN ζ g wψ hzW hev]
      · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [Pi.mul_apply, hχ0, zero_mul]
        symm
        exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by rw [hχ0, zero_mul]
    have hmain := hag ζ wψ
    rw [hφ_wψ, hχ'_wψ, hχN_wψ] at hmain
    have h1 := hbd1 ζ (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g)
    have h2 := hbd2 ζ g
    have hmax1 : Cag * C1 ≤ max (Cag * C1) (Cag * C2) := le_max_left _ _
    have hmax2 : Cag * C2 ≤ max (Cag * C1) (Cag * C2) := le_max_right _ _
    calc paramSobolevNormSq r ζ (closedLocSchwartz cov i g)
        ≤ Cag * paramSobolevNormSq (r - (k : ℝ)) ζ
            (chartMulSchwartz cov i χ hχ_cs hχ_sub
              (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g)) +
          Cag * paramSobolevNormSq (r - 1) ζ (chartMulSchwartz cov i χ' hχ'_cs hχ'_sub g) := hmain
      _ ≤ Cag * (C1 * closedParamNormSq cov (r - (k : ℝ)) ζ
            (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g)) +
          Cag * (C2 * closedParamNormSq cov (r - 1) ζ g) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hCag0) (mul_le_mul_of_nonneg_left h2 hCag0)
      _ = (Cag * C1) * closedParamNormSq cov (r - (k : ℝ)) ζ
            (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g) +
          (Cag * C2) * closedParamNormSq cov (r - 1) ζ g := by ring
      _ ≤ max (Cag * C1) (Cag * C2) * closedParamNormSq cov (r - (k : ℝ)) ζ
            (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g) +
          max (Cag * C1) (Cag * C2) * closedParamNormSq cov (r - 1) ζ g :=
          add_le_add
            (mul_le_mul_of_nonneg_right hmax1 (closedParamNormSq_nonneg cov _ _ _))
            (mul_le_mul_of_nonneg_right hmax2 (closedParamNormSq_nonneg cov _ _ _))
  choose Ci hCi0 hci using hchart
  refine ⟨∑ i : Fin cov.count, Ci i, Finset.sum_nonneg fun i _ ↦ hCi0 i, fun ζ g ↦ ?_⟩
  change ∑ i : Fin cov.count, paramSobolevNormSq r ζ (closedLocSchwartz cov i g) ≤ _
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hci i ζ g

/-- For large $|\zeta|$, the lower-order error in `exists_global_agmon_bdry_estimate` is absorbed
by $(1 + \zeta^2)^{-1}$, giving a pure uniform invertibility bound for $|\zeta| \ge M_0$. -/
lemma exists_large_zeta_param_bound (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (ℓ r : ℝ) :
    ∃ (M₀ C : ℝ), 0 ≤ M₀ ∧ 0 ≤ C ∧ ∀ (ζ : ℝ), M₀ ≤ |ζ| →
      ∀ (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯),
        closedParamNormSq atlas.bdryCov r ζ g ≤
          C * closedParamNormSq atlas.bdryCov (r - (k : ℝ)) ζ
            (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g) := by
  obtain ⟨C₀, hC₀0, hag⟩ := exists_global_agmon_bdry_estimate hρ atlas hG hell ℓ r
  let M₀ : ℝ := √(2 * C₀ + 1)
  refine ⟨M₀, 2 * C₀, Real.sqrt_nonneg _, by linarith, fun ζ hζ g ↦ ?_⟩
  have h1 : closedParamNormSq atlas.bdryCov (r - 1) ζ g ≤
      (1 + ζ ^ 2) ^ (-1 : ℝ) * closedParamNormSq atlas.bdryCov r ζ g := by
    change ∑ i : Fin atlas.bdryCov.count,
        paramSobolevNormSq (r - 1) ζ (closedLocSchwartz atlas.bdryCov i g) ≤
      (1 + ζ ^ 2) ^ (-1 : ℝ) *
        ∑ i : Fin atlas.bdryCov.count,
          paramSobolevNormSq r ζ (closedLocSchwartz atlas.bdryCov i g)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := paramSobolevNormSq_le_of_le (by linarith : r - 1 ≤ r) ζ
      (closedLocSchwartz atlas.bdryCov i g)
    have hexp : r - 1 - r = -1 := by ring
    rwa [hexp] at hle
  have hsq : 2 * C₀ + 1 ≤ ζ ^ 2 := by
    have hM2 : M₀ ^ 2 = 2 * C₀ + 1 := Real.sq_sqrt (by linarith)
    have hle : M₀ ^ 2 ≤ |ζ| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hζ 2
    rw [hM2, sq_abs] at hle
    exact hle
  have hinv : C₀ * (1 + ζ ^ 2) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one]
    have hpos : 0 < 1 + ζ ^ 2 := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos two_pos]
    linarith
  have hmain := hag ζ g
  have herr : C₀ * closedParamNormSq atlas.bdryCov (r - 1) ζ g ≤
      (1 / 2) * closedParamNormSq atlas.bdryCov r ζ g := by
    calc C₀ * closedParamNormSq atlas.bdryCov (r - 1) ζ g
        ≤ C₀ * ((1 + ζ ^ 2) ^ (-1 : ℝ) * closedParamNormSq atlas.bdryCov r ζ g) :=
          mul_le_mul_of_nonneg_left h1 hC₀0
      _ = (C₀ * (1 + ζ ^ 2) ^ (-1 : ℝ)) * closedParamNormSq atlas.bdryCov r ζ g := by ring
      _ ≤ (1 / 2) * closedParamNormSq atlas.bdryCov r ζ g :=
          mul_le_mul_of_nonneg_right hinv (closedParamNormSq_nonneg _ _ _ _)
  linarith

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma mellinNormalOp_bVectorField_eq (hρ : IsSmoothBoundaryDefFun ρ)
    (c : RhoCollar ρ) (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (hV : IsBVectorField ρ V) (σ : ℂ) :
    mellinNormalOp c hρ (bVectorFieldOnVanishing ρ V hV) σ =
      (vecFieldClosed ⟨bdryVectorField c hρ V.re, contMDiff_bdryVectorField c hρ V.re⟩ +
        Complex.I •
          vecFieldClosed ⟨bdryVectorField c hρ V.im, contMDiff_bdryVectorField c hρ V.im⟩) +
        (Complex.I * σ) • mulClosed (restrictToBoundary (complexBCoeff V hV)) := by
  let WRe : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (𝓡 n) : ↥((𝓡∂ (n + 1)).boundary X) → Type)⟯ :=
    ⟨bdryVectorField c hρ V.re, contMDiff_bdryVectorField c hρ V.re⟩
  let WIm : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (𝓡 n) : ↥((𝓡∂ (n + 1)).boundary X) → Type)⟯ :=
    ⟨bdryVectorField c hρ V.im, contMDiff_bdryVectorField c hρ V.im⟩
  let L0 := vecFieldClosed WRe + Complex.I • vecFieldClosed WIm
  ext h z
  rw [mellinNormalOp_bVectorFieldOnVanishing c hρ V hV σ h]
  have hV_z : restrictBVectorField c hρ V h z = L0 h z := by
    let f := collarExtendBoundary c h
    have hfg : restrictToBoundary f = h := restrictToBoundary_collarExtendBoundary c hρ h
    have hre : restrictToBoundaryReal f.re = h.re := by
      ext w; simpa using congrArg Complex.re (congrArg (fun q ↦ q w) hfg)
    have him : restrictToBoundaryReal f.im = h.im := by
      ext w; simpa using congrArg Complex.im (congrArg (fun q ↦ q w) hfg)
    have h1 : restrictBVectorField c hρ V h z = restrictToBoundary (V f) z := by
      have := restrictBVectorField_restrictToBoundary c hρ V hV f
      rw [hfg] at this
      exact congrArg (fun q ↦ q z) this
    rw [h1, restrictToBoundary_apply]
    have hdec : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im :=
      by apply Derivation.ext_re_im <;> simp
    have hV_z' := congrArg
      (fun D : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
          C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ D f z.1) hdec
    rw [hV_z']
    have hrr := congrArg (fun q ↦ q z)
      (restrictRealBVectorField_restrictToBoundaryReal c hρ V.re
        (isRealBVectorField_re hV) f.re)
    have hri := congrArg (fun q ↦ q z)
      (restrictRealBVectorField_restrictToBoundaryReal c hρ V.re
        (isRealBVectorField_re hV) f.im)
    have hir := congrArg (fun q ↦ q z)
      (restrictRealBVectorField_restrictToBoundaryReal c hρ V.im
        (isRealBVectorField_im hV) f.re)
    have hii := congrArg (fun q ↦ q z)
      (restrictRealBVectorField_restrictToBoundaryReal c hρ V.im
        (isRealBVectorField_im hV) f.im)
    simp only [restrictRealBVectorField_apply, restrictToBoundaryReal_apply, hre, him]
      at hrr hri hir hii
    have hWRe_z : WRe z = bdryVectorField c hρ V.re z := rfl
    have hWIm_z : WIm z = bdryVectorField c hρ V.im z := rfl
    simp only [L0, LinearMap.add_apply, LinearMap.smul_apply, ContMDiffMap.coe_add,
      ContMDiffMap.complex_smul_apply, Pi.add_apply]
    change ((Derivation.complexify V.re + Complex.I • Derivation.complexify V.im) f) z.1 =
      (Derivation.complexify (TauCeti.vectorFieldDerivation WRe) h) z +
        Complex.I * (Derivation.complexify (TauCeti.vectorFieldDerivation WIm) h) z
    simp only [add_apply, smul_apply, ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply,
      Pi.add_apply, Derivation.complexify_apply, ContMDiffMap.ofReal_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply,
      hWRe_z, hWIm_z, ← hrr, ← hri, ← hir, ← hii]
  simp only [L0, LinearMap.add_apply, LinearMap.smul_apply, ContMDiffMap.coe_add,
    ContMDiffMap.complex_smul_apply, Pi.add_apply, hV_z, mulClosed_apply]
  rfl

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma continuous_mellinNormalOp_vf_comp (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (cov : ClosedChartCover n ↥((𝓡∂ (n + 1)).boundary X))
    {k : ℕ}
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V)
    {R : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hR : R ∈ bDiffOpSubmodule ρ k)
    (hVR : (bVectorFieldOnVanishing ρ V hV).comp R ∈ bDiffOpSubmodule ρ (k + 1))
    (r : ℝ)
    (hcontR : Continuous (fun σ : ℂ ↦
      closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hR σ) r)) :
    Continuous (fun σ : ℂ ↦
      closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hVR σ) r) := by
  let WRe : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (𝓡 n) : ↥((𝓡∂ (n + 1)).boundary X) → Type)⟯ :=
    ⟨bdryVectorField c hρ V.re, contMDiff_bdryVectorField c hρ V.re⟩
  let WIm : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (𝓡 n) : ↥((𝓡∂ (n + 1)).boundary X) → Type)⟯ :=
    ⟨bdryVectorField c hρ V.im, contMDiff_bdryVectorField c hρ V.im⟩
  let L0 : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ :=
    vecFieldClosed WRe + Complex.I • vecFieldClosed WIm
  have hL0 : L0 ∈ closedDiffOpSubmodule n ↥((𝓡∂ (n + 1)).boundary X) 1 :=
    Submodule.add_mem _ (vecFieldClosed_mem_closedDiffOpSubmodule WRe)
      (Submodule.smul_mem _ Complex.I (vecFieldClosed_mem_closedDiffOpSubmodule WIm))
  let L1 : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ :=
    mulClosed (restrictToBoundary (complexBCoeff V hV))
  have hL1 : L1 ∈ closedDiffOpSubmodule n ↥((𝓡∂ (n + 1)).boundary X) 1 :=
    closedDiffOpSubmodule_mono (Nat.zero_le 1) (mulClosed_mem_closedDiffOpSubmodule _)
  have hord : r - (k : ℝ) - ((1 : ℕ) : ℝ) = r - ((k + 1 : ℕ) : ℝ) := by
    push_cast; ring
  let T0 : ClosedSobolevSpace cov (r - (k : ℝ)) →L[ℂ]
      ClosedSobolevSpace cov (r - ((k + 1 : ℕ) : ℝ)) :=
    (closedSobolevCast cov hord).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (closedDiffOpExtend cov hL0 (r - (k : ℝ)))
  let T1 : ClosedSobolevSpace cov (r - (k : ℝ)) →L[ℂ]
      ClosedSobolevSpace cov (r - ((k + 1 : ℕ) : ℝ)) :=
    (closedSobolevCast cov hord).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (closedDiffOpExtend cov hL1 (r - (k : ℝ)))
  have hcomp_eq : (fun σ : ℂ ↦
      closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hVR σ) r) =
      fun σ ↦ (T0 + (Complex.I * σ) • T1).comp
        (closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hR σ) r) := by
    funext σ
    refine closedSobolev_clm_ext fun g ↦ ?_
    rw [ContinuousLinearMap.comp_apply,
      closedDiffOpExtend_embedClosedSmooth cov
        (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hVR σ) r g,
      closedDiffOpExtend_embedClosedSmooth cov
        (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hR σ) r g,
      add_apply, smul_apply]
    simp only [T0, T1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, closedDiffOpExtend_embedClosedSmooth,
      closedSobolevCast_embedClosedSmooth]
    rw [← (embedClosedSmooth cov (r - ((k + 1 : ℕ) : ℝ))).map_smul,
      ← (embedClosedSmooth cov (r - ((k + 1 : ℕ) : ℝ))).map_add]
    congr 1
    rw [mellinNormalOp_comp_of_mem c hρ
        (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR,
      LinearMap.comp_apply, mellinNormalOp_bVectorField_eq hρ c V hV σ]
    rfl
  rw [hcomp_eq]
  have hleft : Continuous (fun σ : ℂ ↦ T0 + (Complex.I * σ) • T1) :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have hcompL : Continuous (fun p :
      (ClosedSobolevSpace cov (r - (k : ℝ)) →L[ℂ]
          ClosedSobolevSpace cov (r - ((k + 1 : ℕ) : ℝ))) ×
      (ClosedSobolevSpace cov r →L[ℂ] ClosedSobolevSpace cov (r - (k : ℝ))) ↦
      p.1.comp p.2) :=
    (ContinuousLinearMap.compL ℂ (ClosedSobolevSpace cov r)
      (ClosedSobolevSpace cov (r - (k : ℝ)))
      (ClosedSobolevSpace cov (r - ((k + 1 : ℕ) : ℝ)))).isBoundedBilinearMap.continuous
  exact hcompL.comp (hleft.prodMk hcontR)

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The indicial family $\sigma \mapsto \widehat{N}_\sigma(G)$ extends to a norm-continuous
family of bounded operators $H^r(\partial X) \to H^{r-k}(\partial X)$ in $\sigma \in \mathbb{C}$.
-/
lemma continuous_closedDiffOpExtend_mellinNormalOp (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (cov : ClosedChartCover n ↥((𝓡∂ (n + 1)).boundary X)) :
    ∀ {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
      (hG : G ∈ bDiffOpSubmodule ρ k) (r : ℝ),
      Continuous (fun σ : ℂ ↦
        closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r) := by
  intro k
  induction k with
  | zero =>
    intro G hG r
    rcases bDiffOpSubmodule_zero_iff.mp hG with ⟨f, rfl⟩
    let T0 : ClosedSobolevSpace cov r →L[ℂ] ClosedSobolevSpace cov (r - ((0 : ℕ) : ℝ)) :=
      closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG 0) r
    have hconst : (fun σ : ℂ ↦
        closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r) =
        fun _ ↦ T0 := by
      funext σ
      refine closedSobolev_clm_ext fun g ↦ ?_
      rw [closedDiffOpExtend_embedClosedSmooth cov _ r g,
        closedDiffOpExtend_embedClosedSmooth cov _ r g]
      congr 1
      ext y
      rw [mellinNormalOp_mulOnVanishing c hρ f σ g y, mellinNormalOp_mulOnVanishing c hρ f 0 g y]
    rw [hconst]
    exact continuous_const
  | succ k ih =>
    intro G hG r
    refine bDiffOpSubmodule_succ_induction
      (p := fun A ↦ ∀ hA : A ∈ bDiffOpSubmodule ρ (k + 1),
        Continuous (fun σ : ℂ ↦
          closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hA σ) r))
      (fun P hP hP' ↦ ?_)
      (fun V hV R hR hVR ↦
        continuous_mellinNormalOp_vf_comp hρ cov V hV hR hVR r (ih hR r))
      (fun h0 ↦ ?_)
      (fun P Q hP hQ pP pQ hPQ ↦ ?_)
      (fun a P hP pP haP ↦ ?_)
      hG hG
    · have hcast : (fun σ : ℂ ↦
          closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hP' σ) r) =
          fun σ ↦ (closedSobolevIncl cov (by push_cast; linarith : r - ((k + 1 : ℕ) : ℝ) ≤
              r - (k : ℝ))).comp
            (closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hP σ) r) := by
        funext σ
        refine closedSobolev_clm_ext fun g ↦ ?_
        rw [ContinuousLinearMap.comp_apply,
          closedDiffOpExtend_embedClosedSmooth cov _ r g,
          closedDiffOpExtend_embedClosedSmooth cov _ r g, closedSobolevIncl_embedClosedSmooth]
      rw [hcast]
      exact ((ContinuousLinearMap.compL ℂ (ClosedSobolevSpace cov r)
        (ClosedSobolevSpace cov (r - (k : ℝ)))
        (ClosedSobolevSpace cov (r - ((k + 1 : ℕ) : ℝ)))
        (closedSobolevIncl cov (by push_cast; linarith))).continuous).comp (ih hP r)
    · have hzero : (fun σ : ℂ ↦
          closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ h0 σ) r) =
          fun _ ↦ 0 := by
        funext σ
        refine closedSobolev_clm_ext fun g ↦ ?_
        rw [closedDiffOpExtend_embedClosedSmooth cov _ r g, zero_apply,
          mellinNormalOp_zero, LinearMap.zero_apply, map_zero]
      rw [hzero]
      exact continuous_const
    · have hadd : (fun σ : ℂ ↦
          closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hPQ σ) r) =
          fun σ ↦
            closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hP σ) r +
            closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hQ σ) r := by
        funext σ
        refine closedSobolev_clm_ext fun g ↦ ?_
        rw [add_apply,
          closedDiffOpExtend_embedClosedSmooth cov
            (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hPQ σ) r g,
          closedDiffOpExtend_embedClosedSmooth cov
            (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hP σ) r g,
          closedDiffOpExtend_embedClosedSmooth cov
            (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hQ σ) r g,
          mellinNormalOp_add_of_mem c hρ hP hQ, LinearMap.add_apply,
          (embedClosedSmooth cov (r - ((k + 1 : ℕ) : ℝ))).map_add]
      rw [hadd]
      exact (pP hP).add (pQ hQ)
    · have hsmul : (fun σ : ℂ ↦
          closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ haP σ) r) =
          fun σ ↦ a • closedDiffOpExtend cov
            (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hP σ) r := by
        funext σ
        refine closedSobolev_clm_ext fun g ↦ ?_
        rw [smul_apply,
          closedDiffOpExtend_embedClosedSmooth cov
            (mellinNormalOp_mem_closedDiffOpSubmodule c hρ haP σ) r g,
          closedDiffOpExtend_embedClosedSmooth cov
            (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hP σ) r g,
          mellinNormalOp_smul_of_mem c hρ a hP, LinearMap.smul_apply,
          (embedClosedSmooth cov (r - ((k + 1 : ℕ) : ℝ))).map_smul]
      rw [hsmul]
      exact (continuous_const (y := a)).smul (pP hP)

/-- Norm-form elliptic a priori estimate on `ClosedSobolevSpace atlas.bdryCov r` at fixed
$\sigma \in \mathbb{C}$, with compact lower-order inclusion error `closedSobolevIncl`. -/
lemma exists_closedDiffOpExtend_compact_estimate (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (σ : ℂ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ClosedSobolevSpace atlas.bdryCov r,
      ‖u‖ ≤ C * ‖closedDiffOpExtend atlas.bdryCov
          (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r u‖ +
        ‖(C • closedSobolevIncl atlas.bdryCov (by linarith : r - 1 ≤ r)) u‖ := by
  let cov := atlas.bdryCov
  let ζ : ℝ := σ.re / (2 * π)
  let ℓ : ℝ := -σ.im
  have hσ : ((2 * π * ζ : ℝ) : ℂ) - Complex.I * (ℓ : ℂ) = σ := by
    have hre : 2 * π * ζ = σ.re := mul_div_cancel₀ σ.re (by positivity : (2 * π : ℝ) ≠ 0)
    rw [hre]
    apply Complex.ext <;> simp [ℓ]
  obtain ⟨Cag, hCag0, hag⟩ := exists_global_agmon_bdry_estimate hρ atlas hG hell ℓ r
  let M : ℝ := |ζ|
  have hζM : |ζ| ≤ M := le_rfl
  let a1 : ℝ := (1 + M ^ 2) ^ (-|r|)
  let a2 : ℝ := (1 + M ^ 2) ^ |r - (k : ℝ)|
  let a3 : ℝ := (1 + M ^ 2) ^ |r - 1|
  have ha1 : 0 < a1 := Real.rpow_pos_of_pos (by positivity) _
  have ha2 : 0 ≤ a2 := by positivity
  have ha3 : 0 ≤ a3 := by positivity
  let C : ℝ := √(Cag * max a2 a3 / a1)
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC0, fun u ↦ ?_⟩
  let T := closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r
  let K := C • closedSobolevIncl cov (by linarith : r - 1 ≤ r)
  have hsmooth : ∀ g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯,
      ‖embedClosedSmooth cov r g‖ ≤ C * ‖T (embedClosedSmooth cov r g)‖ +
        ‖K (embedClosedSmooth cov r g)‖ := by
    intro g
    have hb1 := (closedParamNormSq_equiv_bounded cov r hζM g).1
    have hb2 := (closedParamNormSq_equiv_bounded cov (r - (k : ℝ)) hζM
      (mellinNormalOp c hρ G σ g)).2
    have hb3 := (closedParamNormSq_equiv_bounded cov (r - 1) hζM g).2
    have hag_g := hag ζ g
    rw [hσ] at hag_g
    have hsq : ‖embedClosedSmooth cov r g‖ ^ 2 ≤
        C ^ 2 * (‖T (embedClosedSmooth cov r g)‖ ^ 2 +
          ‖embedClosedSmooth cov (r - 1) g‖ ^ 2) := by
      have hC2 : C ^ 2 = Cag * max a2 a3 / a1 := Real.sq_sqrt (by positivity)
      rw [hC2, closedDiffOpExtend_embedClosedSmooth]
      rw [div_mul_eq_mul_div, le_div_iff₀ ha1]
      have h1 : a1 * ‖embedClosedSmooth cov r g‖ ^ 2 ≤
          Cag * (a2 * ‖embedClosedSmooth cov (r - (k : ℝ)) (mellinNormalOp c hρ G σ g)‖ ^ 2) +
          Cag * (a3 * ‖embedClosedSmooth cov (r - 1) g‖ ^ 2) :=
        hb1.trans (hag_g.trans (add_le_add
          (mul_le_mul_of_nonneg_left hb2 hCag0) (mul_le_mul_of_nonneg_left hb3 hCag0)))
      have h2 : Cag * (a2 * ‖embedClosedSmooth cov (r - (k : ℝ)) (mellinNormalOp c hρ G σ g)‖ ^ 2) +
          Cag * (a3 * ‖embedClosedSmooth cov (r - 1) g‖ ^ 2) ≤
          Cag * max a2 a3 * (‖embedClosedSmooth cov (r - (k : ℝ)) (mellinNormalOp c hρ G σ g)‖ ^ 2 +
            ‖embedClosedSmooth cov (r - 1) g‖ ^ 2) := by
        have h2a := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left a2 a3)
            (sq_nonneg ‖embedClosedSmooth cov (r - (k : ℝ)) (mellinNormalOp c hρ G σ g)‖)) hCag0
        have h2b := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right a2 a3)
            (sq_nonneg ‖embedClosedSmooth cov (r - 1) g‖)) hCag0
        linarith
      linarith
    have hKeq : ‖K (embedClosedSmooth cov r g)‖ = C * ‖embedClosedSmooth cov (r - 1) g‖ := by
      simp only [K, smul_apply, closedSobolevIncl_embedClosedSmooth, norm_smul,
        Real.norm_of_nonneg hC0]
    rw [hKeq]
    have hsq2 : ‖embedClosedSmooth cov r g‖ ^ 2 ≤
        (C * ‖T (embedClosedSmooth cov r g)‖ + C * ‖embedClosedSmooth cov (r - 1) g‖) ^ 2 := by
      nlinarith [hsq, mul_nonneg (mul_nonneg hC0 (norm_nonneg (T (embedClosedSmooth cov r g))))
        (mul_nonneg hC0 (norm_nonneg (embedClosedSmooth cov (r - 1) g)))]
    exact le_of_sq_le_sq hsq2 (by positivity)
  have hclosed : IsClosed {v : ClosedSobolevSpace cov r | ‖v‖ ≤ C * ‖T v‖ + ‖K v‖} :=
    isClosed_le continuous_norm
      ((continuous_const.mul (T.continuous.norm)).add K.continuous.norm)
  have hmem : u ∈ closure (Set.range (embedClosedSmooth cov r)) :=
    (denseRange_embedClosedSmooth cov r) u
  exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact hsmooth g) hclosed hmem

end GlobalBoundaryElliptic

end Microlocal

end
