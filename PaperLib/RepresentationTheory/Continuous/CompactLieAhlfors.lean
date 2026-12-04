module

public import PaperLib.Analysis.HarmonicAnalysis.CoifmanWeiss.SingularIntegral
public import PaperLib.RepresentationTheory.Continuous.CompactLieTrace

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Local Haar–Lebesgue Volume Comparison, Ahlfors Regularity, and Doubling on Compact Lie Groups

This module builds on the smooth Cartan bootstrap and local bi-Lipschitz trace geometry of
`PaperLib.RepresentationTheory.Continuous.CompactLieTrace` to establish local
Haar–Lebesgue volume comparison, $n$-dimensional Ahlfors regularity, and Coifman–Weiss doubling on
compact Hausdorff smooth Lie groups:

1. **Local Haar–Lebesgue volume comparison**:
   Using Tonelli's theorem, left- and inversion-invariance of `TauCeti.haarProb G`, and the
   Euclidean Jacobian change-of-variables formula on `LieGroup.localChartMul`, we establish
   two-sided Radon–Nikodym bounds comparing `TauCeti.haarProb G (localChartInv G E '' s)` with any
   additive Haar measure `ν` on `E` (including Lebesgue `volume`).
2. **Local $n$-dimensional Ahlfors regularity and Coifman–Weiss doubling**:
   Deduce chart-ball $n$-Ahlfors regularity, gauge-level local $n$-Ahlfors regularity for locally
   bi-Lipschitz gauges, global polynomial volume upper bounds, and
   `PaperLib.CoifmanWeiss.IsDoublingQuasiMetricMeasure`, then specialize to
   `TauCeti.IrrepModel.traceDist` and `TauCeti.IrrepModel.traceMetricDist`.
3. **Domain-authentic witnesses**:
   Positive witnesses on `Circle` ($n = 1$) and negative witness on `Multiplicative (ZMod 2)`
   ($n = 0$), showing sharpness of positive-dimensional Ahlfors decay.

## Main declarations

* `LieGroup.exists_haarProb_comp_localChartInv_bounds`,
  `LieGroup.exists_haarProb_localChartInv_ball_ahlfors`,
  `LieGroup.exists_local_ahlfors_of_biLipschitz_gauge`,
  `LieGroup.exists_global_volume_bound_of_local_ahlfors`,
  `LieGroup.exists_isDoublingQuasiMetricMeasure_of_local_ahlfors`:
  local Haar–Lebesgue comparison, chart-ball $n$-Ahlfors regularity, and gauge-level Ahlfors and
  Coifman–Weiss doubling theorems.
* `TauCeti.IrrepModel.exists_local_ahlfors_traceDist`,
  `TauCeti.IrrepModel.exists_global_volume_bound_traceDist`,
  `TauCeti.IrrepModel.exists_isDoublingQuasiMetricMeasure_traceMetricDist`,
  `TauCeti.IrrepModel.exists_doubling_traceMetricDist`:
  trace-metric $n$-Ahlfors regularity and Coifman–Weiss doubling on compact smooth Lie groups.
* `TauCeti.IrrepModel.exists_local_ahlfors_circle`,
  `TauCeti.IrrepModel.exists_isDoublingQuasiMetricMeasure_circle`,
  `TauCeti.not_exists_pos_dim_ahlfors_upper_zmod2`:
  positive `Circle` witnesses and negative `Multiplicative (ZMod 2)` witness.
-/

@[expose] public section

open Filter Finset Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

/-! ### 1. Local Haar–Lebesgue Volume Comparison, Ahlfors Regularity, and Doubling -/

section LocalHaarLebesgueAndAhlfors

namespace LieGroup

section ChartMeasureHelpers

variable {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [ChartedSpace E G]

private lemma isOpen_localChartInv_ball {r : ℝ}
    (hsub : ball (chartAt E (1 : G) 1) r ⊆ (chartAt E (1 : G)).target) :
    IsOpen (localChartInv G E '' ball (0 : E) r) := by
  let φ := chartAt E (1 : G)
  have himg : localChartInv G E '' ball (0 : E) r = φ.symm '' ball (φ 1) r := by
    ext y; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨φ 1 + v, by simpa [mem_ball, dist_eq_norm] using hv, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z - φ 1, by simpa [mem_ball, dist_eq_norm] using hz,
        by simp [localChartInv_def, φ]⟩
  rw [himg, φ.symm_image_eq_source_inter_preimage hsub]
  exact φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_ball

private lemma measurableSet_localChartInv_image [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace E] [BorelSpace E] {r : ℝ}
    (hsub : ball (chartAt E (1 : G) 1) r ⊆ (chartAt E (1 : G)).target) {s : Set E}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ ball (0 : E) r) :
    MeasurableSet (localChartInv G E '' s) := by
  classical
  let φ := chartAt E (1 : G)
  let ψ : G → E := φ.source.piecewise (fun y ↦ φ y - φ 1) 0
  have hψ_meas : Measurable ψ :=
    ContinuousOn.measurable_piecewise (φ.continuousOn.sub continuousOn_const)
      continuous_zero.continuousOn φ.open_source.measurableSet
  have heq : localChartInv G E '' s = (localChartInv G E '' ball (0 : E) r) ∩ ψ ⁻¹' s := by
    ext y; constructor
    · rintro ⟨a, ha, rfl⟩
      have ha_tgt : φ 1 + a ∈ φ.target := hsub (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp (hs_sub ha))
      have hsrc : localChartInv G E a ∈ φ.source := localChartInv_mem_source ha_tgt
      refine ⟨⟨a, hs_sub ha, rfl⟩, ?_⟩
      change ψ (localChartInv G E a) ∈ s
      rw [show ψ (localChartInv G E a) = φ (localChartInv G E a) - φ 1 from
        Set.piecewise_eq_of_mem _ _ _ hsrc, chartAt_localChartInv ha_tgt, add_sub_cancel_left]
      exact ha
    · rintro ⟨⟨a, ha_r, rfl⟩, hy⟩
      have ha_tgt : φ 1 + a ∈ φ.target := hsub (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp ha_r)
      have hsrc : localChartInv G E a ∈ φ.source := localChartInv_mem_source ha_tgt
      change ψ (localChartInv G E a) ∈ s at hy
      rw [show ψ (localChartInv G E a) = φ (localChartInv G E a) - φ 1 from
        Set.piecewise_eq_of_mem _ _ _ hsrc, chartAt_localChartInv ha_tgt, add_sub_cancel_left] at hy
      exact ⟨a, hy, rfl⟩
  rw [heq]
  exact (isOpen_localChartInv_ball hsub).measurableSet.inter (hψ_meas hs_meas)

end ChartMeasureHelpers

section HaarLebesgueComparison

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ E] in
private lemma exists_localChartMul_jacobian_radius {r_tgt : ℝ} (hr_tgt_pos : 0 < r_tgt)
    (hr_tgt : ball (chartAt E (1 : G) 1) r_tgt ⊆ (chartAt E (1 : G)).target) :
    ∃ r₁ > 0, ∃ D2M : E × E → (E →L[ℝ] E),
      ∀ p ∈ ball ((0 : E), (0 : E)) r₁,
        HasFDerivAt (fun a' : E ↦ localChartMul G E (p.1, a')) (D2M p) p.2 ∧
        (1 / 2 : ℝ) ≤ |(D2M p).det| ∧ |(D2M p).det| ≤ 2 ∧
        localChartInv G E p.1 * localChartInv G E p.2 ∈
          localChartInv G E '' ball (0 : E) r_tgt := by
  obtain ⟨F_M, U_M, hU_M_nhds, hF_M_cont, hF_M_deriv⟩ :=
    contDiffAt_one_iff.mp ((contDiffAt_localChartMul_zero (G := G) (E := E)).of_le (by simp))
  let D2M : E × E → (E →L[ℝ] E) := fun p ↦ (F_M p).comp (ContinuousLinearMap.inr ℝ E E)
  have hD2M_cont : ContinuousOn D2M U_M :=
    ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)).continuous.comp_continuousOn hF_M_cont
  have hF_M_0 : F_M (0, 0) = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E :=
    (hF_M_deriv (0, 0) (mem_of_mem_nhds hU_M_nhds)).unique
      (hasStrictFDerivAt_localChartMul_zero (G := G) (E := E)).hasFDerivAt
  have hdet_0 : |(D2M (0, 0)).det| = 1 := by
    have h0 : D2M (0, 0) = ContinuousLinearMap.id ℝ E := by ext v; simp [D2M, hF_M_0]
    rw [h0]; simp [ContinuousLinearMap.det]
  have hdet_cont : ContinuousAt (fun p : E × E ↦ |(D2M p).det|) (0, 0) :=
    (continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt.comp
      (hD2M_cont.continuousAt hU_M_nhds)
  have hdet_nhds : ∀ᶠ p : E × E in 𝓝 ((0 : E), (0 : E)),
      (1 / 2 : ℝ) ≤ |(D2M p).det| ∧ |(D2M p).det| ≤ 2 :=
    (hdet_cont.eventually (le_mem_nhds (by linarith : (1 / 2 : ℝ) < |(D2M (0, 0)).det|))).and
      (hdet_cont.eventually (ge_mem_nhds (by linarith : |(D2M (0, 0)).det| < 2)))
  have hmul_in_tgt : ∀ᶠ p : E × E in 𝓝 ((0 : E), (0 : E)),
      localChartInv G E p.1 * localChartInv G E p.2 ∈ localChartInv G E '' ball (0 : E) r_tgt := by
    have hg0 : ContinuousAt (localChartInv G E) 0 := continuousAt_localChartInv_zero
    exact ((ContinuousAt.comp_of_eq hg0 continuous_fst.continuousAt rfl).mul
      (ContinuousAt.comp_of_eq hg0 continuous_snd.continuousAt rfl)).preimage_mem_nhds
      ((isOpen_localChartInv_ball hr_tgt).mem_nhds ⟨0, mem_ball_self hr_tgt_pos, by simp⟩)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hU_M_nhds hdet_nhds) hmul_in_tgt)
  refine ⟨r₁, hr₁_pos, D2M, fun p hp ↦ ?_⟩
  have ⟨⟨hpU, hdet_lo, hdet_hi⟩, hmul⟩ := hr₁_sub hp
  have hinr : HasFDerivAt (fun a' : E ↦ (p.1, a')) (ContinuousLinearMap.inr ℝ E E) p.2 :=
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact ⟨HasFDerivAt.comp (f := fun a' : E ↦ (p.1, a')) p.2 (hF_M_deriv p hpU) hinr,
    hdet_lo, hdet_hi, hmul⟩

/-- **Local Haar–Lebesgue volume comparison**: on a compact smooth Lie group `G` modeled on a
finite-dimensional real normed space `E`, for any additive Haar measure `ν` on `E` (in particular
Lebesgue `volume`), `TauCeti.haarProb G (LieGroup.localChartInv G E '' s)` is mutually bounded above
and below by `ν s` uniformly over all measurable subsets `s ⊆ Metric.ball 0 r₀`. -/
theorem exists_haarProb_comp_localChartInv_bounds [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ r₀ > 0, ∃ c_lo > 0, ∃ c_hi > 0, ∀ s : Set E, MeasurableSet s → s ⊆ ball (0 : E) r₀ →
      ENNReal.ofReal c_lo * ν s ≤ TauCeti.haarProb G (localChartInv G E '' s) ∧
      TauCeti.haarProb G (localChartInv G E '' s) ≤ ENNReal.ofReal c_hi * ν s := by
  classical
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  let φ := chartAt E (1 : G); let x₀ := φ 1; let g := localChartInv G E
  let M := localChartMul G E; let μ := TauCeti.haarProb G
  obtain ⟨r_tgt, hr_tgt_pos, hr_tgt⟩ := Metric.isOpen_iff.mp φ.open_target x₀ (mem_chart_target E 1)
  have hmem_tgt : ∀ {v : E}, v ∈ ball (0 : E) r_tgt → x₀ + v ∈ φ.target := fun {v} hv ↦
    hr_tgt (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hv)
  have hg_injOn : InjOn g (ball (0 : E) r_tgt) := fun u hu v hv heq ↦ by
    have h1 : φ (g u) = φ (g v) := congrArg φ heq
    rw [chartAt_localChartInv (hmem_tgt hu), chartAt_localChartInv (hmem_tgt hv)] at h1
    exact add_left_cancel h1
  obtain ⟨r₁, hr₁_pos, D2M, hD2M⟩ := exists_localChartMul_jacobian_radius hr_tgt_pos hr_tgt
  let r₁' : ℝ := min r₁ r_tgt
  have hr₁'_pos : 0 < r₁' := lt_min hr₁_pos hr_tgt_pos
  have hg0 : ContinuousAt g 0 := continuousAt_localChartInv_zero
  have hg1 : ContinuousAt (fun p : E × E ↦ g p.1) (0, 0) :=
    ContinuousAt.comp (g := g) (x := ((0 : E), (0 : E))) hg0 continuous_fst.continuousAt
  have hg2 : ContinuousAt (fun p : E × E ↦ g p.2) (0, 0) :=
    ContinuousAt.comp (g := g) (x := ((0 : E), (0 : E))) hg0 continuous_snd.continuousAt
  obtain ⟨r₂_raw, hr₂_raw_pos, hr₂_raw⟩ := Metric.mem_nhds_iff.mp
    ((hg1.mul hg2.inv).preimage_mem_nhds
      ((isOpen_localChartInv_ball (ball_subset_ball (min_le_right _ _) |>.trans hr_tgt)).mem_nhds
        ⟨0, mem_ball_self hr₁'_pos, by simp [g]⟩))
  let r₂ : ℝ := min r₂_raw r₁'
  have hr₂_pos : 0 < r₂ := lt_min hr₂_raw_pos hr₁'_pos
  have hr₂_tgt : r₂ ≤ r_tgt := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₀_raw, hr₀_raw_pos, hr₀_raw⟩ := Metric.mem_nhds_iff.mp
    ((hg1.mul hg2).preimage_mem_nhds
      ((isOpen_localChartInv_ball (ball_subset_ball hr₂_tgt |>.trans hr_tgt)).mem_nhds
        ⟨0, mem_ball_self hr₂_pos, by simp [g]⟩))
  let r₀ : ℝ := min r₀_raw r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₀_raw_pos hr₂_pos
  have hr₀_tgt : r₀ ≤ r_tgt := (min_le_right _ _).trans hr₂_tgt
  let W : Set E := ball (0 : E) r₂; let B₁ : Set G := g '' ball (0 : E) r₁'
  let W₀ : Set G := g '' ball (0 : E) r₀
  have hνW_lt_top : ν W < ⊤ := measure_ball_lt_top
  have hνW_toReal_pos : 0 < (ν W).toReal :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos ν ⟨0, mem_ball_self hr₂_pos⟩).ne' hνW_lt_top.ne
  have hμW₀_open : IsOpen W₀ := isOpen_localChartInv_ball (ball_subset_ball hr₀_tgt |>.trans hr_tgt)
  have hμW₀_toReal_pos : 0 < (μ W₀).toReal :=
    ENNReal.toReal_pos (hμW₀_open.measure_pos μ ⟨1, 0, mem_ball_self hr₀_pos, by simp [g]⟩).ne'
      (measure_lt_top μ W₀).ne
  let c_lo : ℝ := (μ W₀).toReal / (2 * (ν W).toReal); let c_hi : ℝ := 2 / (ν W).toReal
  refine ⟨r₀, hr₀_pos, c_lo, by positivity, c_hi, by positivity, fun s hs_meas hs_sub ↦ ?_⟩
  have hgs_meas : MeasurableSet (g '' s) :=
    measurableSet_localChartInv_image (ball_subset_ball hr₀_tgt |>.trans hr_tgt) hs_meas hs_sub
  let S_prod : Set (E × G) := {p : E × G | p.1 ∈ W ∧ p.2⁻¹ * g p.1 ∈ g '' s}
  have hS_meas : MeasurableSet S_prod := by
    let ψ_g : E → G := (ball (0 : E) r_tgt).piecewise g 1
    have hψg_meas : Measurable ψ_g :=
      ContinuousOn.measurable_piecewise
        (fun v hv ↦ (φ.continuousOn_symm.continuousAt
          (φ.open_target.mem_nhds (hmem_tgt hv))).comp_continuousWithinAt
          (continuous_const.add continuous_id).continuousWithinAt)
        continuous_const.continuousOn isOpen_ball.measurableSet
    have hS_eq : S_prod = (W ×ˢ Set.univ) ∩ (fun p : E × G ↦ p.2⁻¹ * ψ_g p.1) ⁻¹' (g '' s) := by
      ext ⟨u, y⟩
      simp only [S_prod, mem_ofPred_eq, mem_inter_iff, mem_prod, Set.mem_univ, and_true,
        Set.mem_preimage]
      refine and_congr_right fun hu ↦ ?_
      rw [show ψ_g u = g u from Set.piecewise_eq_of_mem _ _ _ (ball_subset_ball hr₂_tgt hu)]
    rw [hS_eq]
    exact (isOpen_ball.measurableSet.prod MeasurableSet.univ).inter
      ((measurable_snd.inv.mul (hψg_meas.comp measurable_fst)) hgs_meas)
  let F : E → G → ℝ≥0∞ := fun u y ↦ S_prod.indicator 1 (u, y)
  have horder1 : ∫⁻ u, (∫⁻ y, F u y ∂μ) ∂ν = ν W * μ (g '' s) := by
    have hinner : ∀ u : E, ∫⁻ y, F u y ∂μ = W.indicator (fun _ ↦ μ (g '' s)) u := fun u ↦ by
      by_cases hu : u ∈ W
      · rw [Set.indicator_of_mem hu]
        let A_u : Set G := (fun y : G ↦ y⁻¹ * g u) ⁻¹' (g '' s)
        have hslice : ∀ y : G, F u y = A_u.indicator 1 y := fun y ↦ by
          by_cases hy : y ∈ A_u
          · have hmem : (u, y) ∈ S_prod := ⟨hu, hy⟩
            change S_prod.indicator 1 (u, y) = A_u.indicator 1 y
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]; rfl
          · have hnot : (u, y) ∉ S_prod := fun h ↦ hy h.2
            change S_prod.indicator 1 (u, y) = A_u.indicator 1 y
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
        have hAu_meas : MeasurableSet A_u :=
          (continuous_inv.mul continuous_const).measurable hgs_meas
        rw [lintegral_congr hslice, lintegral_indicator_one hAu_meas]
        change μ (Inv.inv ⁻¹' ((fun z : G ↦ z * g u) ⁻¹' (g '' s))) = _
        rw [Measure.measure_preimage_inv, measure_preimage_mul_right]
      · rw [Set.indicator_of_notMem hu]
        have hzero : ∀ y : G, F u y = 0 := fun y ↦ by
          have hnot : (u, y) ∉ S_prod := fun h ↦ hu h.1
          exact Set.indicator_of_notMem hnot _
        simp_rw [hzero]; exact lintegral_zero
    simp_rw [hinner]; rw [lintegral_indicator_const isOpen_ball.measurableSet, mul_comm]
  have hswap : ∫⁻ u, (∫⁻ y, F u y ∂μ) ∂ν = ∫⁻ y, (∫⁻ u, F u y ∂ν) ∂μ :=
    lintegral_lintegral_swap (measurable_const.indicator hS_meas).aemeasurable
  have hMz_bounds : ∀ z ∈ ball (0 : E) r₁',
      ENNReal.ofReal (1 / 2) * ν s ≤ ν ((fun a ↦ M (z, a)) '' s) ∧
      ν ((fun a ↦ M (z, a)) '' s) ≤ ENNReal.ofReal 2 * ν s := fun z hz ↦ by
    have hp_mem : ∀ a ∈ s, (z, a) ∈ ball ((0 : E), (0 : E)) r₁ := fun a ha ↦ by
      rw [← ball_prod_same, mem_prod]
      exact ⟨ball_subset_ball (min_le_left _ _) hz,
        ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
          (hs_sub ha)⟩
    have hinj : InjOn (fun a' ↦ M (z, a')) s := fun a₁ ha₁ a₂ ha₂ heq ↦ by
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := (hD2M (z, a₁) (hp_mem a₁ ha₁)).2.2.2
      obtain ⟨w₂, hw₂, hw₂_eq⟩ := (hD2M (z, a₂) (hp_mem a₂ ha₂)).2.2.2
      have h1 := localChartInv_localChartMul (p := (z, a₁))
        (hw₁_eq ▸ localChartInv_mem_source (hmem_tgt hw₁))
      have h2 := localChartInv_localChartMul (p := (z, a₂))
        (hw₂_eq ▸ localChartInv_mem_source (hmem_tgt hw₂))
      exact hg_injOn (ball_subset_ball hr₀_tgt (hs_sub ha₁))
        (ball_subset_ball hr₀_tgt (hs_sub ha₂))
        (mul_left_cancel (h1.symm.trans ((congrArg g heq).trans h2)))
    have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul ν hs_meas
      (fun a ha ↦ (hD2M (z, a) (hp_mem a ha)).1.hasFDerivWithinAt) hinj (fun _ ↦ 1)
    simp only [setLIntegral_one, mul_one] at hjac; rw [hjac]
    exact ⟨(setLIntegral_const s _).symm.trans_le (setLIntegral_mono' hs_meas fun a ha ↦
        ENNReal.ofReal_le_ofReal (hD2M (z, a) (hp_mem a ha)).2.1),
      (setLIntegral_mono' hs_meas fun a ha ↦ ENNReal.ofReal_le_ofReal
        (hD2M (z, a) (hp_mem a ha)).2.2.1).trans_eq (setLIntegral_const s _)⟩
  have hslice_eq : ∀ z : E, ∀ u : E,
      F u (g z) = ({u' : E | u' ∈ W ∧ (g z)⁻¹ * g u' ∈ g '' s}).indicator 1 u := fun z u ↦ by
    let T : Set E := {u' : E | u' ∈ W ∧ (g z)⁻¹ * g u' ∈ g '' s}
    change S_prod.indicator 1 (u, g z) = T.indicator 1 u
    by_cases h : u ∈ T
    · have h' : (u, g z) ∈ S_prod := h; rw [Set.indicator_of_mem h', Set.indicator_of_mem h]; rfl
    · have h' : (u, g z) ∉ S_prod := h; rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  have hslice_upper : ∀ y : G, ∫⁻ u, F u y ∂ν ≤ ENNReal.ofReal 2 * ν s := fun y ↦ by
    by_cases hy : y ∈ B₁
    · obtain ⟨z, hz_b, rfl⟩ := hy
      have hsub : {u : E | u ∈ W ∧ (g z)⁻¹ * g u ∈ g '' s} ⊆ (fun a ↦ M (z, a)) '' s := by
        rintro u ⟨huW, a, ha, hga⟩
        have hgu : g u = g z * g a := by rw [hga, mul_inv_cancel_left]
        refine ⟨a, ha, ?_⟩
        change φ (g z * g a) - x₀ = u
        rw [← hgu, chartAt_localChartInv (hmem_tgt (ball_subset_ball hr₂_tgt huW)),
          add_sub_cancel_left]
      calc ∫⁻ u, F u (g z) ∂ν
          = ∫⁻ u, ({u' : E | u' ∈ W ∧ (g z)⁻¹ * g u' ∈ g '' s}).indicator 1 u ∂ν :=
            lintegral_congr (hslice_eq z)
        _ ≤ ∫⁻ u, ((fun a ↦ M (z, a)) '' s).indicator 1 u ∂ν :=
            lintegral_mono (Set.indicator_le_indicator_of_subset hsub fun _ ↦ zero_le)
        _ ≤ ν ((fun a ↦ M (z, a)) '' s) := lintegral_indicator_one_le _
        _ ≤ ENNReal.ofReal 2 * ν s := (hMz_bounds z hz_b).2
    · have hzero : ∀ u : E, F u y = 0 := fun u ↦ by
        have hnot : (u, y) ∉ S_prod := by
          rintro ⟨huW, a, ha, hga⟩
          have hy_eq : y = g u * (g a)⁻¹ := by
            have := congrArg (fun x ↦ y * x * (g a)⁻¹) hga; simpa [mul_assoc] using this
          have hmem : (u, a) ∈ ball ((0 : E), (0 : E)) r₂_raw := by
            rw [← ball_prod_same, mem_prod]
            exact ⟨ball_subset_ball (min_le_left _ _) huW,
              ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hs_sub ha)⟩
          exact hy (hy_eq ▸ hr₂_raw hmem)
        exact Set.indicator_of_notMem hnot _
      simp_rw [hzero]; rw [lintegral_zero]; exact zero_le
  have hslice_lower : ∀ y ∈ W₀, ENNReal.ofReal (1 / 2) * ν s ≤ ∫⁻ u, F u y ∂ν := fun y hy ↦ by
    obtain ⟨z, hz_b, rfl⟩ := hy
    let T : Set E := {u : E | u ∈ W ∧ (g z)⁻¹ * g u ∈ g '' s}
    have hsub : (fun a ↦ M (z, a)) '' s ⊆ T := by
      rintro _ ⟨a, ha, rfl⟩
      have hmem : (z, a) ∈ ball ((0 : E), (0 : E)) r₀_raw := by
        rw [← ball_prod_same, mem_prod]
        exact ⟨ball_subset_ball (min_le_left _ _) hz_b,
          ball_subset_ball (min_le_left _ _) (hs_sub ha)⟩
      obtain ⟨u, huW, hu_eq⟩ := hr₀_raw hmem
      have hu_eq' : g u = g z * g a := hu_eq
      have hM_eq : M (z, a) = u := by
        change φ (g z * g a) - x₀ = u
        rw [← hu_eq', chartAt_localChartInv (hmem_tgt (ball_subset_ball hr₂_tgt huW)),
          add_sub_cancel_left]
      change M (z, a) ∈ T; rw [hM_eq]; exact ⟨huW, a, ha, by rw [hu_eq', inv_mul_cancel_left]⟩
    have hmeas_slice : MeasurableSet T := by
      simpa [T, S_prod] using hS_meas.preimage (measurable_id.prodMk measurable_const)
    calc ENNReal.ofReal (1 / 2) * ν s
        ≤ ν ((fun a ↦ M (z, a)) '' s) :=
          (hMz_bounds z (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz_b)).1
      _ ≤ ν T := measure_mono hsub
      _ = ∫⁻ u, F u (g z) ∂ν := by
          rw [← lintegral_indicator_one hmeas_slice]
          exact lintegral_congr fun u ↦ (hslice_eq z u).symm
  have hI_upper : ν W * μ (g '' s) ≤ ENNReal.ofReal 2 * ν s := by
    rw [← horder1, hswap]
    exact (lintegral_mono hslice_upper).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hI_lower : μ W₀ * (ENNReal.ofReal (1 / 2) * ν s) ≤ ν W * μ (g '' s) := by
    rw [← horder1, hswap]
    calc μ W₀ * (ENNReal.ofReal (1 / 2) * ν s)
        = ∫⁻ _y in W₀, ENNReal.ofReal (1 / 2) * ν s ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in W₀, (∫⁻ u, F u y ∂ν) ∂μ := setLIntegral_mono' hμW₀_open.measurableSet hslice_lower
      _ ≤ ∫⁻ y, (∫⁻ u, F u y ∂ν) ∂μ := setLIntegral_le_lintegral _ _
  have hνW_eq : ν W = ENNReal.ofReal (ν W).toReal := (ENNReal.ofReal_toReal hνW_lt_top.ne).symm
  have hμW₀_eq : μ W₀ = ENNReal.ofReal (μ W₀).toReal :=
    (ENNReal.ofReal_toReal (measure_lt_top μ W₀).ne).symm
  have hνW_ne0 : ENNReal.ofReal (ν W).toReal ≠ 0 := (ENNReal.ofReal_pos.mpr hνW_toReal_pos).ne'
  refine ⟨(ENNReal.mul_le_mul_iff_right hνW_ne0 ENNReal.ofReal_ne_top).mp ?_,
    (ENNReal.mul_le_mul_iff_right hνW_ne0 ENNReal.ofReal_ne_top).mp ?_⟩
  · rw [← mul_assoc, ← ENNReal.ofReal_mul hνW_toReal_pos.le, ← hνW_eq]
    have hlhs : ENNReal.ofReal ((ν W).toReal * c_lo) * ν s =
        μ W₀ * (ENNReal.ofReal (1 / 2) * ν s) := by
      rw [hμW₀_eq, ← mul_assoc, ← ENNReal.ofReal_mul hμW₀_toReal_pos.le]
      congr 2; dsimp [c_lo]; field_simp
    rwa [hlhs]
  · rw [← mul_assoc, ← ENNReal.ofReal_mul hνW_toReal_pos.le, ← hνW_eq]
    have hrhs : ENNReal.ofReal ((ν W).toReal * c_hi) * ν s = ENNReal.ofReal 2 * ν s := by
      congr 2; dsimp [c_hi]; field_simp
    rwa [hrhs]

/-- **Chart-ball $n$-dimensional Ahlfors regularity**: on a compact smooth Lie group `G` modeled on
an $n$-dimensional real normed space `E` (`n = Module.finrank ℝ E`),
`TauCeti.haarProb G (LieGroup.localChartInv G E '' Metric.ball 0 r) ≍ r ^ n` for small `r > 0`. -/
theorem exists_haarProb_localChartInv_ball_ahlfors :
    ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * r ^ Module.finrank ℝ E) ≤
        TauCeti.haarProb G (localChartInv G E '' ball (0 : E) r) ∧
      TauCeti.haarProb G (localChartInv G E '' ball (0 : E) r) ≤
        ENNReal.ofReal (c₂ * r ^ Module.finrank ℝ E) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let ν : Measure E := (Module.finBasis ℝ E).addHaar
  obtain ⟨r₀, hr₀_pos, c_lo, hc_lo_pos, c_hi, hc_hi_pos, hcmp⟩ :=
    exists_haarProb_comp_localChartInv_bounds (G := G) (E := E) ν
  have hB1_lt_top : ν (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  let v₁ : ℝ := (ν (ball (0 : E) 1)).toReal
  have hv₁_pos : 0 < v₁ :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos ν ⟨0, mem_ball_self one_pos⟩).ne' hB1_lt_top.ne
  refine ⟨r₀, hr₀_pos, c_lo * v₁, by positivity, c_hi * v₁, by positivity,
    fun r ⟨hr_pos, hr_le⟩ ↦ ?_⟩
  have hball := hcmp (ball (0 : E) r) isOpen_ball.measurableSet (ball_subset_ball hr_le)
  have hνr : ν (ball (0 : E) r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * ENNReal.ofReal v₁ := by
    rw [Measure.addHaar_ball_of_pos ν 0 hr_pos, ENNReal.ofReal_toReal hB1_lt_top.ne]
  rw [hνr] at hball
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (c_lo * v₁ * r ^ Module.finrank ℝ E)
        = ENNReal.ofReal c_lo * (ENNReal.ofReal (r ^ Module.finrank ℝ E) * ENNReal.ofReal v₁) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _), ← ENNReal.ofReal_mul hc_lo_pos.le]
          congr 1; ring
      _ ≤ TauCeti.haarProb G (localChartInv G E '' ball (0 : E) r) := hball.1
  · calc TauCeti.haarProb G (localChartInv G E '' ball (0 : E) r)
        ≤ ENNReal.ofReal c_hi * (ENNReal.ofReal (r ^ Module.finrank ℝ E) * ENNReal.ofReal v₁) :=
          hball.2
      _ = ENNReal.ofReal (c_hi * v₁ * r ^ Module.finrank ℝ E) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _), ← ENNReal.ofReal_mul hc_hi_pos.le]
          congr 1; ring

/-- **Local $n$-dimensional Ahlfors regularity for locally bi-Lipschitz gauges**: any continuous
nonnegative definite gauge `ρ : G → ℝ` locally bi-Lipschitz to `‖v‖` along
`LieGroup.localChartInv G E` satisfies `c₁ * r ^ n ≤ haarProb G {x | ρ x < r} ≤ c₂ * r ^ n` for
all `r ∈ (0, r₀]`. -/
theorem exists_local_ahlfors_of_biLipschitz_gauge {ρ : G → ℝ} (hρ_cont : Continuous ρ)
    (hρ_nn : ∀ g : G, 0 ≤ ρ g) (hρ_zero : ∀ g : G, ρ g = 0 ↔ g = 1)
    (hbi : ∃ r_b > 0, ∃ c₀ > 0, ∃ C₀ > 0, ∀ v : E, ‖v‖ < r_b →
      c₀ * ‖v‖ ≤ ρ (localChartInv G E v) ∧ ρ (localChartInv G E v) ≤ C₀ * ‖v‖) :
    ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * r ^ Module.finrank ℝ E) ≤ TauCeti.haarProb G {x : G | ρ x < r} ∧
      TauCeti.haarProb G {x : G | ρ x < r} ≤ ENNReal.ofReal (c₂ * r ^ Module.finrank ℝ E) := by
  let g := localChartInv G E
  obtain ⟨r_b, hr_b_pos, c₀, hc₀_pos, C₀, hC₀_pos, hbi⟩ := hbi
  obtain ⟨r_a, hr_a_pos, a₁, ha₁_pos, a₂, ha₂_pos, ha_ball⟩ :=
    exists_haarProb_localChartInv_ball_ahlfors (G := G) (E := E)
  obtain ⟨r_tgt, hr_tgt_pos, hr_tgt⟩ := Metric.isOpen_iff.mp
    (chartAt E (1 : G)).open_target (chartAt E (1 : G) 1) (mem_chart_target E 1)
  let r_u : ℝ := min (min r_b r_a) r_tgt
  have hr_u_pos : 0 < r_u := lt_min (lt_min hr_b_pos hr_a_pos) hr_tgt_pos
  have hU_open : IsOpen (g '' ball (0 : E) r_u) :=
    isOpen_localChartInv_ball (ball_subset_ball (min_le_right _ _) |>.trans hr_tgt)
  have hex_η : ∃ η > 0, ∀ x : G, ρ x < η → x ∈ g '' ball (0 : E) r_u := by
    let K : Set G := (g '' ball (0 : E) r_u)ᶜ
    by_cases hne : K.Nonempty
    · obtain ⟨x_m, hx_mK, hx_mle⟩ :=
        hU_open.isClosed_compl.isCompact.exists_isMinOn hne hρ_cont.continuousOn
      have hx_ne : x_m ≠ 1 := fun h1 ↦ hx_mK (h1 ▸ ⟨0, mem_ball_self hr_u_pos, by simp [g]⟩)
      exact ⟨ρ x_m, lt_of_le_of_ne (hρ_nn x_m) (Ne.symm (((hρ_zero x_m).not).mpr hx_ne)),
        fun x hx ↦ by_contra fun hxK ↦ by linarith [isMinOn_iff.mp hx_mle x hxK]⟩
    · exact ⟨1, one_pos, fun x _ ↦ by_contra fun hxK ↦ hne ⟨x, hxK⟩⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := hex_η
  let r₀ : ℝ := min (min η (c₀ * r_u)) (C₀ * r_u)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hη_pos (by positivity)) (by positivity)
  refine ⟨r₀, hr₀_pos, a₁ / C₀ ^ Module.finrank ℝ E, by positivity,
    a₂ / c₀ ^ Module.finrank ℝ E, by positivity, fun r ⟨hr_pos, hr_le⟩ ↦ ?_⟩
  have hr_η : r ≤ η := hr_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_c₀ : r / c₀ ≤ r_u := (div_le_iff₀ hc₀_pos).mpr
    ((hr_le.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_eq (mul_comm c₀ r_u))
  have hr_C₀ : r / C₀ ≤ r_u := (div_le_iff₀ hC₀_pos).mpr
    ((hr_le.trans (min_le_right _ _)).trans_eq (mul_comm C₀ r_u))
  have hr_u_ra : r_u ≤ r_a := (min_le_left _ _).trans (min_le_right _ _)
  have hr_u_rb : r_u ≤ r_b := (min_le_left _ _).trans (min_le_left _ _)
  have hsub_lo : g '' ball (0 : E) (r / C₀) ⊆ {x : G | ρ x < r} := by
    rintro _ ⟨v, hv, rfl⟩
    have hv_norm : ‖v‖ < r / C₀ := mem_ball_zero_iff.mp hv
    exact (hbi v (hv_norm.trans_le (hr_C₀.trans hr_u_rb))).2.trans_lt
      ((lt_div_iff₀' hC₀_pos).mp hv_norm)
  have hsub_hi : {x : G | ρ x < r} ⊆ g '' ball (0 : E) (r / c₀) := fun x hx ↦ by
    obtain ⟨v, hv_u, rfl⟩ := hη_sub x (lt_of_lt_of_le hx hr_η)
    have hle := (hbi v ((mem_ball_zero_iff.mp hv_u).trans_le hr_u_rb)).1
    exact ⟨v, mem_ball_zero_iff.mpr ((lt_div_iff₀' hc₀_pos).mpr (hle.trans_lt hx)), rfl⟩
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (a₁ / C₀ ^ Module.finrank ℝ E * r ^ Module.finrank ℝ E)
        = ENNReal.ofReal (a₁ * (r / C₀) ^ Module.finrank ℝ E) := by congr 1; rw [div_pow]; ring
      _ ≤ TauCeti.haarProb G (g '' ball (0 : E) (r / C₀)) :=
          (ha_ball (r / C₀) ⟨div_pos hr_pos hC₀_pos, hr_C₀.trans hr_u_ra⟩).1
      _ ≤ TauCeti.haarProb G {x : G | ρ x < r} := measure_mono hsub_lo
  · calc TauCeti.haarProb G {x : G | ρ x < r}
        ≤ TauCeti.haarProb G (g '' ball (0 : E) (r / c₀)) := measure_mono hsub_hi
      _ ≤ ENNReal.ofReal (a₂ * (r / c₀) ^ Module.finrank ℝ E) :=
          (ha_ball (r / c₀) ⟨div_pos hr_pos hc₀_pos, hr_c₀.trans hr_u_ra⟩).2
      _ = ENNReal.ofReal (a₂ / c₀ ^ Module.finrank ℝ E * r ^ Module.finrank ℝ E) := by
          congr 1; rw [div_pow]; ring

end HaarLebesgueComparison

section AbstractAhlforsConsequences

/-- **Global polynomial volume upper bound** from local $n$-Ahlfors regularity on any probability
space: `μ {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n)` for all `s > 0`. -/
theorem exists_global_volume_bound_of_local_ahlfors {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} {ρ : X → ℝ}
    (hloc : ∃ r₀ > 0, ∃ c₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      μ {x : X | ρ x < r} ≤ ENNReal.ofReal (c₂ * r ^ n)) :
    ∃ C_vol > 0, ∀ s > 0, μ {x : X | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n) := by
  obtain ⟨r₀, hr₀_pos, c₂, hc₂_pos, hloc⟩ := hloc
  let C_vol : ℝ := max c₂ (r₀ ^ n)⁻¹
  have hC_pos : 0 < C_vol := lt_of_lt_of_le hc₂_pos (le_max_left _ _)
  refine ⟨C_vol, hC_pos, fun s hs_pos ↦ ?_⟩
  by_cases hs : s ≤ r₀
  · exact (hloc s ⟨hs_pos, hs⟩).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs_pos.le n)))
  · push Not at hs
    have h1 : (1 : ℝ) ≤ C_vol * s ^ n := by
      calc (1 : ℝ) = (r₀ ^ n)⁻¹ * r₀ ^ n := (inv_mul_cancel₀ (pow_pos hr₀_pos n).ne').symm
        _ ≤ C_vol * s ^ n := mul_le_mul (le_max_right _ _)
            (pow_le_pow_left₀ hr₀_pos.le hs.le n) (pow_nonneg hr₀_pos.le n) hC_pos.le
    calc μ {x : X | ρ x < s} ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (C_vol * s ^ n) := ENNReal.ofReal_le_ofReal h1

/-- **Coifman–Weiss doubling quasi-metric measure space** from local $n$-Ahlfors regularity of a
continuous symmetric definite quasi-subadditive gauge `ρ` on a compact topological group `G` with
Borel `TauCeti.haarProb G`. -/
theorem exists_isDoublingQuasiMetricMeasure_of_local_ahlfors {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {n : ℕ} {K : ℝ} (hK : 1 ≤ K) {ρ : G → ℝ} (hρ_cont : Continuous ρ)
    (hρ_nn : ∀ g : G, 0 ≤ ρ g) (hρ_zero : ∀ g : G, ρ g = 0 ↔ g = 1)
    (hρ_inv : ∀ g : G, ρ g⁻¹ = ρ g)
    (hρ_tri : ∀ g₁ g₂ : G, ρ (g₁ * g₂) ≤ K * (ρ g₁ + ρ g₂))
    (hloc : ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * r ^ n) ≤ TauCeti.haarProb G {x : G | ρ x < r} ∧
      TauCeti.haarProb G {x : G | ρ x < r} ≤ ENNReal.ofReal (c₂ * r ^ n)) :
    ∃ C_d ≥ 1,
      PaperLib.CoifmanWeiss.IsDoublingQuasiMetricMeasure (fun x y : G ↦ ρ (y⁻¹ * x)) K
        (TauCeti.haarProb G) C_d := by
  obtain ⟨r₀, hr₀_pos, c₁, hc₁_pos, c₂, hc₂_pos, hloc⟩ := hloc
  let d : G → G → ℝ := fun x y ↦ ρ (y⁻¹ * x)
  let μ := TauCeti.haarProb G
  have hd_qm : PaperLib.CoifmanWeiss.IsQuasiMetric d K := by
    refine ⟨hK, fun x y ↦ hρ_nn _, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · rw [hρ_zero, inv_mul_eq_one, eq_comm]
    · dsimp only [d]; rw [← hρ_inv (y⁻¹ * x), mul_inv_rev, inv_inv]
    · dsimp only [d]
      rw [show z⁻¹ * x = (z⁻¹ * y) * (y⁻¹ * x) by group, add_comm (ρ (y⁻¹ * x))]
      exact hρ_tri (z⁻¹ * y) (y⁻¹ * x)
  have hd_symm_eq : ∀ x y : G, d x y = ρ (x⁻¹ * y) := fun x y ↦ by
    dsimp only [d]; rw [← hρ_inv (y⁻¹ * x), mul_inv_rev, inv_inv]
  have hqball_eq : ∀ x : G, ∀ r : ℝ, PaperLib.CoifmanWeiss.qball d x r =
      (fun y : G ↦ x⁻¹ * y) ⁻¹' {g : G | ρ g < r} := fun x r ↦ by
    ext y; simp only [PaperLib.CoifmanWeiss.mem_qball, hd_symm_eq, Set.mem_preimage]; rfl
  have hopen_qball : ∀ x : G, ∀ r : ℝ,
      IsOpen (PaperLib.CoifmanWeiss.qball d x r) := fun x r ↦ by
    rw [hqball_eq]
    exact (isOpen_Iio.preimage hρ_cont).preimage (continuous_const.mul continuous_id)
  have hnhds_qball : ∀ x : G, ∀ U : Set G, U ∈ 𝓝 x →
      ∃ r > 0, PaperLib.CoifmanWeiss.qball d x r ⊆ U := by
    intro x U hU
    obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU
    by_cases hne : Vᶜ.Nonempty
    · obtain ⟨ym, hym_mem, hym_le⟩ := hV_open.isClosed_compl.isCompact.exists_isMinOn hne
        (hρ_cont.comp (continuous_id.inv.mul continuous_const)).continuousOn
      have hxy : x ≠ ym := fun h ↦ hym_mem (h ▸ hxV)
      have hr_pos : 0 < d x ym :=
        lt_of_le_of_ne (hd_qm.nonneg x ym) (Ne.symm ((hd_qm.eq_zero_iff x ym).not.mpr hxy))
      exact ⟨d x ym, hr_pos, fun y hy ↦ hVU (by_contra fun hyV ↦
        not_lt_of_ge (isMinOn_iff.mp hym_le y hyV) hy)⟩
    · exact ⟨1, one_pos, fun y _ ↦ hVU (by_contra fun hyV ↦ hne ⟨y, hyV⟩)⟩
  have hmeas_qball : ∀ x : G, ∀ r : ℝ,
      μ (PaperLib.CoifmanWeiss.qball d x r) = μ {g : G | ρ g < r} :=
    fun x r ↦ by rw [hqball_eq, measure_preimage_mul μ x⁻¹]
  let C_d : ℝ := max 1 (max (c₂ * (2 : ℝ) ^ n / c₁) ((c₁ * (r₀ / 2) ^ n)⁻¹))
  have hCd_ge : 1 ≤ C_d := le_max_left _ _
  have hCd_pos : 0 < C_d := zero_lt_one.trans_le hCd_ge
  refine ⟨C_d, hCd_ge, hd_qm, hCd_ge, hopen_qball, hnhds_qball, fun x r hr ↦
    ⟨(hopen_qball x r).measure_pos μ ⟨x, PaperLib.CoifmanWeiss.mem_qball_self hd_qm hr⟩,
      measure_lt_top μ _⟩,
    fun x r hr ↦ ?_⟩
  rw [hmeas_qball, hmeas_qball]
  by_cases hr2 : r ≤ r₀ / 2
  · have hcoeff : c₂ * (2 * r) ^ n ≤ C_d * (c₁ * r ^ n) := by
      have h2 : c₂ * (2 : ℝ) ^ n ≤ C_d * c₁ :=
        (div_le_iff₀ hc₁_pos).mp ((le_max_left _ _).trans (le_max_right _ _))
      calc c₂ * (2 * r) ^ n = (c₂ * (2 : ℝ) ^ n) * r ^ n := by rw [mul_pow]; ring
        _ ≤ (C_d * c₁) * r ^ n := mul_le_mul_of_nonneg_right h2 (pow_nonneg hr.le n)
        _ = C_d * (c₁ * r ^ n) := by ring
    calc μ {g : G | ρ g < 2 * r} ≤ ENNReal.ofReal (c₂ * (2 * r) ^ n) :=
          (hloc (2 * r) ⟨by positivity, by linarith⟩).2
      _ ≤ ENNReal.ofReal C_d * ENNReal.ofReal (c₁ * r ^ n) :=
          (ENNReal.ofReal_le_ofReal hcoeff).trans_eq (ENNReal.ofReal_mul hCd_pos.le)
      _ ≤ ENNReal.ofReal C_d * μ {g : G | ρ g < r} :=
          mul_le_mul_right (hloc r ⟨hr, by linarith⟩).1 _
  · push Not at hr2
    have h1_le : (1 : ℝ) ≤ C_d * (c₁ * (r₀ / 2) ^ n) := by
      have hp : 0 < c₁ * (r₀ / 2) ^ n := by positivity
      calc (1 : ℝ) = (c₁ * (r₀ / 2) ^ n)⁻¹ * (c₁ * (r₀ / 2) ^ n) := (inv_mul_cancel₀ hp.ne').symm
        _ ≤ C_d * (c₁ * (r₀ / 2) ^ n) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hp.le
    calc μ {g : G | ρ g < 2 * r} ≤ ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_one, ← measure_univ (μ := μ)]; exact measure_mono (subset_univ _)
      _ ≤ ENNReal.ofReal C_d * ENNReal.ofReal (c₁ * (r₀ / 2) ^ n) :=
          (ENNReal.ofReal_le_ofReal h1_le).trans_eq (ENNReal.ofReal_mul hCd_pos.le)
      _ ≤ ENNReal.ofReal C_d * μ {g : G | ρ g < r₀ / 2} :=
          mul_le_mul_right (hloc (r₀ / 2) ⟨half_pos hr₀_pos, half_le_self hr₀_pos.le⟩).1 _
      _ ≤ ENNReal.ofReal C_d * μ {g : G | ρ g < r} :=
          mul_le_mul_right (measure_mono fun g hg ↦ lt_trans hg hr2) _

end AbstractAhlforsConsequences

end LieGroup

namespace TauCeti.IrrepModel

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

include E in
variable (E) in
/-- **Local $n$-dimensional Ahlfors regularity for `traceDist`**: on a compact Hausdorff smooth Lie
group `G` modeled on an $n$-dimensional real normed space `E`, every jointly faithful finite
unitary family `Δ` satisfies `c₁ * r ^ n ≤ haarProb G {x | traceDist Δ x < r} ≤ c₂ * r ^ n` for
all `r ∈ (0, r₀]`. -/
theorem exists_local_ahlfors_traceDist {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) :
    ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * r ^ Module.finrank ℝ E) ≤
        TauCeti.haarProb G {x : G | traceDist Δ x < r} ∧
      TauCeti.haarProb G {x : G | traceDist Δ x < r} ≤
        ENNReal.ofReal (c₂ * r ^ Module.finrank ℝ E) :=
  LieGroup.exists_local_ahlfors_of_biLipschitz_gauge (G := G) (E := E)
    (continuous_traceDist Δ) (traceDist_nonneg Δ) (traceDist_eq_zero_iff hΔ)
    (exists_local_biLipschitz_traceDist hΔ)

include E in
variable (E) in
/-- **Global polynomial volume upper bound for `traceDist`**: for every `s > 0`,
`TauCeti.haarProb G {x | traceDist Δ x < s} ≤ ENNReal.ofReal (C_vol * s ^ finrank ℝ E)`. -/
theorem exists_global_volume_bound_traceDist {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) :
    ∃ C_vol > 0, ∀ s > 0,
      TauCeti.haarProb G {x : G | traceDist Δ x < s} ≤
        ENNReal.ofReal (C_vol * s ^ Module.finrank ℝ E) := by
  obtain ⟨r₀, hr₀, _, _, c₂, hc₂, hloc⟩ := exists_local_ahlfors_traceDist E hΔ
  exact LieGroup.exists_global_volume_bound_of_local_ahlfors (TauCeti.haarProb G)
    ⟨r₀, hr₀, c₂, hc₂, fun r hr ↦ (hloc r hr).2⟩

include E in
variable (E) in
/-- **Coifman–Weiss doubling metric measure space structure for `traceMetricDist`**: on a compact
Hausdorff smooth Lie group `G` modeled on finite-dimensional `E`, `(G, traceMetricDist Δ,
TauCeti.haarProb G)` is a doubling metric measure space (`K = 1`). -/
theorem exists_isDoublingQuasiMetricMeasure_traceMetricDist {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) :
    ∃ C_d ≥ 1,
      PaperLib.CoifmanWeiss.IsDoublingQuasiMetricMeasure (traceMetricDist Δ) 1
        (TauCeti.haarProb G) C_d := by
  obtain ⟨C_d, hCd, hdoub⟩ := LieGroup.exists_isDoublingQuasiMetricMeasure_of_local_ahlfors
    (G := G) (n := Module.finrank ℝ E) (K := 1) le_rfl (continuous_traceDist Δ)
    (traceDist_nonneg Δ) (traceDist_eq_zero_iff hΔ) (traceDist_inv Δ)
    (fun g₁ g₂ ↦ by simpa only [one_mul] using traceDist_mul_le Δ g₁ g₂)
    (exists_local_ahlfors_traceDist E hΔ)
  have hd_eq : (fun x y : G ↦ traceDist Δ (y⁻¹ * x)) = traceMetricDist Δ := by
    ext x y; rw [traceMetricDist_apply, ← traceDist_inv Δ (y⁻¹ * x), mul_inv_rev, inv_inv]
  exact ⟨C_d, hCd, hd_eq ▸ hdoub⟩

include E in
variable (E) in
/-- **Global metric doubling for `traceMetricDist`**: there exists `C_dbl > 0` such that
`haarProb G {y | traceMetricDist Δ x y < 2 * r} ≤ ENNReal.ofReal C_dbl * haarProb G {y |
traceMetricDist Δ x y < r}` for all `x : G` and `r > 0`. -/
theorem exists_doubling_traceMetricDist {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) :
    ∃ C_dbl > 0, ∀ x : G, ∀ r > 0,
      TauCeti.haarProb G {y : G | traceMetricDist Δ x y < 2 * r} ≤
        ENNReal.ofReal C_dbl * TauCeti.haarProb G {y : G | traceMetricDist Δ x y < r} := by
  obtain ⟨C_d, hCd, hdoub⟩ := exists_isDoublingQuasiMetricMeasure_traceMetricDist E hΔ
  exact ⟨C_d, zero_lt_one.trans_le hCd, fun x r hr ↦ hdoub.measure_qball_two_mul_le x hr⟩

end TauCeti.IrrepModel

end LocalHaarLebesgueAndAhlfors

/-! ### 2. Domain-Authentic Witnesses -/

section AhlforsWitnesses

namespace TauCeti

/-- Positive witness: `Circle` ($n = 1$) with its standard character family satisfies local
$1$-dimensional Ahlfors regularity for `TauCeti.haarProb Circle`. -/
theorem IrrepModel.exists_local_ahlfors_circle {mC : MeasurableSpace Circle}
    [@BorelSpace Circle _ mC] :
    ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * r) ≤
        TauCeti.haarProb Circle
          {x : Circle | IrrepModel.traceDist (fun _ : Fin 1 ↦ circleZPowIrrepModel 1) x < r} ∧
      TauCeti.haarProb Circle
          {x : Circle | IrrepModel.traceDist (fun _ : Fin 1 ↦ circleZPowIrrepModel 1) x < r} ≤
        ENNReal.ofReal (c₂ * r) := by
  let _ : MeasurableSpace Circle := mC
  obtain ⟨r₀, hr₀, c₁, hc₁, c₂, hc₂, hloc⟩ :=
    IrrepModel.exists_local_ahlfors_traceDist (G := Circle) (EuclideanSpace ℝ (Fin 1))
      IrrepModel.isJointlyFaithful_circle_id
  refine ⟨r₀, hr₀, c₁, hc₁, c₂, hc₂, fun r hr ↦ ?_⟩
  simpa only [finrank_euclideanSpace_fin, pow_one] using hloc r hr

/-- Positive witness: `Circle` with its standard trace metric and `TauCeti.haarProb Circle` is a
Coifman–Weiss doubling metric measure space (`K = 1`). -/
theorem IrrepModel.exists_isDoublingQuasiMetricMeasure_circle {mC : MeasurableSpace Circle}
    [@BorelSpace Circle _ mC] :
    ∃ C_d ≥ 1,
      PaperLib.CoifmanWeiss.IsDoublingQuasiMetricMeasure
        (IrrepModel.traceMetricDist (fun _ : Fin 1 ↦ circleZPowIrrepModel 1)) 1
        (TauCeti.haarProb Circle) C_d := by
  let _ : MeasurableSpace Circle := mC
  exact IrrepModel.exists_isDoublingQuasiMetricMeasure_traceMetricDist (G := Circle)
    (EuclideanSpace ℝ (Fin 1)) IrrepModel.isJointlyFaithful_circle_id

/-- Negative witness: on the nontrivial $0$-dimensional compact discrete group
`Multiplicative (ZMod 2)`, no gauge `ρ` vanishing at `1` satisfies an $n$-dimensional Ahlfors upper
bound for any `n ≥ 1`, because `haarProb {1} = 1 / 2 > 0`. -/
theorem not_exists_pos_dim_ahlfors_upper_zmod2
    {mZ : MeasurableSpace (Multiplicative (ZMod 2))} [@BorelSpace (Multiplicative (ZMod 2)) _ mZ]
    {n : ℕ} (hn : 0 < n) {ρ : Multiplicative (ZMod 2) → ℝ} (hρ1 : ρ 1 = 0) :
    ¬ ∃ r₀ > 0, ∃ c₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      TauCeti.haarProb (Multiplicative (ZMod 2)) {x | ρ x < r} ≤ ENNReal.ofReal (c₂ * r ^ n) := by
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := mZ
  rintro ⟨r₀, hr₀, c₂, hc₂, hbd⟩
  have h1_pos : (0 : ℝ) < (TauCeti.haarProb (Multiplicative (ZMod 2)) {1}).toReal :=
    ENNReal.toReal_pos ((isOpen_discrete _).measure_pos _ ⟨1, rfl⟩).ne' (measure_lt_top _ _).ne
  set p : ℝ := (TauCeti.haarProb (Multiplicative (ZMod 2)) {1}).toReal
  let r : ℝ := min r₀ (min (1 / 2) (p / (2 * c₂)))
  have hr_pos : 0 < r := lt_min hr₀ (lt_min (by norm_num) (by positivity))
  have hr_le1 : r ≤ 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num)
  have hr_lt_p : c₂ * r ^ n < p := by
    have hpow : r ^ n ≤ r := (pow_le_pow_of_le_one hr_pos.le hr_le1 hn).trans_eq (pow_one r)
    calc c₂ * r ^ n ≤ c₂ * r := mul_le_mul_of_nonneg_left hpow hc₂.le
      _ ≤ c₂ * (p / (2 * c₂)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc₂.le
      _ = p / 2 := by field_simp
      _ < p := half_lt_self h1_pos
  have hmem : (1 : Multiplicative (ZMod 2)) ∈ {x | ρ x < r} := by simpa [hρ1] using hr_pos
  have hle_meas : TauCeti.haarProb (Multiplicative (ZMod 2)) {1} ≤ ENNReal.ofReal (c₂ * r ^ n) :=
    (measure_mono (singleton_subset_iff.mpr hmem)).trans (hbd r ⟨hr_pos, min_le_left _ _⟩)
  rw [← ENNReal.ofReal_toReal (measure_lt_top _ _).ne] at hle_meas
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_meas]

end TauCeti

end AhlforsWitnesses
