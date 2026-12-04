module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceChartMeasure

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Chart Surface Measure Identification and Slobodeckij Pullback Bounds

This module identifies the abstract Gauss--Green boundary measure and outward normal on any
$C^{2,0}$ boundary graph chart with the explicit graph pushforward measure `chartGraphMeasure`,
compares `chartGraphMeasure` and the global Gauss--Green boundary measure against
`frontierSurfaceMeasure`, and establishes quantitative $H^{1/2}(\mathbb{R}^2)$ pullback bounds for
localized boundary Slobodeckij data.

## Main declarations

* `MeasureTheory.boundaryMeasure_restrict_eq_chartGraphMeasure`: on a $C^{2,0}$ graph chart
  cylinder $U_C$, `D.boundaryMeasure.restrict U_C = chartGraphMeasure C r₀` and
  `D.outwardNormal` agrees almost everywhere with `nsChartOutNormal C`.
* `MeasureTheory.hausdorff2Factor`: the positive finite conversion factor between two-dimensional
  Lebesgue volume and raw two-dimensional Hausdorff measure $\mu\mathrm{H}[2]$.
* `MeasureTheory.map_chartGraphMap_volume_le_frontierSurfaceMeasure`,
  `MeasureTheory.chartGraphMeasure_le_frontierSurfaceMeasure`,
  `MeasureTheory.exists_boundaryMeasure_le_smul_frontierSurfaceMeasure`: local and global
  domination of the graph and Gauss--Green surface measures by `frontierSurfaceMeasure`.
* `MeasureTheory.exists_chartPullback_slobodeckij_bound`: quantitative $H^{1/2}(\mathbb{R}^2)$
  norm bound for `y' ↦ ζ y' * η (chartGraphMap C y')` in terms of
  `boundarySlobodeckijNorm (1 / 2) 2 Ω η`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-- The chart unflatten map `chartUnflatten C` carries open sets to open sets whenever
`C.profile` is continuous. -/
theorem isOpen_chartUnflatten_image (C : BoundaryGraphChart 3) (hcont : Continuous C.profile)
    {s : Set Euclid3} (hs : IsOpen s) : IsOpen (chartUnflatten C '' s) := by
  have huf : Continuous (chartUnflatten C) := by
    rw [chartUnflatten_def]
    simp_rw [BoundaryGraphChart.fromCoord_apply]
    exact continuous_const.add
      (C.rotation.symm.continuous.comp
        (continuous_id.add ((hcont.comp tangentialCoordL.continuous).smul continuous_const)))
  have hfl : Continuous (chartFlatten C) := by
    have hto : Continuous C.toCoord := by
      rw [BoundaryGraphChart.toCoord_def]
      exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
    rw [chartFlatten_def]
    exact hto.sub ((hcont.comp (tangentialCoordL.continuous.comp hto)).smul continuous_const)
  let e : Euclid3 ≃ₜ Euclid3 :=
    { toFun := chartUnflatten C
      invFun := chartFlatten C
      left_inv := chartFlatten_chartUnflatten C
      right_inv := chartUnflatten_chartFlatten C
      continuous_toFun := huf
      continuous_invFun := hfl }
  exact e.isOpenMap _ hs

private lemma continuous_chartGraphMap (C : BoundaryGraphChart 3) (hcont : Continuous C.profile) :
    Continuous (chartGraphMap C) := by
  rw [chartGraphMap_def]
  have hfrom : Continuous C.fromCoord := by
    rw [BoundaryGraphChart.fromCoord_def]
    exact continuous_const.add C.rotation.symm.continuous
  refine hfrom.comp ?_
  have heq : (fun y' : NsEuc2 ↦ @euclideanSplitJoin 3 y' (C.profile y')) =
      fun y' ↦ nsSplit3Equiv.symm (WithLp.toLp 2 (C.profile y', y')) := rfl
  rw [heq]
  exact nsSplit3Equiv.symm.continuous.comp
    ((WithLp.homeomorphProd 2 ℝ NsEuc2).symm.continuous.comp
      (hcont.prodMk continuous_id))

section MeasureIdentification

/-- Two finite Borel measures on $\mathbb{R}^3$ whose integrals coincide against all
$[0, 1]$-valued smooth functions compactly supported in an open set $U$ agree on $U$. -/
private lemma measure_restrict_eq_of_integral_contDiff_eq {U : Set Euclid3} (hU : IsOpen U)
    {μ₁ μ₂ : Measure Euclid3} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (heq : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      range φ ⊆ Icc 0 1 → ∫ x, φ x ∂μ₁ = ∫ x, φ x ∂μ₂) :
    μ₁.restrict U = μ₂.restrict U := by
  have hpi : IsPiSystem {s : Set Euclid3 | IsOpen s} := by
    rintro s (hs : IsOpen s) t (ht : IsOpen t) _; exact hs.inter ht
  have hgen : (inferInstance : MeasurableSpace Euclid3) =
      MeasurableSpace.generateFrom {s : Set Euclid3 | IsOpen s} :=
    BorelSpace.measurable_eq
  have hopen : ∀ W : Set Euclid3, IsOpen W → (μ₁.restrict U) W = (μ₂.restrict U) W := by
    intro W hW
    set V : Set Euclid3 := W ∩ U
    have hV : IsOpen V := hW.inter hU
    rw [Measure.restrict_apply hW.measurableSet, Measure.restrict_apply hW.measurableSet]
    have hexh : ∃ K : ℕ → Set Euclid3,
        (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ V) ∧ ∀ x ∈ V, ∃ k, x ∈ K k := by
      by_cases hVc : Vᶜ.Nonempty
      · refine ⟨fun k ↦ closedBall (0 : Euclid3) (k : ℝ) ∩
            {x | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist x Vᶜ},
            fun k ↦ ?_, fun k x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hcl : IsClosed {x : Euclid3 | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist x Vᶜ} :=
            isClosed_le continuous_const (Metric.continuous_infDist_pt Vᶜ)
          exact (isCompact_closedBall (0 : Euclid3) (k : ℝ)).of_isClosed_subset
            (isClosed_closedBall.inter hcl) inter_subset_left
        · by_contra hnot
          have h0 : Metric.infDist x Vᶜ = 0 := Metric.infDist_zero_of_mem hnot
          have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          have hle : ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist x Vᶜ := hx.2
          linarith
        · have hpos : 0 < Metric.infDist x Vᶜ :=
            (hV.isClosed_compl.notMem_iff_infDist_pos hVc).mp (not_not.mpr hx)
          obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ (Metric.infDist x Vᶜ)⁻¹)
          refine ⟨k, ?_, ?_⟩
          · rw [mem_closedBall_zero_iff]
            exact (le_max_left _ _).trans hk.le
          · have h1 : (Metric.infDist x Vᶜ)⁻¹ < (k : ℝ) + 1 := by
              linarith [le_max_right ‖x‖ (Metric.infDist x Vᶜ)⁻¹]
            exact ((inv_lt_comm₀ hpos (by positivity)).mp h1).le
      · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hVc
        refine ⟨fun k ↦ closedBall (0 : Euclid3) (k : ℝ),
          fun k ↦ isCompact_closedBall 0 (k : ℝ), fun k _ _ ↦ by simp [hVc], fun x _ ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
        exact ⟨k, by rw [mem_closedBall_zero_iff]; exact hk.le⟩
    rcases hexh with ⟨K, hKcpt, hKsub, hKcov⟩
    choose ψ hψ_cd hψ_rng hψ_one hψ_supp hψ_tsupp using
      fun k ↦ (hKcpt k).exists_contDiff_cutoff hV (hKsub k)
    let Φ : ℕ → Euclid3 → ℝ := fun n x ↦ 1 - ∏ k ∈ Finset.range (n + 1), (1 - ψ k x)
    have hΦ_cd : ∀ n, ContDiff ℝ ∞ (Φ n) := fun n ↦ by
      have hprod : ∀ m, ContDiff ℝ ∞ (fun x ↦ ∏ k ∈ Finset.range m, (1 - ψ k x)) :=
        Nat.rec contDiff_const fun k ih ↦ by
          simpa only [Finset.prod_range_succ] using ih.mul (contDiff_const.sub (hψ_cd k))
      exact contDiff_const.sub (hprod (n + 1))
    have hΦ_rng : ∀ n x, Φ n x ∈ Icc (0 : ℝ) 1 := fun n x ↦ by
      have hfac : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 - ψ k x ∧ 1 - ψ k x ≤ 1 := fun k _ ↦ by
        have hm := hψ_rng k (mem_range_self x)
        exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
      have hp01 : 0 ≤ ∏ k ∈ Finset.range (n + 1), (1 - ψ k x) ∧
          ∏ k ∈ Finset.range (n + 1), (1 - ψ k x) ≤ 1 :=
        Finset.prod_induction (p := fun y : ℝ ↦ 0 ≤ y ∧ y ≤ 1) _
          (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩)
          ⟨zero_le_one, le_rfl⟩ hfac
      exact ⟨by simp [Φ]; linarith [hp01.2], by simp [Φ]; linarith [hp01.1]⟩
    have hΦ_supp_tsupp : ∀ n, HasCompactSupport (Φ n) ∧ tsupport (Φ n) ⊆ V := fun n ↦ by
      let S : Set Euclid3 := ⋃ k ∈ Finset.range (n + 1), tsupport (ψ k)
      have hScpt : IsCompact S :=
        (Finset.range (n + 1)).isCompact_biUnion fun k _ ↦ (hψ_supp k).isCompact
      have hSsub : S ⊆ V := iUnion₂_subset fun k _ ↦ hψ_tsupp k
      have hsub : Function.support (Φ n) ⊆ S := by
        intro x hx; by_contra hnot; apply hx
        have h1 : ∀ k ∈ Finset.range (n + 1), 1 - ψ k x = 1 := fun k hk ↦ by
          have hnk : x ∉ tsupport (ψ k) := fun hm ↦ hnot (mem_biUnion hk hm)
          rw [image_eq_zero_of_notMem_tsupport hnk, sub_zero]
        simp [Φ, Finset.prod_eq_one h1]
      exact ⟨HasCompactSupport.of_support_subset_isCompact hScpt hsub,
        (closure_minimal hsub hScpt.isClosed).trans hSsub⟩
    have hΦ_eq : ∀ n, ∫ x, Φ n x ∂μ₁ = ∫ x, Φ n x ∂μ₂ := fun n ↦
      heq (Φ n) (hΦ_cd n) (hΦ_supp_tsupp n).1
        ((hΦ_supp_tsupp n).2.trans inter_subset_right) (range_subset_iff.mpr (hΦ_rng n))
    have hΦ_lim : ∀ x : Euclid3,
        Tendsto (fun n ↦ Φ n x) atTop (𝓝 (V.indicator (1 : Euclid3 → ℝ) x)) := fun x ↦ by
      by_cases hx : x ∈ V
      · rw [indicator_of_mem hx, Pi.one_apply]
        obtain ⟨k₀, hk₀⟩ := hKcov x hx
        have hψ1 : ψ k₀ x = 1 := interior_subset (hψ_one k₀ hk₀)
        refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun n hn ↦ ?_
        have hprod0 : ∏ k ∈ Finset.range (n + 1), (1 - ψ k x) = 0 :=
          Finset.prod_eq_zero (i := k₀) (Finset.mem_range.mpr (by omega)) (by rw [hψ1, sub_self])
        simp [Φ, hprod0]
      · rw [indicator_of_notMem hx]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        have h1 : ∀ k ∈ Finset.range (n + 1), 1 - ψ k x = 1 := fun k _ ↦ by
          have hnk : x ∉ tsupport (ψ k) := fun hm ↦ hx (hψ_tsupp k hm)
          rw [image_eq_zero_of_notMem_tsupport hnk, sub_zero]
        simp [Φ, Finset.prod_eq_one h1]
    have hlim : ∀ (μ : Measure Euclid3) [IsFiniteMeasure μ],
        Tendsto (fun n ↦ ∫ x, Φ n x ∂μ) atTop
          (𝓝 (∫ x, V.indicator (1 : Euclid3 → ℝ) x ∂μ)) := fun μ _ ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hΦ_cd n).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_rng n x).1]; exact (hΦ_rng n x).2)
        (Eventually.of_forall hΦ_lim)
    have hlim1 := hlim μ₁
    simp_rw [hΦ_eq] at hlim1
    have hint_eq := tendsto_nhds_unique hlim1 (hlim μ₂)
    rw [integral_indicator_one hV.measurableSet, integral_indicator_one hV.measurableSet] at hint_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ V) (measure_ne_top μ₂ V)).mp hint_eq
  exact ext_of_generate_finite {s : Set Euclid3 | IsOpen s} hgen hpi
    (fun W hW ↦ hopen W hW) (hopen univ isOpen_univ)

/-- If an integrable function `g` on a finite Borel measure `σ` integrates to `0` against every
$[0, 1]$-valued smooth function compactly supported in an open set $U$, then `g = 0`
`σ`-almost everywhere on $U$. -/
private lemma ae_eq_zero_of_integral_mul_contDiff_eq_zero {U : Set Euclid3} (hU : IsOpen U)
    {σ : Measure Euclid3} {g : Euclid3 → ℝ} (hg : Integrable g σ)
    (heq : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      range φ ⊆ Icc 0 1 → ∫ x, φ x * g x ∂σ = 0) :
    ∀ᵐ x ∂σ.restrict U, g x = 0 := by
  let g₀ : Euclid3 → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_ae : g =ᵐ[σ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ σ := hg.congr hg₀_ae
  let gpos : Euclid3 → ℝ := fun x ↦ max (g₀ x) 0
  let gneg : Euclid3 → ℝ := fun x ↦ max (-g₀ x) 0
  have hgpos_m : Measurable gpos := hg₀_meas.max measurable_const
  have hgneg_m : Measurable gneg := hg₀_meas.neg.max measurable_const
  have hgpos_int : Integrable gpos σ := hg₀_int.pos_part
  have hgneg_int : Integrable gneg σ := hg₀_int.neg.pos_part
  let μpos : Measure Euclid3 := σ.withDensity (fun x ↦ ENNReal.ofReal (gpos x))
  let μneg : Measure Euclid3 := σ.withDensity (fun x ↦ ENNReal.ofReal (gneg x))
  have hfin_wd : ∀ {f : Euclid3 → ℝ}, (∀ x, 0 ≤ f x) → Integrable f σ →
      IsFiniteMeasure (σ.withDensity fun x ↦ ENNReal.ofReal (f x)) := fun hnn hint ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hint.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x)]⟩
  have hfin_pos : IsFiniteMeasure μpos := hfin_wd (fun _ ↦ le_max_right _ _) hgpos_int
  have hfin_neg : IsFiniteMeasure μneg := hfin_wd (fun _ ↦ le_max_right _ _) hgneg_int
  have hμ_eq : μpos.restrict U = μneg.restrict U := by
    refine measure_restrict_eq_of_integral_contDiff_eq hU fun φ hφ hφs hφsub hφrng ↦ ?_
    have hφ_bd : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφrng (mem_range_self x)).1]
      exact (hφrng (mem_range_self x)).2
    have hmul_int : ∀ {f : Euclid3 → ℝ}, Integrable f σ →
        Integrable (fun x ↦ φ x * f x) σ := fun hint ↦
      hint.norm.mono' (hφ.continuous.aestronglyMeasurable.mul hint.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hφ_bd x))
    have hint_wd : ∀ {f : Euclid3 → ℝ}, Measurable f → (∀ x, 0 ≤ f x) →
        ∫ x, φ x ∂(σ.withDensity fun x ↦ ENNReal.ofReal (f x)) =
          ∫ x, φ x * f x ∂σ := fun hm hnn ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul, mul_comm]
    have h1 := hint_wd hgpos_m (fun _ ↦ le_max_right _ _)
    have h2 := hint_wd hgneg_m (fun _ ↦ le_max_right _ _)
    have hsub : ∫ x, φ x * gpos x ∂σ - ∫ x, φ x * gneg x ∂σ = 0 := by
      rw [← integral_sub (hmul_int hgpos_int) (hmul_int hgneg_int)]
      have hcongr : (fun x ↦ φ x * gpos x - φ x * gneg x) =ᵐ[σ] fun x ↦ φ x * g x := by
        filter_upwards [hg₀_ae] with x hx
        rw [hx]; simp only [gpos, gneg]
        rcases le_total (g₀ x) 0 with hle | hge
        · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
        · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
      rw [integral_congr_ae hcongr, heq φ hφ hφs hφsub hφrng]
    linarith
  have hSpos_meas : MeasurableSet (U ∩ {x | 0 < g₀ x}) :=
    hU.measurableSet.inter (measurableSet_lt measurable_const hg₀_meas)
  have hSneg_meas : MeasurableSet (U ∩ {x | g₀ x < 0}) :=
    hU.measurableSet.inter (measurableSet_lt hg₀_meas measurable_const)
  have hSpos_zero : σ (U ∩ {x | 0 < g₀ x}) = 0 := by
    have h0 : μpos (U ∩ {x | 0 < g₀ x}) = 0 := by
      have h1 : (μpos.restrict U) (U ∩ {x | 0 < g₀ x}) =
          (μneg.restrict U) (U ∩ {x | 0 < g₀ x}) := congrFun (congrArg DFunLike.coe hμ_eq) _
      rw [Measure.restrict_apply hSpos_meas, Measure.restrict_apply hSpos_meas,
        inter_right_comm, inter_self] at h1
      rw [h1, withDensity_apply _ hSpos_meas]
      refine setLIntegral_eq_zero hSpos_meas fun x hx ↦ ?_
      have hx2 : 0 < g₀ x := hx.2
      simp [gneg, max_eq_right (neg_nonpos.mpr hx2.le)]
    rw [withDensity_apply _ hSpos_meas, lintegral_eq_zero_iff hgpos_m.ennreal_ofReal] at h0
    have hae : ∀ᵐ x ∂σ.restrict (U ∩ {x | 0 < g₀ x}), False := by
      filter_upwards [h0, ae_restrict_mem hSpos_meas] with x hx0 hxm
      exact (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hxm.2 (le_max_left _ _))).ne' hx0
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hae
  have hSneg_zero : σ (U ∩ {x | g₀ x < 0}) = 0 := by
    have h0 : μneg (U ∩ {x | g₀ x < 0}) = 0 := by
      have h1 : (μpos.restrict U) (U ∩ {x | g₀ x < 0}) =
          (μneg.restrict U) (U ∩ {x | g₀ x < 0}) := congrFun (congrArg DFunLike.coe hμ_eq) _
      rw [Measure.restrict_apply hSneg_meas, Measure.restrict_apply hSneg_meas,
        inter_right_comm, inter_self] at h1
      rw [← h1, withDensity_apply _ hSneg_meas]
      refine setLIntegral_eq_zero hSneg_meas fun x hx ↦ ?_
      have hx2 : g₀ x < 0 := hx.2
      simp [gpos, max_eq_right hx2.le]
    rw [withDensity_apply _ hSneg_meas, lintegral_eq_zero_iff hgneg_m.ennreal_ofReal] at h0
    have hae : ∀ᵐ x ∂σ.restrict (U ∩ {x | g₀ x < 0}), False := by
      filter_upwards [h0, ae_restrict_mem hSneg_meas] with x hx0 hxm
      exact (ENNReal.ofReal_pos.mpr
        (lt_of_lt_of_le (neg_pos.mpr hxm.2) (le_max_left _ _))).ne' hx0
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hae
  have hg₀_zero_U : ∀ᵐ x ∂σ.restrict U, g₀ x = 0 := by
    rw [ae_restrict_iff' hU.measurableSet]
    have hne_zero : σ (U ∩ {x | g₀ x ≠ 0}) = 0 := by
      have hsub : U ∩ {x | g₀ x ≠ 0} ⊆ (U ∩ {x | 0 < g₀ x}) ∪ (U ∩ {x | g₀ x < 0}) := by
        rintro x ⟨hxU, hxne⟩
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · exact Or.inr ⟨hxU, hlt⟩
        · exact Or.inl ⟨hxU, hgt⟩
      exact measure_mono_null hsub (measure_union_null hSpos_zero hSneg_zero)
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ by push Not at hx; exact hx) hne_zero
  filter_upwards [ae_restrict_of_ae hg₀_ae, hg₀_zero_U] with x hx1 hx2
  rw [hx1, hx2]

/-- On any $C^{2,0}$ boundary graph chart cylinder $U_C = \Phi_C(\text{flatCylinder } r_0)$, the
restriction of any Gauss--Green boundary measure `D.boundaryMeasure` coincides with the explicit
graph surface measure `chartGraphMeasure C r₀`, and `D.outwardNormal` agrees almost everywhere
with `nsChartOutNormal C (tangentialCoord (C.toCoord x))`. -/
theorem boundaryMeasure_restrict_eq_chartGraphMeasure {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {D : GaussGreenBundle 3} (hD : IsGaussGreenBoundaryDomain Ω D)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (C : BoundaryGraphChart 3)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 2 C.profile)
    (hbd : ∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    D.boundaryMeasure.restrict (chartUnflatten C '' flatCylinder r₀) = chartGraphMeasure C r₀ ∧
      ∀ᵐ x ∂(D.boundaryMeasure.restrict (chartUnflatten C '' flatCylinder r₀)),
        D.outwardNormal x = nsChartOutNormal C (tangentialCoord (C.toCoord x)) := by
  have ⟨hψ_diff, hψ_bd, _⟩ := fderiv_bounds_of_c20 hM hcd hbd
  have hlip := lipschitzWith_of_fderiv_bound hM hψ_diff hψ_bd
  set U_C : Set Euclid3 := chartUnflatten C '' flatCylinder r₀
  have hUC_open : IsOpen U_C :=
    isOpen_chartUnflatten_image C hψ_diff.continuous (isOpen_flatCylinder r₀)
  rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨_, _, _, hDfin, hDcompl, hDmeas, hDnorm, hDgg⟩
  let μ₁ : Measure Euclid3 := D.boundaryMeasure.restrict U_C
  let μ₂ : Measure Euclid3 := chartGraphMeasure C r₀
  have hμ₁_fin : IsFiniteMeasure μ₁ := inferInstance
  have hgraph_cont : Continuous (chartGraphMap C) := continuous_chartGraphMap C hψ_diff.continuous
  have hgrad : Continuous (gradient C.profile) := by
    have : gradient C.profile = fun y' ↦ (InnerProductSpace.toDual ℝ NsEuc2).symm
        (fderiv ℝ C.profile y') := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ NsEuc2).symm.continuous.comp
      (hcd.continuous_fderiv (by norm_num))
  have hJ_cont : Continuous (chartSurfaceJacobian C) := by
    rw [chartSurfaceJacobian_def]
    exact Real.continuous_sqrt.comp (continuous_const.add (hgrad.norm.pow 2))
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by
    dsimp only [μ₂]
    rw [chartGraphMeasure_def, Measure.map_apply hgraph_cont.measurable MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ y' in ball (0 : NsEuc2) r₀, ENNReal.ofReal (chartSurfaceJacobian C y') ≤
        ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) * volume (ball (0 : NsEuc2) r₀) := by
      calc ∫⁻ y' in ball (0 : NsEuc2) r₀, ENNReal.ofReal (chartSurfaceJacobian C y')
        _ ≤ ∫⁻ _ in ball (0 : NsEuc2) r₀, ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) :=
            lintegral_mono fun y' ↦ ENNReal.ofReal_le_ofReal (chartSurfaceJacobian_le C hψ_bd y')
        _ = ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) * volume (ball (0 : NsEuc2) r₀) := by
            rw [setLIntegral_const]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)⟩
  have hμ₁_fr : μ₁ (frontier Ω)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq hDcompl) bot_le
  have hμ₂_null : ∀ {S : Set Euclid3}, MeasurableSet S →
      (∀ y' ∈ ball (0 : NsEuc2) r₀, chartGraphMap C y' ∉ S) → μ₂ S = 0 := fun {S} hS hnot ↦ by
    dsimp only [μ₂]
    rw [chartGraphMeasure_def, Measure.map_apply hgraph_cont.measurable hS,
      withDensity_apply _ (hgraph_cont.measurable hS),
      Measure.restrict_restrict (hgraph_cont.measurable hS)]
    have hempty : chartGraphMap C ⁻¹' S ∩ ball (0 : NsEuc2) r₀ = ∅ := by
      ext y'; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      exact fun hmem hy' ↦ hnot y' hy' hmem
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  have hμ₂_fr : μ₂ (frontier Ω)ᶜ = 0 := hμ₂_null isClosed_frontier.measurableSet.compl fun y' hy' ↦
    not_not.mpr (C.graphPoint_mem_frontier (by omega) hr₀ hM h0 hlip hmatch
      (mem_ball_zero_iff.mp hy'))
  have hμ₂_UC : μ₂ U_Cᶜ = 0 := hμ₂_null hUC_open.measurableSet.compl fun y' hy' ↦
    not_not.mpr ⟨@euclideanSplitJoin 3 y' 0, by
      rw [mem_flatCylinder]; simp [mem_ball_zero_iff.mp hy', hr₀],
      chartUnflatten_splitJoin_zero C y'⟩
  let σ : Measure Euclid3 := μ₁ + μ₂
  have hσ_fin : IsFiniteMeasure σ := inferInstance
  have hμ₁_ac : μ₁ ≪ σ := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hμ₂_ac : μ₂ ≪ σ := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hσ_fr : σ (frontier Ω)ᶜ = 0 := by simp [σ, hμ₁_fr, hμ₂_fr]
  have hσ_UC : σ U_Cᶜ = 0 := by
    have hμ₁_UC : μ₁ U_Cᶜ = 0 := by
      rw [Measure.restrict_apply hUC_open.measurableSet.compl, compl_inter_self, measure_empty]
    simp [σ, hμ₁_UC, hμ₂_UC]
  have hσ_restrict : σ.restrict U_C = σ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ_UC)
  let Next : Euclid3 → Euclid3 := fun x ↦ nsChartOutNormal C (tangentialCoord (C.toCoord x))
  have hNext_cont : Continuous Next := by
    have hN : Continuous (nsChartOutNormal C) := by
      rw [chartOutwardNormal_def]
      have hvec : Continuous (fun y' : NsEuc2 ↦
          @euclideanSplitJoin 3 (gradient C.profile y') (-1)) := by
        have : (fun y' : NsEuc2 ↦ @euclideanSplitJoin 3 (gradient C.profile y') (-1)) =
            fun y' ↦ nsSplit3Equiv.symm (WithLp.toLp 2 (-1, gradient C.profile y')) := rfl
        rw [this]
        exact nsSplit3Equiv.symm.continuous.comp
          ((WithLp.homeomorphProd 2 ℝ NsEuc2).symm.continuous.comp
            (continuous_const.prodMk hgrad))
      exact C.rotation.symm.continuous.comp
        ((hJ_cont.inv₀ fun y' ↦ (chartSurfaceJacobian_pos C y').ne').smul hvec)
    have hto : Continuous C.toCoord := by
      rw [BoundaryGraphChart.toCoord_def]
      exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
    exact hN.comp (tangentialCoordL.continuous.comp hto)
  have hNext_norm : ∀ x : Euclid3, ‖Next x‖ = 1 := fun x ↦ norm_nsChartOutNormal C _
  have hNext_graph : ∀ y' : NsEuc2, Next (chartGraphMap C y') = nsChartOutNormal C y' := by
    intro y'; simp [Next, chartGraphMap_apply]
  let f₁ : Euclid3 → ℝ := fun x ↦ (μ₁.rnDeriv σ x).toReal
  let f₂ : Euclid3 → ℝ := fun x ↦ (μ₂.rnDeriv σ x).toReal
  have hcoord : ∀ j : Fin 3, ∀ᵐ x ∂σ, f₁ x * D.outwardNormal x j = f₂ x * Next x j := fun j ↦ by
    let gj : Euclid3 → ℝ := fun x ↦ f₁ x * D.outwardNormal x j - f₂ x * Next x j
    have hInt1 : Integrable (fun x ↦ D.outwardNormal x j) μ₁ := by
      have hm : Measurable (fun x : Euclid3 ↦ D.outwardNormal x j) :=
        (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).continuous.measurable.comp hDmeas
      refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hμ₁_fr] with x hx
      exact (PiLp.norm_apply_le _ j).trans_eq (hDnorm x hx)
    have hInt2 : Integrable (fun x ↦ Next x j) μ₂ := by
      have hc : Continuous (fun x : Euclid3 ↦ Next x j) :=
        (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).continuous.comp hNext_cont
      refine Integrable.mono' (integrable_const (1 : ℝ)) hc.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (PiLp.norm_apply_le _ j).trans_eq (hNext_norm x))
    have hgj_int : Integrable gj σ :=
      ((integrable_toReal_rnDeriv_mul_iff hμ₁_ac).mpr hInt1).sub
        ((integrable_toReal_rnDeriv_mul_iff hμ₂_ac).mpr hInt2)
    have hzero : ∀ᵐ x ∂σ.restrict U_C, gj x = 0 := by
      refine ae_eq_zero_of_integral_mul_contDiff_eq_zero hUC_open hgj_int
        fun φ hφ hφs hφsub hφrng ↦ ?_
      let ej : Euclid3 := EuclideanSpace.single j 1
      let F : Euclid3 → Euclid3 := fun x ↦ φ x • ej
      have hF_cd : ContDiff ℝ 1 F := (hφ.of_le (by simp)).smul contDiff_const
      have hF_supp : HasCompactSupport F := hφs.smul_right
      have hF_tsupp : tsupport F ⊆ U_C :=
        (tsupport_smul_subset_left φ (fun _ ↦ ej)).trans hφsub
      have hgg1 := (hDgg F hF_cd).2.2
      have hgg2 := setIntegral_fderivDivergence_eq_chartGraph hΩ C hM h0 hcd hbd hmatch
        hF_cd hF_supp hF_tsupp
      have hlhs : ∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
          ∫ x, φ x * D.outwardNormal x j ∂μ₁ := by
        have hfr : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
          Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hDcompl)
        rw [hfr]
        have hinner : ∀ x, ⟪F x, D.outwardNormal x⟫_ℝ = φ x * D.outwardNormal x j :=
          fun x ↦ by
            simp only [F, ej, inner_smul_left, RCLike.conj_to_real,
              EuclideanSpace.inner_single_left, one_mul]
        simp_rw [hinner]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hnot : x ∉ tsupport φ := fun hm ↦ hx (hφsub hm)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]).symm
      have hrhs : ∫ y' in ball (0 : NsEuc2) r₀,
            ⟪F (chartGraphMap C y'), nsChartOutNormal C y'⟫_ℝ * chartSurfaceJacobian C y' =
          ∫ x, φ x * Next x j ∂μ₂ := by
        have hcont_int : Continuous (fun x ↦ φ x * Next x j) :=
          hφ.continuous.mul
            ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).continuous.comp hNext_cont)
        dsimp only [μ₂]
        rw [chartGraphMeasure_def, integral_map hgraph_cont.measurable.aemeasurable
            hcont_int.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hJ_cont.measurable.ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine setIntegral_congr_fun measurableSet_ball fun y' _ ↦ ?_
        rw [ENNReal.toReal_ofReal (chartSurfaceJacobian_pos C y').le, smul_eq_mul, hNext_graph y']
        simp only [F, ej, inner_smul_left, RCLike.conj_to_real,
          EuclideanSpace.inner_single_left, one_mul]
        ring
      have h12 : ∫ x, φ x * D.outwardNormal x j ∂μ₁ = ∫ x, φ x * Next x j ∂μ₂ := by
        rw [← hlhs, ← hrhs, ← hgg1, hgg2]
      have hφ_bd : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφrng (mem_range_self x)).1]
        exact (hφrng (mem_range_self x)).2
      have hInt1φ : Integrable (fun x ↦ f₁ x * (φ x * D.outwardNormal x j)) σ :=
        (integrable_toReal_rnDeriv_mul_iff hμ₁_ac).mpr
          (hInt1.bdd_mul hφ.continuous.aestronglyMeasurable (Eventually.of_forall hφ_bd))
      have hInt2φ : Integrable (fun x ↦ f₂ x * (φ x * Next x j)) σ :=
        (integrable_toReal_rnDeriv_mul_iff hμ₂_ac).mpr
          (hInt2.bdd_mul hφ.continuous.aestronglyMeasurable (Eventually.of_forall hφ_bd))
      have hrew : (fun x ↦ φ x * gj x) =
          fun x ↦ f₁ x * (φ x * D.outwardNormal x j) - f₂ x * (φ x * Next x j) := by
        ext x; simp [gj]; ring
      rw [hrew, integral_sub hInt1φ hInt2φ,
        integral_toReal_rnDeriv_mul hμ₁_ac,
        integral_toReal_rnDeriv_mul hμ₂_ac, h12, sub_self]
    rw [hσ_restrict] at hzero
    exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx
  have hvec : ∀ᵐ x ∂σ, f₁ x • D.outwardNormal x = f₂ x • Next x := by
    filter_upwards [hcoord 0, hcoord 1, hcoord 2] with x h0x h1x h2x
    ext j; fin_cases j <;> simpa [PiLp.smul_apply, smul_eq_mul]
  have hf_eq : ∀ᵐ x ∂σ, f₁ x = f₂ x := by
    filter_upwards [hvec, ae_iff.mpr hσ_fr] with x hx hfr
    have hnorm := congrArg norm hx
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, hDnorm x hfr, hNext_norm x,
      mul_one, mul_one] at hnorm
    exact hnorm
  have hrn_eq : μ₁.rnDeriv σ =ᵐ[σ] μ₂.rnDeriv σ := by
    filter_upwards [hf_eq, Measure.rnDeriv_lt_top μ₁ σ,
      Measure.rnDeriv_lt_top μ₂ σ] with x hx h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' h1.ne h2.ne).mp hx
  have hmeas_eq : μ₁ = μ₂ := by
    rw [← Measure.withDensity_rnDeriv_eq μ₁ σ hμ₁_ac,
      ← Measure.withDensity_rnDeriv_eq μ₂ σ hμ₂_ac]
    exact withDensity_congr_ae hrn_eq
  refine ⟨hmeas_eq, ?_⟩
  have hf₁_pos : ∀ᵐ x ∂μ₁, 0 < f₁ x := by
    let S0 : Set Euclid3 := μ₁.rnDeriv σ ⁻¹' {0}
    have hS0 : MeasurableSet S0 := Measure.measurable_rnDeriv μ₁ σ (measurableSet_singleton 0)
    have hzero_set : μ₁ S0 = 0 := by
      nth_rw 1 [← Measure.withDensity_rnDeriv_eq μ₁ σ hμ₁_ac]
      rw [withDensity_apply _ hS0]
      exact setLIntegral_eq_zero hS0 fun x hx ↦ hx
    have hne0 : ∀ᵐ x ∂μ₁, μ₁.rnDeriv σ x ≠ 0 := by
      have h0 : μ₁ {a | μ₁.rnDeriv σ a = 0} = 0 := hzero_set
      exact ae_iff.mpr (by simpa only [not_not] using h0)
    filter_upwards [hne0, hμ₁_ac (Measure.rnDeriv_lt_top μ₁ σ)] with x hx0 hlt
    exact ENNReal.toReal_pos hx0 hlt.ne
  filter_upwards [hf₁_pos, hμ₁_ac hf_eq, hμ₁_ac hvec] with x hpos hfeq hveq
  rw [← hfeq] at hveq
  exact smul_right_injective Euclid3 hpos.ne' hveq

end MeasureIdentification

section HausdorffDomination

/-- Positive finite conversion factor $\omega_2 / 4$ satisfying
`(volume : Measure NsEuc2) = hausdorff2Factor • (μH[(2 : ℕ)] : Measure NsEuc2)`. -/
def hausdorff2Factor : ℝ≥0∞ :=
  volume (ball (0 : NsEuc2) 1) / 2 ^ 2

/-- Unfolding of `hausdorff2Factor`. -/
theorem hausdorff2Factor_def :
    hausdorff2Factor = volume (ball (0 : NsEuc2) 1) / 2 ^ 2 := rfl

/-- `hausdorff2Factor` is nonzero. -/
theorem hausdorff2Factor_ne_zero : hausdorff2Factor ≠ 0 :=
  EuclideanSpace.volume_ball_div_two_pow_ne_zero 2

/-- `hausdorff2Factor` is finite. -/
theorem hausdorff2Factor_ne_top : hausdorff2Factor ≠ ⊤ :=
  ENNReal.div_ne_top measure_ball_lt_top.ne (by norm_num)

/-- Two-dimensional Lebesgue volume equals `hausdorff2Factor` times two-dimensional Hausdorff
measure on `NsEuc2`. -/
theorem volume_euclid2_eq_hausdorff2Factor_smul :
    (volume : Measure NsEuc2) = hausdorff2Factor • (μH[(2 : ℕ)] : Measure NsEuc2) := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2, hausdorff2Factor_def]

/-- Pushing forward two-dimensional Lebesgue measure on `ball 0 r₀` along `chartGraphMap C` is
dominated by `hausdorff2Factor • frontierSurfaceMeasure Ω`. -/
theorem map_chartGraphMap_volume_le_frontierSurfaceMeasure {Ω : Set Euclid3}
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (C : BoundaryGraphChart 3)
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : NsEuc2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    Measure.map (chartGraphMap C) (volume.restrict (ball (0 : NsEuc2) r₀)) ≤
      hausdorff2Factor • frontierSurfaceMeasure Ω := by
  have hprof_cont : Continuous C.profile :=
    (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun a b ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM] using hlip a b).continuous
  have hgraph_cont : Continuous (chartGraphMap C) := continuous_chartGraphMap C hprof_cont
  let proj : Euclid3 → NsEuc2 := fun z ↦ tangentialCoord (C.toCoord z)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]; ext i; simp [proj]
    rw [hsub]
    exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [Measure.map_apply hgraph_cont.measurable hS,
    Measure.restrict_apply (hgraph_cont.measurable hS),
    smul_apply, smul_eq_mul, frontierSurfaceMeasure_apply Ω hS,
    volume_euclid2_eq_hausdorff2Factor_smul, smul_apply, smul_eq_mul]
  gcongr
  have hsub :
      chartGraphMap C ⁻¹' S ∩ ball (0 : NsEuc2) r₀ ⊆ proj '' (S ∩ frontier Ω) := by
    rintro y' ⟨hy'S, hy'b⟩
    rw [mem_ball_zero_iff] at hy'b
    refine ⟨chartGraphMap C y', ⟨hy'S, ?_⟩, ?_⟩
    · exact C.graphPoint_mem_frontier (by omega) hr₀ hM h0 hlip hmatch hy'b
    · simp [proj, chartGraphMap_apply]
  calc μH[(2 : ℕ)] (chartGraphMap C ⁻¹' S ∩ ball (0 : NsEuc2) r₀)
    _ ≤ μH[(2 : ℕ)] (proj '' (S ∩ frontier Ω)) := measure_mono hsub
    _ ≤ (1 : ℝ≥0) ^ (2 : ℝ) * μH[(2 : ℕ)] (S ∩ frontier Ω) :=
        hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg 2) (S ∩ frontier Ω)
    _ = μH[(2 : ℕ)] (S ∩ frontier Ω) := by simp

/-- On a $C^1$ boundary graph chart with gradient bound `M`, `chartGraphMeasure C r₀` is dominated
by `ENNReal.ofReal √(1 + M²) * hausdorff2Factor` times `frontierSurfaceMeasure Ω`. -/
theorem chartGraphMeasure_le_frontierSurfaceMeasure {Ω : Set Euclid3}
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (C : BoundaryGraphChart 3)
    (h0 : C.profile 0 = 0) (hdiff : Differentiable ℝ C.profile)
    (hbd : ∀ y' : NsEuc2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    chartGraphMeasure C r₀ ≤
      (ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) * hausdorff2Factor) •
        frontierSurfaceMeasure Ω := by
  have hlip := lipschitzWith_of_fderiv_bound hM hdiff hbd
  have hgraph_meas : Measurable (chartGraphMap C) :=
    (continuous_chartGraphMap C hdiff.continuous).measurable
  have hbase := map_chartGraphMap_volume_le_frontierSurfaceMeasure hr₀ hM C h0 hlip hmatch
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [chartGraphMeasure_def, Measure.map_apply hgraph_meas hS,
    withDensity_apply _ (hgraph_meas hS), smul_apply, smul_eq_mul, mul_assoc]
  have hle : ∫⁻ y' in chartGraphMap C ⁻¹' S, ENNReal.ofReal (chartSurfaceJacobian C y')
      ∂(volume.restrict (ball (0 : NsEuc2) r₀)) ≤
      ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) *
        (volume.restrict (ball (0 : NsEuc2) r₀)) (chartGraphMap C ⁻¹' S) := by
    calc ∫⁻ y' in chartGraphMap C ⁻¹' S, ENNReal.ofReal (chartSurfaceJacobian C y')
        ∂(volume.restrict (ball (0 : NsEuc2) r₀))
      _ ≤ ∫⁻ _ in chartGraphMap C ⁻¹' S, ENNReal.ofReal (Real.sqrt (1 + M ^ 2))
          ∂(volume.restrict (ball (0 : NsEuc2) r₀)) :=
          lintegral_mono fun y' ↦ ENNReal.ofReal_le_ofReal (chartSurfaceJacobian_le C hbd y')
      _ = ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) *
          (volume.restrict (ball (0 : NsEuc2) r₀)) (chartGraphMap C ⁻¹' S) := by
          rw [setLIntegral_const]
  refine hle.trans ?_
  rw [← Measure.map_apply hgraph_meas hS]
  have hS_le := hbase S
  rw [smul_apply, smul_eq_mul] at hS_le
  gcongr

/-- On any bounded $C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$, every Gauss--Green boundary
measure `D.boundaryMeasure` is globally dominated by a finite constant multiple of
`frontierSurfaceMeasure Ω`. -/
theorem exists_boundaryMeasure_le_smul_frontierSurfaceMeasure {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {r₀ M : ℝ} (hC2 : HasCkHolderBoundary 2 0 r₀ M Ω)
    {D : GaussGreenBundle 3} (hD : IsGaussGreenBoundaryDomain Ω D) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ D.boundaryMeasure ≤ K • frontierSurfaceMeasure Ω := by
  rcases hasCkHolderBoundary_iff.mp hC2 with ⟨_, _, _, _, hr₀, hM, hΩ, hcharts⟩
  have hK_cpt : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose C hC_cent hC0 hCcd hCbd _ hCmatch using fun x : frontier Ω ↦ hcharts x.1 x.2
  have hU_open : ∀ x : frontier Ω,
      IsOpen (chartUnflatten (C x) '' flatCylinder r₀) := fun x ↦
    isOpen_chartUnflatten_image (C x) (hCcd x).continuous (isOpen_flatCylinder r₀)
  have hcov : frontier Ω ⊆ ⋃ x : frontier Ω, chartUnflatten (C x) '' flatCylinder r₀ := by
    intro z hz
    have ht0 : tangentialCoord (0 : Euclid3) = 0 := map_zero tangentialCoordL
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ⟨0, ?_, ?_⟩⟩
    · rw [mem_flatCylinder, ht0]; simp [hr₀]
    · rw [chartUnflatten_apply, ht0, hC0 ⟨z, hz⟩]
      simp [BoundaryGraphChart.fromCoord_apply, hC_cent ⟨z, hz⟩]
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover
    (fun x : frontier Ω ↦ chartUnflatten (C x) '' flatCylinder r₀) hU_open hcov
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) * hausdorff2Factor
  refine ⟨(t.card : ℝ≥0∞) * c₀, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hausdorff2Factor_ne_top), ?_⟩
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  have hDcompl : D.boundaryMeasure (frontier Ω)ᶜ = 0 :=
    (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.1
  have hS_eq : D.boundaryMeasure S = D.boundaryMeasure (S ∩ frontier Ω) := by
    have hfr : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hDcompl)
    nth_rw 1 [← hfr, Measure.restrict_apply hS]
  have hsub :
      S ∩ frontier Ω ⊆ ⋃ x ∈ t, S ∩ (chartUnflatten (C x) '' flatCylinder r₀) := by
    rintro z ⟨hzS, hzfr⟩
    rcases mem_iUnion₂.mp (ht hzfr) with ⟨x, hxt, hzx⟩
    exact mem_iUnion₂.mpr ⟨x, hxt, hzS, hzx⟩
  rw [hS_eq, smul_apply, smul_eq_mul]
  calc D.boundaryMeasure (S ∩ frontier Ω)
    _ ≤ D.boundaryMeasure (⋃ x ∈ t, S ∩ (chartUnflatten (C x) '' flatCylinder r₀)) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ t, D.boundaryMeasure (S ∩ (chartUnflatten (C x) '' flatCylinder r₀)) :=
        measure_biUnion_finset_le t _
    _ ≤ ∑ _x ∈ t, c₀ * frontierSurfaceMeasure Ω S := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← Measure.restrict_apply hS,
          (boundaryMeasure_restrict_eq_chartGraphMeasure hΩ hD hr₀ hM.le (C x) (hC0 x)
            (hCcd x) (hCbd x) (hCmatch x)).1]
        have ⟨hdiff, hfb, _⟩ := fderiv_bounds_of_c20 hM.le (hCcd x) (hCbd x)
        have hle := (chartGraphMeasure_le_frontierSurfaceMeasure hr₀ hM.le (C x) (hC0 x)
          hdiff hfb (hCmatch x)) S
        rw [smul_apply, smul_eq_mul] at hle
        exact hle
    _ = (t.card : ℝ≥0∞) * c₀ * frontierSurfaceMeasure Ω S := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]

end HausdorffDomination

section ChartSlobodeckijPullback

/-- Pointwise bound on `chartSurfaceJacobian C` and Lipschitz bound for `ζ(y') = χ(y') * J_C(y')`
on a $C^{2,0}$ boundary chart. -/
theorem exists_bounds_mul_chartSurfaceJacobian (C : BoundaryGraphChart 3) {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 C.profile)
    (hbd : ∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    {χ : NsEuc2 → ℝ} {Bχ Lχ : ℝ} (hBχ : 0 ≤ Bχ) (hLχ : 0 ≤ Lχ)
    (hχ_bd : ∀ y', |χ y'| ≤ Bχ) (hχ_lip : ∀ a b, |χ a - χ b| ≤ Lχ * ‖a - b‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ y', |χ y' * chartSurfaceJacobian C y'| ≤ B) ∧
      (∀ a b, |χ a * chartSurfaceJacobian C a - χ b * chartSurfaceJacobian C b| ≤
        L * ‖a - b‖) := by
  have ⟨_, hψ_bd, hψ_lip⟩ := fderiv_bounds_of_c20 hM hcd hbd
  have hJ_bd : ∀ y', chartSurfaceJacobian C y' ≤ Real.sqrt (1 + M ^ 2) :=
    chartSurfaceJacobian_le C hψ_bd
  have hJ_lip : ∀ a b : NsEuc2,
      |chartSurfaceJacobian C a - chartSurfaceJacobian C b| ≤ M * ‖a - b‖ := by
    intro a b
    have hJa := chartSurfaceJacobian_pos C a
    have hJb := chartSurfaceJacobian_pos C b
    have hgn : ∀ y', ‖gradient C.profile y'‖ = ‖fderiv ℝ C.profile y'‖ := fun y' ↦ by
      simp [gradient]
    have hdiff_sq : (chartSurfaceJacobian C a - chartSurfaceJacobian C b) *
        (chartSurfaceJacobian C a + chartSurfaceJacobian C b) =
        (‖fderiv ℝ C.profile a‖ - ‖fderiv ℝ C.profile b‖) *
          (‖fderiv ℝ C.profile a‖ + ‖fderiv ℝ C.profile b‖) := by
      have h1 : chartSurfaceJacobian C a ^ 2 = 1 + ‖fderiv ℝ C.profile a‖ ^ 2 := by
        rw [chartSurfaceJacobian_apply, Real.sq_sqrt (by positivity), hgn]
      have h2 : chartSurfaceJacobian C b ^ 2 = 1 + ‖fderiv ℝ C.profile b‖ ^ 2 := by
        rw [chartSurfaceJacobian_apply, Real.sq_sqrt (by positivity), hgn]
      nlinarith
    have hdiv : |chartSurfaceJacobian C a - chartSurfaceJacobian C b| =
        |‖fderiv ℝ C.profile a‖ - ‖fderiv ℝ C.profile b‖| *
          ((‖fderiv ℝ C.profile a‖ + ‖fderiv ℝ C.profile b‖) /
            (chartSurfaceJacobian C a + chartSurfaceJacobian C b)) := by
      have hsum_pos : 0 < chartSurfaceJacobian C a + chartSurfaceJacobian C b := by linarith
      have h1 := congrArg abs hdiff_sq
      rw [abs_mul, abs_mul, abs_of_pos hsum_pos,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
      rw [← mul_div_assoc, eq_div_iff hsum_pos.ne']
      exact h1
    have hratio : (‖fderiv ℝ C.profile a‖ + ‖fderiv ℝ C.profile b‖) /
        (chartSurfaceJacobian C a + chartSurfaceJacobian C b) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have hle : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ chartSurfaceJacobian C y' := fun y' ↦ by
        rw [chartSurfaceJacobian_apply, ← hgn y']
        calc ‖gradient C.profile y'‖ = Real.sqrt (‖gradient C.profile y'‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      linarith [hle a, hle b]
    have hnorm_lip :
        |‖fderiv ℝ C.profile a‖ - ‖fderiv ℝ C.profile b‖| ≤ M * ‖a - b‖ := by
      have hdist := hψ_lip.dist_le_mul a b
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM] at hdist
      exact (abs_norm_sub_norm_le _ _).trans hdist
    rw [hdiv]
    calc |‖fderiv ℝ C.profile a‖ - ‖fderiv ℝ C.profile b‖| *
          ((‖fderiv ℝ C.profile a‖ + ‖fderiv ℝ C.profile b‖) /
            (chartSurfaceJacobian C a + chartSurfaceJacobian C b))
      _ ≤ |‖fderiv ℝ C.profile a‖ - ‖fderiv ℝ C.profile b‖| * 1 :=
          mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ ≤ M * ‖a - b‖ := by rwa [mul_one]
  refine ⟨Bχ * Real.sqrt (1 + M ^ 2), Lχ * Real.sqrt (1 + M ^ 2) + Bχ * M,
    by positivity, by positivity, fun y' ↦ ?_, fun a b ↦ ?_⟩
  · rw [abs_mul, abs_of_pos (chartSurfaceJacobian_pos C y')]
    exact mul_le_mul (hχ_bd y') (hJ_bd y') (chartSurfaceJacobian_pos C y').le hBχ
  · have hsplit : χ a * chartSurfaceJacobian C a - χ b * chartSurfaceJacobian C b =
        (χ a - χ b) * chartSurfaceJacobian C a +
          χ b * (chartSurfaceJacobian C a - chartSurfaceJacobian C b) := by ring
    rw [hsplit]
    calc |(χ a - χ b) * chartSurfaceJacobian C a +
            χ b * (chartSurfaceJacobian C a - chartSurfaceJacobian C b)|
      _ ≤ |(χ a - χ b) * chartSurfaceJacobian C a| +
            |χ b * (chartSurfaceJacobian C a - chartSurfaceJacobian C b)| := abs_add_le _ _
      _ = |χ a - χ b| * chartSurfaceJacobian C a +
            |χ b| * |chartSurfaceJacobian C a - chartSurfaceJacobian C b| := by
          rw [abs_mul, abs_mul, abs_of_pos (chartSurfaceJacobian_pos C a)]
      _ ≤ (Lχ * ‖a - b‖) * Real.sqrt (1 + M ^ 2) + Bχ * (M * ‖a - b‖) :=
          add_le_add
            (mul_le_mul (hχ_lip a b) (hJ_bd a) (chartSurfaceJacobian_pos C a).le (by positivity))
            (mul_le_mul (hχ_bd b) (hJ_lip a b) (abs_nonneg _) hBχ)
      _ = (Lχ * Real.sqrt (1 + M ^ 2) + Bχ * M) * ‖a - b‖ := by ring

private lemma aemeas_gagDiff_sq_ns {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ₁ μ₂ : Measure E} {u : E → ℝ}
    (hu₁ : AEMeasurable u μ₁) (hu₂ : AEMeasurable u μ₂) :
    AEMeasurable (fun z : E × E ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 u z‖ₑ ^ (2 : ℝ))
      (μ₁.prod μ₂) := by
  have hsub : AEMeasurable (fun z : E × E ↦ u z.1 - u z.2) (μ₁.prod μ₂) :=
    (hu₁.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hu₂.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hden : Measurable (fun z : E × E ↦
      ‖z.1 - z.2‖ ^ ((((2 : ℕ) : ℝ) + (1 / 2 : ℝ) * 2) / 2)) :=
    (measurable_fst.sub measurable_snd).norm.pow_const _
  simp_rw [gagliardoDiffQuotient_apply]
  exact ((hsub.div hden.aemeasurable).eNorm).pow_const 2

/-- Quantitative $H^{1/2}(\mathbb{R}^2)$ pullback estimate on a boundary graph chart: multiplying
the chart pullback `η ∘ chartGraphMap C` by a Lipschitz cutoff `ζ` supported in `ball 0 R`
($0 < R < r_0$) produces an $H^{1/2}(\mathbb{R}^2)$ function whose $L^2$ norm and Gagliardo
seminorm are bounded uniformly by a constant times `boundarySlobodeckijNorm (1 / 2) 2 Ω η`. -/
theorem exists_chartPullback_slobodeckij_bound {Ω : Set Euclid3}
    [SFinite (frontierSurfaceMeasure Ω)]
    {r₀ R M Bζ Lζ : ℝ} (hr₀ : 0 < r₀) (hRr₀ : R < r₀) (hM : 0 ≤ M)
    (hBζ : 0 ≤ Bζ) (hLζ : 0 ≤ Lζ) (C : BoundaryGraphChart 3)
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : NsEuc2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {ζ : NsEuc2 → ℝ} (hζ_supp : tsupport ζ ⊆ ball (0 : NsEuc2) R)
    (hζ_bd : ∀ y', |ζ y'| ≤ Bζ) (hζ_lip : ∀ a b, |ζ a - ζ b| ≤ Lζ * ‖a - b‖) :
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ η : Euclid3 → ℝ, MemBoundarySlobodeckij (1 / 2) 2 Ω η →
        let h : NsEuc2 → ℝ := fun y' ↦ ζ y' * η (chartGraphMap C y')
        MemLp h 2 volume ∧
        gagliardoSeminorm 2 (1 / 2) 2 univ volume h < ⊤ ∧
        (eLpNorm h 2 volume).toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ volume h).toReal ≤
            C_loc * boundarySlobodeckijNorm (1 / 2) 2 Ω η := by
  have hprof_cont : Continuous C.profile :=
    (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun a b ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM] using hlip a b).continuous
  have hgraph_cont : Continuous (chartGraphMap C) := continuous_chartGraphMap C hprof_cont
  have hζ_cont : Continuous ζ :=
    (LipschitzWith.of_dist_le_mul (K := Lζ.toNNReal) fun a b ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal Lζ hLζ] using hζ_lip a b).continuous
  have hgraph_lip : ∀ a b : NsEuc2,
      ‖chartGraphMap C a - chartGraphMap C b‖ ≤ Real.sqrt (1 + M ^ 2) * ‖a - b‖ := by
    intro a b
    rw [chartGraphMap_apply, chartGraphMap_apply, BoundaryGraphChart.fromCoord_apply,
      BoundaryGraphChart.fromCoord_apply, add_sub_add_left_eq_sub, ← map_sub,
      C.rotation.symm.norm_map, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    have hsub_eq : @euclideanSplitJoin 3 a (C.profile a) -
        @euclideanSplitJoin 3 b (C.profile b) =
        @euclideanSplitJoin 3 (a - b) (C.profile a - C.profile b) := by
      ext i; fin_cases i <;> simp
    rw [hsub_eq, norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
    have hsq : (C.profile a - C.profile b) ^ 2 ≤ (M * ‖a - b‖) ^ 2 := by
      rw [← sq_abs (C.profile a - C.profile b)]
      exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hlip a b)
    nlinarith
  have hmap_le := map_chartGraphMap_volume_le_frontierSurfaceMeasure hr₀ hM C h0 hlip hmatch
  let δ : ℝ := r₀ - R
  have hδ : 0 < δ := sub_pos.mpr hRr₀
  have hI1_int : IntegrableOn (fun w : NsEuc2 ↦ ‖w‖ ^ (-1 : ℝ))
      (ball (0 : NsEuc2) (2 * r₀)) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hI2_int : IntegrableOn (fun w : NsEuc2 ↦ ‖w‖ ^ (-3 : ℝ))
      (closedBall (0 : NsEuc2) (δ / 2))ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (half_pos hδ)).mpr
      (by rw [finrank_euclideanSpace_fin]; norm_num)
  let I₁ : ℝ≥0∞ :=
    ∫⁻ w in ball (0 : NsEuc2) (2 * r₀), ENNReal.ofReal (‖w‖ ^ (-1 : ℝ))
  let I₂ : ℝ≥0∞ :=
    ∫⁻ w in (closedBall (0 : NsEuc2) (δ / 2))ᶜ, ENNReal.ofReal (‖w‖ ^ (-3 : ℝ))
  have hI1_lt : I₁ < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun w ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)])
      hI1_int.hasFiniteIntegral
  have hI2_lt : I₂ < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun w ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)])
      hI2_int.hasFiniteIntegral
  let H : ℝ := hausdorff2Factor.toReal
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  let K_L2 : ℝ := Bζ ^ 2 * H
  let K_sem1 : ℝ := 2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ) * H ^ 2
  let K_sem2 : ℝ := 2 * Lζ ^ 2 * I₁.toReal * H + 2 * Bζ ^ 2 * I₂.toReal * H
  let C_loc : ℝ := Real.sqrt K_L2 + Real.sqrt (K_sem1 + K_sem2)
  refine ⟨C_loc, add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), fun η hη ↦ ?_⟩
  rcases memSlobodeckij_iff.mp (memBoundarySlobodeckij_iff.mp hη) with ⟨hη_lp, hη_sem⟩
  rw [Measure.restrict_univ] at hη_lp
  have hη_lp2 : MemLp η 2 (frontierSurfaceMeasure Ω) := by
    simpa [ENNReal.ofReal_ofNat] using hη_lp
  let h : NsEuc2 → ℝ := fun y' ↦ ζ y' * η (chartGraphMap C y')
  have hmap_ac : Measure.map (chartGraphMap C) (volume.restrict (ball (0 : NsEuc2) r₀)) ≪
      frontierSurfaceMeasure Ω :=
    Measure.absolutelyContinuous_of_le_smul hmap_le
  have hη_aem_map : AEMeasurable η
      (Measure.map (chartGraphMap C) (volume.restrict (ball (0 : NsEuc2) r₀))) :=
    hη_lp2.aestronglyMeasurable.aemeasurable.mono_ac hmap_ac
  have hη_comp_aem : AEMeasurable (fun y' ↦ η (chartGraphMap C y'))
      (volume.restrict (ball (0 : NsEuc2) r₀)) :=
    hη_aem_map.comp_measurable hgraph_cont.measurable
  have hh_aem : AEMeasurable h volume := by
    have heq : h = (ball (0 : NsEuc2) r₀).indicator h := by
      ext y'
      by_cases hy : y' ∈ ball (0 : NsEuc2) r₀
      · simp [hy]
      · simp only [indicator_of_notMem hy, h]
        have hnot : y' ∉ tsupport ζ := fun hm ↦ hy (ball_subset_ball hRr₀.le (hζ_supp hm))
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    rw [heq]
    exact (aemeasurable_indicator_iff measurableSet_ball).mpr
      (hζ_cont.measurable.aemeasurable.mul hη_comp_aem)
  have hL2_base :
      ∫⁻ y' in ball (0 : NsEuc2) r₀, ‖η (chartGraphMap C y')‖ₑ ^ (2 : ℝ) ≤
      hausdorff2Factor * ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ) ∂frontierSurfaceMeasure Ω := by
    have hmap_eq :
        ∫⁻ y' in ball (0 : NsEuc2) r₀, ‖η (chartGraphMap C y')‖ₑ ^ (2 : ℝ) =
        ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ)
          ∂Measure.map (chartGraphMap C) (volume.restrict (ball (0 : NsEuc2) r₀)) :=
      (lintegral_map' (hη_aem_map.eNorm.pow_const 2) hgraph_cont.measurable.aemeasurable).symm
    rw [hmap_eq]
    calc ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ)
          ∂Measure.map (chartGraphMap C) (volume.restrict (ball (0 : NsEuc2) r₀))
      _ ≤ ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ)
            ∂(hausdorff2Factor • frontierSurfaceMeasure Ω) :=
          lintegral_mono' hmap_le le_rfl
      _ = hausdorff2Factor * ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ) ∂frontierSurfaceMeasure Ω := by
          rw [lintegral_smul_measure, smul_eq_mul]
  have hη_L2_sq : ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ) ∂frontierSurfaceMeasure Ω =
      (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hη_lp2.aestronglyMeasurable,
      eLpNorm', ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
      ENNReal.rpow_one]
  have hh_L2_lint : ∫⁻ y' : NsEuc2, ‖h y'‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (Bζ ^ 2) * hausdorff2Factor *
        (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
    have h0_out : ∫⁻ y' : NsEuc2, ‖h y'‖ₑ ^ (2 : ℝ) =
        ∫⁻ y' in ball (0 : NsEuc2) r₀, ‖h y'‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun y' ↦ ?_
      by_cases hy : y' ∈ ball (0 : NsEuc2) r₀
      · simp [hy]
      · have hnot : y' ∉ tsupport ζ := fun hm ↦ hy (ball_subset_ball hRr₀.le (hζ_supp hm))
        simp [hy, h, image_eq_zero_of_notMem_tsupport hnot]
    rw [h0_out, ← hη_L2_sq, mul_assoc]
    calc ∫⁻ y' in ball (0 : NsEuc2) r₀, ‖h y'‖ₑ ^ (2 : ℝ)
      _ ≤ ∫⁻ y' in ball (0 : NsEuc2) r₀,
            ENNReal.ofReal (Bζ ^ 2) * ‖η (chartGraphMap C y')‖ₑ ^ (2 : ℝ) := by
          refine lintegral_mono fun y' ↦ ?_
          simp only [h, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
          gcongr
          rw [Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
          exact ENNReal.ofReal_le_ofReal
            (sq_le_sq₀ (abs_nonneg _) hBζ |>.mpr (hζ_bd y'))
      _ = ENNReal.ofReal (Bζ ^ 2) *
            ∫⁻ y' in ball (0 : NsEuc2) r₀, ‖η (chartGraphMap C y')‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Bζ ^ 2) *
            (hausdorff2Factor * ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ) ∂frontierSurfaceMeasure Ω) := by gcongr
  have hh_L2_lt : eLpNorm h 2 volume < ⊤ := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hh_aem.aestronglyMeasurable,
      eLpNorm', ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    exact (hh_L2_lint.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hausdorff2Factor_ne_top.lt_top)
      (ENNReal.rpow_lt_top_of_nonneg zero_le_two hη_lp2.eLpNorm_lt_top.ne))).ne
  have hh_memLp : MemLp h 2 volume := hh_L2_lt
  have hexp : (((2 : ℕ) : ℝ) + (1 / 2 : ℝ) * 2) / 2 = 3 / 2 := by norm_num
  have hsem_sq_eq : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
      (μ : Measure E) (u : E → ℝ),
      (gagliardoSeminorm 2 (1 / 2) 2 univ μ u) ^ (2 : ℝ) =
        ∫⁻ z : E × E,
          ‖gagliardoDiffQuotient 2 (1 / 2) 2 u z‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
    intro E _ _ μ u
    rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm', ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
  have hdq_sq : ∀ (a b : NsEuc2),
      ‖gagliardoDiffQuotient 2 (1 / 2) 2 h (a, b)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((h a - h b) ^ 2 / ‖a - b‖ ^ (3 : ℝ)) := fun a b ↦ by
    rw [gagliardoDiffQuotient_apply, hexp, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two,
      sq_abs, div_pow, ← Real.rpow_natCast (‖a - b‖ ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  let B₀ : Set NsEuc2 := ball (0 : NsEuc2) r₀
  -- Split `NsEuc2 × NsEuc2` into `B₀ × B₀`, `B₀ × B₀ᶜ`, `B₀ᶜ × B₀`.
  have hpart : ∀ z : NsEuc2 × NsEuc2,
      ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ) ≤
        (B₀ ×ˢ B₀).indicator
          (fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)) z +
        (B₀ ×ˢ B₀ᶜ).indicator
          (fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)) z +
        (B₀ᶜ ×ˢ B₀).indicator
          (fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)) z := by
    rintro ⟨a, b⟩
    by_cases ha : a ∈ B₀ <;> by_cases hb : b ∈ B₀
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hna : a ∉ tsupport ζ := fun hm ↦ ha (ball_subset_ball hRr₀.le (hζ_supp hm))
      have hnb : b ∉ tsupport ζ := fun hm ↦ hb (ball_subset_ball hRr₀.le (hζ_supp hm))
      have h0 : h a = 0 ∧ h b = 0 :=
        ⟨by simp [h, image_eq_zero_of_notMem_tsupport hna],
         by simp [h, image_eq_zero_of_notMem_tsupport hnb]⟩
      simp [ha, hb, gagliardoDiffQuotient_apply, h0.1, h0.2]
  -- Term A: `B₀ × B₀`.
  have htermA :
      ∫⁻ z in B₀ ×ˢ B₀, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
        ∂(volume.prod volume) ≤
      ENNReal.ofReal (2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ)) *
        (hausdorff2Factor * hausdorff2Factor) *
          (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) η) ^ (2 : ℝ) +
      ENNReal.ofReal (2 * Lζ ^ 2) * I₁ * hausdorff2Factor *
        (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
    have hsplit_pt : ∀ p : NsEuc2 × NsEuc2,
        ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ)) *
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 η
              (chartGraphMap C p.1, chartGraphMap C p.2)‖ₑ ^ (2 : ℝ) +
          ENNReal.ofReal (2 * Lζ ^ 2) *
            (ENNReal.ofReal (‖p.1 - p.2‖ ^ (-1 : ℝ)) *
              ‖η (chartGraphMap C p.2)‖ₑ ^ (2 : ℝ)) := by
      rintro ⟨a, b⟩
      rw [hdq_sq a b]
      by_cases hab : a = b
      · subst hab; simp
      · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
        have hGpos : 0 < ‖chartGraphMap C a - chartGraphMap C b‖ := by
          refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hab ?_)
          have h1 := congrArg (fun x ↦ tangentialCoord (C.toCoord x)) hEq
          simpa [chartGraphMap_apply] using h1
        have hdiff_h : (h a - h b) ^ 2 ≤
            2 * Bζ ^ 2 * (η (chartGraphMap C a) - η (chartGraphMap C b)) ^ 2 +
            2 * Lζ ^ 2 * ‖a - b‖ ^ 2 * η (chartGraphMap C b) ^ 2 := by
          have heq : h a - h b =
              ζ a * (η (chartGraphMap C a) - η (chartGraphMap C b)) +
              (ζ a - ζ b) * η (chartGraphMap C b) := by simp [h]; ring
          have h1 : (ζ a * (η (chartGraphMap C a) - η (chartGraphMap C b))) ^ 2 ≤
              Bζ ^ 2 * (η (chartGraphMap C a) - η (chartGraphMap C b)) ^ 2 := by
            rw [mul_pow, ← sq_abs (ζ a)]
            exact mul_le_mul_of_nonneg_right (sq_le_sq₀ (abs_nonneg _) hBζ |>.mpr (hζ_bd a))
              (sq_nonneg _)
          have h2 : ((ζ a - ζ b) * η (chartGraphMap C b)) ^ 2 ≤
              (Lζ ^ 2 * ‖a - b‖ ^ 2) * η (chartGraphMap C b) ^ 2 := by
            rw [mul_pow, ← sq_abs (ζ a - ζ b), ← mul_pow Lζ]
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hζ_lip a b)) (sq_nonneg _)
          rw [heq]
          nlinarith [sq_nonneg (ζ a * (η (chartGraphMap C a) - η (chartGraphMap C b)) -
            (ζ a - ζ b) * η (chartGraphMap C b))]
        have hratio_pow : ‖chartGraphMap C a - chartGraphMap C b‖ ^ (3 : ℝ) ≤
            (1 + M ^ 2) ^ (3 / 2 : ℝ) * ‖a - b‖ ^ (3 : ℝ) := by
          have h1 := Real.rpow_le_rpow (norm_nonneg _) (hgraph_lip a b)
            (by norm_num : (0 : ℝ) ≤ 3)
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by positivity)] at h1
          simpa [show (2 : ℝ)⁻¹ * 3 = 3 / 2 by norm_num] using h1
        have hterm1_real :
            2 * Bζ ^ 2 * (η (chartGraphMap C a) - η (chartGraphMap C b)) ^ 2 /
              ‖a - b‖ ^ (3 : ℝ) ≤
            2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ) *
              ((η (chartGraphMap C a) - η (chartGraphMap C b)) ^ 2 /
                ‖chartGraphMap C a - chartGraphMap C b‖ ^ (3 : ℝ)) := by
          have hG3 : 0 < ‖chartGraphMap C a - chartGraphMap C b‖ ^ (3 : ℝ) :=
            Real.rpow_pos_of_pos hGpos 3
          have ha3 : 0 < ‖a - b‖ ^ (3 : ℝ) := Real.rpow_pos_of_pos hpos 3
          rw [mul_div_assoc', div_le_div_iff₀ ha3 hG3]
          have hle := mul_le_mul_of_nonneg_left hratio_pow
            (show 0 ≤ 2 * Bζ ^ 2 * (η (chartGraphMap C a) - η (chartGraphMap C b)) ^ 2 by
              positivity)
          linarith
        have hterm2_real :
            2 * Lζ ^ 2 * ‖a - b‖ ^ 2 * η (chartGraphMap C b) ^ 2 / ‖a - b‖ ^ (3 : ℝ) =
            2 * Lζ ^ 2 * (‖a - b‖ ^ (-1 : ℝ) * η (chartGraphMap C b) ^ 2) := by
          have hpow : ‖a - b‖ ^ (2 : ℝ) / ‖a - b‖ ^ (3 : ℝ) = ‖a - b‖ ^ (-1 : ℝ) := by
            rw [← Real.rpow_sub hpos]; norm_num
          rw [← Real.rpow_natCast ‖a - b‖ 2]
          calc 2 * Lζ ^ 2 * ‖a - b‖ ^ (2 : ℝ) * η (chartGraphMap C b) ^ 2 /
                ‖a - b‖ ^ (3 : ℝ)
            _ = 2 * Lζ ^ 2 * ((‖a - b‖ ^ (2 : ℝ) / ‖a - b‖ ^ (3 : ℝ)) *
                  η (chartGraphMap C b) ^ 2) := by ring
            _ = 2 * Lζ ^ 2 * (‖a - b‖ ^ (-1 : ℝ) * η (chartGraphMap C b) ^ 2) := by
                rw [hpow]
        have htot_real : (h a - h b) ^ 2 / ‖a - b‖ ^ (3 : ℝ) ≤
            2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ) *
              ((η (chartGraphMap C a) - η (chartGraphMap C b)) ^ 2 /
                ‖chartGraphMap C a - chartGraphMap C b‖ ^ (3 : ℝ)) +
            2 * Lζ ^ 2 * (‖a - b‖ ^ (-1 : ℝ) * η (chartGraphMap C b) ^ 2) := by
          calc (h a - h b) ^ 2 / ‖a - b‖ ^ (3 : ℝ)
            _ ≤ (2 * Bζ ^ 2 * (η (chartGraphMap C a) - η (chartGraphMap C b)) ^ 2 +
                  2 * Lζ ^ 2 * ‖a - b‖ ^ 2 * η (chartGraphMap C b) ^ 2) /
                    ‖a - b‖ ^ (3 : ℝ) :=
                div_le_div_of_nonneg_right hdiff_h (Real.rpow_nonneg (norm_nonneg _) _)
            _ = _ + _ := add_div _ _ _
            _ ≤ _ := add_le_add hterm1_real hterm2_real.le
        refine (ENNReal.ofReal_le_ofReal htot_real).trans ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (show 0 ≤ 2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ) by positivity),
          ENNReal.ofReal_mul (show 0 ≤ 2 * Lζ ^ 2 by positivity),
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
        refine add_le_add ?_ ?_
        · gcongr
          rw [gagliardoDiffQuotient_apply, hexp, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two,
            sq_abs, div_pow, ← Real.rpow_natCast (‖chartGraphMap C a - chartGraphMap C b‖ ^
              (3 / 2 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        · gcongr
          rw [Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
            Real.rpow_two, sq_abs]
    rw [← Measure.prod_restrict]
    have hA1 : ∫⁻ p : NsEuc2 × NsEuc2,
          ‖gagliardoDiffQuotient 2 (1 / 2) 2 η
            (chartGraphMap C p.1, chartGraphMap C p.2)‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict B₀).prod (volume.restrict B₀)) ≤
        (hausdorff2Factor * hausdorff2Factor) *
          (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) η) ^ (2 : ℝ) := by
      let ν := Measure.map (chartGraphMap C) (volume.restrict B₀)
      have hprod_map : Measure.map (Prod.map (chartGraphMap C) (chartGraphMap C))
          ((volume.restrict B₀).prod (volume.restrict B₀)) = ν.prod ν :=
        (Measure.map_prod_map _ _ hgraph_cont.measurable hgraph_cont.measurable).symm
      have hprod_le : ν.prod ν ≤
          (hausdorff2Factor * hausdorff2Factor) •
            ((frontierSurfaceMeasure Ω).prod (frontierSurfaceMeasure Ω)) := by
        calc ν.prod ν
          _ ≤ (hausdorff2Factor • frontierSurfaceMeasure Ω).prod
                (hausdorff2Factor • frontierSurfaceMeasure Ω) :=
              Measure.prod_mono hmap_le hmap_le
          _ = (hausdorff2Factor * hausdorff2Factor) •
                ((frontierSurfaceMeasure Ω).prod (frontierSurfaceMeasure Ω)) := by
              rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      have hdq_aem : AEMeasurable
          (fun q : Euclid3 × Euclid3 ↦
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 η q‖ₑ ^ (2 : ℝ))
          (ν.prod ν) := aemeas_gagDiff_sq_ns hη_aem_map hη_aem_map
      have hmap_int : ∫⁻ p : NsEuc2 × NsEuc2,
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 η
              (chartGraphMap C p.1, chartGraphMap C p.2)‖ₑ ^ (2 : ℝ)
            ∂((volume.restrict B₀).prod (volume.restrict B₀)) =
          ∫⁻ q : Euclid3 × Euclid3, ‖gagliardoDiffQuotient 2 (1 / 2) 2 η q‖ₑ ^ (2 : ℝ)
            ∂(ν.prod ν) := by
        rw [← hprod_map, lintegral_map' (hprod_map ▸ hdq_aem)
          (hgraph_cont.measurable.prodMap hgraph_cont.measurable).aemeasurable]
        rfl
      rw [hmap_int, hsem_sq_eq (frontierSurfaceMeasure Ω) η]
      calc ∫⁻ q : Euclid3 × Euclid3,
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 η q‖ₑ ^ (2 : ℝ) ∂(ν.prod ν)
        _ ≤ ∫⁻ q : Euclid3 × Euclid3,
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 η q‖ₑ ^ (2 : ℝ)
            ∂((hausdorff2Factor * hausdorff2Factor) •
              ((frontierSurfaceMeasure Ω).prod (frontierSurfaceMeasure Ω))) :=
            lintegral_mono' hprod_le le_rfl
        _ = (hausdorff2Factor * hausdorff2Factor) *
              ∫⁻ q : Euclid3 × Euclid3,
                ‖gagliardoDiffQuotient 2 (1 / 2) 2 η q‖ₑ ^ (2 : ℝ)
                ∂((frontierSurfaceMeasure Ω).prod (frontierSurfaceMeasure Ω)) := by
            rw [lintegral_smul_measure, smul_eq_mul]
    have hA2 : ∫⁻ p : NsEuc2 × NsEuc2,
          ENNReal.ofReal (‖p.1 - p.2‖ ^ (-1 : ℝ)) *
            ‖η (chartGraphMap C p.2)‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict B₀).prod (volume.restrict B₀)) ≤
        I₁ * hausdorff2Factor * (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
      have haem2 : AEMeasurable
          (fun p : NsEuc2 × NsEuc2 ↦
            ENNReal.ofReal (‖p.1 - p.2‖ ^ (-1 : ℝ)) *
              ‖η (chartGraphMap C p.2)‖ₑ ^ (2 : ℝ))
          ((volume.restrict B₀).prod (volume.restrict B₀)) := by
        have h1 : Measurable (fun p : NsEuc2 × NsEuc2 ↦
            ENNReal.ofReal (‖p.1 - p.2‖ ^ (-1 : ℝ))) :=
          ((measurable_fst.sub measurable_snd).norm.pow_const (-1 : ℝ)).ennreal_ofReal
        have h2 : AEMeasurable (fun p : NsEuc2 × NsEuc2 ↦
            ‖η (chartGraphMap C p.2)‖ₑ ^ (2 : ℝ))
            ((volume.restrict B₀).prod (volume.restrict B₀)) :=
          ((hη_comp_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).eNorm
            ).pow_const 2
        exact h1.aemeasurable.mul h2
      rw [lintegral_prod_symm _ haem2]
      have hslice : ∀ b ∈ B₀,
          ∫⁻ a in B₀, ENNReal.ofReal (‖a - b‖ ^ (-1 : ℝ)) ≤ I₁ := fun b hb ↦ by
        have hsub : B₀ ⊆ (fun a : NsEuc2 ↦ a - b) ⁻¹' ball (0 : NsEuc2) (2 * r₀) := by
          intro a ha
          simp only [mem_preimage, mem_ball_zero_iff]
          rw [mem_ball_zero_iff] at ha hb
          calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
            _ < r₀ + r₀ := add_lt_add ha hb
            _ = 2 * r₀ := by ring
        calc ∫⁻ a in B₀, ENNReal.ofReal (‖a - b‖ ^ (-1 : ℝ))
          _ ≤ ∫⁻ a in (fun a : NsEuc2 ↦ a - b) ⁻¹' ball (0 : NsEuc2) (2 * r₀),
                ENNReal.ofReal (‖a - b‖ ^ (-1 : ℝ)) :=
              lintegral_mono_set hsub
          _ = I₁ :=
              (measurePreserving_sub_right volume b).setLIntegral_comp_preimage_emb
                (MeasurableEquiv.subRight b).measurableEmbedding
                (fun w : NsEuc2 ↦ ENNReal.ofReal (‖w‖ ^ (-1 : ℝ)))
                (ball (0 : NsEuc2) (2 * r₀))
      calc ∫⁻ b in B₀, ∫⁻ a in B₀,
              ENNReal.ofReal (‖a - b‖ ^ (-1 : ℝ)) *
                ‖η (chartGraphMap C b)‖ₑ ^ (2 : ℝ)
        _ = ∫⁻ b in B₀, (∫⁻ a in B₀, ENNReal.ofReal (‖a - b‖ ^ (-1 : ℝ))) *
              ‖η (chartGraphMap C b)‖ₑ ^ (2 : ℝ) :=
            lintegral_congr fun _ ↦
              lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)
        _ ≤ ∫⁻ b in B₀, I₁ * ‖η (chartGraphMap C b)‖ₑ ^ (2 : ℝ) :=
            setLIntegral_mono_ae' measurableSet_ball
              (Eventually.of_forall fun b hb ↦ by have := hslice b hb; gcongr)
        _ = I₁ * ∫⁻ b in B₀, ‖η (chartGraphMap C b)‖ₑ ^ (2 : ℝ) :=
            lintegral_const_mul' _ _ hI1_lt.ne
        _ ≤ I₁ * (hausdorff2Factor *
              ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ) ∂frontierSurfaceMeasure Ω) := by gcongr
        _ = I₁ * hausdorff2Factor * (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
            rw [hη_L2_sq, mul_assoc]
    calc ∫⁻ p : NsEuc2 × NsEuc2, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict B₀).prod (volume.restrict B₀))
      _ ≤ ∫⁻ p : NsEuc2 × NsEuc2,
            (ENNReal.ofReal (2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ)) *
              ‖gagliardoDiffQuotient 2 (1 / 2) 2 η
                (chartGraphMap C p.1, chartGraphMap C p.2)‖ₑ ^ (2 : ℝ) +
            ENNReal.ofReal (2 * Lζ ^ 2) *
              (ENNReal.ofReal (‖p.1 - p.2‖ ^ (-1 : ℝ)) *
                ‖η (chartGraphMap C p.2)‖ₑ ^ (2 : ℝ)))
          ∂((volume.restrict B₀).prod (volume.restrict B₀)) :=
          lintegral_mono hsplit_pt
      _ = ENNReal.ofReal (2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ)) *
            (∫⁻ p : NsEuc2 × NsEuc2,
              ‖gagliardoDiffQuotient 2 (1 / 2) 2 η
                (chartGraphMap C p.1, chartGraphMap C p.2)‖ₑ ^ (2 : ℝ)
              ∂((volume.restrict B₀).prod (volume.restrict B₀))) +
          ENNReal.ofReal (2 * Lζ ^ 2) *
            (∫⁻ p : NsEuc2 × NsEuc2,
              ENNReal.ofReal (‖p.1 - p.2‖ ^ (-1 : ℝ)) *
                ‖η (chartGraphMap C p.2)‖ₑ ^ (2 : ℝ)
              ∂((volume.restrict B₀).prod (volume.restrict B₀))) := by
          have haem_fst : AEMeasurable
              (fun p : NsEuc2 × NsEuc2 ↦
                ENNReal.ofReal (2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ)) *
                  ‖gagliardoDiffQuotient 2 (1 / 2) 2 η
                    (chartGraphMap C p.1, chartGraphMap C p.2)‖ₑ ^ (2 : ℝ))
              ((volume.restrict B₀).prod (volume.restrict B₀)) := by
            have hsub : AEMeasurable
                (fun p : NsEuc2 × NsEuc2 ↦ η (chartGraphMap C p.1) - η (chartGraphMap C p.2))
                ((volume.restrict B₀).prod (volume.restrict B₀)) :=
              (hη_comp_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
                (hη_comp_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
            have hden : Measurable (fun p : NsEuc2 × NsEuc2 ↦
                ‖chartGraphMap C p.1 - chartGraphMap C p.2‖ ^
                  ((((2 : ℕ) : ℝ) + (1 / 2 : ℝ) * 2) / 2)) :=
              ((hgraph_cont.measurable.comp measurable_fst).sub
                (hgraph_cont.measurable.comp measurable_snd)).norm.pow_const _
            simp_rw [gagliardoDiffQuotient_apply]
            exact (((hsub.div hden.aemeasurable).eNorm).pow_const 2).const_mul _
          rw [lintegral_add_left' haem_fst,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · exact (mul_le_mul' le_rfl hA1).trans_eq (by ring)
          · exact (mul_le_mul' le_rfl hA2).trans_eq (by ring)
  -- Term B: `B₀ × B₀ᶜ`.
  have htermB :
      ∫⁻ z in B₀ ×ˢ B₀ᶜ, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
        ∂(volume.prod volume) ≤
      ENNReal.ofReal (Bζ ^ 2) * I₂ * hausdorff2Factor *
        (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
    rw [← Measure.prod_restrict]
    have haemB : AEMeasurable
        (fun z : NsEuc2 × NsEuc2 ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ))
        ((volume.restrict B₀).prod (volume.restrict B₀ᶜ)) :=
      aemeas_gagDiff_sq_ns (hh_aem.mono_measure Measure.restrict_le_self)
        (hh_aem.mono_measure Measure.restrict_le_self)
    rw [lintegral_prod _ haemB]
    have hsliceB : ∀ a ∈ B₀,
        ∫⁻ b in B₀ᶜ, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h (a, b)‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Bζ ^ 2) * I₂ * ‖η (chartGraphMap C a)‖ₑ ^ (2 : ℝ) := fun a _ ↦ by
      by_cases haR : a ∈ ball (0 : NsEuc2) R
      · have hsub : B₀ᶜ ⊆ (fun b : NsEuc2 ↦ b - a) ⁻¹'
            (closedBall (0 : NsEuc2) (δ / 2))ᶜ := by
          intro b hb
          simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le]
          simp only [B₀, mem_compl_iff, mem_ball_zero_iff, not_lt] at hb
          rw [mem_ball_zero_iff] at haR
          have htri : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by simpa using norm_add_le (b - a) a
          linarith
        calc ∫⁻ b in B₀ᶜ, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h (a, b)‖ₑ ^ (2 : ℝ)
          _ ≤ ∫⁻ b in B₀ᶜ, ENNReal.ofReal (Bζ ^ 2) *
                (ENNReal.ofReal (‖b - a‖ ^ (-3 : ℝ)) *
                  ‖η (chartGraphMap C a)‖ₑ ^ (2 : ℝ)) := by
              refine setLIntegral_mono_ae' measurableSet_ball.compl
                (Eventually.of_forall fun b hb ↦ ?_)
              have hnb : b ∉ tsupport ζ :=
                fun hm ↦ hb (ball_subset_ball hRr₀.le (hζ_supp hm))
              have hhb0 : h b = 0 := by simp [h, image_eq_zero_of_notMem_tsupport hnb]
              rw [hdq_sq a b, hhb0, sub_zero]
              have hdist_eq : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b
              have hdist_pos : 0 < ‖b - a‖ := by
                have hba := hsub hb
                simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hba
                linarith
              have hreal : h a ^ 2 / ‖a - b‖ ^ (3 : ℝ) ≤
                  Bζ ^ 2 * (‖b - a‖ ^ (-3 : ℝ) * η (chartGraphMap C a) ^ 2) := by
                rw [hdist_eq, div_eq_mul_inv, ← Real.rpow_neg hdist_pos.le]
                have hha : h a ^ 2 ≤ Bζ ^ 2 * η (chartGraphMap C a) ^ 2 := by
                  simp only [h, mul_pow, ← sq_abs (ζ a)]
                  exact mul_le_mul_of_nonneg_right
                    (sq_le_sq₀ (abs_nonneg _) hBζ |>.mpr (hζ_bd a)) (sq_nonneg _)
                have hmul := mul_le_mul_of_nonneg_right hha
                  (Real.rpow_nonneg hdist_pos.le (-3 : ℝ))
                linarith
              refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
              rw [ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
                Real.eNorm_eq_ofReal_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
                Real.rpow_two, sq_abs]
          _ = ENNReal.ofReal (Bζ ^ 2) *
                ((∫⁻ b in B₀ᶜ, ENNReal.ofReal (‖b - a‖ ^ (-3 : ℝ))) *
                  ‖η (chartGraphMap C a)‖ₑ ^ (2 : ℝ)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)]
          _ ≤ ENNReal.ofReal (Bζ ^ 2) *
                (I₂ * ‖η (chartGraphMap C a)‖ₑ ^ (2 : ℝ)) := by
              gcongr
              calc ∫⁻ b in B₀ᶜ, ENNReal.ofReal (‖b - a‖ ^ (-3 : ℝ))
                _ ≤ ∫⁻ b in (fun b : NsEuc2 ↦ b - a) ⁻¹'
                      (closedBall (0 : NsEuc2) (δ / 2))ᶜ,
                      ENNReal.ofReal (‖b - a‖ ^ (-3 : ℝ)) := lintegral_mono_set hsub
                _ = I₂ :=
                    (measurePreserving_sub_right volume a).setLIntegral_comp_preimage_emb
                      (MeasurableEquiv.subRight a).measurableEmbedding
                      (fun w : NsEuc2 ↦ ENNReal.ofReal (‖w‖ ^ (-3 : ℝ)))
                      (closedBall (0 : NsEuc2) (δ / 2))ᶜ
          _ = ENNReal.ofReal (Bζ ^ 2) * I₂ * ‖η (chartGraphMap C a)‖ₑ ^ (2 : ℝ) := by
              rw [mul_assoc]
      · have hna : a ∉ tsupport ζ := fun hm ↦ haR (hζ_supp hm)
        have hha0 : h a = 0 := by simp [h, image_eq_zero_of_notMem_tsupport hna]
        have hzero :
            ∫⁻ b in B₀ᶜ, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h (a, b)‖ₑ ^ (2 : ℝ) = 0 := by
          refine setLIntegral_eq_zero measurableSet_ball.compl fun b hb ↦ ?_
          have hnb : b ∉ tsupport ζ := fun hm ↦ hb (ball_subset_ball hRr₀.le (hζ_supp hm))
          have hhb0 : h b = 0 := by simp [h, image_eq_zero_of_notMem_tsupport hnb]
          simp [gagliardoDiffQuotient_apply, hha0, hhb0]
        rw [hzero]
        exact bot_le
    calc ∫⁻ a in B₀, ∫⁻ b in B₀ᶜ,
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 h (a, b)‖ₑ ^ (2 : ℝ)
      _ ≤ ∫⁻ a in B₀, ENNReal.ofReal (Bζ ^ 2) * I₂ *
            ‖η (chartGraphMap C a)‖ₑ ^ (2 : ℝ) :=
          setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall hsliceB)
      _ = ENNReal.ofReal (Bζ ^ 2) * I₂ *
            ∫⁻ a in B₀, ‖η (chartGraphMap C a)‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI2_lt.ne)
      _ ≤ ENNReal.ofReal (Bζ ^ 2) * I₂ *
            (hausdorff2Factor * ∫⁻ x, ‖η x‖ₑ ^ (2 : ℝ) ∂frontierSurfaceMeasure Ω) := by gcongr
      _ = ENNReal.ofReal (Bζ ^ 2) * I₂ * hausdorff2Factor *
            (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
          rw [hη_L2_sq]; ring
  have htermC :
      ∫⁻ z in B₀ᶜ ×ˢ B₀, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
        ∂(volume.prod volume) ≤
      ENNReal.ofReal (Bζ ^ 2) * I₂ * hausdorff2Factor *
        (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
    have hsymm : ∀ z : NsEuc2 × NsEuc2,
        ‖gagliardoDiffQuotient 2 (1 / 2) 2 h (Prod.swap z)‖ₑ ^ (2 : ℝ) =
          ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ) := fun ⟨a, b⟩ ↦ by
      rw [Prod.swap_prod_mk, hdq_sq b a, hdq_sq a b, norm_sub_rev b a,
        show (h b - h a) ^ 2 = (h a - h b) ^ 2 by ring]
    have hswap_eq :
        ∫⁻ z in B₀ᶜ ×ˢ B₀, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
          ∂(volume.prod volume) =
        ∫⁻ z in B₀ ×ˢ B₀ᶜ, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
          ∂(volume.prod volume) := by
      have hpre : Prod.swap ⁻¹' (B₀ᶜ ×ˢ B₀) = B₀ ×ˢ B₀ᶜ := by
        ext ⟨a, b⟩; simp
      rw [← (Measure.measurePreserving_swap (μ := (volume : Measure NsEuc2))
          (ν := (volume : Measure NsEuc2))).setLIntegral_comp_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding
        (fun z ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)) (B₀ᶜ ×ˢ B₀), hpre]
      exact lintegral_congr hsymm
    rw [hswap_eq]
    exact htermB
  have hh_sem_sq :
      (gagliardoSeminorm 2 (1 / 2) 2 univ volume h) ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ)) *
        (hausdorff2Factor * hausdorff2Factor) *
          (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) η) ^ (2 : ℝ) +
      (ENNReal.ofReal (2 * Lζ ^ 2) * I₁ * hausdorff2Factor +
        2 * (ENNReal.ofReal (Bζ ^ 2) * I₂ * hausdorff2Factor)) *
          (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
    rw [hsem_sq_eq volume h]
    have hms1 : MeasurableSet (B₀ ×ˢ B₀) := measurableSet_ball.prod measurableSet_ball
    have hms2 : MeasurableSet (B₀ ×ˢ B₀ᶜ) :=
      measurableSet_ball.prod measurableSet_ball.compl
    have hms3 : MeasurableSet (B₀ᶜ ×ˢ B₀) :=
      measurableSet_ball.compl.prod measurableSet_ball
    have haem_dq : AEMeasurable
        (fun z : NsEuc2 × NsEuc2 ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ))
        (volume.prod volume) := aemeas_gagDiff_sq_ns hh_aem hh_aem
    calc ∫⁻ z : NsEuc2 × NsEuc2, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
          ∂(volume.prod volume)
      _ ≤ ∫⁻ z : NsEuc2 × NsEuc2,
            ((B₀ ×ˢ B₀).indicator
                (fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)) z +
             (B₀ ×ˢ B₀ᶜ).indicator
                (fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)) z +
             (B₀ᶜ ×ˢ B₀).indicator
                (fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)) z)
          ∂(volume.prod volume) := lintegral_mono hpart
      _ = (∫⁻ z in B₀ ×ˢ B₀, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
            ∂(volume.prod volume)) +
          (∫⁻ z in B₀ ×ˢ B₀ᶜ, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
            ∂(volume.prod volume)) +
          (∫⁻ z in B₀ᶜ ×ˢ B₀, ‖gagliardoDiffQuotient 2 (1 / 2) 2 h z‖ₑ ^ (2 : ℝ)
            ∂(volume.prod volume)) := by
          have h12 : AEMeasurable (fun z : NsEuc2 × NsEuc2 ↦
              (B₀ ×ˢ B₀).indicator (fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)) z +
              (B₀ ×ˢ B₀ᶜ).indicator (fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 h p‖ₑ ^ (2 : ℝ)) z)
              (volume.prod volume) := (haem_dq.indicator hms1).add (haem_dq.indicator hms2)
          rw [lintegral_add_left' h12, lintegral_add_left' (haem_dq.indicator hms1),
            lintegral_indicator hms1, lintegral_indicator hms2, lintegral_indicator hms3]
      _ ≤ _ := (add_le_add (add_le_add htermA htermB) htermC).trans_eq (by ring)
  have h1_nt : ENNReal.ofReal (2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ)) *
      (hausdorff2Factor * hausdorff2Factor) *
        (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) η) ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hausdorff2Factor_ne_top hausdorff2Factor_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg zero_le_two hη_sem.ne)
  have h2a_nt : ENNReal.ofReal (2 * Lζ ^ 2) * I₁ * hausdorff2Factor ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI1_lt.ne) hausdorff2Factor_ne_top
  have h2b_nt : 2 * (ENNReal.ofReal (Bζ ^ 2) * I₂ * hausdorff2Factor) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI2_lt.ne)
        hausdorff2Factor_ne_top)
  have h2_nt : (ENNReal.ofReal (2 * Lζ ^ 2) * I₁ * hausdorff2Factor +
      2 * (ENNReal.ofReal (Bζ ^ 2) * I₂ * hausdorff2Factor)) *
        (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨h2a_nt, h2b_nt⟩)
      (ENNReal.rpow_ne_top_of_nonneg zero_le_two hη_lp2.eLpNorm_lt_top.ne)
  have hh_sem_lt : gagliardoSeminorm 2 (1 / 2) 2 univ volume h < ⊤ := by
    have hsq_lt : (gagliardoSeminorm 2 (1 / 2) 2 univ volume h) ^ (2 : ℝ) < ⊤ :=
      hh_sem_sq.trans_lt (ENNReal.add_lt_top.mpr ⟨h1_nt.lt_top, h2_nt.lt_top⟩)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos zero_lt_two] at hsq_lt
    exact lt_irrefl ⊤ hsq_lt
  refine ⟨hh_memLp, hh_sem_lt, ?_⟩
  set N_L2 : ℝ := (eLpNorm η 2 (frontierSurfaceMeasure Ω)).toReal
  set N_sem : ℝ := (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) η).toReal
  have hbnorm : boundarySlobodeckijNorm (1 / 2) 2 Ω η = Real.sqrt (N_L2 ^ 2 + N_sem ^ 2) := by
    rw [boundarySlobodeckijNorm_apply]
    simp [N_L2, N_sem, ENNReal.ofReal_ofNat]
  have hL2_le_bn : N_L2 ≤ boundarySlobodeckijNorm (1 / 2) 2 Ω η := by
    rw [hbnorm]
    calc N_L2 = Real.sqrt (N_L2 ^ 2) := (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ Real.sqrt (N_L2 ^ 2 + N_sem ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg N_sem])
  have hsem_le_bn : N_sem ≤ boundarySlobodeckijNorm (1 / 2) 2 Ω η := by
    rw [hbnorm]
    calc N_sem = Real.sqrt (N_sem ^ 2) := (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ Real.sqrt (N_L2 ^ 2 + N_sem ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg N_L2])
  have hL2_real : (eLpNorm h 2 volume).toReal ≤
      Real.sqrt K_L2 * boundarySlobodeckijNorm (1 / 2) 2 Ω η := by
    have hsq_e : (eLpNorm h 2 volume) ^ (2 : ℝ) ≤
        ENNReal.ofReal (Bζ ^ 2) * hausdorff2Factor *
          (eLpNorm η 2 (frontierSurfaceMeasure Ω)) ^ (2 : ℝ) := by
      have heq : (eLpNorm h 2 volume) ^ (2 : ℝ) =
          ∫⁻ y' : NsEuc2, ‖h y'‖ₑ ^ (2 : ℝ) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hh_aem.aestronglyMeasurable,
          eLpNorm', ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
          ENNReal.rpow_one]
      rw [heq]; exact hh_L2_lint
    have hsq_r := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hausdorff2Factor_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg zero_le_two hη_lp2.eLpNorm_lt_top.ne)) hsq_e
    simp only [← ENNReal.toReal_rpow, Real.rpow_two, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg Bζ)] at hsq_r
    have hle : (eLpNorm h 2 volume).toReal ^ 2 ≤
        K_L2 * boundarySlobodeckijNorm (1 / 2) 2 Ω η ^ 2 := by
      calc (eLpNorm h 2 volume).toReal ^ 2
        _ ≤ K_L2 * N_L2 ^ 2 := hsq_r
        _ ≤ K_L2 * boundarySlobodeckijNorm (1 / 2) 2 Ω η ^ 2 := by gcongr
    calc (eLpNorm h 2 volume).toReal
      _ = Real.sqrt ((eLpNorm h 2 volume).toReal ^ 2) :=
          (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ Real.sqrt (K_L2 * boundarySlobodeckijNorm (1 / 2) 2 Ω η ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt K_L2 * boundarySlobodeckijNorm (1 / 2) 2 Ω η := by
          rw [Real.sqrt_mul (by positivity),
            Real.sqrt_sq (boundarySlobodeckijNorm_nonneg _ _ _ _)]
  have hsem_real : (gagliardoSeminorm 2 (1 / 2) 2 univ volume h).toReal ≤
      Real.sqrt (K_sem1 + K_sem2) * boundarySlobodeckijNorm (1 / 2) 2 Ω η := by
    have hsq_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1_nt, h2_nt⟩) hh_sem_sq
    rw [← ENNReal.toReal_rpow, Real.rpow_two, ENNReal.toReal_add h1_nt h2_nt,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, Real.rpow_two, Real.rpow_two,
      ENNReal.toReal_add h2a_nt h2b_nt, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hsq_r
    have hKsem1_eq : 2 * Bζ ^ 2 * (1 + M ^ 2) ^ (3 / 2 : ℝ) * (H * H) = K_sem1 := by
      simp [K_sem1, sq]
    have hKsem2_eq : 2 * Lζ ^ 2 * I₁.toReal * H + 2 * (Bζ ^ 2 * I₂.toReal * H) = K_sem2 := by
      simp [K_sem2]; ring
    rw [hKsem1_eq, hKsem2_eq] at hsq_r
    have hI1_nn : 0 ≤ I₁.toReal := ENNReal.toReal_nonneg
    have hI2_nn : 0 ≤ I₂.toReal := ENNReal.toReal_nonneg
    have hle : (gagliardoSeminorm 2 (1 / 2) 2 univ volume h).toReal ^ 2 ≤
        (K_sem1 + K_sem2) * boundarySlobodeckijNorm (1 / 2) 2 Ω η ^ 2 := by
      have h1 : K_sem1 * N_sem ^ 2 ≤ K_sem1 * boundarySlobodeckijNorm (1 / 2) 2 Ω η ^ 2 := by
        gcongr
      have h2 : K_sem2 * N_L2 ^ 2 ≤ K_sem2 * boundarySlobodeckijNorm (1 / 2) 2 Ω η ^ 2 := by
        have hK2_nn : 0 ≤ K_sem2 := by positivity
        gcongr
      linarith
    calc (gagliardoSeminorm 2 (1 / 2) 2 univ volume h).toReal
      _ = Real.sqrt ((gagliardoSeminorm 2 (1 / 2) 2 univ volume h).toReal ^ 2) :=
          (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ Real.sqrt ((K_sem1 + K_sem2) * boundarySlobodeckijNorm (1 / 2) 2 Ω η ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = Real.sqrt (K_sem1 + K_sem2) * boundarySlobodeckijNorm (1 / 2) 2 Ω η := by
          rw [Real.sqrt_mul (by positivity),
            Real.sqrt_sq (boundarySlobodeckijNorm_nonneg _ _ _ _)]
  calc (eLpNorm h 2 volume).toReal +
        (gagliardoSeminorm 2 (1 / 2) 2 univ volume h).toReal
    _ ≤ Real.sqrt K_L2 * boundarySlobodeckijNorm (1 / 2) 2 Ω η +
        Real.sqrt (K_sem1 + K_sem2) * boundarySlobodeckijNorm (1 / 2) 2 Ω η :=
        add_le_add hL2_real hsem_real
    _ = C_loc * boundarySlobodeckijNorm (1 / 2) 2 Ω η := by ring

end ChartSlobodeckijPullback

end MeasureTheory

end
