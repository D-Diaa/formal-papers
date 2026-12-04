module

public import PaperLib.Analysis.BoundedVariation.DirectionalVariation
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.WeakConvergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# Reshetnyak Lower Semicontinuity and Strict-Convergence Continuity

This module establishes Reshetnyak lower semicontinuity of `MeasureTheory.directionalVariation`
under local `L¹` convergence, Reshetnyak continuity under strict perimeter convergence (both against
bounded continuous functions on `E × E` and uniformly on compact sets and the unit sphere), and
the oscillating-rectangle sharpness witness `MeasureTheory.thinRect` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `MeasureTheory.directionalVariation_le_liminf`,
  `MeasureTheory.directionalVariation_indicator_le_liminf`: Reshetnyak lower semicontinuity under
  `L¹_loc` convergence of functions and sets of locally finite perimeter.
- `MeasureTheory.tendsto_integral_reducedBoundary_innerNormal_of_tendsto_perimeter`,
  `MeasureTheory.tendsto_integral_reducedBoundary_innerNormal_of_bounded_continuous`: Reshetnyak
  continuity under strict perimeter convergence against bounded continuous functions on `E × E`.
- `MeasureTheory.tendsto_toReal_directionalVariation_of_tendsto_perimeter`,
  `MeasureTheory.tendstoUniformlyOn_toReal_directionalVariation_of_tendsto_perimeter`,
  `MeasureTheory.tendstoUniformlyOn_sphere_toReal_directionalVariation_of_tendsto_perimeter`:
  pointwise and uniform Reshetnyak continuity of directional perimeter on compact subsets and
  the unit sphere.
- `MeasureTheory.rectBox`, `MeasureTheory.thinRect`,
  `MeasureTheory.directionalVariation_thinRect_e2`,
  `MeasureTheory.not_tendsto_directionalVariation_thinRect`,
  `MeasureTheory.exists_directionalVariation_pos_and_eq_zero`: oscillating-rectangle sharpness
  witness on `EuclideanSpace ℝ (Fin 2)` refuting continuity without strict perimeter convergence,
  together with `[Nontrivial]` non-vacuity and non-tautology witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory TauCeti TopologicalSpace TestFunction Set Filter Metric Module LineDeriv
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions
open scoped BoundedContinuousFunction symmDiff

namespace MeasureTheory

/-! ### 6. Reshetnyak Lower Semicontinuity and Strict-Convergence Continuity -/

section Reshetnyak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Reshetnyak lower semicontinuity under `L¹_loc` convergence.** -/
theorem directionalVariation_le_liminf {μ : Measure E}
    {ι : Type*} {l : Filter ι} {Ω : Opens E} {u : ι → E → ℝ} {u₀ : E → ℝ}
    (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ)
    (hfin : ∀ᶠ i in l, ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (u i) ≠ ∞)
    (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (hfin₀ : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u₀ ≠ ∞)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) (z : E) :
    directionalVariation μ Ω u₀ z ≤ liminf (fun i ↦ directionalVariation μ Ω (u i) z) l := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  rw [directionalVariation_eq_iSup hu₀ hfin₀]; refine iSup₂_le fun φ hφ ↦ ?_
  have hlim : Tendsto (fun i ↦ ∫ x in Ω, u i x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ) l
      (𝓝 (∫ x in Ω, u₀ x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ)) := by
    simp_rw [setIntegral_opens_mul_lineDeriv_eq_integral, ← lineDerivOp_apply]
    exact MeasureTheory.tendsto_integral_smul_of_tendsto_lintegral_enorm_sub
      (.of_forall fun x ↦ ((∂_{z} φ : 𝓓(Ω, ℝ)) : E →ᵇ ℝ).norm_coe_le_norm x)
      (.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
      (hu.mono fun _ hi ↦ (∂_{z} φ).integrable_smul hi)
      ((∂_{z} φ).integrable_smul hu₀).aestronglyMeasurable
      (hconv _ (∂_{z} φ).hasCompactSupport.isCompact (∂_{z} φ).tsupport_subset)
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hlim).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hu, hfin] with i hui hfini
  rw [directionalVariation_eq_iSup hui hfini]
  exact le_iSup₂ (f := fun (ψ : 𝓓(Ω, ℝ)) (_ : ∀ x, ‖ψ x‖ ≤ 1) ↦
    ENNReal.ofReal (∫ x in Ω, u i x * lineDeriv ℝ (ψ : E → ℝ) x z ∂μ)) φ hφ

/-- **Reshetnyak lower semicontinuity for sets of finite perimeter.** -/
theorem directionalVariation_indicator_le_liminf {μ : Measure E}
    {ι : Type*} {l : Filter ι} {Ω : Opens E} {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ᶠ i in l, HasLocallyFinitePerimeterOn μ Ω (s i))
    (hs₀ : HasLocallyFinitePerimeterOn μ Ω s₀)
    (h : ∀ K, IsCompact K → K ⊆ (Ω : Set E) → Tendsto (fun i ↦ μ ((s i ∆ s₀) ∩ K)) l (𝓝 0))
    (z : E) :
    directionalVariation μ Ω (s₀.indicator 1) z ≤
      liminf (fun i ↦ directionalVariation μ Ω ((s i).indicator 1) z) l := by
  refine directionalVariation_le_liminf (hs.mono fun _ hi ↦ hi.locallyIntegrableOn)
    (hs.mono fun _ hi _ ↦ hi.exists_opens_totalVariationOn_ne_top)
    hs₀.locallyIntegrableOn (fun _ ↦ hs₀.exists_opens_totalVariationOn_ne_top) (fun K hK hKΩ ↦ ?_) z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hK hKΩ)
    (fun _ ↦ bot_le) fun i ↦ ?_
  have hpt : ∀ x, ‖(s i).indicator (1 : E → ℝ) x - s₀.indicator 1 x‖ₑ =
      (s i ∆ s₀).indicator 1 x := fun x ↦ by
    by_cases h₁ : x ∈ s i <;> by_cases h₂ : x ∈ s₀ <;> simp [mem_symmDiff, h₁, h₂]
  simp_rw [hpt]
  exact (lintegral_indicator_one_le _).trans (Measure.restrict_apply' hK.isClosed.measurableSet).le

private lemma narrow_tendsto_restrict_reducedBoundary
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ i, HasLocallyFinitePerimeterOn volume ⊤ (s i))
    (hs₀ : HasLocallyFinitePerimeterOn volume ⊤ s₀) (hfin₀ : perimeter volume ⊤ s₀ < ⊤)
    (hvol : Tendsto (fun i ↦ volume (s i ∆ s₀)) l (𝓝 0))
    (hper : Tendsto (fun i ↦ perimeter volume ⊤ (s i)) l (𝓝 (perimeter volume ⊤ s₀)))
    (φ : E →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, φ x ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ (s i))))
      l (𝓝 (∫ x, φ x ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s₀)))) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  let k := finrank ℝ E - 1
  let μs : ι → Measure E := fun i ↦ μHE[k].restrict (reducedBoundary volume ⊤ (s i))
  let μ : Measure E := μHE[k].restrict (reducedBoundary volume ⊤ s₀)
  have hμ_univ : μ univ = perimeter volume ⊤ s₀ := by
    rw [Measure.restrict_apply_univ, ← hs₀.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  have hμs_univ (i : ι) : μs i univ = perimeter volume ⊤ (s i) := by
    rw [Measure.restrict_apply_univ,
      ← (hs i).perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact hfin₀⟩
  have hper_lt : ∀ᶠ i in l, perimeter volume ⊤ (s i) < ⊤ := hper.eventually (Iio_mem_nhds hfin₀)
  rcases eq_or_ne (perimeter volume ⊤ s₀) 0 with hp0 | hp0
  · have hμ0 : μ = 0 := by rw [← Measure.measure_univ_eq_zero, hμ_univ, hp0]
    have hlim0 : Tendsto (fun i ↦ (μs i).real univ) l (𝓝 0) := by
      change Tendsto (fun i ↦ (μs i univ).toReal) l (𝓝 (0 : ℝ≥0∞).toReal)
      have ht := (ENNReal.tendsto_toReal hfin₀.ne).comp hper
      simpa [Function.comp_def, hμs_univ, hp0] using ht
    have h0_rhs : ∫ x in reducedBoundary volume ⊤ s₀, φ x ∂μHE[finrank ℝ E - 1] = 0 := by
      change ∫ x, φ x ∂μ = 0; rw [hμ0, integral_zero_measure]
    rw [h0_rhs]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hlim0.const_mul ‖φ‖))
    filter_upwards [hper_lt] with i hi
    have hμsi_fin : IsFiniteMeasure (μs i) := ⟨by rw [hμs_univ]; exact hi⟩
    calc ‖∫ x, φ x ∂μs i‖ ≤ ∫ x, ‖φ x‖ ∂μs i := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : E, ‖φ‖ ∂μs i :=
          integral_mono (φ.integrable (μs i)).norm (integrable_const ‖φ‖) φ.norm_coe_le_norm
      _ = ‖φ‖ * (μs i).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  · have hpos_lt : ∀ᶠ i in l, 0 < perimeter volume ⊤ (s i) ∧ perimeter volume ⊤ (s i) < ⊤ :=
      (hper.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hp0))).and hper_lt
    let μf : FiniteMeasure E := ⟨μ, hμ_fin⟩
    let μsf : ι → FiniteMeasure E := fun i ↦
      ⟨if h : perimeter volume ⊤ (s i) < ⊤ then μs i else μ,
        by split_ifs with h <;> [exact ⟨by rw [hμs_univ]; exact h⟩; exact hμ_fin]⟩
    have hμf_ne : μf ≠ 0 := by
      rw [← FiniteMeasure.mass_ne_zero_iff]; intro hm0
      have h0 : ((μf.mass : ℝ≥0) : ℝ≥0∞) = 0 := congrArg ENNReal.ofNNReal hm0
      change ((μ univ).toNNReal : ℝ≥0∞) = 0 at h0
      rw [ENNReal.coe_toNNReal (measure_ne_top μ univ), hμ_univ] at h0
      exact hp0 h0
    have hmass : Tendsto (fun i ↦ (μsf i).mass) l (𝓝 μf.mass) := by
      have h1 : Tendsto (fun i ↦ (perimeter volume ⊤ (s i)).toNNReal) l
          (𝓝 (perimeter volume ⊤ s₀).toNNReal) :=
        ((ENNReal.tendsto_toNNReal hfin₀.ne).comp hper).congr fun _ ↦ rfl
      have hμf_mass : μf.mass = (perimeter volume ⊤ s₀).toNNReal := by
        change (μ univ).toNNReal = _; rw [hμ_univ]
      rw [hμf_mass]
      refine h1.congr' (hpos_lt.mono fun i ⟨_, hi⟩ ↦ ?_)
      change (perimeter volume ⊤ (s i)).toNNReal = ((μsf i : Measure E) univ).toNNReal
      simp [μsf, hi, hμs_univ]
    have hnorm_eq (ν : FiniteMeasure E) (hν : ν ≠ 0) (G : Set E) :
        ((ν.normalize G : ℝ≥0) : ℝ≥0∞) = (ν : Measure E) G / (ν : Measure E) univ := by
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure (ν.normalize) G,
        FiniteMeasure.toMeasure_normalize_eq_of_ne_zero ν hν, smul_apply,
        ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_inv ((FiniteMeasure.mass_ne_zero_iff ν).mpr hν),
        FiniteMeasure.ennreal_mass, div_eq_mul_inv, mul_comm]
    have hopen (G : Set E) (hG : IsOpen G) :
        μf.normalize G ≤ liminf (fun i ↦ (μsf i).normalize G) l := by
      let U : Opens E := ⟨G, hG⟩
      have hU_eq (t : Set E) (ht : HasLocallyFinitePerimeterOn volume ⊤ t) :
          μHE[k].restrict (reducedBoundary volume ⊤ t) G = perimeter volume U t := by
        have hmap := congrArg (fun m : Measure E ↦ m G)
          (map_variationMeasure_eq_restrict_reducedBoundary (⊤ : Opens E) t)
        rw [Measure.map_apply measurable_subtype_coe hG.measurableSet] at hmap
        have hincl := congrArg (fun m : Measure (⊤ : Opens E) ↦ m univ)
          (map_inclusion_variationMeasure (μ := volume) ht.1
            (fun K hK _ ↦ ht.2 K hK (subset_univ _)) (le_top : U ≤ ⊤))
        rw [Measure.map_apply (Opens.isOpenEmbedding_of_le (le_top : U ≤ ⊤)).continuous.measurable
          MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
          variationMeasure_univ (ht.1.mono_set (le_top : U ≤ ⊤))
            (fun K hK _ ↦ ht.2 K hK (subset_univ _)),
          ← perimeter_def] at hincl
        exact hmap.symm.trans hincl.symm
      have hopen_lim : μ G ≤ liminf (fun i ↦ μs i G) l := by
        rw [hU_eq s₀ hs₀]
        simp_rw [show (fun i ↦ μs i G) = (fun i ↦ perimeter volume U (s i)) from
          funext fun i ↦ hU_eq (s i) (hs i)]
        exact perimeter_le_liminf
          (.of_forall fun i ↦ (hs i).nullMeasurableSet_restrict.mono (by simp))
          (hs₀.nullMeasurableSet_restrict.mono (by simp))
          fun _ _ _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol
            (fun _ ↦ bot_le) fun _ ↦ measure_mono inter_subset_left
      refine (Filter.le_liminf_iff (u := fun i ↦ (μsf i).normalize G) (f := l)
        (x := μf.normalize G)
        (IsCoboundedUnder.of_frequently_le (a := (1 : ℝ≥0))
          (Frequently.of_forall fun i ↦ ProbabilityMeasure.apply_le_one (μsf i).normalize G))
        ⟨(0 : ℝ≥0), eventually_map.mpr
          (Eventually.of_forall fun _ ↦ (bot_le : (0 : ℝ≥0) ≤ _))⟩).mpr
        fun r hr ↦ ?_
      have hr' : (r : ℝ≥0∞) < μ G / μ univ := by
        have hcoe : ((μf.normalize G : ℝ≥0) : ℝ≥0∞) = μ G / μ univ := hnorm_eq μf hμf_ne G
        exact hcoe ▸ ENNReal.coe_lt_coe.mpr hr
      have hr_enn : (r : ℝ≥0∞) * μ univ < μ G :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl (by rw [hμ_univ]; exact hp0))
          (Or.inl (measure_ne_top μ univ))).mp hr'
      obtain ⟨r₁, hr₁_lt, hr₁_gt⟩ := exists_between hr_enn
      have hdiv_tendsto : Tendsto (fun i ↦ r₁ / μs i univ) l (𝓝 (r₁ / μ univ)) :=
        ENNReal.Tendsto.const_div (by simpa [hμ_univ, hμs_univ] using hper)
          (Or.inl (by rw [hμ_univ]; exact hfin₀.ne))
      have hr₁_div : (r : ℝ≥0∞) < r₁ / μ univ :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl (by rw [hμ_univ]; exact hp0))
          (Or.inl (measure_ne_top μ univ))).mpr hr₁_lt
      filter_upwards [eventually_lt_of_lt_liminf (hr₁_gt.trans_le hopen_lim), hpos_lt,
        hdiv_tendsto (Ioi_mem_nhds hr₁_div)] with i hiG ⟨hipos, hitop⟩ hir
      have hμsf_ne : μsf i ≠ 0 := by
        rw [← FiniteMeasure.mass_ne_zero_iff]; intro hm0
        have hm' : (μsf i : Measure E) univ = 0 := by
          rw [← (μsf i).ennreal_mass, hm0, ENNReal.coe_zero]
        simp [μsf, hitop, hμs_univ, hipos.ne'] at hm'
      rw [← ENNReal.coe_lt_coe, hnorm_eq (μsf i) hμsf_ne G]
      have hμs_eq : (μsf i : Measure E) = μs i := by simp [μsf, hitop]
      rw [hμs_eq]
      have hμsi_ne0 : μs i univ ≠ 0 := by rw [hμs_univ]; exact hipos.ne'
      have hμsi_netop : μs i univ ≠ ⊤ := by rw [hμs_univ]; exact hitop.ne
      change (r : ℝ≥0∞) < r₁ / (μs i) univ at hir
      refine hir.trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm r₁, mul_comm ((μs i) G)]
      exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hμsi_netop)
        (ENNReal.inv_ne_top.mpr hμsi_ne0) hiG
    have htend := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      ((FiniteMeasure.tendsto_normalize_iff_tendsto hμf_ne).mp
        ⟨tendsto_of_forall_isOpen_le_liminf hopen, hmass⟩)) φ
    refine htend.congr' (hper_lt.mono fun i hi ↦ ?_)
    have hμs_eq : (μsf i : Measure E) = μs i := by simp [μsf, hi]
    rw [hμs_eq]

private lemma tendsto_integral_inner_innerNormalBorel_of_tendsto_perimeter
    {ι : Type*} {l : Filter ι} {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ i, HasLocallyFinitePerimeterOn volume ⊤ (s i))
    (hs₀ : HasLocallyFinitePerimeterOn volume ⊤ s₀) (hfin₀ : perimeter volume ⊤ s₀ < ⊤)
    (hvol : Tendsto (fun i ↦ volume (s i ∆ s₀)) l (𝓝 0))
    (hper : Tendsto (fun i ↦ perimeter volume ⊤ (s i)) l (𝓝 (perimeter volume ⊤ s₀)))
    {g : E → E} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun i ↦ ∫ x, ⟪g x, innerNormalBorel volume ⊤ (s i) x⟫
        ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ (s i)))) l
      (𝓝 (∫ x, ⟪g x, innerNormalBorel volume ⊤ s₀ x⟫
        ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s₀)))) := by
  let k := finrank ℝ E - 1
  have hint_eq (t : Set E) :
      (∫ x, ⟪g x, innerNormalBorel volume ⊤ t x⟫ ∂(μHE[k].restrict (reducedBoundary volume ⊤ t))) =
        ∫ x : (⊤ : Opens E), ⟪g x, polarDensity volume ⊤ (t.indicator 1) x⟫
          ∂variationMeasure volume ⊤ (t.indicator 1) := by
    have hm : AEStronglyMeasurable (fun x : E ↦ ⟪g x, innerNormalBorel volume ⊤ t x⟫)
        (Measure.map ((↑) : (⊤ : Opens E) → E) (variationMeasure volume ⊤ (t.indicator 1))) :=
      (continuous_inner.measurable.comp
        (hg.measurable.prodMk measurable_innerNormalBorel)).aestronglyMeasurable
    rw [← map_variationMeasure_eq_restrict_reducedBoundary (⊤ : Opens E) t,
      integral_map continuous_subtype_val.aemeasurable hm]
    exact integral_congr_ae (ae_innerNormalBorel_eq_polarDensity.mono fun _ hx ↦ by
      dsimp only; rw [hx])
  have hint_eq' (t : Set E) :
      (∫ x, ⟪g x, innerNormalBorel volume ⊤ t x⟫
          ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ t))) =
        ∫ x : (⊤ : Opens E), ⟪g x, polarDensity volume ⊤ (t.indicator 1) x⟫
          ∂variationMeasure volume ⊤ (t.indicator 1) := hint_eq t
  simp_rw [hint_eq']
  refine tendsto_integral_inner_polarDensity_of_tendsto_lintegral_enorm_sub
    (fun i ↦ (hs i).1) (fun i _ ↦ (hs i).2 _) hs₀.1 ?_ ?_ hg hgc (subset_univ _)
  · intro K _ _; refine ⟨⊤, subset_univ _, le_rfl, (perimeter volume ⊤ s₀).toNNReal + 1, ?_⟩
    filter_upwards [hper (Iio_mem_nhds (ENNReal.lt_add_right hfin₀.ne one_ne_zero))] with i hi
    rw [← perimeter_def]
    exact hi.le.trans (by rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal hfin₀.ne])
  · intro K _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol
      (fun _ ↦ bot_le) fun i ↦ ?_
    have hpt : ∀ x, ‖(s i).indicator (1 : E → ℝ) x - s₀.indicator 1 x‖ₑ =
        (s i ∆ s₀).indicator 1 x :=
      fun x ↦ by by_cases h₁ : x ∈ s i <;> by_cases h₂ : x ∈ s₀ <;> simp [mem_symmDiff, h₁, h₂]
    simp_rw [hpt]; exact (lintegral_indicator_one_le _).trans (Measure.restrict_le_self (s i ∆ s₀))

private lemma l2_integral_innerNormalBorel_sub_eq
    (t : Set E) (ht : perimeter volume ⊤ t < ⊤) (ht_lfp : HasLocallyFinitePerimeterOn volume ⊤ t)
    {g : E → E} (hg : Continuous g) {B : ℝ} (hgB : ∀ x, ‖g x‖ ≤ B) :
    ∫ x, ‖innerNormalBorel volume ⊤ t x - g x‖ ^ 2
        ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ t)) =
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ t)).real univ -
        2 * ∫ x, ⟪g x, innerNormalBorel volume ⊤ t x⟫
          ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ t)) +
        ∫ x, ‖g x‖ ^ 2 ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ t)) := by
  let μ := μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ t)
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ,
      ← ht_lfp.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
    exact ht⟩
  have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) μ := integrable_const 1
  have h2 : Integrable (fun x : E ↦ 2 * ⟪g x, innerNormalBorel volume ⊤ t x⟫) μ :=
    Integrable.of_bound ((hg.aestronglyMeasurable.inner
      measurable_innerNormalBorel.aestronglyMeasurable).const_mul 2) (2 * max B 0)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        calc 2 * |⟪g x, innerNormalBorel volume ⊤ t x⟫|
            ≤ 2 * (‖g x‖ * ‖innerNormalBorel volume ⊤ t x‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * (max B 0 * 1) := by
              gcongr
              · exact (hgB x).trans (le_max_left _ _)
              · exact norm_innerNormalBorel_le_one _ _ _ _
          _ = 2 * max B 0 := by ring)
  have h3 : Integrable (fun x : E ↦ ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hg.norm.pow 2).aestronglyMeasurable ((max B 0) ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (g x), (hgB x).trans (le_max_left B 0)])
  have hae : (fun x : E ↦ ‖innerNormalBorel volume ⊤ t x - g x‖ ^ 2) =ᵐ[μ]
      (fun x : E ↦ 1 - 2 * ⟪g x, innerNormalBorel volume ⊤ t x⟫ + ‖g x‖ ^ 2) :=
    (ae_norm_innerNormalBorel_eq_one_restrict_reducedBoundary ⊤ t).mono fun x hx ↦ by
      dsimp only; rw [norm_sub_sq_real, hx, one_pow, real_inner_comm]
  rw [integral_congr_ae hae,
    integral_add (f := fun x ↦ 1 - 2 * ⟪g x, innerNormalBorel volume ⊤ t x⟫)
      (g := fun x ↦ ‖g x‖ ^ 2) (h1.sub h2) h3,
    integral_sub h1 h2, integral_const, smul_eq_mul, mul_one, integral_const_mul]

private lemma abs_integral_f_innerNormalBorel_sub_le
    {μ : Measure E} [IsFiniteMeasure μ] {ν' g : E → E}
    (hν'_meas : Measurable ν') (hν'_ae : ∀ᵐ x ∂μ, ‖ν' x‖ = 1)
    (hg_cont : Continuous g) {B : ℝ} (hgB : ∀ x, ‖g x‖ ≤ B)
    (f : E × E →ᵇ ℝ) {M : ℝ} (hM : ∀ p, |f p| ≤ M)
    {χ : E →ᵇ ℝ} (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {K : Set E} (hχK : ∀ x, χ x ≠ 0 → x ∈ K)
    {δ η' : ℝ} (hδ : 0 < δ) (hη' : 0 ≤ η')
    (hf_unif : ∀ x ∈ K, ∀ v ∈ closedBall (0 : E) 1, ∀ w : E,
      |f (x, v) - f (x, w)| ≤ η' + (2 * M / δ ^ 2) * ‖v - w‖ ^ 2) :
    |∫ x, f (x, ν' x) ∂μ - ∫ x, f (x, g x) ∂μ| ≤
      2 * M * ∫ x, (1 - χ x) ∂μ + η' * μ.real univ +
        (2 * M / δ ^ 2) * ∫ x, ‖ν' x - g x‖ ^ 2 ∂μ := by
  have hint_ν : Integrable (fun x ↦ f (x, ν' x)) μ := Integrable.of_bound
    (f.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hν'_meas.aestronglyMeasurable))
    (max M 0) (Eventually.of_forall fun x ↦ (hM _).trans (le_max_left _ _))
  have hint_g : Integrable (fun x ↦ f (x, g x)) μ := Integrable.of_bound
    (f.continuous.comp (continuous_id.prodMk hg_cont)).aestronglyMeasurable (max M 0)
    (Eventually.of_forall fun x ↦ (hM _).trans (le_max_left _ _))
  have hχ_int : Integrable (fun x ↦ 2 * M * (1 - χ x)) μ :=
    ((integrable_const (1 : ℝ)).sub (χ.integrable μ)).const_mul (2 * M)
  have hsq_int : Integrable (fun x ↦ (2 * M / δ ^ 2) * ‖ν' x - g x‖ ^ 2) μ :=
    (Integrable.of_bound
      ((hν'_meas.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable).norm.pow 2)
      ((1 + max B 0) ^ 2) <| hν'_ae.mono fun x hx ↦ by
        change |‖ν' x - g x‖ ^ 2| ≤ (1 + max B 0) ^ 2
        rw [abs_of_nonneg (sq_nonneg _)]
        have htri : ‖ν' x - g x‖ ≤ 1 + max B 0 :=
          (norm_sub_le _ _).trans (add_le_add hx.le ((hgB x).trans (le_max_left _ _)))
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2).const_mul _
  rw [← integral_sub hint_ν hint_g]
  calc |∫ x, (f (x, ν' x) - f (x, g x)) ∂μ|
      ≤ ∫ x, |f (x, ν' x) - f (x, g x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (2 * M * (1 - χ x) + η' + (2 * M / δ ^ 2) * ‖ν' x - g x‖ ^ 2) ∂μ := by
        refine integral_mono_ae (hint_ν.sub hint_g).abs
          ((hχ_int.add (integrable_const η')).add hsq_int) ?_
        filter_upwards [hν'_ae] with x hx
        have h1χ : 0 ≤ 1 - χ x := by linarith [(hχ01 x).2]
        by_cases hχ0 : χ x = 0
        · have hbd : |f (x, ν' x) - f (x, g x)| ≤ 2 * M :=
            (abs_sub _ _).trans (by linarith [hM (x, ν' x), hM (x, g x)])
          have hsq_nn : 0 ≤ (2 * M / δ ^ 2) * ‖ν' x - g x‖ ^ 2 := by
            have := (abs_nonneg (f (0, 0))).trans (hM _); positivity
          rw [hχ0, sub_zero, mul_one]; linarith
        · have hbd := hf_unif x (hχK x hχ0) (ν' x) (by simp [hx]) (g x)
          have hχ_nn : 0 ≤ 2 * M * (1 - χ x) := by
            have := (abs_nonneg (f (0, 0))).trans (hM _); positivity
          linarith
    _ = 2 * M * ∫ x, (1 - χ x) ∂μ + η' * μ.real univ +
          (2 * M / δ ^ 2) * ∫ x, ‖ν' x - g x‖ ^ 2 ∂μ := by
        rw [integral_add (f := fun x ↦ 2 * M * (1 - χ x) + η')
            (g := fun x ↦ 2 * M / δ ^ 2 * ‖ν' x - g x‖ ^ 2)
            (hχ_int.add (integrable_const η')) hsq_int,
          integral_add (f := fun x ↦ 2 * M * (1 - χ x)) (g := fun _ ↦ η')
            hχ_int (integrable_const η'),
          integral_const_mul, integral_const, smul_eq_mul, mul_comm η',
          integral_const_mul (2 * M / δ ^ 2) (fun x ↦ ‖ν' x - g x‖ ^ 2)]

/-- **Reshetnyak continuity under strict perimeter convergence.** -/
theorem tendsto_integral_reducedBoundary_innerNormal_of_tendsto_perimeter
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ i, HasLocallyFinitePerimeterOn volume ⊤ (s i))
    (hs₀ : HasLocallyFinitePerimeterOn volume ⊤ s₀) (hfin₀ : perimeter volume ⊤ s₀ < ⊤)
    (hvol : Tendsto (fun i ↦ volume (s i ∆ s₀)) l (𝓝 0))
    (hper : Tendsto (fun i ↦ perimeter volume ⊤ (s i)) l (𝓝 (perimeter volume ⊤ s₀)))
    (f : E × E →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x in reducedBoundary volume ⊤ (s i),
        f (x, innerNormal volume ⊤ (s i) x) ∂μHE[finrank ℝ E - 1]) l
      (𝓝 (∫ x in reducedBoundary volume ⊤ s₀,
        f (x, innerNormal volume ⊤ s₀ x) ∂μHE[finrank ℝ E - 1])) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  let k := finrank ℝ E - 1
  let μs : ι → Measure E := fun i ↦ μHE[k].restrict (reducedBoundary volume ⊤ (s i))
  let μ : Measure E := μHE[k].restrict (reducedBoundary volume ⊤ s₀)
  let νs : ι → E → E := fun i ↦ innerNormalBorel volume ⊤ (s i)
  let ν : E → E := innerNormalBorel volume ⊤ s₀
  have hμ_univ : μ univ = perimeter volume ⊤ s₀ := by
    rw [Measure.restrict_apply_univ, ← hs₀.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  have hμs_univ (i : ι) : μs i univ = perimeter volume ⊤ (s i) := by
    rw [Measure.restrict_apply_univ,
      ← (hs i).perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact hfin₀⟩
  have hrewrite (t : Set E) :
      (∫ x in reducedBoundary volume ⊤ t, f (x, innerNormal volume ⊤ t x) ∂μHE[finrank ℝ E - 1]) =
        ∫ x, f (x, innerNormalBorel volume ⊤ t x)
          ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ t)) :=
    setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x hx ↦ by
      rw [innerNormalBorel_of_mem hx]
  simp_rw [hrewrite]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let M : ℝ := ‖f‖ + 1; have hM : 0 < M := by positivity
  have hf_bound (p : E × E) : |f p| ≤ M :=
    (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm p).trans (by linarith)
  let P₀ : ℝ := μ.real univ; let η' : ℝ := ε / (8 * (P₀ + 1)); have hη' : 0 < η' := by positivity
  let η : ℝ := ε / (16 * M + 1); have hη : 0 < η := by positivity
  have hball_lim : Tendsto (fun n : ℕ ↦ μ (closedBall (0 : E) n)ᶜ) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ ↦ (closedBall (0 : E) n)ᶜ)
      (fun n ↦ measurableSet_closedBall.compl.nullMeasurableSet)
      (fun _ _ hmn ↦ compl_subset_compl.mpr (closedBall_subset_closedBall (by exact_mod_cast hmn)))
      ⟨0, measure_ne_top μ _⟩
    rw [show (⋂ n : ℕ, (closedBall (0 : E) n)ᶜ) = ∅ by
      rw [← compl_iUnion, iUnion_closedBall_nat, compl_univ], measure_empty] at h1
    exact h1
  obtain ⟨R₀, hR₀⟩ := ((tendsto_order.1 hball_lim).2 (ENNReal.ofReal η) (by positivity)).exists
  let R : ℝ := (R₀ : ℝ) + 1; let K : Set E := closedBall (0 : E) (R + 1)
  let χfn : E → ℝ := fun x ↦ max 0 (min 1 (R + 1 - ‖x‖))
  have hχ_01 (x : E) : 0 ≤ χfn x ∧ χfn x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let χ : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup χfn (by fun_prop) 1 fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ_01 x).1]; exact (hχ_01 x).2
  have hχK (x : E) (hx : χ x ≠ 0) : x ∈ K := by
    rw [mem_closedBall_zero_iff]; by_contra! hgt
    exact hx (by
      simp [χ, χfn, min_eq_right ((show R + 1 - ‖x‖ ≤ 0 by linarith).trans zero_le_one), hgt.le])
  have hχ_tail_μ : ∫ x, (1 - χ x) ∂μ ≤ η := by
    have hle_ind : ∀ x, 1 - χ x ≤ (closedBall (0 : E) R₀)ᶜ.indicator (1 : E → ℝ) x := fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : E) R₀
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hx)]
        rw [mem_closedBall_zero_iff] at hx
        simp [χ, χfn, min_eq_left (show 1 ≤ R + 1 - ‖x‖ by dsimp [R]; linarith)]
      · rw [indicator_of_mem hx, Pi.one_apply]
        have hnn : 0 ≤ χ x := (hχ_01 x).1
        linarith
    calc ∫ x, (1 - χ x) ∂μ ≤ ∫ x, (closedBall (0 : E) R₀)ᶜ.indicator (1 : E → ℝ) x ∂μ :=
          integral_mono ((integrable_const 1).sub (χ.integrable μ))
            ((integrable_indicator_iff measurableSet_closedBall.compl).mpr
              (integrableOn_const (measure_ne_top μ _))) hle_ind
      _ ≤ η := by
          rw [integral_indicator_one measurableSet_closedBall.compl, measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal hη.le hR₀.le
  obtain ⟨δ₀, hδ₀, hf_δ₀⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) (R + 1) |>.prod
      (isCompact_closedBall (0 : E) 2)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn) η' hη'
  let δ : ℝ := min 1 δ₀; have hδ : 0 < δ := lt_min one_pos hδ₀
  have hf_unif : ∀ x ∈ K, ∀ v ∈ closedBall (0 : E) 1, ∀ w : E,
      |f (x, v) - f (x, w)| ≤ η' + (2 * M / δ ^ 2) * ‖v - w‖ ^ 2 := by
    intro x hxK v hv w; rcases lt_or_ge ‖v - w‖ δ with hlt | hge
    · have hw2 : w ∈ closedBall (0 : E) 2 := by
        rw [mem_closedBall_zero_iff] at hv ⊢
        calc ‖w‖ = ‖v - (v - w)‖ := by simp
          _ ≤ ‖v‖ + ‖v - w‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith [hlt, min_le_left (1 : ℝ) δ₀]
      have hdist : dist (x, v) (x, w) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        exact hlt.trans_le (min_le_right _ _)
      have hfx := hf_δ₀ (x, v) ⟨hxK, mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))⟩ (x, w) ⟨hxK, hw2⟩ hdist
      rw [Real.dist_eq] at hfx; have hsq : 0 ≤ (2 * M / δ ^ 2) * ‖v - w‖ ^ 2 := by positivity
      linarith
    · have hbd : |f (x, v) - f (x, w)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hf_bound (x, v), hf_bound (x, w)])
      have h1 : 1 ≤ ‖v - w‖ ^ 2 / δ ^ 2 :=
        (one_le_div (sq_pos_of_pos hδ)).mpr (sq_le_sq' (by linarith) hge)
      calc |f (x, v) - f (x, w)| ≤ 2 * M * 1 := by linarith
        _ ≤ 2 * M * (‖v - w‖ ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * M / δ ^ 2) * ‖v - w‖ ^ 2 := by ring
        _ ≤ η' + (2 * M / δ ^ 2) * ‖v - w‖ ^ 2 := le_add_of_nonneg_left hη'.le
  let τ : ℝ := ε / (16 * (2 * M / δ ^ 2 + 1))
  have hτ : 0 < τ := by positivity
  have hν_memLp : MemLp ν (ENNReal.ofReal 2) μ :=
    MemLp.of_bound measurable_innerNormalBorel.aestronglyMeasurable 1
      (Eventually.of_forall (norm_innerNormalBorel_le_one volume ⊤ s₀))
  obtain ⟨g, hg_supp, hg_l2, hg_cont, _⟩ := hν_memLp.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) hτ
  simp only [Real.rpow_two] at hg_l2
  obtain ⟨B, hgB⟩ := hg_supp.exists_bound_of_continuous hg_cont
  let fg : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ f (x, g x))
    (f.continuous.comp (continuous_id.prodMk hg_cont)) M (fun x ↦ hf_bound (x, g x))
  let gsq : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ‖g x‖ ^ 2)
    (hg_cont.norm.pow 2) ((max B 0) ^ 2) fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (g x), (hgB x).trans (le_max_left B 0)]
  have hgsq_eq (t : Set E) :
      ∫ x, gsq x ∂(μHE[k].restrict (reducedBoundary volume ⊤ t)) =
        ∫ x, ‖g x‖ ^ 2 ∂(μHE[k].restrict (reducedBoundary volume ⊤ t)) := rfl
  have hl2_lim :
      Tendsto (fun i ↦ ∫ x, ‖νs i x - g x‖ ^ 2 ∂μs i) l (𝓝 (∫ x, ‖ν x - g x‖ ^ 2 ∂μ)) := by
    have hm_lim : Tendsto (fun i ↦ (μs i).real univ) l (𝓝 (μ.real univ)) := by
      simp only [measureReal_def, hμ_univ, hμs_univ]
      exact ((ENNReal.tendsto_toReal hfin₀.ne).comp hper).congr fun _ ↦ rfl
    have hlim_rhs := (hm_lim.sub ((tendsto_integral_inner_innerNormalBorel_of_tendsto_perimeter
      hs hs₀ hfin₀ hvol hper hg_cont hg_supp).const_mul 2)).add
      (narrow_tendsto_restrict_reducedBoundary hs hs₀ hfin₀ hvol hper gsq)
    have hg_eq_meas (t : Set E) :
        (∫ x in reducedBoundary volume ⊤ t, gsq x ∂μHE[finrank ℝ E - 1]) =
          ∫ x, ‖g x‖ ^ 2 ∂(μHE[k].restrict (reducedBoundary volume ⊤ t)) := rfl
    simp_rw [hg_eq_meas] at hlim_rhs
    rw [← l2_integral_innerNormalBorel_sub_eq s₀ hfin₀ hs₀ hg_cont hgB] at hlim_rhs
    exact hlim_rhs.congr' ((hper.eventually (Iio_mem_nhds hfin₀)).mono fun i hi ↦
      (l2_integral_innerNormalBorel_sub_eq (s i) hi (hs i) hg_cont hgB).symm)
  have h1χ_lim := narrow_tendsto_restrict_reducedBoundary hs hs₀ hfin₀ hvol hper
    (BoundedContinuousFunction.const E (1 : ℝ) - χ)
  have hfg_lim := narrow_tendsto_restrict_reducedBoundary hs hs₀ hfin₀ hvol hper fg
  have hmass_real : Tendsto (fun i ↦ (μs i).real univ) l (𝓝 P₀) := by
    simp only [P₀, measureReal_def, hμ_univ, hμs_univ]
    exact ((ENNReal.tendsto_toReal hfin₀.ne).comp hper).congr fun _ ↦ rfl
  have hχ_lt_bd : ∫ x, (BoundedContinuousFunction.const E (1 : ℝ) - χ) x ∂μ < 2 * η := by
    change ∫ x, (1 - χ x) ∂μ < 2 * η
    linarith [hχ_tail_μ]
  have hν_lt_bd : ∫ x, ‖ν x - g x‖ ^ 2 ∂μ < 2 * τ := by linarith [hg_l2]
  filter_upwards [hper.eventually (Iio_mem_nhds hfin₀),
    hmass_real (Iio_mem_nhds (by linarith : P₀ < P₀ + 1)),
    h1χ_lim (Iio_mem_nhds hχ_lt_bd),
    hl2_lim (Iio_mem_nhds hν_lt_bd),
    Metric.tendsto_nhds.mp hfg_lim (ε / 8) (by positivity)]
    with i hi_top hi_mass hi_tail hi_l2 hi_fg
  have hμsi_fin : IsFiniteMeasure (μs i) := ⟨by rw [hμs_univ]; exact hi_top⟩
  have h_err_μ := (abs_integral_f_innerNormalBorel_sub_le measurable_innerNormalBorel
    (ae_norm_innerNormalBorel_eq_one_restrict_reducedBoundary ⊤ s₀)
    hg_cont hgB f hf_bound hχ_01 hχK hδ hη'.le hf_unif).trans
    (by gcongr : _ ≤ 2 * M * η + η' * P₀ + (2 * M / δ ^ 2) * τ)
  have h_err_μi := (abs_integral_f_innerNormalBorel_sub_le measurable_innerNormalBorel
    (ae_norm_innerNormalBorel_eq_one_restrict_reducedBoundary ⊤ (s i))
    hg_cont hgB f hf_bound hχ_01 hχK hδ hη'.le hf_unif).trans
    (by
      gcongr
      · exact (show ∫ x, (1 - χ x) ∂μs i =
          ∫ x, ((BoundedContinuousFunction.const E (1 : ℝ) - χ) x) ∂μs i from rfl) ▸ hi_tail.le
      · exact hi_mass.le
      · exact hi_l2.le
      : _ ≤ 2 * M * (2 * η) + η' * (P₀ + 1) + (2 * M / δ ^ 2) * (2 * τ))
  have h1 : 2 * M * η < ε / 8 := by
    dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have h2 : 2 * M * (2 * η) < ε / 4 := by
    dsimp [η]; rw [show 2 * M * (2 * (ε / (16 * M + 1))) = (4 * M * ε) / (16 * M + 1) by ring,
      div_lt_iff₀ (by positivity)]; nlinarith
  have h3 : η' * (P₀ + 1) = ε / 8 := by
    have hP : P₀ + 1 ≠ 0 := by positivity
    dsimp [η']; field_simp [hP]
  have h4 : η' * P₀ ≤ ε / 8 := (mul_le_mul_of_nonneg_left (by linarith) hη'.le).trans_eq h3
  have h5 : (2 * M / δ ^ 2) * τ < ε / 16 := by
    dsimp [τ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  rw [Real.dist_eq] at hi_fg ⊢
  change |∫ x, f (x, νs i x) ∂μs i - ∫ x, f (x, ν x) ∂μ| < ε
  have h_err_μ' : |∫ x, f (x, ν x) ∂μ - ∫ x, fg x ∂μ| ≤
      2 * M * η + η' * P₀ + (2 * M / δ ^ 2) * τ := h_err_μ
  have h_err_μi' : |∫ x, f (x, νs i x) ∂μs i - ∫ x, fg x ∂μs i| ≤
      2 * M * (2 * η) + η' * (P₀ + 1) + (2 * M / δ ^ 2) * (2 * τ) := h_err_μi
  have hi_fg' : |∫ x, fg x ∂μs i - ∫ x, fg x ∂μ| < ε / 8 := hi_fg
  calc |∫ x, f (x, νs i x) ∂μs i - ∫ x, f (x, ν x) ∂μ|
      ≤ |∫ x, f (x, νs i x) ∂μs i - ∫ x, fg x ∂μs i| +
          |∫ x, fg x ∂μs i - ∫ x, fg x ∂μ| + |∫ x, fg x ∂μ - ∫ x, f (x, ν x) ∂μ| :=
        (abs_sub_le _ _ _).trans (add_le_add_left (abs_sub_le _ _ _) _)
    _ < ε := by rw [abs_sub_comm (∫ x, fg x ∂μ) (∫ x, f (x, ν x) ∂μ)]; linarith

/-- Unbundled continuous bounded function version of
`tendsto_integral_reducedBoundary_innerNormal_of_tendsto_perimeter`. -/
theorem tendsto_integral_reducedBoundary_innerNormal_of_bounded_continuous
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ i, NullMeasurableSet (s i) volume) (hs₀ : NullMeasurableSet s₀ volume)
    (hfin : ∀ i, perimeter volume ⊤ (s i) < ⊤) (hfin₀ : perimeter volume ⊤ s₀ < ⊤)
    (hvol : Tendsto (fun i ↦ volume (s i ∆ s₀)) l (𝓝 0))
    (hper : Tendsto (fun i ↦ perimeter volume ⊤ (s i)) l (𝓝 (perimeter volume ⊤ s₀)))
    {f : E × E → ℝ} (hf : Continuous f) {C : ℝ} (hfC : ∀ p, |f p| ≤ C) :
    Tendsto (fun i ↦ ∫ x in reducedBoundary volume ⊤ (s i),
        f (x, innerNormal volume ⊤ (s i) x) ∂μHE[finrank ℝ E - 1]) l
      (𝓝 (∫ x in reducedBoundary volume ⊤ s₀,
        f (x, innerNormal volume ⊤ s₀ x) ∂μHE[finrank ℝ E - 1])) :=
  tendsto_integral_reducedBoundary_innerNormal_of_tendsto_perimeter
    (fun i ↦ HasLocallyFinitePerimeterOn.of_perimeter_ne_top (by simpa using hs i) (hfin i).ne)
    (HasLocallyFinitePerimeterOn.of_perimeter_ne_top (by simpa using hs₀) hfin₀.ne)
    hfin₀ hvol hper (BoundedContinuousFunction.ofNormedAddCommGroup f hf (max C 0) fun p ↦
      (Real.norm_eq_abs _ ▸ hfC p).trans (le_max_left _ _))

/-- **Pointwise Reshetnyak continuity of directional perimeter.** -/
theorem tendsto_toReal_directionalVariation_of_tendsto_perimeter
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ i, HasLocallyFinitePerimeterOn volume ⊤ (s i))
    (hs₀ : HasLocallyFinitePerimeterOn volume ⊤ s₀)
    (hfin : ∀ i, perimeter volume ⊤ (s i) < ⊤) (hfin₀ : perimeter volume ⊤ s₀ < ⊤)
    (hvol : Tendsto (fun i ↦ volume (s i ∆ s₀)) l (𝓝 0))
    (hper : Tendsto (fun i ↦ perimeter volume ⊤ (s i)) l (𝓝 (perimeter volume ⊤ s₀))) (z : E) :
    Tendsto (fun i ↦ (directionalVariation volume ⊤ ((s i).indicator 1) z).toReal) l
      (𝓝 (directionalVariation volume ⊤ (s₀.indicator 1) z).toReal) := by
  let fzFn : E × E → ℝ := fun p ↦ |⟪z, (max 1 ‖p.2‖)⁻¹ • p.2⟫|
  have hfz_cont : Continuous fzFn := Continuous.abs ((continuous_const (y := z)).inner
    (Continuous.smul ((continuous_const.max (continuous_norm.comp continuous_snd)).inv₀
      fun _ ↦ by positivity) continuous_snd))
  let fz : E × E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup fzFn hfz_cont ‖z‖ fun p ↦ by
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_real_inner_le_norm z _).trans (mul_le_of_le_one_right (norm_nonneg z) ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ (le_max_right 1 ‖p.2‖) (by positivity)
  have hlim :=
    tendsto_integral_reducedBoundary_innerNormal_of_tendsto_perimeter hs hs₀ hfin₀ hvol hper fz
  have hfz_eq (t : Set E) (ht : perimeter volume ⊤ t < ⊤) :
      (∫ x in reducedBoundary volume ⊤ t, fz (x, innerNormal volume ⊤ t x) ∂μHE[finrank ℝ E - 1]) =
        (directionalVariation volume ⊤ (t.indicator 1) z).toReal := by
    rw [toReal_directionalVariation_indicator_eq_integral_reducedBoundary ht.ne z]
    exact setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun _ hx ↦ by
      simp [fz, fzFn, norm_innerNormal hx]
  rw [hfz_eq s₀ hfin₀] at hlim
  exact hlim.congr fun i ↦ hfz_eq (s i) (hfin i)

/-- **Uniform Reshetnyak continuity on compact sets.** -/
theorem tendstoUniformlyOn_toReal_directionalVariation_of_tendsto_perimeter
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ i, HasLocallyFinitePerimeterOn volume ⊤ (s i))
    (hs₀ : HasLocallyFinitePerimeterOn volume ⊤ s₀)
    (hfin : ∀ i, perimeter volume ⊤ (s i) < ⊤) (hfin₀ : perimeter volume ⊤ s₀ < ⊤)
    (hvol : Tendsto (fun i ↦ volume (s i ∆ s₀)) l (𝓝 0))
    (hper : Tendsto (fun i ↦ perimeter volume ⊤ (s i)) l (𝓝 (perimeter volume ⊤ s₀)))
    {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i z ↦ (directionalVariation volume ⊤ ((s i).indicator 1) z).toReal)
      (fun z ↦ (directionalVariation volume ⊤ (s₀.indicator 1) z).toReal) l K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let M : ℝ := (perimeter volume ⊤ s₀).toReal + 1; have hM : 0 < M := by positivity
  let δ : ℝ := ε / (3 * M); have hδ : 0 < δ := by positivity
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z ↦ ball z δ) (fun _ ↦ isOpen_ball)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_ball_self hδ⟩)
  have hper_real : Tendsto (fun i ↦ (perimeter volume ⊤ (s i)).toReal) l
      (𝓝 (perimeter volume ⊤ s₀).toReal) :=
    ((ENNReal.tendsto_toReal hfin₀.ne).comp hper).congr fun _ ↦ rfl
  have hev_pt : ∀ᶠ i in l, ∀ z ∈ t,
      dist ((directionalVariation volume ⊤ (s₀.indicator 1) z).toReal)
        ((directionalVariation volume ⊤ ((s i).indicator 1) z).toReal) < ε / 3 :=
    (eventually_all_finset t).mpr fun z _ ↦ by
      simpa only [dist_comm] using Metric.tendsto_nhds.mp
        (tendsto_toReal_directionalVariation_of_tendsto_perimeter hs hs₀ hfin hfin₀ hvol hper z)
        (ε / 3) (by positivity)
  filter_upwards [hper_real (Iio_mem_nhds (by linarith : (perimeter volume ⊤ s₀).toReal < M)),
    hev_pt] with i hiM hipt x hxK
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht hxK)
  have hlip0 := abs_toReal_directionalVariation_sub_le (μ := volume) (Ω := ⊤)
    (u := s₀.indicator 1) (by simpa [perimeter_def] using hfin₀.ne) z x
  have hlipi := abs_toReal_directionalVariation_sub_le (μ := volume) (Ω := ⊤)
    (u := (s i).indicator 1) (by simpa [perimeter_def] using (hfin i).ne) z x
  rw [← perimeter_def] at hlip0 hlipi
  have hdzx : ‖z - x‖ < δ := by rw [mem_ball, dist_comm, dist_eq_norm] at hxz; exact hxz
  have h0_bound : |(directionalVariation volume ⊤ (s₀.indicator 1) z).toReal -
      (directionalVariation volume ⊤ (s₀.indicator 1) x).toReal| < ε / 3 :=
    hlip0.trans_lt ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hdzx hM).trans_eq (by dsimp [δ]; field_simp)))
  have hi_bound : |(directionalVariation volume ⊤ ((s i).indicator 1) z).toReal -
      (directionalVariation volume ⊤ ((s i).indicator 1) x).toReal| < ε / 3 :=
    hlipi.trans_lt ((mul_le_mul_of_nonneg_right hiM.le (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hdzx hM).trans_eq (by dsimp [δ]; field_simp)))
  have hpt_z := Real.dist_eq _ _ ▸ hipt z hzt; rw [Real.dist_eq]
  let f₀ : E → ℝ := fun y ↦ (directionalVariation volume ⊤ (s₀.indicator 1) y).toReal
  let fi : E → ℝ := fun y ↦ (directionalVariation volume ⊤ ((s i).indicator 1) y).toReal
  change |f₀ x - fi x| < ε
  calc |f₀ x - fi x|
      ≤ |f₀ x - f₀ z| + |f₀ z - fi x| := abs_sub_le _ _ _
    _ ≤ |f₀ x - f₀ z| + (|f₀ z - fi z| + |fi z - fi x|) := by
        gcongr; exact abs_sub_le _ _ _
    _ = |f₀ z - f₀ x| + |f₀ z - fi z| + |fi z - fi x| := by
        rw [abs_sub_comm (f₀ x) (f₀ z)]; ring
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h0_bound hpt_z) hi_bound
    _ = ε := by ring

/-- Uniform Reshetnyak convergence on the unit sphere `Metric.sphere 0 1`. -/
theorem tendstoUniformlyOn_sphere_toReal_directionalVariation_of_tendsto_perimeter
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ i, HasLocallyFinitePerimeterOn volume ⊤ (s i))
    (hs₀ : HasLocallyFinitePerimeterOn volume ⊤ s₀)
    (hfin : ∀ i, perimeter volume ⊤ (s i) < ⊤) (hfin₀ : perimeter volume ⊤ s₀ < ⊤)
    (hvol : Tendsto (fun i ↦ volume (s i ∆ s₀)) l (𝓝 0))
    (hper : Tendsto (fun i ↦ perimeter volume ⊤ (s i)) l (𝓝 (perimeter volume ⊤ s₀))) :
    TendstoUniformlyOn (fun i z ↦ (directionalVariation volume ⊤ ((s i).indicator 1) z).toReal)
      (fun z ↦ (directionalVariation volume ⊤ (s₀.indicator 1) z).toReal) l (Metric.sphere 0 1) :=
  tendstoUniformlyOn_toReal_directionalVariation_of_tendsto_perimeter
    hs hs₀ hfin hfin₀ hvol hper (isCompact_sphere 0 1)

end Reshetnyak

/-! ### 7. Sharpness and `[Nontrivial]` Witnesses -/

section Witnesses

private noncomputable def eRect : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_eRect :
    MeasurePreserving eRect (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

private lemma eRect_symm_apply (s t : ℝ) (i : Fin 2) :
    (eRect.symm (s, t)) i = if i = 0 then s else t := by
  fin_cases i <;> simp [eRect, MeasurableEquiv.finTwoArrow]

private lemma continuous_eRect_symm : Continuous (eRect.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd])

/-- Closed coordinate rectangle `[a, b] × [c, d]` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectBox (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d}

/-- Thin oscillating rectangle `[0, 1] × [0, (i + 1)⁻²]` in `EuclideanSpace ℝ (Fin 2)`. -/
def thinRect (i : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) := rectBox 0 1 0 (((i : ℝ) + 1) ^ 2)⁻¹

theorem measurableSet_rectBox (a b c d : ℝ) : MeasurableSet (rectBox a b c d) :=
  (measurableSet_Icc.preimage (EuclideanSpace.proj (ι := Fin 2) 0).continuous.measurable).inter
    (measurableSet_Icc.preimage (EuclideanSpace.proj (ι := Fin 2) 1).continuous.measurable)

theorem measurableSet_thinRect (i : ℕ) : MeasurableSet (thinRect i) := measurableSet_rectBox _ _ _ _

theorem convex_rectBox (a b c d : ℝ) : Convex ℝ (rectBox a b c d) :=
  ((convex_Icc a b).linear_preimage
    ((EuclideanSpace.proj (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)).inter
    ((convex_Icc c d).linear_preimage
      ((EuclideanSpace.proj (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))

theorem isClosed_rectBox (a b c d : ℝ) : IsClosed (rectBox a b c d) :=
  (isClosed_Icc.preimage (EuclideanSpace.proj (ι := Fin 2) 0).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (ι := Fin 2) 1).continuous)

theorem isBounded_rectBox (a b c d : ℝ) : Bornology.IsBounded (rectBox a b c d) := by
  let B := max (max |a| |b|) (max |c| |d|)
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * B, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  have ha : |a| ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hb : |b| ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hc : |c| ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hd : |d| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have h0 : |x.ofLp 0| ≤ B :=
    abs_le.mpr ⟨by linarith [hx.1.1, neg_abs_le a], by linarith [hx.1.2, le_abs_self b]⟩
  have h1 : |x.ofLp 1| ≤ B :=
    abs_le.mpr ⟨by linarith [hx.2.1, neg_abs_le c], by linarith [hx.2.2, le_abs_self d]⟩
  have hB : 0 ≤ B := (abs_nonneg a).trans ha
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]

theorem perimeter_thinRect_lt_top (i : ℕ) :
    perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (thinRect i) < ⊤ :=
  (convex_rectBox 0 1 0 _).perimeter_lt_top (isBounded_rectBox 0 1 0 _)

theorem hasLocallyFinitePerimeterOn_thinRect (i : ℕ) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (thinRect i) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    (measurableSet_thinRect i).nullMeasurableSet (perimeter_thinRect_lt_top i).ne

/-- Exact area of `MeasureTheory.thinRect i`. -/
theorem volume_thinRect (i : ℕ) : volume (thinRect i) = ENNReal.ofReal (((i : ℝ) + 1) ^ 2)⁻¹ := by
  have hpre : eRect ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc 0 (((i : ℝ) + 1) ^ 2)⁻¹) = thinRect i := by
    ext x; simp [eRect, thinRect, rectBox, MeasurableEquiv.finTwoArrow]; tauto
  rw [← hpre, measurePreserving_eRect.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    sub_zero, sub_zero, ENNReal.ofReal_one, one_mul]

/-- The sequence `thinRect i` converges in `L¹` (symmetric difference volume) to `∅`. -/
theorem tendsto_volume_thinRect_symmDiff_empty :
    Tendsto (fun i ↦ volume (thinRect i ∆ ∅)) atTop (𝓝 0) := by
  simp only [symmDiff, sdiff_empty, empty_sdiff, union_empty, volume_thinRect]
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  have hlim : Tendsto (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [one_div] using h1
  simpa [inv_pow] using hlim.pow 2

/-- **Exact directional perimeter of `thinRect i` along `e₂`.** -/
theorem directionalVariation_thinRect_e2 (i : ℕ) :
    directionalVariation volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ((thinRect i).indicator 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 2 := by
  let e₂ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let h : ℝ := (((i : ℝ) + 1) ^ 2)⁻¹; have hh : 0 < h := by positivity
  have hlfp := hasLocallyFinitePerimeterOn_thinRect i
  rw [directionalVariation_eq_iSup hlfp.1 (fun _ ↦ hlfp.2 _)]
  have hpair (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))),
          (thinRect i).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x e₂ ∂volume =
        ∫ s in Icc (0 : ℝ) 1, (φ (eRect.symm (s, h)) - φ (eRect.symm (s, 0))) := by
    rw [setIntegral_opens_mul_lineDeriv_eq_integral]
    have hind : (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x e₂ *
          (thinRect i).indicator 1 x) =
        (thinRect i).indicator (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x e₂) := by
      ext x; by_cases hx : x ∈ thinRect i <;> simp [hx]
    rw [hind, integral_indicator (measurableSet_thinRect i)]
    have hpre : eRect.symm ⁻¹' thinRect i = Icc (0 : ℝ) 1 ×ˢ Icc 0 h := by
      ext ⟨s, t⟩; simp [thinRect, rectBox, h, eRect_symm_apply]; tauto
    rw [← measurePreserving_eRect.symm.setIntegral_preimage_emb eRect.symm.measurableEmbedding _
      (thinRect i), hpre]
    refine setIntegral_rect_eq_setIntegral_sub_of_hasDerivAt_snd (a₁ := 0) (b₁ := 1)
      (a₂ := 0) (b₂ := h) (Φ := fun p : ℝ × ℝ ↦ (φ (eRect.symm p) : ℝ))
      (φ := fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (eRect.symm p) e₂) ?_
      (fun s t ↦ ?_) hh.le
    · exact (((φ.contDiff.continuous_fderiv (by simp)).comp continuous_eRect_symm).clm_apply
        continuous_const).congr fun p ↦ by
          change fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (eRect.symm p) e₂ =
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (eRect.symm p) e₂
          rw [(φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
    · have hline : (fun τ : ℝ ↦ eRect.symm (s, τ)) = fun τ : ℝ ↦ eRect.symm (s, 0) + τ • e₂ := by
        ext τ j; fin_cases j <;> simp [e₂, EuclideanSpace.basisFun_apply, eRect_symm_apply]
      have hderiv_arg : HasDerivAt (fun τ : ℝ ↦ eRect.symm (s, τ)) e₂ t := by
        rw [hline]
        have hd : HasDerivAt ((fun _ : ℝ ↦ eRect.symm (s, 0)) + fun τ : ℝ ↦ τ • e₂)
            (0 + (1 : ℝ) • e₂) t :=
          (hasDerivAt_const t (eRect.symm (s, 0))).add ((hasDerivAt_id t).smul_const e₂)
        rw [zero_add, one_smul] at hd
        exact hd
      have hcomp := (φ.contDiff.differentiable (by simp)
        (eRect.symm (s, t))).hasFDerivAt.comp_hasDerivAt t hderiv_arg
      rwa [(φ.contDiff.differentiable (by simp) (eRect.symm (s, t))).lineDeriv_eq_fderiv]
  refine le_antisymm (iSup₂_le fun φ hφ ↦ ?_) ?_
  · rw [hpair φ]
    have hle : ∫ s in Icc (0 : ℝ) 1, (φ (eRect.symm (s, h)) - φ (eRect.symm (s, 0))) ≤ 2 := by
      calc ∫ s in Icc (0 : ℝ) 1, (φ (eRect.symm (s, h)) - φ (eRect.symm (s, 0)))
          ≤ ∫ _ in Icc (0 : ℝ) 1, (2 : ℝ) := setIntegral_mono_on
              (((φ.continuous.comp (continuous_eRect_symm.comp
                (continuous_id.prodMk continuous_const))).sub
                (φ.continuous.comp (continuous_eRect_symm.comp
                (continuous_id.prodMk continuous_const)))).continuousOn.integrableOn_Icc)
              (integrableOn_const (by simp)) measurableSet_Icc fun s _ ↦ by
                have h1 := (Real.norm_eq_abs _).symm ▸ hφ (eRect.symm (s, h))
                have h2 := (Real.norm_eq_abs _).symm ▸ hφ (eRect.symm (s, 0))
                linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
        _ = 2 := by simp
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by norm_num)
  · have happrox : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (2 * (1 - 2 * δ)) ≤
        ⨆ (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1),
          ENNReal.ofReal (∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _),
            (thinRect i).indicator 1 x * lineDeriv ℝ (φ : _ → ℝ) x e₂ ∂volume) := by
      intro δ ⟨hδ0, hδ1⟩
      let η : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - δ, 1 / 2, by linarith, by linarith⟩
      let r : ℝ := h / 3; have hr : 0 < r := by positivity
      let b₁ : ContDiffBump h := ⟨r / 2, r, by positivity, by linarith⟩
      let b₀ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
      let ψ : ℝ → ℝ := fun t ↦ b₁ t - b₀ t
      let φfn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ η (x 0) * ψ (x 1)
      have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φfn :=
        (η.contDiff.comp (EuclideanSpace.proj (ι := Fin 2) 0).contDiff).mul
          (((b₁.contDiff.comp (EuclideanSpace.proj (ι := Fin 2) 1).contDiff).sub
            (b₀.contDiff.comp (EuclideanSpace.proj (ι := Fin 2) 1).contDiff)))
      have hφ_supp : HasCompactSupport φfn := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_iff_isClosed_bounded.mpr
          ⟨isClosed_rectBox (-1) 2 (-r) (h + r), isBounded_rectBox (-1) 2 (-r) (h + r)⟩)
          fun x hx ↦ ?_
        have hx0 : x 0 ∈ ball (1 / 2 : ℝ) (1 / 2) := η.support_eq ▸ left_ne_zero_of_mul hx
        rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx0
        have hx1 : x 1 ∈ ball h r ∨ x 1 ∈ ball (0 : ℝ) r := by
          by_contra hnot; push Not at hnot
          exact right_ne_zero_of_mul hx (by
            simp [ψ, Function.notMem_support.mp (b₁.support_eq ▸ hnot.1),
              Function.notMem_support.mp (b₀.support_eq ▸ hnot.2)])
        refine ⟨⟨by linarith [hx0.1], by linarith [hx0.2]⟩, ?_⟩
        rcases hx1 with hm | hm <;> rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at hm <;>
          exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
      let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
        ⟨φfn, hφ_smooth, hφ_supp, subset_univ _⟩
      have hφ_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖φ x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, TestFunction.coe_mk, abs_mul]
        have h1 : |η (x 0)| ≤ 1 := abs_le.mpr ⟨by linarith [η.nonneg (x := x 0)], η.le_one⟩
        have h2 : |ψ (x 1)| ≤ 1 := abs_le.mpr
          ⟨by dsimp [ψ]; linarith [b₁.nonneg (x := x 1), b₀.le_one (x := x 1)],
           by dsimp [ψ]; linarith [b₁.le_one (x := x 1), b₀.nonneg (x := x 1)]⟩
        calc |η (x 0)| * |ψ (x 1)| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hrh : r < h := by dsimp [r]; linarith
      have hb₁h : b₁ h = 1 := b₁.one_of_mem_closedBall (mem_closedBall_self (by positivity))
      have hb₀h : b₀ h = 0 := Function.notMem_support.mp (by
        rw [b₀.support_eq, mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh]; exact hrh.not_gt)
      have hb₁0 : b₁ 0 = 0 := Function.notMem_support.mp (by
        rw [b₁.support_eq, mem_ball, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hh]
        exact hrh.not_gt)
      have hb₀0 : b₀ 0 = 1 := b₀.one_of_mem_closedBall (mem_closedBall_self (by positivity))
      have hval (s : ℝ) : φ (eRect.symm (s, h)) - φ (eRect.symm (s, 0)) = 2 * η s := by
        simp [φ, φfn, ψ, eRect_symm_apply, hb₁h, hb₀h, hb₁0, hb₀0]; ring
      have hlow : 2 * (1 - 2 * δ) ≤
          ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _),
            (thinRect i).indicator 1 x * lineDeriv ℝ (φ : _ → ℝ) x e₂ ∂volume := by
        rw [hpair φ]; simp_rw [hval]
        calc 2 * (1 - 2 * δ) = ∫ _ in Icc δ (1 - δ), (2 : ℝ) := by
              rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
          _ = ∫ s in Icc δ (1 - δ), 2 * η s :=
              setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
                have hmem : s ∈ closedBall (1 / 2 : ℝ) (1 / 2 - δ) := by
                  rw [mem_closedBall, Real.dist_eq, abs_sub_le_iff]
                  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
                rw [η.one_of_mem_closedBall hmem, mul_one]
          _ ≤ ∫ s in Icc (0 : ℝ) 1, 2 * η s := setIntegral_mono_set
              ((continuous_const.mul η.continuous).continuousOn.integrableOn_Icc)
              (Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) η.nonneg)
              (Eventually.of_forall fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact (ENNReal.ofReal_le_ofReal hlow).trans <|
        le_iSup₂ (f := fun (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (_ : ∀ x, ‖χ x‖ ≤ 1) ↦
          ENNReal.ofReal (∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _),
            (thinRect i).indicator 1 x * lineDeriv ℝ (χ : _ → ℝ) x e₂ ∂volume)) φ hφ_norm
    have hlim :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (1 - 2 * ((n : ℝ) + 4)⁻¹))) atTop (𝓝 2) := by
      rw [← ENNReal.ofReal_ofNat 2]; refine ENNReal.tendsto_ofReal ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) := by
        have hcomp : (fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹) = (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ (· + 3) := by
          ext n; dsimp; push_cast; ring_nf
        rw [hcomp]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv))
    refine le_of_tendsto hlim
      (Eventually.of_forall fun n ↦ happrox ((n : ℝ) + 4)⁻¹ ⟨by positivity, ?_⟩)
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- **Sharpness witness refuting Reshetnyak continuity without strict perimeter convergence.** -/
theorem not_tendsto_directionalVariation_thinRect :
    ¬ Tendsto (fun i ↦ directionalVariation volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        ((thinRect i).indicator 1) (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      atTop (𝓝 (directionalVariation volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        ((∅ : Set (EuclideanSpace ℝ (Fin 2))).indicator 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1))) := by
  intro hlim; simp_rw [directionalVariation_thinRect_e2, indicator_empty] at hlim
  rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 from rfl,
    directionalVariation_zero] at hlim
  have h20 : (2 : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h20

/-- Non-vacuity and non-tautology witnesses for `MeasureTheory.directionalVariation` on
`[Nontrivial]` Euclidean space `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_directionalVariation_pos_and_eq_zero :
    (∃ s : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet s ∧
      HasLocallyFinitePerimeterOn volume ⊤ s ∧
      0 < directionalVariation volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (s.indicator 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ∧
    (∃ t : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet t ∧
      directionalVariation volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (t.indicator 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0) :=
  ⟨⟨thinRect 0, measurableSet_thinRect 0, hasLocallyFinitePerimeterOn_thinRect 0,
      by rw [directionalVariation_thinRect_e2 0]; norm_num⟩,
   ⟨∅, MeasurableSet.empty, by rw [indicator_empty]; exact directionalVariation_zero volume ⊤ _⟩⟩

end Witnesses

end MeasureTheory
