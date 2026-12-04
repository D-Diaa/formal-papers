module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Open-Domain Localization, Federer's Frontier Criterion, and Outer-Normal Integrals

This module develops three reusable components of geometric measure theory on finite-dimensional
real inner product spaces `E`:

1. **Open-domain localization of `TauCeti.polarDensity`, `TauCeti.reducedBoundary`, and
   `TauCeti.outerNormal`** (on `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`):
   - `polarDensity_comp_inclusion_ae`, `reducedBoundary_eq_inter_of_le`, `outerNormal_eq_of_le`,
     `reducedBoundary_inter_open_eq_of_ae_eq`, `outerNormal_eq_of_ae_eq_on_open`
2. **Federer's finite-perimeter criterion for `μH[n - 1]`-finite topological frontiers**:
   - `TauCeti.exists_const_perimeter_le_hausdorffMeasure_frontier`
   - `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` theorems:
     `of_hausdorffMeasure_frontier_lt_top`, `of_euclideanHausdorffMeasure_frontier_lt_top`
3. **Vanishing outer-normal integrals on bounded sets of finite perimeter and intersections**:
   - `TauCeti.integrableOn_outerNormal_of_isBounded`
   - `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` theorems:
     `integral_outerNormal_eq_zero`, `integral_outerNormal_inter_eq_add`,
     `norm_integral_outerNormal_inter_le`
4. **Active and sharpness witnesses**:
   - `TauCeti.integral_outerNormal_ball_fin_two`
   - `TauCeti.exists_ne_zero_sub_integral_outerNormal_inter_balls`
   - `TauCeti.not_hausdorffMeasure_frontier_lt_top_harmonicAlternatingIntervals`

## Main declarations

- `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` theorems:
  `polarDensity_comp_inclusion_ae`, `reducedBoundary_eq_inter_of_le`, `outerNormal_eq_of_le`,
  `reducedBoundary_inter_open_eq_of_ae_eq`, `outerNormal_eq_of_ae_eq_on_open`,
  `of_hausdorffMeasure_frontier_lt_top`, `of_euclideanHausdorffMeasure_frontier_lt_top`,
  `integral_outerNormal_eq_zero`, `integral_outerNormal_inter_eq_add`,
  `norm_integral_outerNormal_inter_le`
- `TauCeti.exists_const_perimeter_le_hausdorffMeasure_frontier`
- `TauCeti.integrableOn_outerNormal_of_isBounded`
- `TauCeti.integral_outerNormal_ball_fin_two`
- `TauCeti.exists_ne_zero_sub_integral_outerNormal_inter_balls`
- `TauCeti.not_hausdorffMeasure_frontier_lt_top_harmonicAlternatingIntervals`

-:
  - `\label{thm:gmt-reduced-boundary-localization}`:
    `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`:
    `polarDensity_comp_inclusion_ae`, `reducedBoundary_eq_inter_of_le`, `outerNormal_eq_of_le`,
    `reducedBoundary_inter_open_eq_of_ae_eq`, `outerNormal_eq_of_ae_eq_on_open`.
  - `\label{thm:gmt-federer-frontier-perimeter}`:
    `TauCeti.exists_const_perimeter_le_hausdorffMeasure_frontier`, and
    `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`:
    `of_hausdorffMeasure_frontier_lt_top`, `of_euclideanHausdorffMeasure_frontier_lt_top`.
  - `\label{lem:zero-int}` and `\label{thm:gmt-outer-normal-intersection}`:
    `TauCeti.integrableOn_outerNormal_of_isBounded`, and
    `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`:
    `integral_outerNormal_eq_zero`, `integral_outerNormal_inter_eq_add`,
    `norm_integral_outerNormal_inter_le`.
  - `\label{prop:gmt-rectifiable-boundary-witnesses}`:
    `TauCeti.integral_outerNormal_ball_fin_two`,
    `TauCeti.exists_ne_zero_sub_integral_outerNormal_inter_balls`,
    `TauCeti.not_hausdorffMeasure_frontier_lt_top_harmonicAlternatingIntervals`.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace TestFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### 1. Open-Domain Localization of Polar Density, Reduced Boundary, and Outer Normal -/

section Localization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Localization

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section Localization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Open-domain restriction of the polar density: for `U ≤ Ω` and `s` of locally finite
perimeter in `Ω`, pulling `TauCeti.polarDensity μ Ω (s.indicator 1)` back along the inclusion
`U → Ω` agrees `|Dχ_s|_U`-almost everywhere with `TauCeti.polarDensity μ U (s.indicator 1)`. -/
theorem HasLocallyFinitePerimeterOn.polarDensity_comp_inclusion_ae
    {μ : Measure E} {U Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn μ Ω s) (hU : U ≤ Ω) :
    (fun y : U ↦ polarDensity μ Ω (s.indicator 1)
      (inclusion (SetLike.coe_subset_coe.2 hU) y)) =ᵐ[
        variationMeasure μ U (s.indicator 1)]
      polarDensity μ U (s.indicator 1) := by
  have := U.isOpen.locallyCompactSpace
  have hu := hs.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ V : Opens E, K ⊆ (V : Set E) ∧ totalVariationOn μ V (s.indicator 1) ≠ ∞ :=
    fun _ ↦ hs.exists_opens_totalVariationOn_ne_top
  have hsU := hs.mono_opens hU
  have huU := hsU.locallyIntegrableOn
  have hfinU : ∀ K, IsCompact K → K ⊆ U →
      ∃ V : Opens E, K ⊆ (V : Set E) ∧ totalVariationOn μ V (s.indicator 1) ≠ ∞ :=
    fun _ ↦ hsU.exists_opens_totalVariationOn_ne_top
  let ι : U → Ω := inclusion (SetLike.coe_subset_coe.2 hU)
  have hι_meas : Measurable ι := (continuous_inclusion _).measurable
  have hemb : MeasurableEmbedding ι := (Opens.isOpenEmbedding_of_le hU).measurableEmbedding
  have hmap : (variationMeasure μ U (s.indicator 1)).map ι =
      (variationMeasure μ Ω (s.indicator 1)).restrict ((↑) ⁻¹' (U : Set E)) :=
    map_inclusion_variationMeasure hu hfin hU
  have hae_norm : ∀ᵐ y : U ∂variationMeasure μ U (s.indicator 1),
      ‖polarDensity μ Ω (s.indicator 1) (ι y)‖ = 1 := by
    have hSm : MeasurableSet {z : Ω | ‖polarDensity μ Ω (s.indicator 1) z‖ = 1} :=
      measurableSet_eq_fun measurable_polarDensity.norm measurable_const
    have hres : ∀ᵐ z : Ω ∂(variationMeasure μ Ω (s.indicator 1)).restrict ((↑) ⁻¹' (U : Set E)),
        ‖polarDensity μ Ω (s.indicator 1) z‖ = 1 :=
      ae_restrict_of_ae (ae_norm_polarDensity_eq_one hu hfin)
    rw [← hmap] at hres
    exact (ae_map_iff hι_meas.aemeasurable hSm).mp hres
  have hloc : LocallyIntegrable
      (fun y : U ↦ polarDensity μ Ω (s.indicator 1) (ι y))
      (variationMeasure μ U (s.indicator 1)) := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ Measure.integrableOn_of_bounded
      hK.measure_lt_top.ne
      (measurable_polarDensity.comp hι_meas).aestronglyMeasurable (M := 1) ?_
    filter_upwards [ae_restrict_of_ae hae_norm] with y hy
    exact hy.le
  refine ae_eq_polarDensity huU hfinU hloc fun φ ↦ ?_
  let φΩ : 𝓓(Ω, E) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  have hdiv : ∫ x, divergenceCLM φ x * s.indicator 1 x ∂μ =
      ∫ x, divergenceCLM φΩ x * s.indicator 1 x ∂μ := by
    simp [divergenceCLM_apply, φΩ]
  rw [hdiv, integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin φΩ]
  congr 1
  have hoff : ∀ z : Ω, z ∉ ((↑) : Ω → E) ⁻¹' (U : Set E) →
      ⟪φΩ z, polarDensity μ Ω (s.indicator 1) z⟫ = 0 := fun z hz ↦ by
    have h0 : φΩ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h)
    simp [h0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff, ← hmap, hemb.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hcoe : (φΩ : E → E) = φ := TestFunction.coe_mk
  simp [ι, hcoe]

private lemma setAverage_polarDensity_eq_of_le {μ : Measure E} {U Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn μ Ω s) (hU : U ≤ Ω) {x : E} {r : ℝ}
    (hrU : closedBall x r ⊆ U) :
    ⨍ y in ((↑) : U → E) ⁻¹' closedBall x r,
        polarDensity μ U (s.indicator 1) y ∂variationMeasure μ U (s.indicator 1) =
      ⨍ z in ((↑) : Ω → E) ⁻¹' closedBall x r,
        polarDensity μ Ω (s.indicator 1) z ∂variationMeasure μ Ω (s.indicator 1) := by
  let ι : U → Ω := inclusion (SetLike.coe_subset_coe.2 hU)
  have hι_meas : Measurable ι := (continuous_inclusion _).measurable
  have hemb : MeasurableEmbedding ι := (Opens.isOpenEmbedding_of_le hU).measurableEmbedding
  let SU : Set U := ((↑) : U → E) ⁻¹' closedBall x r
  let SΩ : Set Ω := ((↑) : Ω → E) ⁻¹' closedBall x r
  have hpre : ι ⁻¹' SΩ = SU := rfl
  have hSΩ_sub : SΩ ⊆ ((↑) : Ω → E) ⁻¹' (U : Set E) := preimage_mono hrU
  have hSΩ_m : MeasurableSet SΩ :=
    (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
  have hmap := map_inclusion_variationMeasure hs.locallyIntegrableOn
    (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top) hU
  have hmeas_eq : variationMeasure μ U (s.indicator 1) SU =
      variationMeasure μ Ω (s.indicator 1) SΩ := by
    change variationMeasure μ U (s.indicator 1) (ι ⁻¹' SΩ) = _
    rw [← Measure.map_apply hι_meas hSΩ_m, hmap, Measure.restrict_apply hSΩ_m,
      inter_eq_left.mpr hSΩ_sub]
  have hres_eq : ((variationMeasure μ U (s.indicator 1)).restrict SU).map ι =
      (variationMeasure μ Ω (s.indicator 1)).restrict SΩ := by
    rw [← hpre, ← Measure.restrict_map hι_meas hSΩ_m, hmap, Measure.restrict_restrict hSΩ_m,
      inter_eq_left.mpr hSΩ_sub]
  rw [average_congr (ae_restrict_of_ae (hs.polarDensity_comp_inclusion_ae hU).symm),
    setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, hmeas_eq]
  congr 1
  change ∫ y in SU, polarDensity μ Ω (s.indicator 1) (ι y)
      ∂variationMeasure μ U (s.indicator 1) =
    ∫ z in SΩ, polarDensity μ Ω (s.indicator 1) z ∂variationMeasure μ Ω (s.indicator 1)
  rw [← hres_eq, hemb.integral_map]

/-- Open-domain localization of `TauCeti.reducedBoundary`: if `s` has locally finite perimeter in
`Ω` and `U ≤ Ω`, then `TauCeti.reducedBoundary μ U s = TauCeti.reducedBoundary μ Ω s ∩ U`. -/
theorem HasLocallyFinitePerimeterOn.reducedBoundary_eq_inter_of_le
    {μ : Measure E} {U Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn μ Ω s) (hU : U ≤ Ω) :
    reducedBoundary μ U s = reducedBoundary μ Ω s ∩ U := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨hxΩ, hxU⟩ ↦ ?_⟩
  · have hxU : x ∈ (U : Set E) := reducedBoundary_subset hx
    obtain ⟨r₀, hr₀, hr₀U⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hxU)
    obtain ⟨_, ν, hν1, hν⟩ := mem_reducedBoundary.mp hx
    refine ⟨mem_reducedBoundary.mpr ⟨hU hxU, ν, hν1, hν.congr' ?_⟩, hxU⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact setAverage_polarDensity_eq_of_le hs hU ((closedBall_subset_closedBall hr.2.le).trans hr₀U)
  · obtain ⟨r₀, hr₀, hr₀U⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hxU)
    obtain ⟨_, ν, hν1, hν⟩ := mem_reducedBoundary.mp hxΩ
    refine mem_reducedBoundary.mpr ⟨hxU, ν, hν1, hν.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact (setAverage_polarDensity_eq_of_le hs hU
      ((closedBall_subset_closedBall hr.2.le).trans hr₀U)).symm

/-- Open-domain localization of `TauCeti.outerNormal`: if `s` has locally finite perimeter in `Ω`
and `U ≤ Ω`, then `TauCeti.outerNormal μ U s` agrees with `TauCeti.outerNormal μ Ω s` on
`TauCeti.reducedBoundary μ Ω s ∩ U`. -/
theorem HasLocallyFinitePerimeterOn.outerNormal_eq_of_le
    {μ : Measure E} {U Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn μ Ω s) (hU : U ≤ Ω) {x : E}
    (hx : x ∈ reducedBoundary μ Ω s ∩ U) :
    outerNormal μ U s x = outerNormal μ Ω s x := by
  obtain ⟨r₀, hr₀, hr₀U⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx.2)
  have ht : Tendsto (fun r ↦ ⨍ y in ((↑) : U → E) ⁻¹' closedBall x r,
        polarDensity μ U (s.indicator 1) y ∂variationMeasure μ U (s.indicator 1))
      (𝓝[>] 0) (𝓝 (-outerNormal μ Ω s x)) := by
    refine (tendsto_setAverage_polarDensity hx.1).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact (setAverage_polarDensity_eq_of_le hs hU
      ((closedBall_subset_closedBall hr.2.le).trans hr₀U)).symm
  exact (outerNormal_eq_of_tendsto ht).trans (neg_neg _)

/-- If two sets `s` and `t` of locally finite perimeter in `Ω` agree `μ`-almost everywhere on an
open subset `U ≤ Ω`, their reduced boundaries in `Ω` agree inside `U`. -/
theorem HasLocallyFinitePerimeterOn.reducedBoundary_inter_open_eq_of_ae_eq
    {μ : Measure E} {U Ω : Opens E} {s t : Set E}
    (hs : HasLocallyFinitePerimeterOn μ Ω s) (ht : HasLocallyFinitePerimeterOn μ Ω t)
    (hU : U ≤ Ω) (hst : s =ᵐ[μ.restrict U] t) :
    reducedBoundary μ Ω s ∩ U = reducedBoundary μ Ω t ∩ U := by
  rw [← hs.reducedBoundary_eq_inter_of_le hU, ← ht.reducedBoundary_eq_inter_of_le hU,
    reducedBoundary_congr_ae hst]

/-- If two sets `s` and `t` of locally finite perimeter in `Ω` agree `μ`-almost everywhere on an
open subset `U ≤ Ω`, their outer unit normals in `Ω` agree on
`TauCeti.reducedBoundary μ Ω s ∩ U`. -/
theorem HasLocallyFinitePerimeterOn.outerNormal_eq_of_ae_eq_on_open
    {μ : Measure E} {U Ω : Opens E} {s t : Set E}
    (hs : HasLocallyFinitePerimeterOn μ Ω s) (ht : HasLocallyFinitePerimeterOn μ Ω t)
    (hU : U ≤ Ω) (hst : s =ᵐ[μ.restrict U] t) {x : E}
    (hx : x ∈ reducedBoundary μ Ω s ∩ U) :
    outerNormal μ Ω s x = outerNormal μ Ω t x := by
  have hx' : x ∈ reducedBoundary μ Ω t ∩ U :=
    hs.reducedBoundary_inter_open_eq_of_ae_eq ht hU hst ▸ hx
  rw [← hs.outerNormal_eq_of_le hU hx, ← ht.outerNormal_eq_of_le hU hx', outerNormal_congr_ae hst]

end Localization

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### 2. Federer's Finite-Perimeter Criterion for `μH[n - 1]`-Finite Frontiers -/

section FedererFrontierCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma exists_ball_cover_of_hausdorffMeasure_lt_top (hn1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s K : Set E} (hK_comp : IsCompact K) (hK_sub : K ⊆ frontier s ∩ Ω)
    (hfin : μH[(finrank ℝ E : ℝ) - 1] (frontier s ∩ Ω) < ∞) {δ ε₁ : ℝ}
    (hδ : 0 < δ) (hε₁ : 0 < ε₁) :
    ∃ (s_fin : Finset ℕ) (x_ctr : ℕ → E) (r_rad : ℕ → ℝ),
      (∀ j, 0 < r_rad j) ∧ (∀ j, r_rad j ≤ 2 * δ) ∧
      (K ⊆ ⋃ j ∈ s_fin, ball (x_ctr j) (r_rad j)) ∧
      ∑ j ∈ s_fin, r_rad j ^ (finrank ℝ E - 1) ≤
        (μH[(finrank ℝ E : ℝ) - 1] (frontier s ∩ Ω)).toReal + ε₁ := by
  classical
  set n := finrank ℝ E
  set M := (μH[(n : ℝ) - 1] (frontier s ∩ Ω)).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hcast_dim : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_pred hn1]
  have hM_eq : μH[(n : ℝ) - 1] (frontier s ∩ Ω) = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hfin.ne).symm
  have hδ_lt : μH[(n : ℝ) - 1] (frontier s ∩ Ω) < ENNReal.ofReal (M + ε₁ / 2) := by
    rw [hM_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have hinf_lt :
      (⨅ (t : ℕ → Set E) (_ : frontier s ∩ Ω ⊆ ⋃ j, t j)
          (_ : ∀ j, ediam (t j) ≤ ENNReal.ofReal δ),
          ∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ ((n : ℝ) - 1)) <
        ENNReal.ofReal (M + ε₁ / 2) := by
    refine lt_of_le_of_lt ?_ hδ_lt
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set E) (_ : frontier s ∩ Ω ⊆ ⋃ j, t j)
      (_ : ∀ j, ediam (t j) ≤ r), ∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ ((n : ℝ) - 1))
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨t, ht_lt⟩ := iInf_lt_iff.mp hinf_lt
  obtain ⟨ht_cov, ht_lt⟩ := iInf_lt_iff.mp ht_lt
  obtain ⟨ht_diam, ht_sum⟩ := iInf_lt_iff.mp ht_lt
  let d_diam : ℕ → ℝ := fun j ↦ (ediam (t j)).toReal
  have hd_eq (j : ℕ) : ENNReal.ofReal (d_diam j) = ediam (t j) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam j))
  have hd_le (j : ℕ) : d_diam j ≤ δ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hδ.le, hd_eq j]; exact ht_diam j
  have hη_ex (j : ℕ) : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
      (d_diam j + η) ^ (n - 1) ≤ d_diam j ^ (n - 1) + (ε₁ / 2) * (2 : ℝ)⁻¹ ^ (j + 1) := by
    have hcont : ContinuousAt (fun η : ℝ ↦ (d_diam j + η) ^ (n - 1)) 0 := by fun_prop
    obtain ⟨γ, hγ, hγ_ball⟩ := Metric.continuousAt_iff.mp hcont
      ((ε₁ / 2) * (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)
    let η : ℝ := min δ (γ / 2)
    refine ⟨η, lt_min hδ (half_pos hγ), min_le_left _ _, ?_⟩
    have hdist : dist η 0 < γ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min hδ (half_pos hγ))]
      linarith [min_le_right δ (γ / 2)]
    have hlt := hγ_ball hdist
    rw [add_zero, Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  choose η hη_pos hη_le hη_pow using hη_ex
  let r_rad : ℕ → ℝ := fun j ↦ d_diam j + η j
  have hr_pos (j : ℕ) : 0 < r_rad j := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (hη_pos j)
  have hr_le (j : ℕ) : r_rad j ≤ 2 * δ := by dsimp [r_rad]; linarith [hd_le j, hη_le j]
  let x_ctr : ℕ → E := fun j ↦ if h : (t j).Nonempty then h.some else 0
  let U_cov : ℕ → Set E := fun j ↦ if (t j).Nonempty then ball (x_ctr j) (r_rad j) else ∅
  have hU_open (j : ℕ) : IsOpen (U_cov j) := by
    dsimp [U_cov]; split_ifs <;> [exact isOpen_ball; exact isOpen_empty]
  have ht_sub_U (j : ℕ) : t j ⊆ U_cov j := fun y hy ↦ by
    have hne : (t j).Nonempty := ⟨y, hy⟩
    have hmem : x_ctr j ∈ t j := by simp [x_ctr, hne, hne.some_mem]
    have hed : edist y (x_ctr j) ≤ ediam (t j) := edist_le_ediam_of_mem hy hmem
    have hdist : dist y (x_ctr j) ≤ d_diam j := by
      rw [dist_edist]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam j)) hed
    simp only [U_cov]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    exact mem_ball.mpr (hdist.trans_lt (lt_add_of_pos_right _ (hη_pos j)))
  have hK_sub_U : K ⊆ ⋃ j, U_cov j := hK_sub.trans (ht_cov.trans (iUnion_mono ht_sub_U))
  obtain ⟨s_raw, hs_raw⟩ := hK_comp.elim_finite_subcover U_cov hU_open hK_sub_U
  let s_fin : Finset ℕ := s_raw.filter fun j ↦ (t j).Nonempty
  have hs_fin_cov : K ⊆ ⋃ j ∈ s_fin, ball (x_ctr j) (r_rad j) := fun x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs_raw hx)
    have hne : (t j).Nonempty := by
      by_contra h
      simp [U_cov, h] at hxj
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hne⟩, ?_⟩
    simpa [U_cov, hne] using hxj
  have hs_fin_ne {j : ℕ} (hj : j ∈ s_fin) : (t j).Nonempty := (Finset.mem_filter.mp hj).2
  have hsum_d : ∑ j ∈ s_fin, d_diam j ^ (n - 1) ≤ M + ε₁ / 2 := by
    have h1 : ENNReal.ofReal (∑ j ∈ s_fin, d_diam j ^ (n - 1)) < ENNReal.ofReal (M + ε₁ / 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg ENNReal.toReal_nonneg _]
      calc ∑ j ∈ s_fin, ENNReal.ofReal (d_diam j ^ (n - 1))
          = ∑ j ∈ s_fin, ⨆ _ : (t j).Nonempty, ediam (t j) ^ ((n : ℝ) - 1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [ciSup_pos (hs_fin_ne hj), hcast_dim, ← hd_eq j,
              ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.rpow_natCast]
        _ ≤ ∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ ((n : ℝ) - 1) := sum_le_tsum s_fin
        _ < ENNReal.ofReal (M + ε₁ / 2) := ht_sum
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h1).le
  have hgeo : ∑ j ∈ s_fin, (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 := by
    let N : ℕ := s_fin.sup id + 1
    have hsub : s_fin ⊆ Finset.range N := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    calc ∑ j ∈ s_fin, (2 : ℝ)⁻¹ ^ (j + 1)
        ≤ ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (j + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ j := by
          simp_rw [pow_succ', ← Finset.mul_sum]
      _ = (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹ ^ N - 1) / ((2 : ℝ)⁻¹ - 1)) := by
          rw [geom_sum_eq (by norm_num)]
      _ = 1 - (2 : ℝ)⁻¹ ^ N := by ring
      _ ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨s_fin, x_ctr, r_rad, hr_pos, hr_le, hs_fin_cov, ?_⟩
  calc ∑ j ∈ s_fin, r_rad j ^ (n - 1)
      ≤ ∑ j ∈ s_fin, (d_diam j ^ (n - 1) + (ε₁ / 2) * (2 : ℝ)⁻¹ ^ (j + 1)) :=
        Finset.sum_le_sum fun j _ ↦ hη_pow j
    _ = (∑ j ∈ s_fin, d_diam j ^ (n - 1)) +
          (ε₁ / 2) * ∑ j ∈ s_fin, (2 : ℝ)⁻¹ ^ (j + 1) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (M + ε₁ / 2) + (ε₁ / 2) * 1 := by gcongr
    _ = M + ε₁ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_cutoff_prod_of_cover (c : ℝ)
    (hc : ∀ (c₀ : E) (r : ℝ), 0 < r → ∃ (ρ : E → ℝ) (ρ' : E → E →L[ℝ] ℝ),
      (∀ m : ℕ∞, ContDiff ℝ m ρ) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧
      (∀ x ∈ closedBall c₀ r, ρ x = 1) ∧ (∀ x, 2 * r < dist x c₀ → ρ x = 0) ∧
      (∀ x, HasFDerivAt ρ (ρ' x) x) ∧ ∀ x, ‖ρ' x‖ ≤ c * r⁻¹)
    (s_fin : Finset ℕ) (x_ctr : ℕ → E) (r_rad : ℕ → ℝ) (hr_pos : ∀ j, 0 < r_rad j) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ j ∈ s_fin, ∀ x ∈ ball (x_ctr j) (r_rad j), ψ x = 0) ∧
      (∀ x, x ∉ (⋃ j ∈ s_fin, closedBall (x_ctr j) (2 * r_rad j)) → ψ x = 1) ∧
      ∀ x, ‖fderiv ℝ ψ x‖ ≤ ∑ j ∈ s_fin,
        (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x := by
  classical
  induction s_fin using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun _ hj ↦ absurd hj (Finset.notMem_empty _), fun _ _ ↦ rfl, fun x ↦ by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ψ_S, hψ_diff, hψ01, hψ0, hψ1, hψ_fd⟩ := ih
    obtain ⟨ρ, ρ', hρ_diff, hρ01, hρ1, hρ0, hρ_fd, hρ_bound⟩ := hc (x_ctr a) (r_rad a) (hr_pos a)
    let ψ : E → ℝ := fun x ↦ (1 - ρ x) * ψ_S x
    refine ⟨ψ, (contDiff_const.sub (hρ_diff ⊤)).mul hψ_diff, fun x ↦ ?_, fun j hj x hx ↦ ?_,
      fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have h1 := hρ01 x
      have h2 := hψ01 x
      exact ⟨mul_nonneg (sub_nonneg.mpr h1.2) h2.1,
        (mul_le_of_le_one_left h2.1 (sub_le_self _ h1.1)).trans h2.2⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjS
      · simp [ψ, hρ1 x (ball_subset_closedBall hx)]
      · simp [ψ, hψ0 j hjS x hx]
    · have hna : x ∉ closedBall (x_ctr a) (2 * r_rad a) := fun h ↦
        hx (mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a S, h⟩)
      have hnS : x ∉ ⋃ j ∈ S, closedBall (x_ctr j) (2 * r_rad j) := fun h ↦ by
        obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp h
        exact hx (mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hjS, hxj⟩)
      rw [mem_closedBall, not_le] at hna
      simp [ψ, hρ0 x hna, hψ1 x hnS]
    · have hda : DifferentiableAt ℝ (fun y ↦ 1 - ρ y) x :=
        ((contDiff_const.sub (hρ_diff 1)).differentiable one_ne_zero) x
      have hdS : DifferentiableAt ℝ ψ_S x := (hψ_diff.differentiable (by simp)) x
      have hfd_neg : fderiv ℝ (fun y ↦ 1 - ρ y) x = -fderiv ℝ ρ x := by
        rw [(hρ_fd x).fderiv]
        exact (((hasFDerivAt_const (1 : ℝ) x).sub (hρ_fd x)).congr_fderiv (zero_sub _)).fderiv
      have hρ_ind : ‖fderiv ℝ ρ x‖ ≤
          (closedBall (x_ctr a) (2 * r_rad a)).indicator (fun _ ↦ c * (r_rad a)⁻¹) x := by
        by_cases hxa : x ∈ closedBall (x_ctr a) (2 * r_rad a)
        · rw [indicator_of_mem hxa, (hρ_fd x).fderiv]; exact hρ_bound x
        · have hgt : 2 * r_rad a < dist x (x_ctr a) := not_le.mp hxa
          have h0 : ρ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_const
              (continuous_id.dist continuous_const)).mem_nhds hgt] with y hy
            exact hρ0 y hy
          simp [indicator_of_notMem hxa, h0.fderiv_eq]
      rw [show ψ = fun y ↦ (1 - ρ y) * ψ_S y from rfl, fderiv_fun_mul hda hdS, Finset.sum_insert ha]
      have h1 := hρ01 x
      have h2 := hψ01 x
      have h1_le : |1 - ρ x| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h1.2)]; linarith [h1.1]
      have h2_le : |ψ_S x| ≤ 1 := by rw [abs_of_nonneg h2.1]; exact h2.2
      calc ‖(1 - ρ x) • fderiv ℝ ψ_S x + ψ_S x • fderiv ℝ (fun y ↦ 1 - ρ y) x‖
          ≤ ‖(1 - ρ x) • fderiv ℝ ψ_S x‖ + ‖ψ_S x • fderiv ℝ (fun y ↦ 1 - ρ y) x‖ :=
            norm_add_le _ _
        _ = |1 - ρ x| * ‖fderiv ℝ ψ_S x‖ + |ψ_S x| * ‖fderiv ℝ ρ x‖ := by
            simp [norm_smul, Real.norm_eq_abs, hfd_neg]
        _ ≤ 1 * ‖fderiv ℝ ψ_S x‖ + 1 * ‖fderiv ℝ ρ x‖ := by gcongr
        _ = ‖fderiv ℝ ρ x‖ + ‖fderiv ℝ ψ_S x‖ := by ring
        _ ≤ (closedBall (x_ctr a) (2 * r_rad a)).indicator (fun _ ↦ c * (r_rad a)⁻¹) x +
              ∑ j ∈ S,
                (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x :=
            add_le_add hρ_ind (hψ_fd x)

private lemma integral_trace_fderiv_smul_eq_zero_of_disjoint_frontier
    {s : Set E} (hs : NullMeasurableSet s volume) {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hcΦ : HasCompactSupport Φ) (hdisj : Disjoint (tsupport Φ) (frontier s)) :
    ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) = 0 := by
  have hK_comp : IsCompact (tsupport Φ ∩ closure s) := hcΦ.isCompact.inter_right isClosed_closure
  have hK_sub : tsupport Φ ∩ closure s ⊆ interior s := fun x ⟨hxΦ, hxcl⟩ ↦ by
    by_contra hxint
    exact Set.disjoint_left.mp hdisj hxΦ ⟨hxcl, hxint⟩
  obtain ⟨α, hα_smooth, _, hα1, _, hα_supp⟩ :=
    hK_comp.exists_contDiff_cutoff isOpen_interior hK_sub
  let χ : 𝓓((⊤ : Opens E), E) :=
    ⟨fun x ↦ α x • Φ x, hα_smooth.smul hΦ, hcΦ.smul_left, subset_univ _⟩
  have hχ_coe : (χ : E → E) = fun x ↦ α x • Φ x := TestFunction.coe_mk
  have heq : s.indicator (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E)) =
      divergenceCLM χ := by
    ext x
    rw [divergenceCLM_apply, hχ_coe]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
      by_cases hxΦ : x ∈ tsupport Φ
      · have hx_int : x ∈ interior (α ⁻¹' {1}) := hα1 ⟨hxΦ, subset_closure hxs⟩
        have hloc : (fun y ↦ α y • Φ y) =ᶠ[𝓝 x] Φ := by
          filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
          have hy1 : α y = 1 := interior_subset hy
          simp [hy1]
        rw [hloc.fderiv_eq]
      · have h0 : Φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxΦ
        have h0' : (fun y ↦ α y • Φ y) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
        rw [h0.fderiv_eq, h0'.fderiv_eq]
    · rw [indicator_of_notMem hxs]
      have hxα : x ∉ tsupport α := fun h ↦ hxs (interior_subset (hα_supp h))
      have h0 : (fun y ↦ α y • Φ y) =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hxα).mono fun y hy ↦ by simp [hy]
      rw [h0.fderiv_eq]
      simp
  rw [← integral_indicator₀ hs, heq, TestFunction.integral_divergenceCLM_eq_zero χ]

private lemma setIntegral_cutoff_divergenceCLM_le (hn1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} {φ : 𝓓(Ω, E)} (hφ : ∀ x, ‖φ x‖ ≤ 1)
    {s_fin : Finset ℕ} {x_ctr : ℕ → E} {r_rad : ℕ → ℝ} (hr_pos : ∀ j, 0 < r_rad j)
    {c δ ε₁ M B ε : ℝ} (hc0 : 0 ≤ c) (hδ : 0 < δ) (hB_pos : 0 < B)
    (hB_bound : ∀ x, |divergenceCLM φ x| ≤ B) (hr_le : ∀ j, r_rad j ≤ 2 * δ)
    (hsum_r : ∑ j ∈ s_fin, r_rad j ^ (finrank ℝ E - 1) ≤ M + ε₁)
    {ψ : E → ℝ} (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_01 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (hψ_one : ∀ x, x ∉ (⋃ j ∈ s_fin, closedBall (x_ctr j) (2 * r_rad j)) → ψ x = 1)
    (hψ_fd : ∀ x, ‖fderiv ℝ ψ x‖ ≤ ∑ j ∈ s_fin,
      (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x)
    (hdiv_eq : ∫ x in s, divergenceCLM φ x =
      ∫ x in s, ((1 - ψ x) * divergenceCLM φ x + -(fderiv ℝ ψ x (φ x))))
    (hD_bound : B * (2 : ℝ) ^ finrank ℝ E *
      (volume : Measure E).real (ball (0 : E) 1) * (M + ε₁) * (2 * δ) ≤ ε / 2)
    (hA_bound : c * (2 : ℝ) ^ finrank ℝ E *
      (volume : Measure E).real (ball (0 : E) 1) * ε₁ ≤ ε / 2) :
    ∫ x in s, divergenceCLM φ x ≤
      c * (2 : ℝ) ^ finrank ℝ E * (volume : Measure E).real (ball (0 : E) 1) * M + ε := by
  set n := finrank ℝ E
  let ω : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  let A₀ : ℝ := c * (2 : ℝ) ^ n * ω
  have hA₀_nn : 0 ≤ A₀ := by positivity
  let W : Set E := ⋃ j ∈ s_fin, closedBall (x_ctr j) (2 * r_rad j)
  have hW_meas : MeasurableSet W :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ isClosed_closedBall.measurableSet
  have hW_fin : volume W ≠ ⊤ :=
    (s_fin.isCompact_biUnion fun j _ ↦
      isCompact_closedBall (x_ctr j) (2 * r_rad j)).measure_lt_top.ne
  have hterm1_pt (x : E) : (1 - ψ x) * divergenceCLM φ x ≤ W.indicator (fun _ ↦ B) x := by
    by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW]
      have h01 := hψ_01 x
      have h1ψ : |1 - ψ x| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h01.2)]; linarith [h01.1]
      exact (le_abs_self _).trans <| by
        rw [abs_mul]
        exact (mul_le_mul h1ψ (hB_bound x) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    · rw [indicator_of_notMem hxW, hψ_one x hxW, sub_self, zero_mul]
  have hterm2_pt (x : E) : -(fderiv ℝ ψ x (φ x)) ≤
      ∑ j ∈ s_fin, (closedBall (x_ctr j) (2 * r_rad j)).indicator
        (fun _ ↦ c * (r_rad j)⁻¹) x := by
    have hle_norm : -(fderiv ℝ ψ x (φ x)) ≤ ‖fderiv ℝ ψ x‖ :=
      (neg_le_abs _).trans <| by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ ψ x).le_opNorm (φ x)).trans (mul_le_of_le_one_right (norm_nonneg _) (hφ x))
    exact hle_norm.trans (hψ_fd x)
  have hint_t1 : IntegrableOn (fun x ↦ (1 - ψ x) * divergenceCLM φ x) s :=
    (((continuous_const.sub hψ_diff.continuous).mul
      (divergenceCLM φ).continuous).integrable_of_hasCompactSupport
      (divergenceCLM φ).hasCompactSupport.mul_left).integrableOn
  have hint_t2 : IntegrableOn (fun x ↦ fderiv ℝ ψ x (φ x)) s := by
    have hc2 : Continuous fun x ↦ fderiv ℝ ψ x (φ x) :=
      (hψ_diff.continuous_fderiv (by simp)).clm_apply φ.continuous
    have hs2 : HasCompactSupport fun x ↦ fderiv ℝ ψ x (φ x) :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])
    exact (hc2.integrable_of_hasCompactSupport hs2).integrableOn
  have hint_W : Integrable (W.indicator (fun _ ↦ B)) volume :=
    (integrable_indicator_iff hW_meas).mpr (integrableOn_const hW_fin)
  have hint_sum : Integrable (fun x ↦ ∑ j ∈ s_fin,
      (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x) volume := by
    have hstep : ∀ S : Finset ℕ, Integrable (fun x ↦ ∑ j ∈ S,
        (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x)
        volume := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simpa only [Finset.sum_insert ha] using
          ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
            (integrableOn_const measure_closedBall_lt_top.ne)).fun_add ih
    exact hstep s_fin
  have hvol_cb (j : ℕ) : volume.real (closedBall (x_ctr j) (2 * r_rad j)) =
      (2 : ℝ) ^ n * ω * r_rad j ^ n := by
    rw [measureReal_def,
      Measure.addHaar_closedBall volume (x_ctr j) (mul_nonneg zero_le_two (hr_pos j).le),
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two (hr_pos j).le) _), mul_pow]
    dsimp only [n, ω, measureReal_def]
    ring
  have hpow_r (j : ℕ) : r_rad j ^ n = r_rad j * r_rad j ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hvol_W : B * volume.real W ≤ ε / 2 := by
    have hW_enn : volume W ≤ ∑ j ∈ s_fin, volume (closedBall (x_ctr j) (2 * r_rad j)) := by
      have hbi : ∀ S : Finset ℕ,
          volume (⋃ j ∈ S, closedBall (x_ctr j) (2 * r_rad j)) ≤
            ∑ j ∈ S, volume (closedBall (x_ctr j) (2 * r_rad j)) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact (measure_union_le _ _).trans (add_le_add le_rfl ih)
      exact hbi s_fin
    have hW_le : volume.real W ≤ ∑ j ∈ s_fin, volume.real (closedBall (x_ctr j) (2 * r_rad j)) := by
      have hfin_j (j : ℕ) : volume (closedBall (x_ctr j) (2 * r_rad j)) ≠ ⊤ :=
        measure_closedBall_lt_top.ne
      have htr := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun j _ ↦ (hfin_j j).lt_top).ne hW_enn
      rwa [ENNReal.toReal_sum fun j _ ↦ hfin_j j] at htr
    have hsum_le : ∑ j ∈ s_fin, volume.real (closedBall (x_ctr j) (2 * r_rad j)) ≤
        (2 : ℝ) ^ n * ω * (2 * δ) * ∑ j ∈ s_fin, r_rad j ^ (n - 1) := by
      calc ∑ j ∈ s_fin, volume.real (closedBall (x_ctr j) (2 * r_rad j))
          = ∑ j ∈ s_fin, ((2 : ℝ) ^ n * ω * (r_rad j * r_rad j ^ (n - 1))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hvol_cb j, hpow_r j]
        _ ≤ ∑ j ∈ s_fin, ((2 : ℝ) ^ n * ω * (2 * δ * r_rad j ^ (n - 1))) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hr_le j) (pow_nonneg (hr_pos j).le _)) (by positivity)
        _ = (2 : ℝ) ^ n * ω * (2 * δ) * ∑ j ∈ s_fin, r_rad j ^ (n - 1) := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
    calc B * volume.real W
        ≤ B * ((2 : ℝ) ^ n * ω * (2 * δ) * ∑ j ∈ s_fin, r_rad j ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left (hW_le.trans hsum_le) hB_pos.le
      _ ≤ B * ((2 : ℝ) ^ n * ω * (2 * δ) * (M + ε₁)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_r (by positivity)) hB_pos.le
      _ = B * (2 : ℝ) ^ n * ω * (M + ε₁) * (2 * δ) := by ring
      _ ≤ ε / 2 := hD_bound
  have hterm2_bound :
      (∑ j ∈ s_fin, (c * (r_rad j)⁻¹ * volume.real (closedBall (x_ctr j) (2 * r_rad j)))) ≤
        A₀ * M + ε / 2 := by
    have hterm_eq (j : ℕ) :
        c * (r_rad j)⁻¹ * volume.real (closedBall (x_ctr j) (2 * r_rad j)) =
          A₀ * r_rad j ^ (n - 1) := by
      rw [hvol_cb j, hpow_r j]; dsimp [A₀]; field_simp [(hr_pos j).ne']
    calc ∑ j ∈ s_fin, c * (r_rad j)⁻¹ * volume.real (closedBall (x_ctr j) (2 * r_rad j))
        = A₀ * ∑ j ∈ s_fin, r_rad j ^ (n - 1) := by simp_rw [hterm_eq, ← Finset.mul_sum]
      _ ≤ A₀ * (M + ε₁) := mul_le_mul_of_nonneg_left hsum_r hA₀_nn
      _ = A₀ * M + A₀ * ε₁ := by ring
      _ ≤ A₀ * M + ε / 2 := by linarith [hA_bound]
  have hstep1 :
      (∫ x in s, (1 - ψ x) * divergenceCLM φ x) + (∫ x in s, -(fderiv ℝ ψ x (φ x))) ≤
        (∫ x in s, W.indicator (fun _ ↦ B) x) +
          ∫ x in s, ∑ j ∈ s_fin,
            (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x :=
    add_le_add (integral_mono hint_t1 hint_W.integrableOn hterm1_pt)
      (integral_mono hint_t2.neg hint_sum.integrableOn hterm2_pt)
  have hstep2 :
      (∫ x in s, W.indicator (fun _ ↦ B) x) +
          (∫ x in s, ∑ j ∈ s_fin,
            (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x) ≤
        (∫ x, W.indicator (fun _ ↦ B) x) +
          ∫ x, ∑ j ∈ s_fin,
            (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x :=
    add_le_add
      (setIntegral_le_integral hint_W
        (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ hB_pos.le) _))
      (setIntegral_le_integral hint_sum
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun j _ ↦
          indicator_nonneg (fun _ _ ↦ mul_nonneg hc0 (inv_nonneg.mpr (hr_pos j).le)) _))
  have hstep3 :
      (∫ x, W.indicator (fun _ ↦ B) x) +
          (∫ x, ∑ j ∈ s_fin,
            (closedBall (x_ctr j) (2 * r_rad j)).indicator (fun _ ↦ c * (r_rad j)⁻¹) x) =
        B * volume.real W + ∑ j ∈ s_fin,
          c * (r_rad j)⁻¹ * volume.real (closedBall (x_ctr j) (2 * r_rad j)) := by
    rw [integral_indicator hW_meas, setIntegral_const, smul_eq_mul, mul_comm,
      integral_finsetSum _ fun j _ ↦
        (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (integrableOn_const measure_closedBall_lt_top.ne)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
      mul_comm]
  calc ∫ x in s, divergenceCLM φ x
      = (∫ x in s, (1 - ψ x) * divergenceCLM φ x) + ∫ x in s, -(fderiv ℝ ψ x (φ x)) := by
        rw [hdiv_eq]; exact integral_add hint_t1 hint_t2.neg
    _ ≤ ε / 2 + (A₀ * M + ε / 2) :=
        hstep1.trans (hstep2.trans (hstep3 ▸ add_le_add hvol_W hterm2_bound))
    _ = A₀ * M + ε := by ring

private lemma setIntegral_divergenceCLM_le_of_hausdorffMeasure_lt_top
    (hn1 : 1 ≤ finrank ℝ E) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ (c₀ : E) (r : ℝ), 0 < r → ∃ (ρ : E → ℝ) (ρ' : E → E →L[ℝ] ℝ),
      (∀ m : ℕ∞, ContDiff ℝ m ρ) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧
      (∀ x ∈ closedBall c₀ r, ρ x = 1) ∧ (∀ x, 2 * r < dist x c₀ → ρ x = 0) ∧
      (∀ x, HasFDerivAt ρ (ρ' x) x) ∧ ∀ x, ‖ρ' x‖ ≤ c * r⁻¹)
    {Ω : Opens E} {s : Set E} (hs : NullMeasurableSet s volume)
    (hfin_H : μH[(finrank ℝ E : ℝ) - 1] (frontier s ∩ Ω) < ∞)
    (φ : 𝓓(Ω, E)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ∫ x in s, divergenceCLM φ x ≤ (c + 1) * (2 : ℝ) ^ finrank ℝ E *
      (volume : Measure E).real (ball (0 : E) 1) *
      (μH[(finrank ℝ E : ℝ) - 1] (frontier s ∩ Ω)).toReal := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
  set n := finrank ℝ E
  set ω : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  set A₀ : ℝ := (c + 1) * (2 : ℝ) ^ n * ω
  set M : ℝ := (μH[(n : ℝ) - 1] (frontier s ∩ Ω)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hA₀_pos : 0 < A₀ := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨B₀, hB₀⟩ :=
    (divergenceCLM φ).hasCompactSupport.exists_bound_of_continuous (divergenceCLM φ).continuous
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_max_of_lt_right one_pos
  have hB_bound (x : E) : |divergenceCLM φ x| ≤ B :=
    (Real.norm_eq_abs _ ▸ hB₀ x).trans (le_max_left _ _)
  let ε₁ : ℝ := ε / (4 * A₀)
  have hε₁ : 0 < ε₁ := by positivity
  let D₀ : ℝ := B * (2 : ℝ) ^ n * ω * (M + ε₁ + 1) + 1
  have hD₀ : 0 < D₀ := by positivity
  let δ : ℝ := min 1 (ε / (4 * D₀))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  let K : Set E := tsupport (φ : E → E) ∩ frontier s
  have hK_comp : IsCompact K := φ.hasCompactSupport.isCompact.inter_right isClosed_frontier
  have hK_sub : K ⊆ frontier s ∩ Ω := fun _ ⟨hxφ, hxf⟩ ↦ ⟨hxf, φ.tsupport_subset hxφ⟩
  obtain ⟨s_fin, x_ctr, r_rad, hr_pos, hr_le, hs_fin_cov, hsum_r⟩ :=
    exists_ball_cover_of_hausdorffMeasure_lt_top hn1 hK_comp hK_sub hfin_H hδ hε₁
  obtain ⟨ψ, hψ_diff, hψ_01, hψ_zero, hψ_one, hψ_fd⟩ :=
    exists_cutoff_prod_of_cover (c + 1)
      (fun c₀ r hr ↦ by
        obtain ⟨ρ, ρ', h1, h2, h3, h4, h5, h6⟩ := hc c₀ r hr
        exact ⟨ρ, ρ', h1, h2, h3, h4, h5, fun x ↦ (h6 x).trans
          (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hr.le))⟩)
      s_fin x_ctr r_rad hr_pos
  let Φ : E → E := fun x ↦ ψ x • φ x
  let Φ₁ : E → E := fun x ↦ (1 - ψ x) • φ x
  have hΦ_diff : ContDiff ℝ (⊤ : ℕ∞) Φ := hψ_diff.smul φ.contDiff
  have hΦ₁_diff : ContDiff ℝ 1 Φ₁ :=
    ((contDiff_const.sub hψ_diff).of_le (by simp)).smul (φ.contDiff.of_le (by simp))
  have hdisj : Disjoint (tsupport Φ) (frontier s) := Set.disjoint_left.mpr fun x hxΦ hxf ↦ by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs_fin_cov ⟨tsupport_smul_subset_right ψ φ hxΦ, hxf⟩)
    have h0 : Φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hxj] with y hy
      simp [Φ, hψ_zero j hj y hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr h0) hxΦ
  have hΦ_int0 : ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) = 0 :=
    integral_trace_fderiv_smul_eq_zero_of_disjoint_frontier hs hΦ_diff
      φ.hasCompactSupport.smul_left hdisj
  have hdiv_supp_fn {f : E → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
      IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E)) s := by
    have hc_tr : Continuous fun x ↦ LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E) := by
      have heq : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E)) =
          fun x ↦ traceCLM ℝ E (fderiv ℝ f x) := funext fun x ↦ (traceCLM_apply _).symm
      exact heq ▸ (traceCLM ℝ E).continuous.comp (hf.continuous_fderiv one_ne_zero)
    have hsupp_tr : HasCompactSupport (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E)) :=
      HasCompactSupport.of_support_subset_isCompact hfc.isCompact fun x hx ↦ by
        by_contra hnx; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnx])
    exact (hc_tr.integrable_of_hasCompactSupport hsupp_tr).integrableOn
  have hint_Φ₁ := hdiv_supp_fn hΦ₁_diff φ.hasCompactSupport.smul_left
  have hint_Φ := hdiv_supp_fn (hΦ_diff.of_le (by simp)) φ.hasCompactSupport.smul_left
  have hdiv_eq : ∫ x in s, divergenceCLM φ x =
      ∫ x in s, ((1 - ψ x) * divergenceCLM φ x + -(fderiv ℝ ψ x (φ x))) := by
    have hdiv_split (x : E) : divergenceCLM φ x =
        LinearMap.trace ℝ E (fderiv ℝ Φ₁ x : E →ₗ[ℝ] E) +
        LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) := by
      have hsum_fn : (φ : E → E) = fun y ↦ Φ₁ y + Φ y := funext fun y ↦ by
        simp only [Φ₁, Φ]; module
      rw [divergenceCLM_apply, hsum_fn, fderiv_fun_add ((hΦ₁_diff.differentiable one_ne_zero) x)
        ((hΦ_diff.differentiable (by simp)) x), ContinuousLinearMap.toLinearMap_add, map_add]
    calc ∫ x in s, divergenceCLM φ x
        = (∫ x in s, LinearMap.trace ℝ E (fderiv ℝ Φ₁ x : E →ₗ[ℝ] E)) +
            ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) := by
          rw [← integral_add hint_Φ₁ hint_Φ]; congr 1 with x; exact hdiv_split x
      _ = ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ Φ₁ x : E →ₗ[ℝ] E) := by rw [hΦ_int0, add_zero]
      _ = ∫ x in s, ((1 - ψ x) * divergenceCLM φ x + -(fderiv ℝ ψ x (φ x))) := by
          congr 1 with x
          have h1 : DifferentiableAt ℝ (fun y ↦ 1 - ψ y) x :=
            (contDiff_const.sub hψ_diff).differentiable (by simp) x
          have h2 : DifferentiableAt ℝ (φ : E → E) x :=
            (φ.contDiff.of_le (by simp)).differentiable one_ne_zero x
          have hfd_sub : fderiv ℝ (fun y ↦ 1 - ψ y) x = -fderiv ℝ ψ x := by
            simpa [Pi.sub_def] using ((hasFDerivAt_const (1 : ℝ) x).sub
              (hψ_diff.differentiable (by simp) x).hasFDerivAt).fderiv
          rw [show Φ₁ = fun y ↦ (1 - ψ y) • φ y from rfl, trace_fderiv_smul h1 h2,
            divergenceCLM_apply, hfd_sub, neg_apply]
  have h2δ : 2 * δ ≤ ε / (2 * D₀) := by
    calc 2 * δ ≤ 2 * (ε / (4 * D₀)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
      _ = ε / (2 * D₀) := by field_simp [hD₀.ne']; ring
  have h1 : B * (2 : ℝ) ^ n * ω * (M + ε₁) ≤ D₀ := by
    have hpos : 0 ≤ B * (2 : ℝ) ^ n * ω := by positivity
    have hexp : B * (2 : ℝ) ^ n * ω * (M + ε₁ + 1) =
        B * (2 : ℝ) ^ n * ω * (M + ε₁) + B * (2 : ℝ) ^ n * ω := by ring
    dsimp only [D₀]
    linarith
  have hD_bound : B * (2 : ℝ) ^ n * ω * (M + ε₁) * (2 * δ) ≤ ε / 2 :=
    calc B * (2 : ℝ) ^ n * ω * (M + ε₁) * (2 * δ)
        ≤ D₀ * (ε / (2 * D₀)) := mul_le_mul h1 h2δ (by positivity) hD₀.le
      _ = ε / 2 := by field_simp [hD₀.ne']
  have hA_bound : A₀ * ε₁ ≤ ε / 2 := by
    have h4 : A₀ * ε₁ = ε / 4 := by dsimp [ε₁]; field_simp [hA₀_pos.ne']
    linarith
  exact setIntegral_cutoff_divergenceCLM_le hn1 hφ hr_pos (by linarith) hδ hB_pos
    hB_bound hr_le hsum_r hψ_diff hψ_01 hψ_one hψ_fd hdiv_eq hD_bound hA_bound

/-- **Federer's finite-perimeter criterion via topological frontier.** There exists a constant
`C : ℝ≥0` depending only on `E` such that for every open set `Ω : Opens E` and every
Lebesgue null-measurable set `s : Set E`,
`perimeter volume Ω s ≤ (C : ℝ≥0∞) * μH[finrank ℝ E - 1] (frontier s ∩ Ω)`. -/
theorem exists_const_perimeter_le_hausdorffMeasure_frontier :
    ∃ C : ℝ≥0, ∀ (Ω : Opens E) (s : Set E), NullMeasurableSet s volume →
      perimeter volume Ω s ≤ (C : ℝ≥0∞) * μH[finrank ℝ E - 1] (frontier s ∩ Ω) := by
  classical
  set n := finrank ℝ E
  obtain ⟨c, hc0, hc⟩ := exists_cutoff_fderiv_bound (E := E)
  let ω : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  let A₀ : ℝ := (c + 1) * (2 : ℝ) ^ n * ω
  have hA₀_nn : 0 ≤ A₀ := by positivity
  refine ⟨A₀.toNNReal, fun Ω s hs ↦ ?_⟩
  rcases eq_or_ne n 0 with hn0 | hn_ne
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    rw [perimeter_eq_iSup hs]
    refine iSup₂_le fun φ _ ↦ ?_
    have hφ0 : (φ : E → E) = 0 := funext fun _ ↦ Subsingleton.elim _ _
    have hdiv0 : ∀ x, divergenceCLM φ x = 0 := fun x ↦ by simp [divergenceCLM_apply, hφ0]
    simp [hdiv0]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn_ne
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hA₀_pos : 0 < A₀ := by positivity
  have hC_coe : ((A₀.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal A₀ := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal A₀ hA₀_nn]
  rw [hC_coe]
  rcases eq_or_ne (μH[(n : ℝ) - 1] (frontier s ∩ Ω)) ⊤ with htop | hfin_H
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA₀_pos).ne']
    exact le_top
  rw [perimeter_eq_iSup hs]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hM_eq : μH[(n : ℝ) - 1] (frontier s ∩ Ω) =
      ENNReal.ofReal (μH[(n : ℝ) - 1] (frontier s ∩ Ω)).toReal :=
    (ENNReal.ofReal_toReal hfin_H).symm
  rw [hM_eq, ← ENNReal.ofReal_mul hA₀_nn]
  exact ENNReal.ofReal_le_ofReal
    (setIntegral_divergenceCLM_le_of_hausdorffMeasure_lt_top hn1 hc0 hc hs hfin_H.lt_top φ hφ)

end FedererFrontierCriterion

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section FedererFrontierCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Federer's finite-perimeter criterion via raw Hausdorff measure.** A Lebesgue null-measurable
set `s : Set E` whose topological frontier has finite `(Module.finrank ℝ E - 1)`-dimensional
Hausdorff measure has finite global perimeter and locally finite perimeter on `⊤`. -/
theorem HasLocallyFinitePerimeterOn.of_hausdorffMeasure_frontier_lt_top {s : Set E}
    (hs : NullMeasurableSet s volume) (hfin : μH[finrank ℝ E - 1] (frontier s) < ∞) :
    perimeter volume (⊤ : Opens E) s < ∞ ∧ HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s := by
  obtain ⟨C, hC⟩ := exists_const_perimeter_le_hausdorffMeasure_frontier (E := E)
  have hP_lt : perimeter volume (⊤ : Opens E) s < ∞ := by
    refine (hC (⊤ : Opens E) s hs).trans_lt ?_
    rw [Opens.coe_top, inter_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  exact ⟨hP_lt, HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    (hs.mono Measure.restrict_le_self) hP_lt.ne⟩

/-- **Federer's finite-perimeter criterion via Euclidean Hausdorff measure.** A Lebesgue
null-measurable set `s : Set E` whose topological frontier has finite `(Module.finrank ℝ E - 1)`-
dimensional Euclidean Hausdorff measure has finite global perimeter and locally finite perimeter on
`⊤`. -/
theorem HasLocallyFinitePerimeterOn.of_euclideanHausdorffMeasure_frontier_lt_top {s : Set E}
    (hs : NullMeasurableSet s volume) (hfin : μHE[finrank ℝ E - 1] (frontier s) < ∞) :
    perimeter volume (⊤ : Opens E) s < ∞ ∧ HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s := by
  have hH_lt : μH[finrank ℝ E - 1] (frontier s) < ∞ := by
    rcases eq_or_ne (finrank ℝ E) 0 with hn0 | hn_ne
    · have : Subsingleton E := Module.finrank_zero_iff.mp hn0
      have hfr : frontier s = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
        rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
        · simp at hx
        · have huniv : s = Set.univ := eq_univ_of_forall fun z ↦ Subsingleton.elim z y ▸ hy
          simp [huniv] at hx
      rw [hfr, measure_empty]
      exact ENNReal.zero_lt_top
    · have hdim : ((finrank ℝ E : ℝ) - 1) = ((finrank ℝ E - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pred (Nat.pos_of_ne_zero hn_ne)]
      rw [hdim]
      exact Measure.euclideanHausdorffMeasure_lt_top_iff.mp hfin
  exact HasLocallyFinitePerimeterOn.of_hausdorffMeasure_frontier_lt_top hs hH_lt

end FedererFrontierCriterion

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### 3. Vanishing Outer-Normal Integrals and Intersection Decomposition -/

section ZeroIntegralOuterNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma euclideanHausdorffMeasure_reducedBoundary_lt_top_of_isBounded
    {s : Set E} (hb : Bornology.IsBounded s) :
    μHE[finrank ℝ E - 1] (reducedBoundary volume (⊤ : Opens E) s) < ∞ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hsub : reducedBoundary volume (⊤ : Opens E) s ⊆ closedBall (0 : E) R :=
    (reducedBoundary_subset_frontier.trans frontier_subset_closure).trans
      (closure_minimal hR isClosed_closedBall)
  rw [← inter_eq_left.mpr hsub]
  exact euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s (isCompact_closedBall 0 R)
    (subset_univ _)

/-- For every bounded set `s : Set E`, `TauCeti.outerNormal volume ⊤ s` is
`μHE[finrank ℝ E - 1]`-integrable on `TauCeti.reducedBoundary volume ⊤ s`. -/
theorem integrableOn_outerNormal_of_isBounded {s : Set E} (hb : Bornology.IsBounded s) :
    IntegrableOn (outerNormal volume (⊤ : Opens E) s)
      (reducedBoundary volume (⊤ : Opens E) s) μHE[finrank ℝ E - 1] := by
  have hfin := euclideanHausdorffMeasure_reducedBoundary_lt_top_of_isBounded hb
  have : IsFiniteMeasure (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume (⊤ : Opens E) s)) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  refine Integrable.of_bound ?_ 1 ?_
  · refine (measurable_outerNormalBorel (μ := volume) (Ω := (⊤ : Opens E))
        (s := s)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
    exact outerNormalBorel_of_mem hy
  · filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
    exact (norm_outerNormal hy).le

end ZeroIntegralOuterNormal

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section ZeroIntegralOuterNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Vanishing integral of the outer normal.** For every bounded set `s : Set E` of locally finite
perimeter on `⊤`, the `μHE[finrank ℝ E - 1]`-integral of `TauCeti.outerNormal volume ⊤ s` over
`TauCeti.reducedBoundary volume ⊤ s` equals `0`. -/
theorem HasLocallyFinitePerimeterOn.integral_outerNormal_eq_zero {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s) (hb : Bornology.IsBounded s) :
    ∫ y in reducedBoundary volume (⊤ : Opens E) s,
      outerNormal volume (⊤ : Opens E) s y ∂μHE[finrank ℝ E - 1] = 0 := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_max_of_lt_right one_pos
  have hs_cb : s ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hrb_cb : reducedBoundary volume (⊤ : Opens E) s ⊆ closedBall (0 : E) R :=
    (reducedBoundary_subset_frontier.trans frontier_subset_closure).trans
      (closure_minimal hs_cb isClosed_closedBall)
  let η : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hI_eq_zero (v : E) :
      ⟪v, ∫ y in reducedBoundary volume (⊤ : Opens E) s,
        outerNormal volume (⊤ : Opens E) s y ∂μHE[finrank ℝ E - 1]⟫ = 0 := by
    let φ : E → E := fun x ↦ η x • v
    have hφ_diff : ContDiff ℝ 1 φ := (η.contDiff (n := 1)).smul contDiff_const
    have hφ_supp : HasCompactSupport φ := η.hasCompactSupport.smul_right
    have hGG := hs.integral_trace_fderiv_eq_integral_inner_outerNormal hφ_diff hφ_supp
      (subset_univ _)
    have hlhs0 : ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hloc : φ =ᶠ[𝓝 x] fun _ ↦ v := by
        filter_upwards [isOpen_ball.mem_nhds
          (closedBall_subset_ball (by linarith : R < R + 1) (hs_cb hx))] with y hy
        simp [φ, η.one_of_mem_closedBall (ball_subset_closedBall hy)]
      rw [hloc.fderiv_eq, (hasFDerivAt_const v x).fderiv]
      simp
    have hrhs_eq :
        ∫ y in reducedBoundary volume (⊤ : Opens E) s,
          ⟪φ y, outerNormal volume (⊤ : Opens E) s y⟫ ∂μHE[finrank ℝ E - 1] =
        ⟪v, ∫ y in reducedBoundary volume (⊤ : Opens E) s,
          outerNormal volume (⊤ : Opens E) s y ∂μHE[finrank ℝ E - 1]⟫ := by
      rw [← integral_inner (integrableOn_outerNormal_of_isBounded hb) v]
      refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
      have hη1 : η y = 1 :=
        η.one_of_mem_closedBall (closedBall_subset_closedBall (by linarith) (hrb_cb hy))
      simp [φ, hη1]
    rw [hlhs0, hrhs_eq] at hGG
    exact hGG.symm
  exact inner_self_eq_zero.mp (hI_eq_zero _)

/-- **Intersection outer-normal sum identity.** Let `s, t : Set E` be open and bounded, with
locally finite perimeter on `⊤`, and suppose `μHE[finrank ℝ E - 1] (frontier s ∩ frontier t) = 0`.
Then the integral of `TauCeti.outerNormal volume ⊤ s` over `reducedBoundary volume ⊤ s ∩ t` plus
the integral of `TauCeti.outerNormal volume ⊤ t` over `s ∩ reducedBoundary volume ⊤ t` is `0`. -/
theorem HasLocallyFinitePerimeterOn.integral_outerNormal_inter_eq_add {s t : Set E}
    (hs_open : IsOpen s) (ht_open : IsOpen t)
    (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s)
    (ht : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) t)
    (hfr : μHE[finrank ℝ E - 1] (frontier s ∩ frontier t) = 0) :
    (∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ t,
        outerNormal volume (⊤ : Opens E) s y ∂μHE[finrank ℝ E - 1]) +
      (∫ y in s ∩ reducedBoundary volume (⊤ : Opens E) t,
        outerNormal volume (⊤ : Opens E) t y ∂μHE[finrank ℝ E - 1]) = 0 := by
  have hs_perim_lt : perimeter volume (⊤ : Opens E) s < ∞ := by
    rw [hs.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
    exact euclideanHausdorffMeasure_reducedBoundary_lt_top_of_isBounded hs_bdd
  have ht_perim_lt : perimeter volume (⊤ : Opens E) t < ∞ := by
    rw [ht.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
    exact euclideanHausdorffMeasure_reducedBoundary_lt_top_of_isBounded ht_bdd
  have hst_perim_lt : perimeter volume (⊤ : Opens E) (s ∩ t) < ∞ :=
    (perimeter_inter_le hs.nullMeasurableSet_restrict ht.nullMeasurableSet_restrict).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hs_perim_lt, ht_perim_lt⟩)
  have hst : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) (s ∩ t) :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top
      (hs_open.inter ht_open).measurableSet.nullMeasurableSet hst_perim_lt.ne
  have hst_bdd : Bornology.IsBounded (s ∩ t) := hs_bdd.subset inter_subset_left
  let Ut : Opens E := ⟨t, ht_open⟩
  let Us : Opens E := ⟨s, hs_open⟩
  have hst_Ut : s ∩ t =ᵐ[volume.restrict Ut] s := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_restrict_mem ht_open.measurableSet] with y hy
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
  have hst_Us : s ∩ t =ᵐ[volume.restrict Us] t := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_restrict_mem hs_open.measurableSet] with y hy
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩
  have hrb_t :
      reducedBoundary volume (⊤ : Opens E) (s ∩ t) ∩ t =
        reducedBoundary volume (⊤ : Opens E) s ∩ t :=
    hst.reducedBoundary_inter_open_eq_of_ae_eq hs le_top hst_Ut
  have hrb_s :
      reducedBoundary volume (⊤ : Opens E) (s ∩ t) ∩ s =
        reducedBoundary volume (⊤ : Opens E) t ∩ s :=
    hst.reducedBoundary_inter_open_eq_of_ae_eq ht le_top hst_Us
  have hsub_union :
      (reducedBoundary volume (⊤ : Opens E) s ∩ t) ∪
        (s ∩ reducedBoundary volume (⊤ : Opens E) t) ⊆
      reducedBoundary volume (⊤ : Opens E) (s ∩ t) := by
    rw [← hrb_t, inter_comm s (reducedBoundary volume ⊤ t), ← hrb_s]
    exact union_subset inter_subset_left inter_subset_left
  have hsdiff_null :
      μHE[finrank ℝ E - 1]
        (reducedBoundary volume (⊤ : Opens E) (s ∩ t) \
          ((reducedBoundary volume (⊤ : Opens E) s ∩ t) ∪
            (s ∩ reducedBoundary volume (⊤ : Opens E) t))) = 0 := by
    refine measure_mono_null (fun y ⟨hy_rb, hy_not⟩ ↦ ?_) hfr
    have hy_fr : y ∈ frontier (s ∩ t) := reducedBoundary_subset_frontier hy_rb
    have hy_cl : y ∈ closure s ∧ y ∈ closure t :=
      ⟨closure_mono inter_subset_left hy_fr.1, closure_mono inter_subset_right hy_fr.1⟩
    have hy_ns : y ∉ s := fun hys ↦ by
      have hmem : y ∈ reducedBoundary volume (⊤ : Opens E) (s ∩ t) ∩ s := ⟨hy_rb, hys⟩
      rw [hrb_s] at hmem
      exact hy_not (Or.inr ⟨hys, hmem.1⟩)
    have hy_nt : y ∉ t := fun hyt ↦
      hy_not (Or.inl (hrb_t ▸ ⟨hy_rb, hyt⟩))
    exact ⟨⟨hy_cl.1, fun hys ↦ hy_ns (interior_subset hys)⟩,
      ⟨hy_cl.2, fun hyt ↦ hy_nt (interior_subset hyt)⟩⟩
  have hae_rb :
      reducedBoundary volume (⊤ : Opens E) (s ∩ t) =ᵐ[μHE[finrank ℝ E - 1]]
        (reducedBoundary volume (⊤ : Opens E) s ∩ t) ∪
          (s ∩ reducedBoundary volume (⊤ : Opens E) t) := by
    refine ae_eq_set.mpr ⟨hsdiff_null, ?_⟩
    rw [sdiff_eq_empty.mpr hsub_union, measure_empty]
  have hdisj :
      Disjoint (reducedBoundary volume (⊤ : Opens E) s ∩ t)
        (s ∩ reducedBoundary volume (⊤ : Opens E) t) := by
    rw [Set.disjoint_left]
    intro y ⟨hy_rb, _⟩ ⟨hys, _⟩
    exact (reducedBoundary_subset_frontier hy_rb).2 (hs_open.interior_eq.symm ▸ hys)
  have hint_st := integrableOn_outerNormal_of_isBounded hst_bdd
  have hint_1 :
      IntegrableOn (outerNormal volume (⊤ : Opens E) (s ∩ t))
        (reducedBoundary volume (⊤ : Opens E) s ∩ t) μHE[finrank ℝ E - 1] :=
    hint_st.mono_set (subset_union_left.trans hsub_union)
  have hint_2 :
      IntegrableOn (outerNormal volume (⊤ : Opens E) (s ∩ t))
        (s ∩ reducedBoundary volume (⊤ : Opens E) t) μHE[finrank ℝ E - 1] :=
    hint_st.mono_set (subset_union_right.trans hsub_union)
  have hcongr_1 :
      ∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ t,
        outerNormal volume (⊤ : Opens E) (s ∩ t) y ∂μHE[finrank ℝ E - 1] =
      ∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ t,
        outerNormal volume (⊤ : Opens E) s y ∂μHE[finrank ℝ E - 1] := by
    refine setIntegral_congr_fun
        (measurableSet_reducedBoundary_measurability.inter ht_open.measurableSet) fun y hy ↦ ?_
    have hy' : y ∈ reducedBoundary volume (⊤ : Opens E) (s ∩ t) ∩ Ut := hrb_t.symm ▸ hy
    exact hst.outerNormal_eq_of_ae_eq_on_open hs le_top hst_Ut hy'
  have hcongr_2 :
      ∫ y in s ∩ reducedBoundary volume (⊤ : Opens E) t,
        outerNormal volume (⊤ : Opens E) (s ∩ t) y ∂μHE[finrank ℝ E - 1] =
      ∫ y in s ∩ reducedBoundary volume (⊤ : Opens E) t,
        outerNormal volume (⊤ : Opens E) t y ∂μHE[finrank ℝ E - 1] := by
    refine setIntegral_congr_fun
        (hs_open.measurableSet.inter measurableSet_reducedBoundary_measurability) fun y hy ↦ ?_
    have hy' : y ∈ reducedBoundary volume (⊤ : Opens E) (s ∩ t) ∩ Us :=
      hrb_s.symm ▸ ⟨hy.2, hy.1⟩
    exact hst.outerNormal_eq_of_ae_eq_on_open ht le_top hst_Us hy'
  have hzero := hst.integral_outerNormal_eq_zero hst_bdd
  rw [setIntegral_congr_set hae_rb,
    setIntegral_union hdisj
      (hs_open.measurableSet.inter measurableSet_reducedBoundary_measurability) hint_1 hint_2,
    hcongr_1, hcongr_2] at hzero
  exact hzero

/-- **Intersection outer-normal norm bound.** Under the hypotheses of
`integral_outerNormal_inter_eq_add`, the norm of the integral
of `TauCeti.outerNormal volume ⊤ s` over `reducedBoundary volume ⊤ s ∩ t` is bounded by both
`(μHE[finrank ℝ E - 1] (s ∩ reducedBoundary volume ⊤ t)).toReal` and
`(perimeter volume ⊤ t).toReal`. -/
theorem HasLocallyFinitePerimeterOn.norm_integral_outerNormal_inter_le {s t : Set E}
    (hs_open : IsOpen s) (ht_open : IsOpen t)
    (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s)
    (ht : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) t)
    (hfr : μHE[finrank ℝ E - 1] (frontier s ∩ frontier t) = 0) :
    ‖∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ t,
        outerNormal volume (⊤ : Opens E) s y ∂μHE[finrank ℝ E - 1]‖ ≤
      (μHE[finrank ℝ E - 1] (s ∩ reducedBoundary volume (⊤ : Opens E) t)).toReal ∧
    ‖∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ t,
        outerNormal volume (⊤ : Opens E) s y ∂μHE[finrank ℝ E - 1]‖ ≤
      (perimeter volume (⊤ : Opens E) t).toReal := by
  have hadd := hs.integral_outerNormal_inter_eq_add hs_open ht_open hs_bdd ht_bdd ht hfr
  have heq :
      ∫ y in reducedBoundary volume (⊤ : Opens E) s ∩ t,
        outerNormal volume (⊤ : Opens E) s y ∂μHE[finrank ℝ E - 1] =
      -∫ y in s ∩ reducedBoundary volume (⊤ : Opens E) t,
        outerNormal volume (⊤ : Opens E) t y ∂μHE[finrank ℝ E - 1] :=
    eq_neg_of_add_eq_zero_left hadd
  have hRt_lt : μHE[finrank ℝ E - 1] (reducedBoundary volume (⊤ : Opens E) t) < ∞ :=
    euclideanHausdorffMeasure_reducedBoundary_lt_top_of_isBounded ht_bdd
  have hsRt_lt : μHE[finrank ℝ E - 1] (s ∩ reducedBoundary volume (⊤ : Opens E) t) < ∞ :=
    (measure_mono inter_subset_right).trans_lt hRt_lt
  have hnorm_le :
      ‖∫ y in s ∩ reducedBoundary volume (⊤ : Opens E) t,
          outerNormal volume (⊤ : Opens E) t y ∂μHE[finrank ℝ E - 1]‖ ≤
        (μHE[finrank ℝ E - 1] (s ∩ reducedBoundary volume (⊤ : Opens E) t)).toReal := by
    have hbnd := norm_setIntegral_le_of_norm_le_const (C := (1 : ℝ)) hsRt_lt
      fun y hy ↦ (norm_outerNormal hy.2).le
    simpa [measureReal_def] using hbnd
  rw [heq, norm_neg]
  refine ⟨hnorm_le, hnorm_le.trans ?_⟩
  rw [ht.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  exact ENNReal.toReal_mono hRt_lt.ne (measure_mono inter_subset_right)

end ZeroIntegralOuterNormal

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### 4. Active and Sharpness Witnesses -/

section Witnesses

/-- Active witness on `EuclideanSpace ℝ (Fin 2)`: the `μHE[1]`-integral of the outer normal over
the reduced boundary of the unit ball vanishes. -/
theorem integral_outerNormal_ball_fin_two :
    ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) y ∂μHE[1] = 0 := by
  have h := hasLocallyFinitePerimeterOn_ball_fin_two.integral_outerNormal_eq_zero isBounded_ball
  simpa using h

private lemma euclideanHausdorffMeasure_frontier_inter_balls_eq_zero :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    μHE[1] (frontier (ball ((2 : ℝ) • e₀) 2) ∩ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      0 := by
  intro e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hfrO : frontier (ball ((2 : ℝ) • e₀) 2) = sphere ((2 : ℝ) • e₀) 2 :=
    frontier_ball _ two_ne_zero
  have hfrB : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := frontier_ball _ one_ne_zero
  rw [hfrO, hfrB]
  let p₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 4, √(15 / 16)]
  let p₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 4, -√(15 / 16)]
  have hsub : sphere ((2 : ℝ) • e₀) 2 ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro y ⟨hyO, hyB⟩
    have hny : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hyB
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
      have h1 : ‖y‖ ^ 2 = ∑ i : Fin 2, ‖y i‖ ^ 2 := EuclideanSpace.norm_sq_eq y
      simpa [hny, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1.symm
    have hd_sq : ‖y - (2 : ℝ) • e₀‖ ^ 2 = 4 := by
      rw [← dist_eq_norm, mem_sphere.mp hyO]; norm_num
    have hinner : ⟪y, e₀⟫ = 1 / 4 := by
      have h_exp : ‖y - (2 : ℝ) • e₀‖ ^ 2 =
          ‖y‖ ^ 2 - 4 * ⟪y, e₀⟫ + 4 * ‖e₀‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg zero_le_two]
        ring
      rw [hd_sq, hny, he₀_norm] at h_exp
      linarith
    have hy0 : y 0 = 1 / 4 := by
      have h0 : ⟪y, e₀⟫ = y 0 := by simp [e₀, EuclideanSpace.inner_eq_star_dotProduct]
      linarith
    have hy1_sq : y 1 ^ 2 = 15 / 16 := by rw [hy0] at hy_sq; linarith
    have hy1_abs : y 1 = √(15 / 16) ∨ y 1 = -√(15 / 16) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by rw [hy1_sq, Real.sq_sqrt (by norm_num)] : y 1 ^ 2 = √(15 / 16) ^ 2) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hy1_abs with h | h
    · left; ext i; fin_cases i <;> simp [p₁, hy0, h]
    · right; ext i; fin_cases i <;> simp [p₂, hy0, h]
  have hfin_set : ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))).Finite := Set.toFinite _
  have hμH0 : μH[(1 : ℝ)] ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) one_pos
    exact hfin_set.measure_zero μH[(1 : ℝ)]
  have hμH0' : μH[((1 : ℕ) : ℝ)] ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    simpa using hμH0
  exact measure_mono_null hsub (Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr hμH0')

private lemma euclideanHausdorffMeasure_ball_inter_sphere_pos :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    0 < μHE[1] (ball ((2 : ℝ) • e₀) 2 ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro e₀
  let O : Set (EuclideanSpace ℝ (Fin 2)) := ball ((2 : ℝ) • e₀) 2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    refine ⟨?_, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
    rw [mem_ball, dist_eq_norm, show e₀ - (2 : ℝ) • e₀ = -e₀ by module, norm_neg, he₀_norm]
    norm_num
  by_contra! h0
  have hμ0 : μHE[1] (O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := nonpos_iff_eq_zero.mp h0
  have hex_cov (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      ∃ Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        (x : EuclideanSpace ℝ (Fin 2)) ∈ Q '' O := by
    by_cases hx : (x : EuclideanSpace ℝ (Fin 2)) = e₀
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa [hx] using he₀_mem.1⟩
    let v : EuclideanSpace ℝ (Fin 2) := (x : EuclideanSpace ℝ (Fin 2)) - e₀
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := (ℝ ∙ v)ᗮ
    refine ⟨K.reflection, ?_⟩
    have hnx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hsum : (x : EuclideanSpace ℝ (Fin 2)) + e₀ ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      calc ⟪(x : EuclideanSpace ℝ (Fin 2)) + e₀, (x : EuclideanSpace ℝ (Fin 2)) - e₀⟫
          = ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - ‖e₀‖ ^ 2 := by
            rw [inner_add_left, inner_sub_right, inner_sub_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm e₀]
            ring
        _ = 0 := by rw [hnx, he₀_norm, sub_self]
    have hv : v ∈ Kᗮ := Submodule.orthogonal_orthogonal (ℝ ∙ v) ▸
      Submodule.mem_span_singleton_self v
    have hdecomp : e₀ = (2⁻¹ : ℝ) • ((x : EuclideanSpace ℝ (Fin 2)) + e₀) - (2⁻¹ : ℝ) • v := by
      dsimp [v]; module
    have hQe₀ : K.reflection e₀ = x := by
      rw [hdecomp, map_sub, map_smul, map_smul,
        Submodule.reflection_mem_subspace_eq_self hsum,
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hv,
        smul_neg, sub_neg_eq_add]
      dsimp [v]; module
    exact ⟨e₀, he₀_mem.1, hQe₀⟩
  choose Q hQ using hex_cov
  obtain ⟨F, hF⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).elim_finite_subcover
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ Q x '' O)
    (fun x ↦ (Q x).toHomeomorph.isOpenMap O isOpen_ball)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hQ ⟨z, hz⟩⟩
  have hsp_sub : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      ⋃ x ∈ F, Q x '' (O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun z hz ↦ by
    obtain ⟨x, hxF, hzQ⟩ := mem_iUnion₂.mp (hF hz)
    obtain ⟨w, hwO, rfl⟩ := hzQ
    refine mem_iUnion₂.mpr ⟨x, hxF, w, ⟨hwO, ?_⟩, rfl⟩
    simpa [mem_sphere_zero_iff_norm] using hz
  have hsp_zero : μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
    refine measure_mono_null hsp_sub ((measure_biUnion_null_iff (Finset.countable_toSet F)).mpr
      fun x _ ↦ ?_)
    rw [(Q x).isometry.euclideanHausdorffMeasure_image, hμ0]
  have hsp_pos : 0 < μHE[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have h := euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin 2))
    rw [finrank_euclideanSpace_fin] at h
    rw [h]
    exact ENNReal.mul_pos (by simp) (measure_ball_pos volume _ one_pos).ne'
  exact hsp_pos.ne' hsp_zero

/-- Active witness on `EuclideanSpace ℝ (Fin 2)`: for `O = ball ((2 : ℝ) • e₀) 2` and
`B = ball 0 1`, the sum of the two complementary boundary outer-normal integrals vanishes while
their difference is nonzero. -/
theorem exists_ne_zero_sub_integral_outerNormal_inter_balls :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let O : Set (EuclideanSpace ℝ (Fin 2)) := ball ((2 : ℝ) • e₀) 2
    let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    (∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) O ∩ B,
        outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) O y ∂μHE[1]) +
      (∫ y in O ∩ reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) B,
        outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) B y ∂μHE[1]) = 0 ∧
    (∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) O ∩ B,
        outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) O y ∂μHE[1]) -
      (∫ y in O ∩ reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) B,
        outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) B y ∂μHE[1]) ≠ 0 := by
  intro e₀ O B
  have hO_lfp : HasLocallyFinitePerimeterOn volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) O :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
      rw [perimeter_ball two_pos]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
        measure_ball_lt_top.ne
  have hB_lfp := hasLocallyFinitePerimeterOn_ball_fin_two
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hfr : μHE[1] (frontier O ∩ frontier B) = 0 :=
    euclideanHausdorffMeasure_frontier_inter_balls_eq_zero
  have hadd := hO_lfp.integral_outerNormal_inter_eq_add isOpen_ball isOpen_ball
    isBounded_ball isBounded_ball hB_lfp (by simpa using hfr)
  have hadd' :
      (∫ y in reducedBoundary volume ⊤ O ∩ B, outerNormal volume ⊤ O y ∂μHE[1]) +
        (∫ y in O ∩ reducedBoundary volume ⊤ B, outerNormal volume ⊤ B y ∂μHE[1]) = 0 := by
    simpa using hadd
  refine ⟨hadd', ?_⟩
  let I₂ := ∫ y in O ∩ reducedBoundary volume ⊤ B, outerNormal volume ⊤ B y ∂μHE[1]
  have hdiff_eq :
      (∫ y in reducedBoundary volume ⊤ O ∩ B, outerNormal volume ⊤ O y ∂μHE[1]) - I₂ =
        -(2 : ℝ) • I₂ := by
    have h1 : (∫ y in reducedBoundary volume ⊤ O ∩ B, outerNormal volume ⊤ O y ∂μHE[1]) = -I₂ :=
      eq_neg_of_add_eq_zero_left hadd'
    rw [h1]; module
  rw [hdiff_eq]
  suffices hI₂_ne : I₂ ≠ 0 by
    intro h0
    exact hI₂_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num : -(2 : ℝ) ≠ 0))
  have hI₂_pos : 0 < ⟪e₀, I₂⟫ := by
    have hrbB : reducedBoundary volume ⊤ B = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      reducedBoundary_ball (by norm_num) 0 one_pos
    have hI₂_eq : I₂ = ∫ y in O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y ∂μHE[1] := by
      dsimp only [I₂]
      rw [hrbB]
      refine setIntegral_congr_fun (isOpen_ball.measurableSet.inter isClosed_sphere.measurableSet)
        fun y hy ↦ ?_
      simpa using outerNormal_ball_eq_of_mem_sphere (by norm_num) one_pos hy.2
    have hmeas_pos : 0 < μHE[1] (O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      euclideanHausdorffMeasure_ball_inter_sphere_pos
    have hmeas_lt : μHE[1] (O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) < ∞ := by
      refine (measure_mono inter_subset_right).trans_lt ?_
      have h := euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin 2))
      rw [finrank_euclideanSpace_fin] at h
      rw [h]
      exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
    have hint_y : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ y)
        (O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) μHE[1] :=
      Measure.integrableOn_of_bounded hmeas_lt.ne aestronglyMeasurable_id (M := 1)
        (ae_restrict_of_forall_mem (isOpen_ball.measurableSet.inter isClosed_sphere.measurableSet)
          fun y hy ↦ (mem_sphere_zero_iff_norm.mp hy.2).le)
    rw [hI₂_eq, ← integral_inner hint_y e₀]
    have hlow : (1 / 4 : ℝ) * (μHE[1] (O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal ≤
        ∫ y in O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ⟪e₀, y⟫ ∂μHE[1] := by
      have h14_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ))
          (O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) μHE[1] := integrableOn_const hmeas_lt.ne
      have hmono := setIntegral_mono_on h14_int (hint_y.const_inner e₀)
        (isOpen_ball.measurableSet.inter isClosed_sphere.measurableSet) fun y ⟨hyO, hyS⟩ ↦ ?_
      · simpa [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] using hmono
      · have hny : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hyS
        have hd : ‖y - (2 : ℝ) • e₀‖ ^ 2 < 4 := by
          have := mem_ball.mp hyO
          rw [dist_eq_norm] at this
          nlinarith [norm_nonneg (y - (2 : ℝ) • e₀)]
        have h_exp : ‖y - (2 : ℝ) • e₀‖ ^ 2 =
            ‖y‖ ^ 2 - 4 * ⟪e₀, y⟫ + 4 * ‖e₀‖ ^ 2 := by
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg zero_le_two,
            real_inner_comm y e₀]
          ring
        rw [hny, he₀_norm] at h_exp
        linarith
    have hpos_real :
        0 < (1 / 4 : ℝ) * (μHE[1] (O ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal :=
      mul_pos (by norm_num) (ENNReal.toReal_pos hmeas_pos.ne' hmeas_lt.ne)
    exact hpos_real.trans_le hlow
  intro hI₂0
  rw [hI₂0, inner_zero_right] at hI₂_pos
  exact lt_irrefl 0 hI₂_pos

/-- Sharpness witness for Federer's frontier criterion: the infinite-perimeter set
`PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` has infinite `0`-dimensional
Hausdorff frontier measure. -/
theorem not_hausdorffMeasure_frontier_lt_top_harmonicAlternatingIntervals :
    μH[0] (frontier harmonicAlternatingIntervals) = ⊤ := by
  let p : ℕ → ℝ := fun n ↦ 1 / (2 * (n : ℝ) + 1)
  have hp_mem (n : ℕ) : p n ∈ frontier harmonicAlternatingIntervals := by
    refine ⟨?_, ?_⟩
    · refine closure_mono (subset_iUnion _ n) ?_
      have hlt : 1 / (2 * (n : ℝ) + 2) < 1 / (2 * (n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      rw [closure_Ioo hlt.ne]
      exact ⟨hlt.le, le_rfl⟩
    · rw [isOpen_harmonicAlternatingIntervals.interior_eq]
      intro hmem
      obtain ⟨m, hm1, hm2⟩ := mem_harmonicAlternatingIntervals.mp hmem
      have hm1' : 2 * (n : ℝ) + 1 < 2 * (m : ℝ) + 2 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp hm1
      have hm2' : 2 * (m : ℝ) + 1 < 2 * (n : ℝ) + 1 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp hm2
      have hm1_nat : 2 * n + 1 < 2 * m + 2 := by exact_mod_cast hm1'
      have hm2_nat : 2 * m + 1 < 2 * n + 1 := by exact_mod_cast hm2'
      omega
  have hp_inj : Function.Injective p := fun m n hmn ↦ by
    have hden : 2 * (m : ℝ) + 1 = 2 * (n : ℝ) + 1 := by
      simpa [p] using congrArg Inv.inv hmn
    have hnat : 2 * m + 1 = 2 * n + 1 := by exact_mod_cast hden
    omega
  rw [hausdorffMeasure_zero_eq_count]
  exact Measure.count_apply_infinite (Set.infinite_of_injective_forall_mem hp_inj hp_mem)

end Witnesses

end TauCeti
