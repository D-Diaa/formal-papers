module

public import PaperLib.Analysis.Convolution.WeightedMollification
public import PaperLib.MeasureTheory.Function.GeneralizedInverse.Measure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Order.Monotone.Extension
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Lebesgue Decomposition and Absolute Continuity for Monotone Functions

Lebesgue decomposition equivalences, restriction invariance of Radon–Nikodym derivatives,
absolute continuity characterizations, Bochner integral representations, Lebesgue decompositions
into absolutely continuous and singular parts, and almost-everywhere Radon–Nikodym
differentiability for extended-real monotone functions `G : ℝ → EReal`:

* General Lebesgue-decomposition equivalences and restriction invariance of `rnDeriv`
  (`Measure.absolutelyContinuous_iff_singularPart_eq_zero`,
  `Measure.tfae_absolutelyContinuous_withDensity_rnDeriv`,
  `Measure.rnDeriv_restrict_ae_eq`).
* Absolute continuity equivalences for monotone `G : ℝ → EReal` on open convex
  `U ≤ regularDomain G` (`locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac`,
  `locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac_regularDomain`,
  `locallyAbsolutelyContinuousOn_realRestrict_iff_exists_lintegral`), density representations
  (`assocMeasure_restrict_eq_withDensity_rnDeriv`, `assocMeasure_eq_withDensity_rnDeriv`),
  and Bochner integral representations
  (`intervalIntegrable_toReal_rnDeriv`,
  `sub_eq_intervalIntegral_toReal_rnDeriv_of_locallyAbsolutelyContinuousOn`).
* Lebesgue decomposition of `G` via `distFun` / `distFunEReal` into absolutely continuous and
  singular components (`distFun_assocMeasure_eq_add_singularPart`,
  `rightVersion_eq_distFunEReal_add_singularPart`,
  `locallyAbsolutelyContinuousOn_distFunEReal_withDensity_rnDeriv`,
  `mutuallySingular_assocMeasure_distFunEReal_singularPart`), vanishing a.e. derivative of
  singular distribution functions (`ae_hasDerivAt_zero_distFun_of_mutuallySingular`), and
  almost-everywhere Radon–Nikodym differentiability (`ae_hasDerivAt_toReal_rnDeriv_realRestrict`).

## Main definitions

* `PaperLib.MeasureTheory.Measure.absolutelyContinuous_iff_singularPart_eq_zero`,
  `PaperLib.MeasureTheory.Measure.tfae_absolutelyContinuous_withDensity_rnDeriv`,
  `PaperLib.MeasureTheory.Measure.rnDeriv_restrict_ae_eq`
* `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_realRestrict_of_lintegral_eq`,
  `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac`,
  `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_realRestrict_iff_exists_lintegral`
* `PaperLib.MeasureTheory.assocMeasure_restrict_eq_withDensity_rnDeriv`,
  `PaperLib.MeasureTheory.assocMeasure_eq_withDensity_rnDeriv`,
  `PaperLib.MeasureTheory.intervalIntegrable_toReal_rnDeriv`,
  `PaperLib.MeasureTheory.sub_eq_intervalIntegral_toReal_rnDeriv_of_locallyAbsolutelyContinuousOn`
* `PaperLib.MeasureTheory.distFun_assocMeasure_eq_add_singularPart`,
  `PaperLib.MeasureTheory.rightVersion_eq_distFunEReal_add_singularPart`,
  `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_distFunEReal_withDensity_rnDeriv`,
  `PaperLib.MeasureTheory.mutuallySingular_assocMeasure_distFunEReal_singularPart`,
  `PaperLib.MeasureTheory.ae_hasDerivAt_zero_distFun_of_mutuallySingular`,
  `PaperLib.MeasureTheory.ae_hasDerivAt_toReal_rnDeriv_realRestrict`

## References

* P. Embrechts and M. Hofert, *A note on generalized inverses*, Math. Methods Oper. Res. 77 (2013),
  423–432.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
  Chapter 0, §4.
-/

public section

open Filter Set TopologicalSpace Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### General Lebesgue decomposition equivalences and `rnDeriv` restriction -/

section LebesgueTFAE

variable {α : Type*} [MeasurableSpace α]

/-- A measure `μ` having a Lebesgue decomposition with respect to `ρ` is absolutely continuous
with respect to `ρ` if and only if its singular part vanishes. -/
theorem Measure.absolutelyContinuous_iff_singularPart_eq_zero (μ ρ : Measure α)
    [μ.HaveLebesgueDecomposition ρ] :
    μ ≪ ρ ↔ μ.singularPart ρ = 0 :=
  (MeasureTheory.Measure.singularPart_eq_zero μ ρ).symm

/-- For σ-finite measures `μ` and `ρ`, `ρ ≪ μ` is equivalent to `ρ` being absolutely
continuous with respect to `ρ.withDensity (μ.rnDeriv ρ)`, and equivalently to strict positivity
`0 < μ.rnDeriv ρ` `ρ`-almost everywhere. -/
theorem Measure.tfae_absolutelyContinuous_withDensity_rnDeriv (μ ρ : Measure α)
    [SigmaFinite μ] [SigmaFinite ρ] :
    [ρ ≪ μ,
      ρ ≪ ρ.withDensity (μ.rnDeriv ρ),
      ∀ᵐ x ∂ρ, 0 < μ.rnDeriv ρ x].TFAE := by
  tfae_have 1 → 2 := fun h ↦ MeasureTheory.Measure.absolutelyContinuous_withDensity_rnDeriv h
  tfae_have 2 → 1 := fun h ↦ h.trans (MeasureTheory.Measure.absolutelyContinuous_of_le
    (MeasureTheory.Measure.withDensity_rnDeriv_le μ ρ))
  tfae_have 2 → 3 := fun h ↦ by
    have hm : MeasurableSet {x : α | μ.rnDeriv ρ x = 0} :=
      (MeasureTheory.Measure.measurable_rnDeriv μ ρ) (measurableSet_singleton 0)
    have hzero : (ρ.withDensity (μ.rnDeriv ρ)) {x : α | μ.rnDeriv ρ x = 0} = 0 := by
      rw [withDensity_apply _ hm]
      exact (setLIntegral_eq_zero_iff hm (MeasureTheory.Measure.measurable_rnDeriv μ ρ)).mpr
        (Eventually.of_forall fun _ hx ↦ hx)
    filter_upwards [compl_mem_ae_iff.mpr (by simpa using h hzero)] with x hx
    exact pos_iff_ne_zero.mpr hx
  tfae_have 3 → 2 := fun h ↦
    withDensity_absolutelyContinuous' (MeasureTheory.Measure.measurable_rnDeriv μ ρ).aemeasurable
      (h.mono fun _ hx ↦ hx.ne')
  tfae_finish

/-- Restricting the reference measure `ρ` to a measurable set `S` leaves `μ.rnDeriv ρ`
unchanged `ρ.restrict S`-almost everywhere. -/
theorem Measure.rnDeriv_restrict_ae_eq (μ ρ : Measure α) [SigmaFinite ρ]
    [μ.HaveLebesgueDecomposition ρ] {S : Set α} (hS : MeasurableSet S) :
    μ.rnDeriv (ρ.restrict S) =ᵐ[ρ.restrict S] μ.rnDeriv ρ := by
  let ξ : Measure α := μ.restrict Sᶜ + (μ.singularPart ρ).restrict S
  have hξ : ξ ⟂ₘ ρ.restrict S := MeasureTheory.Measure.MutuallySingular.add_left
    ⟨S, hS, by simp [MeasureTheory.Measure.restrict_apply hS],
      by simp [MeasureTheory.Measure.restrict_apply hS.compl]⟩
    ((MeasureTheory.Measure.mutuallySingular_singularPart μ ρ).mono
      MeasureTheory.Measure.restrict_le_self MeasureTheory.Measure.restrict_le_self)
  have hadd : μ = ξ + (ρ.restrict S).withDensity (μ.rnDeriv ρ) := by
    dsimp [ξ]; rw [add_assoc, ← restrict_withDensity hS, ← MeasureTheory.Measure.restrict_add,
      ← μ.haveLebesgueDecomposition_add ρ, add_comm (μ.restrict Sᶜ),
      MeasureTheory.Measure.restrict_add_restrict_compl hS]
  exact (MeasureTheory.Measure.eq_rnDeriv
    (MeasureTheory.Measure.measurable_rnDeriv μ ρ) hξ hadd).symm

end LebesgueTFAE

/-! ### Local helpers -/

section Helpers

private lemma exists_lt_gt_mem_of_isOpen {s : Set ℝ} (hs : IsOpen s) {x : ℝ} (hx : x ∈ s) :
    ∃ u v : ℝ, u < x ∧ x < v ∧ u ∈ s ∧ v ∈ s := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs x hx
  have hh : |ε| / 2 < ε := by rw [abs_of_pos hε]; linarith
  exact ⟨x - ε / 2, x + ε / 2, by linarith, by linarith,
    hb (by simp [Metric.mem_ball, hh]), hb (by simp [Metric.mem_ball, hh])⟩

private lemma mem_regularDomain_leftVersion {G : ℝ → EReal} (hG : Monotone G) {x : ℝ}
    (hx : x ∈ (regularDomain G : Set ℝ)) : x ∈ regularDomain (leftVersion G) := by
  rw [regularDomain_eq_of_isMonotoneVersion hG (isMonotoneVersion_leftVersion hG)]; exact hx

private lemma mem_regularDomain_rightVersion {G : ℝ → EReal} (hG : Monotone G) {x : ℝ}
    (hx : x ∈ (regularDomain G : Set ℝ)) : x ∈ regularDomain (rightVersion G) := by
  rw [regularDomain_eq_of_isMonotoneVersion hG (isMonotoneVersion_rightVersion hG)]; exact hx

private lemma ext_of_Ioc_opens {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ ν : Measure ↥U) [IsLocallyFiniteMeasure μ]
    (h : ∀ ⦃a b : ↥U⦄, a < b → μ (Set.Ioc a b) = ν (Set.Ioc a b)) : μ = ν := by
  have := orderTopology_opens hU; have := compactIccSpace_opens hU; have := noMinOrder_opens U
  refine MeasureTheory.Measure.ext_of_Ioc' μ ν (fun a b _ ↦ ?_) h
  exact ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

private lemma measure_Ioc_ne_top_opens {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (a b : ↥U) : μ (Set.Ioc a b) ≠ ∞ := by
  have := compactIccSpace_opens hU
  exact ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

private lemma image_coe_Ioc {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (a b : ↥U) : ((↑) : ↥U → ℝ) '' Set.Ioc a b = Set.Ioc a.1 b.1 := by
  ext x; simp only [Set.mem_image, Set.mem_Ioc]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
    fun hx ↦ ⟨⟨x, hU.ordConnected.out a.2 b.2 ⟨hx.1.le, hx.2⟩⟩, hx, rfl⟩⟩

private lemma exists_rat_Ioo_subset_of_mem {U : TopologicalSpace.Opens ℝ} {x : ℝ}
    (hx : x ∈ (U : Set ℝ)) :
    ∃ p q : ℚ, (p : ℝ) < x ∧ x < q ∧ Set.Icc (p : ℝ) q ⊆ (U : Set ℝ) := by
  obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  obtain ⟨p, _, hpx⟩ := exists_rat_btwn (show x - ε / 2 < x by linarith)
  obtain ⟨q, hxq, _⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith)
  exact ⟨p, q, hpx, hxq, fun y hy ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩)⟩

private lemma realRestrict_eq_versions_of_singleton_eq_zero {G : ℝ → EReal} (hG : Monotone G)
    {U : TopologicalSpace.Opens ℝ} (hUG : U ≤ regularDomain G)
    (hnoatom : ∀ x (hx : x ∈ (U : Set ℝ)), assocMeasure G {⟨x, hUG hx⟩} = 0)
    {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
    leftVersion G x = G x ∧ G x = rightVersion G x ∧
      realRestrict (rightVersion G) x = realRestrict G x := by
  have hzero := hnoatom x hx
  rw [assocMeasure_singleton hG, ENNReal.ofReal_eq_zero, sub_nonpos] at hzero
  have hl_mem := mem_regularDomain_leftVersion hG (hUG hx)
  have hr_mem := mem_regularDomain_rightVersion hG (hUG hx)
  have hrl : rightVersion G x ≤ leftVersion G x := by
    rw [← coe_realRestrict_of_mem_regularDomain hr_mem,
      ← coe_realRestrict_of_mem_regularDomain hl_mem, EReal.coe_le_coe_iff]
    exact hzero
  have hlG := le_antisymm (leftVersion_le hG x) ((le_rightVersion hG x).trans hrl)
  have hGr := le_antisymm (le_rightVersion hG x) (hrl.trans (leftVersion_le hG x))
  refine ⟨hlG, hGr, ?_⟩
  rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain hr_mem,
    coe_realRestrict_of_mem_regularDomain (hUG hx), hGr]

private lemma realRestrict_rightVersion_eq_of_continuousOn {G : ℝ → EReal} (hG : Monotone G)
    {U : TopologicalSpace.Opens ℝ} (hUG : U ≤ regularDomain G)
    (hcont : ContinuousOn (realRestrict G) (U : Set ℝ)) {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
    leftVersion G x = G x ∧ G x = rightVersion G x ∧
      realRestrict (rightVersion G) x = realRestrict G x := by
  have hca := hcont.continuousAt (U.isOpen.mem_nhds hx)
  have hlt := tendsto_nhds_unique (tendsto_nhdsLT_realRestrict hG (hUG hx)) hca.continuousWithinAt
  have hgt := tendsto_nhds_unique (tendsto_nhdsGT_realRestrict hG (hUG hx)) hca.continuousWithinAt
  refine ⟨?_, ?_, hgt⟩
  · rw [← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_leftVersion hG (hUG hx)),
      ← coe_realRestrict_of_mem_regularDomain (hUG hx), hlt]
  · rw [← coe_realRestrict_of_mem_regularDomain (hUG hx),
      ← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hG (hUG hx)), hgt]

private lemma deriv_nonneg_of_monotoneOn_isOpen {U : TopologicalSpace.Opens ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (U : Set ℝ)) {x : ℝ} (hx : x ∈ (U : Set ℝ)) : 0 ≤ deriv f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · rw [← derivWithin_of_mem_nhds (U.isOpen.mem_nhds hx)]; exact hf.derivWithin_nonneg
  · rw [deriv_zero_of_not_differentiableAt hd]

private lemma lintegral_comap_val_eq {U : TopologicalSpace.Opens ℝ} (f : ℝ → ℝ≥0∞)
    (S : Set ↥U) :
    ∫⁻ x in S, f x.1 ∂(lebesgueOn U) = ∫⁻ t in (((↑) : ↥U → ℝ) '' S), f t ∂volume := by
  rw [lebesgueOn_def]; exact setLIntegral_subtype U.isOpen.measurableSet S f

private lemma image_inclusion_Ioc {U V : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (hUV : U ≤ V) (a b : ↥U) :
    Set.inclusion (show (U : Set ℝ) ⊆ (V : Set ℝ) from hUV) '' Set.Ioc a b =
      Set.Ioc ⟨a.1, hUV a.2⟩ ⟨b.1, hUV b.2⟩ := by
  ext x; simp only [Set.mem_image, Set.mem_Ioc, Subtype.exists]
  exact ⟨fun ⟨_, _, hyI, hyx⟩ ↦ hyx ▸ hyI,
    fun hx ↦ ⟨x.1, hU.ordConnected.out a.2 b.2 ⟨hx.1.le, hx.2⟩, hx, rfl⟩⟩

private lemma range_inclusion_opens {U V : TopologicalSpace.Opens ℝ} (hUV : U ≤ V) :
    Set.range (Set.inclusion (show (U : Set ℝ) ⊆ (V : Set ℝ) from hUV)) =
      ((↑) : ↥V → ℝ) ⁻¹' (U : Set ℝ) := by
  ext x; simp only [Set.mem_range, Set.mem_preimage, Subtype.exists]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x.1, hx, rfl⟩⟩

private lemma comap_inclusion_isLocallyFinite {U V : TopologicalSpace.Opens ℝ}
    (hUV : U ≤ V) (μ : Measure ↥V) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure
      (μ.comap (Set.inclusion (show (U : Set ℝ) ⊆ (V : Set ℝ) from hUV))) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨t, ht, hμt⟩ := μ.finiteAt_nhds ⟨x.1, hUV x.2⟩
  let ι := Set.inclusion (show (U : Set ℝ) ⊆ (V : Set ℝ) from hUV)
  have hι := U.isOpen.measurableSet.measurableEmbedding_inclusion hUV
  refine ⟨ι ⁻¹' t, (continuous_inclusion hUV).continuousAt ht, ?_⟩
  rw [hι.comap_apply]; exact (measure_mono (Set.image_preimage_subset ι t)).trans_lt hμt

private lemma hasDerivAt_of_monotoneOn_squeeze {f g : ℝ → ℝ} {U : TopologicalSpace.Opens ℝ}
    {x₀ d : ℝ} (hx₀ : x₀ ∈ (U : Set ℝ)) (hU_conv : Convex ℝ (U : Set ℝ))
    (hle : ∀ x ∈ (U : Set ℝ), f x ≤ g x)
    (hbtwn : ∀ t x, t ∈ (U : Set ℝ) → x ∈ (U : Set ℝ) → t < x → g t ≤ f x)
    (hgd : HasDerivAt g d x₀) : HasDerivAt f d x₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x₀ hx₀
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hmem : ∀ y, |y - x₀| < r → y ∈ (U : Set ℝ) := fun y hy ↦
    hball (by simpa [Metric.mem_ball, Real.dist_eq] using hy)
  have hfg : f x₀ = g x₀ := by
    refine le_antisymm (hle x₀ hx₀) (le_of_tendsto (hgd.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio x₀))) ?_)
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x₀ (half_pos hr)), self_mem_nhdsWithin] with t ht _
    refine hbtwn t x₀ (hball ?_) hx₀ ht.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hgd_s := (hasDerivAt_iff_tendsto_slope.mp hgd).congr fun _ ↦ by rw [slope_def_field]
  have hL_g := hgd_s.mono_left (nhdsLT_le_nhdsNE x₀)
  have hR_g := hgd_s.mono_left (nhdsGT_le_nhdsNE x₀)
  have h_shift : ∀ {l : Filter ℝ}, l ≤ 𝓝 x₀ →
      Tendsto (fun y ↦ y + (-1 : ℝ) * (y - x₀) ^ 2) l (𝓝 x₀) := fun hl ↦ by
    have : Tendsto (fun y ↦ y + (-1 : ℝ) * (y - x₀) ^ 2) (𝓝 x₀)
        (𝓝 (x₀ + (-1 : ℝ) * (x₀ - x₀) ^ 2)) :=
      tendsto_id.add (((tendsto_id.sub_const x₀).pow 2).const_mul (-1))
    simpa using this.mono_left hl
  have hL : Tendsto (fun y ↦ (f y - f x₀) / (y - x₀)) (𝓝[<] x₀) (𝓝 d) := by
    have hL_sh := tendsto_apply_add_mul_sq_div_sub (nhdsLT_le_nhdsNE x₀) hL_g
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h_shift nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x₀ hδ)] with y hy
            rw [mem_Iio]; nlinarith [hy.2, sq_nonneg (y - x₀)]))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_g hL_sh ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x₀ hδ)] with y hy
      have hyU := hmem y (abs_lt.mpr ⟨by linarith [hy.1, min_le_left (r / 2) (1 / 2)],
        by linarith [hy.2, min_le_left (r / 2) (1 / 2)]⟩)
      exact div_le_div_of_nonpos_of_le (sub_neg.mpr hy.2).le (by linarith [hle y hyU, hfg])
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x₀ hδ)] with y hy
      have hδ1 : δ ≤ 1 / 2 := min_le_right _ _; have hδ2 : δ ≤ r / 2 := min_le_left _ _
      have hyU := hmem y (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hsq : (y - x₀) ^ 2 ≤ x₀ - y := by nlinarith [hy.1, sub_pos.mpr hy.2]
      have htU := hmem (y + (-1 : ℝ) * (y - x₀) ^ 2) (abs_lt.mpr
        ⟨by linarith [hy.1, sq_nonneg (y - x₀)], by linarith [hy.2, sq_nonneg (y - x₀)]⟩)
      have hty : y + (-1 : ℝ) * (y - x₀) ^ 2 < y := by
        have := sq_pos_of_pos (sub_pos.mpr hy.2); nlinarith
      exact div_le_div_of_nonpos_of_le (sub_neg.mpr hy.2).le
        (by linarith [hbtwn _ y htU hyU hty, hfg])
  have hR : Tendsto (fun y ↦ (f y - f x₀) / (y - x₀)) (𝓝[>] x₀) (𝓝 d) := by
    have hR_sh := tendsto_apply_add_mul_sq_div_sub (nhdsGT_le_nhdsNE x₀) hR_g
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h_shift nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ hδ)] with y hy
            rw [mem_Ioi]; nlinarith [hy.1, hy.2, min_le_right (r / 2) (1 / 2)]))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hR_sh hR_g ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ hδ)] with y hy
      have hyU := hmem y (abs_lt.mpr ⟨by linarith [hy.1, min_le_left (r / 2) (1 / 2)],
        by linarith [hy.2, min_le_left (r / 2) (1 / 2)]⟩)
      have hpos : 0 < y - x₀ := sub_pos.mpr hy.1
      have hgt : x₀ < y + (-1 : ℝ) * (y - x₀) ^ 2 := by
        nlinarith [hy.1, hy.2, min_le_right (r / 2) (1 / 2)]
      have hlt : y + (-1 : ℝ) * (y - x₀) ^ 2 < y := by have := sq_pos_of_pos hpos; linarith
      have htU := hU_conv.ordConnected.out hx₀ hyU ⟨hgt.le, hlt.le⟩
      exact div_le_div_of_nonneg_right (by linarith [hbtwn _ y htU hyU hlt, hfg]) hpos.le
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ hδ)] with y hy
      have hyU := hmem y (abs_lt.mpr ⟨by linarith [hy.1, min_le_left (r / 2) (1 / 2)],
        by linarith [hy.2, min_le_left (r / 2) (1 / 2)]⟩)
      exact div_le_div_of_nonneg_right (by linarith [hle y hyU, hfg]) (sub_pos.mpr hy.1).le
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  exact ⟨hL, hR⟩

end Helpers

/-! ### Absolute continuity and Lebesgue decomposition for monotone functions -/

section MonotoneAC

private lemma assocMeasure_restrict_eq_withDensity_of_lintegral_eq
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hU : Convex ℝ (U : Set ℝ)) (hUG : U ≤ regularDomain G) {g : ℝ → ℝ≥0∞}
    (hrep : ∀ ⦃x y : ℝ⦄, x ∈ (U : Set ℝ) → y ∈ (U : Set ℝ) → x ≤ y →
      ENNReal.ofReal (realRestrict G y - realRestrict G x) = ∫⁻ t in Set.Ioc x y, g t) :
    (∀ x ∈ (U : Set ℝ), realRestrict (rightVersion G) x = realRestrict G x) ∧
      (assocMeasure G).restrict (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ)) =
        ((lebesgueOn (regularDomain G)).restrict
          (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ))).withDensity (fun x ↦ g x.1) := by
  have hrc : ∀ x ∈ (U : Set ℝ), realRestrict (rightVersion G) x = realRestrict G x := by
    intro x hx
    obtain ⟨_, b, _, hxb, _, hb⟩ := exists_lt_gt_mem_of_isOpen U.isOpen hx
    let ν : Measure ℝ := (volume.restrict (Set.Ioc x b)).withDensity g
    have hfin : ν (Set.Ioc x b) ≠ ∞ := by
      rw [withDensity_apply' g (Set.Ioc x b), Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_self, ← hrep hx hb hxb.le]
      exact ENNReal.ofReal_ne_top
    have hinter : ⋂ r > x, Set.Ioc x r = ∅ := by
      ext y; simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hy : x < y
      · obtain ⟨r, hxr, hry⟩ := exists_between hy; exact ⟨r, hxr, fun h ↦ h.2.not_gt hry⟩
      · exact ⟨x + 1, lt_add_one x, fun h ↦ hy h.1⟩
    have htend_ν : Tendsto (fun r ↦ ν (Set.Ioc x r)) (𝓝[>] x) (𝓝 0) := by
      have ht := tendsto_measure_biInter_gt (μ := ν) (a := x) (s := Set.Ioc x)
        (fun _ _ ↦ measurableSet_Ioc.nullMeasurableSet)
        (fun _ _ _ hij ↦ Set.Ioc_subset_Ioc_right hij) ⟨b, hxb, hfin⟩
      rwa [hinter, measure_empty] at ht
    have htend_ofReal : Tendsto (fun y ↦ ENNReal.ofReal (realRestrict G y - realRestrict G x))
        (𝓝[>] x) (𝓝 0) := by
      refine htend_ν.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hxb] with y hy
      have hyU := hU.ordConnected.out hx hb ⟨hy.1.le, hy.2.le⟩
      rw [withDensity_apply' g (Set.Ioc x y), Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hy.2.le), hrep hx hyU hy.1.le]
    have htend_real : Tendsto (fun y ↦ realRestrict G y - realRestrict G x) (𝓝[>] x) (𝓝 0) := by
      refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_ofReal).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hxb] with y hy
      have hyU := hU.ordConnected.out hx hb ⟨hy.1.le, hy.2.le⟩
      exact ENNReal.toReal_ofReal (sub_nonneg.mpr
        (monotoneOn_realRestrict hG (hUG hx) (hUG hyU) hy.1.le))
    exact tendsto_nhds_unique (tendsto_nhdsGT_realRestrict hG (hUG hx))
      (by simpa using htend_real.add (tendsto_const_nhds (x := realRestrict G x)))
  refine ⟨hrc, ?_⟩
  let S : Set ↥(regularDomain G) := ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ)
  have hS : MeasurableSet S := (U.isOpen.preimage continuous_subtype_val).measurableSet
  let ι := Set.inclusion (show (U : Set ℝ) ⊆ (regularDomain G : Set ℝ) from hUG)
  have hι := U.isOpen.measurableSet.measurableEmbedding_inclusion hUG
  let μ₁ := (assocMeasure G).restrict S
  let μ₂ := ((lebesgueOn (regularDomain G)).restrict S).withDensity (fun x ↦ g x.1)
  have hcomap_eq : μ₁.comap ι = μ₂.comap ι := by
    have := comap_inclusion_isLocallyFinite hUG μ₁
    refine ext_of_Ioc_opens hU (μ₁.comap ι) (μ₂.comap ι) fun a b hab ↦ ?_
    let a' : ↥(regularDomain G) := ι a; let b' : ↥(regularDomain G) := ι b
    have hIoc_sub : Set.Ioc a' b' ⊆ S := fun y hy ↦
      hU.ordConnected.out a.2 b.2 ⟨hy.1.le, hy.2⟩
    rw [hι.comap_apply, hι.comap_apply, image_inclusion_Ioc hU hUG a b]
    change μ₁ (Set.Ioc a' b') = μ₂ (Set.Ioc a' b')
    dsimp [μ₁, μ₂]
    rw [Measure.restrict_apply' hS, Set.inter_eq_left.mpr hIoc_sub, assocMeasure_Ioc hG,
      hrc a.1 a.2, hrc b.1 b.2, withDensity_apply' (fun x ↦ g x.1) (Set.Ioc a' b'),
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hIoc_sub,
      lintegral_comap_val_eq g (Set.Ioc a' b'),
      image_coe_Ioc (convex_regularDomain hG) a' b']
    exact hrep a.2 b.2 hab.le
  have h1 : (μ₁.comap ι).map ι = μ₁ := by
    rw [hι.map_comap, range_inclusion_opens hUG, Measure.restrict_restrict hS, Set.inter_self]
  have h2 : (μ₂.comap ι).map ι = μ₂ := by
    rw [hι.map_comap, range_inclusion_opens hUG]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]; change μ₂ Sᶜ = 0; rw [withDensity_apply _ hS.compl]
    exact setLIntegral_measure_zero Sᶜ _ (by rw [Measure.restrict_apply hS.compl,
      Set.compl_inter_self, measure_empty])
  change μ₁ = μ₂; rw [← h1, ← h2, hcomap_eq]

/-- If `g : ℝ → ℝ≥0∞` is `AEMeasurable` on `U` and represents increments of `realRestrict G` as
Lebesgue integrals `∫⁻ t in Set.Ioc x y, g t`, then `realRestrict G` is locally absolutely
continuous on `U`. -/
theorem locallyAbsolutelyContinuousOn_realRestrict_of_lintegral_eq
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hUG : U ≤ regularDomain G) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (U : Set ℝ)))
    (hrep : ∀ ⦃x y : ℝ⦄, x ∈ (U : Set ℝ) → y ∈ (U : Set ℝ) → x ≤ y →
      ENNReal.ofReal (realRestrict G y - realRestrict G x) = ∫⁻ t in Set.Ioc x y, g t) :
    LocallyAbsolutelyContinuousOn (realRestrict G) (U : Set ℝ) := by
  rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
  have ha := hsub (left_mem_Icc.mpr hab); have hb := hsub (right_mem_Icc.mpr hab)
  let f₀ : ℝ → ℝ := fun t ↦ (g t).toReal
  have hg_ab := hg.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans hsub) le_rfl)
  have hint_on : IntegrableOn f₀ (Set.Ioc a b) volume := integrable_toReal_of_lintegral_ne_top hg_ab
    (by rw [← hrep ha hb hab]; exact ENNReal.ofReal_ne_top)
  have hint : IntervalIntegrable f₀ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_on
  have hAC_int :=
    (LipschitzWith.const (realRestrict G a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine hAC_int.congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht; have htU := hsub ht
  have hIoc_at : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
  have hae_lt : ∀ᵐ s ∂(volume.restrict (Set.Ioc a t)), g s < ∞ :=
    ae_lt_top' (hg_ab.mono_measure (Measure.restrict_mono hIoc_at le_rfl))
      (by rw [← hrep ha htU ht.1]; exact ENNReal.ofReal_ne_top)
  have heq : ENNReal.ofReal (realRestrict G t - realRestrict G a) =
      ENNReal.ofReal (∫ s in a..t, f₀ s) := by
    rw [hrep ha htU ht.1, intervalIntegral.integral_of_le ht.1,
      ofReal_integral_eq_lintegral_ofReal (hint_on.mono_set hIoc_at)
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hae_lt.mono fun s hs ↦ (ENNReal.ofReal_toReal hs.ne).symm)
  have hdiff := (ENNReal.ofReal_eq_ofReal_iff
    (sub_nonneg.mpr (monotoneOn_realRestrict hG (hUG ha) (hUG htU) ht.1))
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ ENNReal.toReal_nonneg)).mp heq
  dsimp; linarith

private lemma lintegral_deriv_eq_ofReal_sub_of_locallyAbsolutelyContinuousOn
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hU : Convex ℝ (U : Set ℝ)) (hUG : U ≤ regularDomain G)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict G) (U : Set ℝ))
    {x y : ℝ} (hx : x ∈ (U : Set ℝ)) (hy : y ∈ (U : Set ℝ)) (hxy : x ≤ y) :
    ENNReal.ofReal (realRestrict G y - realRestrict G x) =
      ∫⁻ t in Set.Ioc x y,
        (U : Set ℝ).indicator (fun t ↦ ENNReal.ofReal (deriv (realRestrict G) t)) t := by
  have hIcc : Set.Icc x y ⊆ (U : Set ℝ) := hU.ordConnected.out hx hy
  have hACxy := (locallyAbsolutelyContinuousOn_iff.mp hAC) hxy hIcc
  rw [← hACxy.integral_deriv_eq_sub, intervalIntegral.integral_of_le hxy,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp hACxy.intervalIntegrable_deriv)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        deriv_nonneg_of_monotoneOn_isOpen (fun a ha b hb hab ↦
          monotoneOn_realRestrict hG (hUG ha) (hUG hb) hab)
          (hIcc (Set.Ioc_subset_Icc_self ht)))]
  exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
    (Set.indicator_of_mem (hIcc (Set.Ioc_subset_Icc_self ht))
      (fun t ↦ ENNReal.ofReal (deriv (realRestrict G) t))).symm

private lemma lintegral_rnDeriv_extend_eq_ofReal_sub {G : ℝ → EReal} (hG : Monotone G)
    (μ : Measure ↥(regularDomain G)) {x y : ↥(regularDomain G)}
    (hμ_le : μ ≤ assocMeasure G) :
    ∫⁻ t in Set.Ioc x.1 y.1,
        Function.extend ((↑) : ↥(regularDomain G) → ℝ)
          (μ.rnDeriv (lebesgueOn (regularDomain G))) 0 t ∂volume ≤
      ENNReal.ofReal (realRestrict (rightVersion G) y.1 - realRestrict (rightVersion G) x.1) := by
  let lG := lebesgueOn (regularDomain G)
  let g := Function.extend ((↑) : ↥(regularDomain G) → ℝ) (μ.rnDeriv lG) 0
  rw [← image_coe_Ioc (convex_regularDomain hG) x y, ← lintegral_comap_val_eq]
  calc ∫⁻ z in Set.Ioc x y, g z.1 ∂lG
      = ∫⁻ z in Set.Ioc x y, μ.rnDeriv lG z ∂lG :=
        setLIntegral_congr_fun measurableSet_Ioc fun z _ ↦
          Subtype.val_injective.extend_apply _ _ z
    _ ≤ μ (Set.Ioc x y) := Measure.setLIntegral_rnDeriv_le _
    _ ≤ assocMeasure G (Set.Ioc x y) := hμ_le _
    _ = ENNReal.ofReal (realRestrict (rightVersion G) y.1 - realRestrict (rightVersion G) x.1) :=
        assocMeasure_Ioc hG x y

private lemma extend_toReal_rnDeriv_eq {U : TopologicalSpace.Opens ℝ} (μ ν : Measure ↥U) :
    Function.extend ((↑) : ↥U → ℝ) (fun w ↦ (μ.rnDeriv ν w).toReal) 0 =
      fun t ↦ (Function.extend ((↑) : ↥U → ℝ) (μ.rnDeriv ν) 0 t).toReal := by
  classical
  ext t; by_cases ht : t ∈ (U : Set ℝ)
  · rw [Subtype.val_injective.extend_apply (fun w : ↥U ↦ (μ.rnDeriv ν w).toReal) 0 ⟨t, ht⟩,
      Subtype.val_injective.extend_apply (μ.rnDeriv ν) 0 ⟨t, ht⟩]
  · have hn : t ∉ Set.range ((↑) : ↥U → ℝ) := by simpa
    rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]; simp

/-- Equivalence between local absolute continuity of `realRestrict G` on an open convex
subset `U ≤ regularDomain G` and absolute continuity of `(assocMeasure G)` restricted to `U`
with respect to `lebesgueOn (regularDomain G)`. -/
theorem locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hU : Convex ℝ (U : Set ℝ)) (hUG : U ≤ regularDomain G) :
    LocallyAbsolutelyContinuousOn (realRestrict G) (U : Set ℝ) ↔
      (assocMeasure G).restrict (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ)) ≪
        lebesgueOn (regularDomain G) := by
  classical
  let S : Set ↥(regularDomain G) := ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ)
  have hS : MeasurableSet S := (U.isOpen.preimage continuous_subtype_val).measurableSet
  constructor
  · intro hAC
    have hmeq := (assocMeasure_restrict_eq_withDensity_of_lintegral_eq hG hU hUG (fun _ _ hx hy ↦
      lintegral_deriv_eq_ofReal_sub_of_locallyAbsolutelyContinuousOn hG hU hUG hAC hx hy)).2
    rw [hmeq]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  · intro hAC_meas
    have hnoatom : ∀ x (hx : x ∈ (U : Set ℝ)), assocMeasure G {⟨x, hUG hx⟩} = 0 := fun x hx ↦ by
      have h0 := hAC_meas (measure_singleton (⟨x, hUG hx⟩ : ↥(regularDomain G)))
      rwa [Measure.restrict_apply (measurableSet_singleton _),
        Set.singleton_inter_of_mem (show (⟨x, hUG hx⟩ : ↥(regularDomain G)) ∈ S from hx)] at h0
    have hrc : ∀ {x : ℝ} (_hx : x ∈ (U : Set ℝ)),
        realRestrict (rightVersion G) x = realRestrict G x := fun hx ↦
      (realRestrict_eq_versions_of_singleton_eq_zero hG hUG hnoatom hx).2.2
    let lG := lebesgueOn (regularDomain G)
    let g := Function.extend ((↑) : ↥(regularDomain G) → ℝ) ((assocMeasure G).rnDeriv lG) 0
    have hg_meas : Measurable g :=
      (MeasurableEmbedding.subtype_coe (regularDomain G).isOpen.measurableSet).measurable_extend
        (Measure.measurable_rnDeriv (assocMeasure G) lG) measurable_const
    have hμS := (Measure.withDensity_rnDeriv_eq ((assocMeasure G).restrict S) lG hAC_meas).symm
    have hrn_eq := Measure.rnDeriv_restrict (assocMeasure G) lG hS
    have hrep : ∀ ⦃x y : ℝ⦄, x ∈ (U : Set ℝ) → y ∈ (U : Set ℝ) → x ≤ y →
        ENNReal.ofReal (realRestrict G y - realRestrict G x) = ∫⁻ t in Set.Ioc x y, g t := by
      intro x y hx hy _
      let x' : ↥(regularDomain G) := ⟨x, hUG hx⟩
      let y' : ↥(regularDomain G) := ⟨y, hUG hy⟩
      have hIoc_sub : Set.Ioc x' y' ⊆ S := fun z hz ↦ hU.ordConnected.out hx hy ⟨hz.1.le, hz.2⟩
      have hg_congr : ∫⁻ z in Set.Ioc x' y', (assocMeasure G).rnDeriv lG z ∂lG =
          ∫⁻ z in Set.Ioc x' y', g z.1 ∂lG :=
        setLIntegral_congr_fun measurableSet_Ioc fun z _ ↦
          (Subtype.val_injective.extend_apply _ _ z).symm
      rw [← hrc hx, ← hrc hy, ← assocMeasure_Ioc hG x' y',
        ← Set.inter_eq_left.mpr hIoc_sub, ← Measure.restrict_apply' hS, hμS,
        withDensity_apply _ measurableSet_Ioc, lintegral_congr_ae (ae_restrict_of_ae hrn_eq),
        setLIntegral_congr_fun measurableSet_Ioc (fun z hz ↦ Set.indicator_of_mem (hIoc_sub hz) _),
        hg_congr, lintegral_comap_val_eq g (Set.Ioc x' y'),
        image_coe_Ioc (convex_regularDomain hG) x' y']
    exact locallyAbsolutelyContinuousOn_realRestrict_of_lintegral_eq hG hUG
      hg_meas.aemeasurable hrep

/-- Global specialization of `locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac` to
`regularDomain G`. -/
theorem locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac_regularDomain
    {G : ℝ → EReal} (hG : Monotone G) :
    LocallyAbsolutelyContinuousOn (realRestrict G) (regularDomain G : Set ℝ) ↔
      assocMeasure G ≪ lebesgueOn (regularDomain G) := by
  have hpre : ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (regularDomain G : Set ℝ) = Set.univ := by
    ext x; simp
  simpa [hpre] using locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac hG
    (convex_regularDomain hG) le_rfl

/-- Equivalence between local absolute continuity of `realRestrict G` on an open convex
subset `U ≤ regularDomain G` and existence of a nonnegative measurable density `g : ℝ → ℝ≥0∞`
representing increments via `∫⁻ t in Set.Ioc x y, g t`. -/
theorem locallyAbsolutelyContinuousOn_realRestrict_iff_exists_lintegral
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hU : Convex ℝ (U : Set ℝ)) (hUG : U ≤ regularDomain G) :
    LocallyAbsolutelyContinuousOn (realRestrict G) (U : Set ℝ) ↔
      ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
        ∀ ⦃x y : ℝ⦄, x ∈ (U : Set ℝ) → y ∈ (U : Set ℝ) → x ≤ y →
          ENNReal.ofReal (realRestrict G y - realRestrict G x) = ∫⁻ t in Set.Ioc x y, g t :=
  ⟨fun hAC ↦ ⟨(U : Set ℝ).indicator (fun t ↦ ENNReal.ofReal (deriv (realRestrict G) t)),
      (measurable_deriv (realRestrict G)).ennreal_ofReal.indicator U.isOpen.measurableSet,
      fun _ _ hx hy ↦ lintegral_deriv_eq_ofReal_sub_of_locallyAbsolutelyContinuousOn
        hG hU hUG hAC hx hy⟩,
    fun ⟨_, hg, hrep⟩ ↦
      locallyAbsolutelyContinuousOn_realRestrict_of_lintegral_eq hG hUG hg.aemeasurable hrep⟩

/-- Density representation of `assocMeasure G` restricted to `U` when `realRestrict G` is locally
absolutely continuous on open convex `U ≤ regularDomain G`. -/
theorem assocMeasure_restrict_eq_withDensity_rnDeriv
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hU : Convex ℝ (U : Set ℝ)) (hUG : U ≤ regularDomain G)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict G) (U : Set ℝ)) :
    (assocMeasure G).restrict (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ)) =
      ((lebesgueOn (regularDomain G)).restrict
        (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ))).withDensity
          ((assocMeasure G).rnDeriv (lebesgueOn (regularDomain G))) := by
  let S : Set ↥(regularDomain G) := ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ)
  have hS : MeasurableSet S := (U.isOpen.preimage continuous_subtype_val).measurableSet
  rw [← withDensity_indicator hS, ← withDensity_congr_ae
    (Measure.rnDeriv_restrict (assocMeasure G) (lebesgueOn (regularDomain G)) hS)]
  exact (Measure.withDensity_rnDeriv_eq ((assocMeasure G).restrict S)
    (lebesgueOn (regularDomain G))
    ((locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac hG hU hUG).mp hAC)).symm

/-- Global density representation `assocMeasure G = (lebesgueOn I_G).withDensity (dμ_G/dλ_G)`
when `realRestrict G` is locally absolutely continuous on `regularDomain G`. -/
theorem assocMeasure_eq_withDensity_rnDeriv {G : ℝ → EReal} (hG : Monotone G)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict G) (regularDomain G : Set ℝ)) :
    assocMeasure G =
      (lebesgueOn (regularDomain G)).withDensity
        ((assocMeasure G).rnDeriv (lebesgueOn (regularDomain G))) :=
  (Measure.withDensity_rnDeriv_eq (assocMeasure G) (lebesgueOn (regularDomain G))
    ((locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac_regularDomain hG).mp
      hAC)).symm

/-- Interval integrability of the real-valued Radon–Nikodym derivative of `assocMeasure G` on
`x..y` inside `regularDomain G`. -/
theorem intervalIntegrable_toReal_rnDeriv
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hUG : U ≤ regularDomain G) {x y : ℝ} (hx : x ∈ (U : Set ℝ)) (hy : y ∈ (U : Set ℝ)) :
    IntervalIntegrable (Function.extend ((↑) : ↥(regularDomain G) → ℝ)
      (fun w ↦ ((assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) w).toReal) 0)
      volume x y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  let lG := lebesgueOn (regularDomain G)
  let g := Function.extend ((↑) : ↥(regularDomain G) → ℝ) ((assocMeasure G).rnDeriv lG) 0
  have hg_meas : Measurable g :=
    (MeasurableEmbedding.subtype_coe (regularDomain G).isOpen.measurableSet).measurable_extend
      (Measure.measurable_rnDeriv (assocMeasure G) lG) measurable_const
  have hlint_lt : ∫⁻ t in Set.Ioc x y, g t ∂volume ≠ ∞ :=
    ((lintegral_rnDeriv_extend_eq_ofReal_sub hG (assocMeasure G) (x := ⟨x, hUG hx⟩)
      (y := ⟨y, hUG hy⟩) le_rfl).trans_lt ENNReal.ofReal_lt_top).ne
  rw [extend_toReal_rnDeriv_eq]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
    (integrable_toReal_of_lintegral_ne_top hg_meas.aemeasurable.restrict hlint_lt)

/-- Bochner integral representation of increments of `realRestrict G` in terms of the
Radon–Nikodym derivative of `assocMeasure G` on open convex `U ≤ regularDomain G`. -/
theorem sub_eq_intervalIntegral_toReal_rnDeriv_of_locallyAbsolutelyContinuousOn
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hU : Convex ℝ (U : Set ℝ)) (hUG : U ≤ regularDomain G)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict G) (U : Set ℝ))
    {x y : ℝ} (hx : x ∈ (U : Set ℝ)) (hy : y ∈ (U : Set ℝ)) :
    realRestrict G y - realRestrict G x =
      ∫ t in x..y, Function.extend ((↑) : ↥(regularDomain G) → ℝ)
        (fun w ↦ ((assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) w).toReal) 0 t := by
  wlog hxy : x ≤ y generalizing x y
  · have h := this hy hx (le_of_not_ge hxy); rw [intervalIntegral.integral_symm]; linarith
  let lG := lebesgueOn (regularDomain G)
  let S : Set ↥(regularDomain G) := ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (U : Set ℝ)
  have hS : MeasurableSet S := (U.isOpen.preimage continuous_subtype_val).measurableSet
  have hrc : ∀ {z : ℝ}, z ∈ (U : Set ℝ) → realRestrict (rightVersion G) z = realRestrict G z :=
    fun hz ↦
      (realRestrict_rightVersion_eq_of_continuousOn hG hUG (hAC.continuousOn U.isOpen) hz).2.2
  let x' : ↥(regularDomain G) := ⟨x, hUG hx⟩; let y' : ↥(regularDomain G) := ⟨y, hUG hy⟩
  have hIoc_sub : Set.Ioc x' y' ⊆ S := fun z hz ↦ hU.ordConnected.out hx hy ⟨hz.1.le, hz.2⟩
  let g := Function.extend ((↑) : ↥(regularDomain G) → ℝ) ((assocMeasure G).rnDeriv lG) 0
  have hg_meas : Measurable g :=
    (MeasurableEmbedding.subtype_coe (regularDomain G).isOpen.measurableSet).measurable_extend
      (Measure.measurable_rnDeriv (assocMeasure G) lG) measurable_const
  have hlint_eq : ENNReal.ofReal (realRestrict G y - realRestrict G x) =
      ∫⁻ t in Set.Ioc x y, g t := by
    rw [← hrc hx, ← hrc hy, ← assocMeasure_Ioc hG x' y',
      ← Set.inter_eq_left.mpr hIoc_sub, ← Measure.restrict_apply' hS,
      assocMeasure_restrict_eq_withDensity_rnDeriv hG hU hUG hAC,
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hIoc_sub, ← image_coe_Ioc (convex_regularDomain hG) x' y',
      ← lintegral_comap_val_eq]
    exact setLIntegral_congr_fun measurableSet_Ioc fun z _ ↦
      (Subtype.val_injective.extend_apply _ _ z).symm
  have hint : IntegrableOn (fun t ↦ (g t).toReal) (Set.Ioc x y) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp (extend_toReal_rnDeriv_eq
      (assocMeasure G) lG ▸ intervalIntegrable_toReal_rnDeriv hG hUG hx hy)
  have hae_lt : ∀ᵐ t ∂(volume.restrict (Set.Ioc x y)), g t < ∞ :=
    ae_lt_top' hg_meas.aemeasurable.restrict (by rw [← hlint_eq]; exact ENNReal.ofReal_ne_top)
  have hofReal : ENNReal.ofReal (realRestrict G y - realRestrict G x) =
      ENNReal.ofReal (∫ t in x..y, (g t).toReal) := by
    rw [hlint_eq, intervalIntegral.integral_of_le hxy,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hae_lt.mono fun t ht ↦ (ENNReal.ofReal_toReal ht.ne).symm)
  rw [extend_toReal_rnDeriv_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (sub_nonneg.mpr (monotoneOn_realRestrict hG (hUG hx) (hUG hy) hxy))
    (intervalIntegral.integral_nonneg hxy fun _ _ ↦ ENNReal.toReal_nonneg)).mp hofReal

/-- Decomposition of the distribution function `distFun (assocMeasure G) z` into its absolutely
continuous and singular parts with respect to `lebesgueOn (regularDomain G)`. -/
theorem distFun_assocMeasure_eq_add_singularPart {G : ℝ → EReal} (hG : Monotone G)
    (z x : ↥(regularDomain G)) :
    realRestrict (rightVersion G) x.1 =
      distFun ((lebesgueOn (regularDomain G)).withDensity
        ((assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)))) z x.1 +
      distFun ((assocMeasure G).singularPart (lebesgueOn (regularDomain G))) z x.1 +
      realRestrict (rightVersion G) z.1 := by
  let μG := assocMeasure G; let lG := lebesgueOn (regularDomain G)
  let μac := lG.withDensity (μG.rnDeriv lG); let μs := μG.singularPart lG
  have hIoc_add : ∀ a b : ↥(regularDomain G),
      μG.real (Set.Ioc a b) = μac.real (Set.Ioc a b) + μs.real (Set.Ioc a b) := fun a b ↦ by
    rw [measureReal_def, measureReal_def, measureReal_def, μG.haveLebesgueDecomposition_add lG,
      add_apply, ENNReal.toReal_add (measure_Ioc_ne_top_opens (convex_regularDomain hG) μs a b)
        (measure_Ioc_ne_top_opens (convex_regularDomain hG) μac a b), add_comm]
  have hdist : distFun μG z x.1 = distFun μac z x.1 + distFun μs z x.1 := by
    rcases lt_or_ge z x with hzx | hxz
    · rw [distFun_of_gt μG hzx, distFun_of_gt μac hzx, distFun_of_gt μs hzx, hIoc_add]
    · rw [distFun_of_le μG hxz, distFun_of_le μac hxz, distFun_of_le μs hxz, hIoc_add]; ring
  have hda := distFun_assocMeasure hG z x
  linarith

/-- Extended-real Lebesgue decomposition of `rightVersion G` on `regularDomain G` via
`distFunEReal` into its absolutely continuous and singular components. -/
theorem rightVersion_eq_distFunEReal_add_singularPart {G : ℝ → EReal} (hG : Monotone G)
    (z : ↥(regularDomain G)) {x : ℝ} (hx : x ∈ (regularDomain G : Set ℝ)) :
    rightVersion G x =
      distFunEReal ((lebesgueOn (regularDomain G)).withDensity
        ((assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)))) z x +
      distFunEReal ((assocMeasure G).singularPart (lebesgueOn (regularDomain G))) z x +
      (realRestrict (rightVersion G) z.1 : EReal) := by
  rw [← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hG hx),
    distFunEReal_def, distFunEReal_def, realExtend_of_mem _ _ hx, realExtend_of_mem _ _ hx]
  norm_cast; exact distFun_assocMeasure_eq_add_singularPart hG z ⟨x, hx⟩

/-- The absolutely continuous component `realRestrict (distFunEReal μ_ac z)` of a monotone
function `G` is locally absolutely continuous on `regularDomain G`. -/
theorem locallyAbsolutelyContinuousOn_distFunEReal_withDensity_rnDeriv
    {G : ℝ → EReal} (hG : Monotone G) (z : ↥(regularDomain G)) :
    LocallyAbsolutelyContinuousOn
      (realRestrict (distFunEReal ((lebesgueOn (regularDomain G)).withDensity
        ((assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)))) z))
      (regularDomain G : Set ℝ) := by
  let lG := lebesgueOn (regularDomain G)
  let μac := lG.withDensity ((assocMeasure G).rnDeriv lG)
  let Fac := distFunEReal μac z
  have hFac : Monotone Fac := monotone_distFunEReal (convex_regularDomain hG) μac z
  have hdom : regularDomain Fac = regularDomain G := regularDomain_distFunEReal μac z
  have hFac_ac : LocallyAbsolutelyContinuousOn (realRestrict Fac) (regularDomain Fac : Set ℝ) := by
    rw [locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac_regularDomain hFac]
    have helper : ∀ {U V : TopologicalSpace.Opens ℝ} (h : U = V)
        {μ₁ : Measure ↥U} {μ₂ : Measure ↥V},
        (h ▸ μ₁) = μ₂ → μ₂ ≪ lebesgueOn V → μ₁ ≪ lebesgueOn U := by
      intro U V h μ₁ μ₂ hμ h2; subst h; subst hμ; exact h2
    exact helper hdom (assocMeasure_distFunEReal (convex_regularDomain hG) μac z)
      (withDensity_absolutelyContinuous lG _)
  rwa [hdom] at hFac_ac

/-- The associated measure of the singular component `distFunEReal μ_s z` is mutually singular
with respect to `lebesgueOn (regularDomain G)`. -/
theorem mutuallySingular_assocMeasure_distFunEReal_singularPart
    {G : ℝ → EReal} (hG : Monotone G) (z : ↥(regularDomain G)) :
    ((regularDomain_distFunEReal
        ((assocMeasure G).singularPart (lebesgueOn (regularDomain G))) z) ▸
      assocMeasure (distFunEReal
        ((assocMeasure G).singularPart (lebesgueOn (regularDomain G))) z)) ⟂ₘ
      lebesgueOn (regularDomain G) := by
  rw [assocMeasure_distFunEReal (convex_regularDomain hG)]
  exact Measure.mutuallySingular_singularPart _ _

/-- Any locally finite measure on `U` singular with respect to `lebesgueOn U` has distribution
function with derivative `0` Lebesgue-almost everywhere on `U`. -/
theorem ae_hasDerivAt_zero_distFun_of_mutuallySingular
    {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (hμ : μ ⟂ₘ lebesgueOn U) (z : ↥U) :
    ∀ᵐ x ∂volume, x ∈ (U : Set ℝ) → HasDerivAt (distFun μ z) 0 x := by
  have hrat : ∀ p q : ℚ, (p : ℝ) < q → Set.Icc (p : ℝ) q ⊆ (U : Set ℝ) →
      ∀ᵐ x ∂volume, x ∈ Set.Ioo (p : ℝ) q → HasDerivAt (distFun μ z) 0 x := by
    intro p q hpq hsub
    let a : ℝ := p; let b : ℝ := q; have hab : a < b := hpq
    let f : ℝ → ℝ := distFun μ z
    have hf_mono : MonotoneOn f (Set.Icc a b) := (monotoneOn_distFun hU μ z).mono hsub
    obtain ⟨F, hF_mono, hF_eq⟩ := hf_mono.exists_monotone_extension
      ⟨f a, by rintro _ ⟨x, hx, rfl⟩; exact hf_mono (left_mem_Icc.mpr hab.le) hx hx.1⟩
      ⟨f b, by rintro _ ⟨x, hx, rfl⟩; exact hf_mono hx (right_mem_Icc.mpr hab.le) hx.2⟩
    let S := hF_mono.stieltjesFunction
    have hS_Ioc : ∀ ⦃c d : ℝ⦄ (hc : c ∈ Set.Ioo a b) (hd : d ∈ Set.Ioo a b), c ≤ d →
        S.measure (Set.Ioc c d) = μ (Set.Ioc ⟨c, hsub (Set.Ioo_subset_Icc_self hc)⟩
          ⟨d, hsub (Set.Ioo_subset_Icc_self hd)⟩) := fun c d hc hd hcd ↦ by
      have hFc : S c = f c := by
        have hgt := (continuousWithinAt_Ici_distFun hU μ z
          (hsub (Set.Ioo_subset_Icc_self hc))).mono Set.Ioi_subset_Ici_self
        have hev : F =ᶠ[𝓝[>] c] f := by
          filter_upwards [Ioo_mem_nhdsGT hc.2] with y hy
          exact (hF_eq ⟨hc.1.le.trans hy.1.le, hy.2.le⟩).symm
        exact rightLim_eq_of_tendsto (hgt.tendsto.congr' hev.symm)
      have hFd : S d = f d := by
        have hgt := (continuousWithinAt_Ici_distFun hU μ z
          (hsub (Set.Ioo_subset_Icc_self hd))).mono Set.Ioi_subset_Ici_self
        have hev : F =ᶠ[𝓝[>] d] f := by
          filter_upwards [Ioo_mem_nhdsGT hd.2] with y hy
          exact (hF_eq ⟨hd.1.le.trans hy.1.le, hy.2.le⟩).symm
        exact rightLim_eq_of_tendsto (hgt.tendsto.congr' hev.symm)
      rw [StieltjesFunction.measure_Ioc, hFc, hFd,
        distFun_sub_eq hU μ z (show (⟨c, _⟩ : ↥U) ≤ ⟨d, _⟩ from hcd), measureReal_def,
        ENNReal.ofReal_toReal (measure_Ioc_ne_top_opens hU μ _ _)]
    have hS_eq : S.measure.restrict (Set.Ioo a b) =
        (μ.restrict (((↑) : ↥U → ℝ) ⁻¹' Set.Ioo a b)).map ((↑) : ↥U → ℝ) := by
      let ν₁ := S.measure.restrict (Set.Ioo a b)
      let ν₂ := (μ.restrict (((↑) : ↥U → ℝ) ⁻¹' Set.Ioo a b)).map ((↑) : ↥U → ℝ)
      let W : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
      have hιW : MeasurableEmbedding ((↑) : ↥W → ℝ) :=
        MeasurableEmbedding.subtype_coe isOpen_Ioo.measurableSet
      have hfin₁ : IsLocallyFiniteMeasure (ν₁.comap ((↑) : ↥W → ℝ)) :=
        MeasureTheory.Measure.instIsLocallyFiniteMeasureComapSubtype ν₁ _
      have hcomap : ν₁.comap ((↑) : ↥W → ℝ) = ν₂.comap ((↑) : ↥W → ℝ) := by
        refine ext_of_Ioc_opens (convex_Ioo a b) _ _ fun c d hcd ↦ ?_
        rw [hιW.comap_apply, hιW.comap_apply, image_coe_Ioc (convex_Ioo a b)]
        dsimp [ν₁, ν₂]
        have hIoc_sub : Set.Ioc c.1 d.1 ⊆ Set.Ioo a b :=
          (convex_Ioo a b).ordConnected.out c.2 d.2 |> Set.Ioc_subset_Icc_self.trans
        have hpre : ((↑) : ↥U → ℝ) ⁻¹' Set.Ioc c.1 d.1 ∩ ((↑) : ↥U → ℝ) ⁻¹' Set.Ioo a b =
            Set.Ioc ⟨c.1, hsub (Set.Ioo_subset_Icc_self c.2)⟩
              ⟨d.1, hsub (Set.Ioo_subset_Icc_self d.2)⟩ :=
          Set.ext fun _ ↦ ⟨fun h ↦ h.1,
            fun h ↦ ⟨h, c.2.1.trans h.1, (Subtype.coe_le_coe.mpr h.2).trans_lt d.2.2⟩⟩
        rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hIoc_sub,
          Measure.map_apply measurable_subtype_coe measurableSet_Ioc,
          Measure.restrict_apply (measurable_subtype_coe measurableSet_Ioc), hpre]
        exact hS_Ioc c.2 d.2 hcd.le
      have hrW : Set.range ((↑) : ↥W → ℝ) = Set.Ioo a b := Subtype.range_coe
      have h1 : (ν₁.comap ((↑) : ↥W → ℝ)).map ((↑) : ↥W → ℝ) = ν₁ := by
        rw [hιW.map_comap, hrW]; dsimp [ν₁]
        rw [Measure.restrict_restrict isOpen_Ioo.measurableSet, Set.inter_self]
      have h2 : (ν₂.comap ((↑) : ↥W → ℝ)).map ((↑) : ↥W → ℝ) = ν₂ := by
        rw [hιW.map_comap, hrW]
        refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff]; change ν₂ (Set.Ioo a b)ᶜ = 0; dsimp [ν₂]
        rw [Measure.map_apply measurable_subtype_coe isOpen_Ioo.measurableSet.compl,
          Set.preimage_compl, Measure.restrict_apply
            (isOpen_Ioo.preimage continuous_subtype_val).measurableSet.compl,
          Set.compl_inter_self, measure_empty]
      change ν₁ = ν₂; rw [← h1, ← h2, hcomap]
    obtain ⟨E, hE_meas, hμE, hlE⟩ := hμ
    let E₀ : Set ℝ := ((↑) : ↥U → ℝ) '' Eᶜ
    have hE₀_meas : MeasurableSet E₀ :=
      ((MeasurableEmbedding.subtype_coe U.isOpen.measurableSet).measurableSet_image).mpr
        hE_meas.compl
    have hS_sing : S.measure.restrict (Set.Ioo a b) ⟂ₘ volume :=
      ⟨E₀ᶜ, hE₀_meas.compl, by
        rw [hS_eq, Measure.map_apply measurable_subtype_coe hE₀_meas.compl,
          show ((↑) : ↥U → ℝ) ⁻¹' E₀ᶜ = E by ext; simp [E₀], Measure.restrict_apply hE_meas]
        exact measure_mono_null Set.inter_subset_left hμE,
        by rw [compl_compl, ← lebesgueOn_apply]; exact hlE⟩
    have hrn0 : S.measure.rnDeriv volume =ᵐ[volume.restrict (Set.Ioo a b)] 0 := by
      have h1 := Measure.rnDeriv_restrict S.measure volume (s := Set.Ioo a b) measurableSet_Ioo
      have h2 : (S.measure.restrict (Set.Ioo a b)).rnDeriv volume =ᵐ[volume] 0 :=
        (Measure.rnDeriv_eq_zero _ _).mpr hS_sing
      filter_upwards [ae_restrict_of_ae (h1.symm.trans h2),
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      simpa [Set.indicator_of_mem hxI] using hx
    filter_upwards [hF_mono.ae_hasDerivAt,
      (ae_restrict_iff' isOpen_Ioo.measurableSet).mp hrn0] with x hx_d hx_0 hxI
    have hd0 : HasDerivAt F 0 x := by
      have := hx_d; rw [hx_0 hxI, Pi.zero_apply, ENNReal.toReal_zero] at this; exact this
    refine hd0.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    exact hF_eq (Set.Ioo_subset_Icc_self hy)
  have hae_rat : ∀ᵐ x ∂volume, ∀ p q : ℚ, (p : ℝ) < q → Set.Icc (p : ℝ) q ⊆ (U : Set ℝ) →
      x ∈ Set.Ioo (p : ℝ) q → HasDerivAt (distFun μ z) 0 x := by
    simp_rw [ae_all_iff]; exact fun p q hpq hsub ↦ hrat p q hpq hsub
  filter_upwards [hae_rat] with x hx hxU
  obtain ⟨p, q, hpx, hxq, hsub⟩ := exists_rat_Ioo_subset_of_mem hxU
  exact hx p q (by exact_mod_cast hpx.trans hxq) hsub ⟨hpx, hxq⟩

/-- Almost-everywhere differentiability of `realRestrict G` on `regularDomain G` with derivative
matching the real-valued Radon–Nikodym derivative of `assocMeasure G`. -/
theorem ae_hasDerivAt_toReal_rnDeriv_realRestrict {G : ℝ → EReal} (hG : Monotone G) :
    ∀ᵐ x ∂volume, x ∈ (regularDomain G : Set ℝ) →
      HasDerivAt (realRestrict G)
        (Function.extend ((↑) : ↥(regularDomain G) → ℝ)
          (fun w ↦ ((assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) w).toReal) 0 x)
        x := by
  classical
  by_cases hne : (regularDomain G : Set ℝ).Nonempty
  swap; · filter_upwards with x hx; exact (hne ⟨x, hx⟩).elim
  obtain ⟨z₀, hz₀⟩ := hne
  let z : ↥(regularDomain G) := ⟨z₀, hz₀⟩
  let lG := lebesgueOn (regularDomain G); let μG := assocMeasure G
  let μac := lG.withDensity (μG.rnDeriv lG); let μs := μG.singularPart lG
  let g₀ := Function.extend ((↑) : ↥(regularDomain G) → ℝ) (μG.rnDeriv lG) 0
  let g := Function.extend ((↑) : ↥(regularDomain G) → ℝ) (fun w ↦ (μG.rnDeriv lG w).toReal) 0
  have hg₀_meas : Measurable g₀ :=
    (MeasurableEmbedding.subtype_coe (regularDomain G).isOpen.measurableSet).measurable_extend
      (Measure.measurable_rnDeriv μG lG) measurable_const
  have hg_eq : g = fun t ↦ (g₀ t).toReal := extend_toReal_rnDeriv_eq μG lG
  have hsing_deriv := ae_hasDerivAt_zero_distFun_of_mutuallySingular (convex_regularDomain hG) μs
    (Measure.mutuallySingular_singularPart μG lG) z
  have hac_deriv : ∀ᵐ x ∂volume, x ∈ (regularDomain G : Set ℝ) →
      HasDerivAt (distFun μac z) (g x) x := by
    have hrat : ∀ p q : ℚ, (p : ℝ) < q → Set.Icc (p : ℝ) q ⊆ (regularDomain G : Set ℝ) →
        ∀ᵐ x ∂volume, x ∈ Set.Ioo (p : ℝ) q → HasDerivAt (distFun μac z) (g x) x := by
      intro p q hpq hsub
      let a : ℝ := p; let b : ℝ := q; have hab : a < b := hpq
      let a' : ↥(regularDomain G) := ⟨a, hsub (left_mem_Icc.mpr hab.le)⟩
      let b' : ↥(regularDomain G) := ⟨b, hsub (right_mem_Icc.mpr hab.le)⟩
      have hlint_ab : ∫⁻ t in Set.Ioc a b, g₀ t ∂volume ≠ ∞ :=
        ((lintegral_rnDeriv_extend_eq_ofReal_sub hG μG (x := a') (y := b')
          le_rfl).trans_lt ENNReal.ofReal_lt_top).ne
      have hint_on : IntegrableOn g (Set.Ioc a b) volume := by
        rw [hg_eq]
        exact integrable_toReal_of_lintegral_ne_top hg₀_meas.aemeasurable.restrict hlint_ab
      have hint : IntervalIntegrable g volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hint_on
      have hdist_eq : ∀ t ∈ Set.Icc a b,
          distFun μac z t = distFun μac z a + ∫ s in a..t, g s := fun t ht ↦ by
        let t' : ↥(regularDomain G) := ⟨t, hsub ht⟩
        have hIoc_at : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
        have hae_lt : ∀ᵐ s ∂(volume.restrict (Set.Ioc a t)), g₀ s < ∞ :=
          ae_lt_top' hg₀_meas.aemeasurable.restrict
            ((lintegral_mono_set hIoc_at).trans_lt hlint_ab.lt_top).ne
        have h_int_eq : ∫⁻ w in Set.Ioc a' t', μG.rnDeriv lG w ∂lG =
            ∫⁻ w in Set.Ioc a' t', g₀ w.1 ∂lG :=
          setLIntegral_congr_fun measurableSet_Ioc fun w _ ↦
            (Subtype.val_injective.extend_apply (μG.rnDeriv lG) 0 w).symm
        have hlint_at : ENNReal.ofReal (distFun μac z t - distFun μac z a) =
            ENNReal.ofReal (∫ s in a..t, g s) := by
          rw [distFun_sub_eq (convex_regularDomain hG) μac z (show a' ≤ t' from ht.1),
            measureReal_def, ENNReal.ofReal_toReal
              (measure_Ioc_ne_top_opens (convex_regularDomain hG) μac a' t'),
            withDensity_apply _ measurableSet_Ioc, h_int_eq,
            lintegral_comap_val_eq g₀ (Set.Ioc a' t'),
            image_coe_Ioc (convex_regularDomain hG) a' t',
            intervalIntegral.integral_of_le ht.1,
            ofReal_integral_eq_lintegral_ofReal (hint_on.mono_set hIoc_at)
              (Eventually.of_forall fun _ ↦ by rw [hg_eq]; exact ENNReal.toReal_nonneg)]
          exact lintegral_congr_ae
            (hae_lt.mono fun s hs ↦ by dsimp; rw [hg_eq]; exact (ENNReal.ofReal_toReal hs.ne).symm)
        have hdiff := (ENNReal.ofReal_eq_ofReal_iff
          (by rw [distFun_sub_eq (convex_regularDomain hG) μac z (show a' ≤ t' from ht.1)]
              exact measureReal_nonneg)
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by
            rw [hg_eq]; exact ENNReal.toReal_nonneg)).mp hlint_at
        linarith
      filter_upwards [hint.ae_hasDerivAt_integral] with x hx hxI
      have h_at := (hx (by rw [uIcc_of_le hab.le]; exact Set.Ioo_subset_Icc_self hxI)
        a (by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le)).const_add (distFun μac z a)
      refine h_at.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
      exact hdist_eq y (Set.Ioo_subset_Icc_self hy)
    have hae_rat : ∀ᵐ x ∂volume, ∀ p q : ℚ, (p : ℝ) < q →
        Set.Icc (p : ℝ) q ⊆ (regularDomain G : Set ℝ) →
        x ∈ Set.Ioo (p : ℝ) q → HasDerivAt (distFun μac z) (g x) x := by
      simp_rw [ae_all_iff]; exact fun p q hpq hsub ↦ hrat p q hpq hsub
    filter_upwards [hae_rat] with x hx hxU
    obtain ⟨p, q, hpx, hxq, hsub⟩ := exists_rat_Ioo_subset_of_mem hxU
    exact hx p q (by exact_mod_cast hpx.trans hxq) hsub ⟨hpx, hxq⟩
  filter_upwards [hac_deriv, hsing_deriv] with x hx_ac hx_s hxU
  have hright_deriv : HasDerivAt (realRestrict (rightVersion G)) (g x) x := by
    have h1 := (((hx_ac hxU).fun_add (hx_s hxU)).fun_add
      (hasDerivAt_const x (realRestrict (rightVersion G) z.1)))
    have h2 : HasDerivAt (fun t ↦ distFun μac z t + distFun μs z t +
        realRestrict (rightVersion G) z.1) (g x) x := by simpa only [add_zero] using h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(regularDomain G).isOpen.mem_nhds hxU] with y hy
    exact distFun_assocMeasure_eq_add_singularPart hG z ⟨y, hy⟩
  refine hasDerivAt_of_monotoneOn_squeeze hxU (convex_regularDomain hG) ?_ ?_ hright_deriv
  · intro y hy; rw [← EReal.coe_le_coe_iff, coe_realRestrict_of_mem_regularDomain hy,
      coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hG hy)]
    exact le_rightVersion hG y
  · intro t y ht hy hty; rw [← EReal.coe_le_coe_iff,
      coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hG ht),
      coe_realRestrict_of_mem_regularDomain hy]
    exact (rightVersion_le_leftVersion_of_lt G hty).trans (leftVersion_le hG y)

end MonotoneAC

end PaperLib.MeasureTheory
