module

public import PaperLib.Analysis.Convolution.WeightedMollification
public import PaperLib.MeasureTheory.Function.GeneralizedInverse.Measure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import PaperLib.MeasureTheory.Function.GeneralizedInverse.LebesgueDecomposition
import PaperLib.MeasureTheory.Function.GeneralizedInverse.Localization
import PaperLib.MeasureTheory.Integral.BanachZaretskii
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Radon–Nikodym Criterion and Inverse Function Rule for Generalized Inverses

Absolute continuity characterization, inverse function rule for Radon–Nikodym derivatives,
reverse representative constructions, and non-vacuity / separation examples for
generalized-inverse pairs `(G, H)`:

* Absolute continuity criterion for generalized inverses
  (`tfae_locallyAbsolutelyContinuousOn_realRestrict_of_isGenInvPair`,
  `tfae_locallyAbsolutelyContinuousOn_realRestrict_of_ae_eq_rnDeriv`).
* Inverse function rule for Radon–Nikodym derivatives
  (`rnDeriv_assocMeasure_eq_inv_comp_of_locallyAbsolutelyContinuousOn`) and reverse
  representative constructions (`exists_lintegral_eq_inv_comp_of_ac`,
  `exists_lintegral_eq_inv_comp_deriv`).

## Main definitions

* `PaperLib.MeasureTheory.tfae_locallyAbsolutelyContinuousOn_realRestrict_of_isGenInvPair`,
  `PaperLib.MeasureTheory.tfae_locallyAbsolutelyContinuousOn_realRestrict_of_ae_eq_rnDeriv`
* `PaperLib.MeasureTheory.rnDeriv_assocMeasure_eq_inv_comp_of_locallyAbsolutelyContinuousOn`,
  `PaperLib.MeasureTheory.exists_lintegral_eq_inv_comp_of_ac`,
  `PaperLib.MeasureTheory.exists_lintegral_eq_inv_comp_deriv`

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
  refine Measure.ext_of_Ioc' μ ν (fun a b _ ↦ ?_) h
  exact ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

private lemma measurable_realRestrict_coe {G : ℝ → EReal} (hG : Monotone G) :
    Measurable (fun x : ↥(regularDomain G) ↦ realRestrict G x.1) := by
  have := orderTopology_opens (convex_regularDomain hG)
  exact Monotone.measurable fun x y hxy ↦ monotoneOn_realRestrict hG x.2 y.2 hxy

private lemma exists_rat_Ioo_subset_of_mem {U : TopologicalSpace.Opens ℝ} {x : ℝ}
    (hx : x ∈ (U : Set ℝ)) :
    ∃ p q : ℚ, (p : ℝ) < x ∧ x < q ∧ Set.Icc (p : ℝ) q ⊆ (U : Set ℝ) := by
  obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  obtain ⟨p, _, hpx⟩ := exists_rat_btwn (show x - ε / 2 < x by linarith)
  obtain ⟨q, hxq, _⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith)
  exact ⟨p, q, hpx, hxq, fun y hy ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩)⟩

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

private lemma range_inclusion_opens {U V : TopologicalSpace.Opens ℝ} (hUV : U ≤ V) :
    Set.range (Set.inclusion (show (U : Set ℝ) ⊆ (V : Set ℝ) from hUV)) =
      ((↑) : ↥V → ℝ) ⁻¹' (U : Set ℝ) := by
  ext x; simp only [Set.mem_range, Set.mem_preimage, Subtype.exists]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x.1, hx, rfl⟩⟩

private lemma map_inclusion_lebesgueOn {U V : TopologicalSpace.Opens ℝ} (hUV : U ≤ V) :
    (lebesgueOn U).map (Set.inclusion (show (U : Set ℝ) ⊆ (V : Set ℝ) from hUV)) =
      (lebesgueOn V).restrict (((↑) : ↥V → ℝ) ⁻¹' (U : Set ℝ)) := by
  have hUVs : (U : Set ℝ) ⊆ (V : Set ℝ) := hUV
  have hι := U.isOpen.measurableSet.measurableEmbedding_inclusion hUVs
  have hcomap : (lebesgueOn V).comap (Set.inclusion hUVs) = lebesgueOn U := by
    rw [lebesgueOn_def, lebesgueOn_def]
    exact Measure.comap_inclusion_comap_subtype_coe V.isOpen.measurableSet hUVs volume
  rw [← hcomap, hι.map_comap, range_inclusion_opens hUV]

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

private lemma deriv_indicator_spec {H : ℝ → EReal} (hH : Monotone H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ)) :
    let h₀ := (I : Set ℝ).indicator (fun t ↦ ENNReal.ofReal (deriv (realRestrict H) t))
    Measurable h₀ ∧ ∀ ⦃x y : ℝ⦄, x ∈ (I : Set ℝ) → y ∈ (I : Set ℝ) → x ≤ y →
      ENNReal.ofReal (realRestrict H y - realRestrict H x) = ∫⁻ t in Set.Ioc x y, h₀ t :=
  ⟨(measurable_deriv (realRestrict H)).ennreal_ofReal.indicator I.isOpen.measurableSet,
   fun _ _ hx hy ↦ lintegral_deriv_eq_ofReal_sub_of_locallyAbsolutelyContinuousOn
     hH hI_conv hIH hAC hx hy⟩

private lemma isGenInvPair_leftGenInv_realExtend {H : ℝ → EReal} (hH : Monotone H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H) :
    IsGenInvPair (leftGenInv (realExtend (I : Set ℝ) (realRestrict H)))
      (realExtend (I : Set ℝ) (realRestrict H)) := by
  have hm := monotone_realExtend hI_conv fun _ ha _ hb hab ↦
    monotoneOn_realRestrict hH (hIH ha) (hIH hb) hab
  exact ((isGenInvPair_iff _ _).mpr ⟨hm, monotone_leftGenInv _, le_rfl,
    leftGenInv_le_rightGenInv⟩).symm

end Helpers

/-! ### Absolute continuity of the generalized inverse -/

section GenInvAC

private lemma realRestrict_G_H_eq_of_not_jump {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hcont : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ))
    {t : ℝ} (ht : t ∈ (regularDomain H : Set ℝ))
    (hdom : realRestrict H t ∈ (regularDomain G : Set ℝ))
    (hJ : ¬ leftVersion G (realRestrict H t) < rightVersion G (realRestrict H t)) :
    realRestrict G (realRestrict H t) = t := by
  have hG := ((isGenInvPair_iff G H).mp hGH).1; have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  have hH_eq := realRestrict_rightVersion_eq_of_continuousOn hH le_rfl hcont ht
  have hHt : H t = (realRestrict H t : EReal) := (coe_realRestrict_of_mem_regularDomain ht).symm
  have hle_R : (t : EReal) ≤ rightVersion G (realRestrict H t) :=
    (hGH.galois_le' t (realRestrict H t)).mp (hH_eq.1.symm ▸ hHt.le)
  have hL_le : leftVersion G (realRestrict H t) ≤ (t : EReal) :=
    (hGH.galois_le (realRestrict H t) t).mpr (hH_eq.2.1.symm ▸ hHt.ge)
  have hrl : leftVersion G (realRestrict H t) = G (realRestrict H t) ∧
      G (realRestrict H t) = rightVersion G (realRestrict H t) :=
    ⟨le_antisymm (leftVersion_le hG _) ((le_rightVersion hG _).trans (not_lt.mp hJ)),
     le_antisymm (le_rightVersion hG _) ((not_lt.mp hJ).trans (leftVersion_le hG _))⟩
  rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain hdom]
  exact le_antisymm (hrl.1.symm.le.trans hL_le) (hle_R.trans hrl.2.symm.le)

private lemma realRestrict_G_mem_massInterval {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hcont : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ))
    {x : ℝ} (hxM : x ∈ (massInterval G H : Set ℝ)) :
    realRestrict G x ∈ (massInterval H G : Set ℝ) := by
  obtain ⟨x₁, x₂, hx₁x, hxx₂, hx₁M, hx₂M⟩ :=
    exists_lt_gt_mem_of_isOpen (massInterval G H).isOpen hxM
  have hstrict := ((tfae_continuousOn_realRestrict_of_isGenInvPair hGH).out 1 4).mp hcont
  rw [massInterval_eq_of_isGenInvPair hGH.symm]
  have hsub : ∀ {y : ℝ} (_hy : y ∈ (massInterval G H : Set ℝ)),
      (realRestrict G y : EReal) = G y := fun hy ↦
    coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H hy)
  refine ⟨(iInf_le (fun y : ↥(regularDomain G) ↦ G y)
      ⟨x₁, massInterval_le_regularDomain G H hx₁M⟩).trans_lt ?_,
    lt_of_lt_of_le ?_ (le_iSup (fun y : ↥(regularDomain G) ↦ G y)
      ⟨x₂, massInterval_le_regularDomain G H hx₂M⟩)⟩
  · change G x₁ < (realRestrict G x : EReal)
    rw [← hsub hx₁M, EReal.coe_lt_coe_iff]; exact hstrict hx₁M hxM hx₁x
  · change (realRestrict G x : EReal) < G x₂
    rw [← hsub hx₂M, EReal.coe_lt_coe_iff]; exact hstrict hxM hx₂M hxx₂

private lemma hasLuzinNPropertyOn_of_locallyAbsolutelyContinuousOn_open {f : ℝ → ℝ}
    {U : TopologicalSpace.Opens ℝ} (hf : LocallyAbsolutelyContinuousOn f (U : Set ℝ)) :
    HasLuzinNPropertyOn f (U : Set ℝ) := by
  intro N hNU hN0
  have hsub : f '' N ⊆ ⋃ p : {q : ℚ × ℚ // Set.Icc (q.1 : ℝ) q.2 ⊆ (U : Set ℝ)},
      f '' (N ∩ Set.Icc (p.1.1 : ℝ) p.1.2) := by
    rintro _ ⟨x, hxN, rfl⟩
    obtain ⟨p, q, hpx, hxq, hsub_pq⟩ := exists_rat_Ioo_subset_of_mem (hNU hxN)
    exact Set.mem_iUnion.mpr ⟨⟨(p, q), hsub_pq⟩, x, ⟨hxN, hpx.le, hxq.le⟩, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  by_cases hne : (N ∩ Set.Icc (p.1.1 : ℝ) p.1.2).Nonempty
  swap; · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]
  have hpq : (p.1.1 : ℝ) ≤ p.1.2 := let ⟨_, _, hx⟩ := hne; hx.1.trans hx.2
  have hluz := ((locallyAbsolutelyContinuousOn_iff.mp hf) hpq p.2).hasLuzinNPropertyOn
  rw [uIcc_of_le hpq] at hluz
  exact hluz Set.inter_subset_right (measure_mono_null Set.inter_subset_left hN0)

private lemma massMeasure_ac_assocMeasure_of_locallyAbsolutelyContinuousOn
    {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict H) (regularDomain H : Set ℝ)) :
    massMeasure G H ≪ assocMeasure G := by
  have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  have hcont := hAC.continuousOn (regularDomain H).isOpen
  have hluz := hasLuzinNPropertyOn_of_locallyAbsolutelyContinuousOn_open hAC
  refine Measure.AbsolutelyContinuous.mk fun A hA_meas hμA ↦ ?_
  rw [← pushforwardSub_massMeasure_eq_assocMeasure hGH,
    pushforwardSub_apply (measurable_realRestrict_coe hH) (massMeasure H G) hA_meas,
    massMeasure_apply] at hμA
  let E : Set ℝ := (((↑) : ↥(regularDomain H) → ℝ) ''
    ((fun t : ↥(regularDomain H) ↦ realRestrict H t.1) ⁻¹'
      (((↑) : ↥(regularDomain G) → ℝ) '' A))) ∩ (massInterval H G : Set ℝ)
  have hB_sub : (((↑) : ↥(regularDomain G) → ℝ) '' A) ∩ (massInterval G H : Set ℝ) ⊆
      realRestrict H '' E := by
    rintro x ⟨hxA, hxM⟩
    let t := realRestrict G x
    have ht_eq : realRestrict H t = x := realRestrict_comp_eq_self_of_continuousOn hGH hcont hxM
    obtain ⟨t₀, ht₀, hGt₀⟩ := interior_subset ((mem_massInterval_iff G H x).mp hxM)
    have ht_dom : t ∈ (regularDomain H : Set ℝ) := by
      have : t = t₀ := by
        rw [← EReal.coe_eq_coe_iff,
          coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H hxM), hGt₀]
      exact this ▸ ht₀
    have hmem : (⟨t, ht_dom⟩ : ↥(regularDomain H)) ∈
        (fun s : ↥(regularDomain H) ↦ realRestrict H s.1) ⁻¹'
          (((↑) : ↥(regularDomain G) → ℝ) '' A) := by simpa [ht_eq] using hxA
    exact ⟨t, ⟨⟨⟨t, ht_dom⟩, hmem, rfl⟩,
      realRestrict_G_mem_massInterval hGH hcont hxM⟩, ht_eq⟩
  rw [massMeasure_apply]
  exact measure_mono_null hB_sub (hluz (Set.inter_subset_right.trans
    (massInterval_le_regularDomain H G)) hμA)

private lemma locallyAbsolutelyContinuousOn_of_massMeasure_ac
    {G H : ℝ → EReal} (hGH : IsGenInvPair G H) (hAC : massMeasure G H ≪ assocMeasure G) :
    LocallyAbsolutelyContinuousOn (realRestrict H) (regularDomain H : Set ℝ) := by
  have hG := ((isGenInvPair_iff G H).mp hGH).1; have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  have hcont : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ) := by
    refine ((tfae_continuousOn_realRestrict_of_isGenInvPair hGH).out 4 1).mp ?_
    intro x hx y hy hxy
    refine lt_of_le_of_ne (monotoneOn_realRestrict hG
      (massInterval_le_regularDomain G H hx) (massInterval_le_regularDomain G H hy) hxy.le)
      fun heq ↦ ?_
    let x' : ↥(regularDomain G) := ⟨x, massInterval_le_regularDomain G H hx⟩
    let y' : ↥(regularDomain G) := ⟨y, massInterval_le_regularDomain G H hy⟩
    have hGc : ∀ z ∈ Set.Icc x y, G z = (realRestrict G x : EReal) := fun z hz ↦ le_antisymm
      ((hG hz.2).trans_eq (by rw [← coe_realRestrict_of_mem_regularDomain y'.2, ← heq]))
      (coe_realRestrict_of_mem_regularDomain x'.2 ▸ hG hz.1)
    have hμ0 : assocMeasure G (Set.Ioo x' y') = 0 := by
      rw [assocMeasure_Ioo hG, ENNReal.ofReal_eq_zero, sub_nonpos]
      obtain ⟨m, hxm, hmy⟩ := exists_between hxy
      have hl : leftVersion G y = (realRestrict G x : EReal) := le_antisymm
        ((leftVersion_le hG y).trans_eq (hGc y ⟨hxy.le, le_rfl⟩))
        ((hGc m ⟨hxm.le, hmy.le⟩).symm.trans_le (le_leftVersion_of_lt hmy))
      have hr : rightVersion G x = (realRestrict G x : EReal) := le_antisymm
        ((rightVersion_le_of_lt hxm).trans_eq (hGc m ⟨hxm.le, hmy.le⟩))
        ((hGc x ⟨le_rfl, hxy.le⟩).symm.trans_le (le_rightVersion hG x))
      rw [← EReal.coe_le_coe_iff,
        coe_realRestrict_of_mem_regularDomain (mem_regularDomain_leftVersion hG y'.2),
        coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hG x'.2), hl, hr]
    have hM0 := hAC hμ0
    rw [massMeasure_apply_subset_massInterval G H (A := Set.Ioo x' y') (fun z hz ↦
      (convex_massInterval hG hH).ordConnected.out hx hy ⟨hz.1.le, hz.2.le⟩),
      lebesgueOn_Ioo (convex_regularDomain hG), ENNReal.ofReal_eq_zero, sub_nonpos] at hM0
    exact hxy.not_ge hM0
  rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
  rw [absolutelyContinuousOnInterval_iff_hasLuzinNPropertyOn]
  have hbv : BoundedVariationOn (realRestrict H) (uIcc a b) := by
    rw [uIcc_of_le hab]
    simpa [Set.inter_self] using ((monotoneOn_realRestrict hH).mono hsub).locallyBoundedVariationOn
      a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  refine ⟨hcont.mono (uIcc_of_le hab ▸ hsub), hbv, ?_⟩; rw [uIcc_of_le hab]
  intro N hN_sub hN0
  obtain ⟨N', hNN', hN'_meas, hN'0⟩ := exists_measurable_superset_of_null hN0
  let J_G : Set ℝ := {x : ℝ | leftVersion G x < rightVersion G x}
  have hJG_cnt := countable_leftVersion_lt_rightVersion hG
  let E_end : Set ℝ :=
    {(⨅ y : (regularDomain H : Set ℝ), H y).toReal,
      (⨆ y : (regularDomain H : Set ℝ), H y).toReal}
  let A : Set ↥(regularDomain G) :=
    {x : ↥(regularDomain G) | x.1 ∈ (massInterval G H : Set ℝ) \ J_G ∧ realRestrict G x.1 ∈ N'}
  have hA_meas : MeasurableSet A :=
    (((massInterval G H).isOpen.preimage continuous_subtype_val).measurableSet.diff
      (hJG_cnt.measurableSet.preimage measurable_subtype_coe)).inter
      ((measurable_realRestrict_coe hG) hN'_meas)
  have hμA0 : assocMeasure G A = 0 := by
    rw [← pushforwardSub_massMeasure_eq_assocMeasure hGH,
      pushforwardSub_apply (measurable_realRestrict_coe hH) (massMeasure H G) hA_meas,
      massMeasure_apply]
    refine measure_mono_null (fun t ht ↦ ?_) hN'0
    rcases ht with ⟨⟨⟨t', ht'⟩, ⟨x, hxA, htx⟩, rfl⟩, _⟩
    dsimp only at htx
    have hx_dom : realRestrict H t' ∈ (regularDomain G : Set ℝ) := htx ▸ x.2
    have hJ : ¬ leftVersion G (realRestrict H t') < rightVersion G (realRestrict H t') :=
      htx ▸ hxA.1.2
    have heq := realRestrict_G_H_eq_of_not_jump hGH hcont ht' hx_dom hJ
    have h2 := hxA.2; rw [htx, heq] at h2; exact h2
  have hMA0 := hAC hμA0
  rw [massMeasure_apply_subset_massInterval G H (A := A) (fun x hx ↦ hx.1.1),
    lebesgueOn_apply] at hMA0
  have hsub_img : realRestrict H '' N ⊆ (((↑) : ↥(regularDomain G) → ℝ) '' A) ∪ J_G ∪ E_end := by
    rintro x ⟨t, htN, rfl⟩; have ht_dom := hsub (hN_sub htN)
    by_cases hxM : realRestrict H t ∈ (massInterval G H : Set ℝ)
    · by_cases hxJ : realRestrict H t ∈ J_G
      · exact Or.inl (Or.inr hxJ)
      · refine Or.inl (Or.inl ⟨⟨realRestrict H t, massInterval_le_regularDomain G H hxM⟩,
          ⟨⟨hxM, hxJ⟩, hNN' ?_⟩, rfl⟩)
        rwa [realRestrict_G_H_eq_of_not_jump hGH hcont ht_dom
          (massInterval_le_regularDomain G H hxM) hxJ]
    · refine Or.inr ?_; rw [massInterval_eq_of_isGenInvPair hGH] at hxM
      simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hxM
      have hlo : (⨅ y : (regularDomain H : Set ℝ), H y) ≤ (realRestrict H t : EReal) :=
        (iInf_le (fun y : (regularDomain H : Set ℝ) ↦ H y) ⟨t, ht_dom⟩).trans_eq
          (coe_realRestrict_of_mem_regularDomain ht_dom).symm
      have hhi : (realRestrict H t : EReal) ≤ ⨆ y : (regularDomain H : Set ℝ), H y :=
        (coe_realRestrict_of_mem_regularDomain ht_dom).trans_le
          (le_iSup (fun y : (regularDomain H : Set ℝ) ↦ H y) ⟨t, ht_dom⟩)
      rcases hxM with h1 | h2
      · left; rw [← EReal.toReal_coe (realRestrict H t), le_antisymm h1 hlo]
      · right
        rw [Set.mem_singleton_iff, ← EReal.toReal_coe (realRestrict H t), le_antisymm hhi h2]
  exact measure_mono_null hsub_img (measure_union_null (measure_union_null hMA0
    (hJG_cnt.measure_zero volume)) (((Set.finite_singleton _).insert _).measure_zero volume))

private lemma ac_restrict_iff_ac_comap {M V : TopologicalSpace.Opens ℝ} (hMV : M ≤ V)
    (μ : Measure ↥V) :
    (lebesgueOn V).restrict (((↑) : ↥V → ℝ) ⁻¹' (M : Set ℝ)) ≪ μ ↔
      lebesgueOn M ≪ μ.comap (Set.inclusion (show (M : Set ℝ) ⊆ (V : Set ℝ) from hMV)) := by
  let ι := Set.inclusion (show (M : Set ℝ) ⊆ (V : Set ℝ) from hMV)
  have hι := M.isOpen.measurableSet.measurableEmbedding_inclusion hMV
  have hlM_map := map_inclusion_lebesgueOn hMV
  refine ⟨fun h ↦ Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_,
    fun h ↦ Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_⟩
  · rw [hι.comap_apply] at hA0
    have h0 := h hA0
    rwa [← hlM_map, Measure.map_apply hι.measurable (hι.measurableSet_image.mpr hA),
      Set.preimage_image_eq A hι.injective] at h0
  · rw [← hlM_map, Measure.map_apply hι.measurable hB]
    exact h (by rw [hι.comap_apply]; exact measure_mono_null (Set.image_preimage_subset ι B) hB0)

/-- **Absolute continuity criterion for generalized inverses**: for a generalized-inverse pair
`(G, H)` and open convex `I ≤ regularDomain H`, `realRestrict H` is locally absolutely
continuous on `I` iff `(assocMeasure G).rnDeriv (lebesgueOn I_G) > 0` `λ_M`-a.e., iff
`λ_M ≪ assocMeasure G`, where `M = interior (G ⁻¹' ((↑) '' I))`. -/
theorem tfae_locallyAbsolutelyContinuousOn_realRestrict_of_isGenInvPair
    {G H : ℝ → EReal} (hGH : IsGenInvPair G H) {I : TopologicalSpace.Opens ℝ}
    (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H) :
    let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
    let lM := (lebesgueOn (regularDomain G)).restrict
      (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (M : Set ℝ))
    [LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ),
      ∀ᵐ x ∂lM, 0 < (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x,
      lM ≪ assocMeasure G].TFAE := by
  intro M lM
  have hMG := interior_preimage_le_regularDomain (G := G) (I := I)
  have hS : MeasurableSet (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (M : Set ℝ)) :=
    (M.isOpen.preimage continuous_subtype_val).measurableSet
  have h23 : (∀ᵐ x ∂lM, 0 < (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x) ↔
      lM ≪ assocMeasure G := by
    have hT := (Measure.tfae_absolutelyContinuous_withDensity_rnDeriv (assocMeasure G) lM).out 3 1
    have hrn := Measure.rnDeriv_restrict_ae_eq (assocMeasure G) (lebesgueOn (regularDomain G)) hS
    exact Iff.trans ⟨fun h ↦ by filter_upwards [h, hrn] with x hx heq; rwa [heq],
      fun h ↦ by filter_upwards [h, hrn] with x hx heq; rwa [← heq]⟩ hT
  have h13 : LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ) ↔ lM ≪ assocMeasure G := by
    have hH := ((isGenInvPair_iff G H).mp hGH).2.1
    let H_I := realExtend (I : Set ℝ) (realRestrict H); let G_I := leftGenInv H_I
    have hGH_I := isGenInvPair_leftGenInv_realExtend hH hI_conv hIH
    have hdom_HI : regularDomain H_I = I :=
      TopologicalSpace.Opens.ext (regularDomain_realExtend I.isOpen (realRestrict H))
    have hM_eq : M = massInterval G_I H_I := massInterval_realExtend_eq hGH hI_conv hIH
    have hMGI := interior_preimage_le_regularDomain_leftGenInv hGH hI_conv hIH
    have hLAC_eq : LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ) ↔
        LocallyAbsolutelyContinuousOn (realRestrict H_I) (regularDomain H_I : Set ℝ) := by
      rw [hdom_HI]
      exact ⟨fun h ↦ locallyAbsolutelyContinuousOn_iff.mpr fun a b hab hsub ↦
        ((locallyAbsolutelyContinuousOn_iff.mp h) hab hsub).congr fun t ht ↦
          (realRestrict_realExtend _ (hsub (uIcc_of_le hab ▸ ht))).symm,
        fun h ↦ locallyAbsolutelyContinuousOn_iff.mpr fun a b hab hsub ↦
          ((locallyAbsolutelyContinuousOn_iff.mp h) hab hsub).congr fun t ht ↦
            realRestrict_realExtend _ (hsub (uIcc_of_le hab ▸ ht))⟩
    have hM_iff_MI : massMeasure G_I H_I ≪ assocMeasure G_I ↔ lM ≪ assocMeasure G := by
      have h1 := ac_restrict_iff_ac_comap hMGI (assocMeasure G_I)
      have h2 := ac_restrict_iff_ac_comap hMG (assocMeasure G)
      rw [massMeasure_def, ← hM_eq, h1, comap_assocMeasure_realExtend_eq hGH hI_conv hIH, ← h2]
    exact hLAC_eq.trans
      ⟨fun h ↦ hM_iff_MI.mp (massMeasure_ac_assocMeasure_of_locallyAbsolutelyContinuousOn hGH_I h),
       fun h ↦ locallyAbsolutelyContinuousOn_of_massMeasure_ac hGH_I (hM_iff_MI.mpr h)⟩
  tfae_have 1 ↔ 3 := h13; tfae_have 2 ↔ 3 := h23; tfae_finish

/-- Representative-quantified variant of
`tfae_locallyAbsolutelyContinuousOn_realRestrict_of_isGenInvPair` for any `g_abs` agreeing
`lebesgueOn (regularDomain G)`-almost everywhere with
`(assocMeasure G).rnDeriv (lebesgueOn (regularDomain G))`. -/
theorem tfae_locallyAbsolutelyContinuousOn_realRestrict_of_ae_eq_rnDeriv
    {G H : ℝ → EReal} (hGH : IsGenInvPair G H) {I : TopologicalSpace.Opens ℝ}
    (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H) {g_abs : ℝ → ℝ≥0∞}
    (hg_abs : (fun x : ↥(regularDomain G) ↦ g_abs x.1) =ᵐ[lebesgueOn (regularDomain G)]
      (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G))) :
    let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
    let lM := (lebesgueOn (regularDomain G)).restrict
      (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (M : Set ℝ))
    [LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ),
      ∀ᵐ x ∂lM, 0 < g_abs x.1,
      lM ≪ assocMeasure G].TFAE := by
  intro M lM
  have hT := tfae_locallyAbsolutelyContinuousOn_realRestrict_of_isGenInvPair hGH hI_conv hIH
  dsimp only at hT
  have h_ae : (∀ᵐ x ∂lM, 0 < (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x) ↔
      (∀ᵐ x ∂lM, 0 < g_abs x.1) := by
    have hr : (fun x : ↥(regularDomain G) ↦ g_abs x.1) =ᵐ[lM]
        (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) := ae_restrict_of_ae hg_abs
    exact ⟨fun h ↦ by filter_upwards [h, hr] with x hx heq; rwa [heq],
      fun h ↦ by filter_upwards [h, hr] with x hx heq; rwa [← heq]⟩
  tfae_have 1 ↔ 3 := hT.out 1 3; tfae_have 2 ↔ 3 := h_ae.symm.trans (hT.out 2 3); tfae_finish

end GenInvAC

/-! ### Inverse function rule for Radon–Nikodym derivatives -/

section InverseFunctionRule

private lemma aemeasurable_null_preimage_of_ac {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict H) (regularDomain H : Set ℝ))
    {N : Set ℝ} (hN_meas : MeasurableSet N) (hN0 : volume N = 0) :
    massMeasure G H {x : ↥(regularDomain G) |
      x.1 ∈ (massInterval G H : Set ℝ) ∧ realRestrict G x.1 ∈ N} = 0 := by
  have hE_pre :
      {x : ↥(regularDomain G) | x.1 ∈ (massInterval G H : Set ℝ) ∧ realRestrict G x.1 ∈ N} ⊆
        (fun x : ↥(regularDomain G) ↦ realRestrict G x.1) ⁻¹'
          (((↑) : ↥(regularDomain H) → ℝ) '' (((↑) : ↥(regularDomain H) → ℝ) ⁻¹' N)) := by
    intro x hx
    obtain ⟨t, ht, hGt⟩ := interior_subset ((mem_massInterval_iff G H x.1).mp hx.1)
    have ht_eq : realRestrict G x.1 = t := by
      rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain x.2, hGt]
    exact ⟨⟨realRestrict G x.1, ht_eq ▸ ht⟩, hx.2, rfl⟩
  have hμH_0 : assocMeasure H (((↑) : ↥(regularDomain H) → ℝ) ⁻¹' N) = 0 := by
    have hAC_H := (locallyAbsolutelyContinuousOn_realRestrict_iff_assocMeasure_ac_regularDomain
      ((isGenInvPair_iff G H).mp hGH).2.1).mp hAC
    refine hAC_H ?_; rw [lebesgueOn_apply]
    exact measure_mono_null (Set.image_preimage_subset _ N) hN0
  rw [← pushforwardSub_massMeasure_eq_assocMeasure hGH.symm,
    pushforwardSub_apply (measurable_realRestrict_coe ((isGenInvPair_iff G H).mp hGH).1)
      (massMeasure G H) (hN_meas.preimage measurable_subtype_coe)] at hμH_0
  exact measure_mono_null hE_pre hμH_0

private lemma ae_zero_on_preimage_countable_of_lintegral_eq {H : ℝ → EReal} (hH : Monotone H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    {h : ℝ → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_rep : ∀ ⦃x y : ℝ⦄, x ∈ (I : Set ℝ) → y ∈ (I : Set ℝ) → x ≤ y →
      ENNReal.ofReal (realRestrict H y - realRestrict H x) = ∫⁻ t in Set.Ioc x y, h t)
    {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ t ∂volume, t ∈ (I : Set ℝ) → realRestrict H t ∈ S → h t = 0 := by
  have hfib : ∀ x : ℝ, ∀ᵐ t ∂volume, t ∈ (I : Set ℝ) → realRestrict H t = x → h t = 0 := by
    intro x
    let F : Set ℝ := {t ∈ (I : Set ℝ) | realRestrict H t = x}
    have hF_conv : Convex ℝ F := OrdConnected.convex ⟨fun a ha b hb c hc ↦
      ⟨hI_conv.ordConnected.out ha.1 hb.1 hc, le_antisymm
        ((monotoneOn_realRestrict hH (hIH (hI_conv.ordConnected.out ha.1 hb.1 hc)) (hIH hb.1)
          hc.2).trans_eq hb.2)
        (ha.2.symm.trans_le (monotoneOn_realRestrict hH (hIH ha.1)
          (hIH (hI_conv.ordConnected.out ha.1 hb.1 hc)) hc.1))⟩⟩
    have hF_min : ({t ∈ F | ∀ s ∈ F, t ≤ s} : Set ℝ).Subsingleton := fun _ ha _ hb ↦
      le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)
    have hF_max : ({t ∈ F | ∀ s ∈ F, s ≤ t} : Set ℝ).Subsingleton := fun _ ha _ hb ↦
      le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)
    have hae_rat : ∀ᵐ t ∂volume, ∀ p q : ℚ, (p : ℝ) ≤ q → (p : ℝ) ∈ F → (q : ℝ) ∈ F →
        t ∈ Set.Ioc (p : ℝ) q → h t = 0 := by
      simp_rw [ae_all_iff]; intro p q hpq hpF hqF
      have h0 : ∫⁻ t in Set.Ioc (p : ℝ) q, h t = 0 := by
        rw [← hh_rep hpF.1 hqF.1 hpq, hpF.2, hqF.2, sub_self, ENNReal.ofReal_zero]
      exact (setLIntegral_eq_zero_iff measurableSet_Ioc hh_meas).mp h0
    filter_upwards [hae_rat, hF_min.countable.ae_notMem volume,
      hF_max.countable.ae_notMem volume] with t ht ht_min ht_max htI htx
    have htF : t ∈ F := ⟨htI, htx⟩
    have hex₁ : ∃ s₁ ∈ F, s₁ < t := by
      by_contra hnone; push Not at hnone; exact ht_min ⟨htF, hnone⟩
    have hex₂ : ∃ s₂ ∈ F, t < s₂ := by
      by_contra hnone; push Not at hnone; exact ht_max ⟨htF, hnone⟩
    obtain ⟨s₁, hs₁, hs₁t⟩ := hex₁; obtain ⟨s₂, hs₂, hts₂⟩ := hex₂
    obtain ⟨p, hs₁p, hpt⟩ := exists_rat_btwn hs₁t; obtain ⟨q, htq, hqs₂⟩ := exists_rat_btwn hts₂
    exact ht p q (hpt.le.trans htq.le) (hF_conv.ordConnected.out hs₁ htF ⟨hs₁p.le, hpt.le⟩)
      (hF_conv.ordConnected.out htF hs₂ ⟨htq.le, hqs₂.le⟩) ⟨hpt, htq.le⟩
  filter_upwards [(ae_ball_iff hS).mpr fun x _ ↦ hfib x] with t ht htI htS
  exact ht (realRestrict H t) htS htI rfl

private lemma rnDeriv_assocMeasure_eq_inv_comp_global {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict H) (regularDomain H : Set ℝ))
    {h : ℝ → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_rep : ∀ ⦃x y : ℝ⦄, x ∈ (regularDomain H : Set ℝ) → y ∈ (regularDomain H : Set ℝ) →
      x ≤ y → ENNReal.ofReal (realRestrict H y - realRestrict H x) = ∫⁻ t in Set.Ioc x y, h t) :
    ∀ᵐ x ∂(massMeasure G H),
      (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x = (h (realRestrict G x.1))⁻¹ := by
  have hG := ((isGenInvPair_iff G H).mp hGH).1; have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let μG := assocMeasure G; let lG := lebesgueOn (regularDomain G); let lM := massMeasure G H
  let μH := assocMeasure H; let lH := lebesgueOn (regularDomain H); let lMH := massMeasure H G
  let SM : Set ↥(regularDomain G) :=
    ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (massInterval G H : Set ℝ)
  have hSM : MeasurableSet SM :=
    ((massInterval G H).isOpen.preimage continuous_subtype_val).measurableSet
  have hcont := hAC.continuousOn (regularDomain H).isOpen
  have hlM_ac := massMeasure_ac_assocMeasure_of_locallyAbsolutelyContinuousOn hGH hAC
  have hinv := Measure.inv_rnDeriv hlM_ac
  have hrn_eq := Measure.rnDeriv_restrict_ae_eq μG lG hSM
  let J_G : Set ℝ := {x : ℝ | leftVersion G x < rightVersion G x}
  have hJG_cnt := countable_leftVersion_lt_rightVersion hG
  have h_on_JG := ae_zero_on_preimage_countable_of_lintegral_eq hH (convex_regularDomain hH)
    le_rfl hh_meas hh_rep hJG_cnt
  let φ : ℝ → ℝ≥0∞ := J_Gᶜ.indicator (fun x ↦ h (realRestrict G x))
  have hφ_meas : Measurable (fun x : ↥(regularDomain G) ↦ φ x.1) :=
    (hh_meas.comp (measurable_realRestrict_coe hG)).indicator
      (hJG_cnt.measurableSet.compl.preimage measurable_subtype_coe)
  have h_comp_ae : ∀ᵐ t ∂lMH, h t.1 = φ (realRestrict H t.1) := by
    have h1 : ∀ᵐ t ∂lMH, realRestrict H t.1 ∈ J_G → h t.1 = 0 := by
      have hbad_ae : ∀ᵐ t ∂volume, ¬ (t ∈ (regularDomain H : Set ℝ) ∧ realRestrict H t ∈ J_G ∧
          h t ≠ 0) := by
        filter_upwards [h_on_JG] with t ht ⟨h1, h2, h3⟩; exact h3 (ht h1 h2)
      have hbad : volume {t : ℝ | t ∈ (regularDomain H : Set ℝ) ∧ realRestrict H t ∈ J_G ∧
          h t ≠ 0} = 0 := by simpa [compl_ofPred] using ae_iff.mp hbad_ae
      rw [ae_iff]; refine le_zero_iff.mp ((massMeasure_le_lebesgueOn H G _).trans ?_)
      rw [lebesgueOn_apply]
      have himg : ((↑) : ↥(regularDomain H) → ℝ) ''
          {t : ↥(regularDomain H) | ¬ (realRestrict H t.1 ∈ J_G → h t.1 = 0)} ⊆
          {t : ℝ | t ∈ (regularDomain H : Set ℝ) ∧ realRestrict H t ∈ J_G ∧ h t ≠ 0} := by
        rintro _ ⟨t, ht, rfl⟩
        simp only [Set.mem_ofPred_eq, not_imp] at ht; exact ⟨t.2, ht.1, ht.2⟩
      exact (measure_mono_null himg hbad).le
    have h2 : ∀ᵐ t ∂lMH, t.1 ∈ (massInterval H G : Set ℝ) := by
      rw [ae_iff]
      have hc : {t : ↥(regularDomain H) | ¬ t.1 ∈ (massInterval H G : Set ℝ)} =
          (((↑) : ↥(regularDomain H) → ℝ) ⁻¹' (massInterval H G : Set ℝ))ᶜ := rfl
      rw [hc]; exact massMeasure_compl_massInterval H G
    filter_upwards [h1, h2] with t ht1 ht2
    by_cases hJ : realRestrict H t.1 ∈ J_G
    · dsimp [φ]; rw [ht1 hJ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hJ)]
    · dsimp [φ]; rw [Set.indicator_of_mem hJ]
      have hx_dom : realRestrict H t.1 ∈ (regularDomain G : Set ℝ) := by
        rw [massInterval_eq_of_isGenInvPair hGH.symm] at ht2
        obtain ⟨⟨x₁, hx₁_mem⟩, hx₁_lt⟩ := iInf_lt_iff.mp ht2.1
        obtain ⟨⟨x₂, hx₂_mem⟩, hx₂_lt⟩ := lt_iSup_iff.mp ht2.2
        have hH_eq := realRestrict_rightVersion_eq_of_continuousOn hH le_rfl hcont t.2
        have hx₁_le : (x₁ : EReal) ≤ realRestrict H t.1 := by
          rw [coe_realRestrict_of_mem_regularDomain t.2]
          have := (hGH.galois_le x₁ t.1).mp ((leftVersion_le hG x₁).trans hx₁_lt.le)
          rwa [← hH_eq.2.1] at this
        have hx₂_le : (realRestrict H t.1 : EReal) ≤ x₂ := by
          rw [coe_realRestrict_of_mem_regularDomain t.2]
          have := (hGH.galois_le' t.1 x₂).mpr (hx₂_lt.le.trans (le_rightVersion hG x₂))
          rwa [hH_eq.1] at this
        exact (convex_regularDomain hG).ordConnected.out hx₁_mem hx₂_mem
          ⟨EReal.coe_le_coe_iff.mp hx₁_le, EReal.coe_le_coe_iff.mp hx₂_le⟩
      rw [realRestrict_G_H_eq_of_not_jump hGH hcont t.2 hx_dom hJ]
  have hμH_compl : μH (((↑) : ↥(regularDomain H) → ℝ) ⁻¹' (massInterval H G : Set ℝ))ᶜ = 0 := by
    dsimp [μH, lM]
    rw [← pushforwardSub_massMeasure_eq_assocMeasure hGH.symm,
      pushforwardSub_apply (measurable_realRestrict_coe hG) (massMeasure G H)
        (((massInterval H G).isOpen.preimage continuous_subtype_val).measurableSet.compl),
      massMeasure_apply]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := volume))
    rcases hx with ⟨⟨w, ⟨t, ht_compl, htx⟩, rfl⟩, hxM⟩
    dsimp only at htx
    have ht_mem : t.1 ∈ (massInterval H G : Set ℝ) :=
      htx ▸ realRestrict_G_mem_massInterval hGH hcont hxM
    exact (ht_compl ht_mem).elim
  have hμH_dens : μH = lH.withDensity (fun t ↦ h t.1) := by
    refine ext_of_Ioc_opens (convex_regularDomain hH) _ _ fun a b hab ↦ ?_
    have hrc := (realRestrict_rightVersion_eq_of_continuousOn hH le_rfl hcont a.2).2.2
    have hrcb := (realRestrict_rightVersion_eq_of_continuousOn hH le_rfl hcont b.2).2.2
    dsimp [μH, lH]
    rw [assocMeasure_Ioc hH, hrc, hrcb, withDensity_apply _ measurableSet_Ioc,
      hh_rep a.2 b.2 hab.le, lebesgueOn_def]
    have himg : ((↑) : ↥(regularDomain H) → ℝ) '' Set.Ioc a b = Set.Ioc a.1 b.1 := by
      ext z; simp only [Set.mem_image, Set.mem_Ioc]
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hz ↦ ⟨⟨z, (convex_regularDomain hH).ordConnected.out
        a.2 b.2 ⟨hz.1.le, hz.2⟩⟩, hz, rfl⟩⟩
    have hsub_int : ∫⁻ x in Set.Ioc a b, h x.1 ∂(Measure.comap ((↑) : ↥(regularDomain H) → ℝ)
        volume) = ∫⁻ t in ((↑) : ↥(regularDomain H) → ℝ) '' Set.Ioc a b, h t :=
      setLIntegral_subtype (regularDomain H).isOpen.measurableSet (Set.Ioc a b) h
    rw [hsub_int, himg]
  have hlM_eq : lM = μG.withDensity (fun x ↦ φ x.1) := by
    ext A hA
    let B : Set ↥(regularDomain H) :=
      (fun t : ↥(regularDomain H) ↦ realRestrict H t.1) ⁻¹' (((↑) : ↥(regularDomain G) → ℝ) '' A)
    have hB_meas : MeasurableSet B := (measurable_realRestrict_coe hH)
      ((MeasurableEmbedding.subtype_coe
        (regularDomain G).isOpen.measurableSet).measurableSet_image.mpr hA)
    let SMH : Set ↥(regularDomain H) :=
      ((↑) : ↥(regularDomain H) → ℝ) ⁻¹' (massInterval H G : Set ℝ)
    have hSMH : MeasurableSet SMH :=
      ((massInterval H G).isOpen.preimage continuous_subtype_val).measurableSet
    have hlM_A : lM A = μH B := by
      dsimp [lM, μH]
      rw [← pushforwardSub_assocMeasure_eq_massMeasure hGH hcont,
        pushforwardSub_apply (measurable_realRestrict_coe hH) (assocMeasure H) hA]
    have hμH_B : μH B = ∫⁻ t in B, h t.1 ∂lMH := by
      have hB_split : μH B = μH (B ∩ SMH) := by
        have hsp := measure_inter_add_sdiff B hSMH (μ := μH)
        have h0 : μH (B \ SMH) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμH_compl
        rw [h0, add_zero] at hsp; exact hsp.symm
      rw [hB_split, hμH_dens, withDensity_apply _ (hB_meas.inter hSMH)]
      dsimp [lMH, SMH]; rw [massMeasure_def, Measure.restrict_restrict hB_meas, Set.inter_comm]
    have hlMH_comp : ∫⁻ t in B, h t.1 ∂lMH = ∫⁻ t in B, φ (realRestrict H t.1) ∂lMH :=
      lintegral_congr_ae (ae_restrict_of_ae h_comp_ae)
    have hpush_φ : ∫⁻ t in B, φ (realRestrict H t.1) ∂lMH = ∫⁻ x in A, φ x.1 ∂μG := by
      have hι := MeasurableEmbedding.subtype_coe (regularDomain G).isOpen.measurableSet
      let φe := Function.extend ((↑) : ↥(regularDomain G) → ℝ)
        (fun x : ↥(regularDomain G) ↦ φ x.1) 0
      have hφ_meas' : Measurable φe := hι.measurable_extend hφ_meas measurable_const
      have h_eqA : ∫⁻ x in A, φ x.1 ∂(pushforwardSub (fun t : ↥(regularDomain H) ↦
          realRestrict H t.1) (massMeasure H G) (regularDomain G)) =
          ∫⁻ x in A, φe x.1 ∂(pushforwardSub (fun t : ↥(regularDomain H) ↦
            realRestrict H t.1) (massMeasure H G) (regularDomain G)) :=
        setLIntegral_congr_fun hA (fun x _ ↦
          (Subtype.val_injective.extend_apply (fun x : ↥(regularDomain G) ↦ φ x.1) 0 x).symm)
      dsimp [lMH, μG]
      rw [← pushforwardSub_massMeasure_eq_assocMeasure hGH, h_eqA, pushforwardSub_def]
      have hsub_int : ∫⁻ x in A, φe x.1 ∂(Measure.comap ((↑) : ↥(regularDomain G) → ℝ)
          (Measure.map (fun t : ↥(regularDomain H) ↦ realRestrict H t.1) (massMeasure H G))) =
          ∫⁻ y in ((↑) : ↥(regularDomain G) → ℝ) '' A, φe y
            ∂(Measure.map (fun t : ↥(regularDomain H) ↦ realRestrict H t.1) (massMeasure H G)) :=
        setLIntegral_subtype (regularDomain G).isOpen.measurableSet A φe
      have hmap_int : ∫⁻ y in ((↑) : ↥(regularDomain G) → ℝ) '' A, φe y
            ∂(Measure.map (fun t : ↥(regularDomain H) ↦ realRestrict H t.1) (massMeasure H G)) =
          ∫⁻ t in B, φe (realRestrict H t.1) ∂(massMeasure H G) :=
        setLIntegral_map (hι.measurableSet_image.mpr hA) hφ_meas' (measurable_realRestrict_coe hH)
      rw [hsub_int, hmap_int]
      refine setLIntegral_congr_fun hB_meas fun t ⟨x, _, htx⟩ ↦ ?_
      dsimp only at htx; dsimp [φe]; rw [← htx, Subtype.val_injective.extend_apply]
    rw [hlM_A, hμH_B, hlMH_comp, hpush_φ, withDensity_apply _ hA]
  have hrn_lM := hlM_ac.ae_eq (hlM_eq ▸ Measure.rnDeriv_withDensity μG hφ_meas)
  have hJG_lM : ∀ᵐ x ∂lM, x.1 ∉ J_G := by
    rw [ae_iff]
    have hset : {a : ↥(regularDomain G) | ¬ a.1 ∉ J_G} =
        ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' J_G := by ext; simp
    rw [hset]
    refine le_zero_iff.mp ((massMeasure_le_lebesgueOn G H _).trans ?_)
    rw [lebesgueOn_apply]
    exact (measure_mono_null (Set.image_preimage_subset _ J_G) (hJG_cnt.measure_zero volume)).le
  have hrn_eq' : μG.rnDeriv lM =ᵐ[lM] μG.rnDeriv lG := by
    dsimp [lM]; rw [massMeasure_def]; exact hrn_eq
  filter_upwards [hinv, hrn_eq', hrn_lM, hJG_lM] with x hx_inv hx_eq hx_rn hx_J
  have h2 : μG.rnDeriv lG x = (lM.rnDeriv μG x)⁻¹ := by
    have h_inv_x : (lM.rnDeriv μG x)⁻¹ = μG.rnDeriv lM x := hx_inv
    rw [← hx_eq, ← h_inv_x]
  rw [h2, hx_rn]; dsimp [φ]; rw [Set.indicator_of_mem hx_J]

/-- **Inverse function rule for Radon–Nikodym derivatives**: if `(G, H)` is a generalized-inverse
pair, `I ≤ regularDomain H` is open and convex, `realRestrict H` is locally absolutely continuous on
`I`, and `h : ℝ → ℝ≥0∞` is an `AEMeasurable` Radon–Nikodym density of `H` on `I`, then
`λ_M`-almost everywhere on `M = interior (G ⁻¹' ((↑) '' I))`,
`(assocMeasure G).rnDeriv (lebesgueOn I_G) x = (h (realRestrict G x.1))⁻¹`. -/
theorem rnDeriv_assocMeasure_eq_inv_comp_of_locallyAbsolutelyContinuousOn
    {G H : ℝ → EReal} (hGH : IsGenInvPair G H) {I : TopologicalSpace.Opens ℝ}
    (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    (hAC : LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ))
    {h : ℝ → ℝ≥0∞} (hh_meas : AEMeasurable h (volume.restrict (I : Set ℝ)))
    (hh_rep : ∀ ⦃x y : ℝ⦄, x ∈ (I : Set ℝ) → y ∈ (I : Set ℝ) → x ≤ y →
      ENNReal.ofReal (realRestrict H y - realRestrict H x) = ∫⁻ t in Set.Ioc x y, h t) :
    ∀ᵐ x ∂((lebesgueOn (regularDomain G)).restrict
      (((↑) : ↥(regularDomain G) → ℝ) ⁻¹'
        (TopologicalSpace.Opens.interior
          (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) : Set ℝ))),
      (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x =
        (h (realRestrict G x.1))⁻¹ := by
  classical
  let h' := hh_meas.mk h; have hh'_meas := hh_meas.measurable_mk; have hh'_ae := hh_meas.ae_eq_mk
  have hh'_rep : ∀ ⦃x y : ℝ⦄, x ∈ (I : Set ℝ) → y ∈ (I : Set ℝ) → x ≤ y →
      ENNReal.ofReal (realRestrict H y - realRestrict H x) = ∫⁻ t in Set.Ioc x y, h' t := by
    intro x y hx hy hxy; rw [hh_rep hx hy hxy]
    exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans (hI_conv.ordConnected.out hx hy)) hh'_ae)
  have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let H_I := realExtend (I : Set ℝ) (realRestrict H); let G_I := leftGenInv H_I
  have hGH_I := isGenInvPair_leftGenInv_realExtend hH hI_conv hIH
  have hG := ((isGenInvPair_iff G H).mp hGH).1; have hG_I := ((isGenInvPair_iff G_I H_I).mp hGH_I).1
  have hdom_HI : regularDomain H_I = I :=
    TopologicalSpace.Opens.ext (regularDomain_realExtend I.isOpen (realRestrict H))
  have hAC_I : LocallyAbsolutelyContinuousOn (realRestrict H_I) (regularDomain H_I : Set ℝ) := by
    rw [hdom_HI, locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
    exact ((locallyAbsolutelyContinuousOn_iff.mp hAC) hab hsub).congr fun t ht ↦
      (realRestrict_realExtend _ (hsub (uIcc_of_le hab ▸ ht))).symm
  have hh'_rep_I : ∀ ⦃x y : ℝ⦄, x ∈ (regularDomain H_I : Set ℝ) →
      y ∈ (regularDomain H_I : Set ℝ) → x ≤ y →
      ENNReal.ofReal (realRestrict H_I y - realRestrict H_I x) = ∫⁻ t in Set.Ioc x y, h' t := by
    intro x y hx hy hxy; rw [hdom_HI] at hx hy
    rw [realRestrict_realExtend _ hx, realRestrict_realExtend _ hy]; exact hh'_rep hx hy hxy
  have h_global := rnDeriv_assocMeasure_eq_inv_comp_global hGH_I hAC_I hh'_meas hh'_rep_I
  let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
  have hMG := interior_preimage_le_regularDomain (G := G) (I := I)
  have hMGI := interior_preimage_le_regularDomain_leftGenInv hGH hI_conv hIH
  have hM_eq : M = massInterval G_I H_I := massInterval_realExtend_eq hGH hI_conv hIH
  have hMGs : (M : Set ℝ) ⊆ (regularDomain G : Set ℝ) := hMG
  let ι : ↥M → ↥(regularDomain G) := Set.inclusion hMGs
  have hι : MeasurableEmbedding ι := M.isOpen.measurableSet.measurableEmbedding_inclusion hMGs
  have hMGIs : (M : Set ℝ) ⊆ (regularDomain G_I : Set ℝ) := hMGI
  let ι_I : ↥M → ↥(regularDomain G_I) := Set.inclusion hMGIs
  have hι_I : MeasurableEmbedding ι_I := M.isOpen.measurableSet.measurableEmbedding_inclusion hMGIs
  have hlM_map : (lebesgueOn M).map ι = (lebesgueOn (regularDomain G)).restrict
      (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (M : Set ℝ)) := map_inclusion_lebesgueOn hMG
  have hlMI_map : (lebesgueOn M).map ι_I = massMeasure G_I H_I := by
    rw [massMeasure_def, ← hM_eq]; exact map_inclusion_lebesgueOn hMGI
  have h_global' : ∀ᵐ x ∂lebesgueOn M,
      (assocMeasure G_I).rnDeriv (lebesgueOn (regularDomain G_I)) (ι_I x) =
        (h' (realRestrict G_I (ι_I x).1))⁻¹ := by
    rw [← hlMI_map] at h_global; exact hι_I.ae_map_iff.mp h_global
  have hrn_eq := rnDeriv_assocMeasure_realExtend_ae_eq hGH hI_conv hIH
  have hJ_null : ∀ᵐ x ∂lebesgueOn M,
      x.1 ∉ {t : ℝ | leftVersion G t < rightVersion G t} ∪
        {t : ℝ | leftVersion G_I t < rightVersion G_I t} := by
    rw [ae_iff]; simp only [not_not, lebesgueOn_apply]
    refine measure_mono_null (fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ hx)
      (((countable_leftVersion_lt_rightVersion hG).union
        (countable_leftVersion_lt_rightVersion hG_I)).measure_zero volume)
  have hh_null : ∀ᵐ x ∂lebesgueOn M, h' (realRestrict G_I x.1) = h (realRestrict G_I x.1) := by
    let N : Set ℝ := {t : ℝ | t ∈ (I : Set ℝ) ∧ h t ≠ h' t}
    have hN0 : volume N = 0 := by
      change ∀ᵐ t ∂(volume.restrict (I : Set ℝ)), h t = h' t at hh'_ae
      rw [ae_restrict_iff' I.isOpen.measurableSet, ae_iff] at hh'_ae
      simpa [N, not_imp] using hh'_ae
    obtain ⟨N', hNN', hN'_meas, hN'0⟩ := exists_measurable_superset_of_null hN0
    have h_ae : ∀ᵐ x ∂massMeasure G_I H_I,
        ¬ (x.1 ∈ (massInterval G_I H_I : Set ℝ) ∧ realRestrict G_I x.1 ∈ N') :=
      ae_iff.mpr (by simpa only [Set.mem_ofPred_eq, not_not] using
        aemeasurable_null_preimage_of_ac hGH_I hAC_I hN'_meas hN'0)
    rw [← hlMI_map, hι_I.ae_map_iff] at h_ae
    filter_upwards [h_ae] with x hx
    have hxM : x.1 ∈ (massInterval G_I H_I : Set ℝ) := hM_eq ▸ x.2
    have hnot : realRestrict G_I x.1 ∉ N := fun hmem ↦ hx ⟨hxM, hNN' hmem⟩
    obtain ⟨t, ht, hGt⟩ := interior_subset ((mem_massInterval_iff G_I H_I x.1).mp hxM)
    have hmem_I : realRestrict G_I x.1 ∈ (I : Set ℝ) := by
      have : realRestrict G_I x.1 = t := by
        rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain (hMGI x.2), hGt]
      exact hdom_HI ▸ this ▸ ht
    by_contra hne; exact hnot ⟨hmem_I, Ne.symm hne⟩
  rw [← hlM_map, hι.ae_map_iff]
  filter_upwards [h_global', hrn_eq, hJ_null, hh_null] with x hx_gl hx_rn hx_J hx_hh
  have hG_eq : realRestrict G x.1 = realRestrict G_I x.1 := by
    have hr1 : G x.1 = rightVersion G x.1 := le_antisymm (le_rightVersion hG x.1)
      ((not_lt.mp fun h ↦ hx_J (Or.inl h)).trans (leftVersion_le hG x.1))
    have hr2 : G_I x.1 = rightVersion G_I x.1 := le_antisymm (le_rightVersion hG_I x.1)
      ((not_lt.mp fun h ↦ hx_J (Or.inr h)).trans (leftVersion_le hG_I x.1))
    rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain (hMG x.2),
      coe_realRestrict_of_mem_regularDomain (hMGI x.2), hr1]
    exact (rightVersion_leftGenInv_realExtend_eq hGH hI_conv hIH x.2).symm.trans hr2.symm
  dsimp [ι, ι_I] at hx_gl ⊢
  rw [← hx_rn, hx_gl, hx_hh, hG_eq]

private lemma ae_flat_and_notMem_M_null {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    (hAC_H : LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ)) :
    let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
    let S_strict := {t ∈ (I : Set ℝ) |
      Set.Subsingleton {s ∈ (I : Set ℝ) | realRestrict H s = realRestrict H t}}
    let h₀ := (I : Set ℝ).indicator (fun t ↦ ENNReal.ofReal (deriv (realRestrict H) t))
    (∀ᵐ t ∂volume, t ∈ (I : Set ℝ) → t ∉ S_strict → h₀ t = 0) ∧
      volume {t ∈ S_strict | realRestrict H t ∉ (M : Set ℝ)} = 0 ∧
      (∀ t ∈ S_strict, realRestrict H t ∈ (M : Set ℝ) →
        ¬ leftVersion G (realRestrict H t) < rightVersion G (realRestrict H t)) := by
  have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
  let S_strict := {t ∈ (I : Set ℝ) |
    Set.Subsingleton {s ∈ (I : Set ℝ) | realRestrict H s = realRestrict H t}}
  obtain ⟨hh₀_meas, hh₀_rep⟩ := deriv_indicator_spec hH hI_conv hIH hAC_H
  refine ⟨?_, ?_, ?_⟩
  · let V : Set ℝ :=
      {x : ℝ | ¬ Set.Subsingleton {s ∈ (I : Set ℝ) | realRestrict H s = x}}
    have hV_cnt : V.Countable := by
      have hsub_rat : V ⊆ realRestrict H '' ((↑) '' (Set.univ : Set ℚ)) := by
        intro x hx; change ¬ Set.Subsingleton {s ∈ (I : Set ℝ) | realRestrict H s = x} at hx
        rw [Set.not_subsingleton_iff] at hx
        obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := hx
        rcases hne.lt_or_gt with h12 | h21
        · obtain ⟨q, hsq1, hqs2⟩ := exists_rat_btwn h12
          have hqI : (q : ℝ) ∈ (I : Set ℝ) :=
            hI_conv.ordConnected.out hs₁.1 hs₂.1 ⟨hsq1.le, hqs2.le⟩
          have hHq := le_antisymm
            ((monotoneOn_realRestrict hH (hIH hqI) (hIH hs₂.1) hqs2.le).trans_eq hs₂.2)
            (hs₁.2.symm.trans_le (monotoneOn_realRestrict hH (hIH hs₁.1) (hIH hqI) hsq1.le))
          exact ⟨(q : ℝ), ⟨q, Set.mem_univ q, rfl⟩, hHq⟩
        · obtain ⟨q, hsq2, hqs1⟩ := exists_rat_btwn h21
          have hqI : (q : ℝ) ∈ (I : Set ℝ) :=
            hI_conv.ordConnected.out hs₂.1 hs₁.1 ⟨hsq2.le, hqs1.le⟩
          have hHq := le_antisymm
            ((monotoneOn_realRestrict hH (hIH hqI) (hIH hs₁.1) hqs1.le).trans_eq hs₁.2)
            (hs₂.2.symm.trans_le (monotoneOn_realRestrict hH (hIH hs₂.1) (hIH hqI) hsq2.le))
          exact ⟨(q : ℝ), ⟨q, Set.mem_univ q, rfl⟩, hHq⟩
      exact ((Set.countable_univ.image _).image _).mono hsub_rat
    filter_upwards [ae_zero_on_preimage_countable_of_lintegral_eq hH hI_conv hIH hh₀_meas
      hh₀_rep hV_cnt] with t ht htI htS
    exact ht htI fun hsub ↦ htS ⟨htI, hsub⟩
  · let a_end := (⨅ y : (I : Set ℝ), H y).toReal
    let b_end := (⨆ y : (I : Set ℝ), H y).toReal
    have h_sub : {t ∈ S_strict | realRestrict H t ∉ (M : Set ℝ)} ⊆
        (S_strict ∩ (realRestrict H ⁻¹' {a_end})) ∪
          (S_strict ∩ (realRestrict H ⁻¹' {b_end})) := by
      intro t ⟨htS, htM⟩
      change realRestrict H t ∉ interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) at htM
      rw [interior_preimage_open_convex_eq hGH hI_conv] at htM
      simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at htM
      have hlo : (⨅ y : (I : Set ℝ), H y) ≤ (realRestrict H t : EReal) :=
        (iInf_le (fun y : (I : Set ℝ) ↦ H y) ⟨t, htS.1⟩).trans_eq
          (coe_realRestrict_of_mem_regularDomain (hIH htS.1)).symm
      have hhi : (realRestrict H t : EReal) ≤ ⨆ y : (I : Set ℝ), H y :=
        (coe_realRestrict_of_mem_regularDomain (hIH htS.1)).trans_le
          (le_iSup (fun y : (I : Set ℝ) ↦ H y) ⟨t, htS.1⟩)
      rcases htM with h1 | h2
      · left; exact ⟨htS, by change realRestrict H t = a_end
                             rw [← EReal.toReal_coe (realRestrict H t), le_antisymm h1 hlo]⟩
      · right; exact ⟨htS, by change realRestrict H t = b_end
                              rw [← EReal.toReal_coe (realRestrict H t), le_antisymm hhi h2]⟩
    have hsub1 : (S_strict ∩ (realRestrict H ⁻¹' {a_end})).Subsingleton := fun _ ha _ hb ↦
      ha.1.2 ⟨ha.1.1, rfl⟩ ⟨hb.1.1, hb.2.trans ha.2.symm⟩
    have hsub2 : (S_strict ∩ (realRestrict H ⁻¹' {b_end})).Subsingleton := fun _ ha _ hb ↦
      ha.1.2 ⟨ha.1.1, rfl⟩ ⟨hb.1.1, hb.2.trans ha.2.symm⟩
    exact measure_mono_null h_sub (measure_union_null (hsub1.countable.measure_zero volume)
      (hsub2.countable.measure_zero volume))
  · intro t htS htM hJ
    have hcont := hAC_H.continuousOn I.isOpen
    let x := realRestrict H t
    change x ∈ interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) at htM
    rw [interior_preimage_open_convex_eq hGH hI_conv] at htM
    obtain ⟨⟨t₁, ht₁⟩, h₁⟩ := iInf_lt_iff.mp htM.1; obtain ⟨⟨t₂, ht₂⟩, h₂⟩ := lt_iSup_iff.mp htM.2
    have h1_eq := realRestrict_rightVersion_eq_of_continuousOn hH hIH hcont ht₁
    have h2_eq := realRestrict_rightVersion_eq_of_continuousOn hH hIH hcont ht₂
    have ht₁L : (t₁ : EReal) < leftVersion G x := lt_of_not_ge
      ((hGH.galois_le x t₁).not.mpr (not_le.mpr (by rw [← h1_eq.2.1]; exact h₁)))
    have hRt₂ : rightVersion G x < (t₂ : EReal) := lt_of_not_ge
      ((hGH.galois_le' t₂ x).not.mp (not_le.mpr (by rw [h2_eq.1]; exact h₂)))
    obtain ⟨s₁, hs₁L, hs₁R⟩ := EReal.lt_iff_exists_real_btwn.mp hJ
    obtain ⟨s₂, hs₁₂, hs₂R⟩ := EReal.lt_iff_exists_real_btwn.mp hs₁R
    have hs₁I : s₁ ∈ (I : Set ℝ) := hI_conv.ordConnected.out ht₁ ht₂
      ⟨EReal.coe_lt_coe_iff.mp (ht₁L.trans hs₁L) |>.le,
       EReal.coe_lt_coe_iff.mp ((hs₁₂.trans hs₂R).trans hRt₂) |>.le⟩
    have hs₂I : s₂ ∈ (I : Set ℝ) := hI_conv.ordConnected.out ht₁ ht₂
      ⟨EReal.coe_lt_coe_iff.mp ((ht₁L.trans hs₁L).trans hs₁₂) |>.le,
       EReal.coe_lt_coe_iff.mp (hs₂R.trans hRt₂) |>.le⟩
    have hs_eq : ∀ {s : ℝ}, s ∈ (I : Set ℝ) → leftVersion G x ≤ (s : EReal) →
        (s : EReal) ≤ rightVersion G x → realRestrict H s = x := fun {s} hsI hsL hsR ↦ by
      have hs_eq := realRestrict_rightVersion_eq_of_continuousOn hH hIH hcont hsI
      have hxs : (x : EReal) ≤ rightVersion H s := (hGH.galois_le x s).mp hsL
      have hsx : leftVersion H s ≤ (x : EReal) := (hGH.galois_le' s x).mpr hsR
      rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain (hIH hsI)]
      exact le_antisymm (hs_eq.1.symm.trans_le hsx) (hxs.trans_eq hs_eq.2.1.symm)
    have h_eq12 := htS.2 ⟨hs₁I, hs_eq hs₁I hs₁L.le (hs₁₂.trans hs₂R).le⟩
      ⟨hs₂I, hs_eq hs₂I (hs₁L.trans hs₁₂).le hs₂R.le⟩
    exact (EReal.coe_lt_coe_iff.mp hs₁₂).ne h_eq12

/-- **Reverse representative construction (AC case)**: when `G` is locally absolutely continuous
on `M = interior (G ⁻¹' ((↑) '' I))` and `H` is locally absolutely continuous on `I`, any
Radon–Nikodym representative `g` of `(assocMeasure G).rnDeriv (lebesgueOn I_G)` on `M`
yields a Radon–Nikodym density `h_rep(t) = (g(H(t)))⁻¹` off the flat intervals of `H` on `I`. -/
theorem exists_lintegral_eq_inv_comp_of_ac
    {G H : ℝ → EReal} (hGH : IsGenInvPair G H) {I : TopologicalSpace.Opens ℝ}
    (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    (hAC_H : LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ))
    (hAC_G : LocallyAbsolutelyContinuousOn (realRestrict G)
      (TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) : Set ℝ))
    {g : ℝ → ℝ≥0∞}
    (hg_ae : (fun x : ↥(regularDomain G) ↦ g x.1) =ᵐ[(lebesgueOn (regularDomain G)).restrict
      (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (TopologicalSpace.Opens.interior
        (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) : Set ℝ))]
      (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G))) :
    let h_rep : ℝ → ℝ≥0∞ := fun t ↦ @ite ℝ≥0∞
      (t ∈ (I : Set ℝ) ∧ Set.Subsingleton
        {s ∈ (I : Set ℝ) | realRestrict H s = realRestrict H t})
      (Classical.propDecidable _) (g (realRestrict H t))⁻¹ 0
    AEMeasurable h_rep (volume.restrict (I : Set ℝ)) ∧
      ∀ ⦃x y : ℝ⦄, x ∈ (I : Set ℝ) → y ∈ (I : Set ℝ) → x ≤ y →
        ENNReal.ofReal (realRestrict H y - realRestrict H x) = ∫⁻ t in Set.Ioc x y, h_rep t := by
  classical
  intro h_rep
  have hG := ((isGenInvPair_iff G H).mp hGH).1; have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
  let lM := (lebesgueOn (regularDomain G)).restrict (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (M : Set ℝ))
  let h₀ := (I : Set ℝ).indicator (fun t ↦ ENNReal.ofReal (deriv (realRestrict H) t))
  obtain ⟨hh₀_meas, hh₀_rep⟩ := deriv_indicator_spec hH hI_conv hIH hAC_H
  have hrn_inv := rnDeriv_assocMeasure_eq_inv_comp_of_locallyAbsolutelyContinuousOn
    hGH hI_conv hIH hAC_H hh₀_meas.aemeasurable hh₀_rep
  have hMG := interior_preimage_le_regularDomain (G := G) (I := I)
  have hMGs : (M : Set ℝ) ⊆ (regularDomain G : Set ℝ) := hMG
  let ι : ↥M → ↥(regularDomain G) := Set.inclusion hMGs
  have hι : MeasurableEmbedding ι := M.isOpen.measurableSet.measurableEmbedding_inclusion hMGs
  have hlM_map : (lebesgueOn M).map ι = (lebesgueOn (regularDomain G)).restrict
      (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (M : Set ℝ)) := map_inclusion_lebesgueOn hMG
  have h_eq_M : ∀ᵐ x : ℝ ∂(volume.restrict (M : Set ℝ)),
      g x = (h₀ (realRestrict G x))⁻¹ := by
    have h1 : ∀ᵐ x : ↥(regularDomain G) ∂lM, g x.1 = (h₀ (realRestrict G x.1))⁻¹ := by
      filter_upwards [hg_ae, hrn_inv] with x hx1 hx2; exact hx1.trans hx2
    dsimp [lM] at h1
    have h1' : ∀ᵐ x : ↥M ∂(lebesgueOn M), g (ι x).1 = (h₀ (realRestrict G (ι x).1))⁻¹ := by
      rw [← hlM_map] at h1; exact hι.ae_map_iff.mp h1
    rw [ae_restrict_iff' M.isOpen.measurableSet, ae_iff]
    rw [ae_iff, lebesgueOn_apply] at h1'
    have himg : ((↑) : ↥M → ℝ) '' {a : ↥M | ¬ g (ι a).1 = (h₀ (realRestrict G (ι a).1))⁻¹} =
        {x : ℝ | ¬ (x ∈ (M : Set ℝ) → g x = (h₀ (realRestrict G x))⁻¹)} := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, SetLike.mem_coe,
        not_imp, ι]
      exact ⟨fun ⟨_, haM, hna, hax⟩ ↦ ⟨hax ▸ haM, hax ▸ hna⟩,
        fun ⟨hxM, hnx⟩ ↦ ⟨x, hxM, hnx, rfl⟩⟩
    rwa [← himg]
  let N_x : Set ℝ := {x ∈ (M : Set ℝ) | g x ≠ (h₀ (realRestrict G x))⁻¹}
  have hNx0 : volume N_x = 0 := by
    rw [ae_restrict_iff' M.isOpen.measurableSet, ae_iff] at h_eq_M
    simpa [N_x, not_imp] using h_eq_M
  have hGNx0 : volume (realRestrict G '' N_x) = 0 :=
    (hasLuzinNPropertyOn_of_locallyAbsolutelyContinuousOn_open hAC_G) (fun _ h ↦ h.1) hNx0
  obtain ⟨hflat, hnotM, hnoJ⟩ := ae_flat_and_notMem_M_null hGH hI_conv hIH hAC_H
  have h_ae_eq : h_rep =ᵐ[volume.restrict (I : Set ℝ)] h₀ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' I.isOpen.measurableSet]
    filter_upwards [hflat, compl_mem_ae_iff.mpr hnotM, compl_mem_ae_iff.mpr hGNx0] with
      t ht_flat ht_notM ht_GNx htI
    by_cases htS : t ∈ (I : Set ℝ) ∧
        Set.Subsingleton {s ∈ (I : Set ℝ) | realRestrict H s = realRestrict H t}
    · have htM : realRestrict H t ∈ (M : Set ℝ) := by
        by_contra hnm; exact ht_notM ⟨htS, hnm⟩
      have hJ := hnoJ t htS htM
      have hcont := hAC_H.continuousOn I.isOpen
      have hH_eq := realRestrict_rightVersion_eq_of_continuousOn hH hIH hcont htI
      have hGH_eq : realRestrict G (realRestrict H t) = t := by
        have hHt : H t = (realRestrict H t : EReal) :=
          (coe_realRestrict_of_mem_regularDomain (hIH htI)).symm
        have hle_R := (hGH.galois_le' t (realRestrict H t)).mp (hH_eq.1.symm ▸ hHt.le)
        have hL_le := (hGH.galois_le (realRestrict H t) t).mpr (hH_eq.2.1.symm ▸ hHt.ge)
        have hrl : leftVersion G (realRestrict H t) = G (realRestrict H t) ∧
            G (realRestrict H t) = rightVersion G (realRestrict H t) :=
          ⟨le_antisymm (leftVersion_le hG _) ((le_rightVersion hG _).trans (not_lt.mp hJ)),
           le_antisymm (le_rightVersion hG _) ((not_lt.mp hJ).trans (leftVersion_le hG _))⟩
        rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain (hMG htM)]
        exact le_antisymm (hrl.1.symm.le.trans hL_le) (hle_R.trans hrl.2.symm.le)
      have hg_eq : g (realRestrict H t) = (h₀ (realRestrict G (realRestrict H t)))⁻¹ := by
        by_contra hne; exact ht_GNx ⟨realRestrict H t, ⟨htM, hne⟩, hGH_eq⟩
      dsimp [h_rep]; split_ifs
      rw [hg_eq, hGH_eq, inv_inv]
    · dsimp [h_rep]; split_ifs
      exact (ht_flat htI htS).symm
  refine ⟨hh₀_meas.aemeasurable.congr h_ae_eq.symm, fun x y hx hy hxy ↦ ?_⟩
  rw [hh₀_rep hx hy hxy]
  exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Set.Ioc_subset_Icc_self.trans (hI_conv.ordConnected.out hx hy)) h_ae_eq.symm)

/-- **Reverse representative construction (unconditional generalized-derivative representative)**:
for any generalized-inverse pair `(G, H)` and open convex `I ≤ regularDomain H` with
`realRestrict H` locally absolutely continuous on `I`, the canonical representative
`g_spec x = ENNReal.ofReal (deriv (realRestrict G) x)` at differentiable points (and `⊤`
elsewhere) agrees `lebesgueOn (regularDomain G)`-almost everywhere with
`(assocMeasure G).rnDeriv (lebesgueOn (regularDomain G))`, and
`t ↦ (g_spec (realRestrict H t))⁻¹` (zero on flat intervals of `H`) is a Radon–Nikodym density
for `H` on `I`. -/
theorem exists_lintegral_eq_inv_comp_deriv
    {G H : ℝ → EReal} (hGH : IsGenInvPair G H) {I : TopologicalSpace.Opens ℝ}
    (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    (hAC_H : LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ)) :
    let g_spec : ℝ → ℝ≥0∞ := fun x ↦ @ite ℝ≥0∞ (DifferentiableAt ℝ (realRestrict G) x)
      (Classical.propDecidable _) (ENNReal.ofReal (deriv (realRestrict G) x)) ⊤
    let h_rep : ℝ → ℝ≥0∞ := fun t ↦ @ite ℝ≥0∞
      (t ∈ (I : Set ℝ) ∧ Set.Subsingleton
        {s ∈ (I : Set ℝ) | realRestrict H s = realRestrict H t})
      (Classical.propDecidable _) (g_spec (realRestrict H t))⁻¹ 0
    (fun x : ↥(regularDomain G) ↦ g_spec x.1) =ᵐ[lebesgueOn (regularDomain G)]
        (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) ∧
      AEMeasurable h_rep (volume.restrict (I : Set ℝ)) ∧
      ∀ ⦃x y : ℝ⦄, x ∈ (I : Set ℝ) → y ∈ (I : Set ℝ) → x ≤ y →
        ENNReal.ofReal (realRestrict H y - realRestrict H x) = ∫⁻ t in Set.Ioc x y, h_rep t := by
  classical
  intro g_spec h_rep
  have hG := ((isGenInvPair_iff G H).mp hGH).1; have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let lG := lebesgueOn (regularDomain G); let μG := assocMeasure G
  have hg_spec_ae : (fun x : ↥(regularDomain G) ↦ g_spec x.1) =ᵐ[lG] μG.rnDeriv lG := by
    have hd_ae := ae_hasDerivAt_toReal_rnDeriv_realRestrict hG
    have hd_sub : ∀ᵐ x : ↥(regularDomain G) ∂lG,
        HasDerivAt (realRestrict G) ((μG.rnDeriv lG x).toReal) x.1 := by
      have hd_null : lG {x : ↥(regularDomain G) | ¬ HasDerivAt (realRestrict G)
          (Function.extend ((↑) : ↥(regularDomain G) → ℝ)
            (fun w ↦ (μG.rnDeriv lG w).toReal) 0 x.1) x.1} = 0 := by
        dsimp [lG]; rw [lebesgueOn_apply]
        refine measure_mono_null ?_ (ae_iff.mp hd_ae)
        rintro _ ⟨x, hx, rfl⟩; simp only [Set.mem_ofPred_eq, not_imp]; exact ⟨x.2, hx⟩
      filter_upwards [ae_iff.mpr hd_null] with x hx
      simpa only [Subtype.val_injective.extend_apply] using hx
    have hlt := Measure.rnDeriv_lt_top μG lG
    filter_upwards [hd_sub, hlt] with x hx htop
    dsimp [g_spec]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hx.differentiableAt).elim, hx.deriv,
      ENNReal.ofReal_toReal htop.ne]
  let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
  let h₀ := (I : Set ℝ).indicator (fun t ↦ ENNReal.ofReal (deriv (realRestrict H) t))
  obtain ⟨hh₀_meas, hh₀_rep⟩ := deriv_indicator_spec hH hI_conv hIH hAC_H
  obtain ⟨hflat, hnotM, hnoJ⟩ := ae_flat_and_notMem_M_null hGH hI_conv hIH hAC_H
  have hdiff_H : ∀ᵐ t ∂volume, t ∈ (I : Set ℝ) → DifferentiableAt ℝ (realRestrict H) t := by
    have hrat : ∀ p q : ℚ, (p : ℝ) ≤ q → Set.Icc (p : ℝ) q ⊆ (I : Set ℝ) →
        ∀ᵐ t ∂volume, t ∈ Set.Ioo (p : ℝ) q → DifferentiableAt ℝ (realRestrict H) t := by
      intro p q hpq hsub
      have hACpq := (locallyAbsolutelyContinuousOn_iff.mp hAC_H) hpq hsub
      filter_upwards [hACpq.ae_differentiableAt] with t ht htI
      exact ht (by rw [uIcc_of_le hpq]; exact Set.Ioo_subset_Icc_self htI)
    have hae_rat : ∀ᵐ t ∂volume, ∀ p q : ℚ, (p : ℝ) ≤ q → Set.Icc (p : ℝ) q ⊆ (I : Set ℝ) →
        t ∈ Set.Ioo (p : ℝ) q → DifferentiableAt ℝ (realRestrict H) t := by
      simp_rw [ae_all_iff]; exact fun p q hpq hsub ↦ hrat p q hpq hsub
    filter_upwards [hae_rat] with t ht htI
    obtain ⟨p, q, hpx, hxq, hsub⟩ := exists_rat_Ioo_subset_of_mem htI
    exact ht p q (hpx.le.trans hxq.le) hsub ⟨hpx, hxq⟩
  have hMG := interior_preimage_le_regularDomain (G := G) (I := I)
  have h_comp_M : ∀ {y : ℝ}, y ∈ (M : Set ℝ) →
      realRestrict G y ∈ (I : Set ℝ) ∧ realRestrict H (realRestrict G y) = y := fun {y} hyM ↦ by
    obtain ⟨s, hsI, hGs⟩ := interior_subset hyM
    have hs_eq : realRestrict G y = s := by
      rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain (hMG hyM), hGs]
    refine ⟨hs_eq ▸ hsI, ?_⟩
    have hL : (y : EReal) ≤ rightVersion H s :=
      (hGH.galois_le y s).mp ((leftVersion_le hG y).trans hGs.symm.le)
    have hR : leftVersion H s ≤ (y : EReal) :=
      (hGH.galois_le' s y).mpr (hGs.le.trans (le_rightVersion hG y))
    have hs_ver :=
      realRestrict_rightVersion_eq_of_continuousOn hH hIH (hAC_H.continuousOn I.isOpen) hsI
    rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain (hIH (hs_eq ▸ hsI)), hs_eq]
    exact le_antisymm (hs_ver.1.symm.trans_le hR) (hL.trans_eq hs_ver.2.1.symm)
  have h_ae_eq : h_rep =ᵐ[volume.restrict (I : Set ℝ)] h₀ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' I.isOpen.measurableSet]
    filter_upwards [hflat, compl_mem_ae_iff.mpr hnotM, hdiff_H] with t ht_flat ht_notM ht_diff htI
    by_cases htS : t ∈ (I : Set ℝ) ∧
        Set.Subsingleton {s ∈ (I : Set ℝ) | realRestrict H s = realRestrict H t}
    · have htM : realRestrict H t ∈ (M : Set ℝ) := by
        by_contra hnm; exact ht_notM ⟨htS, hnm⟩
      have hJ := hnoJ t htS htM
      have hcont := hAC_H.continuousOn I.isOpen
      have hH_eq := realRestrict_rightVersion_eq_of_continuousOn hH hIH hcont htI
      let x₀ := realRestrict H t
      have hGx₀ : realRestrict G x₀ = t := by
        have hHt : H t = (x₀ : EReal) := (coe_realRestrict_of_mem_regularDomain (hIH htI)).symm
        have hle_R := (hGH.galois_le' t x₀).mp (hH_eq.1.symm ▸ hHt.le)
        have hL_le := (hGH.galois_le x₀ t).mpr (hH_eq.2.1.symm ▸ hHt.ge)
        have hrl : leftVersion G x₀ = G x₀ ∧ G x₀ = rightVersion G x₀ :=
          ⟨le_antisymm (leftVersion_le hG _) ((le_rightVersion hG _).trans (not_lt.mp hJ)),
           le_antisymm (le_rightVersion hG _) ((not_lt.mp hJ).trans (leftVersion_le hG _))⟩
        rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain (hMG htM)]
        exact le_antisymm (hrl.1.symm.le.trans hL_le) (hle_R.trans hrl.2.symm.le)
      have ha_nn : 0 ≤ deriv (realRestrict H) t := deriv_nonneg_of_monotoneOn_isOpen
        (fun _ ha _ hb hab ↦ monotoneOn_realRestrict hH (hIH ha) (hIH hb) hab) htI
      have hdH : HasDerivAt (realRestrict H) (deriv (realRestrict H) t) t :=
        (ht_diff htI).hasDerivAt
      dsimp [h_rep, h₀]; split_ifs
      rw [Set.indicator_of_mem htI]
      rcases ha_nn.eq_or_lt with ha0 | ha_pos
      · rw [← ha0] at hdH
        have hnot_diff : ¬ DifferentiableAt ℝ (realRestrict G) x₀ := by
          intro hdiff_G
          have hslope_G : Tendsto (fun z ↦ (realRestrict G z - realRestrict G x₀) / (z - x₀))
              (𝓝[>] x₀) (𝓝 (deriv (realRestrict G) x₀)) :=
            ((hasDerivAt_iff_tendsto_slope.mp hdiff_G.hasDerivAt).mono_left
              (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy)).congr fun _ ↦ by rw [slope_def_field]
          let z : ℝ → ℝ := fun s ↦ x₀ + 2 * (realRestrict H s - x₀)
          obtain ⟨_, v, _, htv, _, hv⟩ := exists_lt_gt_mem_of_isOpen I.isOpen htI
          have hz_tend : Tendsto z (𝓝[>] t) (𝓝[>] x₀) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have hc : Tendsto (fun s ↦ x₀ + 2 * (realRestrict H s - x₀)) (𝓝 t)
                  (𝓝 (x₀ + 2 * (realRestrict H t - x₀))) :=
                continuousAt_const.add
                  (continuousAt_const.mul (hdH.continuousAt.sub continuousAt_const))
              simpa [z, x₀] using hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))
            · filter_upwards [Ioo_mem_nhdsGT htv] with s hs
              have hsI := hI_conv.ordConnected.out htI hv ⟨hs.1.le, hs.2.le⟩
              have hlt_x₀ : x₀ < realRestrict H s := lt_of_le_of_ne
                (monotoneOn_realRestrict hH (hIH htI) (hIH hsI) hs.1.le) fun heq ↦
                hs.1.ne (htS.2 ⟨hsI, heq.symm⟩ ⟨htI, rfl⟩).symm
              change x₀ < z s; dsimp [z]; linarith
          have hcomp := hslope_G.comp hz_tend
          have hbound : ∀ᶠ s in 𝓝[>] t,
              (1 / 2 : ℝ) * ((realRestrict H s - x₀) / (s - t))⁻¹ ≤
                (realRestrict G (z s) - realRestrict G x₀) / (z s - x₀) := by
            filter_upwards [Ioo_mem_nhdsGT htv,
              hz_tend (nhdsWithin_le_nhds (M.isOpen.mem_nhds htM))] with s hs hzM
            have hsI := hI_conv.ordConnected.out htI hv ⟨hs.1.le, hs.2.le⟩
            have hlt_x₀ : x₀ < realRestrict H s := lt_of_le_of_ne
              (monotoneOn_realRestrict hH (hIH htI) (hIH hsI) hs.1.le) fun heq ↦
              hs.1.ne (htS.2 ⟨hsI, heq.symm⟩ ⟨htI, rfl⟩).symm
            have hz_gt : realRestrict H s < z s := by dsimp [z]; linarith
            have h_s_le : (s : EReal) ≤ rightVersion G (realRestrict H s) := by
              have hHs_eq := realRestrict_rightVersion_eq_of_continuousOn hH hIH hcont hsI
              exact (hGH.galois_le' s (realRestrict H s)).mp
                (hHs_eq.1.trans_le (coe_realRestrict_of_mem_regularDomain (hIH hsI)).symm.le)
            have hs_le_Gz : s ≤ realRestrict G (z s) := by
              rw [← EReal.coe_le_coe_iff, coe_realRestrict_of_mem_regularDomain (hMG hzM)]
              exact h_s_le.trans (rightVersion_le_of_lt hz_gt)
            have hz_sub : z s - x₀ = 2 * (realRestrict H s - x₀) := by dsimp [z]; ring
            have _hpos1 : 0 < realRestrict H s - x₀ := sub_pos.mpr hlt_x₀
            have hpos2 : 0 < s - t := sub_pos.mpr hs.1
            rw [hGx₀, hz_sub, inv_div]
            have heq_lhs : (1 / 2 : ℝ) * ((s - t) / (realRestrict H s - x₀)) =
                (s - t) / (2 * (realRestrict H s - x₀)) := by field_simp
            rw [heq_lhs]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h_slope_H0 : Tendsto (fun s ↦ (realRestrict H s - x₀) / (s - t))
              (𝓝[>] t) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · exact ((hasDerivAt_iff_tendsto_slope.mp hdH).mono_left
                (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy)).congr fun _ ↦ by rw [slope_def_field]
            · filter_upwards [Ioo_mem_nhdsGT htv] with s hs
              have hsI := hI_conv.ordConnected.out htI hv ⟨hs.1.le, hs.2.le⟩
              have hlt_x₀ : x₀ < realRestrict H s := lt_of_le_of_ne
                (monotoneOn_realRestrict hH (hIH htI) (hIH hsI) hs.1.le) fun heq ↦
                hs.1.ne (htS.2 ⟨hsI, heq.symm⟩ ⟨htI, rfl⟩).symm
              exact div_pos (sub_pos.mpr hlt_x₀) (sub_pos.mpr hs.1)
          have h_atTop : Tendsto (fun s ↦ (1 / 2 : ℝ) * ((realRestrict H s - x₀) / (s - t))⁻¹)
              (𝓝[>] t) atTop :=
            Filter.Tendsto.const_mul_atTop (by norm_num)
              (tendsto_inv_nhdsGT_zero.comp h_slope_H0)
          exact not_tendsto_atTop_of_tendsto_nhds hcomp
            (tendsto_atTop_mono' _ hbound h_atTop)
        dsimp [g_spec]
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot_diff h).elim, ENNReal.inv_top, ← ha0,
          ENNReal.ofReal_zero]
      · have hGd : HasDerivAt (realRestrict G) (deriv (realRestrict H) t)⁻¹ x₀ := by
          have hG_cont : ContinuousAt (realRestrict G) x₀ := by
            have hrl : leftVersion G x₀ = G x₀ ∧ G x₀ = rightVersion G x₀ :=
              ⟨le_antisymm (leftVersion_le hG _) ((le_rightVersion hG _).trans (not_lt.mp hJ)),
               le_antisymm (le_rightVersion hG _) ((not_lt.mp hJ).trans (leftVersion_le hG _))⟩
            have hL : Tendsto (realRestrict G) (𝓝[<] x₀) (𝓝 (realRestrict G x₀)) := by
              have h1 := tendsto_nhdsLT_realRestrict hG (hMG htM)
              rwa [show realRestrict (leftVersion G) x₀ = realRestrict G x₀ by
                rw [realRestrict_apply, realRestrict_apply, hrl.1]] at h1
            have hR : Tendsto (realRestrict G) (𝓝[>] x₀) (𝓝 (realRestrict G x₀)) := by
              have h1 := tendsto_nhdsGT_realRestrict hG (hMG htM)
              rwa [show realRestrict (rightVersion G) x₀ = realRestrict G x₀ by
                rw [realRestrict_apply, realRestrict_apply, ← hrl.2]] at h1
            have hLR : ContinuousWithinAt (realRestrict G) (Set.Iio x₀ ∪ Set.Ioi x₀) x₀ := by
              rw [ContinuousWithinAt, nhdsWithin_union]; exact hL.sup hR
            rw [Set.Iio_union_Ioi, continuousWithinAt_compl_self] at hLR
            exact hLR
          have h_in_M : ∀ᶠ y in 𝓝[≠] x₀, y ∈ (M : Set ℝ) :=
            nhdsWithin_le_nhds (M.isOpen.mem_nhds htM)
          have h_s_tend : Tendsto (fun y ↦ realRestrict G y) (𝓝[≠] x₀) (𝓝[≠] t) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨hGx₀ ▸ hG_cont.tendsto.mono_left nhdsWithin_le_nhds,
              ?_⟩
            filter_upwards [self_mem_nhdsWithin, h_in_M] with y (hy : y ≠ x₀) hyM hEq
            have hy_eq := (h_comp_M hyM).2
            rw [hEq] at hy_eq; exact hy hy_eq.symm
          have hcomp := ((hasDerivAt_iff_tendsto_slope.mp hdH).inv₀ ha_pos.ne').comp h_s_tend
          have hslope_inv : Tendsto (fun y ↦ (realRestrict G y - t) / (y - x₀))
              (𝓝[≠] x₀) (𝓝 (deriv (realRestrict H) t)⁻¹) := by
            refine hcomp.congr' ?_
            filter_upwards [h_in_M] with y hyM
            have hy_eq := (h_comp_M hyM).2
            simp [slope_def_field, hy_eq, x₀]
          rw [hasDerivAt_iff_tendsto_slope]
          refine hslope_inv.congr' ?_
          filter_upwards with y; simp [slope_def_field, hGx₀]
        dsimp [g_spec]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hGd.differentiableAt).elim, hGd.deriv,
          ENNReal.ofReal_inv_of_pos ha_pos, inv_inv]
    · dsimp [h_rep, h₀]; split_ifs
      exact (ht_flat htI htS).symm
  refine ⟨hg_spec_ae, hh₀_meas.aemeasurable.congr h_ae_eq.symm, fun x y hx hy hxy ↦ ?_⟩
  rw [hh₀_rep hx hy hxy]
  exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Set.Ioc_subset_Icc_self.trans (hI_conv.ordConnected.out hx hy)) h_ae_eq.symm)

end InverseFunctionRule

/-! ### Non-vacuity and sharpness examples -/

section Examples

-- Non-vacuity example: for `G = realExtend (Set.Ioo 0 1) id` and `H t = min (max t 0) 1`.
example :
    let G : ℝ → EReal := realExtend (Set.Ioo (0 : ℝ) 1) id
    let H : ℝ → EReal := fun t ↦ ((min (max t (0 : ℝ)) 1 : ℝ) : EReal)
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    IsGenInvPair G H ∧
      LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ) ∧
      LocallyAbsolutelyContinuousOn (realRestrict G) (regularDomain G : Set ℝ) ∧
      assocMeasure G ≪ lebesgueOn (regularDomain G) ∧
      lebesgueOn (regularDomain G) ≪ assocMeasure G ∧
      (∀ᵐ x ∂(massMeasure G H),
        (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x = 1) ∧
      (∀ ⦃x y : ℝ⦄, x ∈ (I : Set ℝ) → y ∈ (I : Set ℝ) → x ≤ y →
        ENNReal.ofReal (realRestrict H y - realRestrict H x) =
          ∫⁻ _ in Set.Ioc x y, (1 : ℝ≥0∞)) := by
  intro G H I
  have hG : Monotone G := monotone_realExtend (convex_Ioo 0 1) fun _ _ _ _ h ↦ h
  have hHm : Monotone H := fun _ _ hst ↦
    EReal.coe_le_coe_iff.mpr (min_le_min_right 1 (max_le_max_right 0 hst))
  have hl_eq : leftGenInv G = H := by
    ext t; refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) ?_
    · obtain ⟨y, hHy, hy⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      obtain ⟨z, htz, hzy⟩ := exists_between (EReal.coe_lt_coe_iff.mp hHy)
      have hz0 : 0 < z := (le_min (le_max_right t 0) zero_le_one).trans_lt htz
      have htGz : (t : EReal) ≤ G z := by
        by_cases hz1 : z < 1
        · have htz' : max t 0 < z := lt_of_not_ge fun h ↦ htz.not_ge (le_min h hz1.le)
          rw [show G z = (z : EReal) from realExtend_of_mem _ _ ⟨hz0, hz1⟩,
            EReal.coe_le_coe_iff]; exact (le_max_left t 0).trans htz'.le
        · rw [show G z = ⊤ from realExtend_of_notMem_exists_lt _ _ (fun h ↦ hz1 h.2)
            ⟨1 / 2, by norm_num, by linarith⟩]; exact le_top
      exact hy.not_ge ((leftGenInv_apply G t ▸ sInf_le (mem_image_of_mem ((↑) : ℝ → EReal)
        htGz)).trans (EReal.coe_le_coe_iff.mpr hzy.le))
    · rw [leftGenInv_apply, le_sInf_iff]; rintro _ ⟨x, hx, rfl⟩
      dsimp only [Set.mem_ofPred_eq] at hx; by_cases hx0 : x ≤ 0
      · rw [show G x = ⊥ from realExtend_of_notMem_forall_le (Set.Ioo 0 1) id
          (fun h ↦ hx0.not_gt h.1) (fun w hw ↦ hx0.trans hw.1.le)] at hx; simp at hx
      · by_cases hx1 : x < 1
        · rw [show G x = (x : EReal) from realExtend_of_mem _ _ ⟨lt_of_not_ge hx0, hx1⟩] at hx
          exact EReal.coe_le_coe_iff.mpr
            (min_le_of_left_le (max_le (EReal.coe_le_coe_iff.mp hx) (not_le.mp hx0).le))
        · exact EReal.coe_le_coe_iff.mpr ((min_le_right _ _).trans (not_lt.mp hx1))
  have hGH : IsGenInvPair G H := (isGenInvPair_iff G H).mpr
    ⟨hG, hHm, hl_eq.le, hl_eq ▸ leftGenInv_le_rightGenInv⟩
  have hdomG : (regularDomain G : Set ℝ) = Set.Ioo 0 1 := regularDomain_realExtend isOpen_Ioo id
  have hdomH : (regularDomain H : Set ℝ) = Set.univ := by
    rw [coe_regularDomain, show H ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.univ from
      eq_univ_of_forall fun t ↦ ⟨min (max t 0) 1, rfl⟩, interior_univ]
  have hMG : (massInterval G H : Set ℝ) = Set.Ioo 0 1 := by
    rw [coe_massInterval, hdomH, Set.image_univ, ← coe_regularDomain, hdomG]
  have hassoc : assocMeasure G = lebesgueOn (regularDomain G) := by
    refine ext_of_Ioc_opens (convex_regularDomain hG) _ _ fun a b _ ↦ ?_
    have hGr : ∀ x ∈ (regularDomain G : Set ℝ), realRestrict (rightVersion G) x = x := fun x hx ↦ by
      have hgt := tendsto_nhdsGT_realRestrict hG hx
      have hcongr : realRestrict G =ᶠ[𝓝[>] x] id := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hdomG ▸ hx))] with y hy
        exact realRestrict_realExtend id hy
      exact tendsto_nhds_unique hgt (continuousWithinAt_id.tendsto.congr' hcongr.symm)
    rw [assocMeasure_Ioc hG, lebesgueOn_Ioc (convex_regularDomain hG), hGr a.1 a.2, hGr b.1 b.2]
  have hmass : massMeasure G H = lebesgueOn (regularDomain G) := by
    rw [massMeasure_def, show ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (massInterval G H : Set ℝ) =
      Set.univ from Set.eq_univ_of_forall fun x ↦ by rw [hMG, ← hdomG]; exact x.2,
      Measure.restrict_univ]
  have hAC_H : LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ) := by
    have hEq : Set.EqOn (realRestrict H) id (I : Set ℝ) := fun t ht ↦ by
      have htH : t ∈ (regularDomain H : Set ℝ) := by rw [hdomH]; trivial
      rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain htH]
      simp [H, max_eq_left ht.1.le, min_eq_left ht.2.le]
    rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
    exact (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).congr
      fun t ht ↦ (hEq (hsub (uIcc_of_le hab ▸ ht))).symm
  have hAC_G : LocallyAbsolutelyContinuousOn (realRestrict G) (regularDomain G : Set ℝ) := by
    rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
    refine (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).congr fun t ht ↦ ?_
    have htG : t ∈ (regularDomain G : Set ℝ) := hsub (uIcc_of_le hab ▸ ht)
    have htI : t ∈ Set.Ioo (0 : ℝ) 1 := hdomG ▸ htG
    rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain htG]
    exact (realExtend_of_mem _ _ htI).symm
  have h_rn : ∀ᵐ x ∂(massMeasure G H),
      (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x = 1 := by
    have := sigmaCompactSpace_opens (regularDomain G)
    rw [hassoc, hmass]
    exact Measure.rnDeriv_self (lebesgueOn (regularDomain G))
  refine ⟨hGH, hAC_H, hAC_G, hassoc ▸ Measure.AbsolutelyContinuous.rfl,
    hassoc ▸ Measure.AbsolutelyContinuous.rfl, h_rn, fun x y hx hy _hxy ↦ ?_⟩
  have hHx : realRestrict H x = x := by
    have hxH : x ∈ (regularDomain H : Set ℝ) := by rw [hdomH]; trivial
    rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain hxH]
    simp [H, max_eq_left hx.1.le, min_eq_left hx.2.le]
  have hHy : realRestrict H y = y := by
    have hyH : y ∈ (regularDomain H : Set ℝ) := by rw [hdomH]; trivial
    rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain hyH]
    simp [H, max_eq_left hy.1.le, min_eq_left hy.2.le]
  rw [hHx, hHy, setLIntegral_const, Real.volume_Ioc, one_mul]

-- Separation example: `TauCeti.cantorFunction` fails `LocallyAbsolutelyContinuousOn`.
example :
    let H : ℝ → EReal := fun t ↦ (TauCeti.cantorFunction t : EReal)
    let G : ℝ → EReal := leftGenInv H
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    IsGenInvPair G H ∧
      Continuous (realRestrict H) ∧
      Monotone (realRestrict H) ∧
      (regularDomain H : Set ℝ) = Set.univ ∧
      (massInterval G H : Set ℝ) = Set.Ioo (0 : ℝ) 1 ∧
      ¬ HasLuzinNPropertyOn (realRestrict H) (Set.Icc (0 : ℝ) 1) ∧
      ¬ LocallyAbsolutelyContinuousOn (realRestrict H) Set.univ ∧
      ¬ LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ) ∧
      assocMeasure G ⟂ₘ lebesgueOn (regularDomain G) ∧
      (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) =ᵐ[lebesgueOn (regularDomain G)] 0 ∧
      ¬ (massMeasure G H ≪ assocMeasure G) ∧
      ¬ (∀ᵐ x ∂(massMeasure G H),
        0 < (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x) := by
  intro H G I
  have hH_mono : Monotone H := fun _ _ hxy ↦
    EReal.coe_le_coe_iff.mpr (TauCeti.monotone_cantorFunction hxy)
  have hGH : IsGenInvPair G H := ((isGenInvPair_iff _ _).mpr
    ⟨hH_mono, monotone_leftGenInv _, le_rfl, leftGenInv_le_rightGenInv⟩).symm
  have hdomH : (regularDomain H : Set ℝ) = Set.univ := by
    rw [coe_regularDomain, show H ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.univ from
      Set.eq_univ_of_forall fun t ↦ ⟨TauCeti.cantorFunction t, rfl⟩, interior_univ]
  have h_real : realRestrict H = TauCeti.cantorFunction := by
    ext t
    have ht : t ∈ (regularDomain H : Set ℝ) := hdomH ▸ Set.mem_univ t
    rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain ht]
  have hM : (massInterval G H : Set ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext x; rw [massInterval_eq_of_isGenInvPair hGH]
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    have hinf : (⨅ y : (regularDomain H : Set ℝ), H y) = (0 : EReal) := by
      refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
      · exact (iInf_le _ ⟨0, hdomH ▸ Set.mem_univ 0⟩).trans_eq (by simp [H])
      · have h0 : TauCeti.cantorFunction y.1 ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← TauCeti.range_cantorFunction]; exact ⟨y.1, rfl⟩
        exact EReal.coe_le_coe_iff.mpr h0.1
    have hsup : (⨆ y : (regularDomain H : Set ℝ), H y) = (1 : EReal) := by
      refine le_antisymm (iSup_le fun y ↦ ?_) ?_
      · have h1 : TauCeti.cantorFunction y.1 ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← TauCeti.range_cantorFunction]; exact ⟨y.1, rfl⟩
        exact EReal.coe_le_coe_iff.mpr h1.2
      · exact (by simp [H] : (1 : EReal) =
          H (1 : ℝ)).trans_le (le_iSup (fun y : (regularDomain H : Set ℝ) ↦ H y)
            ⟨1, hdomH ▸ Set.mem_univ 1⟩)
    rw [hinf, hsup, ← EReal.coe_zero, ← EReal.coe_one, EReal.coe_lt_coe_iff,
      EReal.coe_lt_coe_iff]
  have h_not_lac_I : ¬ LocallyAbsolutelyContinuousOn (realRestrict H) (I : Set ℝ) := by
    intro hAC
    have hc0 : Tendsto TauCeti.cantorFunction (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa [TauCeti.cantorFunction_zero] using
        (TauCeti.continuous_cantorFunction.tendsto 0).mono_left nhdsWithin_le_nhds
    have hc1 : Tendsto TauCeti.cantorFunction (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
      simpa [TauCeti.cantorFunction_one] using
        (TauCeti.continuous_cantorFunction.tendsto 1).mono_left nhdsWithin_le_nhds
    obtain ⟨a, ha_lt, ha0, ha_half⟩ :=
      ((hc0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    obtain ⟨b, hb_gt, hb_half, hb1⟩ :=
      ((hc1.eventually (Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))).and
        (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
    have hab : a ≤ b := by linarith
    have hsub : Set.Icc a b ⊆ (I : Set ℝ) := fun t ht ↦ ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩
    have hAC_ab := (locallyAbsolutelyContinuousOn_iff.mp hAC) hab hsub
    rw [h_real] at hAC_ab
    have hint := hAC_ab.integral_deriv_eq_sub
    have h_zero : ∫ t in a..b, deriv TauCeti.cantorFunction t = 0 := by
      rw [intervalIntegral.integral_congr_ae (by
        filter_upwards [TauCeti.ae_hasDerivAt_cantorFunction] with t ht _
        exact ht.deriv), intervalIntegral.integral_zero]
    linarith
  have h_not_lac_univ : ¬ LocallyAbsolutelyContinuousOn (realRestrict H) Set.univ := fun hAC ↦
    TauCeti.not_absolutelyContinuousOnInterval_cantorFunction
      (h_real ▸ (locallyAbsolutelyContinuousOn_iff.mp hAC) zero_le_one (Set.subset_univ _))
  have h_sing : assocMeasure G ⟂ₘ lebesgueOn (regularDomain G) := by
    let S_atom : Set ℝ := TauCeti.cantorFunction '' ((↑) '' (Set.univ : Set ℚ))
    have hS_cnt : S_atom.Countable := (Set.countable_univ.image _).image _
    let E : Set ↥(regularDomain G) := ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' S_atom
    have hE_meas : MeasurableSet E := hS_cnt.measurableSet.preimage measurable_subtype_coe
    have hlE : (lebesgueOn (regularDomain G)) E = 0 := by
      rw [lebesgueOn_apply]
      exact measure_mono_null (Set.image_preimage_subset _ S_atom) (hS_cnt.measure_zero volume)
    have hμEc : assocMeasure G Eᶜ = 0 := by
      rw [← pushforwardSub_massMeasure_eq_assocMeasure hGH,
        pushforwardSub_apply (measurable_realRestrict_coe hH_mono) (massMeasure H G) hE_meas.compl,
        massMeasure_apply]
      have h_sub_cantor : ((↑) : ↥(regularDomain H) → ℝ) ''
          ((fun t : ↥(regularDomain H) ↦ realRestrict H t.1) ⁻¹'
            (((↑) : ↥(regularDomain G) → ℝ) '' Eᶜ)) ∩ (massInterval H G : Set ℝ) ⊆
          cantorSet := by
        rintro t ⟨⟨⟨t', ht'⟩, ⟨x, hxEc, htx⟩, rfl⟩, _⟩
        by_contra hnot
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
          (TauCeti.cantorFunction_eventuallyEq_of_notMem hnot)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t' < t' + ε by linarith)
        have hq_eq : TauCeti.cantorFunction q = TauCeti.cantorFunction t' :=
          hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
        apply hxEc
        change x.1 ∈ S_atom
        dsimp only at htx; rw [htx, h_real]; exact ⟨(q : ℝ), ⟨q, Set.mem_univ q, rfl⟩, hq_eq⟩
      exact measure_mono_null h_sub_cantor TauCeti.volume_cantorSet
    exact ⟨Eᶜ, hE_meas.compl, hμEc, by simpa using hlE⟩
  have hrn0 : (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) =ᵐ[
      lebesgueOn (regularDomain G)] 0 := by
    have := sigmaCompactSpace_opens (regularDomain G)
    exact (Measure.rnDeriv_eq_zero _ _).mpr h_sing
  have htop_le : (⊤ : TopologicalSpace.Opens ℝ) ≤ regularDomain H := by
    intro t _; change t ∈ (regularDomain H : Set ℝ); rw [hdomH]; trivial
  have hT := tfae_locallyAbsolutelyContinuousOn_realRestrict_of_isGenInvPair hGH convex_univ htop_le
  dsimp only at hT
  have hM_top : TopologicalSpace.Opens.interior
      (G ⁻¹' (((↑) : ℝ → EReal) '' ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))) =
      massInterval G H := by
    have hH_top : realExtend ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) (realRestrict H) = H := by
      ext t; change realExtend Set.univ (realRestrict H) t = H t
      rw [realExtend_of_mem _ _ (Set.mem_univ t), h_real]
    rw [massInterval_realExtend_eq hGH convex_univ htop_le, hH_top]
  have h_not_ac : ¬ (massMeasure G H ≪ assocMeasure G) := fun hac ↦ by
    rw [massMeasure_def, ← hM_top] at hac
    exact h_not_lac_univ ((hT.out 3 1).mp hac)
  have h_not_pos : ¬ (∀ᵐ x ∂(massMeasure G H),
      0 < (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G)) x) := fun hpos ↦ by
    rw [massMeasure_def, ← hM_top] at hpos
    exact h_not_lac_univ ((hT.out 2 1).mp hpos)
  exact ⟨hGH, h_real ▸ TauCeti.continuous_cantorFunction, h_real ▸ TauCeti.monotone_cantorFunction,
    hdomH, hM, h_real ▸ not_hasLuzinNPropertyOn_cantorFunction_Icc, h_not_lac_univ, h_not_lac_I,
    h_sing, hrn0, h_not_ac, h_not_pos⟩

end Examples

end PaperLib.MeasureTheory
