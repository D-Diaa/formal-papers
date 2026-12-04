module

public import PaperLib.MeasureTheory.Function.GeneralizedInverse.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Stieltjes
import TauCeti.MeasureTheory.Measure.Support

/-!
# Associated Measures, Distribution Functions, Mass Measures, and Supports

Measure-theoretic infrastructure for extended-real monotone functions `G : ℝ → EReal` and
generalized-inverse pairs `(G, H)` on open convex domains `U : TopologicalSpace.Opens ℝ`:

* Subtype order/topology theorems on open convex subsets (`orderTopology_opens`,
  `compactIccSpace_opens`, `denselyOrdered_opens`, `sigmaCompactSpace_opens`,
  `noMinOrder_opens`, `noMaxOrder_opens`), restricted Lebesgue measure `lebesgueOn`,
  and subtype pushforward `pushforwardSub`.
* Stieltjes associated measure `assocMeasure` on `regularDomain G`, interval formulas,
  local finiteness, σ-finiteness, shift-invariance, version-invariance, and real-line bridge.
* Distribution function reconstruction `distFun` / `distFunEReal` and uniqueness up to a
  constant shift (`assocMeasure_eq_iff_exists_add_const`).
* Mass measure `massMeasure`, generalized-inverse pushforward
  (`pushforwardSub_massMeasure_eq_assocMeasure`), continuity/surjectivity/injectivity/strict-
  monotonicity equivalence (`tfae_continuousOn_realRestrict_of_isGenInvPair`), continuous-inverse
  pushforward (`pushforwardSub_assocMeasure_eq_massMeasure`), and supporting interval
  characterization (`support_map_assocMeasure_eq_supportInterval_of_convex`).

## Main declarations

* `PaperLib.MeasureTheory.orderTopology_opens`, `PaperLib.MeasureTheory.compactIccSpace_opens`,
  `PaperLib.MeasureTheory.denselyOrdered_opens`, `PaperLib.MeasureTheory.sigmaCompactSpace_opens`,
  `PaperLib.MeasureTheory.noMinOrder_opens`, `PaperLib.MeasureTheory.noMaxOrder_opens`
* `PaperLib.MeasureTheory.lebesgueOn`, `PaperLib.MeasureTheory.pushforwardSub`
* `PaperLib.MeasureTheory.assocStieltjes`, `PaperLib.MeasureTheory.assocMeasure`,
  `PaperLib.MeasureTheory.distFun`, `PaperLib.MeasureTheory.distFunEReal`
* `PaperLib.MeasureTheory.massMeasure`,
  `PaperLib.MeasureTheory.pushforwardSub_massMeasure_eq_assocMeasure`,
  `PaperLib.MeasureTheory.tfae_continuousOn_realRestrict_of_isGenInvPair`,
  `PaperLib.MeasureTheory.continuousOn_iff_continuousOn_realRestrict`,
  `PaperLib.MeasureTheory.nullSingletonClass_assocMeasure_iff_continuousOn_realRestrict`,
  `PaperLib.MeasureTheory.mapsTo_realRestrict_massInterval_of_continuousOn`,
  `PaperLib.MeasureTheory.pushforwardSub_assocMeasure_eq_massMeasure`,
  `PaperLib.MeasureTheory.support_map_assocMeasure_eq_supportInterval_of_convex`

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

section Helpers
private lemma exists_lt_gt_mem_of_isOpen {s : Set ℝ} (hs : IsOpen s) {x : ℝ} (hx : x ∈ s) :
    ∃ u v : ℝ, u < x ∧ x < v ∧ u ∈ s ∧ v ∈ s := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs x hx
  have hh : |ε| / 2 < ε := by rw [abs_of_pos hε]; linarith
  exact ⟨x - ε / 2, x + ε / 2, by linarith, by linarith,
    hb (by simp [Metric.mem_ball, hh]), hb (by simp [Metric.mem_ball, hh])⟩
private lemma ereal_add_coe_le_iff {a b : EReal} {c : ℝ} :
    a + (c : EReal) ≤ b ↔ a ≤ b + ((-c : ℝ) : EReal) := by
  cases a <;> cases b <;> first | (simp; done) | exact_mod_cast le_add_neg_iff_add_le.symm
private lemma ereal_le_add_coe_iff {a b : EReal} {c : ℝ} :
    a ≤ b + (c : EReal) ↔ a + ((-c : ℝ) : EReal) ≤ b := by
  simpa using (ereal_add_coe_le_iff (a := a) (b := b) (c := -c)).symm
private lemma monotone_add_const_iff {G : ℝ → EReal} {c : ℝ} :
    Monotone (fun x ↦ G x + (c : EReal)) ↔ Monotone G :=
  ⟨fun h _ _ hxy ↦ (EReal.addLECancellable_coe c).add_le_add_iff_right.mp
      (by simpa [add_comm] using h hxy), fun h _ _ hxy ↦ add_le_add (h hxy) le_rfl⟩
private lemma rightVersion_add_const (G : ℝ → EReal) (c : ℝ) (x : ℝ) :
    rightVersion (fun y ↦ G y + (c : EReal)) x = rightVersion G x + (c : EReal) := by
  rw [rightVersion_apply, rightVersion_apply]; refine le_antisymm ?_ ?_
  · rw [ereal_le_add_coe_iff]; refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
    exact ereal_add_coe_le_iff.mpr (by simpa using
      (sInf_le ⟨y, hy, rfl⟩ : sInf ((fun y ↦ G y + (c : EReal)) '' Set.Ioi x) ≤ G y + (c : EReal)))
  · refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩; exact add_le_add (sInf_le ⟨y, hy, rfl⟩) le_rfl
private lemma mem_regularDomain_leftVersion {G : ℝ → EReal} (hG : Monotone G) {x : ℝ}
    (hx : x ∈ (regularDomain G : Set ℝ)) : x ∈ regularDomain (leftVersion G) := by
  rw [regularDomain_eq_of_isMonotoneVersion hG (isMonotoneVersion_leftVersion hG)]; exact hx
private lemma mem_regularDomain_rightVersion {G : ℝ → EReal} (hG : Monotone G) {x : ℝ}
    (hx : x ∈ (regularDomain G : Set ℝ)) : x ∈ regularDomain (rightVersion G) := by
  rw [regularDomain_eq_of_isMonotoneVersion hG (isMonotoneVersion_rightVersion hG)]; exact hx
private lemma leftVersion_eq_rightVersion_of_continuousOn {H : ℝ → EReal} (hH : Monotone H)
    (hcont : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ)) {t : ℝ}
    (ht : t ∈ (regularDomain H : Set ℝ)) : leftVersion H t = H t ∧ H t = rightVersion H t := by
  have hca := hcont.continuousAt ((regularDomain H).isOpen.mem_nhds ht)
  have hlt := tendsto_nhds_unique (tendsto_nhdsLT_realRestrict hH ht) hca.continuousWithinAt
  have hgt := tendsto_nhds_unique (tendsto_nhdsGT_realRestrict hH ht) hca.continuousWithinAt
  exact ⟨by rw [← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_leftVersion hH ht),
      ← coe_realRestrict_of_mem_regularDomain ht, hlt],
    by rw [← coe_realRestrict_of_mem_regularDomain ht,
      ← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hH ht), hgt]⟩
end Helpers

/-! ### Subtype order, topology, Lebesgue measure, and pushforwards on open convex sets -/

section SubtypeInfra
/-- Any open subset `U : TopologicalSpace.Opens ℝ` has `SigmaCompactSpace` as a subtype. -/
theorem sigmaCompactSpace_opens (U : TopologicalSpace.Opens ℝ) : SigmaCompactSpace ↥U :=
  have : LocallyCompactSpace ↥U := U.isOpen.locallyCompactSpace
  sigmaCompactSpace_of_locallyCompact_secondCountable
/-- Any open subset `U : TopologicalSpace.Opens ℝ` has no minimum element as a subtype. -/
theorem noMinOrder_opens (U : TopologicalSpace.Opens ℝ) : NoMinOrder ↥U where
  exists_lt x :=
    let ⟨u, _, hux, _, hu, _⟩ := exists_lt_gt_mem_of_isOpen U.isOpen x.2; ⟨⟨u, hu⟩, hux⟩
/-- Any open subset `U : TopologicalSpace.Opens ℝ` has no maximum element as a subtype. -/
theorem noMaxOrder_opens (U : TopologicalSpace.Opens ℝ) : NoMaxOrder ↥U where
  exists_gt x :=
    let ⟨_, v, _, hxv, _, hv⟩ := exists_lt_gt_mem_of_isOpen U.isOpen x.2; ⟨⟨v, hv⟩, hxv⟩
/-- The subtype of a convex open subset `U : TopologicalSpace.Opens ℝ` carries the order
topology. -/
theorem orderTopology_opens {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) :
    OrderTopology ↥U :=
  have : (U : Set ℝ).OrdConnected := hU.ordConnected; inferInstanceAs (OrderTopology ↥(U : Set ℝ))
/-- The subtype of a convex open subset `U : TopologicalSpace.Opens ℝ` is densely ordered. -/
theorem denselyOrdered_opens {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) :
    DenselyOrdered ↥U :=
  have : (U : Set ℝ).OrdConnected := hU.ordConnected
  inferInstanceAs (DenselyOrdered ↥(U : Set ℝ))
/-- Closed intervals in a convex open subset `U : TopologicalSpace.Opens ℝ` are compact. -/
theorem compactIccSpace_opens {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) :
    CompactIccSpace ↥U := by
  refine CompactIccSpace.mk' fun {a b} _ ↦
    IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc ?_
  rw [Subtype.range_val]; exact fun _ hx ↦ hU.ordConnected.out a.2 b.2 hx

private lemma measurable_realRestrict_coe {G : ℝ → EReal} (hG : Monotone G) :
    Measurable (fun x : ↥(regularDomain G) ↦ realRestrict G x.1) := by
  have : OrderTopology ↥(regularDomain G) := orderTopology_opens (convex_regularDomain hG)
  exact Monotone.measurable fun x y hxy ↦ monotoneOn_realRestrict hG x.2 y.2 hxy

private lemma image_coe_Ioo {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) (a b : ↥U) :
    ((↑) : ↥U → ℝ) '' Set.Ioo a b = Set.Ioo a.1 b.1 := by
  ext x; simp only [Set.mem_image, Set.mem_Ioo]
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun h ↦ ⟨⟨x, hU.ordConnected.out a.2 b.2 ⟨h.1.le, h.2.le⟩⟩, h,
    rfl⟩⟩
private lemma image_coe_Ioc {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) (a b : ↥U) :
    ((↑) : ↥U → ℝ) '' Set.Ioc a b = Set.Ioc a.1 b.1 := by
  ext x; simp only [Set.mem_image, Set.mem_Ioc]
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun h ↦ ⟨⟨x, hU.ordConnected.out a.2 b.2 ⟨h.1.le, h.2⟩⟩, h, rfl⟩⟩
private lemma image_coe_Icc {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) (a b : ↥U) :
    ((↑) : ↥U → ℝ) '' Set.Icc a b = Set.Icc a.1 b.1 := by
  ext x; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun h ↦ ⟨⟨x, hU.ordConnected.out a.2 b.2 h⟩, h, rfl⟩⟩
private lemma image_coe_Ico {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) (a b : ↥U) :
    ((↑) : ↥U → ℝ) '' Set.Ico a b = Set.Ico a.1 b.1 := by
  ext x; simp only [Set.mem_image, Set.mem_Ico]
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun h ↦ ⟨⟨x, hU.ordConnected.out a.2 b.2 ⟨h.1, h.2.le⟩⟩, h, rfl⟩⟩

/-- Restricted Lebesgue measure `volume.comap Subtype.val` on an open subset
`U : TopologicalSpace.Opens ℝ`. -/
noncomputable def lebesgueOn (U : TopologicalSpace.Opens ℝ) : Measure ↥U :=
  volume.comap ((↑) : ↥U → ℝ)
theorem lebesgueOn_def (U : TopologicalSpace.Opens ℝ) :
    lebesgueOn U = volume.comap ((↑) : ↥U → ℝ) := (rfl)
theorem lebesgueOn_apply (U : TopologicalSpace.Opens ℝ) (A : Set ↥U) :
    lebesgueOn U A = volume (((↑) : ↥U → ℝ) '' A) :=
  comap_subtype_coe_apply U.isOpen.measurableSet volume A
instance instIsLocallyFiniteMeasureLebesgueOn (U : TopologicalSpace.Opens ℝ) :
    IsLocallyFiniteMeasure (lebesgueOn U) :=
  Measure.instIsLocallyFiniteMeasureComapSubtype volume _
instance instIsFiniteMeasureOnCompactsLebesgueOn (U : TopologicalSpace.Opens ℝ) :
    IsFiniteMeasureOnCompacts (lebesgueOn U) :=
  Measure.instIsFiniteMeasureOnCompactsComapSubtype volume _
instance instSigmaFiniteLebesgueOn (U : TopologicalSpace.Opens ℝ) :
    SigmaFinite (lebesgueOn U) := by
  have : SigmaCompactSpace ↥U := sigmaCompactSpace_opens U
  rw [lebesgueOn_def]; infer_instance
instance instNullSingletonClassLebesgueOn (U : TopologicalSpace.Opens ℝ) :
    NullSingletonClass (lebesgueOn U) :=
  ⟨fun x ↦ by rw [lebesgueOn_apply, Set.image_singleton, Real.volume_singleton]⟩
@[simp] theorem lebesgueOn_Ioo {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (a b : ↥U) : lebesgueOn U (Set.Ioo a b) = ENNReal.ofReal (b.1 - a.1) := by
  rw [lebesgueOn_apply, image_coe_Ioo hU, Real.volume_Ioo]
@[simp] theorem lebesgueOn_Ioc {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (a b : ↥U) : lebesgueOn U (Set.Ioc a b) = ENNReal.ofReal (b.1 - a.1) := by
  rw [lebesgueOn_apply, image_coe_Ioc hU, Real.volume_Ioc]
@[simp] theorem lebesgueOn_Icc {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (a b : ↥U) : lebesgueOn U (Set.Icc a b) = ENNReal.ofReal (b.1 - a.1) := by
  rw [lebesgueOn_apply, image_coe_Icc hU, Real.volume_Icc]
@[simp] theorem lebesgueOn_Ico {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (a b : ↥U) : lebesgueOn U (Set.Ico a b) = ENNReal.ofReal (b.1 - a.1) := by
  rw [lebesgueOn_apply, image_coe_Ico hU, Real.volume_Ico]
/-- Subtype pushforward `(μ.map f).comap Subtype.val` of a measure on `U` along `f : U → ℝ` to
`V`. -/
noncomputable def pushforwardSub {U : TopologicalSpace.Opens ℝ} (f : ↥U → ℝ)
    (μ : Measure ↥U) (V : TopologicalSpace.Opens ℝ) : Measure ↥V :=
  (μ.map f).comap ((↑) : ↥V → ℝ)
theorem pushforwardSub_def {U : TopologicalSpace.Opens ℝ} (f : ↥U → ℝ)
    (μ : Measure ↥U) (V : TopologicalSpace.Opens ℝ) :
    pushforwardSub f μ V = (μ.map f).comap ((↑) : ↥V → ℝ) := (rfl)
theorem pushforwardSub_apply {U : TopologicalSpace.Opens ℝ} {f : ↥U → ℝ}
    (hf : Measurable f) (μ : Measure ↥U) {V : TopologicalSpace.Opens ℝ}
    {A : Set ↥V} (hA : MeasurableSet A) :
    pushforwardSub f μ V A = μ (f ⁻¹' (((↑) : ↥V → ℝ) '' A)) := by
  rw [pushforwardSub_def]
  change (μ.map f).comap ((↑) : ↥(V : Set ℝ) → ℝ) A = μ (f ⁻¹' (((↑) : ↥(V : Set ℝ) → ℝ) '' A))
  rw [comap_subtype_coe_apply V.isOpen.measurableSet, Measure.map_apply hf
    ((MeasurableEmbedding.subtype_coe V.isOpen.measurableSet).measurableSet_image.mpr hA)]
@[simp] theorem pushforwardSub_val_self {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U) :
    pushforwardSub ((↑) : ↥U → ℝ) μ U = μ :=
  (MeasurableEmbedding.subtype_coe U.isOpen.measurableSet).comap_map μ
/-- Functoriality of `pushforwardSub` when `f` lands `μ`-almost everywhere in `V`. -/
theorem pushforwardSub_comp {U V W : TopologicalSpace.Opens ℝ}
    {f : ↥U → ℝ} {g : ↥V → ℝ} {h : ↥U → ℝ}
    {μ : Measure ↥U} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfV : ∀ᵐ t ∂μ, f t ∈ (V : Set ℝ))
    (hgh : ∀ᵐ t ∂μ, ∀ ht : f t ∈ (V : Set ℝ), g ⟨f t, ht⟩ = h t) :
    pushforwardSub g (pushforwardSub f μ V) W = pushforwardSub h μ W := by
  rw [pushforwardSub_def, pushforwardSub_def]; congr 1; ext A hA
  rw [Measure.map_apply hg hA, Measure.map_apply hh hA]
  change pushforwardSub f μ V (g ⁻¹' A) = μ (h ⁻¹' A)
  rw [pushforwardSub_apply hf μ (hg hA)]
  refine measure_congr ?_
  filter_upwards [hfV, hgh] with t htV htgh
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
  exact ⟨fun ⟨y, hyV, hyA, hft⟩ ↦
    htgh htV ▸ (show ⟨f t, htV⟩ = (⟨y, hyV⟩ : ↥V) from Subtype.ext hft.symm) ▸ hyA,
    fun hht ↦ ⟨f t, htV, (htgh htV).symm ▸ hht, rfl⟩⟩
theorem cast_measure_eq_pushforwardSub {U V : TopologicalSpace.Opens ℝ} (h : U = V)
    (μ : Measure ↥U) :
    (h ▸ μ) = pushforwardSub ((↑) : ↥U → ℝ) μ V := by
  subst h; exact (pushforwardSub_val_self μ).symm

end SubtypeInfra

/-! ### Associated Stieltjes measure and distribution function reconstruction -/

section AssocMeasure

/-- Stieltjes function `x ↦ realRestrict (rightVersion G) x.1` on `regularDomain G` for a
monotone function `G : ℝ → EReal`. -/
noncomputable def assocStieltjes (G : ℝ → EReal) (hG : Monotone G) :
    StieltjesFunction ↥(regularDomain G) where
  toFun x := realRestrict (rightVersion G) x.1
  mono' x y hxy := monotoneOn_realRestrict (monotone_rightVersion G)
    (mem_regularDomain_rightVersion hG x.2) (mem_regularDomain_rightVersion hG y.2) hxy
  right_continuous' x := by
    have ht := tendsto_nhdsGT_realRestrict (monotone_rightVersion G)
      (mem_regularDomain_rightVersion hG x.2)
    rw [rightVersion_rightVersion] at ht
    exact (continuousWithinAt_Ioi_iff_Ici.mp ht).comp
      continuous_subtype_val.continuousWithinAt fun _ hy ↦ hy

@[simp, grind =]
theorem assocStieltjes_apply (G : ℝ → EReal) (hG : Monotone G)
    (x : ↥(regularDomain G)) :
    assocStieltjes G hG x = realRestrict (rightVersion G) x.1 := (rfl)
private lemma leftLim_assocStieltjes (G : ℝ → EReal) (hG : Monotone G)
    (x : ↥(regularDomain G)) :
    Function.leftLim (assocStieltjes G hG) x = realRestrict (leftVersion G) x.1 := by
  have := orderTopology_opens (convex_regularDomain hG)
  have := noMinOrder_opens (regularDomain G)
  have := denselyOrdered_opens (convex_regularDomain hG)
  have ht := tendsto_nhdsLT_realRestrict (monotone_rightVersion G)
    (mem_regularDomain_rightVersion hG x.2)
  rw [leftVersion_rightVersion hG] at ht
  exact leftLim_eq_of_tendsto (ht.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    continuous_subtype_val.continuousWithinAt self_mem_nhdsWithin))
/-- Associated locally finite Borel measure `μ_G` on `regularDomain G` for `G : ℝ → EReal`
(defined as `0` when `G` is not monotone). -/
noncomputable def assocMeasure (G : ℝ → EReal) : Measure ↥(regularDomain G) :=
  @dite (Measure ↥(regularDomain G)) (Monotone G) (Classical.propDecidable _)
    (fun hG ↦
      have := orderTopology_opens (convex_regularDomain hG)
      have := compactIccSpace_opens (convex_regularDomain hG)
      have := denselyOrdered_opens (convex_regularDomain hG)
      (assocStieltjes G hG).measure)
    (fun _ ↦ 0)
theorem assocMeasure_def (G : ℝ → EReal) :
    assocMeasure G =
      @dite (Measure ↥(regularDomain G)) (Monotone G) (Classical.propDecidable _)
        (fun hG ↦
          have := orderTopology_opens (convex_regularDomain hG)
          have := compactIccSpace_opens (convex_regularDomain hG)
          have := denselyOrdered_opens (convex_regularDomain hG)
          (assocStieltjes G hG).measure)
        (fun _ ↦ 0) := (rfl)
theorem assocMeasure_of_not_monotone {G : ℝ → EReal} (hG : ¬ Monotone G) :
    assocMeasure G = 0 := by
  rw [assocMeasure_def]; split_ifs; rfl
private lemma assocMeasure_eq_stieltjes {G : ℝ → EReal} (hG : Monotone G) :
    assocMeasure G =
      (have := orderTopology_opens (convex_regularDomain hG)
       have := compactIccSpace_opens (convex_regularDomain hG)
       have := denselyOrdered_opens (convex_regularDomain hG)
       (assocStieltjes G hG).measure) := by
  rw [assocMeasure_def]; split_ifs; rfl
@[simp] theorem assocMeasure_Ioo {G : ℝ → EReal} (hG : Monotone G) (x y : ↥(regularDomain G)) :
    assocMeasure G (Set.Ioo x y) =
      ENNReal.ofReal (realRestrict (leftVersion G) y.1 - realRestrict (rightVersion G) x.1) := by
  have h := convex_regularDomain hG
  have := orderTopology_opens h; have := compactIccSpace_opens h; have := denselyOrdered_opens h
  rw [assocMeasure_eq_stieltjes hG, StieltjesFunction.measure_Ioo,
    leftLim_assocStieltjes G hG, assocStieltjes_apply]
@[simp] theorem assocMeasure_Ioc {G : ℝ → EReal} (hG : Monotone G) (x y : ↥(regularDomain G)) :
    assocMeasure G (Set.Ioc x y) =
      ENNReal.ofReal (realRestrict (rightVersion G) y.1 - realRestrict (rightVersion G) x.1) := by
  have h := convex_regularDomain hG
  have := orderTopology_opens h; have := compactIccSpace_opens h; have := denselyOrdered_opens h
  rw [assocMeasure_eq_stieltjes hG, StieltjesFunction.measure_Ioc,
    assocStieltjes_apply, assocStieltjes_apply]
@[simp] theorem assocMeasure_Icc {G : ℝ → EReal} (hG : Monotone G) (x y : ↥(regularDomain G)) :
    assocMeasure G (Set.Icc x y) =
      ENNReal.ofReal (realRestrict (rightVersion G) y.1 - realRestrict (leftVersion G) x.1) := by
  have h := convex_regularDomain hG
  have := orderTopology_opens h; have := compactIccSpace_opens h; have := denselyOrdered_opens h
  rw [assocMeasure_eq_stieltjes hG, StieltjesFunction.measure_Icc,
    leftLim_assocStieltjes G hG, assocStieltjes_apply]
@[simp] theorem assocMeasure_Ico {G : ℝ → EReal} (hG : Monotone G) (x y : ↥(regularDomain G)) :
    assocMeasure G (Set.Ico x y) =
      ENNReal.ofReal (realRestrict (leftVersion G) y.1 - realRestrict (leftVersion G) x.1) := by
  have h := convex_regularDomain hG
  have := orderTopology_opens h; have := compactIccSpace_opens h; have := denselyOrdered_opens h
  rw [assocMeasure_eq_stieltjes hG, StieltjesFunction.measure_Ico,
    leftLim_assocStieltjes G hG, leftLim_assocStieltjes G hG]
@[simp] theorem assocMeasure_singleton {G : ℝ → EReal} (hG : Monotone G)
    (x : ↥(regularDomain G)) :
    assocMeasure G {x} =
      ENNReal.ofReal (realRestrict (rightVersion G) x.1 - realRestrict (leftVersion G) x.1) := by
  have h := convex_regularDomain hG
  have := orderTopology_opens h; have := compactIccSpace_opens h; have := denselyOrdered_opens h
  rw [assocMeasure_eq_stieltjes hG, StieltjesFunction.measure_singleton,
    leftLim_assocStieltjes G hG, assocStieltjes_apply]
instance instIsLocallyFiniteMeasureAssocMeasure (G : ℝ → EReal) :
    IsLocallyFiniteMeasure (assocMeasure G) := by
  by_cases hG : Monotone G
  · have h := convex_regularDomain hG
    have := orderTopology_opens h; have := compactIccSpace_opens h; have := denselyOrdered_opens h
    rw [assocMeasure_eq_stieltjes hG]; infer_instance
  · rw [assocMeasure_of_not_monotone hG]; infer_instance
instance instIsFiniteMeasureOnCompactsAssocMeasure (G : ℝ → EReal) :
    IsFiniteMeasureOnCompacts (assocMeasure G) := inferInstance
instance instSigmaFiniteAssocMeasure (G : ℝ → EReal) : SigmaFinite (assocMeasure G) := by
  have := sigmaCompactSpace_opens (regularDomain G); infer_instance

private lemma ext_of_Ioc_opens {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ ν : Measure ↥U) [IsLocallyFiniteMeasure μ]
    (h : ∀ ⦃a b : ↥U⦄, a < b → μ (Set.Ioc a b) = ν (Set.Ioc a b)) : μ = ν := by
  have := orderTopology_opens hU; have := compactIccSpace_opens hU; have := noMinOrder_opens U
  refine Measure.ext_of_Ioc' μ ν (fun a b _ ↦ ?_) h
  exact ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

private lemma eq_cast_of_Ioc {U V : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (h : U = V) (μ : Measure ↥U) (ν : Measure ↥V)
    [IsLocallyFiniteMeasure ν]
    (hIoc : ∀ a b : ↥U, a < b →
      μ (Set.Ioc a b) = ν (Set.Ioc ⟨a.1, h ▸ a.2⟩ ⟨b.1, h ▸ b.2⟩)) : (h ▸ μ) = ν := by
  subst h; exact (ext_of_Ioc_opens hU ν μ fun a b hab ↦ (hIoc a b hab).symm).symm

/-- Shift-invariance of `PaperLib.MeasureTheory.assocMeasure` under adding a finite real
constant. -/
theorem assocMeasure_add_const (G : ℝ → EReal) (c : ℝ) :
    (regularDomain_add_const G c) ▸ assocMeasure (fun x ↦ G x + (c : EReal)) = assocMeasure G := by
  by_cases hG : Monotone G
  · have hGc := (monotone_add_const_iff (G := G) (c := c)).mpr hG
    refine eq_cast_of_Ioc (convex_regularDomain hGc) (regularDomain_add_const G c) _ _
      fun a b _ ↦ ?_
    rw [assocMeasure_Ioc hGc, assocMeasure_Ioc hG]
    have hval : ∀ {x : ℝ}, x ∈ (regularDomain (fun y ↦ G y + (c : EReal)) : Set ℝ) →
        realRestrict (rightVersion (fun y ↦ G y + (c : EReal))) x =
          realRestrict (rightVersion G) x + c := fun hx ↦ by
      have hx' := mem_regularDomain_rightVersion hG (regularDomain_add_const G c ▸ hx)
      rw [realRestrict_apply, rightVersion_add_const, ← coe_realRestrict_of_mem_regularDomain hx',
        ← EReal.coe_add, EReal.toReal_coe]
    rw [hval a.2, hval b.2]; ring_nf
  · have hGc : ¬ Monotone (fun x ↦ G x + (c : EReal)) := fun h ↦ hG (monotone_add_const_iff.mp h)
    rw [cast_measure_eq_pushforwardSub (regularDomain_add_const G c),
      assocMeasure_of_not_monotone hGc, assocMeasure_of_not_monotone hG]
    simp [pushforwardSub_def]

/-- Version-invariance of `PaperLib.MeasureTheory.assocMeasure` across `IsMonotoneVersion`
equivalence classes. -/
theorem assocMeasure_eq_of_isMonotoneVersion {G F : ℝ → EReal} (hG : Monotone G)
    (h : IsMonotoneVersion G F) :
    (regularDomain_eq_of_isMonotoneVersion hG h) ▸ assocMeasure F = assocMeasure G := by
  have hF : Monotone F := ((isMonotoneVersion_iff G F).mp h).1
  refine eq_cast_of_Ioc (convex_regularDomain hF)
    (regularDomain_eq_of_isMonotoneVersion hG h) _ _ fun a b _ ↦ ?_
  rw [assocMeasure_Ioc hF, assocMeasure_Ioc hG, rightVersion_eq_of_isMonotoneVersion h]

/-- Distribution function reconstruction `G_μ` associated with a measure `μ` on an open set `U`
and a base point `z ∈ U` (defined as `0` outside `U`). -/
noncomputable def distFun {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    (z : ↥U) (x : ℝ) : ℝ :=
  @ite ℝ (x ∈ (U : Set ℝ)) (Classical.propDecidable _)
    (if z.1 < x then μ.real (((↑) : ↥U → ℝ) ⁻¹' Set.Ioc z.1 x)
     else - μ.real (((↑) : ↥U → ℝ) ⁻¹' Set.Ioc x z.1))
    0

theorem distFun_def {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    (z : ↥U) (x : ℝ) :
    distFun μ z x =
      @ite ℝ (x ∈ (U : Set ℝ)) (Classical.propDecidable _)
        (if z.1 < x then μ.real (((↑) : ↥U → ℝ) ⁻¹' Set.Ioc z.1 x)
         else - μ.real (((↑) : ↥U → ℝ) ⁻¹' Set.Ioc x z.1))
        0 := (rfl)

@[simp]
theorem distFun_self {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    (z : ↥U) : distFun μ z z.1 = 0 := by
  classical
  rw [distFun_def, ite_eq_left_iff.mpr fun h ↦ (h (SetLike.mem_coe.mpr z.2)).elim]; simp

/-- Outside `U`, `PaperLib.MeasureTheory.distFun μ z` vanishes. -/
theorem distFun_of_notMem {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    (z : ↥U) {x : ℝ} (hx : x ∉ (U : Set ℝ)) : distFun μ z x = 0 := by
  classical
  rw [distFun_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]

/-- For `z < x` in `U`, `distFun μ z x.1 = μ.real (Ioc z x)`. -/
theorem distFun_of_gt {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    {z x : ↥U} (hzx : z < x) : distFun μ z x.1 = μ.real (Set.Ioc z x) := by
  classical
  rw [distFun_def, ite_eq_left_iff.mpr fun h ↦ (h (SetLike.mem_coe.mpr x.2)).elim,
    ite_eq_left_iff.mpr fun h ↦ (h (Subtype.coe_lt_coe.mpr hzx)).elim]; rfl

/-- For `x ≤ z` in `U`, `distFun μ z x.1 = - μ.real (Ioc x z)`. -/
theorem distFun_of_le {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    {z x : ↥U} (hxz : x ≤ z) : distFun μ z x.1 = - μ.real (Set.Ioc x z) := by
  classical
  rw [distFun_def, ite_eq_left_iff.mpr fun h ↦ (h (SetLike.mem_coe.mpr x.2)).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (Subtype.coe_le_coe.mpr hxz) h).elim]; rfl

private lemma measure_Ioc_ne_top_opens {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (a b : ↥U) :
    μ (Set.Ioc a b) ≠ ∞ := by
  have := compactIccSpace_opens hU
  exact ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

/-- Increment of `PaperLib.MeasureTheory.distFun` on an open convex set `U` equals
`μ.real (Ioc a b)`. -/
theorem distFun_sub_eq {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (z : ↥U)
    {a b : ↥U} (hab : a ≤ b) :
    distFun μ z b.1 - distFun μ z a.1 = μ.real (Set.Ioc a b) := by
  rcases lt_or_ge z a with hza | haz
  · have hzb := hza.trans_le hab
    rw [distFun_of_gt μ hzb, distFun_of_gt μ hza]
    have hsdiff : Set.Ioc z b \ Set.Ioc z a = Set.Ioc a b := by
      ext y; simp only [Set.mem_sdiff, Set.mem_Ioc]
      exact ⟨fun ⟨⟨hzy, hyb⟩, hna⟩ ↦ ⟨lt_of_not_ge fun h ↦ hna ⟨hzy, h⟩, hyb⟩,
        fun ⟨hay, hyb⟩ ↦ ⟨⟨hza.trans hay, hyb⟩, fun ⟨_, h⟩ ↦ hay.not_ge h⟩⟩
    rw [← hsdiff, measureReal_sdiff (Set.Ioc_subset_Ioc_right hab) measurableSet_Ioc
      (measure_Ioc_ne_top_opens hU μ z b)]
  · rcases lt_or_ge z b with hzb | hbz
    · rw [distFun_of_gt μ hzb, distFun_of_le μ haz, sub_neg_eq_add]
      have hdisj : Disjoint (Set.Ioc a z) (Set.Ioc z b) :=
        Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1.not_ge h₁.2
      rw [← Set.Ioc_union_Ioc_eq_Ioc haz hzb.le, measureReal_union hdisj measurableSet_Ioc
        (measure_Ioc_ne_top_opens hU μ a z) (measure_Ioc_ne_top_opens hU μ z b), add_comm]
    · rw [distFun_of_le μ hbz, distFun_of_le μ haz, neg_sub_neg]
      have hsdiff : Set.Ioc a z \ Set.Ioc b z = Set.Ioc a b := by
        ext y; simp only [Set.mem_sdiff, Set.mem_Ioc]
        exact ⟨fun ⟨⟨hay, hyz⟩, hnb⟩ ↦ ⟨hay, le_of_not_gt fun h ↦ hnb ⟨h, hyz⟩⟩,
          fun ⟨hay, hyb⟩ ↦ ⟨⟨hay, hyb.trans hbz⟩, fun ⟨h, _⟩ ↦ h.not_ge hyb⟩⟩
      rw [← hsdiff, measureReal_sdiff (Set.Ioc_subset_Ioc_left hab) measurableSet_Ioc
        (measure_Ioc_ne_top_opens hU μ a z)]

/-- `PaperLib.MeasureTheory.distFun μ z` is monotone on `U` when `U` is convex and `μ` is locally
finite. -/
theorem monotoneOn_distFun {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (z : ↥U) :
    MonotoneOn (distFun μ z) (U : Set ℝ) := fun a ha b hb hab ↦ by
  have hsub := distFun_sub_eq hU μ z (show (⟨a, ha⟩ : ↥U) ≤ ⟨b, hb⟩ from hab)
  linarith [measureReal_nonneg (μ := μ) (s := Set.Ioc (⟨a, ha⟩ : ↥U) ⟨b, hb⟩)]

/-- `PaperLib.MeasureTheory.distFun μ z` is right-continuous at every point of `U`. -/
theorem continuousWithinAt_Ici_distFun {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (z : ↥U) {x : ℝ}
    (hx : x ∈ (U : Set ℝ)) : ContinuousWithinAt (distFun μ z) (Set.Ici x) x := by
  have := orderTopology_opens hU; have := noMaxOrder_opens U; have := denselyOrdered_opens hU
  let x' : ↥U := ⟨x, hx⟩
  obtain ⟨v, hxv⟩ := exists_gt x'
  have hinter : ⋂ r > x', Set.Ioc x' r = ∅ := by
    ext y; simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hxy : x' < y
    · obtain ⟨r, hxr, hry⟩ := exists_between hxy; exact ⟨r, hxr, fun h ↦ h.2.not_gt hry⟩
    · exact ⟨v, hxv, fun h ↦ hxy h.1⟩
  have htend : Tendsto (fun y : ↥U ↦ μ (Set.Ioc x' y)) (𝓝[>] x') (𝓝 0) := by
    have ht := tendsto_measure_biInter_gt (μ := μ) (a := x') (s := Set.Ioc x')
      (fun _ _ ↦ measurableSet_Ioc.nullMeasurableSet)
      (fun _ _ _ hij ↦ Set.Ioc_subset_Ioc_right hij)
      ⟨v, hxv, measure_Ioc_ne_top_opens hU μ x' v⟩
    rwa [hinter, measure_empty] at ht
  have htend_real : Tendsto (fun y : ↥U ↦ μ.real (Set.Ioc x' y)) (𝓝[>] x') (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  have hsub : Tendsto (fun y : ↥U ↦ distFun μ z y.1) (𝓝[>] x') (𝓝 (distFun μ z x)) := by
    have heq : ∀ᶠ y in 𝓝[>] x', distFun μ z x + μ.real (Set.Ioc x' y) = distFun μ z y.1 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← distFun_sub_eq hU μ z hy.le]; ring
    simpa using (tendsto_const_nhds.add htend_real).congr' heq
  have hcomap : 𝓝[>] x ≤ Filter.map ((↑) : ↥U → ℝ) (𝓝[>] x') := by
    intro s hs; simp only [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs ⊢
    obtain ⟨t, ht, hsub_t⟩ := hs
    rw [nhds_subtype, Filter.mem_comap] at ht
    obtain ⟨t', ht', hsub_t'⟩ := ht
    refine ⟨t' ∩ (U : Set ℝ), Filter.inter_mem ht' (U.isOpen.mem_nhds hx), fun y hy ↦ ?_⟩
    exact hsub_t (a := ⟨y, hy.1.2⟩) ⟨hsub_t' hy.1.1, hy.2⟩
  rw [← continuousWithinAt_Ioi_iff_Ici]
  exact (tendsto_map'_iff.mpr hsub).mono_left hcomap

/-- Extended-real distribution function associated with `μ` on `U` and base point `z ∈ U`. -/
noncomputable def distFunEReal {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    (z : ↥U) : ℝ → EReal :=
  realExtend (U : Set ℝ) (distFun μ z)

theorem distFunEReal_def {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    (z : ↥U) : distFunEReal μ z = realExtend (U : Set ℝ) (distFun μ z) := (rfl)

theorem monotone_distFunEReal {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (z : ↥U) :
    Monotone (distFunEReal μ z) :=
  monotone_realExtend hU (monotoneOn_distFun hU μ z)

@[simp]
theorem regularDomain_distFunEReal {U : TopologicalSpace.Opens ℝ} (μ : Measure ↥U)
    (z : ↥U) : regularDomain (distFunEReal μ z) = U :=
  TopologicalSpace.Opens.ext (regularDomain_realExtend U.isOpen (distFun μ z))

theorem realRestrict_rightVersion_distFunEReal_of_mem {U : TopologicalSpace.Opens ℝ}
    (hU : Convex ℝ (U : Set ℝ)) (μ : Measure ↥U) [IsLocallyFiniteMeasure μ]
    (z : ↥U) {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
    realRestrict (rightVersion (distFunEReal μ z)) x = distFun μ z x := by
  have hx' : x ∈ regularDomain (distFunEReal μ z) := by rw [regularDomain_distFunEReal]; exact hx
  have hgt := tendsto_nhdsGT_realRestrict (monotone_distFunEReal hU μ z) hx'
  have hdist := (continuousWithinAt_Ici_distFun hU μ z hx).mono Set.Ioi_subset_Ici_self
  have hcongr : realRestrict (distFunEReal μ z) =ᶠ[𝓝[>] x] distFun μ z := by
    filter_upwards [nhdsWithin_le_nhds (U.isOpen.mem_nhds hx)] with y hy
    rw [distFunEReal_def, realRestrict_realExtend _ hy]
  exact tendsto_nhds_unique hgt (hdist.tendsto.congr' hcongr.symm)

theorem rightVersion_distFunEReal_of_mem {U : TopologicalSpace.Opens ℝ}
    (hU : Convex ℝ (U : Set ℝ)) (μ : Measure ↥U) [IsLocallyFiniteMeasure μ]
    (z : ↥U) {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
    rightVersion (distFunEReal μ z) x = distFunEReal μ z x := by
  have hx' := mem_regularDomain_rightVersion (monotone_distFunEReal hU μ z)
    (regularDomain_distFunEReal μ z ▸ hx)
  rw [← coe_realRestrict_of_mem_regularDomain hx',
    realRestrict_rightVersion_distFunEReal_of_mem hU μ z hx, distFunEReal_def,
    realExtend_of_mem _ _ hx]

/-- Recovering `μ` as the associated measure of its distribution function `distFunEReal μ z`. -/
theorem assocMeasure_distFunEReal {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (z : ↥U) :
    (regularDomain_distFunEReal μ z) ▸ assocMeasure (distFunEReal μ z) = μ := by
  have hm := monotone_distFunEReal hU μ z
  refine eq_cast_of_Ioc (convex_regularDomain hm) (regularDomain_distFunEReal μ z) _ _
    fun a b hab ↦ ?_
  rw [assocMeasure_Ioc hm]
  have ha : a.1 ∈ (U : Set ℝ) :=
    (Set.ext_iff.mp (congrArg SetLike.coe (regularDomain_distFunEReal μ z)) a.1).mp a.2
  have hb : b.1 ∈ (U : Set ℝ) :=
    (Set.ext_iff.mp (congrArg SetLike.coe (regularDomain_distFunEReal μ z)) b.1).mp b.2
  rw [realRestrict_rightVersion_distFunEReal_of_mem hU μ z ha,
    realRestrict_rightVersion_distFunEReal_of_mem hU μ z hb]
  change ENNReal.ofReal (distFun μ z b.1 - distFun μ z a.1) = μ (Set.Ioc ⟨a.1, ha⟩ ⟨b.1, hb⟩)
  rw [distFun_sub_eq hU μ z (show (⟨a.1, ha⟩ : ↥U) ≤ ⟨b.1, hb⟩ from hab.le),
    measureReal_def, ENNReal.ofReal_toReal (measure_Ioc_ne_top_opens hU μ ⟨a.1, ha⟩ ⟨b.1, hb⟩)]

/-- Evaluating `distFun (assocMeasure G) z` at `x ∈ regularDomain G` recovers
`realRestrict (rightVersion G) x.1 - realRestrict (rightVersion G) z.1`. -/
theorem distFun_assocMeasure {G : ℝ → EReal} (hG : Monotone G)
    (z x : ↥(regularDomain G)) :
    distFun (assocMeasure G) z x.1 =
      realRestrict (rightVersion G) x.1 - realRestrict (rightVersion G) z.1 := by
  rcases lt_or_ge z x with hzx | hxz
  · rw [distFun_of_gt _ hzx, measureReal_def, assocMeasure_Ioc hG z x,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (show realRestrict (rightVersion G) z.1 ≤
        realRestrict (rightVersion G) x.1 from (assocStieltjes G hG).mono hzx.le))]
  · rw [distFun_of_le _ hxz, measureReal_def, assocMeasure_Ioc hG x z,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (show realRestrict (rightVersion G) x.1 ≤
        realRestrict (rightVersion G) z.1 from (assocStieltjes G hG).mono hxz))]; ring

private lemma distFun_cast {U V : TopologicalSpace.Opens ℝ} (h : U = V) (μ : Measure ↥U)
    (z : ↥U) (x : ℝ) : distFun (h ▸ μ) ⟨z.1, h ▸ z.2⟩ x = distFun μ z x := by
  subst h; rfl

/-- Two monotone functions on the same `regularDomain` have equal associated measures iff their
right-continuous restrictions differ by a constant. -/
theorem assocMeasure_eq_iff_exists_add_const {G₁ G₂ : ℝ → EReal} (hG₁ : Monotone G₁)
    (hG₂ : Monotone G₂) (hdom : regularDomain G₁ = regularDomain G₂) :
    (hdom ▸ assocMeasure G₁ = assocMeasure G₂) ↔
      ∃ c : ℝ, ∀ x ∈ (regularDomain G₁ : Set ℝ),
        realRestrict (rightVersion G₁) x = realRestrict (rightVersion G₂) x + c := by
  constructor
  · intro heq
    by_cases hne : (regularDomain G₁ : Set ℝ).Nonempty
    · obtain ⟨z, hz⟩ := hne
      refine ⟨realRestrict (rightVersion G₁) z - realRestrict (rightVersion G₂) z, fun x hx ↦ ?_⟩
      have hdist : distFun (assocMeasure G₁) ⟨z, hz⟩ x =
          distFun (assocMeasure G₂) ⟨z, hdom ▸ hz⟩ x := by
        rw [← heq, distFun_cast hdom (assocMeasure G₁) ⟨z, hz⟩ x]
      rw [distFun_assocMeasure hG₁ ⟨z, hz⟩ ⟨x, hx⟩,
        distFun_assocMeasure hG₂ ⟨z, hdom ▸ hz⟩ ⟨x, hdom ▸ hx⟩] at hdist; linarith
    · exact ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  · rintro ⟨c, hc⟩
    refine eq_cast_of_Ioc (convex_regularDomain hG₁) hdom _ _ fun a b _ ↦ ?_
    rw [assocMeasure_Ioc hG₁, assocMeasure_Ioc hG₂, hc a.1 a.2, hc b.1 b.2]; ring_nf

private lemma rightVersion_le_add_const_of_ae {F₁ F₂ : ℝ → EReal} (hF₁ : Monotone F₁)
    (hF₂ : Monotone F₂) (hdom : regularDomain F₁ = regularDomain F₂) {d : ℝ}
    (h : ∀ᵐ y ∂volume, y ∈ (regularDomain F₁ : Set ℝ) → realRestrict F₁ y = realRestrict F₂ y + d)
    {x : ℝ} (hx : x ∈ (regularDomain F₁ : Set ℝ)) :
    rightVersion F₁ x ≤ rightVersion F₂ x + (d : EReal) := by
  rw [rightVersion_apply, rightVersion_apply, ereal_le_add_coe_iff]
  refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
  obtain ⟨_, v, _, hxv, _, hv⟩ := exists_lt_gt_mem_of_isOpen (regularDomain F₁).isOpen hx
  let y' := min y v; have hxy' : x < y' := lt_min hy hxv
  have hy' : y' ∈ (regularDomain F₁ : Set ℝ) :=
    (convex_regularDomain hF₁).ordConnected.out hx hv ⟨hxy'.le, min_le_right y v⟩
  have hpos : 0 < volume (Set.Ioo x y') := by rw [Real.volume_Ioo]; simp [hxy']
  have hex : ∃ w ∈ Set.Ioo x y',
      (w ∈ (regularDomain F₁ : Set ℝ) → realRestrict F₁ w = realRestrict F₂ w + d) := by
    by_contra hnone
    exact hpos.not_ge ((measure_mono
      (show Set.Ioo x y' ⊆
          {w | ¬(w ∈ (regularDomain F₁ : Set ℝ) → realRestrict F₁ w = realRestrict F₂ w + d)} from
        fun w hw hP ↦ hnone ⟨w, hw, hP⟩)).trans_eq (ae_iff.mp h))
  obtain ⟨w, hwI, hw_eq⟩ := hex
  have hw₁ := (convex_regularDomain hF₁).ordConnected.out hx hy' ⟨hwI.1.le, hwI.2.le⟩
  have hw₂ : w ∈ (regularDomain F₂ : Set ℝ) := by rw [← hdom]; exact hw₁
  have hF₁w : F₁ w = F₂ w + (d : EReal) := by
    rw [← coe_realRestrict_of_mem_regularDomain hw₁,
      ← coe_realRestrict_of_mem_regularDomain hw₂, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    exact hw_eq hw₁
  have hinf : sInf (F₁ '' Set.Ioi x) ≤ F₁ w := sInf_le ⟨w, hwI.1, rfl⟩
  refine (ereal_add_coe_le_iff (c := -d)).mpr ?_
  simpa using (hinf.trans_eq hF₁w).trans
    (add_le_add (hF₂ (hwI.2.le.trans (min_le_left y v))) le_rfl)

/-- If `realRestrict G₁ x = realRestrict G₂ x + c` Lebesgue-almost everywhere on `regularDomain G₁`,
then `G₁` and `G₂` generate the same associated measure. -/
theorem assocMeasure_eq_of_ae_eq_add_const {G₁ G₂ : ℝ → EReal} (hG₁ : Monotone G₁)
    (hG₂ : Monotone G₂) (hdom : regularDomain G₁ = regularDomain G₂) {c : ℝ}
    (hae : ∀ᵐ x ∂volume, x ∈ (regularDomain G₁ : Set ℝ) →
      realRestrict G₁ x = realRestrict G₂ x + c) :
    (hdom ▸ assocMeasure G₁ = assocMeasure G₂) := by
  refine (assocMeasure_eq_iff_exists_add_const hG₁ hG₂ hdom).mpr ⟨c, fun x hx ↦ ?_⟩
  have hae' : ∀ᵐ y ∂volume, y ∈ (regularDomain G₂ : Set ℝ) →
      realRestrict G₂ y = realRestrict G₁ y + (-c) := by
    filter_upwards [hae] with y hy hy₂; linarith [hy (hdom ▸ hy₂)]
  have heq := le_antisymm (rightVersion_le_add_const_of_ae hG₁ hG₂ hdom hae hx)
    (ereal_add_coe_le_iff.mpr (by simpa using
      rightVersion_le_add_const_of_ae hG₂ hG₁ hdom.symm hae' (hdom ▸ hx)))
  rw [← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hG₁ hx),
    ← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hG₂ (hdom ▸ hx)),
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  exact heq

section RealBridge

@[simp] theorem comap_val_map_val_assocMeasure (G : ℝ → EReal) :
    ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).comap
      ((↑) : ↥(regularDomain G) → ℝ) = assocMeasure G :=
  (MeasurableEmbedding.subtype_coe (regularDomain G).isOpen.measurableSet).comap_map _
theorem map_val_comap_val_eq_self {U : TopologicalSpace.Opens ℝ} (hU : (U : Set ℝ) = Set.univ)
    (μ : Measure ℝ) : (μ.comap ((↑) : ↥U → ℝ)).map ((↑) : ↥U → ℝ) = μ := by
  change (μ.comap ((↑) : ↥(U : Set ℝ) → ℝ)).map ((↑) : ↥(U : Set ℝ) → ℝ) = μ
  rw [map_comap_subtype_coe U.isOpen.measurableSet, hU, Measure.restrict_univ]
theorem isLocallyFiniteMeasure_map_val_assocMeasure {G : ℝ → EReal}
    (hIG : (regularDomain G : Set ℝ) = Set.univ) :
    IsLocallyFiniteMeasure ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)) := by
  refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩,
    ?_⟩⟩
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioo]
  by_cases hG : Monotone G
  · have := compactIccSpace_opens (convex_regularDomain hG)
    refine (measure_mono (show ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' Set.Ioo (x - 1) (x + 1) ⊆
        Set.Icc ⟨x - 1, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩
          ⟨x + 1, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩ from
      fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩)).trans_lt isCompact_Icc.measure_lt_top
  · simp [assocMeasure_of_not_monotone hG]
@[simp] theorem map_val_assocMeasure_Ioo {G : ℝ → EReal} (hG : Monotone G)
    (hIG : (regularDomain G : Set ℝ) = Set.univ) (a b : ℝ) :
    (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ) (Set.Ioo a b) =
      ENNReal.ofReal (realRestrict (leftVersion G) b - realRestrict (rightVersion G) a) := by
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioo]
  exact assocMeasure_Ioo hG ⟨a, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩
    ⟨b, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩
@[simp] theorem map_val_assocMeasure_Ioc {G : ℝ → EReal} (hG : Monotone G)
    (hIG : (regularDomain G : Set ℝ) = Set.univ) (a b : ℝ) :
    (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ) (Set.Ioc a b) =
      ENNReal.ofReal (realRestrict (rightVersion G) b - realRestrict (rightVersion G) a) := by
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioc]
  exact assocMeasure_Ioc hG ⟨a, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩
    ⟨b, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩
@[simp] theorem map_val_assocMeasure_Icc {G : ℝ → EReal} (hG : Monotone G)
    (hIG : (regularDomain G : Set ℝ) = Set.univ) (a b : ℝ) :
    (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ) (Set.Icc a b) =
      ENNReal.ofReal (realRestrict (rightVersion G) b - realRestrict (leftVersion G) a) := by
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc]
  exact assocMeasure_Icc hG ⟨a, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩
    ⟨b, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩
@[simp] theorem map_val_assocMeasure_singleton {G : ℝ → EReal} (hG : Monotone G)
    (hIG : (regularDomain G : Set ℝ) = Set.univ) (a : ℝ) :
    (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ) {a} =
      ENNReal.ofReal (realRestrict (rightVersion G) a - realRestrict (leftVersion G) a) := by
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton a),
    show ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' {a} =
      {⟨a, SetLike.mem_coe.mp (hIG ▸ Set.mem_univ _)⟩} by ext x; simp [Subtype.ext_iff],
    assocMeasure_singleton hG]
/-- A real `StieltjesFunction ℝ` coincides with the pushforward of `assocMeasure` of its
extended-real coercion. -/
theorem map_val_assocMeasure_eq_stieltjes (f : StieltjesFunction ℝ) :
    (assocMeasure (fun x ↦ (f x : EReal))).map
      ((↑) : ↥(regularDomain (fun x ↦ (f x : EReal))) → ℝ) = f.measure := by
  let G : ℝ → EReal := fun x ↦ (f x : EReal)
  have hG : Monotone G := fun _ _ h ↦ EReal.coe_le_coe_iff.mpr (f.mono h)
  have hIG : (regularDomain G : Set ℝ) = Set.univ := by
    rw [coe_regularDomain, show G ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.univ from
      eq_univ_of_forall fun x ↦ ⟨f x, rfl⟩, interior_univ]
  have := isLocallyFiniteMeasure_map_val_assocMeasure hIG
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [map_val_assocMeasure_Ioc hG hIG, StieltjesFunction.measure_Ioc]
  have hr : ∀ x : ℝ, realRestrict (rightVersion G) x = f x := fun x ↦ by
    have hgt := tendsto_nhdsGT_realRestrict hG (hIG ▸ Set.mem_univ x)
    rw [show realRestrict G = f from funext fun y ↦ by simp [G, realRestrict_apply]] at hgt
    exact tendsto_nhds_unique hgt ((f.right_continuous x).mono Set.Ioi_subset_Ici_self)
  rw [hr a, hr b]
end RealBridge
end AssocMeasure

/-! ### Mass measure, generalized-inverse pushforwards, and supporting interval -/

section MassAndSupport

/-- Mass measure `λ_G = (lebesgueOn I_G)|_{M_G}` associated with a pair `(G, H)` on
`regularDomain G`. -/
noncomputable def massMeasure (G H : ℝ → EReal) : Measure ↥(regularDomain G) :=
  (lebesgueOn (regularDomain G)).restrict
    (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (massInterval G H : Set ℝ))
theorem massMeasure_def (G H : ℝ → EReal) :
    massMeasure G H = (lebesgueOn (regularDomain G)).restrict
      (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (massInterval G H : Set ℝ)) := (rfl)
theorem massMeasure_apply (G H : ℝ → EReal) (A : Set ↥(regularDomain G)) :
    massMeasure G H A =
      volume ((((↑) : ↥(regularDomain G) → ℝ) '' A) ∩ (massInterval G H : Set ℝ)) := by
  have hm := ((massInterval G H).isOpen.preimage
    (continuous_subtype_val : Continuous ((↑) : ↥(regularDomain G) → ℝ))).measurableSet
  rw [massMeasure_def, Measure.restrict_apply' hm, lebesgueOn_apply]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Subtype.exists]
  exact ⟨fun ⟨y, hy, ⟨hyA, hyM⟩, hyx⟩ ↦ ⟨⟨y, hy, hyA, hyx⟩, hyx ▸ hyM⟩,
    fun ⟨⟨y, hy, hyA, hyx⟩, hxM⟩ ↦ ⟨y, hy, ⟨hyA, hyx ▸ hxM⟩, hyx⟩⟩
@[simp] theorem massMeasure_compl_massInterval (G H : ℝ → EReal) :
    massMeasure G H (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (massInterval G H : Set ℝ))ᶜ = 0 := by
  have hm := ((massInterval G H).isOpen.preimage
    (continuous_subtype_val : Continuous ((↑) : ↥(regularDomain G) → ℝ))).measurableSet
  rw [massMeasure_def, Measure.restrict_apply hm.compl, Set.compl_inter_self, measure_empty]
theorem massMeasure_apply_subset_massInterval (G H : ℝ → EReal) {A : Set ↥(regularDomain G)}
    (hA : A ⊆ ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (massInterval G H : Set ℝ)) :
    massMeasure G H A = lebesgueOn (regularDomain G) A := by
  have hm := ((massInterval G H).isOpen.preimage
    (continuous_subtype_val : Continuous ((↑) : ↥(regularDomain G) → ℝ))).measurableSet
  rw [massMeasure_def, Measure.restrict_apply' hm, Set.inter_eq_left.mpr hA]
theorem massMeasure_le_lebesgueOn (G H : ℝ → EReal) :
    massMeasure G H ≤ lebesgueOn (regularDomain G) := Measure.restrict_le_self
instance instIsLocallyFiniteMeasureMassMeasure (G H : ℝ → EReal) :
    IsLocallyFiniteMeasure (massMeasure G H) := by rw [massMeasure_def]; infer_instance
instance instSigmaFiniteMassMeasure (G H : ℝ → EReal) :
    SigmaFinite (massMeasure G H) := by rw [massMeasure_def]; infer_instance
instance instNullSingletonClassMassMeasure (G H : ℝ → EReal) :
    NullSingletonClass (massMeasure G H) :=
  ⟨fun x ↦ le_zero_iff.mp ((massMeasure_le_lebesgueOn G H {x}).trans_eq (measure_singleton x))⟩

/-- For any generalized-inverse pair `(G, H)`, pushing `massMeasure H G` forward along
`realRestrict H` recovers `assocMeasure G` on `regularDomain G`. -/
theorem pushforwardSub_massMeasure_eq_assocMeasure {G H : ℝ → EReal} (hGH : IsGenInvPair G H) :
    pushforwardSub (fun t ↦ realRestrict H t.1) (massMeasure H G) (regularDomain G) =
      assocMeasure G := by
  have hG : Monotone G := ((isGenInvPair_iff G H).mp hGH).1
  have hH : Monotone H := ((isGenInvPair_iff G H).mp hGH).2.1
  refine (ext_of_Ioc_opens (convex_regularDomain hG) _ _ fun a b _ ↦ ?_).symm
  rw [assocMeasure_Ioc hG a b, pushforwardSub_apply (measurable_realRestrict_coe hH)
    (massMeasure H G) measurableSet_Ioc, image_coe_Ioc (convex_regularDomain hG) a b,
    massMeasure_apply]
  let ra := realRestrict (rightVersion G) a.1
  let rb := realRestrict (rightVersion G) b.1
  let N : Set ℝ := {t : ℝ | leftVersion H t < rightVersion H t}
  have hN : volume N = 0 := (countable_leftVersion_lt_rightVersion hH).measure_zero volume
  let S : Set ℝ := (((↑) : ↥(regularDomain H) → ℝ) ''
    ((fun t : ↥(regularDomain H) ↦ realRestrict H t.1) ⁻¹' Set.Ioc a.1 b.1)) ∩
      (massInterval H G : Set ℝ)
  have hH_eq : ∀ t, t ∉ N → leftVersion H t = H t := fun t htN ↦
    le_antisymm (leftVersion_le hH t) ((le_rightVersion hH t).trans (not_lt.mp htN))
  have ha_r := mem_regularDomain_rightVersion hG a.2
  have hb_r := mem_regularDomain_rightVersion hG b.2
  have hsub₁ : Set.Ioo ra rb \ N ⊆ S := by
    rintro t ⟨⟨hrt₁, hrt₂⟩, htN⟩
    obtain ⟨_, s, _, hbs, _, hs⟩ := exists_lt_gt_mem_of_isOpen (regularDomain G).isOpen b.2
    have ht_MG : t ∈ (massInterval H G : Set ℝ) := by
      rw [massInterval_eq_of_isGenInvPair hGH.symm]
      refine ⟨(iInf_le (fun y : ↥(regularDomain G) ↦ G y) a).trans_lt
          ((le_rightVersion hG a.1).trans_lt (coe_realRestrict_of_mem_regularDomain ha_r ▸
            EReal.coe_lt_coe_iff.mpr hrt₁)),
        (coe_realRestrict_of_mem_regularDomain hb_r ▸ EReal.coe_lt_coe_iff.mpr hrt₂).trans_le
          ((rightVersion_le_of_lt hbs).trans
            (le_iSup (fun y : ↥(regularDomain G) ↦ G y) ⟨s, hs⟩))⟩
    have ht_IH := massInterval_le_regularDomain H G ht_MG
    have ha_lt : a.1 < realRestrict H t := by
      rw [← EReal.coe_lt_coe_iff, coe_realRestrict_of_mem_regularDomain ht_IH, ← hH_eq t htN,
        hGH.galois_lt' t a.1, ← coe_realRestrict_of_mem_regularDomain ha_r, EReal.coe_lt_coe_iff]
      exact hrt₁
    have hb_le : realRestrict H t ≤ b.1 := by
      rw [← EReal.coe_le_coe_iff, coe_realRestrict_of_mem_regularDomain ht_IH, ← hH_eq t htN,
        hGH.galois_le' t b.1, ← coe_realRestrict_of_mem_regularDomain hb_r, EReal.coe_le_coe_iff]
      exact hrt₂.le
    exact ⟨⟨⟨t, ht_IH⟩, ⟨ha_lt, hb_le⟩, rfl⟩, ht_MG⟩
  have hsub₂ : S \ N ⊆ Set.Ioc ra rb := by
    rintro t ⟨⟨⟨⟨t', ht'⟩, ht'I, rfl⟩, _⟩, htN⟩
    refine ⟨?_, ?_⟩
    · rw [← EReal.coe_lt_coe_iff, coe_realRestrict_of_mem_regularDomain ha_r,
        ← hGH.galois_lt' t' a.1, hH_eq t' htN, ← coe_realRestrict_of_mem_regularDomain ht',
        EReal.coe_lt_coe_iff]; exact ht'I.1
    · rw [← EReal.coe_le_coe_iff, coe_realRestrict_of_mem_regularDomain hb_r,
        ← hGH.galois_le' t' b.1, hH_eq t' htN, ← coe_realRestrict_of_mem_regularDomain ht',
        EReal.coe_le_coe_iff]; exact ht'I.2
  refine le_antisymm ?_ ?_
  · calc ENNReal.ofReal (rb - ra) = volume (Set.Ioo ra rb) := Real.volume_Ioo.symm
      _ = volume (Set.Ioo ra rb \ N) := (measure_sdiff_null hN).symm
      _ ≤ volume S := measure_mono hsub₁
  · calc volume S = volume (S \ N) := (measure_sdiff_null hN).symm
      _ ≤ volume (Set.Ioc ra rb) := measure_mono hsub₂
      _ = ENNReal.ofReal (rb - ra) := Real.volume_Ioc

/-- When `realRestrict H` is continuous on `regularDomain H`, `realRestrict H` is a left inverse
of `realRestrict G` on `massInterval G H`. -/
theorem realRestrict_comp_eq_self_of_continuousOn {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hcont : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ))
    {x : ℝ} (hx : x ∈ (massInterval G H : Set ℝ)) :
    realRestrict H (realRestrict G x) = x := by
  have hG : Monotone G := ((isGenInvPair_iff G H).mp hGH).1
  have hH : Monotone H := ((isGenInvPair_iff G H).mp hGH).2.1
  have hxG : x ∈ regularDomain G := massInterval_le_regularDomain G H hx
  obtain ⟨t, ht, hGt⟩ := interior_subset ((mem_massInterval_iff G H x).mp hx)
  have ht_eq : realRestrict G x = t := by
    rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain hxG, hGt]
  have hH_eq := leftVersion_eq_rightVersion_of_continuousOn hH hcont (ht_eq ▸ ht)
  have hle : leftVersion H (realRestrict G x) ≤ (x : EReal) := by
    rw [hGH.galois_le' (realRestrict G x) x, coe_realRestrict_of_mem_regularDomain hxG]
    exact le_rightVersion hG x
  have hge : (x : EReal) ≤ rightVersion H (realRestrict G x) := by
    rw [← hGH.galois_le x (realRestrict G x), coe_realRestrict_of_mem_regularDomain hxG]
    exact leftVersion_le hG x
  rw [hH_eq.1] at hle
  rw [← hH_eq.2] at hge
  rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain (ht_eq ▸ ht)]
  exact le_antisymm hle hge

/-- When `realRestrict H` is continuous on `regularDomain H`, `massInterval G H` coincides with
the interior of `realRestrict H '' regularDomain H`. -/
theorem massInterval_eq_interior_image_of_continuousOn {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hcont : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ)) :
    (massInterval G H : Set ℝ) = interior (realRestrict H '' (regularDomain H : Set ℝ)) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine interior_maximal (fun x hx ↦ ?_) (massInterval G H).isOpen
    obtain ⟨t, ht, hGt⟩ := interior_subset ((mem_massInterval_iff G H x).mp hx)
    have hGx : realRestrict G x = t := by
      rw [← EReal.coe_eq_coe_iff,
        coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H hx), hGt]
    exact ⟨realRestrict G x, hGx ▸ ht, realRestrict_comp_eq_self_of_continuousOn hGH hcont hx⟩
  · intro x hx
    obtain ⟨u, v, hux, hxv, hu, hv⟩ := exists_lt_gt_mem_of_isOpen isOpen_interior hx
    rcases interior_subset hu with ⟨t₁, ht₁, htu⟩
    rcases interior_subset hv with ⟨t₂, ht₂, htv⟩
    rw [massInterval_eq_of_isGenInvPair hGH]
    refine ⟨(iInf_le (fun y : ↥(regularDomain H) ↦ H y) ⟨t₁, ht₁⟩).trans_lt ?_,
      lt_of_lt_of_le ?_ (le_iSup (fun y : ↥(regularDomain H) ↦ H y) ⟨t₂, ht₂⟩)⟩
    · rw [← coe_realRestrict_of_mem_regularDomain ht₁, htu, EReal.coe_lt_coe_iff]; exact hux
    · rw [← coe_realRestrict_of_mem_regularDomain ht₂, htv, EReal.coe_lt_coe_iff]; exact hxv

private lemma continuousAt_realRestrict_of_leftVersion_eq_rightVersion {H : ℝ → EReal}
    (hH : Monotone H) {t : ℝ} (ht : t ∈ (regularDomain H : Set ℝ))
    (hrl : leftVersion H t = rightVersion H t) : ContinuousAt (realRestrict H) t := by
  have hle_t : leftVersion H t = H t :=
    le_antisymm (leftVersion_le hH t) (hrl ▸ le_rightVersion hH t)
  have ht_left := tendsto_nhdsLT_realRestrict hH ht
  have ht_right := tendsto_nhdsGT_realRestrict hH ht
  rw [show realRestrict (leftVersion H) t = realRestrict H t by
    rw [realRestrict_apply, hle_t, ← realRestrict_apply]] at ht_left
  rw [show realRestrict (rightVersion H) t = realRestrict H t by
    rw [realRestrict_apply, hrl.symm.trans hle_t, ← realRestrict_apply]] at ht_right
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨ht_left, ht_right⟩

/-- Continuity of `realRestrict H` on `regularDomain H`, surjectivity of `realRestrict H`
onto `massInterval G H`, injectivity of `realRestrict G` on `massInterval G H`, and strict
monotonicity of `realRestrict G` on `massInterval G H` are equivalent. -/
theorem tfae_continuousOn_realRestrict_of_isGenInvPair {G H : ℝ → EReal}
    (hGH : IsGenInvPair G H) :
    [ContinuousOn (realRestrict H) (regularDomain H : Set ℝ),
      Set.SurjOn (realRestrict H) (regularDomain H : Set ℝ) (massInterval G H : Set ℝ),
      Set.InjOn (realRestrict G) (massInterval G H : Set ℝ),
      StrictMonoOn (realRestrict G) (massInterval G H : Set ℝ)].TFAE := by
  have hG : Monotone G := ((isGenInvPair_iff G H).mp hGH).1
  have hH : Monotone H := ((isGenInvPair_iff G H).mp hGH).2.1
  tfae_have 1 → 2 := fun hcont x hx ↦ by
    obtain ⟨t, ht, hGt⟩ := interior_subset ((mem_massInterval_iff G H x).mp hx)
    have hGx : realRestrict G x = t := by
      rw [← EReal.coe_eq_coe_iff,
        coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H hx), hGt]
    exact ⟨realRestrict G x, hGx ▸ ht, realRestrict_comp_eq_self_of_continuousOn hGH hcont hx⟩
  tfae_have 2 → 3 := fun hsurj x₁ hx₁ x₂ hx₂ hGx ↦ by
    by_contra hne
    wlog hlt : x₁ < x₂ generalizing x₁ x₂
    · exact this x₂ hx₂ x₁ hx₁ hGx.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let c := realRestrict G x₁
    let y₁ := x₁ + (x₂ - x₁) / 3; let y₂ := x₁ + 2 * (x₂ - x₁) / 3
    let z₁ := (2 * y₁ + y₂) / 3; let z₂ := (y₁ + 2 * y₂) / 3
    have hxy₁ : x₁ < y₁ := by dsimp [y₁]; linarith
    have hy₁z₁ : y₁ < z₁ := by dsimp [y₁, y₂, z₁]; linarith
    have hz₁z₂ : z₁ < z₂ := by dsimp [y₁, y₂, z₁, z₂]; linarith
    have hz₂y₂ : z₂ < y₂ := by dsimp [y₁, y₂, z₂]; linarith
    have hy₂x₂ : y₂ < x₂ := by dsimp [y₂]; linarith
    have hconvM := convex_massInterval hG hH
    have hz₁_mem : z₁ ∈ (massInterval G H : Set ℝ) :=
      hconvM.ordConnected.out hx₁ hx₂ ⟨by dsimp [y₁, y₂, z₁]; linarith,
        by dsimp [y₁, y₂, z₁]; linarith⟩
    have hz₂_mem : z₂ ∈ (massInterval G H : Set ℝ) :=
      hconvM.ordConnected.out hx₁ hx₂ ⟨by dsimp [y₁, y₂, z₂]; linarith,
        by dsimp [y₁, y₂, z₂]; linarith⟩
    have hGc_const : ∀ w ∈ Set.Icc x₁ x₂, G w = (c : EReal) := fun w hw ↦ by
      have hw₁ := coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H hx₁)
      have hw₂ := coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H hx₂)
      exact le_antisymm ((hG hw.2).trans_eq (by rw [← hw₂, ← hGx])) (hw₁ ▸ hG hw.1)
    have hmiss : ∀ t ∈ (regularDomain H : Set ℝ), t ≠ c →
        realRestrict H t ∉ Set.Icc y₁ y₂ := fun t ht htc hmem ↦ by
      rcases lt_or_gt_of_ne htc with hlt_c | hgt_c
      · have hy₁_mem : leftVersion G y₁ = (c : EReal) := le_antisymm
          ((leftVersion_le hG y₁).trans_eq (hGc_const y₁ ⟨hxy₁.le, (hy₁z₁.trans (hz₁z₂.trans
            (hz₂y₂.trans hy₂x₂))).le⟩))
          ((hGc_const x₁ ⟨le_rfl, hlt.le⟩).symm.trans_le (le_leftVersion_of_lt hxy₁))
        have hHr := (hGH.galois_lt y₁ t).mp (hy₁_mem ▸ EReal.coe_lt_coe_iff.mpr hlt_c)
        have hHt : (realRestrict H t : EReal) < (y₁ : EReal) := by
          rw [coe_realRestrict_of_mem_regularDomain ht]
          exact (le_rightVersion hH t).trans_lt hHr
        exact (EReal.coe_lt_coe_iff.mp hHt).not_ge hmem.1
      · have hy₂_mem : rightVersion G y₂ = (c : EReal) := le_antisymm
          ((rightVersion_le_of_lt hy₂x₂).trans_eq (hGc_const x₂ ⟨hlt.le, le_rfl⟩))
          ((hGc_const y₂
            ⟨(hxy₁.trans (hy₁z₁.trans (hz₁z₂.trans hz₂y₂))).le, hy₂x₂.le⟩).symm.trans_le
            (le_rightVersion hG y₂))
        have hHl := (hGH.galois_lt' t y₂).mpr (hy₂_mem ▸ EReal.coe_lt_coe_iff.mpr hgt_c)
        have hHt : (y₂ : EReal) < (realRestrict H t : EReal) := by
          rw [coe_realRestrict_of_mem_regularDomain ht]; exact hHl.trans_le (leftVersion_le hH t)
        exact (EReal.coe_lt_coe_iff.mp hHt).not_ge hmem.2
    obtain ⟨t₁, ht₁, hHt₁⟩ := hsurj hz₁_mem
    obtain ⟨t₂, ht₂, hHt₂⟩ := hsurj hz₂_mem
    have ht₁_eq : t₁ = c := by_contra fun h ↦
      hmiss t₁ ht₁ h (hHt₁.symm ▸ ⟨hy₁z₁.le, (hz₁z₂.trans hz₂y₂).le⟩)
    have ht₂_eq : t₂ = c := by_contra fun h ↦
      hmiss t₂ ht₂ h (hHt₂.symm ▸ ⟨(hy₁z₁.trans hz₁z₂).le, hz₂y₂.le⟩)
    rw [ht₁_eq] at hHt₁; rw [ht₂_eq] at hHt₂; exact hz₁z₂.ne (hHt₁.symm.trans hHt₂)
  tfae_have 3 → 4 := fun hinj x hx y hy hxy ↦
    lt_of_le_of_ne (monotoneOn_realRestrict hG (massInterval_le_regularDomain G H hx)
      (massInterval_le_regularDomain G H hy) hxy.le) (fun heq ↦ hxy.ne (hinj hx hy heq))
  tfae_have 4 → 1 := fun hstrict ↦ fun t ht ↦ by
    refine (continuousAt_realRestrict_of_leftVersion_eq_rightVersion hH ht ?_).continuousWithinAt
    by_contra hne
    have hlt : leftVersion H t < rightVersion H t :=
      lt_of_le_of_ne ((leftVersion_le hH t).trans (le_rightVersion hH t)) hne
    have htl := mem_regularDomain_leftVersion hH ht
    have htr := mem_regularDomain_rightVersion hH ht
    let a := realRestrict (leftVersion H) t; let b := realRestrict (rightVersion H) t
    have hab : a < b := by
      rw [← EReal.coe_lt_coe_iff, coe_realRestrict_of_mem_regularDomain htl,
        coe_realRestrict_of_mem_regularDomain htr]; exact hlt
    obtain ⟨t₁, t₂, ht₁t, htt₂, ht₁, ht₂⟩ :=
      exists_lt_gt_mem_of_isOpen (regularDomain H).isOpen ht
    have h_in_M : ∀ x ∈ Set.Ioo a b, x ∈ (massInterval G H : Set ℝ) := fun x hx ↦ by
      rw [massInterval_eq_of_isGenInvPair hGH]
      exact ⟨(iInf_le (fun y : ↥(regularDomain H) ↦ H y) ⟨t₁, ht₁⟩).trans_lt
          ((le_leftVersion_of_lt ht₁t).trans_lt
            (coe_realRestrict_of_mem_regularDomain htl ▸ EReal.coe_lt_coe_iff.mpr hx.1)),
        (coe_realRestrict_of_mem_regularDomain htr ▸ EReal.coe_lt_coe_iff.mpr hx.2).trans_le
          ((rightVersion_le_of_lt htt₂).trans
            (le_iSup (fun y : ↥(regularDomain H) ↦ H y) ⟨t₂, ht₂⟩))⟩
    have hG_const : ∀ x ∈ Set.Ioo a b, realRestrict G x = t := fun x hx ↦ by
      obtain ⟨x', hax', hx'x⟩ := exists_between hx.1
      obtain ⟨x'', hxx'', hx''b⟩ := exists_between hx.2
      rw [← EReal.coe_eq_coe_iff,
        coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H (h_in_M x hx))]
      refine le_antisymm ?_ ?_
      · have hlt' : (x'' : EReal) ≤ rightVersion H t :=
          coe_realRestrict_of_mem_regularDomain htr ▸ EReal.coe_le_coe_iff.mpr hx''b.le
        exact (le_leftVersion_of_lt hxx'').trans ((hGH.galois_le x'' t).mpr hlt')
      · have hlt' : leftVersion H t ≤ (x' : EReal) :=
          coe_realRestrict_of_mem_regularDomain htl ▸ EReal.coe_le_coe_iff.mpr hax'.le
        exact ((hGH.galois_le' t x').mp hlt').trans (rightVersion_le_of_lt hx'x)
    let x₁ := a + (b - a) / 3; let x₂ := a + 2 * (b - a) / 3
    have hx₁ : x₁ ∈ Set.Ioo a b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
    have hx₂ : x₂ ∈ Set.Ioo a b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
    have hx₁₂ : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
    exact (hstrict (h_in_M x₁ hx₁) (h_in_M x₂ hx₂) hx₁₂).ne
      ((hG_const x₁ hx₁).trans (hG_const x₂ hx₂).symm)
  tfae_finish

/-- Continuity of `H : ℝ → EReal` on `regularDomain H` (in `EReal`) is equivalent to continuity of
`realRestrict H` on `regularDomain H`. -/
theorem continuousOn_iff_continuousOn_realRestrict (H : ℝ → EReal) :
    ContinuousOn H (regularDomain H : Set ℝ) ↔
      ContinuousOn (realRestrict H) (regularDomain H : Set ℝ) := by
  refine ⟨fun h t ht ↦ EReal.tendsto_coe.mp ((h t ht).congr
      (fun x hx ↦ coe_realRestrict_of_mem_regularDomain hx)
      (coe_realRestrict_of_mem_regularDomain ht)),
    fun h ↦ (continuous_coe_real_ereal.comp_continuousOn h).congr
      fun x hx ↦ (coe_realRestrict_of_mem_regularDomain hx).symm⟩

/-- For monotone `H : ℝ → EReal`, `assocMeasure H` has no single-point atoms iff `realRestrict H`
is continuous on `regularDomain H`. -/
theorem nullSingletonClass_assocMeasure_iff_continuousOn_realRestrict {H : ℝ → EReal}
    (hH : Monotone H) :
    NullSingletonClass (assocMeasure H) ↔
      ContinuousOn (realRestrict H) (regularDomain H : Set ℝ) := by
  refine ⟨fun hnull t ht ↦ ?_, fun hcont ↦ ⟨fun t ↦ ?_⟩⟩
  · have h0 := hnull.measure_singleton ⟨t, ht⟩
    rw [assocMeasure_singleton hH, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
    have hrl : leftVersion H t = rightVersion H t := le_antisymm
      ((leftVersion_le hH t).trans (le_rightVersion hH t))
      (by rw [← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_rightVersion hH ht),
            ← coe_realRestrict_of_mem_regularDomain (mem_regularDomain_leftVersion hH ht),
            EReal.coe_le_coe_iff]; exact h0)
    exact (continuousAt_realRestrict_of_leftVersion_eq_rightVersion hH ht hrl).continuousWithinAt
  · have hEq := leftVersion_eq_rightVersion_of_continuousOn hH hcont t.2
    rw [assocMeasure_singleton hH, realRestrict_apply, realRestrict_apply, hEq.1, hEq.2, sub_self,
      ENNReal.ofReal_zero]

/-- When `realRestrict H` is continuous on `regularDomain H`, `realRestrict G` maps
`massInterval G H` into `massInterval H G`. -/
theorem mapsTo_realRestrict_massInterval_of_continuousOn {G H : ℝ → EReal}
    (hGH : IsGenInvPair G H)
    (hcont : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ)) :
    Set.MapsTo (realRestrict G) (massInterval G H : Set ℝ) (massInterval H G : Set ℝ) := by
  have hstrict := ((tfae_continuousOn_realRestrict_of_isGenInvPair hGH).out 1 4).mp hcont
  intro x hx
  obtain ⟨u, v, hux, hxv, hu, hv⟩ := exists_lt_gt_mem_of_isOpen (massInterval G H).isOpen hx
  rw [massInterval_eq_of_isGenInvPair hGH.symm]
  have hGu := coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H hu)
  have hGv := coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain G H hv)
  exact ⟨(iInf_le (fun y : ↥(regularDomain G) ↦ G y) ⟨u,
    massInterval_le_regularDomain G H hu⟩).trans_lt
      (hGu ▸ EReal.coe_lt_coe_iff.mpr (hstrict hu hx hux)),
    (EReal.coe_lt_coe_iff.mpr (hstrict hx hv hxv)).trans_le
      (hGv.symm ▸ le_iSup (fun y : ↥(regularDomain G) ↦ G y)
        ⟨v, massInterval_le_regularDomain G H hv⟩)⟩

/-- If `realRestrict H` is continuous on `regularDomain H`, then pushing `assocMeasure H`
forward along `realRestrict H` recovers `massMeasure G H` on `regularDomain G`. -/
theorem pushforwardSub_assocMeasure_eq_massMeasure {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hcont : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ)) :
    pushforwardSub (fun t ↦ realRestrict H t.1) (assocMeasure H) (regularDomain G) =
      massMeasure G H := by
  have hG : Monotone G := ((isGenInvPair_iff G H).mp hGH).1
  have hH : Monotone H := ((isGenInvPair_iff G H).mp hGH).2.1
  rw [← pushforwardSub_massMeasure_eq_assocMeasure hGH.symm]
  have hfV : ∀ᵐ x ∂(massMeasure G H), realRestrict G x.1 ∈ (regularDomain H : Set ℝ) := by
    filter_upwards [mem_ae_iff.mpr (massMeasure_compl_massInterval G H)] with x hxM
    obtain ⟨t, ht, hGt⟩ := interior_subset ((mem_massInterval_iff G H x.1).mp hxM)
    have hGx : realRestrict G x.1 = t := by
      rw [← EReal.coe_eq_coe_iff, coe_realRestrict_of_mem_regularDomain x.2, hGt]
    exact hGx ▸ ht
  have hgh : ∀ᵐ x ∂(massMeasure G H),
      ∀ ht : realRestrict G x.1 ∈ (regularDomain H : Set ℝ),
        realRestrict H (⟨realRestrict G x.1, ht⟩ : ↥(regularDomain H)).1 = x.1 := by
    filter_upwards [mem_ae_iff.mpr (massMeasure_compl_massInterval G H)] with x hxM _
    exact realRestrict_comp_eq_self_of_continuousOn hGH hcont hxM
  rw [pushforwardSub_comp (measurable_realRestrict_coe hG) (measurable_realRestrict_coe hH)
    measurable_subtype_coe hfV hgh, pushforwardSub_val_self]

/-- `PaperLib.MeasureTheory.assocMeasure G` assigns zero mass to the complement of
`supportInterval G H` inside `regularDomain G`. -/
theorem assocMeasure_compl_supportInterval_eq_zero {G H : ℝ → EReal} (hGH : IsGenInvPair G H) :
    assocMeasure G (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (supportInterval G H)ᶜ) = 0 := by
  have hH : Monotone H := ((isGenInvPair_iff G H).mp hGH).2.1
  rw [← pushforwardSub_massMeasure_eq_assocMeasure hGH]
  have hopen := (isClosed_supportInterval G H).isOpen_compl.preimage
    (continuous_subtype_val : Continuous ((↑) : ↥(regularDomain G) → ℝ))
  rw [pushforwardSub_apply (measurable_realRestrict_coe hH) (massMeasure H G) hopen.measurableSet,
    massMeasure_apply]
  suffices hempty :
      (((↑) : ↥(regularDomain H) → ℝ) '' ((fun t ↦ realRestrict H t.1) ⁻¹'
        (((↑) : ↥(regularDomain G) → ℝ) ''
          (((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (supportInterval G H)ᶜ)))) ∩
        (massInterval H G : Set ℝ) = ∅ by
    rw [hempty, measure_empty]
  rw [Set.eq_empty_iff_forall_notMem]
  rintro t ⟨⟨⟨t', ht'⟩, ⟨x, hx, hxt⟩, rfl⟩, ht_MG⟩
  have hmemS : realRestrict H t' ∈ supportInterval G H := by
    rw [mem_supportInterval_iff, coe_realRestrict_of_mem_regularDomain ht']
    exact ⟨iInf_le (fun y : ↥(massInterval H G) ↦ H y) ⟨t', ht_MG⟩,
      le_iSup (fun y : ↥(massInterval H G) ↦ H y) ⟨t', ht_MG⟩⟩
  exact hx (hxt.symm ▸ hmemS)

/-- The topological support of `assocMeasure G` lies in the preimage of `supportInterval G H`. -/
theorem support_assocMeasure_subset_supportInterval {G H : ℝ → EReal} (hGH : IsGenInvPair G H) :
    (assocMeasure G).support ⊆
      ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (supportInterval G H) := by
  refine Measure.support_subset_of_isClosed
    ((isClosed_supportInterval G H).preimage continuous_subtype_val) ?_
  rw [mem_ae_iff]; exact assocMeasure_compl_supportInterval_eq_zero hGH

/-- The topological support of `Measure.map Subtype.val (assocMeasure G)` lies in
`supportInterval G H`. -/
theorem support_map_assocMeasure_subset_supportInterval {G H : ℝ → EReal} (hGH : IsGenInvPair G H) :
    ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support ⊆
      supportInterval G H := by
  refine Measure.support_subset_of_isClosed (isClosed_supportInterval G H) ?_
  rw [mem_ae_iff, Measure.map_apply measurable_subtype_coe
    (isClosed_supportInterval G H).isOpen_compl.measurableSet]
  exact assocMeasure_compl_supportInterval_eq_zero hGH

private lemma mem_support_map_assocMeasure_of_not_lt {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hIG : (regularDomain G : Set ℝ) = Set.univ) {x : ℝ} (hx : x ∈ supportInterval G H)
    (hxnot : x ∉ ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support)
    (hright : ∀ y ∈ ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support, x < y) :
    False := by
  have hG : Monotone G := ((isGenInvPair_iff G H).mp hGH).1
  let μ := (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)
  obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hxnot
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let x' := x + δ / 2; have hxx' : x < x' := by dsimp [x']; linarith
  have hIic_zero : μ (Set.Iic x') = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null Measure.measure_compl_support
      (measure_mono_null hball hU_zero))
    rcases lt_or_ge y x with hyx | hxy
    · exact Or.inl fun hy_s ↦ hyx.not_gt (hright y hy_s)
    · exact Or.inr (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; rw [Set.mem_Iic] at hy; dsimp only [x'] at hy
        constructor <;> linarith))
  have hconst : ∀ z ≤ x', realRestrict (rightVersion G) z = realRestrict (rightVersion G) x' := by
    intro z hz
    have hIoc0 : μ (Set.Ioc z x') = 0 := measure_mono_null Set.Ioc_subset_Iic_self hIic_zero
    rw [map_val_assocMeasure_Ioc hG hIG, ENNReal.ofReal_eq_zero, sub_nonpos] at hIoc0
    have hzr := mem_regularDomain_rightVersion hG (hIG ▸ Set.mem_univ z)
    have hx'r := mem_regularDomain_rightVersion hG (hIG ▸ Set.mem_univ x')
    have hle : realRestrict (rightVersion G) z ≤ realRestrict (rightVersion G) x' := by
      rw [← EReal.coe_le_coe_iff, coe_realRestrict_of_mem_regularDomain hzr,
        coe_realRestrict_of_mem_regularDomain hx'r]; exact monotone_rightVersion G hz
    exact le_antisymm hle hIoc0
  let c := realRestrict (rightVersion G) x'
  have hr_const : ∀ z < x', rightVersion G z = (c : EReal) := fun z hz ↦ by
    rw [← coe_realRestrict_of_mem_regularDomain
      (mem_regularDomain_rightVersion hG (hIG ▸ Set.mem_univ z)), hconst z hz.le]
  let zmid := (x + x') / 2
  have hxz : x < zmid := by dsimp [zmid]; linarith
  have hzx' : zmid < x' := by dsimp [zmid]; linarith
  have hG_const : ∀ w < x', G w = (c : EReal) := fun w hw ↦ by
    obtain ⟨w₁, hw₁w⟩ := exists_lt w
    exact le_antisymm ((le_rightVersion hG w).trans_eq (hr_const w hw))
      ((hr_const w₁ (hw₁w.trans hw)).symm.trans_le (rightVersion_le_of_lt hw₁w))
  have hinf_eq : (⨅ w : ↥(regularDomain G : Set ℝ), G w) = (c : EReal) := by
    refine le_antisymm ((iInf_le (fun w : ↥(regularDomain G : Set ℝ) ↦ G w)
      ⟨zmid, hIG ▸ Set.mem_univ _⟩).trans_eq (hG_const zmid hzx')) (le_iInf fun ⟨w, _⟩ ↦ ?_)
    rcases lt_or_ge w x' with hwx' | hx'w
    · exact (hG_const w hwx').ge
    · exact (hG_const zmid hzx').symm.trans_le (hG (hzx'.le.trans hx'w))
  have hbound : (zmid : EReal) ≤ ⨅ t : ↥(massInterval H G), H t := by
    refine le_iInf fun ⟨t, ht⟩ ↦ ?_
    rw [← SetLike.mem_coe, massInterval_eq_of_isGenInvPair hGH.symm] at ht
    have hrz : rightVersion G zmid < (t : EReal) := (hr_const zmid hzx').symm ▸ (hinf_eq ▸ ht.1)
    exact ((hGH.galois_lt' t zmid).mpr hrz).le.trans
      (leftVersion_le ((isGenInvPair_iff G H).mp hGH).2.1 t)
  rw [mem_supportInterval_iff] at hx
  exact (EReal.coe_lt_coe_iff.mpr hxz).not_ge (hx.1.trans' hbound)

private lemma mem_support_map_assocMeasure_of_not_gt {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    (hIG : (regularDomain G : Set ℝ) = Set.univ) {x : ℝ} (hx : x ∈ supportInterval G H)
    (hxnot : x ∉ ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support)
    (hleft : ∀ y ∈ ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support, y < x) :
    False := by
  have hG : Monotone G := ((isGenInvPair_iff G H).mp hGH).1
  have hH : Monotone H := ((isGenInvPair_iff G H).mp hGH).2.1
  let μ := (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)
  obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hxnot
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let x' := x - δ / 2; have hx'x : x' < x := by dsimp [x']; linarith
  have hIci_zero : μ (Set.Ici x') = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null Measure.measure_compl_support
      (measure_mono_null hball hU_zero))
    rcases lt_or_ge x y with hxy | hyx
    · exact Or.inl fun hy_s ↦ hxy.not_gt (hleft y hy_s)
    · exact Or.inr (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; rw [Set.mem_Ici] at hy; dsimp only [x'] at hy
        constructor <;> linarith))
  have hconst : ∀ z ≥ x', realRestrict (rightVersion G) z = realRestrict (rightVersion G) x' := by
    intro z hz
    have hIoc0 : μ (Set.Ioc x' z) = 0 := measure_mono_null (fun _ h ↦ h.1.le) hIci_zero
    rw [map_val_assocMeasure_Ioc hG hIG, ENNReal.ofReal_eq_zero, sub_nonpos] at hIoc0
    have hzr := mem_regularDomain_rightVersion hG (hIG ▸ Set.mem_univ z)
    have hx'r := mem_regularDomain_rightVersion hG (hIG ▸ Set.mem_univ x')
    have hle : realRestrict (rightVersion G) x' ≤ realRestrict (rightVersion G) z := by
      rw [← EReal.coe_le_coe_iff, coe_realRestrict_of_mem_regularDomain hx'r,
        coe_realRestrict_of_mem_regularDomain hzr]; exact monotone_rightVersion G hz
    exact le_antisymm hIoc0 hle
  let c := realRestrict (rightVersion G) x'
  have hr_const : ∀ z ≥ x', rightVersion G z = (c : EReal) := fun z hz ↦ by
    rw [← coe_realRestrict_of_mem_regularDomain
      (mem_regularDomain_rightVersion hG (hIG ▸ Set.mem_univ z)), hconst z hz]
  let zmid := (x' + x) / 2
  have hx'z : x' < zmid := by dsimp [zmid]; linarith
  have hzx : zmid < x := by dsimp [zmid]; linarith
  have hG_const : ∀ w > x', G w = (c : EReal) := fun w hw ↦ by
    obtain ⟨w₁, hx'w₁, hw₁w⟩ := exists_between hw
    exact le_antisymm ((le_rightVersion hG w).trans_eq (hr_const w hw.le))
      ((hr_const w₁ hx'w₁.le).symm.trans_le (rightVersion_le_of_lt hw₁w))
  have hsup_eq : (⨆ w : ↥(regularDomain G : Set ℝ), G w) = (c : EReal) := by
    refine le_antisymm (iSup_le fun ⟨w, _⟩ ↦ ?_) ((hG_const zmid hx'z).symm.trans_le
      (le_iSup (fun w : ↥(regularDomain G : Set ℝ) ↦ G w) ⟨zmid, hIG ▸ Set.mem_univ _⟩))
    rcases le_or_gt w x' with hwx' | hx'w
    · exact (hG (hwx'.trans hx'z.le)).trans_eq (hG_const zmid hx'z)
    · exact (hG_const w hx'w).le
  have hl_zmid : leftVersion G zmid = (c : EReal) := by
    obtain ⟨w₁, hx'w₁, hw₁z⟩ := exists_between hx'z
    exact le_antisymm ((leftVersion_le hG zmid).trans_eq (hG_const zmid hx'z))
      ((hG_const w₁ hx'w₁).symm.trans_le (le_leftVersion_of_lt hw₁z))
  have hbound : (⨆ t : ↥(massInterval H G), H t) ≤ (zmid : EReal) := by
    refine iSup_le fun ⟨t, ht⟩ ↦ ?_
    rw [← SetLike.mem_coe, massInterval_eq_of_isGenInvPair hGH.symm] at ht
    have htl : (t : EReal) < leftVersion G zmid := hl_zmid.symm ▸ (hsup_eq ▸ ht.2)
    exact (le_rightVersion hH t).trans ((hGH.galois_lt zmid t).mp htl).le
  rw [mem_supportInterval_iff] at hx
  exact (EReal.coe_lt_coe_iff.mpr hzx).not_ge (hx.2.trans hbound)

/-- When `(regularDomain G : Set ℝ) = Set.univ` and the support of
`Measure.map Subtype.val (assocMeasure G)` is convex, it coincides with `supportInterval G H`. -/
theorem support_map_assocMeasure_eq_supportInterval_of_convex {G H : ℝ → EReal}
    (hGH : IsGenInvPair G H) (hIG : (regularDomain G : Set ℝ) = Set.univ)
    (hconv : Convex ℝ
      ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support) :
    ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support =
      supportInterval G H := by
  refine Set.Subset.antisymm (support_map_assocMeasure_subset_supportInterval hGH) ?_
  by_cases hMH : (massInterval H G : Set ℝ).Nonempty
  swap
  · intro x hx; exfalso
    rw [mem_supportInterval_iff, Set.not_nonempty_iff_eq_empty.mp hMH, iInf_of_empty,
      top_le_iff] at hx
    exact EReal.coe_ne_top x hx.1
  intro x hx; by_contra hxnot
  have hdisj :
      (∀ y ∈ ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support, x < y) ∨
      (∀ y ∈ ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support, y < x) := by
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨⟨y₁, hy₁, hy₁x⟩, ⟨y₂, hy₂, hxy₂⟩⟩
    exact hxnot (hconv.ordConnected.out hy₁ hy₂ ⟨hy₁x, hxy₂⟩)
  rcases hdisj with hright | hleft
  · exact mem_support_map_assocMeasure_of_not_lt hGH hIG hx hxnot hright
  · exact mem_support_map_assocMeasure_of_not_gt hGH hIG hx hxnot hleft

end MassAndSupport

/-! ### Non-vacuity and separation examples -/

section Examples

-- Non-vacuity and separation example on the unit step function.
example :
    let G : ℝ → EReal := fun x ↦ if x < 0 then 0 else 1
    let H : ℝ → EReal := fun t ↦ if t ≤ 0 then ⊥ else if t ≤ 1 then 0 else ⊤
    (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ) = Measure.dirac 0 ∧
      pushforwardSub (fun t ↦ realRestrict H t.1) (massMeasure H G) (regularDomain G) =
        assocMeasure G ∧
      pushforwardSub (fun t ↦ realRestrict H t.1) (assocMeasure H) (regularDomain G) =
        massMeasure G H ∧
      ContinuousOn (realRestrict H) (regularDomain H : Set ℝ) ∧
      ¬ ContinuousOn (realRestrict G) (regularDomain G : Set ℝ) ∧
      ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support = supportInterval G H := by
  intro G H
  have hG : Monotone G := fun _ _ _ ↦ by
    dsimp [G]; split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
  have hHm : Monotone H := fun _ _ _ ↦ by
    dsimp [H]; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | linarith
  have hr : ∀ x : ℝ, rightVersion G x = G x := fun x ↦ le_antisymm
    (by rw [rightVersion_apply]; by_cases hx : x < 0 <;>
        [exact sInf_le ⟨x / 2, (by linarith : x < x / 2),
           by simp [G, hx, show x / 2 < 0 by linarith]⟩;
         exact sInf_le ⟨x + 1, lt_add_one x, by simp [G, hx, show ¬ x + 1 < 0 by linarith]⟩])
    (le_rightVersion hG x)
  have hl_eq : leftGenInv G = H := by
    ext t; refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) ?_
    · obtain ⟨x, hHx, hxl⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      rw [leftGenInv_apply] at hxl; dsimp [H] at hHx; split_ifs at hHx with ht0 ht1
      · exact hxl.not_ge (sInf_le ⟨x, by dsimp [G]; split_ifs <;> exact_mod_cast (by linarith),
          rfl⟩)
      · exact hHx.not_ge (hxl.le.trans (sInf_le ⟨0,
          by simp [G, show (t : EReal) ≤ 1 by exact_mod_cast ht1], rfl⟩))
      · simp at hHx
    · rw [leftGenInv_apply, le_sInf_iff]; rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_ofPred_eq, G] at hx; dsimp [H]; split_ifs with ht0 ht1
      · exact bot_le
      · by_cases hx0 : x < 0
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hx0).elim] at hx
          exact absurd (EReal.coe_le_coe_iff.mp hx) (by linarith)
        · exact EReal.coe_nonneg.mpr (not_lt.mp hx0)
      · exfalso; split_ifs at hx <;> exact absurd (EReal.coe_le_coe_iff.mp hx) (by linarith)
  have hGH : IsGenInvPair G H := (isGenInvPair_iff G H).mpr
    ⟨hG, hHm, hl_eq.le, hl_eq ▸ leftGenInv_le_rightGenInv⟩
  have hIG : (regularDomain G : Set ℝ) = Set.univ := by
    rw [coe_regularDomain, show G ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.univ from eq_univ_of_forall
      fun x ↦ by by_cases hx : x < 0 <;> [exact ⟨0, by simp [G, hx]⟩; exact ⟨1, by simp [G, hx]⟩],
      interior_univ]
  have hIH : (regularDomain H : Set ℝ) = Set.Ioo 0 1 := by
    rw [coe_regularDomain, show H ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.Ioc 0 1 from by
      ext t; simp only [Set.mem_preimage, Set.mem_range, Set.mem_Ioc, H]
      split_ifs with ht0 ht1 <;> simp_all [lt_of_not_ge], interior_Ioc]
  have hdirac : (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ) = Measure.dirac 0 := by
    have := isLocallyFiniteMeasure_map_val_assocMeasure hIG
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    have hGr : ∀ x : ℝ, realRestrict (rightVersion G) x = if x < 0 then 0 else 1 := fun x ↦ by
      rw [realRestrict_apply, hr x]; dsimp [G]; split_ifs <;> simp
    rw [map_val_assocMeasure_Ioc hG hIG, hGr a, hGr b, Measure.dirac_apply' _ measurableSet_Ioc]
    by_cases ha : a < 0 <;> by_cases hb : b < 0
    · simp [ha, hb, show ¬ ((0 : ℝ) ∈ Set.Ioc a b) from fun h ↦ hb.not_ge h.2]
    · simp [ha, hb, show (0 : ℝ) ∈ Set.Ioc a b from ⟨ha, not_lt.mp hb⟩]
    · linarith
    · simp [ha, hb, show ¬ ((0 : ℝ) ∈ Set.Ioc a b) from fun h ↦ ha h.1]
  have hcontH : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by
      rw [hIH] at ht; simp [H, realRestrict_apply, not_le.mpr ht.1, ht.2.le]
  have hncontG : ¬ ContinuousOn (realRestrict G) (regularDomain G : Set ℝ) := fun hcont ↦ by
    have heq := leftVersion_eq_rightVersion_of_continuousOn hG hcont (hIG ▸ Set.mem_univ 0)
    have hl0 : leftVersion G 0 = 0 := le_antisymm
      (leftVersion_apply G 0 ▸ sSup_le fun _ ⟨y, hy, hyG⟩ ↦ hyG ▸ by simp [G, show y < 0 from hy])
      (leftVersion_apply G 0 ▸ le_sSup ⟨-1, by norm_num, by simp [G]⟩)
    exact (show leftVersion G 0 < rightVersion G 0 by rw [hl0, hr 0]; simp [G]).ne
      (heq.1.trans heq.2)
  exact ⟨hdirac, pushforwardSub_massMeasure_eq_assocMeasure hGH,
    pushforwardSub_assocMeasure_eq_massMeasure hGH hcontH, hcontH, hncontG,
    support_map_assocMeasure_eq_supportInterval_of_convex hGH hIG
      (by rw [hdirac, Measure.support_dirac, isClosed_singleton.closure_eq]
          exact convex_singleton 0)⟩
-- Non-vacuity example on `realExtend (Set.Ioo 0 1) id` and its continuous generalized inverse.
example :
    let G : ℝ → EReal := realExtend (Set.Ioo (0 : ℝ) 1) id
    let H : ℝ → EReal := fun t ↦ ((min (max t 0) 1 : ℝ) : EReal)
    assocMeasure G = lebesgueOn (regularDomain G) ∧ massMeasure G H = lebesgueOn (regularDomain G) ∧
      ContinuousOn (realRestrict H) (regularDomain H : Set ℝ) ∧
      pushforwardSub (fun t ↦ realRestrict H t.1) (assocMeasure H) (regularDomain G) =
        massMeasure G H ∧
      ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support = supportInterval G H := by
  intro G H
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
        · rw [show G z = (z : EReal) from realExtend_of_mem _ _ ⟨hz0, hz1⟩, EReal.coe_le_coe_iff]
          exact (le_max_left t 0).trans (lt_of_not_ge fun h ↦ htz.not_ge (le_min h hz1.le)).le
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
  have hIG : (regularDomain G : Set ℝ) = Set.Ioo 0 1 := regularDomain_realExtend isOpen_Ioo id
  have hIH : (regularDomain H : Set ℝ) = Set.univ := by
    rw [coe_regularDomain, show H ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.univ from
      eq_univ_of_forall fun t ↦ ⟨min (max t 0) 1, rfl⟩, interior_univ]
  have hMG : (massInterval G H : Set ℝ) = Set.Ioo 0 1 := by
    rw [coe_massInterval, hIH, Set.image_univ, ← coe_regularDomain, hIG]
  have hMH : (massInterval H G : Set ℝ) = Set.Ioo 0 1 := by
    rw [coe_massInterval, show H ⁻¹' (((↑) : ℝ → EReal) '' (regularDomain G : Set ℝ)) =
      Set.Ioo 0 1 from by
        ext t; simp only [hIG, Set.mem_preimage, Set.mem_image, Set.mem_Ioo, H,
          EReal.coe_eq_coe_iff]
        refine ⟨fun ⟨r, hr, hrt⟩ ↦ ?_, fun ht ↦ ⟨t, ht, by simp [ht.1.le, ht.2.le]⟩⟩
        rw [hrt] at hr
        exact ⟨lt_of_not_ge fun h ↦ by simp [h] at hr, lt_of_not_ge fun h ↦ by simp [h] at hr⟩,
      isOpen_Ioo.interior_eq]
  have hassoc : assocMeasure G = lebesgueOn (regularDomain G) := by
    refine ext_of_Ioc_opens (convex_regularDomain hG) _ _ fun a b _ ↦ ?_
    have hGr : ∀ x ∈ (regularDomain G : Set ℝ), realRestrict (rightVersion G) x = x := fun x hx ↦
      tendsto_nhds_unique (tendsto_nhdsGT_realRestrict hG hx) (continuousWithinAt_id.tendsto.congr'
        (by filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hIG ▸ hx))] with y hy
            exact (realRestrict_realExtend id hy).symm))
    rw [assocMeasure_Ioc hG, lebesgueOn_Ioc (convex_regularDomain hG), hGr a.1 a.2, hGr b.1 b.2]
  have hmass : massMeasure G H = lebesgueOn (regularDomain G) := by
    rw [massMeasure_def, show ((↑) : ↥(regularDomain G) → ℝ) ⁻¹' (massInterval G H : Set ℝ) =
      Set.univ from Set.eq_univ_of_forall fun x ↦ by rw [hMG, ← hIG]; exact x.2,
      Measure.restrict_univ]
  have hcontH : ContinuousOn (realRestrict H) (regularDomain H : Set ℝ) := by
    rw [show realRestrict H = fun t ↦ min (max t 0) 1 from funext fun t ↦ by
      rw [realRestrict_apply, EReal.toReal_coe]]
    exact ((continuous_id.max continuous_const).min continuous_const).continuousOn
  have hsupp : ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support =
      supportInterval G H := by
    have hmap : (assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ) =
        volume.restrict (Set.Ioo (0 : ℝ) 1) := by
      rw [hassoc, lebesgueOn_def]
      change (volume.comap ((↑) : ↥(regularDomain G : Set ℝ) → ℝ)).map
        ((↑) : ↥(regularDomain G : Set ℝ) → ℝ) = volume.restrict (Set.Ioo (0 : ℝ) 1)
      rw [map_comap_subtype_coe (regularDomain G).isOpen.measurableSet, hIG]
    have hpre : interior (G ⁻¹' (((↑) : ℝ → EReal) '' (massInterval H G : Set ℝ))) =
        Set.Ioo 0 1 := by
      rw [hMH]; refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal
        (fun x hx ↦ ⟨x, hx, (realExtend_of_mem (Set.Ioo 0 1) id hx).symm⟩) isOpen_Ioo)
      obtain ⟨_, _, hGx⟩ := interior_subset hx; dsimp [G] at hGx; by_contra hxI
      by_cases hb : ∀ z ∈ Set.Ioo (0 : ℝ) 1, x ≤ z
      · rw [realExtend_of_notMem_forall_le (Set.Ioo 0 1) id hxI hb] at hGx; simp at hGx
      · push Not at hb
        rw [realExtend_of_notMem_exists_lt (Set.Ioo 0 1) id hxI hb] at hGx; simp at hGx
    rw [hmap, Measure.support_restrict_of_isOpen volume isOpen_Ioo,
      supportInterval_eq_closure_interior_preimage_of_nonempty hGH
        (hpre.symm ▸ ⟨1 / 2, by norm_num⟩), hpre]
  exact ⟨hassoc, hmass, hcontH, pushforwardSub_assocMeasure_eq_massMeasure hGH hcontH, hsupp⟩
-- Empty-mass-interval separation example: for `G ≡ 0`, `massInterval H G`, `assocMeasure G`,
-- and `supportInterval G H` are all trivial (`∅`, `0`, `∅`).
example :
    let G : ℝ → EReal := fun _ ↦ 0
    let H : ℝ → EReal := fun t ↦ if t ≤ 0 then ⊥ else ⊤
    IsGenInvPair G H ∧ (regularDomain G : Set ℝ) = Set.univ ∧
      (massInterval H G : Set ℝ) = ∅ ∧ assocMeasure G = 0 ∧ supportInterval G H = ∅ ∧
      ((assocMeasure G).map ((↑) : ↥(regularDomain G) → ℝ)).support = supportInterval G H := by
  intro G H
  have hGm : Monotone G := fun _ _ _ ↦ le_rfl
  have hHm : Monotone H := fun _ _ hab ↦ by
    dsimp [H]; split_ifs <;> first | exact le_rfl | exact bot_le | linarith
  have hleft : leftGenInv G = H := by
    ext t; rw [leftGenInv_apply]; dsimp [G, H]; by_cases ht : t ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
      refine le_antisymm (le_of_not_gt fun hbot ↦ ?_) bot_le
      obtain ⟨r, _, hr⟩ := EReal.lt_iff_exists_real_btwn.mp hbot
      exact hr.not_ge ((sInf_le (mem_image_of_mem ((↑) : ℝ → EReal)
        (show (r - 1 : ℝ) ∈ {_x : ℝ | (t : EReal) ≤ 0} from EReal.coe_nonpos.mpr ht))).trans
          (EReal.coe_le_coe_iff.mpr (by linarith)))
    · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim,
        show {_x : ℝ | (t : EReal) ≤ 0} = ∅ from by ext _x; simp [EReal.coe_nonpos, not_le.mp ht],
        Set.image_empty, sInf_empty]
  have hGH : IsGenInvPair G H := (isGenInvPair_iff G H).mpr
    ⟨hGm, hHm, hleft.le, hleft ▸ leftGenInv_le_rightGenInv⟩
  have hIG : (regularDomain G : Set ℝ) = Set.univ := by
    rw [coe_regularDomain, show G ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.univ from
      eq_univ_of_forall fun _ ↦ ⟨0, rfl⟩, interior_univ]
  have hMH : (massInterval H G : Set ℝ) = ∅ := by
    rw [massInterval_eq_of_isGenInvPair hGH.symm]; refine Set.eq_empty_of_forall_notMem fun t h ↦ ?_
    have hi : (⨅ y : ↥(regularDomain G : Set ℝ), G y) = 0 := le_antisymm
      (iInf_le (fun y : ↥(regularDomain G : Set ℝ) ↦ G y) ⟨0, hIG ▸ Set.mem_univ 0⟩)
      (le_iInf fun _ ↦ le_rfl)
    have hs : (⨆ y : ↥(regularDomain G : Set ℝ), G y) = 0 := le_antisymm (iSup_le fun _ ↦ le_rfl)
      (le_iSup (fun y : ↥(regularDomain G : Set ℝ) ↦ G y) ⟨0, hIG ▸ Set.mem_univ 0⟩)
    have hlt := h.1.trans h.2; rw [hi, hs] at hlt; exact hlt.false
  have hassoc : assocMeasure G = 0 := by
    refine ext_of_Ioc_opens (convex_regularDomain hGm) _ _ fun a b _ ↦ ?_
    have hr : ∀ x : ℝ, realRestrict (rightVersion G) x = 0 := fun x ↦ by
      rw [realRestrict_apply, show rightVersion G x = 0 from le_antisymm
        (rightVersion_apply G x ▸ sInf_le ⟨x + 1, lt_add_one x, rfl⟩)
        (rightVersion_apply G x ▸ le_sInf fun _ ⟨_, _, hyG⟩ ↦ hyG ▸ le_rfl), EReal.toReal_zero]
    rw [assocMeasure_Ioc hGm, hr a.1, hr b.1]; simp
  have hSG : supportInterval G H = ∅ := by
    rw [supportInterval_def, hMH, iInf_of_empty]
    exact Set.eq_empty_of_forall_notMem fun x ⟨hx, _⟩ ↦ EReal.coe_ne_top x (top_le_iff.mp hx)
  exact ⟨hGH, hIG, hMH, hassoc, hSG, by rw [hassoc, Measure.map_zero, Measure.support_zero, hSG]⟩
end Examples
end PaperLib.MeasureTheory
