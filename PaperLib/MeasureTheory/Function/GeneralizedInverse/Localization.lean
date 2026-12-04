module

public import PaperLib.MeasureTheory.Function.GeneralizedInverse.Measure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import PaperLib.MeasureTheory.Function.GeneralizedInverse.LebesgueDecomposition
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Interval Localization for Generalized Inverses

Localization of a generalized-inverse pair `(G, H)` to an open convex subinterval
`I ≤ regularDomain H` via `realExtend (I : Set ℝ) (realRestrict H)` and `leftGenInv`,
identifying the localized mass interval, one-sided versions, pullback associated measures, and
Radon–Nikodym derivatives:

* Characterization of `interior (G ⁻¹' ((↑) '' U))` (`interior_preimage_open_convex_eq`).
* Identification of the localized mass interval (`massInterval_realExtend_eq`), domain
  inclusions (`interior_preimage_le_regularDomain`,
  `interior_preimage_le_regularDomain_leftGenInv`), one-sided versions
  (`leftVersion_leftGenInv_realExtend_eq`, `rightVersion_leftGenInv_realExtend_eq`), pullback
  associated measures (`comap_assocMeasure_realExtend_eq`), and Radon–Nikodym derivatives
  (`rnDeriv_assocMeasure_realExtend_ae_eq`).

## Main definitions

* `PaperLib.MeasureTheory.interior_preimage_open_convex_eq`
* `PaperLib.MeasureTheory.massInterval_realExtend_eq`
* `PaperLib.MeasureTheory.leftVersion_leftGenInv_realExtend_eq`
* `PaperLib.MeasureTheory.rightVersion_leftGenInv_realExtend_eq`
* `PaperLib.MeasureTheory.interior_preimage_le_regularDomain`
* `PaperLib.MeasureTheory.interior_preimage_le_regularDomain_leftGenInv`
* `PaperLib.MeasureTheory.comap_assocMeasure_realExtend_eq`
* `PaperLib.MeasureTheory.rnDeriv_assocMeasure_realExtend_ae_eq`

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

private lemma exists_coe_eq_of_le {a : EReal} {t₁ t₂ : ℝ} (h₁ : (t₁ : EReal) ≤ a)
    (h₂ : a ≤ (t₂ : EReal)) : ∃ r : ℝ, (r : EReal) = a ∧ t₁ ≤ r ∧ r ≤ t₂ := by
  lift a to ℝ using ⟨ne_of_lt (h₂.trans_lt (EReal.coe_lt_top t₂)),
    ne_of_gt ((EReal.bot_lt_coe t₁).trans_le h₁)⟩ with r
  exact ⟨r, rfl, EReal.coe_le_coe_iff.mp h₁, EReal.coe_le_coe_iff.mp h₂⟩

private lemma ereal_eq_of_le_coe_iff {a b : EReal}
    (h : ∀ x : ℝ, a ≤ (x : EReal) ↔ b ≤ (x : EReal)) : a = b :=
  le_antisymm
    (le_of_not_gt fun hba ↦
      let ⟨x, hbx, hxa⟩ := EReal.lt_iff_exists_real_btwn.mp hba; hxa.not_ge ((h x).mpr hbx.le))
    (le_of_not_gt fun hab ↦
      let ⟨x, hax, hxb⟩ := EReal.lt_iff_exists_real_btwn.mp hab; hxb.not_ge ((h x).mp hax.le))

private lemma ereal_eq_of_coe_le_iff {a b : EReal}
    (h : ∀ x : ℝ, (x : EReal) ≤ a ↔ (x : EReal) ≤ b) : a = b :=
  le_antisymm
    (le_of_not_gt fun hba ↦
      let ⟨x, hbx, hxa⟩ := EReal.lt_iff_exists_real_btwn.mp hba; hbx.not_ge ((h x).mp hxa.le))
    (le_of_not_gt fun hab ↦
      let ⟨x, hax, hxb⟩ := EReal.lt_iff_exists_real_btwn.mp hab; hax.not_ge ((h x).mpr hxb.le))

private lemma ext_of_Ioc_opens {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ ν : Measure ↥U) [IsLocallyFiniteMeasure μ]
    (h : ∀ ⦃a b : ↥U⦄, a < b → μ (Set.Ioc a b) = ν (Set.Ioc a b)) : μ = ν := by
  have := orderTopology_opens hU; have := compactIccSpace_opens hU; have := noMinOrder_opens U
  refine Measure.ext_of_Ioc' μ ν (fun a b _ ↦ ?_) h
  exact ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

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

private lemma map_inclusion_lebesgueOn {U V : TopologicalSpace.Opens ℝ} (hUV : U ≤ V) :
    (lebesgueOn U).map (Set.inclusion (show (U : Set ℝ) ⊆ (V : Set ℝ) from hUV)) =
      (lebesgueOn V).restrict (((↑) : ↥V → ℝ) ⁻¹' (U : Set ℝ)) := by
  have hUVs : (U : Set ℝ) ⊆ (V : Set ℝ) := hUV
  have hι := U.isOpen.measurableSet.measurableEmbedding_inclusion hUVs
  have hcomap : (lebesgueOn V).comap (Set.inclusion hUVs) = lebesgueOn U := by
    rw [lebesgueOn_def, lebesgueOn_def]
    exact Measure.comap_inclusion_comap_subtype_coe V.isOpen.measurableSet hUVs volume
  rw [← hcomap, hι.map_comap, range_inclusion_opens hUV]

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

end Helpers

/-! ### Localization to an open convex subinterval `I ≤ regularDomain H` -/

section Localization

/-- Characterization of `interior (G ⁻¹' ((↑) '' U))` as `(⨅ y ∈ U, H y, ⨆ y ∈ U, H y)`. -/
theorem interior_preimage_open_convex_eq {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ)) :
    interior (G ⁻¹' (((↑) : ℝ → EReal) '' (U : Set ℝ))) =
      {x : ℝ | (⨅ y : (U : Set ℝ), H y) < (x : EReal) ∧
        (x : EReal) < (⨆ y : (U : Set ℝ), H y)} := by
  have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · intro hx; obtain ⟨u, s, hux, hxs, hu, hs⟩ := exists_lt_gt_mem_of_isOpen isOpen_interior hx
    rcases interior_subset hu with ⟨t₁, ht₁, hGt₁⟩; rcases interior_subset hs with ⟨t₂, ht₂, hGt₂⟩
    obtain ⟨t₁', _, ht₁'lt, _, ht₁', _⟩ := exists_lt_gt_mem_of_isOpen U.isOpen ht₁
    obtain ⟨_, t₂', _, ht₂'gt, _, ht₂'⟩ := exists_lt_gt_mem_of_isOpen U.isOpen ht₂
    obtain ⟨u', huu', hu'x⟩ := exists_between hux; obtain ⟨s', hxs', hs's⟩ := exists_between hxs
    refine ⟨iInf_lt_iff.mpr ⟨⟨t₁', ht₁'⟩, (le_rightVersion hH t₁').trans_lt
        (((hGH.galois_lt u' t₁').mp ((EReal.coe_lt_coe_iff.mpr ht₁'lt).trans_le
          (hGt₁.symm ▸ le_leftVersion_of_lt huu'))).trans (EReal.coe_lt_coe_iff.mpr hu'x))⟩,
      lt_iSup_iff.mpr ⟨⟨t₂', ht₂'⟩, ((EReal.coe_lt_coe_iff.mpr hxs').trans
        ((hGH.galois_lt' t₂' s').mpr (((rightVersion_le_of_lt hs's).trans_eq hGt₂.symm).trans_lt
          (EReal.coe_lt_coe_iff.mpr ht₂'gt)))).trans_le (leftVersion_le hH t₂')⟩⟩
  · rintro ⟨hx₁, hx₂⟩
    obtain ⟨⟨t₁, ht₁⟩, h₁⟩ := iInf_lt_iff.mp hx₁; obtain ⟨⟨t₂, ht₂⟩, h₂⟩ := lt_iSup_iff.mp hx₂
    obtain ⟨u, hu₁, hux⟩ := EReal.lt_iff_exists_real_btwn.mp h₁
    obtain ⟨s, hxs, hs₂⟩ := EReal.lt_iff_exists_real_btwn.mp h₂
    refine mem_interior.mpr ⟨Set.Ioo u s, fun y hy ↦ ?_, isOpen_Ioo,
      ⟨EReal.coe_lt_coe_iff.mp hux, EReal.coe_lt_coe_iff.mp hxs⟩⟩
    obtain ⟨y', huy', hy'y⟩ := exists_between hy.1
    obtain ⟨y'', hyy'', hy''s⟩ := exists_between hy.2
    obtain ⟨r, hr, ht₁r, hrt₂⟩ := exists_coe_eq_of_le
      (((hGH.galois_le' t₁ y').mp ((leftVersion_le hH t₁).trans
        (hu₁.le.trans (EReal.coe_le_coe_iff.mpr huy'.le)))).trans (rightVersion_le_of_lt hy'y))
      ((le_leftVersion_of_lt hyy'').trans ((hGH.galois_le y'' t₂).mpr
        ((EReal.coe_le_coe_iff.mpr hy''s.le).trans (hs₂.le.trans (le_rightVersion hH t₂)))))
    exact ⟨r, hU.ordConnected.out ht₁ ht₂ ⟨ht₁r, hrt₂⟩, hr⟩

private lemma isGenInvPair_leftGenInv_realExtend {H : ℝ → EReal} (hH : Monotone H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H) :
    IsGenInvPair (leftGenInv (realExtend (I : Set ℝ) (realRestrict H)))
      (realExtend (I : Set ℝ) (realRestrict H)) := by
  have hm := monotone_realExtend hI_conv fun _ ha _ hb hab ↦
    monotoneOn_realRestrict hH (hIH ha) (hIH hb) hab
  exact ((isGenInvPair_iff _ _).mpr ⟨hm, monotone_leftGenInv _, le_rfl,
    leftGenInv_le_rightGenInv⟩).symm

/-- `M = interior (G ⁻¹' ((↑) '' I))` equals `massInterval (leftGenInv H_I) H_I`. -/
theorem massInterval_realExtend_eq {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H) :
    TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) =
      massInterval (leftGenInv (realExtend (I : Set ℝ) (realRestrict H)))
        (realExtend (I : Set ℝ) (realRestrict H)) := by
  have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let H_I := realExtend (I : Set ℝ) (realRestrict H)
  have hGH_I := isGenInvPair_leftGenInv_realExtend hH hI_conv hIH
  have hdom : regularDomain H_I = I :=
    TopologicalSpace.Opens.ext (regularDomain_realExtend I.isOpen (realRestrict H))
  ext x
  change x ∈ interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) ↔ x ∈ (massInterval _ H_I : Set ℝ)
  rw [interior_preimage_open_convex_eq hGH hI_conv, massInterval_eq_of_isGenInvPair hGH_I]
  simp only [Set.mem_ofPred_eq]
  have hval : ∀ {y : ℝ} (_hy : y ∈ (I : Set ℝ)), H_I y = H y := fun hy ↦ by
    dsimp [H_I]; rw [realExtend_of_mem _ _ hy, coe_realRestrict_of_mem_regularDomain (hIH hy)]
  have hinf : (⨅ y : (regularDomain H_I : Set ℝ), H_I y) = ⨅ y : (I : Set ℝ), H y := by
    refine le_antisymm (le_iInf fun ⟨y, hy⟩ ↦ ?_) (le_iInf fun ⟨y, hy⟩ ↦ ?_)
    · have hy' : y ∈ (regularDomain H_I : Set ℝ) := hdom ▸ hy
      exact (iInf_le (fun w : (regularDomain H_I : Set ℝ) ↦ H_I w) ⟨y, hy'⟩).trans_eq (hval hy)
    · have hy' : y ∈ (I : Set ℝ) := hdom ▸ hy
      exact (iInf_le (fun w : (I : Set ℝ) ↦ H w) ⟨y, hy'⟩).trans_eq (hval hy').symm
  have hsup : (⨆ y : (regularDomain H_I : Set ℝ), H_I y) = ⨆ y : (I : Set ℝ), H y := by
    refine le_antisymm (iSup_le fun ⟨y, hy⟩ ↦ ?_) (iSup_le fun ⟨y, hy⟩ ↦ ?_)
    · have hy' : y ∈ (I : Set ℝ) := hdom ▸ hy
      exact (hval hy').trans_le (le_iSup (fun w : (I : Set ℝ) ↦ H w) ⟨y, hy'⟩)
    · have hy' : y ∈ (regularDomain H_I : Set ℝ) := hdom ▸ hy
      exact (hval hy).symm.trans_le (le_iSup (fun w : (regularDomain H_I : Set ℝ) ↦ H_I w) ⟨y, hy'⟩)
  rw [hinf, hsup]

private lemma leftVersion_realExtend_eq {H : ℝ → EReal} (hH : Monotone H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    {t : ℝ} (ht : t ∈ (I : Set ℝ)) :
    leftVersion (realExtend (I : Set ℝ) (realRestrict H)) t = leftVersion H t := by
  let H_I := realExtend (I : Set ℝ) (realRestrict H)
  have hval : ∀ {y : ℝ} (_hy : y ∈ (I : Set ℝ)), H_I y = H y := fun hy ↦ by
    dsimp [H_I]; rw [realExtend_of_mem _ _ hy, coe_realRestrict_of_mem_regularDomain (hIH hy)]
  obtain ⟨u, _, hut, _, hu, _⟩ := exists_lt_gt_mem_of_isOpen I.isOpen ht
  change leftVersion H_I t = leftVersion H t; rw [leftVersion_apply, leftVersion_apply]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hyI : y ∈ (I : Set ℝ)
    · rw [hval hyI]; exact le_sSup ⟨y, hy, rfl⟩
    · have hle : ∀ z ∈ (I : Set ℝ), y ≤ z := fun z hz ↦ by
        by_contra! hzy; exact hyI (hI_conv.ordConnected.out hz ht ⟨hzy.le, le_of_lt hy⟩)
      dsimp [H_I]; rw [realExtend_of_notMem_forall_le _ _ hyI hle]; exact bot_le
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hyI : y ∈ (I : Set ℝ)
    · rw [← hval hyI]; exact le_sSup ⟨y, hy, rfl⟩
    · have hyu : y ≤ u := by
        by_contra! huy; exact hyI (hI_conv.ordConnected.out hu ht ⟨huy.le, le_of_lt hy⟩)
      exact (hH hyu).trans (hval hu ▸ le_sSup ⟨u, hut, rfl⟩)

private lemma rightVersion_realExtend_eq {H : ℝ → EReal} (hH : Monotone H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    {t : ℝ} (ht : t ∈ (I : Set ℝ)) :
    rightVersion (realExtend (I : Set ℝ) (realRestrict H)) t = rightVersion H t := by
  let H_I := realExtend (I : Set ℝ) (realRestrict H)
  have hval : ∀ {y : ℝ} (_hy : y ∈ (I : Set ℝ)), H_I y = H y := fun hy ↦ by
    dsimp [H_I]; rw [realExtend_of_mem _ _ hy, coe_realRestrict_of_mem_regularDomain (hIH hy)]
  obtain ⟨_, v, _, htv, _, hv⟩ := exists_lt_gt_mem_of_isOpen I.isOpen ht
  change rightVersion H_I t = rightVersion H t; rw [rightVersion_apply, rightVersion_apply]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hyI : y ∈ (I : Set ℝ)
    · rw [← hval hyI]; exact sInf_le ⟨y, hy, rfl⟩
    · have hvy : v ≤ y := by
        by_contra! hyv; exact hyI (hI_conv.ordConnected.out ht hv ⟨le_of_lt hy, hyv.le⟩)
      have hs : sInf (H_I '' Set.Ioi t) ≤ H_I v := sInf_le ⟨v, htv, rfl⟩
      exact hs.trans ((hval hv).trans_le (hH hvy))
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hyI : y ∈ (I : Set ℝ)
    · rw [hval hyI]; exact sInf_le ⟨y, hy, rfl⟩
    · dsimp [H_I]; rw [realExtend_of_notMem_exists_lt _ _ hyI ⟨t, ht, hy⟩]; exact le_top

/-- On `M = interior (G ⁻¹' ((↑) '' I))`, `leftVersion (leftGenInv H_I)` equals `leftVersion G`. -/
theorem leftVersion_leftGenInv_realExtend_eq {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    {x : ℝ} (hx : x ∈ TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))) :
    leftVersion (leftGenInv (realExtend (I : Set ℝ) (realRestrict H))) x = leftVersion G x := by
  have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let H_I := realExtend (I : Set ℝ) (realRestrict H); let G_I := leftGenInv H_I
  have hGH_I := isGenInvPair_leftGenInv_realExtend hH hI_conv hIH
  have hH_I := ((isGenInvPair_iff G_I H_I).mp hGH_I).2.1
  change x ∈ interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) at hx
  rw [interior_preimage_open_convex_eq hGH hI_conv] at hx
  obtain ⟨⟨t₁, ht₁⟩, h₁⟩ := iInf_lt_iff.mp hx.1; obtain ⟨⟨t₂, ht₂⟩, h₂⟩ := lt_iSup_iff.mp hx.2
  have hval : ∀ {y : ℝ} (_hy : y ∈ (I : Set ℝ)), H_I y = H y := fun hy ↦ by
    dsimp [H_I]; rw [realExtend_of_mem _ _ hy, coe_realRestrict_of_mem_regularDomain (hIH hy)]
  refine ereal_eq_of_le_coe_iff fun t ↦ ?_; rw [hGH_I.galois_le, hGH.galois_le]
  by_cases htI : t ∈ (I : Set ℝ)
  · rw [rightVersion_realExtend_eq hH hI_conv hIH htI]
  · by_cases hle : ∀ z ∈ (I : Set ℝ), t ≤ z
    · have htt₁ := lt_of_le_of_ne (hle t₁ ht₁) fun h ↦ htI (h ▸ ht₁)
      have hR1 := (rightVersion_le_leftVersion_of_lt H htt₁).trans_lt
        ((leftVersion_le hH t₁).trans_lt h₁)
      have hR2 := (rightVersion_le_leftVersion_of_lt H_I htt₁).trans_lt
        ((leftVersion_le hH_I t₁).trans_lt (hval ht₁ ▸ h₁))
      exact ⟨fun h ↦ (hR2.not_ge h).elim, fun h ↦ (hR1.not_ge h).elim⟩
    · push Not at hle; obtain ⟨z, hz, hzt⟩ := hle
      have ht₂t : t₂ < t := by
        by_contra! htt₂; exact htI (hI_conv.ordConnected.out hz ht₂ ⟨hzt.le, htt₂⟩)
      exact iff_of_true ((hval ht₂ ▸ h₂).le.trans ((le_rightVersion hH_I t₂).trans
        (monotone_rightVersion H_I ht₂t.le)))
        (h₂.le.trans ((le_rightVersion hH t₂).trans (monotone_rightVersion H ht₂t.le)))

/-- On `M = interior (G ⁻¹' ((↑) '' I))`, `rightVersion (leftGenInv H_I)` equals
`rightVersion G`. -/
theorem rightVersion_leftGenInv_realExtend_eq {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H)
    {x : ℝ}
    (hx : x ∈ TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))) :
    rightVersion (leftGenInv (realExtend (I : Set ℝ) (realRestrict H))) x = rightVersion G x := by
  have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let H_I := realExtend (I : Set ℝ) (realRestrict H); let G_I := leftGenInv H_I
  have hGH_I := isGenInvPair_leftGenInv_realExtend hH hI_conv hIH
  have hH_I := ((isGenInvPair_iff G_I H_I).mp hGH_I).2.1
  change x ∈ interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) at hx
  rw [interior_preimage_open_convex_eq hGH hI_conv] at hx
  obtain ⟨⟨t₁, ht₁⟩, h₁⟩ := iInf_lt_iff.mp hx.1; obtain ⟨⟨t₂, ht₂⟩, h₂⟩ := lt_iSup_iff.mp hx.2
  have hval : ∀ {y : ℝ} (_hy : y ∈ (I : Set ℝ)), H_I y = H y := fun hy ↦ by
    dsimp [H_I]; rw [realExtend_of_mem _ _ hy, coe_realRestrict_of_mem_regularDomain (hIH hy)]
  refine ereal_eq_of_coe_le_iff fun t ↦ ?_; rw [← hGH_I.galois_le', ← hGH.galois_le']
  by_cases htI : t ∈ (I : Set ℝ)
  · rw [leftVersion_realExtend_eq hH hI_conv hIH htI]
  · by_cases hle : ∀ z ∈ (I : Set ℝ), t ≤ z
    · have htt₁ := lt_of_le_of_ne (hle t₁ ht₁) fun h ↦ htI (h ▸ ht₁)
      exact iff_of_true
        (((monotone_leftVersion H_I htt₁.le).trans (leftVersion_le hH_I t₁)).trans
          (hval ht₁ ▸ h₁).le)
        (((monotone_leftVersion H htt₁.le).trans (leftVersion_le hH t₁)).trans h₁.le)
    · push Not at hle; obtain ⟨z, hz, hzt⟩ := hle
      have ht₂t : t₂ < t := by
        by_contra! htt₂; exact htI (hI_conv.ordConnected.out hz ht₂ ⟨hzt.le, htt₂⟩)
      have hL1 := h₂.trans_le
        (le_trans (le_rightVersion hH t₂) (rightVersion_le_leftVersion_of_lt H ht₂t))
      have hL2 := (hval ht₂ ▸ h₂).trans_le
        (le_trans (le_rightVersion hH_I t₂) (rightVersion_le_leftVersion_of_lt H_I ht₂t))
      exact ⟨fun h ↦ (hL2.not_ge h).elim, fun h ↦ (hL1.not_ge h).elim⟩

/-- The localized preimage `interior (G ⁻¹' ((↑) '' I))` lies inside `regularDomain G`. -/
theorem interior_preimage_le_regularDomain {G : ℝ → EReal} {I : TopologicalSpace.Opens ℝ} :
    TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) ≤
      regularDomain G := by
  intro x hx
  have hsub : G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)) ⊆ G ⁻¹' Set.range ((↑) : ℝ → EReal) :=
    fun _ ⟨t, _, hte⟩ ↦ ⟨t, hte⟩
  exact (mem_regularDomain_iff G x).mpr (interior_mono hsub hx)

/-- The localized preimage `interior (G ⁻¹' ((↑) '' I))` lies inside
`regularDomain (leftGenInv H_I)`. -/
theorem interior_preimage_le_regularDomain_leftGenInv {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H) :
    TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) ≤
      regularDomain (leftGenInv (realExtend (I : Set ℝ) (realRestrict H))) := by
  rw [massInterval_realExtend_eq hGH hI_conv hIH]; exact massInterval_le_regularDomain _ _

/-- Pullback of `assocMeasure (leftGenInv H_I)` to `M = interior (G ⁻¹' ((↑) '' I))` agrees
with the pullback of `assocMeasure G`. -/
theorem comap_assocMeasure_realExtend_eq {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H) :
    (assocMeasure (leftGenInv (realExtend (I : Set ℝ) (realRestrict H)))).comap
        (Set.inclusion (show (TopologicalSpace.Opens.interior
            (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) : Set ℝ) ⊆
          (regularDomain (leftGenInv (realExtend (I : Set ℝ) (realRestrict H))) : Set ℝ) from
          interior_preimage_le_regularDomain_leftGenInv hGH hI_conv hIH)) =
      (assocMeasure G).comap
        (Set.inclusion (show (TopologicalSpace.Opens.interior
            (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ))) : Set ℝ) ⊆
          (regularDomain G : Set ℝ) from interior_preimage_le_regularDomain)) := by
  have hG := ((isGenInvPair_iff G H).mp hGH).1; have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  let H_I := realExtend (I : Set ℝ) (realRestrict H); let G_I := leftGenInv H_I
  have hGH_I := isGenInvPair_leftGenInv_realExtend hH hI_conv hIH
  have hG_I := ((isGenInvPair_iff G_I H_I).mp hGH_I).1
  let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
  have hM_conv : Convex ℝ (M : Set ℝ) := by
    dsimp [M]; rw [massInterval_realExtend_eq hGH hI_conv hIH]
    exact convex_massInterval hG_I ((isGenInvPair_iff _ _).mp hGH_I).2.1
  have hMG := interior_preimage_le_regularDomain (G := G) (I := I)
  have hMGI := interior_preimage_le_regularDomain_leftGenInv hGH hI_conv hIH
  have := comap_inclusion_isLocallyFinite hMGI (assocMeasure G_I)
  refine ext_of_Ioc_opens hM_conv _ _ fun a b _ ↦ ?_
  have hι1 := M.isOpen.measurableSet.measurableEmbedding_inclusion hMGI
  have hι2 := M.isOpen.measurableSet.measurableEmbedding_inclusion hMG
  rw [hι1.comap_apply, hι2.comap_apply, image_inclusion_Ioc hM_conv hMGI,
    image_inclusion_Ioc hM_conv hMG, assocMeasure_Ioc hG_I, assocMeasure_Ioc hG]
  have hrr : ∀ {x : ℝ}, x ∈ (M : Set ℝ) →
      realRestrict (rightVersion G_I) x = realRestrict (rightVersion G) x := fun {x} hx ↦ by
    rw [realRestrict_apply, realRestrict_apply,
      rightVersion_leftGenInv_realExtend_eq hGH hI_conv hIH hx]
  rw [hrr a.2, hrr b.2]

/-- Matching Radon–Nikodym derivatives of `assocMeasure (leftGenInv H_I)` and `assocMeasure G`
almost everywhere on `M = interior (G ⁻¹' ((↑) '' I))`. -/
theorem rnDeriv_assocMeasure_realExtend_ae_eq {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {I : TopologicalSpace.Opens ℝ} (hI_conv : Convex ℝ (I : Set ℝ)) (hIH : I ≤ regularDomain H) :
    ∀ᵐ x ∂lebesgueOn
        (TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))),
      (assocMeasure (leftGenInv (realExtend (I : Set ℝ) (realRestrict H)))).rnDeriv
          (lebesgueOn (regularDomain (leftGenInv (realExtend (I : Set ℝ) (realRestrict H)))))
          ⟨x.1, interior_preimage_le_regularDomain_leftGenInv hGH hI_conv hIH x.2⟩ =
        (assocMeasure G).rnDeriv (lebesgueOn (regularDomain G))
          ⟨x.1, interior_preimage_le_regularDomain x.2⟩ := by
  let H_I := realExtend (I : Set ℝ) (realRestrict H); let G_I := leftGenInv H_I
  let M := TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (I : Set ℝ)))
  have hMG := interior_preimage_le_regularDomain (G := G) (I := I)
  have hMGI := interior_preimage_le_regularDomain_leftGenInv hGH hI_conv hIH
  have := sigmaCompactSpace_opens M
  have hι_fun : ∀ {V : TopologicalSpace.Opens ℝ} (hMV : M ≤ V) (μ : Measure ↥V)
      [IsLocallyFiniteMeasure μ] [SigmaCompactSpace ↥V],
      ∀ᵐ x ∂lebesgueOn M, μ.rnDeriv (lebesgueOn V) ⟨x.1, hMV x.2⟩ =
        (μ.comap (Set.inclusion (show (M : Set ℝ) ⊆ (V : Set ℝ) from hMV))).rnDeriv
          (lebesgueOn M) x := by
    intro V hMV μ _ _
    let ι : ↥M → ↥V := Set.inclusion (show (M : Set ℝ) ⊆ (V : Set ℝ) from hMV)
    have hι : MeasurableEmbedding ι := M.isOpen.measurableSet.measurableEmbedding_inclusion hMV
    let S : Set ↥V := ((↑) : ↥V → ℝ) ⁻¹' (M : Set ℝ)
    have hS : MeasurableSet S := (M.isOpen.preimage continuous_subtype_val).measurableSet
    have hmap_μ : (μ.comap ι).map ι = μ.restrict S := by
      rw [hι.map_comap, range_inclusion_opens hMV]
    have hmap_l : (lebesgueOn M).map ι = (lebesgueOn V).restrict S := map_inclusion_lebesgueOn hMV
    have := comap_inclusion_isLocallyFinite hMV μ
    have h1 := hι.rnDeriv_map (μ.comap ι) (lebesgueOn M)
    rw [hmap_μ, hmap_l] at h1
    have h2 := Measure.rnDeriv_restrict_ae_eq μ (lebesgueOn V) hS
    have h3 : (μ.restrict S).rnDeriv ((lebesgueOn V).restrict S) =ᵐ[(lebesgueOn V).restrict S]
        μ.rnDeriv ((lebesgueOn V).restrict S) := by
      have h4 := Measure.rnDeriv_restrict μ ((lebesgueOn V).restrict S) hS
      filter_upwards [h4, ae_restrict_mem hS] with y hy hyS
      rw [hy, Set.indicator_of_mem hyS]
    have h23_map : ∀ᵐ y ∂((lebesgueOn M).map ι),
        (μ.restrict S).rnDeriv ((lebesgueOn V).restrict S) y = μ.rnDeriv (lebesgueOn V) y := by
      rw [hmap_l]; exact h3.trans h2
    have h23 : ∀ᵐ x ∂(lebesgueOn M),
        (μ.restrict S).rnDeriv ((lebesgueOn V).restrict S) (ι x) =
          μ.rnDeriv (lebesgueOn V) (ι x) := hι.ae_map_iff.mp h23_map
    exact EventuallyEq.trans (EventuallyEq.symm h23) h1
  have := sigmaCompactSpace_opens (regularDomain G)
  have := sigmaCompactSpace_opens (regularDomain G_I)
  filter_upwards [hι_fun hMGI (assocMeasure G_I), hι_fun hMG (assocMeasure G)] with x hxL hxR
  rw [hxL, hxR, comap_assocMeasure_realExtend_eq hGH hI_conv hIH]

end Localization

end PaperLib.MeasureTheory
