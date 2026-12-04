module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-Measure and Equal-Integral Partitions of the Unit Interval

This module proves the Bennett–Sharpley sliding-window equipartition theorem (Bennett and Sharpley,
*Interpolation of Operators*, Chapter 2, Lemma 2.5): for any Lebesgue-integrable function
`f : ℝ → ℝ` on `[0, 1]` and any `M ≥ 1`, `[0, 1]` admits a measurable `M`-way partition into Borel
subsets of Lebesgue measure `1 / M` on each of which `f` has integral `(1 / M) * ∫_{[0, 1]} f`.

## Main declarations

* `MeasureTheory.exists_measurable_partition_Icc_volume_and_setIntegral_eq`: Bennett–Sharpley
  equal-measure and equal-integral `M`-way partition of `Set.Icc (0 : ℝ) 1`.
-/

public section

noncomputable section

open Filter Function MeasurableSpace Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

section EqualIntegralPartition

private def slidingWindow (δ t : ℝ) : Set ℝ :=
  if t + δ ≤ 1 then Set.Ico t (t + δ) else Set.Ico 0 (t + δ - 1) ∪ Set.Ico t 1

private lemma measurableSet_slidingWindow (δ t : ℝ) : MeasurableSet (slidingWindow δ t) := by
  unfold slidingWindow
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Ico.union measurableSet_Ico

private lemma slidingWindow_subset_Icc {δ t : ℝ} (hδ1 : δ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    slidingWindow δ t ⊆ Set.Icc 0 1 := by
  unfold slidingWindow
  split_ifs with hle
  · exact Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ht0 hle)
  · refine Set.union_subset ?_ ?_
    · exact Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by linarith))
    · exact Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ht0 le_rfl)

private lemma volume_slidingWindow {δ t : ℝ} (hδ1 : δ ≤ 1)
    (ht1 : t ≤ 1) : volume (slidingWindow δ t) = ENNReal.ofReal δ := by
  unfold slidingWindow
  split_ifs with hle
  · rw [Real.volume_Ico, add_sub_cancel_left]
  · have hdisj : Disjoint (Set.Ico (0 : ℝ) (t + δ - 1)) (Set.Ico t 1) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    rw [measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    ring_nf

private lemma setIntegral_slidingWindow {f₀ : ℝ → ℝ} (hf₀ : Integrable f₀ volume)
    {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ht1 : t ≤ 1) :
    ∫ x in slidingWindow δ t, f₀ x =
      if t ≤ 1 - δ then
        (∫ x in (0 : ℝ)..(t + δ), f₀ x) - ∫ x in (0 : ℝ)..t, f₀ x
      else
        (∫ x in (0 : ℝ)..(t + δ - 1), f₀ x) +
          ((∫ x in (0 : ℝ)..1, f₀ x) - ∫ x in (0 : ℝ)..t, f₀ x) := by
  unfold slidingWindow
  have hiff : t + δ ≤ 1 ↔ t ≤ 1 - δ := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  split_ifs with h1 h2 h2
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf₀.intervalIntegrable (a := 0) (b := t))
      (hf₀.intervalIntegrable (a := t) (b := t + δ))
    linarith
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · have hdisj : Disjoint (Set.Ico (0 : ℝ) (t + δ - 1)) (Set.Ico t 1) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    rw [setIntegral_union hdisj measurableSet_Ico hf₀.integrableOn hf₀.integrableOn,
      integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ t + δ - 1),
      ← intervalIntegral.integral_of_le ht1]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf₀.intervalIntegrable (a := 0) (b := t))
      (hf₀.intervalIntegrable (a := t) (b := 1))
    linarith

private lemma continuousOn_setIntegral_slidingWindow {f₀ : ℝ → ℝ} (hf₀ : Integrable f₀ volume)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ContinuousOn (fun t ↦ ∫ x in slidingWindow δ t, f₀ x) (Set.Icc 0 1) := by
  let F : ℝ → ℝ := fun b ↦ ∫ x in (0 : ℝ)..b, f₀ x
  have hF : Continuous F := hf₀.continuous_primitive 0
  let g : ℝ → ℝ := fun t ↦
    if t ≤ 1 - δ then F (t + δ) - F t else F (t + δ - 1) + (F 1 - F t)
  have hg : Continuous g := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht ↦ ?_
    · exact (hF.comp (continuous_id.add continuous_const)).sub hF
    · exact (hF.comp ((continuous_id.add continuous_const).sub continuous_const)).add
        (continuous_const.sub hF)
    · have ht1 : t + δ = 1 := by linarith
      have hF0 : F 0 = 0 := intervalIntegral.integral_same
      dsimp only [F] at hF0 ⊢
      rw [ht1]
      norm_num [hF0]
  refine hg.continuousOn.congr fun t ht ↦ ?_
  exact setIntegral_slidingWindow hf₀ hδ0 hδ1 ht.2

private def windowComplementMap (δ t u : ℝ) : ℝ :=
  if t + δ ≤ 1 then
    if u < t then u else u + δ
  else
    if u < 1 - δ then u + (t + δ - 1) else 1

private lemma windowComplementMap_injOn {δ t : ℝ} (hδ0 : 0 < δ) (ht1 : t ≤ 1) :
    Set.InjOn (windowComplementMap δ t) (Set.Icc 0 (1 - δ)) := by
  intro u₁ hu₁ u₂ hu₂ heq
  by_cases hle : t + δ ≤ 1
  · simp only [windowComplementMap, hle, ↓reduceIte] at heq
    by_cases h1 : u₁ < t <;> by_cases h2 : u₂ < t <;>
      simp only [h1, h2, ↓reduceIte] at heq
    · exact heq
    · linarith [not_lt.mp h2]
    · linarith [not_lt.mp h1]
    · linarith
  · simp only [windowComplementMap, hle, ↓reduceIte] at heq
    by_cases h1 : u₁ < 1 - δ <;> by_cases h2 : u₂ < 1 - δ <;>
      simp only [h1, h2, ↓reduceIte] at heq
    · linarith
    · linarith [hu₂.2]
    · linarith [hu₁.2]
    · exact le_antisymm (hu₁.2.trans (not_lt.mp h2)) (hu₂.2.trans (not_lt.mp h1))

private lemma image_windowComplementMap_Icc {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    windowComplementMap δ t '' Set.Icc 0 (1 - δ) = Set.Icc 0 1 \ slidingWindow δ t := by
  ext x
  simp only [mem_image, mem_Icc, Set.mem_sdiff, windowComplementMap, slidingWindow]
  by_cases hle : t + δ ≤ 1
  · simp only [hle, ↓reduceIte, mem_Ico, not_and, not_lt]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      by_cases hlt : u < t
      · simp only [hlt, ↓reduceIte]
        exact ⟨⟨hu0, by linarith⟩, fun h ↦ (hlt.not_ge h).elim⟩
      · have hge := not_lt.mp hlt
        simp only [hlt, ↓reduceIte]
        exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩
    · rintro ⟨⟨hx0, hx1⟩, hx_out⟩
      by_cases hxt : x < t
      · exact ⟨x, ⟨hx0, by linarith⟩, by simp [hxt]⟩
      · have hge : t ≤ x := not_lt.mp hxt
        have hx_hi : t + δ ≤ x := hx_out hge
        refine ⟨x - δ, ⟨by linarith, by linarith⟩, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]
        ring
  · simp only [hle, ↓reduceIte, mem_union, mem_Ico, not_or, not_and, not_lt]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      by_cases hlt : u < 1 - δ
      · simp only [hlt, ↓reduceIte]
        exact ⟨⟨by linarith, by linarith⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨⟨zero_le_one, le_rfl⟩, ⟨fun _ ↦ by linarith, fun _ ↦ le_rfl⟩⟩
    · rintro ⟨⟨hx0, hx1⟩, ⟨hx_lo, hx_hi⟩⟩
      rcases lt_or_eq_of_le hx1 with hx_lt1 | rfl
      · have hx_ge : t + δ - 1 ≤ x := hx_lo hx0
        have hx_ltt : x < t := by
          by_contra hge
          exact hx_lt1.not_ge (hx_hi (not_lt.mp hge))
        refine ⟨x - (t + δ - 1), ⟨by linarith, by linarith⟩, ?_⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ by linarith)]
        ring
      · refine ⟨1 - δ, ⟨by linarith, le_rfl⟩, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim)]

private lemma image_windowComplementMap_eq {δ t : ℝ}
    {B : Set ℝ} (hB_sub : B ⊆ Set.Icc 0 (1 - δ)) :
    windowComplementMap δ t '' B =
      if t + δ ≤ 1 then
        (B ∩ Set.Iio t) ∪ ((· + δ) '' (B ∩ Set.Ici t))
      else
        ((· + (t + δ - 1)) '' (B ∩ Set.Iio (1 - δ))) ∪
          ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) := by
  by_cases hle : t + δ ≤ 1
  · simp only [hle, ↓reduceIte]
    ext x
    simp only [mem_image, mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases hlt : u < t
      · exact Or.inl ⟨by simpa [windowComplementMap, hle, hlt] using hu,
          by simp [windowComplementMap, hle, hlt]⟩
      · exact Or.inr ⟨u, ⟨hu, mem_Ici.mpr (not_lt.mp hlt)⟩,
          by simp [windowComplementMap, hle, hlt]⟩
    · rintro (⟨hu, hlt⟩ | ⟨u, ⟨hu, hge⟩, rfl⟩)
      · exact ⟨x, hu, by simp [windowComplementMap, hle, mem_Iio.mp hlt]⟩
      · exact ⟨u, hu, by simp [windowComplementMap, hle, not_lt.mpr (mem_Ici.mp hge)]⟩
  · simp only [hle, ↓reduceIte]
    ext x
    simp only [mem_image, mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases hlt : u < 1 - δ
      · exact Or.inl ⟨u, ⟨hu, mem_Iio.mpr hlt⟩, by simp [windowComplementMap, hle, hlt]⟩
      · have hu_eq : u = 1 - δ := le_antisymm (hB_sub hu).2 (not_lt.mp hlt)
        exact Or.inr ⟨1 - δ, ⟨hu_eq ▸ hu, mem_singleton (1 - δ)⟩,
          by simp [windowComplementMap, hle, hlt]⟩
    · rintro (⟨u, ⟨hu, hlt⟩, rfl⟩ | ⟨u, ⟨hu, rfl⟩, rfl⟩)
      · exact ⟨u, hu, by simp [windowComplementMap, hle, mem_Iio.mp hlt]⟩
      · exact ⟨1 - δ, hu, by simp [windowComplementMap, hle]⟩

private lemma measurableSet_image_windowComplementMap {δ t : ℝ}
    {B : Set ℝ} (hB : MeasurableSet B) (hB_sub : B ⊆ Set.Icc 0 (1 - δ)) :
    MeasurableSet (windowComplementMap δ t '' B) := by
  rw [image_windowComplementMap_eq hB_sub]
  by_cases hle : t + δ ≤ 1
  · simp only [hle, ↓reduceIte]
    exact (hB.inter measurableSet_Iio).union
      ((Homeomorph.addRight δ).measurableEmbedding.measurableSet_image.mpr
        (hB.inter measurableSet_Ici))
  · simp only [hle, ↓reduceIte]
    refine ((Homeomorph.addRight (t + δ - 1)).measurableEmbedding.measurableSet_image.mpr
      (hB.inter measurableSet_Iio)).union ?_
    by_cases hmem : 1 - δ ∈ B
    · have himg : ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) = {1} := by
        ext x
        simp only [mem_image, Set.mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨1 - δ, ⟨hmem, rfl⟩, hx.symm⟩⟩
      rw [himg]
      exact measurableSet_singleton 1
    · have himg : ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) = ∅ := by
        ext x
        simp only [mem_image, Set.mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
          not_exists, not_and]
        rintro u ⟨hu, rfl⟩ _
        exact hmem hu
      rw [himg]
      exact MeasurableSet.empty

private lemma volume_image_windowComplementMap {δ t : ℝ} (hδ0 : 0 < δ)
    (ht1 : t ≤ 1) {B : Set ℝ} (hB : MeasurableSet B) (hB_sub : B ⊆ Set.Icc 0 (1 - δ)) :
    volume (windowComplementMap δ t '' B) = volume B := by
  rw [image_windowComplementMap_eq hB_sub]
  by_cases hle : t + δ ≤ 1
  · simp only [hle, ↓reduceIte]
    have hdisj : Disjoint (B ∩ Set.Iio t) ((· + δ) '' (B ∩ Set.Ici t)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, hlt⟩ ⟨u, ⟨_, hge⟩, rfl⟩
      rw [mem_Iio] at hlt
      rw [mem_Ici] at hge
      linarith
    have hm2 : MeasurableSet ((· + δ) '' (B ∩ Set.Ici t)) :=
      (Homeomorph.addRight δ).measurableEmbedding.measurableSet_image.mpr
        (hB.inter measurableSet_Ici)
    have hvol2 : volume ((· + δ) '' (B ∩ Set.Ici t)) = volume (B ∩ Set.Ici t) := by
      have himg : (· + δ) '' (B ∩ Set.Ici t) = (· + (-δ)) ⁻¹' (B ∩ Set.Ici t) := by
        ext x
        simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨u, hu, hux⟩ ↦ by convert hu using 2; linarith,
          fun hx ↦ ⟨x + (-δ), hx, by ring⟩⟩
      rw [himg, measure_preimage_add_right]
    have hdisj_B : Disjoint (B ∩ Set.Iio t) (B ∩ Set.Ici t) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      rw [Set.mem_inter_iff, mem_Iio] at h1
      rw [Set.mem_inter_iff, mem_Ici] at h2
      exact not_lt.mpr h2.2 h1.2
    rw [measure_union hdisj hm2, hvol2, ← measure_union hdisj_B (hB.inter measurableSet_Ici)]
    congr 1
    rw [← Set.compl_Iio, Set.inter_union_compl]
  · simp only [hle, ↓reduceIte]
    have hsub1 : (fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ}) ⊆ {1} := by
      rintro _ ⟨_, _, rfl⟩
      exact mem_singleton 1
    have hdisj : Disjoint ((· + (t + δ - 1)) '' (B ∩ Set.Iio (1 - δ)))
        ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, ⟨_, hlt⟩, rfl⟩ hx1
      rw [mem_Iio] at hlt
      have hx_eq : u + (t + δ - 1) = 1 := mem_singleton_iff.mp (hsub1 hx1)
      linarith
    have hm2 : MeasurableSet ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) := by
      by_cases hmem : 1 - δ ∈ B
      · have himg : ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) = {1} := by
          ext x
          simp only [mem_image, Set.mem_inter_iff, mem_singleton_iff]
          exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨1 - δ, ⟨hmem, rfl⟩, hx.symm⟩⟩
        rw [himg]
        exact measurableSet_singleton 1
      · have himg : ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) = ∅ := by
          ext x
          simp only [mem_image, Set.mem_inter_iff, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_exists, not_and]
          rintro u ⟨hu, rfl⟩ _
          exact hmem hu
        rw [himg]
        exact MeasurableSet.empty
    have hvol2 : volume ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) = 0 :=
      measure_mono_null hsub1 Real.volume_singleton
    have hvol1 : volume ((· + (t + δ - 1)) '' (B ∩ Set.Iio (1 - δ))) =
        volume (B ∩ Set.Iio (1 - δ)) := by
      have himg : (· + (t + δ - 1)) '' (B ∩ Set.Iio (1 - δ)) =
          (· + (-(t + δ - 1))) ⁻¹' (B ∩ Set.Iio (1 - δ)) := by
        ext x
        simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨u, hu, hux⟩ ↦ by convert hu using 2; linarith,
          fun hx ↦ ⟨x + (-(t + δ - 1)), hx, by ring⟩⟩
      rw [himg, measure_preimage_add_right]
    have hvol_pt : volume (B ∩ {1 - δ}) = 0 :=
      measure_mono_null Set.inter_subset_right Real.volume_singleton
    have hB_split : B = (B ∩ Set.Iio (1 - δ)) ∪ (B ∩ {1 - δ}) := by
      ext x
      simp only [mem_union, Set.mem_inter_iff, mem_Iio, mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases lt_or_eq_of_le (hB_sub hx).2 with hlt | heq
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, heq⟩
    have hdisj_B : Disjoint (B ∩ Set.Iio (1 - δ)) (B ∩ {1 - δ}) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      rw [Set.mem_inter_iff, mem_Iio] at h1
      rw [Set.mem_inter_iff, mem_singleton_iff] at h2
      exact h2.2.not_lt h1.2
    rw [measure_union hdisj hm2, hvol1, hvol2, add_zero]
    conv_rhs => rw [hB_split]
    rw [measure_union hdisj_B (hB.inter (measurableSet_singleton _)), hvol_pt, add_zero]

private lemma setIntegral_image_windowComplementMap {f₀ : ℝ → ℝ} (hf₀ : Integrable f₀ volume)
    {δ t : ℝ} (hδ0 : 0 < δ) (ht1 : t ≤ 1)
    {B : Set ℝ} (hB : MeasurableSet B) (hB_sub : B ⊆ Set.Icc 0 (1 - δ)) :
    ∫ x in windowComplementMap δ t '' B, f₀ x = ∫ u in B, f₀ (windowComplementMap δ t u) := by
  rw [image_windowComplementMap_eq hB_sub]
  by_cases hle : t + δ ≤ 1
  · simp only [hle, ↓reduceIte]
    have hdisj_img : Disjoint (B ∩ Set.Iio t) ((· + δ) '' (B ∩ Set.Ici t)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, hlt⟩ ⟨u, ⟨_, hge⟩, rfl⟩
      rw [mem_Iio] at hlt
      rw [mem_Ici] at hge
      linarith
    have hm2 : MeasurableSet ((· + δ) '' (B ∩ Set.Ici t)) :=
      (Homeomorph.addRight δ).measurableEmbedding.measurableSet_image.mpr
        (hB.inter measurableSet_Ici)
    have hdisj_B : Disjoint (B ∩ Set.Iio t) (B ∩ Set.Ici t) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      rw [Set.mem_inter_iff, mem_Iio] at h1
      rw [Set.mem_inter_iff, mem_Ici] at h2
      exact not_lt.mpr h2.2 h1.2
    have hB_split : B = (B ∩ Set.Iio t) ∪ (B ∩ Set.Ici t) := by
      ext u
      simp only [mem_union, Set.mem_inter_iff, mem_Iio, mem_Ici]
      exact ⟨fun hu ↦ (lt_or_ge u t).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hf_shift : Integrable (fun u ↦ f₀ (u + δ)) volume :=
      ((measurePreserving_add_right volume δ).integrable_comp_emb
        (Homeomorph.addRight δ).measurableEmbedding).mpr hf₀
    have hint1 : IntegrableOn (fun u ↦ f₀ (windowComplementMap δ t u)) (B ∩ Set.Iio t) volume :=
      (Integrable.integrableOn hf₀).congr_fun
        (fun u hu ↦ by simp [windowComplementMap, hle, mem_Iio.mp hu.2])
        (hB.inter measurableSet_Iio)
    have hint2 : IntegrableOn (fun u ↦ f₀ (windowComplementMap δ t u)) (B ∩ Set.Ici t) volume :=
      (Integrable.integrableOn hf_shift).congr_fun
        (fun u hu ↦ by simp [windowComplementMap, hle, not_lt.mpr (mem_Ici.mp hu.2)])
        (hB.inter measurableSet_Ici)
    rw [setIntegral_union hdisj_img hm2 hf₀.integrableOn hf₀.integrableOn]
    conv_rhs => rw [hB_split]
    rw [setIntegral_union hdisj_B (hB.inter measurableSet_Ici) hint1 hint2]
    congr 1
    · refine setIntegral_congr_fun (hB.inter measurableSet_Iio) fun u hu ↦ ?_
      simp [windowComplementMap, hle, mem_Iio.mp hu.2]
    · rw [(measurePreserving_add_right volume δ).setIntegral_image_emb
        (Homeomorph.addRight δ).measurableEmbedding f₀ (B ∩ Set.Ici t)]
      refine setIntegral_congr_fun (hB.inter measurableSet_Ici) fun u hu ↦ ?_
      simp [windowComplementMap, hle, not_lt.mpr (mem_Ici.mp hu.2)]
  · simp only [hle, ↓reduceIte]
    have hsub1 : (fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ}) ⊆ {1} := by
      rintro _ ⟨_, _, rfl⟩
      exact mem_singleton 1
    have hdisj_img : Disjoint ((· + (t + δ - 1)) '' (B ∩ Set.Iio (1 - δ)))
        ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, ⟨_, hlt⟩, rfl⟩ hx1
      rw [mem_Iio] at hlt
      have hx_eq : u + (t + δ - 1) = 1 := mem_singleton_iff.mp (hsub1 hx1)
      linarith
    have hm2 : MeasurableSet ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) := by
      by_cases hmem : 1 - δ ∈ B
      · have himg : ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) = {1} := by
          ext x
          simp only [mem_image, Set.mem_inter_iff, mem_singleton_iff]
          exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨1 - δ, ⟨hmem, rfl⟩, hx.symm⟩⟩
        rw [himg]
        exact measurableSet_singleton 1
      · have himg : ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) = ∅ := by
          ext x
          simp only [mem_image, Set.mem_inter_iff, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_exists, not_and]
          rintro u ⟨hu, rfl⟩ _
          exact hmem hu
        rw [himg]
        exact MeasurableSet.empty
    have hvol2 : volume ((fun _ : ℝ ↦ (1 : ℝ)) '' (B ∩ {1 - δ})) = 0 :=
      measure_mono_null hsub1 Real.volume_singleton
    have hvol_pt : volume (B ∩ {1 - δ}) = 0 :=
      measure_mono_null Set.inter_subset_right Real.volume_singleton
    have hdisj_B : Disjoint (B ∩ Set.Iio (1 - δ)) (B ∩ {1 - δ}) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      rw [Set.mem_inter_iff, mem_Iio] at h1
      rw [Set.mem_inter_iff, mem_singleton_iff] at h2
      exact h2.2.not_lt h1.2
    have hB_split : B = (B ∩ Set.Iio (1 - δ)) ∪ (B ∩ {1 - δ}) := by
      ext u
      simp only [mem_union, Set.mem_inter_iff, mem_Iio, mem_singleton_iff]
      refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases lt_or_eq_of_le (hB_sub hu).2 with hlt | heq
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr ⟨hu, heq⟩
    have hf_shift : Integrable (fun u ↦ f₀ (u + (t + δ - 1))) volume :=
      ((measurePreserving_add_right volume (t + δ - 1)).integrable_comp_emb
        (Homeomorph.addRight (t + δ - 1)).measurableEmbedding).mpr hf₀
    have hint1 :
        IntegrableOn (fun u ↦ f₀ (windowComplementMap δ t u)) (B ∩ Set.Iio (1 - δ)) volume :=
      (Integrable.integrableOn hf_shift).congr_fun
        (fun u hu ↦ by simp [windowComplementMap, hle, mem_Iio.mp hu.2])
        (hB.inter measurableSet_Iio)
    have hint2 : IntegrableOn (fun u ↦ f₀ (windowComplementMap δ t u)) (B ∩ {1 - δ}) volume := by
      rw [IntegrableOn, Measure.restrict_eq_zero.mpr hvol_pt]
      exact integrable_zero_measure
    rw [setIntegral_union hdisj_img hm2 hf₀.integrableOn hf₀.integrableOn,
      setIntegral_measure_zero _ hvol2, add_zero]
    conv_rhs => rw [hB_split]
    rw [setIntegral_union hdisj_B (hB.inter (measurableSet_singleton _)) hint1 hint2,
      setIntegral_measure_zero _ hvol_pt, add_zero]
    rw [(measurePreserving_add_right volume (t + δ - 1)).setIntegral_image_emb
      (Homeomorph.addRight (t + δ - 1)).measurableEmbedding f₀ (B ∩ Set.Iio (1 - δ))]
    refine setIntegral_congr_fun (hB.inter measurableSet_Iio) fun u hu ↦ ?_
    simp [windowComplementMap, hle, mem_Iio.mp hu.2]

private lemma integrable_windowComplement_comp {f₀ : ℝ → ℝ} (hf₀ : Integrable f₀ volume)
    {δ t : ℝ} :
    Integrable ((Set.Icc 0 (1 - δ)).indicator (fun u ↦ f₀ (windowComplementMap δ t u))) volume := by
  by_cases hle : t + δ ≤ 1
  · have hf_shift : Integrable (fun u ↦ f₀ (u + δ)) volume :=
      ((measurePreserving_add_right volume δ).integrable_comp_emb
        (Homeomorph.addRight δ).measurableEmbedding).mpr hf₀
    have h1 : Integrable ((Set.Icc 0 (1 - δ) ∩ Set.Iio t).indicator f₀) volume :=
      (integrable_indicator_iff (measurableSet_Icc.inter measurableSet_Iio)).mpr
        (Integrable.integrableOn hf₀)
    have h2 : Integrable ((Set.Icc 0 (1 - δ) ∩ Set.Ici t).indicator (fun u ↦ f₀ (u + δ))) volume :=
      (integrable_indicator_iff (measurableSet_Icc.inter measurableSet_Ici)).mpr
        (Integrable.integrableOn hf_shift)
    refine (Integrable.add h1 h2).congr (EventuallyEq.of_eq (funext fun u ↦ ?_))
    simp only [Pi.add_apply]
    by_cases hu : u ∈ Set.Icc 0 (1 - δ)
    · by_cases hlt : u < t
      · have hmem1 : u ∈ Set.Icc 0 (1 - δ) ∩ Set.Iio t := ⟨hu, hlt⟩
        simp [Set.indicator_of_mem hu, Set.indicator_of_mem hmem1,
          windowComplementMap, hle, hlt]
      · have hmem2 : u ∈ Set.Icc 0 (1 - δ) ∩ Set.Ici t := ⟨hu, not_lt.mp hlt⟩
        simp [Set.indicator_of_mem hu, Set.indicator_of_mem hmem2,
          windowComplementMap, hle, hlt]
    · have hnot1 : u ∉ Set.Icc 0 (1 - δ) ∩ Set.Iio t := fun h ↦ hu h.1
      have hnot2 : u ∉ Set.Icc 0 (1 - δ) ∩ Set.Ici t := fun h ↦ hu h.1
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot1,
        Set.indicator_of_notMem hnot2]
  · have hf_shift : Integrable (fun u ↦ f₀ (u + (t + δ - 1))) volume :=
      ((measurePreserving_add_right volume (t + δ - 1)).integrable_comp_emb
        (Homeomorph.addRight (t + δ - 1)).measurableEmbedding).mpr hf₀
    have hae : (Set.Icc 0 (1 - δ)).indicator (fun u ↦ f₀ (windowComplementMap δ t u)) =ᵐ[volume]
        (Set.Ico 0 (1 - δ)).indicator (fun u ↦ f₀ (u + (t + δ - 1))) := by
      filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with u hu
      have hne : u ≠ 1 - δ := by simpa using hu
      by_cases hu0 : 0 ≤ u
      · by_cases hu1 : u < 1 - δ
        · have hmem_cc : u ∈ Set.Icc 0 (1 - δ) := ⟨hu0, hu1.le⟩
          have hmem_co : u ∈ Set.Ico 0 (1 - δ) := ⟨hu0, hu1⟩
          simp [Set.indicator_of_mem hmem_cc, Set.indicator_of_mem hmem_co,
            windowComplementMap, hle, hu1]
        · have hgt : 1 - δ < u := lt_of_le_of_ne (not_lt.mp hu1) hne.symm
          have hnot_cc : u ∉ Set.Icc 0 (1 - δ) := fun h ↦ hgt.not_ge h.2
          have hnot_co : u ∉ Set.Ico 0 (1 - δ) := fun h ↦ hgt.not_ge h.2.le
          simp [Set.indicator_of_notMem hnot_cc, Set.indicator_of_notMem hnot_co]
      · have hnot_cc : u ∉ Set.Icc 0 (1 - δ) := fun h ↦ hu0 h.1
        have hnot_co : u ∉ Set.Ico 0 (1 - δ) := fun h ↦ hu0 h.1
        simp [Set.indicator_of_notMem hnot_cc, Set.indicator_of_notMem hnot_co]
    exact ((integrable_indicator_iff measurableSet_Ico).mpr
      (Integrable.integrableOn hf_shift)).congr hae.symm

private lemma exists_slidingWindow_integral_eq {f₀ : ℝ → ℝ} (hf₀ : Integrable f₀ volume)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ x in slidingWindow (1 / (M : ℝ)) t, f₀ x =
        (1 / (M : ℝ)) * ∫ x in Set.Icc (0 : ℝ) 1, f₀ x := by
  let δ : ℝ := 1 / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) hM_pos.le
  let F : ℝ → ℝ := fun b ↦ ∫ x in (0 : ℝ)..b, f₀ x
  let g : ℝ → ℝ := fun t ↦ ∫ x in slidingWindow δ t, f₀ x
  have hsum : ∑ j ∈ Finset.range M, g ((j : ℝ) * δ) = ∫ x in Set.Icc (0 : ℝ) 1, f₀ x := by
    have hterm : ∀ j ∈ Finset.range M,
        g ((j : ℝ) * δ) = F (((j + 1 : ℕ) : ℝ) * δ) - F ((j : ℝ) * δ) := by
      intro j hj
      have hj_lt : j < M := Finset.mem_range.mp hj
      have hj1 : j + 1 ≤ M := hj_lt
      have hj_real : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj1
      have hle : (j : ℝ) * δ ≤ 1 - δ := by
        have hmul : ((j : ℝ) + 1) * δ ≤ (M : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by push_cast at hj_real; exact hj_real) hδ0.le
        have hMδ : (M : ℝ) * δ = 1 := mul_one_div_cancel hM_pos.ne'
        linarith
      have h1 : (j : ℝ) * δ ≤ 1 := by linarith
      rw [show g ((j : ℝ) * δ) = ∫ x in slidingWindow δ ((j : ℝ) * δ), f₀ x from rfl,
        setIntegral_slidingWindow hf₀ hδ0.le hδ1 h1,
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hle).elim)]
      have hadd : (j : ℝ) * δ + δ = ((j + 1 : ℕ) : ℝ) * δ := by
        push_cast
        ring
      rw [hadd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j ↦ F ((j : ℝ) * δ))]
    have hMδ : (M : ℝ) * δ = 1 := mul_one_div_cancel hM_pos.ne'
    simp only [Nat.cast_zero, zero_mul, hMδ]
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    have hF1 : F 1 = ∫ x in Set.Icc (0 : ℝ) 1, f₀ x := by
      simp only [F]
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    linarith
  let target : ℝ := (1 / (M : ℝ)) * ∫ x in Set.Icc (0 : ℝ) 1, f₀ x
  have hex_le : ∃ j₁ ∈ Finset.range M, g ((j₁ : ℝ) * δ) ≤ target := by
    by_contra hno
    push Not at hno
    have hgt : ∑ j ∈ Finset.range M, target < ∑ j ∈ Finset.range M, g ((j : ℝ) * δ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hno
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum] at hgt
    have heq : (M : ℝ) * target = ∫ x in Set.Icc (0 : ℝ) 1, f₀ x := by
      simp only [target]
      rw [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul]
    linarith
  have hex_ge : ∃ j₂ ∈ Finset.range M, target ≤ g ((j₂ : ℝ) * δ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ j ∈ Finset.range M, g ((j : ℝ) * δ) < ∑ j ∈ Finset.range M, target :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hno
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum] at hlt
    have heq : (M : ℝ) * target = ∫ x in Set.Icc (0 : ℝ) 1, f₀ x := by
      simp only [target]
      rw [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul]
    linarith
  obtain ⟨j₁, hj₁, hg₁⟩ := hex_le
  obtain ⟨j₂, hj₂, hg₂⟩ := hex_ge
  let t₁ : ℝ := (j₁ : ℝ) * δ
  let t₂ : ℝ := (j₂ : ℝ) * δ
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hj_le : (j₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj₁).le
    calc
      (j₁ : ℝ) * δ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hj_le hδ0.le
      _ = 1 := mul_one_div_cancel hM_pos.ne'
  have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hj_le : (j₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj₂).le
    calc
      (j₂ : ℝ) * δ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hj_le hδ0.le
      _ = 1 := mul_one_div_cancel hM_pos.ne'
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    continuousOn_setIntegral_slidingWindow hf₀ hδ0.le hδ1
  rcases le_total t₁ t₂ with h12 | h21
  · obtain ⟨t, ht_sub, ht_eq⟩ := intermediate_value_Icc h12
      (hg_cont.mono (Set.Icc_subset_Icc ht₁_mem.1 ht₂_mem.2)) ⟨hg₁, hg₂⟩
    exact ⟨t, Set.Icc_subset_Icc ht₁_mem.1 ht₂_mem.2 ht_sub, ht_eq⟩
  · obtain ⟨t, ht_sub, ht_eq⟩ := intermediate_value_Icc' h21
      (hg_cont.mono (Set.Icc_subset_Icc ht₂_mem.1 ht₁_mem.2)) ⟨hg₁, hg₂⟩
    exact ⟨t, Set.Icc_subset_Icc ht₂_mem.1 ht₁_mem.2 ht_sub, ht_eq⟩

private lemma exists_measurable_partition_Icc_of_integrable
    {f₀ : ℝ → ℝ} (hf₀ : Integrable f₀ volume) {M : ℕ} (hM : 1 ≤ M) :
    ∃ S : Fin M → Set ℝ,
      (∀ i, MeasurableSet (S i)) ∧
      (∀ i, S i ⊆ Set.Icc (0 : ℝ) 1) ∧
      Pairwise (Disjoint on S) ∧
      (⋃ i, S i) = Set.Icc (0 : ℝ) 1 ∧
      (∀ i, volume (S i) = ENNReal.ofReal (1 / (M : ℝ))) ∧
      ∀ i, ∫ x in S i, f₀ x = (1 / (M : ℝ)) * ∫ x in Set.Icc (0 : ℝ) 1, f₀ x := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  clear hM
  induction k generalizing f₀ with
  | zero =>
      refine ⟨fun _ ↦ Set.Icc 0 1, fun _ ↦ measurableSet_Icc, fun _ ↦ Subset.rfl, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        have heq : i = j := Fin.ext (by omega)
        exact (hij heq).elim
      · ext x
        simp
      · intro _
        rw [Real.volume_Icc]
        norm_num
      · intro _
        simp
  | succ k ih =>
      let M' : ℕ := k + 1
      let M : ℕ := M' + 1
      have hM : 2 ≤ M := by omega
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
      let δ : ℝ := 1 / (M : ℝ)
      have hδ0 : 0 < δ := by positivity
      have hδ_lt1 : δ < 1 := by
        rw [div_lt_one hM_pos]
        exact_mod_cast (by omega : 1 < M)
      have hδ1 : δ ≤ 1 := hδ_lt1.le
      obtain ⟨t, ht_mem, ht_int⟩ := exists_slidingWindow_integral_eq hf₀ hM
      let W : Set ℝ := slidingWindow δ t
      have hW_meas : MeasurableSet W := measurableSet_slidingWindow δ t
      have hW_sub : W ⊆ Set.Icc 0 1 := slidingWindow_subset_Icc hδ1 ht_mem.1 ht_mem.2
      have hW_vol : volume W = ENNReal.ofReal δ := volume_slidingWindow hδ1 ht_mem.2
      let α : ℝ := 1 - δ
      have hα_pos : 0 < α := by linarith
      let φ : ℝ → ℝ := windowComplementMap δ t
      let g_ind : ℝ → ℝ := (Set.Icc 0 α).indicator (fun u ↦ f₀ (φ u))
      have hg_ind : Integrable g_ind volume := integrable_windowComplement_comp hf₀
      let h : ℝ → ℝ := fun s ↦ g_ind (α * s)
      have hh : Integrable h volume := hg_ind.comp_mul_left' hα_pos.ne'
      obtain ⟨T, hT_meas, hT_sub, hT_disj, hT_union, hT_vol, hT_int⟩ := ih hh
      let scaleSet : Fin M' → Set ℝ := fun j ↦ (α * ·) '' T j
      have hscale_sub : ∀ j, scaleSet j ⊆ Set.Icc 0 α := by
        rintro j _ ⟨s, hs, rfl⟩
        have hs' := hT_sub j hs
        exact ⟨mul_nonneg hα_pos.le hs'.1, by nlinarith [hs'.2]⟩
      have hscale_meas : ∀ j, MeasurableSet (scaleSet j) := fun j ↦
        (Homeomorph.mulLeft₀ α hα_pos.ne').measurableEmbedding.measurableSet_image.mpr (hT_meas j)
      have hscale_vol : ∀ j, volume (scaleSet j) = ENNReal.ofReal δ := by
        intro j
        have himg : scaleSet j = α • T j := by
          ext x
          simp [scaleSet, Set.mem_smul_set]
        rw [himg, Measure.addHaar_smul_of_nonneg volume hα_pos.le, Module.finrank_self, pow_one,
          hT_vol j, ← ENNReal.ofReal_mul hα_pos.le]
        congr 1
        have hM_cast : (M : ℝ) = (M' : ℝ) + 1 := by simp [M]
        dsimp only [α, δ]
        field_simp [hM_pos.ne', hM'_pos.ne']
        linarith
      have hscale_int :
          ∀ j, ∫ u in scaleSet j, f₀ (φ u) = (1 / (M : ℝ)) * ∫ x in Set.Icc 0 1, f₀ x := by
        intro j
        have h1 : ∫ u in scaleSet j, f₀ (φ u) = ∫ u in scaleSet j, g_ind u := by
          refine setIntegral_congr_fun (hscale_meas j) fun u hu ↦ ?_
          simp [g_ind, Set.indicator_of_mem (hscale_sub j hu)]
        have h2 : ∫ u in scaleSet j, g_ind u = α * ∫ s in T j, h s := by
          have himg : scaleSet j = α • T j := by
            ext x
            simp [scaleSet, Set.mem_smul_set]
          have hsmul := Measure.setIntegral_comp_smul_of_pos volume g_ind (T j) hα_pos
          rw [Module.finrank_self, pow_one, ← himg] at hsmul
          have heq : ∫ s in T j, g_ind (α • s) = ∫ s in T j, h s := rfl
          rw [heq, smul_eq_mul] at hsmul
          rw [hsmul, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
        have h3 : ∫ s in Set.Icc (0 : ℝ) 1, h s = α⁻¹ * ∫ u in Set.Icc 0 α, f₀ (φ u) := by
          have himg : (α * ·) '' Set.Icc (0 : ℝ) 1 = Set.Icc 0 α := by
            ext u
            simp only [mem_image, mem_Icc]
            constructor
            · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
              exact ⟨mul_nonneg hα_pos.le hs0, by nlinarith⟩
            · rintro ⟨hu0, hu1⟩
              refine ⟨u / α, ⟨div_nonneg hu0 hα_pos.le, (div_le_one hα_pos).mpr hu1⟩, ?_⟩
              exact mul_div_cancel₀ u hα_pos.ne'
          have hsmul := Measure.setIntegral_comp_smul_of_pos volume g_ind (Set.Icc (0 : ℝ) 1) hα_pos
          rw [Module.finrank_self, pow_one] at hsmul
          have himg_smul : α • Set.Icc (0 : ℝ) 1 = Set.Icc 0 α := by
            rw [← himg]
            ext x
            simp [Set.mem_smul_set]
          rw [himg_smul] at hsmul
          have hint_eq : ∫ u in Set.Icc 0 α, g_ind u = ∫ u in Set.Icc 0 α, f₀ (φ u) := by
            refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
            simp [g_ind, Set.indicator_of_mem hu]
          simpa [h, hint_eq] using hsmul
        have h4 : ∫ u in Set.Icc 0 α, f₀ (φ u) = (1 - δ) * ∫ x in Set.Icc (0 : ℝ) 1, f₀ x := by
          rw [← setIntegral_image_windowComplementMap hf₀ hδ0 ht_mem.2 measurableSet_Icc
              Subset.rfl,
            image_windowComplementMap_Icc hδ0 hδ1 ht_mem.1 ht_mem.2]
          have hsplit : (∫ x in W, f₀ x) + ∫ x in Set.Icc 0 1 \ W, f₀ x =
              ∫ x in Set.Icc (0 : ℝ) 1, f₀ x := by
            rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff hW_meas)
              hf₀.integrableOn hf₀.integrableOn, union_sdiff_cancel hW_sub]
          linarith [ht_int]
        rw [h1, h2, hT_int j, h3, h4]
        dsimp only [α, δ, M, M'] at hM_pos hM'_pos ⊢
        push_cast at hM_pos hM'_pos ⊢
        field_simp [hM_pos.ne', hM'_pos.ne', hα_pos.ne']
        linarith
      let S : Fin (M' + 1) → Set ℝ := Fin.cons W (fun j ↦ φ '' scaleSet j)
      refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hW_meas (fun j ↦ ?_) i
        exact measurableSet_image_windowComplementMap (hscale_meas j) (hscale_sub j)
      · intro i
        refine Fin.cases hW_sub (fun j ↦ ?_) i
        exact (Set.image_mono (hscale_sub j)).trans
          ((image_windowComplementMap_Icc hδ0 hδ1 ht_mem.1 ht_mem.2).trans_subset
            Set.sdiff_subset)
      · intro i j hij
        simp only [Function.onFun]
        revert hij
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro hij
          exact (hij rfl).elim
        · intro _
          simp only [S, Fin.cons_zero, Fin.cons_succ]
          rw [Set.disjoint_left]
          rintro x hxW ⟨u, hu, rfl⟩
          exact ((Set.image_mono (hscale_sub j')).trans
            (image_windowComplementMap_Icc hδ0 hδ1 ht_mem.1 ht_mem.2).subset ⟨u, hu, rfl⟩).2 hxW
        · intro _
          simp only [S, Fin.cons_zero, Fin.cons_succ]
          rw [Set.disjoint_left]
          rintro x ⟨u, hu, rfl⟩ hxW
          exact ((Set.image_mono (hscale_sub i')).trans
            (image_windowComplementMap_Icc hδ0 hδ1 ht_mem.1 ht_mem.2).subset ⟨u, hu, rfl⟩).2 hxW
        · intro hij
          simp only [S, Fin.cons_succ]
          have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
          rw [Set.disjoint_left]
          rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
          have hu_eq : u₁ = u₂ :=
            windowComplementMap_injOn hδ0 ht_mem.2 (hscale_sub i' hu₁) (hscale_sub j' hu₂) heq.symm
          subst hu_eq
          rcases hu₁ with ⟨s₁, hs₁, rfl⟩
          rcases hu₂ with ⟨s₂, hs₂, hs_eq⟩
          have hs_eq' : s₁ = s₂ := mul_left_cancel₀ hα_pos.ne' hs_eq.symm
          subst hs_eq'
          exact Set.disjoint_left.mp (hT_disj hij') hs₁ hs₂
      · ext x
        simp only [S, mem_iUnion]
        rw [Fin.exists_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        constructor
        · rintro (hxW | ⟨j, u, hu, rfl⟩)
          · exact hW_sub hxW
          · exact ((Set.image_mono (hscale_sub j)).trans
              ((image_windowComplementMap_Icc hδ0 hδ1 ht_mem.1 ht_mem.2).trans_subset
                Set.sdiff_subset)) ⟨u, hu, rfl⟩
        · intro hx
          by_cases hxW : x ∈ W
          · exact Or.inl hxW
          · have hx_diff : x ∈ Set.Icc 0 1 \ W := ⟨hx, hxW⟩
            rw [← image_windowComplementMap_Icc hδ0 hδ1 ht_mem.1 ht_mem.2] at hx_diff
            rcases hx_diff with ⟨u, hu, rfl⟩
            have hu_div : u / α ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg hu.1 hα_pos.le, (div_le_one hα_pos).mpr hu.2⟩
            rw [← hT_union] at hu_div
            obtain ⟨j, hj⟩ := mem_iUnion.mp hu_div
            exact Or.inr ⟨j, u, ⟨u / α, hj, mul_div_cancel₀ u hα_pos.ne'⟩, rfl⟩
      · intro i
        refine Fin.cases hW_vol (fun j ↦ ?_) i
        simp only [S, Fin.cons_succ]
        rw [volume_image_windowComplementMap hδ0 ht_mem.2 (hscale_meas j) (hscale_sub j),
          hscale_vol j]
      · intro i
        refine Fin.cases ht_int (fun j ↦ ?_) i
        simp only [S, Fin.cons_succ]
        rw [setIntegral_image_windowComplementMap hf₀ hδ0 ht_mem.2 (hscale_meas j)
          (hscale_sub j), hscale_int j]

/-- **Bennett–Sharpley equal-measure equal-integral partition**: for every Lebesgue-integrable
function $f : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ and every $M \ge 1$, there exists a
measurable $M$-way partition $(S_i)_{i < M}$ of $[0, 1]$ such that each $S_i$ has Lebesgue measure
$1 / M$ and $\int_{S_i} f = \frac{1}{M} \int_{[0, 1]} f$. -/
theorem exists_measurable_partition_Icc_volume_and_setIntegral_eq
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ S : Fin M → Set ℝ,
      (∀ i, MeasurableSet (S i)) ∧
      (∀ i, S i ⊆ Set.Icc (0 : ℝ) 1) ∧
      Pairwise (Disjoint on S) ∧
      (⋃ i, S i) = Set.Icc (0 : ℝ) 1 ∧
      (∀ i, volume (S i) = ENNReal.ofReal (1 / (M : ℝ))) ∧
      ∀ i, ∫ x in S i, f x = (1 / (M : ℝ)) * ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  have hf₀ : Integrable f₀ volume := hf.integrable_indicator measurableSet_Icc
  obtain ⟨S, hS_meas, hS_sub, hS_disj, hS_union, hS_vol, hS_int⟩ :=
    exists_measurable_partition_Icc_of_integrable hf₀ hM
  have hf₀_univ : ∫ x in Set.Icc (0 : ℝ) 1, f₀ x = ∫ x in Set.Icc (0 : ℝ) 1, f x :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦ Set.indicator_of_mem hx f
  refine ⟨S, hS_meas, hS_sub, hS_disj, hS_union, hS_vol, fun i ↦ ?_⟩
  have hf₀_i : ∫ x in S i, f₀ x = ∫ x in S i, f x :=
    setIntegral_congr_fun (hS_meas i) fun x hx ↦ Set.indicator_of_mem (hS_sub i hx) f
  rw [← hf₀_i, ← hf₀_univ, hS_int i]

end EqualIntegralPartition

end MeasureTheory

end
