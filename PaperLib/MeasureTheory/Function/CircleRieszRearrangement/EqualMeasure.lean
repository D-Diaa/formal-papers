module

public import PaperLib.MeasureTheory.Function.CircleRieszRearrangement.SetEquality

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Equal-Measure Set Equality and Center Uniqueness for Circle Riesz Rearrangement

This module completes the set-level Burchard–Hajaiej characterization for `circleRieszSet`:

1. **Shifted-arc center uniqueness (`MeasureTheory.shiftedArc_eq_of_ae_eq`)**: two shifted arcs of
   radius `r ∈ (0, π)` that agree almost everywhere on `(-π, π)` have centers differing by an
   integer multiple of `2 * π`, hence coincide at all radii.
2. **Equal-measure case (`MeasureTheory.circleRieszSet_eq_case_eq`)**: if `0 < a < 2 * π`,
   `volume (A ∩ Ioo (-π) π) = volume (B ∩ Ioo (-π) π) = ENNReal.ofReal a`, and
   `circleRieszSet r A B = circleRieszSet r (Ioo (-a/2) (a/2)) (Ioo (-a/2) (a/2))` for all
   `r ∈ Ioo 0 π`, then `A` and `B` are simultaneous shifted arcs of length `a`.
3. **Unified set-level equality (`MeasureTheory.circleRieszSet_eq_of_forall_Ioo`)**: combines the
   `<`, `=`, and `>` measure cases into a single theorem for all `a, b ∈ Ioo 0 (2 * π)`.

## Main declarations
* `MeasureTheory.shiftedArc_eq_of_ae_eq`
* `MeasureTheory.circleRieszSet_eq_case_eq`
* `MeasureTheory.circleRieszSet_eq_of_forall_Ioo`
-/

@[expose] public section
noncomputable section
open Filter Metric Real Set Topology
open scoped ENNReal symmDiff
namespace MeasureTheory

/-! ### Center Uniqueness for Shifted Circle Arcs -/
section ShiftedArcUniqueness

private lemma shiftedArc_indicator_periodic (z r : ℝ) :
    Function.Periodic ((shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞)) (2 * π) := fun x ↦ by
  by_cases hx : x ∈ shiftedArc z r
  · simp [Set.indicator_of_mem ((shiftedArc_add_two_pi z r x).2 hx), Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem (mt (shiftedArc_add_two_pi z r x).1 hx),
      Set.indicator_of_notMem hx]

private lemma toIocMod_abs_gt_of_mem_Ioo {r u : ℝ} (hr0 : 0 ≤ r) (hrπ : r < π)
    (hu : u ∈ Ioo r (2 * π - r)) :
    r < |toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) u| := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  rcases le_or_gt u π with hu_le | hu_gt
  · have hmem : u ∈ Ioc (-π) (-π + 2 * π) := ⟨by linarith [hu.1, hu.2], by linarith⟩
    have hm : toIocMod hp (-π) u = u := (toIocMod_eq_self hp).2 hmem
    change r < |toIocMod hp (-π) u|
    rw [hm, abs_of_pos (by linarith [hu.1])]
    exact hu.1
  · have hmem : u - 2 * π ∈ Ioc (-π) (-π + 2 * π) := ⟨by linarith, by linarith [hu.2]⟩
    have hm : toIocMod hp (-π) u = u - 2 * π := by
      have h1 : toIocMod hp (-π) (u + (-1 : ℤ) • (2 * π)) = toIocMod hp (-π) u :=
        toIocMod_add_zsmul hp (-π) u (-1)
      rw [neg_one_zsmul, ← sub_eq_add_neg] at h1
      rw [← h1, (toIocMod_eq_self hp).2 hmem]
    change r < |toIocMod hp (-π) u|
    rw [hm, abs_of_neg (by linarith [hu.2])]
    linarith [hu.2]

private lemma shiftedArc_disjoint_witness {z₁ z₂ r : ℝ} (hr0 : 0 < r) (hrπ : r < π)
    (hδ_pos : 0 < toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) (z₁ - z₂))
    (h_ae : (shiftedArc z₁ r).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume]
      (shiftedArc z₂ r).indicator 1) : False := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  let δ := toIocMod hp (-π) (z₁ - z₂)
  have hδ_mem : δ ∈ Ioc (-π) π := by
    simpa [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc hp (-π) (z₁ - z₂)
  have hδ_le : δ ≤ π := hδ_mem.2
  let lo := max (-r) (r - δ)
  let hi := min r (2 * π - r - δ)
  have hlo_hi : lo < hi := by
    dsimp [lo, hi]
    exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let J := (fun x ↦ x + z₂) ⁻¹' Ioo lo hi
  have hJ_pos : 0 < volume J := by
    rw [(measurePreserving_add_right volume z₂).measure_preimage
      measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hlo_hi)
  have hJ_sub : J ⊆ {x | (shiftedArc z₁ r).indicator (1 : ℝ → ℝ≥0∞) x ≠
      (shiftedArc z₂ r).indicator 1 x} := by
    intro x hx
    have hx_lo : lo < x + z₂ := hx.1
    have hx_hi : x + z₂ < hi := hx.2
    have hmem2 : x ∈ shiftedArc z₂ r := by
      have hI : x + z₂ ∈ Ioo (-r) r :=
        ⟨(le_max_left _ _).trans_lt hx_lo, hx_hi.trans_le (min_le_left _ _)⟩
      exact ((circleArc_inter_Ioo hrπ.le).symm ▸ hI).1
    have hnot1 : x ∉ shiftedArc z₁ r := by
      intro h1
      have hu : x + z₂ + δ ∈ Ioo r (2 * π - r) :=
        ⟨by linarith [(le_max_right (-r) (r - δ)).trans_lt hx_lo],
         by linarith [hx_hi.trans_le (min_le_right r (2 * π - r - δ))]⟩
      have hmod_eq : toIocMod hp (-π) (x + z₁) = toIocMod hp (-π) (x + z₂ + δ) := by
        refine (toIocMod_eq_toIocMod hp).2 ⟨-toIocDiv hp (-π) (z₁ - z₂), ?_⟩
        have hsum := toIocMod_add_toIocDiv_zsmul hp (-π) (z₁ - z₂)
        change δ + toIocDiv hp (-π) (z₁ - z₂) • (2 * π) = z₁ - z₂ at hsum
        rw [zsmul_eq_mul] at hsum; rw [neg_zsmul, zsmul_eq_mul]; linarith
      have hgt := toIocMod_abs_gt_of_mem_Ioo hr0.le hrπ hu
      change |toIocMod hp (-π) (x + z₁)| < r at h1
      change r < |toIocMod hp (-π) (x + z₂ + δ)| at hgt
      rw [hmod_eq] at h1; linarith
    simp only [mem_ofPred_eq, Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem2,
      Pi.one_apply, ne_eq, zero_ne_one, not_false_eq_true]
  have hnull : volume J = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at h_ae
    exact measure_mono_null hJ_sub h_ae
  exact hJ_pos.ne' hnull

/-- If two shifted circle arcs of radius `r ∈ (0, π)` agree almost everywhere on `Ioo (-π) π`,
their shifts differ by an integer multiple of `2 * π`, so they agree at every radius `r'`. -/
theorem shiftedArc_eq_of_ae_eq {z₁ z₂ r : ℝ} (hr0 : 0 < r) (hrπ : r < π)
    (hae : shiftedArc z₁ r ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z₂ r ∩ Ioo (-π) π) :
    ∀ r' : ℝ, shiftedArc z₁ r' = shiftedArc z₂ r' := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have h_ae_ind : (shiftedArc z₁ r).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume]
      (shiftedArc z₂ r).indicator 1 := by
    refine ae_eq_of_periodic_ae_eq_Ioo (shiftedArc_indicator_periodic z₁ r)
      (shiftedArc_indicator_periodic z₂ r) ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [eventuallyEqSet_iff.mp hae] with x hx hxI
    by_cases h1 : x ∈ shiftedArc z₁ r
    · have h2 : x ∈ shiftedArc z₂ r := (hx.1 ⟨h1, hxI⟩).1
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h2 : x ∉ shiftedArc z₂ r := fun h ↦ h1 (hx.2 ⟨h, hxI⟩).1
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hmod0 : toIocMod hp (-π) (z₁ - z₂) = 0 := by
    rcases lt_trichotomy (toIocMod hp (-π) (z₁ - z₂)) 0 with hneg | hzero | hpos
    · exfalso
      have hpos2 : 0 < toIocMod hp (-π) (z₂ - z₁) := by
        have hmem := toIocMod_mem_Ioc hp (-π) (z₁ - z₂)
        have hmem2 : -toIocMod hp (-π) (z₁ - z₂) ∈ Ioc (-π) (-π + 2 * π) :=
          ⟨by linarith [hmem.1], by linarith [hmem.1]⟩
        have heq : toIocMod hp (-π) (z₂ - z₁) = -toIocMod hp (-π) (z₁ - z₂) := by
          rw [← (toIocMod_eq_self hp).2 hmem2]
          refine (toIocMod_eq_toIocMod hp).2 ⟨toIocDiv hp (-π) (z₁ - z₂), ?_⟩
          have hsum := toIocMod_add_toIocDiv_zsmul hp (-π) (z₁ - z₂)
          rw [zsmul_eq_mul] at hsum ⊢; linarith
        rw [heq]; linarith
      exact shiftedArc_disjoint_witness hr0 hrπ hpos2 h_ae_ind.symm
    · exact hzero
    · exact False.elim (shiftedArc_disjoint_witness hr0 hrπ hpos h_ae_ind)
  have hdiff : z₁ - z₂ = toIocDiv hp (-π) (z₁ - z₂) • (2 * π) := by
    have hsum := toIocMod_add_toIocDiv_zsmul hp (-π) (z₁ - z₂)
    rw [hmod0, zero_add] at hsum; exact hsum.symm
  intro r'
  ext x
  simp only [mem_shiftedArc, circleArc_def, mem_ofPred_eq]
  have hmod_x : toIocMod hp (-π) (x + z₁) = toIocMod hp (-π) (x + z₂) := by
    refine (toIocMod_eq_toIocMod hp).2 ⟨-toIocDiv hp (-π) (z₁ - z₂), ?_⟩
    rw [neg_zsmul, ← hdiff]; ring
  change |toIocMod hp (-π) (x + z₁)| < r' ↔ |toIocMod hp (-π) (x + z₂)| < r'
  rw [hmod_x]

end ShiftedArcUniqueness

/-! ### Equal-Measure Burchard–Hajaiej Set Equality (`|A| = |B| = a`) -/

section EqualMeasure

private lemma Ioo_ae_eq_union_Ioo {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Ioo a c =ᵐ[volume] Ioo a b ∪ Ioo b c := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (s := Ioo a c \ (Ioo a b ∪ Ioo b c)) (t := {b}) (fun x hx ↦ ?_)
      (measure_singleton b),
    measure_mono_null (s := (Ioo a b ∪ Ioo b c) \ Ioo a c) (t := ∅) (fun x hx ↦ ?_)
      measure_empty⟩
  · simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hx
    rcases lt_trichotomy x b with hlt | rfl | hgt
    · rcases hx.2.1 with h | h <;> linarith [hx.1.1]
    · rfl
    · rcases hx.2.2 with h | h <;> linarith [hx.1.2]
  · simp only [Set.mem_sdiff, mem_union, mem_Ioo] at hx
    rcases hx.1 with h1 | h2
    · exact hx.2 ⟨h1.1, h1.2.trans hbc⟩
    · exact hx.2 ⟨hab.trans h2.1, h2.2⟩

private def circleOverlap (A B : Set ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-π) π,
    (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) x * (periodicLift B).indicator 1 (x - t)

private lemma circleOverlap_ne_top (A B : Set ℝ) (t : ℝ) : circleOverlap A B t ≠ ∞ := by
  have hle : circleOverlap A B t ≤ volume (Ioo (-π) π) := by
    refine (setLIntegral_mono' measurableSet_Ioo fun x _ ↦ ?_).trans
      (by rw [setLIntegral_const, one_mul])
    by_cases h1 : x ∈ periodicLift A <;> by_cases h2 : x - t ∈ periodicLift B <;> simp [h1, h2]
  exact ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hle

private lemma continuous_circleOverlap {B : Set ℝ} (hB : MeasurableSet B) (A : Set ℝ) :
    Continuous fun t : ℝ ↦ (circleOverlap A B t).toReal := by
  let S : Set ℝ := (fun u ↦ -u) ⁻¹' periodicLift B
  have hS : MeasurableSet S := (measurableSet_periodicLift hB).preimage measurable_neg
  have heq : (fun t : ℝ ↦ (circleOverlap A B t).toReal) =
      fun t : ℝ ↦ (∫⁻ x in Ioo (-π) π,
        (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) x * S.indicator 1 (t - x)).toReal := by
    funext t; congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    have hmem : t - x ∈ S ↔ x - t ∈ periodicLift B := by simp only [S, mem_preimage, neg_sub]
    by_cases h : x - t ∈ periodicLift B
    · simp [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.2 h)]
    · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.1 h)]
  rw [heq]; exact continuous_lintegral_inter_sub (periodicLift A) hS

private lemma circleOverlap_self_neg (A : Set ℝ) (t : ℝ) :
    circleOverlap A A (-t) = circleOverlap A A t := by
  dsimp only [circleOverlap]
  have hper : Function.Periodic (fun x ↦ (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) x *
      (periodicLift A).indicator 1 (x - t)) (2 * π) := fun x ↦ by
    have h2 : (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) (x + 2 * π - t) =
        (periodicLift A).indicator 1 (x - t) := by
      rw [show x + 2 * π - t = (x - t) + 2 * π by ring]; exact periodicLift_periodic_indicator A _
    change (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) (x + 2 * π) *
        (periodicLift A).indicator 1 (x + 2 * π - t) = _
    rw [periodicLift_periodic_indicator A x, h2]
  rw [← lintegral_Ioo_add_of_periodic hper t]
  exact setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
    rw [show x - -t = x + t by ring, show x + t - t = x by ring, mul_comm]

private lemma circleRieszSet_eq_lintegral_circleOverlap {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {r : ℝ} (hrπ : r ≤ π) :
    circleRieszSet r A B = ∫⁻ t in Ioo (-r) r, circleOverlap A B t := by
  have hinner : ∀ x : ℝ, (∫⁻ y in Ioo (-π) π,
      (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x - y) * (periodicLift B).indicator 1 y) =
      ∫⁻ t in Ioo (-r) r, (periodicLift B).indicator 1 (x - t) := fun x ↦ by
    have hper : Function.Periodic (fun u ↦ (circleArc r).indicator (1 : ℝ → ℝ≥0∞) u *
        (periodicLift B).indicator 1 (x - u)) (2 * π) := fun u ↦ by
      have hC : (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (u + 2 * π) =
          (circleArc r).indicator 1 u := by
        by_cases hu : u ∈ circleArc r
        · simp [Set.indicator_of_mem ((circleArc_add_two_pi r u).2 hu), Set.indicator_of_mem hu]
        · simp [Set.indicator_of_notMem (mt (circleArc_add_two_pi r u).1 hu),
            Set.indicator_of_notMem hu]
      have hB' : (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) (x - (u + 2 * π)) =
          (periodicLift B).indicator 1 (x - u) := by
        have h := periodicLift_periodic_indicator B (x - (u + 2 * π))
        rw [show x - (u + 2 * π) + 2 * π = x - u by ring] at h
        exact h.symm
      change (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (u + 2 * π) *
          (periodicLift B).indicator 1 (x - (u + 2 * π)) = _
      rw [hC, hB']
    have hsub_neg : (∫⁻ y in Ioo (-π) π,
        (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x - y) * (periodicLift B).indicator 1 y) =
        ∫⁻ u in Ioo (-π) π,
          (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x + u) * (periodicLift B).indicator 1 (-u) := by
      have hneg_Ioo : (fun y : ℝ ↦ -y) ⁻¹' Ioo (-π) π = Ioo (-π) π := by
        ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun y ↦ (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x - y) *
            (periodicLift B).indicator 1 y) (Ioo (-π) π), hneg_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      simp [sub_neg_eq_add]
    rw [hsub_neg]
    have hshift : (∫⁻ u in Ioo (-π) π,
        (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x + u) * (periodicLift B).indicator 1 (-u)) =
        ∫⁻ t in Ioo (-π) π,
          (circleArc r).indicator (1 : ℝ → ℝ≥0∞) t * (periodicLift B).indicator 1 (x - t) := by
      refine (setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_).trans
        (lintegral_Ioo_add_of_periodic hper x)
      rw [show x + u = u + x by ring, show -u = x - (u + x) by ring]
    rw [hshift]
    have hsub_I : Ioo (-r) r ⊆ Ioo (-π) π := Ioo_subset_Ioo (by linarith) (by linarith)
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo (-r) r
    · have htC : t ∈ circleArc r := ((circleArc_inter_Ioo hrπ).symm ▸ ht).1
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem (hsub_I ht), Set.indicator_of_mem htC]
    · by_cases htI : t ∈ Ioo (-π) π
      · have htC : t ∉ circleArc r := fun h ↦ ht ((circleArc_inter_Ioo hrπ) ▸ ⟨h, htI⟩)
        simp [Set.indicator_of_notMem ht, Set.indicator_of_mem htI, Set.indicator_of_notMem htC]
      · simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem htI]
  have hLHS : circleRieszSet r A B = ∫⁻ x in Ioo (-π) π, ∫⁻ t in Ioo (-r) r,
      (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) x * (periodicLift B).indicator 1 (x - t) := by
    simp only [circleRieszSet_def]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hxA : A.indicator (1 : ℝ → ℝ≥0∞) x = (periodicLift A).indicator 1 x := by
      by_cases h1 : x ∈ A
      · simp [Set.indicator_of_mem h1,
          Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hx).2 h1)]
      · simp [Set.indicator_of_notMem h1,
          Set.indicator_of_notMem (mt (mem_periodicLift_iff_of_mem_Ioo hx).1 h1)]
    have hstep : (∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) x *
        (circleArc r).indicator 1 (x - y) * B.indicator 1 y) =
        (periodicLift A).indicator 1 x * ∫⁻ y in Ioo (-π) π,
          (circleArc r).indicator 1 (x - y) * (periodicLift B).indicator 1 y := by
      have hmy : Measurable fun y ↦
          (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x - y) * (periodicLift B).indicator 1 y :=
        ((measurable_const.indicator (measurableSet_circleArc r)).comp
          (measurable_const.sub measurable_id)).mul
          (measurable_const.indicator (measurableSet_periodicLift hB))
      rw [← lintegral_const_mul _ hmy]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hyB : B.indicator (1 : ℝ → ℝ≥0∞) y = (periodicLift B).indicator 1 y := by
        by_cases h1 : y ∈ B
        · simp [Set.indicator_of_mem h1,
            Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hy).2 h1)]
        · simp [Set.indicator_of_notMem h1,
            Set.indicator_of_notMem (mt (mem_periodicLift_iff_of_mem_Ioo hy).1 h1)]
      rw [hxA, hyB, mul_assoc]
    have hmt : Measurable fun t ↦ (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) (x - t) :=
      (measurable_const.indicator (measurableSet_periodicLift hB)).comp
        (measurable_const.sub measurable_id)
    rw [hstep, hinner x, ← lintegral_const_mul _ hmt]
  rw [hLHS]
  have hmp : Measurable fun p : ℝ × ℝ ↦ (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) p.1 *
      (periodicLift B).indicator 1 (p.1 - p.2) :=
    ((measurable_const.indicator (measurableSet_periodicLift hA)).comp measurable_fst).mul
      ((measurable_const.indicator (measurableSet_periodicLift hB)).comp
        (measurable_fst.sub measurable_snd))
  exact lintegral_lintegral_swap hmp.aemeasurable

private lemma circleOverlap_Ioo_self {a t : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ π)
    (ht : t ∈ Ioo (-π) π) :
    circleOverlap (Ioo (-a / 2) (a / 2)) (Ioo (-a / 2) (a / 2)) t = ENNReal.ofReal (a - |t|) := by
  dsimp only [circleOverlap]
  let I := Ioo (-a / 2) (a / 2)
  have hI_sub : I ⊆ Ioo (-π) π := Ioo_subset_Ioo (by linarith) (by linarith)
  let J := Ioo (max (-a / 2) (-a / 2 + t)) (min (a / 2) (a / 2 + t))
  have hJ_sub : J ⊆ Ioo (-π) π := fun x hx ↦
    hI_sub ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have h_eq : (∫⁻ x in Ioo (-π) π, (periodicLift I).indicator (1 : ℝ → ℝ≥0∞) x *
      (periodicLift I).indicator 1 (x - t)) = ∫⁻ x in Ioo (-π) π, J.indicator 1 x := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hiff : (x ∈ periodicLift I ∧ x - t ∈ periodicLift I) ↔ x ∈ J := by
      rw [mem_periodicLift_iff_of_mem_Ioo hx]
      constructor
      · rintro ⟨hxI, hxt⟩
        have hxt_Ioo : x - t ∈ Ioo (-π) π := by
          simp only [mem_periodicLift, zsmul_eq_mul] at hxt
          obtain ⟨k, hkI, _⟩ := hxt
          have h1 : (-1 : ℝ) < k := by
            have : -(2 * π) < (k : ℝ) * (2 * π) := by
              linarith [hxI.1, ht.2, hkI.2, haπ]
            nlinarith [Real.pi_pos]
          have h2 : (k : ℝ) < 1 := by
            have : (k : ℝ) * (2 * π) < 2 * π := by
              linarith [hxI.2, ht.1, hkI.1, haπ]
            nlinarith [Real.pi_pos]
          have hk0 : k = 0 := by
            have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
            have h2' : k < (1 : ℤ) := by exact_mod_cast h2
            omega
          subst hk0; simp only [Int.cast_zero, zero_mul, sub_zero] at hkI
          exact hI_sub hkI
        have hxtI : x - t ∈ I := (mem_periodicLift_iff_of_mem_Ioo hxt_Ioo).1 hxt
        exact ⟨max_lt hxI.1 (by linarith [hxtI.1]), lt_min hxI.2 (by linarith [hxtI.2])⟩
      · intro hxJ
        have hxI : x ∈ I := ⟨(le_max_left _ _).trans_lt hxJ.1, hxJ.2.trans_le (min_le_left _ _)⟩
        have hxtI : x - t ∈ I :=
          ⟨by linarith [(le_max_right (-a / 2) (-a / 2 + t)).trans_lt hxJ.1],
           by linarith [hxJ.2.trans_le (min_le_right (a / 2) (a / 2 + t))]⟩
        exact ⟨hxI, (mem_periodicLift_iff_of_mem_Ioo (hI_sub hxtI)).2 hxtI⟩
    by_cases hxJ : x ∈ J
    · have h1 := hiff.2 hxJ
      simp [Set.indicator_of_mem h1.1, Set.indicator_of_mem h1.2, Set.indicator_of_mem hxJ]
    · have h1 := mt hiff.1 hxJ
      rw [Set.indicator_of_notMem hxJ]
      by_cases hp1 : x ∈ periodicLift I <;> by_cases hp2 : x - t ∈ periodicLift I
      · exact False.elim (h1 ⟨hp1, hp2⟩)
      · simp [Set.indicator_of_notMem hp2]
      · simp [Set.indicator_of_notMem hp1]
      · simp [Set.indicator_of_notMem hp1]
  rw [h_eq, lintegral_indicator_one measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_left.2 hJ_sub, Real.volume_Ioo]
  congr 1
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos ht0, max_eq_left (by linarith), min_eq_right (by linarith)]; ring

private lemma continuous_eq_of_lintegral_Ioo_eq {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hu_nn : ∀ t, 0 ≤ u t) (hv_nn : ∀ t, 0 ≤ v t)
    (heq : ∀ r ∈ Ioo 0 π, (∫⁻ t in Ioo 0 r, ENNReal.ofReal (u t)) =
      ∫⁻ t in Ioo 0 r, ENNReal.ofReal (v t)) :
    ∀ t ∈ Icc 0 π, u t = v t := by
  have hint_eq : ∀ {c d : ℝ}, 0 < c → c < d → d < π →
      (∫⁻ t in Ioo c d, ENNReal.ofReal (u t)) = ∫⁻ t in Ioo c d, ENNReal.ofReal (v t) := by
    intro c d hc hcd hd
    have hsplit : ∀ (w : ℝ → ℝ),
        (∫⁻ t in Ioo 0 d, ENNReal.ofReal (w t)) =
          (∫⁻ t in Ioo 0 c, ENNReal.ofReal (w t)) + (∫⁻ t in Ioo c d, ENNReal.ofReal (w t)) := by
      intro w
      rw [setLIntegral_congr (Ioo_ae_eq_union_Ioo hc hcd), lintegral_union measurableSet_Ioo
        (Set.disjoint_left.2 fun x h1 h2 ↦ (h1.2.trans h2.1).false)]
    have hfin : ∀ (w : ℝ → ℝ), Continuous w →
        (∫⁻ t in Ioo 0 c, ENNReal.ofReal (w t)) ≠ ∞ := fun w hw ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
      have hle : (∫⁻ t in Ioo 0 c, ENNReal.ofReal (w t)) ≤
          ENNReal.ofReal (max M 0) * volume (Ioo 0 c) := by
        refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_).trans
          (by rw [setLIntegral_const])
        have hMt := hM t ⟨ht.1.le, ht.2.le⟩
        rw [Real.norm_eq_abs] at hMt
        exact ((le_abs_self (w t)).trans hMt).trans (le_max_left _ _)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hle
    have h1 := heq d ⟨hc.trans hcd, hd⟩
    have h2 := heq c ⟨hc, hcd.trans hd⟩
    rw [hsplit u, hsplit v, h2] at h1
    exact (ENNReal.add_right_inj (hfin v hv)).1 h1
  have h_nlt : ∀ (u' v' : ℝ → ℝ), Continuous u' → Continuous v' →
      (∀ t, 0 ≤ u' t) → (∀ t, 0 ≤ v' t) →
      (∀ {c d : ℝ}, 0 < c → c < d → d < π →
        (∫⁻ t in Ioo c d, ENNReal.ofReal (u' t)) = ∫⁻ t in Ioo c d, ENNReal.ofReal (v' t)) →
      ∀ t ∈ Ioo 0 π, ¬ u' t < v' t := by
    intro u' v' hu' hv' hu'_nn hv'_nn hint' t ht hlt
    let ε := (v' t - u' t) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hopen : IsOpen {x | u' x < u' t + ε ∧ v' t - ε < v' x} :=
      (isOpen_lt hu' continuous_const).inter (isOpen_lt continuous_const hv')
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t ⟨by linarith, by linarith⟩
    let d := min (t + δ / 2) ((t + π) / 2)
    have htd : t < d := lt_min (by linarith) (by linarith [ht.2])
    have hdπ : d < π := min_lt_of_right_lt (by linarith [ht.2])
    have hsub : ∀ x ∈ Ioo t d, u' x < u' t + ε ∧ v' t - ε < v' x := fun x hx ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
                linarith [hx.2.trans_le (min_le_left _ _)])
    have hu_eps : 0 ≤ u' t + ε := by linarith [hu'_nn t]
    have hv_eps : 0 ≤ v' t - ε := by dsimp [ε]; linarith [hu'_nn t, hv'_nn t]
    have hle1 : (∫⁻ x in Ioo t d, ENNReal.ofReal (u' x)) ≤
        ENNReal.ofReal (u' t + ε) * volume (Ioo t d) := by
      calc (∫⁻ x in Ioo t d, ENNReal.ofReal (u' x))
          ≤ ∫⁻ _ in Ioo t d, ENNReal.ofReal (u' t + ε) :=
            setLIntegral_mono' measurableSet_Ioo fun x hx ↦
              ENNReal.ofReal_le_ofReal (hsub x hx).1.le
        _ = ENNReal.ofReal (u' t + ε) * volume (Ioo t d) := setLIntegral_const _ _
    have hle2 : ENNReal.ofReal (v' t - ε) * volume (Ioo t d) ≤
        ∫⁻ x in Ioo t d, ENNReal.ofReal (v' x) := by
      calc ENNReal.ofReal (v' t - ε) * volume (Ioo t d)
          = ∫⁻ _ in Ioo t d, ENNReal.ofReal (v' t - ε) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Ioo t d, ENNReal.ofReal (v' x) :=
            setLIntegral_mono' measurableSet_Ioo fun x hx ↦
              ENNReal.ofReal_le_ofReal (hsub x hx).2.le
    rw [hint' ht.1 htd hdπ] at hle1
    have hle3 := hle2.trans hle1
    rw [Real.volume_Ioo, ← ENNReal.ofReal_mul hv_eps, ← ENNReal.ofReal_mul hu_eps,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hu_eps (sub_nonneg.2 htd.le))] at hle3
    have hle4 : (v' t - ε) * (d - t) ≤ (u' t + ε) * (d - t) := hle3
    have hle5 : v' t - ε ≤ u' t + ε := (mul_le_mul_iff_left₀ (sub_pos.2 htd)).1 hle4
    dsimp [ε] at hle5; linarith
  have hIoo : ∀ t ∈ Ioo 0 π, u t = v t := fun t ht ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h_nlt u v hu hv hu_nn hv_nn hint_eq t ht hlt
    · exact h_nlt v u hv hu hv_nn hu_nn (fun hc hcd hd ↦ (hint_eq hc hcd hd).symm) t ht hlt
  intro t ht
  have hmem_cl : t ∈ closure (Ioo 0 π) := by
    rw [closure_Ioo Real.pi_pos.ne]; exact ht
  have hclosed : IsClosed {x | u x = v x} := isClosed_eq hu hv
  exact hclosed.closure_subset_iff.2 hIoo hmem_cl

private lemma ae_eq_Ioo_of_no_gap {S : Set ℝ} (hS : MeasurableSet S) {a : ℝ} (ha : 0 < a)
    (hgap : (∫⁻ s in Ioo 0 a, Sᶜ.indicator (1 : ℝ → ℝ≥0∞) s *
      ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ S.indicator 1 u) u) = 0) :
    let c := (volume (S ∩ Ioo 0 a)).toReal
    0 ≤ c ∧ c ≤ a ∧ S ∩ Ioo 0 a =ᵐ[volume] Ioo 0 c := by
  intro c
  have hfinS : volume (S ∩ Ioo 0 a) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
  have hc_le : c ≤ a := by
    have h1 := ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (inter_subset_right : S ∩ Ioo 0 a ⊆ Ioo 0 a))
    rwa [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.le] at h1
  refine ⟨hc_nn, hc_le, ?_⟩
  rcases eq_or_lt_of_le hc_nn with hc0 | hc0
  · have hv0 : volume (S ∩ Ioo 0 a) = 0 := by
      have hc0' : (volume (S ∩ Ioo 0 a)).toReal = 0 := hc0.symm
      rw [← ENNReal.ofReal_toReal hfinS, hc0', ENNReal.ofReal_zero]
    rw [← hc0, Ioo_self, ae_eq_set]
    exact ⟨by simpa using hv0, by simp⟩
  · rcases eq_or_lt_of_le hc_le with hca | hca
    · rw [hca]
      refine ae_eq_of_ae_subset_of_volume_eq (hS.inter measurableSet_Ioo) measurableSet_Ioo
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (.of_forall fun _ h ↦ h.2) ?_
      rw [← ENNReal.ofReal_toReal hfinS, Real.volume_Ioo, sub_zero]
      exact congrArg ENNReal.ofReal hca
    · have hprod0 : volume (Sᶜ ∩ Ioo 0 c) * volume (S ∩ Ioo c a) = 0 := by
        have hle : volume (Sᶜ ∩ Ioo 0 c) * volume (S ∩ Ioo c a) ≤
            ∫⁻ s in Ioo 0 a, Sᶜ.indicator (1 : ℝ → ℝ≥0∞) s *
              ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ S.indicator 1 u) u := by
          have hL : volume (Sᶜ ∩ Ioo 0 c) * volume (S ∩ Ioo c a) =
              ∫⁻ s in Ioo 0 c, Sᶜ.indicator (1 : ℝ → ℝ≥0∞) s * volume (S ∩ Ioo c a) := by
            rw [lintegral_mul_const (f := Sᶜ.indicator (1 : ℝ → ℝ≥0∞)) _
                (measurable_const.indicator hS.compl),
              lintegral_indicator_one hS.compl, Measure.restrict_apply' measurableSet_Ioo]
          rw [hL]
          refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
            (lintegral_mono_set (Ioo_subset_Ioo_right hca.le))
          refine mul_le_mul' le_rfl ?_
          rw [← Measure.restrict_apply' measurableSet_Ioo, ← lintegral_indicator_one hS]
          have hsub : Ioo c a ⊆ Ioo s a := Ioo_subset_Ioo_left hs.2.le
          have hsub0 : Ioo c a ⊆ Ioo 0 a := Ioo_subset_Ioo_left hc0.le
          calc (∫⁻ u in Ioo c a, S.indicator (1 : ℝ → ℝ≥0∞) u)
              = ∫⁻ u in Ioo c a, (Ioo s a).indicator (fun _ ↦ S.indicator (1 : ℝ → ℝ≥0∞) u) u :=
                setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
                  rw [Set.indicator_of_mem (hsub hu)]
            _ ≤ ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ S.indicator (1 : ℝ → ℝ≥0∞) u) u :=
                lintegral_mono_set hsub0
        exact le_antisymm (hle.trans hgap.le) bot_le
      have hc_vol : volume (Ioo 0 c) = volume (S ∩ Ioo 0 a) := by
        rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_toReal hfinS]
      rcases mul_eq_zero.1 hprod0 with hleft | hright
      · refine (ae_eq_of_ae_subset_of_volume_eq measurableSet_Ioo (hS.inter measurableSet_Ioo)
          hfinS ?_ hc_vol).symm
        rw [ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hleft
        simp only [mem_ofPred_eq, not_imp, mem_inter_iff] at hx
        exact ⟨fun hxS ↦ hx.2 ⟨hxS, hx.1.1, hx.1.2.trans hca⟩, hx.1⟩
      · refine ae_eq_of_ae_subset_of_volume_eq (hS.inter measurableSet_Ioo) measurableSet_Ioo
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) ?_ hc_vol.symm
        rw [ae_iff]
        refine measure_mono_null (s := {x | ¬(x ∈ S ∩ Ioo 0 a → x ∈ Ioo 0 c)})
          (t := (S ∩ Ioo c a) ∪ {c}) (fun x hx ↦ ?_)
          (measure_union_null hright (measure_singleton c))
        simp only [mem_ofPred_eq, not_imp, mem_inter_iff, mem_Ioo] at hx
        rcases lt_trichotomy x c with hlt | rfl | hgt
        · exact False.elim (hx.2 ⟨hx.1.2.1, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl ⟨hx.1.1, hgt, hx.1.2.2⟩

private lemma circleRieszSet_eq_case_eq_le_pi {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {a : ℝ} (ha0 : 0 < a) (haπ : a ≤ π)
    (hA_vol : volume (A ∩ Ioo (-π) π) = ENNReal.ofReal a)
    (hB_vol : volume (B ∩ Ioo (-π) π) = ENNReal.ofReal a)
    (heq : ∀ r ∈ Ioo 0 π,
      circleRieszSet r A B = circleRieszSet r (Ioo (-a / 2) (a / 2)) (Ioo (-a / 2) (a / 2))) :
    ∃ z : ℝ, A ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (a / 2) ∩ Ioo (-π) π ∧
      B ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (a / 2) ∩ Ioo (-π) π := by
  let I := Ioo (-a / 2) (a / 2)
  have hI_m : MeasurableSet I := measurableSet_Ioo
  have hG_I : ∀ t ∈ Ioo (-π) π, circleOverlap I I t = ENNReal.ofReal (a - |t|) :=
    fun t ht ↦ circleOverlap_Ioo_self ha0.le haπ ht
  have hG_AB_int : ∀ r ∈ Ioo 0 π, (∫⁻ t in Ioo (-r) r, circleOverlap A B t) =
      ∫⁻ t in Ioo (-r) r, ENNReal.ofReal (a - |t|) := fun r hr ↦ by
    rw [← circleRieszSet_eq_lintegral_circleOverlap hA hB hr.2.le, heq r hr,
      circleRieszSet_eq_lintegral_circleOverlap hI_m hI_m hr.2.le]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      hG_I t ⟨by linarith [ht.1, hr.2], by linarith [ht.2, hr.2]⟩
  -- Step 1: G_{A,B}(0) = a, hence A ∩ (-π, π) =ᵐ B ∩ (-π, π).
  have hAB_zero : (circleOverlap A B 0).toReal = a := by
    by_contra hne
    let ε := |a - (circleOverlap A B 0).toReal| / 3
    have hε : 0 < ε := by
      dsimp [ε]; exact div_pos (abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))) three_pos
    have hcont0 := (continuous_circleOverlap hB A).continuousAt (x := 0)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont0 ε hε
    let r := min (min (δ / 2) (a / 2)) (min (π / 2) ε)
    have hr0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by positivity) hε)
    have hrπ : r < π :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [Real.pi_pos]))
    have hr_a : r < a := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hr_δ : r < δ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hr_ε : r ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
    have hL_eval := hG_AB_int r ⟨hr0, hrπ⟩
    have hRHS_val : (∫⁻ t in Ioo (-r) r, ENNReal.ofReal (a - |t|)) =
        ENNReal.ofReal (2 * r * a - r * r) := by
      have hpos : ∀ t ∈ Ioo (-r) r, 0 ≤ a - |t| := fun t ht ↦ by
        have := abs_lt.2 ht; linarith
      have hneg_I : (∫⁻ t in Ioo (-r) 0, ENNReal.ofReal (a - |t|)) =
          ∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - t) := by
        have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioo (-r) 0 = Ioo 0 r := by
          ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
            exact ⟨by linarith, by linarith⟩
        rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding
            (fun t ↦ ENNReal.ofReal (a - |t|)) (Ioo (-r) 0), hpre]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [abs_of_pos ht.1]
      have hsplit : Ioo (-r) r =ᵐ[volume] Ioo (-r) 0 ∪ Ioo 0 r :=
        Ioo_ae_eq_union_Ioo (neg_lt_zero.2 hr0) hr0
      have hhalf : (∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - t)) =
          ENNReal.ofReal (r * a - r * r / 2) := by
        have hadd : (∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - t)) +
            (∫⁻ t in Ioo 0 r, ENNReal.ofReal t) = ENNReal.ofReal (r * a) := by
          have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (a - t) :=
            ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)
          rw [← lintegral_add_left hm]
          calc (∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - t) + ENNReal.ofReal t)
              = ∫⁻ _ in Ioo 0 r, ENNReal.ofReal a := setLIntegral_congr_fun measurableSet_Ioo
                fun t ht ↦ by rw [← ENNReal.ofReal_add (by linarith [ht.2]) ht.1.le, sub_add_cancel]
            _ = ENNReal.ofReal a * volume (Ioo 0 r) := setLIntegral_const _ _
            _ = ENNReal.ofReal (r * a) := by
                rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul ha0.le, mul_comm]
        have htri : (∫⁻ t in Ioo 0 r, ENNReal.ofReal t) = ENNReal.ofReal (r * r / 2) := by
          have hsym : (∫⁻ t in Ioo 0 r, ENNReal.ofReal t) =
              ∫⁻ t in Ioo 0 r, ENNReal.ofReal (r - t) := by
            have hpre : (fun t : ℝ ↦ r - t) ⁻¹' Ioo 0 r = Ioo 0 r := by
              ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
                exact ⟨by linarith, by linarith⟩
            rw [← (Measure.measurePreserving_sub_left
                (volume : Measure ℝ) r).setLIntegral_comp_preimage_emb
              (MeasurableEquiv.subLeft r).measurableEmbedding
              (fun t ↦ ENNReal.ofReal t) (Ioo 0 r), hpre]
          have h2 : (∫⁻ t in Ioo 0 r, ENNReal.ofReal t) + (∫⁻ t in Ioo 0 r, ENNReal.ofReal t) =
              ENNReal.ofReal (r * r) := by
            have hr2 : ENNReal.ofReal (r * r) = ∫⁻ _ in Ioo 0 r, ENNReal.ofReal r := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hr0.le]
            rw [hr2]
            conv_lhs => arg 2; rw [hsym]
            rw [← lintegral_add_left ENNReal.measurable_ofReal]
            exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
              rw [← ENNReal.ofReal_add ht.1.le (by linarith [ht.2]), add_sub_cancel]
          have hfin : (∫⁻ t in Ioo 0 r, ENNReal.ofReal t) ≠ ∞ := by
            refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ h2.le)
            exact le_self_add
          have h2R := congrArg ENNReal.toReal h2
          rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_ofReal (mul_nonneg hr0.le hr0.le)] at h2R
          rw [← ENNReal.ofReal_toReal hfin]; congr 1; linarith
        rw [htri] at hadd
        have hfin : (∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - t)) ≠ ∞ := by
          refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hadd.le)
          exact le_self_add
        have haddR := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at haddR
        rw [← ENNReal.ofReal_toReal hfin]; congr 1; linarith
      have hpos_I : (∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - |t|)) =
          ∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - t) :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1]
      rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo
          (Set.disjoint_left.2 fun x h1 h2 ↦ (h1.2.trans h2.1).false), hneg_I,
        hpos_I, hhalf, ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
      congr 1; ring
    have hL_bound : ∀ t ∈ Ioo (-r) r,
        (circleOverlap A B 0).toReal - ε ≤ (circleOverlap A B t).toReal ∧
        (circleOverlap A B t).toReal ≤ (circleOverlap A B 0).toReal + ε := fun t ht ↦ by
      have hd : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero]; exact (abs_lt.2 ht).trans hr_δ
      have hb := hball hd
      rw [Real.dist_eq, abs_lt] at hb
      exact ⟨by linarith, by linarith⟩
    have hL_lo : ENNReal.ofReal (2 * r * ((circleOverlap A B 0).toReal - ε)) ≤
        ∫⁻ t in Ioo (-r) r, circleOverlap A B t := by
      calc ENNReal.ofReal (2 * r * ((circleOverlap A B 0).toReal - ε))
          = ENNReal.ofReal ((circleOverlap A B 0).toReal - ε) * volume (Ioo (-r) r) := by
            rw [Real.volume_Ioo, show r - -r = 2 * r by ring]
            rcases le_total 0 ((circleOverlap A B 0).toReal - ε) with hnn | hneg
            · rw [← ENNReal.ofReal_mul hnn, mul_comm]
            · rw [ENNReal.ofReal_of_nonpos hneg, zero_mul,
                ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg)]
        _ = ∫⁻ _ in Ioo (-r) r, ENNReal.ofReal ((circleOverlap A B 0).toReal - ε) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in Ioo (-r) r, circleOverlap A B t :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
              rw [← ENNReal.ofReal_toReal (circleOverlap_ne_top A B t)]
              exact ENNReal.ofReal_le_ofReal (hL_bound t ht).1
    have hL_hi : (∫⁻ t in Ioo (-r) r, circleOverlap A B t) ≤
        ENNReal.ofReal (2 * r * ((circleOverlap A B 0).toReal + ε)) := by
      calc (∫⁻ t in Ioo (-r) r, circleOverlap A B t)
          ≤ ∫⁻ _ in Ioo (-r) r, ENNReal.ofReal ((circleOverlap A B 0).toReal + ε) :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
              rw [← ENNReal.ofReal_toReal (circleOverlap_ne_top A B t)]
              exact ENNReal.ofReal_le_ofReal (hL_bound t ht).2
        _ = ENNReal.ofReal ((circleOverlap A B 0).toReal + ε) * volume (Ioo (-r) r) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal (2 * r * ((circleOverlap A B 0).toReal + ε)) := by
            rw [Real.volume_Ioo, show r - -r = 2 * r by ring,
              ← ENNReal.ofReal_mul (by linarith [ENNReal.toReal_nonneg (a := circleOverlap A B 0)]),
              mul_comm]
    rw [hL_eval, hRHS_val] at hL_lo hL_hi
    have hloR := (ENNReal.ofReal_le_ofReal_iff (by nlinarith : 0 ≤ 2 * r * a - r * r)).1 hL_lo
    have hhiR := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by linarith)
        (by linarith [ENNReal.toReal_nonneg (a := circleOverlap A B 0)]))).1 hL_hi
    have h1 : (circleOverlap A B 0).toReal - ε ≤ a - r / 2 := by nlinarith
    have h2 : a - r / 2 ≤ (circleOverlap A B 0).toReal + ε := by nlinarith
    have habs : |a - (circleOverlap A B 0).toReal| ≤ ε + r / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    dsimp [ε] at habs hr_ε
    linarith
  have hAB_ae : A ∩ Ioo (-π) π =ᵐ[volume] B ∩ Ioo (-π) π := by
    have hAB_vol : volume ((A ∩ Ioo (-π) π) ∩ (B ∩ Ioo (-π) π)) = ENNReal.ofReal a := by
      have heq0 : circleOverlap A B 0 = volume ((A ∩ Ioo (-π) π) ∩ (B ∩ Ioo (-π) π)) := by
        dsimp only [circleOverlap]
        rw [show (A ∩ Ioo (-π) π) ∩ (B ∩ Ioo (-π) π) = (A ∩ B) ∩ Ioo (-π) π by ext x; simp; tauto,
          ← Measure.restrict_apply' measurableSet_Ioo, ← lintegral_indicator_one (hA.inter hB)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have h1 : x ∈ periodicLift A ↔ x ∈ A := mem_periodicLift_iff_of_mem_Ioo hx
        have h2 : x - 0 ∈ periodicLift B ↔ x ∈ B := by
          rw [sub_zero]; exact mem_periodicLift_iff_of_mem_Ioo hx
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
        · rw [sub_zero, Set.indicator_of_mem (h1.2 hxA),
            Set.indicator_of_mem ((sub_zero x ▸ h2).2 hxB),
            Set.indicator_of_mem (show x ∈ A ∩ B from ⟨hxA, hxB⟩), Pi.one_apply, one_mul]
        · rw [Set.indicator_of_notMem (mt h2.1 hxB),
            Set.indicator_of_notMem (show x ∉ A ∩ B from fun h ↦ hxB h.2), mul_zero]
        · rw [Set.indicator_of_notMem (mt h1.1 hxA),
            Set.indicator_of_notMem (show x ∉ A ∩ B from fun h ↦ hxA h.1), zero_mul]
        · rw [Set.indicator_of_notMem (mt h1.1 hxA),
            Set.indicator_of_notMem (show x ∉ A ∩ B from fun h ↦ hxA h.1), zero_mul]
      rw [← heq0, ← ENNReal.ofReal_toReal (circleOverlap_ne_top A B 0), hAB_zero]
    have hA_eq_int : (A ∩ Ioo (-π) π) ∩ (B ∩ Ioo (-π) π) =ᵐ[volume] A ∩ Ioo (-π) π :=
      ae_eq_of_ae_subset_of_volume_eq
        ((hA.inter measurableSet_Ioo).inter (hB.inter measurableSet_Ioo))
        (hA.inter measurableSet_Ioo) (by rw [hA_vol]; exact ENNReal.ofReal_ne_top)
        (.of_forall fun _ h ↦ h.1) (by rw [hAB_vol, hA_vol])
    have hB_eq_int : (A ∩ Ioo (-π) π) ∩ (B ∩ Ioo (-π) π) =ᵐ[volume] B ∩ Ioo (-π) π :=
      ae_eq_of_ae_subset_of_volume_eq
        ((hA.inter measurableSet_Ioo).inter (hB.inter measurableSet_Ioo))
        (hB.inter measurableSet_Ioo) (by rw [hB_vol]; exact ENNReal.ofReal_ne_top)
        (.of_forall fun _ h ↦ h.2) (by rw [hAB_vol, hB_vol])
    exact hA_eq_int.symm.trans hB_eq_int
  -- Step 2: circleOverlap A A t = ENNReal.ofReal (a - t) for all t ∈ [0, a].
  have hperAB_ae : (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume]
      (periodicLift B).indicator 1 := by
    refine ae_eq_of_periodic_ae_eq_Ioo (periodicLift_periodic_indicator A)
      (periodicLift_periodic_indicator B) ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [eventuallyEqSet_iff.mp hAB_ae] with x hx hxI
    by_cases h1 : x ∈ A
    · have h2 : x ∈ B := (hx.1 ⟨h1, hxI⟩).1
      simp [Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hxI).2 h1),
        Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hxI).2 h2)]
    · have h2 : x ∉ B := fun h ↦ h1 (hx.2 ⟨h, hxI⟩).1
      simp [Set.indicator_of_notMem (mt (mem_periodicLift_iff_of_mem_Ioo hxI).1 h1),
        Set.indicator_of_notMem (mt (mem_periodicLift_iff_of_mem_Ioo hxI).1 h2)]
  have hG_AA_eq_AB : ∀ t, circleOverlap A A t = circleOverlap A B t := fun t ↦ by
    dsimp only [circleOverlap]
    refine lintegral_congr_ae ?_
    have hshift :=
      (measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae_eq_comp hperAB_ae
    filter_upwards [ae_restrict_of_ae hshift] with x hx
    have hx' : (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) (x - t) =
        (periodicLift B).indicator 1 (x - t) := by simpa [sub_eq_add_neg] using hx
    rw [hx']
  have hG_AA_half : ∀ r ∈ Ioo 0 π, (∫⁻ t in Ioo 0 r, ENNReal.ofReal (circleOverlap A A t).toReal) =
      ∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0) := fun r hr ↦ by
    have h2eq : (∫⁻ t in Ioo 0 r, circleOverlap A A t) + (∫⁻ t in Ioo 0 r, circleOverlap A A t) =
        (∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0)) +
          (∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0)) := by
      have hsplit : Ioo (-r) r =ᵐ[volume] Ioo (-r) 0 ∪ Ioo 0 r :=
        Ioo_ae_eq_union_Ioo (neg_lt_zero.2 hr.1) hr.1
      have hneg_pre : (fun t : ℝ ↦ -t) ⁻¹' Ioo (-r) 0 = Ioo 0 r := by
        ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      have hL : (∫⁻ t in Ioo (-r) r, circleOverlap A A t) =
          (∫⁻ t in Ioo 0 r, circleOverlap A A t) + (∫⁻ t in Ioo 0 r, circleOverlap A A t) := by
        rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo
          (Set.disjoint_left.2 fun x h1 h2 ↦ (h1.2.trans h2.1).false)]
        congr 1
        rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding (circleOverlap A A) (Ioo (-r) 0), hneg_pre]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ circleOverlap_self_neg A t
      have hR : (∫⁻ t in Ioo (-r) r, ENNReal.ofReal (a - |t|)) =
          (∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0)) +
            (∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0)) := by
        rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo
          (Set.disjoint_left.2 fun x h1 h2 ↦ (h1.2.trans h2.1).false)]
        have hpos_eq : (∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - |t|)) =
            ∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            rw [abs_of_pos ht.1]
            rcases le_total 0 (a - t) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
        have hneg_eq : (∫⁻ t in Ioo (-r) 0, ENNReal.ofReal (a - |t|)) =
            ∫⁻ t in Ioo 0 r, ENNReal.ofReal (a - |t|) := by
          rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t ↦ ENNReal.ofReal (a - |t|))
            (Ioo (-r) 0), hneg_pre]
          exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp
        rw [hneg_eq, hpos_eq]
      rw [← hL, ← hR]
      simpa only [hG_AA_eq_AB] using hG_AB_int r hr
    have hfinL : (∫⁻ t in Ioo 0 r, circleOverlap A A t) ≠ ∞ := by
      have hle : (∫⁻ t in Ioo 0 r, circleOverlap A A t) ≤
          volume (Ioo (-π) π) * volume (Ioo 0 r) := by
        refine (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_).trans
          (by rw [setLIntegral_const])
        refine (setLIntegral_mono' measurableSet_Ioo fun x _ ↦ ?_).trans
          (by rw [setLIntegral_const, one_mul])
        by_cases h1 : x ∈ periodicLift A <;> by_cases h2 : x - t ∈ periodicLift A <;>
          simp [h1, h2]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hle
    have hfinR : (∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0)) ≠ ∞ := by
      have hle : (∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0)) ≤
          ENNReal.ofReal a * volume (Ioo 0 r) := by
        calc (∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0))
            ≤ ∫⁻ _ in Ioo 0 r, ENNReal.ofReal a := setLIntegral_mono' measurableSet_Ioo fun t ht ↦
              ENNReal.ofReal_le_ofReal (max_le (by linarith [ht.1]) ha0.le)
          _ = ENNReal.ofReal a * volume (Ioo 0 r) := setLIntegral_const _ _
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hle
    have h2R := congrArg ENNReal.toReal h2eq
    rw [ENNReal.toReal_add hfinL hfinL, ENNReal.toReal_add hfinR hfinR] at h2R
    have hL_eq_R : (∫⁻ t in Ioo 0 r, circleOverlap A A t) =
        ∫⁻ t in Ioo 0 r, ENNReal.ofReal (max (a - t) 0) :=
      (ENNReal.toReal_eq_toReal_iff' hfinL hfinR).1 (by linarith)
    rw [← hL_eq_R]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦
      ENNReal.ofReal_toReal (circleOverlap_ne_top A A t)
  have hG_AA_val : ∀ t ∈ Icc 0 π, (circleOverlap A A t).toReal = max (a - t) 0 :=
    continuous_eq_of_lintegral_Ioo_eq (continuous_circleOverlap hA A)
      ((continuous_const.sub continuous_id).max continuous_const)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_max_right _ _) hG_AA_half
  -- Step 3: For s, t ≥ 0 with s + t ≤ a, the (1, 0, 1) pattern has measure 0.
  let E := periodicLift A
  have hEm : MeasurableSet E := measurableSet_periodicLift hA
  have hE_vol : volume (E ∩ Ioo (-π) π) = ENNReal.ofReal a := by
    rw [periodicLift_inter_Ioo, hA_vol]
  have hG_add : ∀ u ∈ Icc 0 a,
      (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * E.indicator 1 (x + u)) =
        ENNReal.ofReal (a - u) := fun u hu ↦ by
    have h1 : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * E.indicator 1 (x + u)) =
        circleOverlap A A u := by
      rw [← circleOverlap_self_neg A u]
      exact setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
        dsimp [E]; simp [sub_neg_eq_add]
    rw [h1, ← ENNReal.ofReal_toReal (circleOverlap_ne_top A A u),
      hG_AA_val u ⟨hu.1, hu.2.trans haπ⟩, max_eq_left (sub_nonneg.2 hu.2)]
  have hstep_diff : ∀ u ∈ Icc 0 a,
      (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + u)) =
        ENNReal.ofReal u := fun u hu ↦ by
    have hsum : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * E.indicator 1 (x + u)) +
        (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + u)) =
        ENNReal.ofReal a := by
      have hm1 : Measurable fun x ↦ E.indicator (1 : ℝ → ℝ≥0∞) x * E.indicator 1 (x + u) :=
        (measurable_const.indicator hEm).mul
          ((measurable_const.indicator hEm).comp (measurable_add_const u))
      rw [← lintegral_add_left hm1]
      calc (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * E.indicator 1 (x + u) +
            E.indicator 1 x * Eᶜ.indicator 1 (x + u))
          = ∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x :=
            setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
              by_cases h1 : x ∈ E <;> by_cases h2 : x + u ∈ E <;> simp [h1, h2]
        _ = ENNReal.ofReal a := by
            rw [lintegral_indicator_one hEm, Measure.restrict_apply' measurableSet_Ioo, hE_vol]
    rw [hG_add u hu] at hsum
    have hfin : (∫⁻ x in Ioo (-π) π,
        E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + u)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_add_self hsum.le)
    have hsumR := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,
      ENNReal.toReal_ofReal (sub_nonneg.2 hu.2), ENNReal.toReal_ofReal ha0.le] at hsumR
    rw [← ENNReal.ofReal_toReal hfin]; congr 1; linarith
  have hno101 : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ a →
      (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + s) *
        E.indicator 1 (x + (s + t))) = 0 := fun s t hs ht hst ↦ by
    have hm_ec : Measurable fun x ↦ Eᶜ.indicator (1 : ℝ → ℝ≥0∞) x :=
      measurable_const.indicator hEm.compl
    have hm_e : Measurable fun x ↦ E.indicator (1 : ℝ → ℝ≥0∞) x := measurable_const.indicator hEm
    have hpt : ∀ x : ℝ, E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + (s + t)) +
        E.indicator 1 x * Eᶜ.indicator 1 (x + s) * E.indicator 1 (x + (s + t)) ≤
        E.indicator 1 x * Eᶜ.indicator 1 (x + s) +
          E.indicator 1 (x + s) * Eᶜ.indicator 1 (x + (s + t)) := fun x ↦ by
      by_cases h1 : x ∈ E <;> by_cases h2 : x + s ∈ E <;> by_cases h3 : x + (s + t) ∈ E <;>
        simp [h1, h2, h3]
    have hint_le : (∫⁻ x in Ioo (-π) π,
        E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + (s + t)) +
          E.indicator 1 x * Eᶜ.indicator 1 (x + s) * E.indicator 1 (x + (s + t))) ≤
        ∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + s) +
          E.indicator 1 (x + s) * Eᶜ.indicator 1 (x + (s + t)) :=
      setLIntegral_mono' measurableSet_Ioo fun x _ ↦ hpt x
    rw [lintegral_add_left
        (f := fun x ↦ E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + (s + t)))
        (hm_e.mul (hm_ec.comp (measurable_add_const (s + t)))),
      lintegral_add_left (f := fun x ↦ E.indicator (1 : ℝ → ℝ≥0∞) x * Eᶜ.indicator 1 (x + s))
        (hm_e.mul (hm_ec.comp (measurable_add_const s)))] at hint_le
    have hshift_t : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) (x + s) *
        Eᶜ.indicator 1 (x + (s + t))) = ENNReal.ofReal t := by
      have hper : Function.Periodic (fun y ↦ E.indicator (1 : ℝ → ℝ≥0∞) y *
          Eᶜ.indicator 1 (y + t)) (2 * π) := fun y ↦ by
        have h1 : y + 2 * π ∈ E ↔ y ∈ E := periodicLift_add_two_pi A y
        have h2 : y + 2 * π + t ∈ E ↔ y + t ∈ E := by
          rw [show y + 2 * π + t = y + t + 2 * π by ring]; exact periodicLift_add_two_pi A (y + t)
        by_cases hy1 : y ∈ E <;> by_cases hy2 : y + t ∈ E <;> simp [Set.indicator, h1, h2, hy1, hy2]
      have hsub := lintegral_Ioo_add_of_periodic hper s
      rw [show (fun x ↦ E.indicator (1 : ℝ → ℝ≥0∞) (x + s) * Eᶜ.indicator 1 (x + (s + t))) =
          fun x ↦ E.indicator 1 (x + s) * Eᶜ.indicator 1 (x + s + t) from funext fun x ↦ by ring_nf,
        hsub]
      exact hstep_diff t ⟨ht, by linarith⟩
    rw [hstep_diff (s + t) ⟨by linarith, hst⟩, hstep_diff s ⟨hs, by linarith⟩, hshift_t,
      ← ENNReal.ofReal_add hs ht] at hint_le
    by_contra hne
    exact (ENNReal.lt_add_right ENNReal.ofReal_ne_top hne).not_ge hint_le
  -- Step 4: Tonelli gives a.e. x ∈ E ∩ (-π, π) has no right/left gaps and total mass a.
  let gapR : ℝ → ℝ≥0∞ := fun x ↦
    ∫⁻ s in Ioo 0 a, Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x + s) *
      ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ E.indicator 1 (x + u)) u
  let gapL : ℝ → ℝ≥0∞ := fun x ↦
    ∫⁻ s in Ioo 0 a, Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x - s) *
      ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ E.indicator 1 (x - u)) u
  let Rlen : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ u in Ioo 0 a, E.indicator (1 : ℝ → ℝ≥0∞) (x + u)
  let Llen : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ u in Ioo 0 a, E.indicator (1 : ℝ → ℝ≥0∞) (x - u)
  have hm_ind_3 : ∀ (f : ℝ → ℝ → ℝ), Measurable (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.2) →
      Measurable fun p : ℝ × ℝ × ℝ ↦
        (Ioo p.2.1 a).indicator (fun _ ↦ E.indicator (1 : ℝ → ℝ≥0∞) (f p.1 p.2.2)) p.2.2 := by
    intro f hf
    have heq_ind : (fun p : ℝ × ℝ × ℝ ↦
        (Ioo p.2.1 a).indicator (fun _ ↦ E.indicator (1 : ℝ → ℝ≥0∞) (f p.1 p.2.2)) p.2.2) =
        {p : ℝ × ℝ × ℝ | p.2.1 < p.2.2 ∧ p.2.2 < a}.indicator
          (fun p ↦ E.indicator (1 : ℝ → ℝ≥0∞) (f p.1 p.2.2)) := by
      funext p; by_cases hp : p.2.1 < p.2.2 ∧ p.2.2 < a <;>
        simp [Set.indicator, mem_Ioo, mem_ofPred_eq, hp]
    rw [heq_ind]
    exact ((measurable_const.indicator hEm).comp hf).indicator
      ((measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const))
  have hm_ind_2 : ∀ (x : ℝ) (f : ℝ → ℝ), Measurable f →
      Measurable fun p : ℝ × ℝ ↦
        (Ioo p.1 a).indicator (fun _ ↦ E.indicator (1 : ℝ → ℝ≥0∞) (f p.2)) p.2 := by
    intro _ f hf
    have heq_ind : (fun p : ℝ × ℝ ↦
        (Ioo p.1 a).indicator (fun _ ↦ E.indicator (1 : ℝ → ℝ≥0∞) (f p.2)) p.2) =
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < a}.indicator
          (fun p ↦ E.indicator (1 : ℝ → ℝ≥0∞) (f p.2)) := by
      funext p; by_cases hp : p.1 < p.2 ∧ p.2 < a <;>
        simp [Set.indicator, mem_Ioo, mem_ofPred_eq, hp]
    rw [heq_ind]
    exact ((measurable_const.indicator hEm).comp (hf.comp measurable_snd)).indicator
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hgapR_m : Measurable gapR := by
    have h1 : Measurable fun p : ℝ × ℝ × ℝ ↦
        Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2.1) *
          (Ioo p.2.1 a).indicator (fun _ ↦ E.indicator 1 (p.1 + p.2.2)) p.2.2 :=
      ((measurable_const.indicator hEm.compl).comp
          (measurable_fst.add (measurable_fst.comp measurable_snd))).mul
        (hm_ind_3 (fun x u ↦ x + u) (measurable_fst.add (measurable_snd.comp measurable_snd)))
    have h2 : Measurable fun x : ℝ ↦ ∫⁻ su : ℝ × ℝ,
        Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x + su.1) *
          (Ioo su.1 a).indicator (fun _ ↦ E.indicator 1 (x + su.2)) su.2
        ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) :=
      Measurable.lintegral_prod_right' h1
    have hgapR_eq : gapR = fun x : ℝ ↦ ∫⁻ su : ℝ × ℝ,
        Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x + su.1) *
          (Ioo su.1 a).indicator (fun _ ↦ E.indicator 1 (x + su.2)) su.2
        ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := funext fun x ↦ by
      rw [lintegral_prod (fun su : ℝ × ℝ ↦ Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x + su.1) *
          (Ioo su.1 a).indicator (fun _ ↦ E.indicator 1 (x + su.2)) su.2)
        (h1.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      exact (lintegral_const_mul (μ := volume.restrict (Ioo 0 a))
        (Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x + s)) (((measurable_const.indicator hEm).comp
          (measurable_const.add measurable_id)).indicator measurableSet_Ioo)).symm
    rw [hgapR_eq]; exact h2
  have hgapL_m : Measurable gapL := by
    have h1 : Measurable fun p : ℝ × ℝ × ℝ ↦
        Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (p.1 - p.2.1) *
          (Ioo p.2.1 a).indicator (fun _ ↦ E.indicator 1 (p.1 - p.2.2)) p.2.2 :=
      ((measurable_const.indicator hEm.compl).comp
          (measurable_fst.sub (measurable_fst.comp measurable_snd))).mul
        (hm_ind_3 (fun x u ↦ x - u) (measurable_fst.sub (measurable_snd.comp measurable_snd)))
    have h2 : Measurable fun x : ℝ ↦ ∫⁻ su : ℝ × ℝ,
        Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x - su.1) *
          (Ioo su.1 a).indicator (fun _ ↦ E.indicator 1 (x - su.2)) su.2
        ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) :=
      Measurable.lintegral_prod_right' h1
    have hgapL_eq : gapL = fun x : ℝ ↦ ∫⁻ su : ℝ × ℝ,
        Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x - su.1) *
          (Ioo su.1 a).indicator (fun _ ↦ E.indicator 1 (x - su.2)) su.2
        ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := funext fun x ↦ by
      rw [lintegral_prod (fun su : ℝ × ℝ ↦ Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x - su.1) *
          (Ioo su.1 a).indicator (fun _ ↦ E.indicator 1 (x - su.2)) su.2)
        (h1.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      exact (lintegral_const_mul (μ := volume.restrict (Ioo 0 a))
        (Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x - s)) (((measurable_const.indicator hEm).comp
          (measurable_const.sub measurable_id)).indicator measurableSet_Ioo)).symm
    rw [hgapL_eq]; exact h2
  have hgapR_zero : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * gapR x) = 0 := by
    let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
      E.indicator 1 p.1 * Eᶜ.indicator 1 (p.1 + p.2.1) *
        (Ioo p.2.1 a).indicator (fun _ ↦ E.indicator 1 (p.1 + p.2.2)) p.2.2
    have hFm : Measurable F :=
      (((measurable_const.indicator hEm).comp measurable_fst).mul
        ((measurable_const.indicator hEm.compl).comp
          (measurable_fst.add (measurable_fst.comp measurable_snd)))).mul
        (hm_ind_3 (fun x u ↦ x + u) (measurable_fst.add (measurable_snd.comp measurable_snd)))
    have h_eq : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * gapR x) =
        ∫⁻ x in Ioo (-π) π, ∫⁻ su : ℝ × ℝ, F (x, su)
          ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [lintegral_prod (fun su : ℝ × ℝ ↦ F (x, su))
        (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      have hms : Measurable fun s ↦ Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x + s) *
          ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ E.indicator 1 (x + u)) u :=
        ((measurable_const.indicator hEm.compl).comp (measurable_const.add measurable_id)).mul
          (Measurable.lintegral_prod_right'
            (hm_ind_2 x (fun u ↦ x + u) (measurable_const.add measurable_id)))
      dsimp only [gapR]; rw [← lintegral_const_mul _ hms]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hmu : Measurable fun u ↦
          (Ioo s a).indicator (fun _ ↦ E.indicator (1 : ℝ → ℝ≥0∞) (x + u)) u :=
        ((measurable_const.indicator hEm).comp (measurable_const.add measurable_id)).indicator
          measurableSet_Ioo
      rw [← mul_assoc, ← lintegral_const_mul (μ := volume.restrict (Ioo 0 a)) _ hmu]
    rw [h_eq, lintegral_lintegral_swap hFm.aemeasurable,
      lintegral_prod (fun su : ℝ × ℝ ↦ ∫⁻ x in Ioo (-π) π, F (x, su))
        (Measurable.lintegral_prod_right' (hFm.comp measurable_swap)).aemeasurable]
    refine (setLIntegral_eq_zero_iff measurableSet_Ioo (Measurable.lintegral_prod_right'
      (Measurable.lintegral_prod_right' (hFm.comp measurable_swap)))).2 ?_
    refine .of_forall fun s hs ↦ ?_
    have hFm_s : Measurable fun u : ℝ ↦ ∫⁻ x in Ioo (-π) π, (F ∘ Prod.swap) ((s, u), x) :=
      Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ (F ∘ Prod.swap) ((s, p.1), p.2))
        ((hFm.comp measurable_swap).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    refine (setLIntegral_eq_zero_iff measurableSet_Ioo hFm_s).2 (.of_forall fun u hu ↦ ?_)
    by_cases hsu : u ∈ Ioo s a
    · have h1 := hno101 s (u - s) hs.1.le (sub_nonneg.2 hsu.1.le) (by linarith [hu.2])
      simpa [F, Set.indicator_of_mem hsu, add_sub_cancel] using h1
    · simp [F, Set.indicator_of_notMem hsu]
  have hgapL_zero : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * gapL x) = 0 := by
    let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
      E.indicator 1 p.1 * Eᶜ.indicator 1 (p.1 - p.2.1) *
        (Ioo p.2.1 a).indicator (fun _ ↦ E.indicator 1 (p.1 - p.2.2)) p.2.2
    have hFm : Measurable F :=
      (((measurable_const.indicator hEm).comp measurable_fst).mul
        ((measurable_const.indicator hEm.compl).comp
          (measurable_fst.sub (measurable_fst.comp measurable_snd)))).mul
        (hm_ind_3 (fun x u ↦ x - u) (measurable_fst.sub (measurable_snd.comp measurable_snd)))
    have h_eq : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * gapL x) =
        ∫⁻ x in Ioo (-π) π, ∫⁻ su : ℝ × ℝ, F (x, su)
          ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [lintegral_prod (fun su : ℝ × ℝ ↦ F (x, su))
        (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      have hms : Measurable fun s ↦ Eᶜ.indicator (1 : ℝ → ℝ≥0∞) (x - s) *
          ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ E.indicator 1 (x - u)) u :=
        ((measurable_const.indicator hEm.compl).comp (measurable_const.sub measurable_id)).mul
          (Measurable.lintegral_prod_right'
            (hm_ind_2 x (fun u ↦ x - u) (measurable_const.sub measurable_id)))
      dsimp only [gapL]; rw [← lintegral_const_mul _ hms]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hmu : Measurable fun u ↦
          (Ioo s a).indicator (fun _ ↦ E.indicator (1 : ℝ → ℝ≥0∞) (x - u)) u :=
        ((measurable_const.indicator hEm).comp (measurable_const.sub measurable_id)).indicator
          measurableSet_Ioo
      rw [← mul_assoc, ← lintegral_const_mul (μ := volume.restrict (Ioo 0 a)) _ hmu]
    rw [h_eq, lintegral_lintegral_swap hFm.aemeasurable,
      lintegral_prod (fun su : ℝ × ℝ ↦ ∫⁻ x in Ioo (-π) π, F (x, su))
        (Measurable.lintegral_prod_right' (hFm.comp measurable_swap)).aemeasurable]
    refine (setLIntegral_eq_zero_iff measurableSet_Ioo (Measurable.lintegral_prod_right'
      (Measurable.lintegral_prod_right' (hFm.comp measurable_swap)))).2 ?_
    refine .of_forall fun s hs ↦ ?_
    have hFm_s : Measurable fun u : ℝ ↦ ∫⁻ x in Ioo (-π) π, (F ∘ Prod.swap) ((s, u), x) :=
      Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ (F ∘ Prod.swap) ((s, p.1), p.2))
        ((hFm.comp measurable_swap).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    refine (setLIntegral_eq_zero_iff measurableSet_Ioo hFm_s).2 (.of_forall fun u hu ↦ ?_)
    by_cases hsu : u ∈ Ioo s a
    · have hper : Function.Periodic (fun y ↦ E.indicator (1 : ℝ → ℝ≥0∞) y *
          Eᶜ.indicator 1 (y + (u - s)) * E.indicator 1 (y + u)) (2 * π) := fun y ↦ by
        have h1 : y + 2 * π ∈ E ↔ y ∈ E := periodicLift_add_two_pi A y
        have h2 : y + 2 * π + (u - s) ∈ E ↔ y + (u - s) ∈ E := by
          rw [show y + 2 * π + (u - s) = y + (u - s) + 2 * π by ring]
          exact periodicLift_add_two_pi A (y + (u - s))
        have h3 : y + 2 * π + u ∈ E ↔ y + u ∈ E := by
          rw [show y + 2 * π + u = y + u + 2 * π by ring]; exact periodicLift_add_two_pi A (y + u)
        by_cases hy1 : y ∈ E <;> by_cases hy2 : y + (u - s) ∈ E <;> by_cases hy3 : y + u ∈ E <;>
          simp [Set.indicator, h1, h2, h3, hy1, hy2, hy3]
      have hshift := lintegral_Ioo_add_of_periodic hper (-u)
      have h1 := hno101 (u - s) s (sub_nonneg.2 hsu.1.le) hs.1.le (by linarith [hu.2])
      rw [show u - s + s = u by ring] at h1
      rw [← h1, ← hshift]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      change F (x, (s, u)) = _
      simp only [F, Set.indicator_of_mem hsu, show x + -u = x - u by ring,
        show x - u + (u - s) = x - s by ring, show x - u + u = x by ring]
      ring
    · simp [F, Set.indicator_of_notMem hsu]
  -- Step 5: Llen x + Rlen x ≤ ENNReal.ofReal a everywhere and integrates to ENNReal.ofReal (a * a).
  have hRL_le : ∀ x : ℝ, Llen x + Rlen x ≤ ENNReal.ofReal a := fun x ↦ by
    have hR_vol : Rlen x = volume (E ∩ Ioo x (x + a)) := by
      have hpre : (fun u ↦ u + x) ⁻¹' Ioo x (x + a) = Ioo 0 a := by
        ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      have hemb := (MeasurableEquiv.addRight x).measurableEmbedding
      have hmp := measurePreserving_add_right (volume : Measure ℝ) x
      rw [← Measure.restrict_apply' measurableSet_Ioo, ← lintegral_indicator_one hEm]
      rw [← hmp.setLIntegral_comp_preimage_emb hemb (E.indicator (1 : ℝ → ℝ≥0∞)) (Ioo x (x + a)),
        hpre]
      exact setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by simp [add_comm]
    have hL_vol : Llen x = volume (E ∩ Ioo (x - a) x) := by
      have hpre : (fun u ↦ x - u) ⁻¹' Ioo (x - a) x = Ioo 0 a := by
        ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      have hemb := (MeasurableEquiv.subLeft x).measurableEmbedding
      have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) x
      rw [← Measure.restrict_apply' measurableSet_Ioo, ← lintegral_indicator_one hEm,
        ← hmp.setLIntegral_comp_preimage_emb hemb (E.indicator (1 : ℝ → ℝ≥0∞))
          (Ioo (x - a) x), hpre]
    have hdisj : Disjoint (E ∩ Ioo (x - a) x) (E ∩ Ioo x (x + a)) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ (h1.2.2.trans h2.2.1).false
    rw [hL_vol, hR_vol, ← measure_union hdisj (hEm.inter measurableSet_Ioo)]
    have hsub : (E ∩ Ioo (x - a) x) ∪ (E ∩ Ioo x (x + a)) ⊆
        E ∩ (fun y ↦ y + (-x)) ⁻¹' Ioo (-π) π := fun y hy ↦ by
      rcases hy with ⟨hyE, h1, h2⟩ | ⟨hyE, h1, h2⟩
      · exact ⟨hyE, by linarith, by linarith⟩
      · exact ⟨hyE, by linarith, by linarith⟩
    exact (measure_mono hsub).trans (by rw [volume_periodicLift_inter_preimage hA (-x), hA_vol])
  have hR_m : Measurable Rlen := Measurable.lintegral_prod_right'
    ((measurable_const.indicator hEm).comp (measurable_fst.add measurable_snd))
  have hL_m : Measurable Llen := Measurable.lintegral_prod_right'
    ((measurable_const.indicator hEm).comp (measurable_fst.sub measurable_snd))
  have hRL_int : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * (Llen x + Rlen x)) =
      ENNReal.ofReal (a * a) := by
    have hhalf_int : (∫⁻ u in Ioo 0 a, ENNReal.ofReal (a - u)) = ENNReal.ofReal (a * a / 2) := by
      have hsym : (∫⁻ u in Ioo 0 a, ENNReal.ofReal (a - u)) =
          ∫⁻ u in Ioo 0 a, ENNReal.ofReal u := by
        have hpre : (fun u : ℝ ↦ a - u) ⁻¹' Ioo 0 a = Ioo 0 a := by
          ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
            exact ⟨by linarith, by linarith⟩
        rw [← (Measure.measurePreserving_sub_left
            (volume : Measure ℝ) a).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.subLeft a).measurableEmbedding
          (fun u ↦ ENNReal.ofReal u) (Ioo 0 a), hpre]
      have h2 : (∫⁻ u in Ioo 0 a, ENNReal.ofReal (a - u)) +
          (∫⁻ u in Ioo 0 a, ENNReal.ofReal (a - u)) = ENNReal.ofReal (a * a) := by
        have hm_au : Measurable fun u : ℝ ↦ ENNReal.ofReal (a - u) :=
          ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)
        conv_lhs => arg 2; rw [hsym]
        rw [← lintegral_add_left hm_au]
        calc (∫⁻ u in Ioo 0 a, ENNReal.ofReal (a - u) + ENNReal.ofReal u)
            = ∫⁻ _ in Ioo 0 a, ENNReal.ofReal a := setLIntegral_congr_fun measurableSet_Ioo
              fun u hu ↦ by rw [← ENNReal.ofReal_add (by linarith [hu.2]) hu.1.le, sub_add_cancel]
          _ = ENNReal.ofReal (a * a) := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul ha0.le]
      have hfin : (∫⁻ u in Ioo 0 a, ENNReal.ofReal (a - u)) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add h2.le)
      have h2R := congrArg ENNReal.toReal h2
      rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_ofReal (mul_nonneg ha0.le ha0.le)] at h2R
      rw [← ENNReal.ofReal_toReal hfin]; congr 1; linarith
    have hR_int : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * Rlen x) =
        ENNReal.ofReal (a * a / 2) := by
      have h1 : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * Rlen x) =
          ∫⁻ x in Ioo (-π) π, ∫⁻ u in Ioo 0 a, E.indicator 1 x * E.indicator 1 (x + u) :=
        setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ (lintegral_const_mul _
          ((measurable_const.indicator hEm).comp (measurable_const.add measurable_id))).symm
      rw [h1, lintegral_lintegral_swap (((measurable_const.indicator hEm).comp measurable_fst |>.mul
        ((measurable_const.indicator hEm).comp (measurable_fst.add measurable_snd))).aemeasurable),
        ← hhalf_int]
      exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hG_add u ⟨hu.1.le, hu.2.le⟩
    have hL_int : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * Llen x) =
        ENNReal.ofReal (a * a / 2) := by
      have h1 : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * Llen x) =
          ∫⁻ x in Ioo (-π) π, ∫⁻ u in Ioo 0 a, E.indicator 1 x * E.indicator 1 (x - u) :=
        setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ (lintegral_const_mul _
          ((measurable_const.indicator hEm).comp (measurable_const.sub measurable_id))).symm
      rw [h1, lintegral_lintegral_swap (((measurable_const.indicator hEm).comp measurable_fst |>.mul
        ((measurable_const.indicator hEm).comp (measurable_fst.sub measurable_snd))).aemeasurable),
        ← hhalf_int]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      change circleOverlap A A u = ENNReal.ofReal (a - u)
      rw [← ENNReal.ofReal_toReal (circleOverlap_ne_top A A u),
        hG_AA_val u ⟨hu.1.le, hu.2.le.trans haπ⟩, max_eq_left (sub_nonneg.2 hu.2.le)]
    have hmL : Measurable fun x ↦ E.indicator (1 : ℝ → ℝ≥0∞) x * Llen x :=
      (measurable_const.indicator hEm).mul hL_m
    have hsplit : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * (Llen x + Rlen x)) =
        (∫⁻ x in Ioo (-π) π, E.indicator 1 x * Llen x) +
          (∫⁻ x in Ioo (-π) π, E.indicator 1 x * Rlen x) := by
      rw [← lintegral_add_left hmL]
      exact setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ mul_add _ _ _
    rw [hsplit, hL_int, hR_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hRL_diff0 : (∫⁻ x in Ioo (-π) π,
      E.indicator (1 : ℝ → ℝ≥0∞) x * (ENNReal.ofReal a - (Llen x + Rlen x))) = 0 := by
    have hsum : (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * (Llen x + Rlen x)) +
        (∫⁻ x in Ioo (-π) π, E.indicator 1 x * (ENNReal.ofReal a - (Llen x + Rlen x))) =
        ENNReal.ofReal (a * a) := by
      have hmLR : Measurable fun x ↦ E.indicator (1 : ℝ → ℝ≥0∞) x * (Llen x + Rlen x) :=
        (measurable_const.indicator hEm).mul (hL_m.add hR_m)
      rw [← lintegral_add_left hmLR]
      calc (∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * (Llen x + Rlen x) +
            E.indicator 1 x * (ENNReal.ofReal a - (Llen x + Rlen x)))
          = ∫⁻ x in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal a :=
            setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
              rw [← mul_add, add_tsub_cancel_of_le (hRL_le x)]
        _ = volume (E ∩ Ioo (-π) π) * ENNReal.ofReal a := by
            rw [lintegral_mul_const (f := E.indicator (1 : ℝ → ℝ≥0∞)) _
                (measurable_const.indicator hEm),
              lintegral_indicator_one hEm, Measure.restrict_apply' measurableSet_Ioo]
        _ = ENNReal.ofReal (a * a) := by rw [hE_vol, ← ENNReal.ofReal_mul ha0.le]
    rw [hRL_int] at hsum
    by_contra hne
    exact (ENNReal.lt_add_right ENNReal.ofReal_ne_top hne).ne hsum.symm
  -- Step 6: Extract a good point x₀ ∈ E ∩ (-π, π) and match E with shiftedArc (-m₀) (a/2).
  have hgood_ae : ∀ᵐ x ∂volume, x ∈ E ∩ Ioo (-π) π →
      gapR x = 0 ∧ gapL x = 0 ∧ Llen x + Rlen x = ENNReal.ofReal a := by
    have h1 := (setLIntegral_eq_zero_iff measurableSet_Ioo
      ((measurable_const.indicator hEm).mul hgapR_m)).1 hgapR_zero
    have h2 := (setLIntegral_eq_zero_iff measurableSet_Ioo
      ((measurable_const.indicator hEm).mul hgapL_m)).1 hgapL_zero
    have h3 := (setLIntegral_eq_zero_iff measurableSet_Ioo
      ((measurable_const.indicator hEm).mul (measurable_const.sub (hL_m.add hR_m)))).1 hRL_diff0
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 ⟨hxE, hxI⟩
    have e1 : E.indicator (1 : ℝ → ℝ≥0∞) x * gapR x = 0 := hx1 hxI
    have e2 : E.indicator (1 : ℝ → ℝ≥0∞) x * gapL x = 0 := hx2 hxI
    have e3 : E.indicator (1 : ℝ → ℝ≥0∞) x * (ENNReal.ofReal a - (Llen x + Rlen x)) = 0 := hx3 hxI
    rw [Set.indicator_of_mem hxE, Pi.one_apply, one_mul] at e1 e2 e3
    exact ⟨e1, e2, le_antisymm (hRL_le x) (tsub_eq_zero_iff_le.1 e3)⟩
  have hx₀_ex : ∃ x₀ ∈ E ∩ Ioo (-π) π,
      gapR x₀ = 0 ∧ gapL x₀ = 0 ∧ Llen x₀ + Rlen x₀ = ENNReal.ofReal a := by
    by_contra hE; push Not at hE
    have h0 : volume (E ∩ Ioo (-π) π) = 0 := by
      rw [ae_iff] at hgood_ae
      refine measure_mono_null (fun x hx ↦ ?_) hgood_ae
      intro h; exact hE x hx (h hx).1 (h hx).2.1 (h hx).2.2
    rw [hE_vol] at h0
    exact (ENNReal.ofReal_pos.2 ha0).ne' h0
  obtain ⟨x₀, _, hgapR₀, hgapL₀, hRL₀⟩ := hx₀_ex
  let SR : Set ℝ := (fun s ↦ x₀ + s) ⁻¹' E; let SL : Set ℝ := (fun s ↦ x₀ - s) ⁻¹' E
  have hSR_m : MeasurableSet SR := hEm.preimage (measurable_const.add measurable_id)
  have hSL_m : MeasurableSet SL := hEm.preimage (measurable_const.sub measurable_id)
  have hgapR : (∫⁻ s in Ioo 0 a, SRᶜ.indicator (1 : ℝ → ℝ≥0∞) s *
      ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ SR.indicator 1 u) u) = 0 := by
    rw [← hgapR₀]; refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have h1 : SRᶜ.indicator (1 : ℝ → ℝ≥0∞) s = Eᶜ.indicator 1 (x₀ + s) := by
      by_cases hs : x₀ + s ∈ E <;> simp [SR, Set.indicator, hs]
    rw [h1]; rfl
  have hgapL : (∫⁻ s in Ioo 0 a, SLᶜ.indicator (1 : ℝ → ℝ≥0∞) s *
      ∫⁻ u in Ioo 0 a, (Ioo s a).indicator (fun _ ↦ SL.indicator 1 u) u) = 0 := by
    rw [← hgapL₀]; refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have h1 : SLᶜ.indicator (1 : ℝ → ℝ≥0∞) s = Eᶜ.indicator 1 (x₀ - s) := by
      by_cases hs : x₀ - s ∈ E <;> simp [SL, Set.indicator, hs]
    rw [h1]; rfl
  obtain ⟨_, _, hSR_eq⟩ := ae_eq_Ioo_of_no_gap hSR_m ha0 hgapR
  obtain ⟨_, _, hSL_eq⟩ := ae_eq_Ioo_of_no_gap hSL_m ha0 hgapL
  let R₀ := (volume (SR ∩ Ioo 0 a)).toReal; let L₀ := (volume (SL ∩ Ioo 0 a)).toReal
  have hR_vol_eq : volume (SR ∩ Ioo 0 a) = Rlen x₀ := by
    rw [← Measure.restrict_apply' measurableSet_Ioo, ← lintegral_indicator_one hSR_m]
    exact setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
      by_cases hu : x₀ + u ∈ E <;> simp [SR, Set.indicator, hu]
  have hL_vol_eq : volume (SL ∩ Ioo 0 a) = Llen x₀ := by
    rw [← Measure.restrict_apply' measurableSet_Ioo, ← lintegral_indicator_one hSL_m]
    exact setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
      by_cases hu : x₀ - u ∈ E <;> simp [SL, Set.indicator, hu]
  have hL0_add_R0 : L₀ + R₀ = a := by
    have hfinR : Rlen x₀ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_add_self hRL₀.le)
    have hfinL : Llen x₀ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hRL₀.le)
    have h := congrArg ENNReal.toReal hRL₀
    rw [ENNReal.toReal_add hfinL hfinR, ENNReal.toReal_ofReal ha0.le, ← hL_vol_eq, ← hR_vol_eq] at h
    exact h
  have hI0_sub_E : ∀ᵐ y ∂volume, y ∈ Ioo (x₀ - L₀) (x₀ + R₀) → y ∈ E := by
    have h1 : volume (Ioo 0 R₀ \ (SR ∩ Ioo 0 a)) = 0 := (ae_eq_set.1 hSR_eq.symm).1
    have h2 : volume (Ioo 0 L₀ \ (SL ∩ Ioo 0 a)) = 0 := (ae_eq_set.1 hSL_eq.symm).1
    have h1' : volume ((fun y ↦ y - x₀) ⁻¹' (Ioo 0 R₀ \ (SR ∩ Ioo 0 a))) = 0 := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (-x₀)
      rw [show (fun y ↦ y - x₀) = (fun y ↦ y + (-x₀)) from funext fun y ↦ sub_eq_add_neg y x₀,
        hmp.measure_preimage (.of_null h1), h1]
    have h2' : volume ((fun y ↦ x₀ - y) ⁻¹' (Ioo 0 L₀ \ (SL ∩ Ioo 0 a))) = 0 := by
      rw [(Measure.measurePreserving_sub_left volume x₀).measure_preimage (.of_null h2), h2]
    rw [ae_iff]
    refine measure_mono_null (t := ((fun y ↦ y - x₀) ⁻¹' (Ioo 0 R₀ \ (SR ∩ Ioo 0 a))) ∪
        ((fun y ↦ x₀ - y) ⁻¹' (Ioo 0 L₀ \ (SL ∩ Ioo 0 a))) ∪ {x₀}) (fun y hy ↦ ?_)
      (measure_union_null (measure_union_null h1' h2') (measure_singleton x₀))
    simp only [mem_ofPred_eq, not_imp, mem_Ioo] at hy
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · refine Or.inl (Or.inr ⟨⟨by linarith [hy.1.1], by linarith⟩, fun h ↦ hy.2 ?_⟩)
      simpa [SL] using h.1
    · exact Or.inr rfl
    · refine Or.inl (Or.inl ⟨⟨by linarith, by linarith [hy.1.2]⟩, fun h ↦ hy.2 ?_⟩)
      simpa [SR] using h.1
  let m₀ := (x₀ - L₀ + (x₀ + R₀)) / 2; let z := -m₀
  have hI0_eq_arc : Ioo (x₀ - L₀) (x₀ + R₀) =
      shiftedArc z (a / 2) ∩ (fun y ↦ y + z) ⁻¹' Ioo (-π) π := by
    ext y
    simp only [mem_Ioo, mem_inter_iff, mem_shiftedArc, mem_preimage, show y + z = y - m₀ by ring]
    constructor
    · intro hy
      have hC := (circleArc_inter_Ioo (by linarith : a / 2 ≤ π)).symm ▸
        (show y - m₀ ∈ Ioo (-(a / 2)) (a / 2) by dsimp [m₀]; exact ⟨by linarith, by linarith⟩)
      exact ⟨hC.1, hC.2.1, hC.2.2⟩
    · rintro ⟨hyC, hyI⟩
      have hI : y - m₀ ∈ Ioo (-(a / 2)) (a / 2) :=
        (circleArc_inter_Ioo (by linarith : a / 2 ≤ π)) ▸ ⟨hyC, hyI⟩
      dsimp [m₀] at hI; exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hE_eq_arc_win : E ∩ (fun y ↦ y + z) ⁻¹' Ioo (-π) π =ᵐ[volume]
      shiftedArc z (a / 2) ∩ (fun y ↦ y + z) ⁻¹' Ioo (-π) π := by
    have hvol_arc : volume (shiftedArc z (a / 2) ∩ (fun y ↦ y + z) ⁻¹' Ioo (-π) π) =
        ENNReal.ofReal a := by rw [← hI0_eq_arc, Real.volume_Ioo]; congr 1; linarith
    have hvol_E : volume (E ∩ (fun y ↦ y + z) ⁻¹' Ioo (-π) π) = ENNReal.ofReal a := by
      rw [volume_periodicLift_inter_preimage hA z, hA_vol]
    refine (ae_eq_of_ae_subset_of_volume_eq
      ((measurableSet_shiftedArc z (a / 2)).inter
        (measurableSet_Ioo.preimage (measurable_add_const z)))
      (hEm.inter (measurableSet_Ioo.preimage (measurable_add_const z)))
      (by rw [hvol_E]; exact ENNReal.ofReal_ne_top) ?_ (by rw [hvol_arc, hvol_E])).symm
    filter_upwards [hI0_sub_E] with y hy hyA
    exact ⟨hy (hI0_eq_arc.symm ▸ hyA), hyA.2⟩
  have hE_ind_ae : E.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume] (shiftedArc z (a / 2)).indicator 1 := by
    have hshift_eq : ((fun u ↦ u + (-z)) ⁻¹' E).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume]
        ((fun u ↦ u + (-z)) ⁻¹' shiftedArc z (a / 2)).indicator 1 := by
      refine ae_eq_of_periodic_ae_eq_Ioo (fun u ↦ ?_) (fun u ↦ ?_) ?_
      · have hm : u + 2 * π + -z ∈ E ↔ u + -z ∈ E := by
          rw [show u + 2 * π + -z = u + -z + 2 * π by ring]; exact periodicLift_add_two_pi A _
        by_cases hu : u + -z ∈ E <;> simp [Set.indicator, hm, hu]
      · have hm : u + 2 * π + -z ∈ shiftedArc z (a / 2) ↔ u + -z ∈ shiftedArc z (a / 2) := by
          rw [show u + 2 * π + -z = u + -z + 2 * π by ring]; exact shiftedArc_add_two_pi z (a / 2) _
        by_cases hu : u + -z ∈ shiftedArc z (a / 2) <;> simp [Set.indicator, hm, hu]
      · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        have hcomp := (measurePreserving_add_right volume (-z))
          |>.quasiMeasurePreserving.preimage_ae_eq hE_eq_arc_win.symm
        filter_upwards [hcomp] with u hu huI
        have hmem_win : u + -z ∈ (fun y ↦ y + z) ⁻¹' Ioo (-π) π := by
          rw [mem_preimage]; simpa [add_assoc] using huI
        have hu' : u + -z ∈ E ∩ (fun y ↦ y + z) ⁻¹' Ioo (-π) π ↔
            u + -z ∈ shiftedArc z (a / 2) ∩ (fun y ↦ y + z) ⁻¹' Ioo (-π) π := hu.symm
        by_cases h1 : u + -z ∈ E
        · have h2 : u + -z ∈ shiftedArc z (a / 2) := (hu'.1 ⟨h1, hmem_win⟩).1
          rw [Set.indicator_of_mem (show u ∈ (fun u ↦ u + -z) ⁻¹' E from h1),
            Set.indicator_of_mem (show u ∈ (fun u ↦ u + -z) ⁻¹' shiftedArc z (a / 2) from h2)]
        · have h2 : u + -z ∉ shiftedArc z (a / 2) := fun h ↦ h1 (hu'.2 ⟨h, hmem_win⟩).1
          rw [Set.indicator_of_notMem (show u ∉ (fun u ↦ u + -z) ⁻¹' E from h1),
            Set.indicator_of_notMem (show u ∉ (fun u ↦ u + -z) ⁻¹' shiftedArc z (a / 2) from h2)]
    have hback := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp hshift_eq
    filter_upwards [hback] with y hy
    change ((fun u ↦ u + (-z)) ⁻¹' E).indicator (1 : ℝ → ℝ≥0∞) (y + z) =
      ((fun u ↦ u + (-z)) ⁻¹' shiftedArc z (a / 2)).indicator 1 (y + z) at hy
    have hyE_iff : y + z ∈ (fun u ↦ u + (-z)) ⁻¹' E ↔ y ∈ E := by
      rw [mem_preimage, add_neg_cancel_right]
    have hyS_iff : y + z ∈ (fun u ↦ u + (-z)) ⁻¹' shiftedArc z (a / 2) ↔
        y ∈ shiftedArc z (a / 2) := by rw [mem_preimage, add_neg_cancel_right]
    by_cases hyE : y ∈ E <;> by_cases hyS : y ∈ shiftedArc z (a / 2)
    · rw [Set.indicator_of_mem hyE, Set.indicator_of_mem hyS]
    · have hL := Set.indicator_of_mem (hyE_iff.2 hyE) (1 : ℝ → ℝ≥0∞)
      have hR := Set.indicator_of_notMem (mt hyS_iff.1 hyS) (1 : ℝ → ℝ≥0∞)
      rw [hL, hR] at hy; exact absurd hy one_ne_zero
    · have hL := Set.indicator_of_notMem (mt hyE_iff.1 hyE) (1 : ℝ → ℝ≥0∞)
      have hR := Set.indicator_of_mem (hyS_iff.2 hyS) (1 : ℝ → ℝ≥0∞)
      rw [hL, hR] at hy; exact absurd hy.symm one_ne_zero
    · rw [Set.indicator_of_notMem hyE, Set.indicator_of_notMem hyS]
  have hA_arc : A ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (a / 2) ∩ Ioo (-π) π := by
    rw [ae_eq_set]; rw [Filter.EventuallyEq, ae_iff] at hE_ind_ae
    refine ⟨measure_mono_null (fun x hx ↦ ?_) hE_ind_ae,
      measure_mono_null (fun x hx ↦ ?_) hE_ind_ae⟩
    · intro h
      have h1 := Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hx.1.2).2 hx.1.1)
        (1 : ℝ → ℝ≥0∞)
      have h2 := Set.indicator_of_notMem (fun hS ↦ hx.2 ⟨hS, hx.1.2⟩) (1 : ℝ → ℝ≥0∞)
      rw [h1, h2] at h; exact one_ne_zero h
    · intro h
      have h1 := Set.indicator_of_notMem
        (fun hE ↦ hx.2 ⟨(mem_periodicLift_iff_of_mem_Ioo hx.1.2).1 hE, hx.1.2⟩) (1 : ℝ → ℝ≥0∞)
      have h2 := Set.indicator_of_mem hx.1.1 (1 : ℝ → ℝ≥0∞)
      rw [h1, h2] at h; exact one_ne_zero h.symm
  exact ⟨z, hA_arc, hAB_ae.symm.trans hA_arc⟩

/-- Burchard–Hajaiej set-level equality for equal measures `0 < a < 2 * π`. -/
theorem circleRieszSet_eq_case_eq {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {a : ℝ} (ha0 : 0 < a) (ha2π : a < 2 * π)
    (hA_vol : volume (A ∩ Ioo (-π) π) = ENNReal.ofReal a)
    (hB_vol : volume (B ∩ Ioo (-π) π) = ENNReal.ofReal a)
    (heq : ∀ r ∈ Ioo 0 π,
      circleRieszSet r A B = circleRieszSet r (Ioo (-a / 2) (a / 2)) (Ioo (-a / 2) (a / 2))) :
    ∃ z : ℝ, A ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (a / 2) ∩ Ioo (-π) π ∧
      B ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (a / 2) ∩ Ioo (-π) π := by
  rcases le_or_gt a π with haπ | haπ
  · exact circleRieszSet_eq_case_eq_le_pi hA hB ha0 haπ hA_vol hB_vol heq
  · let a' := 2 * π - a; have ha'0 : 0 < a' := by dsimp [a']; linarith
    have ha'π : a' ≤ π := by dsimp [a']; linarith
    let A' := Ioo (-π) π \ A; let B' := Ioo (-π) π \ B
    have hA' : MeasurableSet A' := measurableSet_Ioo.diff hA
    have hB' : MeasurableSet B' := measurableSet_Ioo.diff hB
    have hV_top : volume (Ioo (-π) π) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hvol_compl : ∀ (X : Set ℝ), MeasurableSet X →
        volume (X ∩ Ioo (-π) π) = ENNReal.ofReal a →
        volume ((Ioo (-π) π \ X) ∩ Ioo (-π) π) = ENNReal.ofReal a' := fun X hX hXv ↦ by
      have hu : ((Ioo (-π) π \ X) ∩ Ioo (-π) π) ∪ (X ∩ Ioo (-π) π) = Ioo (-π) π := by
        ext y; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
      have hd : Disjoint ((Ioo (-π) π \ X) ∩ Ioo (-π) π) (X ∩ Ioo (-π) π) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h1.1.2 h2.1
      have hm := measure_union (μ := volume) hd (hX.inter measurableSet_Ioo)
      rw [hu, hXv, Real.volume_Ioo, show π - -π = 2 * π by ring] at hm
      have hfin : volume ((Ioo (-π) π \ X) ∩ Ioo (-π) π) ≠ ∞ :=
        ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right)
      have hmR := congrArg ENNReal.toReal hm
      rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hmR
      rw [← ENNReal.ofReal_toReal hfin]; congr 1; dsimp [a']; linarith
    have hA'_vol : volume (A' ∩ Ioo (-π) π) = ENNReal.ofReal a' := hvol_compl A hA hA_vol
    have hB'_vol : volume (B' ∩ Ioo (-π) π) = ENNReal.ofReal a' := hvol_compl B hB hB_vol
    have hI_vol : volume (Ioo (-a / 2) (a / 2) ∩ Ioo (-π) π) = ENNReal.ofReal a := by
      rw [inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith)), Real.volume_Ioo]
      congr 1; ring
    have heq' : ∀ r ∈ Ioo 0 π, circleRieszSet r A' B' =
        circleRieszSet r (Ioo (-a' / 2) (a' / 2)) (Ioo (-a' / 2) (a' / 2)) := fun r hr ↦ by
      have h1 := circleRieszSet_sdiff_toReal hr.1.le hr.2.le hA hB
      have h2 := circleRieszSet_sdiff_toReal hr.1.le hr.2.le
        (measurableSet_Ioo (a := -a / 2) (b := a / 2))
        (measurableSet_Ioo (a := -a / 2) (b := a / 2))
      rw [heq r hr, hA_vol, hB_vol] at h1; rw [hI_vol] at h2
      have hI_sdiff : (Ioo (-π) π \ Ioo (-a / 2) (a / 2)) ∩ Ioo (-π) π =ᵐ[volume]
          shiftedArc π (a' / 2) ∩ Ioo (-π) π := by
        have h0 : Ioo (-a / 2) (a / 2) = shiftedArc 0 (a / 2) ∩ Ioo (-π) π := by
          have h := (circleArc_inter_Ioo (by linarith : a / 2 ≤ π)).symm
          rw [← neg_div] at h
          rwa [show circleArc (a / 2) = shiftedArc 0 (a / 2) from
            by ext u; simp only [mem_shiftedArc, add_zero]] at h
        have hdiff_eq : (Ioo (-π) π \ Ioo (-a / 2) (a / 2)) ∩ Ioo (-π) π =
            (Ioo (-π) π \ shiftedArc 0 (a / 2)) ∩ Ioo (-π) π := by
          rw [h0]; ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
        rw [hdiff_eq]
        simpa [a', show π - a / 2 = (2 * π - a) / 2 by ring] using
          shiftedArc_sdiff_ae_eq 0 (by linarith) (by linarith : a / 2 ≤ π)
      have hshift_I : circleRieszSet r (Ioo (-π) π \ Ioo (-a / 2) (a / 2))
            (Ioo (-π) π \ Ioo (-a / 2) (a / 2)) =
          circleRieszSet r (Ioo (-a' / 2) (a' / 2)) (Ioo (-a' / 2) (a' / 2)) := by
        rw [circleRieszSet_congr_ae hI_sdiff hI_sdiff]
        have hpre :
            ((fun x ↦ x + π) ⁻¹' periodicLift (Ioo (-a' / 2) (a' / 2))) ∩ Ioo (-π) π =ᵐ[volume]
              shiftedArc π (a' / 2) ∩ Ioo (-π) π := by
          refine EventuallyEqSet.of_eq ?_
          ext x; simp only [mem_inter_iff, mem_preimage, mem_shiftedArc]
          refine and_congr_left fun _ ↦ ?_
          have hper_eq : periodicLift (Ioo (-a' / 2) (a' / 2)) = circleArc (a' / 2) := by
            ext u; simp only [mem_periodicLift, circleArc_def, mem_ofPred_eq]
            have hp : (0 : ℝ) < 2 * π := by positivity
            constructor
            · rintro ⟨k, hkI, _⟩
              have hmem : u - k • (2 * π) ∈ Ioc (-π) (-π + 2 * π) :=
                ⟨by linarith [hkI.1, ha'π], by linarith [hkI.2, ha'π]⟩
              have hmod : toIocMod hp (-π) u = u - k • (2 * π) := by
                conv_lhs => rw [show u = (u - k • (2 * π)) + k • (2 * π) by ring]
                rw [toIocMod_add_zsmul hp, (toIocMod_eq_self hp).2 hmem]
              change |toIocMod hp (-π) u| < a' / 2
              rw [hmod, abs_lt]; exact ⟨by linarith [hkI.1], by linarith [hkI.2]⟩
            · intro hu
              change |toIocMod hp (-π) u| < a' / 2 at hu
              refine ⟨toIocDiv hp (-π) u, ?_, ?_⟩
              · have hsum := toIocMod_add_toIocDiv_zsmul hp (-π) u
                have hab := abs_lt.1 hu
                exact ⟨by linarith, by linarith⟩
              · have hsum := toIocMod_add_toIocDiv_zsmul hp (-π) u
                have hm := toIocMod_mem_Ioc hp (-π) u
                exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
          rw [hper_eq]
        rw [← circleRieszSet_congr_ae hpre hpre, circleRieszSet_shift]
      have htoReal : (circleRieszSet r A' B').toReal =
          (circleRieszSet r (Ioo (-a' / 2) (a' / 2)) (Ioo (-a' / 2) (a' / 2))).toReal := by
        rw [← hshift_I]; linarith
      exact (ENNReal.toReal_eq_toReal_iff' (circleRieszSet_ne_top r A' B')
        (circleRieszSet_ne_top r _ _)).1 htoReal
    obtain ⟨z', hA'_arc, hB'_arc⟩ :=
      circleRieszSet_eq_case_eq_le_pi hA' hB' ha'0 ha'π hA'_vol hB'_vol heq'
    have hrecover : ∀ (X : Set ℝ),
        (Ioo (-π) π \ X) ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z' (a' / 2) ∩ Ioo (-π) π →
        X ∩ Ioo (-π) π =ᵐ[volume] shiftedArc (z' + π) (a / 2) ∩ Ioo (-π) π := fun X hX ↦ by
      have h1 : X ∩ Ioo (-π) π =ᵐ[volume]
          (Ioo (-π) π \ shiftedArc z' (a' / 2)) ∩ Ioo (-π) π := by
        rw [ae_eq_set] at hX ⊢
        refine ⟨measure_mono_null (fun x hx ↦ ?_) hX.2, measure_mono_null (fun x hx ↦ ?_) hX.1⟩
        · simp only [Set.mem_sdiff, mem_inter_iff] at hx ⊢
          refine ⟨⟨?_, hx.1.2⟩, fun h ↦ h.1.2 hx.1.1⟩
          by_contra hnot; exact hx.2 ⟨⟨hx.1.2, hnot⟩, hx.1.2⟩
        · simp only [Set.mem_sdiff, mem_inter_iff] at hx ⊢
          exact ⟨⟨⟨hx.1.2, fun hxX ↦ hx.2 ⟨hxX, hx.1.2⟩⟩, hx.1.2⟩, fun h ↦ hx.1.1.2 h.1⟩
      have h2 := shiftedArc_sdiff_ae_eq z' (by linarith : 0 ≤ a' / 2) (by linarith : a' / 2 ≤ π)
      rw [show π - a' / 2 = a / 2 by dsimp [a']; ring] at h2; exact h1.trans h2
    exact ⟨z' + π, hrecover A hA'_arc, hrecover B hB'_arc⟩

/-- Unified Burchard–Hajaiej set-level equality for all `a, b ∈ (0, 2 * π)`. -/
theorem circleRieszSet_eq_of_forall_Ioo {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {a b : ℝ} (ha0 : 0 < a) (ha2π : a < 2 * π)
    (hb0 : 0 < b) (hb2π : b < 2 * π)
    (hA_vol : volume (A ∩ Ioo (-π) π) = ENNReal.ofReal a)
    (hB_vol : volume (B ∩ Ioo (-π) π) = ENNReal.ofReal b)
    (heq : ∀ r ∈ Ioo 0 π,
      circleRieszSet r A B = circleRieszSet r (Ioo (-a / 2) (a / 2)) (Ioo (-b / 2) (b / 2))) :
    ∃ z : ℝ, A ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (a / 2) ∩ Ioo (-π) π ∧
      B ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (b / 2) ∩ Ioo (-π) π := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact circleRieszSet_eq_case_lt hA hB ha0 hab hb2π hA_vol hB_vol
      (heq ((b - a) / 2) ⟨by linarith, by linarith⟩)
  · exact circleRieszSet_eq_case_eq hA hB ha0 ha2π hA_vol hB_vol heq
  · obtain ⟨z, hzB, hzA⟩ := circleRieszSet_eq_case_lt hB hA hb0 hba ha2π hB_vol hA_vol (by
      rw [circleRieszSet_comm _ hB hA, circleRieszSet_comm _ measurableSet_Ioo measurableSet_Ioo]
      exact heq ((a - b) / 2) ⟨by linarith, by linarith⟩)
    exact ⟨z, hzA, hzB⟩

end EqualMeasure
end MeasureTheory
