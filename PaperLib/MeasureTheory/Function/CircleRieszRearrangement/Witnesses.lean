module

public import PaperLib.MeasureTheory.Function.CircleRieszRearrangement.Equality

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Non-Vacuity and Sharpness Witnesses for Circle Riesz Equality

This module provides explicit non-vacuity and sharpness witnesses for the circle Riesz
rearrangement equality characterization
(`PaperLib.MeasureTheory.Function.CircleRieszRearrangement.Equality`), using the strictly
decreasing `2 * π`-periodic kernel `g(x) = 2 + cos(x)` and shifted circle arcs:

1. **Constant-function positive finite equality (`MeasureTheory.circle_riesz_eq_const_witness`)**.
2. **Strict inequality for mismatched shifted arcs**
   (`MeasureTheory.circle_riesz_strict_lt_witness`).
3. **Non-constant simultaneous shifted-arc equality**
   (`MeasureTheory.circle_riesz_eq_shift_witness`).
4. **Sharpness counterexample for flat kernels**
   (`MeasureTheory.circle_riesz_flat_kernel_counterexample`), showing that dropping
   `StrictAntiOn g (Ioo 0 π)` to `AntitoneOn` breaks the equality characterization.

## Main declarations

* `MeasureTheory.circle_riesz_eq_const_witness`
* `MeasureTheory.circle_riesz_strict_lt_witness`
* `MeasureTheory.circle_riesz_eq_shift_witness`
* `MeasureTheory.circle_riesz_flat_kernel_counterexample`
-/

public section

noncomputable section

open Filter Metric Real Set Topology
open scoped ENNReal symmDiff

namespace MeasureTheory

section Witnesses

private def strictCircleKernel : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 + Real.cos x)

private lemma measurable_strictCircleKernel : Measurable strictCircleKernel :=
  ENNReal.measurable_ofReal.comp (measurable_const.add Real.continuous_cos.measurable)

private lemma strictCircleKernel_periodic : Function.Periodic strictCircleKernel (2 * π) :=
  fun x ↦ by simp [strictCircleKernel, Real.cos_add_two_pi]

private lemma strictCircleKernel_even (x : ℝ) :
    strictCircleKernel (-x) = strictCircleKernel x := by
  simp [strictCircleKernel, Real.cos_neg]

private lemma strictCircleKernel_strictAnti : StrictAntiOn strictCircleKernel (Ioo 0 π) :=
  fun x hx y hy hxy ↦
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [Real.neg_one_le_cos x])).2
      (by linarith [Real.strictAntiOn_cos ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy])

private lemma strictCircleKernel_le_three (x : ℝ) : strictCircleKernel x ≤ 3 :=
  ENNReal.ofReal_le_of_le_toReal (by
    have h3 : (3 : ℝ≥0∞).toReal = 3 := by norm_num
    linarith [Real.cos_le_one x])

private lemma strictCircleKernel_pos (x : ℝ) : 1 ≤ strictCircleKernel x :=
  ENNReal.one_le_ofReal.2 (by linarith [Real.neg_one_le_cos x])

private lemma lintegral_strictCircleKernel_lt_top (f h : ℝ → ℝ≥0∞)
    (hf : ∀ x, f x ≤ 1) (hh : ∀ y, h y ≤ 1) :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * strictCircleKernel (x - y) * h y) < ∞ :=
  (setLIntegral_mono' measurableSet_Ioo fun x _ ↦
    setLIntegral_mono' measurableSet_Ioo fun y _ ↦
      (mul_le_mul' (mul_le_mul' (hf x) (strictCircleKernel_le_three _)) (hh y)).trans
        (by norm_num : (1 : ℝ≥0∞) * 3 * 1 ≤ 3)).trans_lt (by
    rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top)

private lemma superlevel_periodicSymmDecreasingRearr_shift_iff {q : ℝ → ℝ≥0∞} {u z : ℝ}
    (ha_pos : 0 < (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal)
    (ha_lt : (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal < 2 * π) :
    let a := (volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π)).toReal
    {x | ENNReal.ofReal u < periodicSymmDecreasingRearr q (x + z)} ∩ Ioo (-π) π =
      shiftedArc z (a / 2) ∩ Ioo (-π) π := by
  intro a
  have hfin : volume ({y | ENNReal.ofReal u < q y} ∩ Ioo (-π) π) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hp : (0 : ℝ) < 2 * π := by positivity
  ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_shiftedArc, mem_circleArc_iff]
  refine and_congr_left fun _ ↦ ?_
  let y := toIocMod hp (-π) (x + z)
  have hy_mem : y ∈ Ioc (-π) π := by
    simpa [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc hp (-π) (x + z)
  have hrearr : periodicSymmDecreasingRearr q (x + z) = periodicSymmDecreasingRearr q y := by
    rw [periodicSymmDecreasingRearr_apply, periodicSymmDecreasingRearr_apply, toIocMod_toIocMod]
  rw [hrearr]
  rcases eq_or_lt_of_le hy_mem.2 with hy_eq | hy_lt
  · have hnot_rearr : ¬ ENNReal.ofReal u < periodicSymmDecreasingRearr q y := by
      rw [periodicSymmDecreasingRearr_eq_of_mem_Ioc _ hy_mem,
        lt_symmDecreasingRearr_iff, Real.volume_ball, Real.norm_eq_abs, hy_eq,
        abs_of_pos Real.pi_pos]
      intro hlt
      have hm := ENNReal.toReal_mono hfin (le_of_lt hlt)
      rw [ENNReal.toReal_ofReal (by positivity)] at hm
      linarith
    have hnot_arc : ¬ |y| < a / 2 := by rw [hy_eq, abs_of_pos Real.pi_pos]; linarith
    exact iff_of_false hnot_rearr hnot_arc
  · have hyI : y ∈ Ioo (-π) π := ⟨hy_mem.1, hy_lt⟩
    rw [lt_periodicSymmDecreasingRearr_iff_of_mem_Ioo hyI, ← ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_lt_ofReal_iff ha_pos]
    change 2 * |y| < a ↔ |y| < a / 2
    constructor <;> intro h <;> linarith

private lemma shiftedArc_not_ae_const (z : ℝ) {r : ℝ} (hr0 : 0 < r) (hrπ : r < π) :
    ¬ ∃ c : ℝ≥0∞, (shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume.restrict (Ioo (-π) π)]
      fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have h0 : volume (shiftedArc z r ∩ Ioo (-π) π) = ENNReal.ofReal (2 * r) :=
    volume_shiftedArc_inter_Ioo z hrπ.le
  have hcomp : volume ((Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π) =
      ENNReal.ofReal (2 * π - 2 * r) := by
    have hm := measure_sdiff inter_subset_right
      ((measurableSet_shiftedArc z r).inter measurableSet_Ioo).nullMeasurableSet
      (by rw [h0]; exact ENNReal.ofReal_ne_top)
    rw [show Ioo (-π) π \ (shiftedArc z r ∩ Ioo (-π) π) =
        (Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π by
        ext u; simp only [Set.mem_sdiff, mem_inter_iff]; tauto,
      Real.volume_Ioo, show π - -π = 2 * π by ring, h0, ← ENNReal.ofReal_sub _ (by linarith)] at hm
    exact hm
  have hc1 : (1 : ℝ≥0∞) = c := by
    by_contra hne
    have hnull : (volume.restrict (Ioo (-π) π)) (shiftedArc z r ∩ Ioo (-π) π) = 0 :=
      measure_mono_null (fun x hx ↦ by
        change (shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞) x ≠ c; rwa [Set.indicator_of_mem hx.1]) hc
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_assoc, inter_self, h0] at hnull
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne' hnull
  have hc0 : (0 : ℝ≥0∞) = c := by
    by_contra hne
    have hnull : (volume.restrict (Ioo (-π) π))
        ((Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π) = 0 :=
      measure_mono_null (fun x hx ↦ by
        change (shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞) x ≠ c
        rwa [Set.indicator_of_notMem hx.1.2]) hc
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_assoc, inter_self, hcomp] at hnull
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne' hnull
  exact one_ne_zero (hc1.trans hc0.symm)

private lemma shiftedArc_indicator_ae_shift (z : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π) :
    (shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume.restrict (Ioo (-π) π)]
      fun x ↦ periodicSymmDecreasingRearr ((shiftedArc z r).indicator 1) (x + z) := by
  have hI_vol : (volume (shiftedArc z r ∩ Ioo (-π) π)).toReal / 2 = r := by
    rw [volume_shiftedArc_inter_Ioo z hrπ, ENNReal.toReal_ofReal (by linarith)]; ring
  refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun x _ ↦ ?_)
  have hp : (0 : ℝ) < 2 * π := by positivity
  let y := toIocMod hp (-π) (x + z)
  have hy_mem : y ∈ Ioc (-π) π := by
    simpa [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc hp (-π) (x + z)
  have hrearr : periodicSymmDecreasingRearr ((shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞)) (x + z) =
      periodicSymmDecreasingRearr ((shiftedArc z r).indicator 1) y := by
    rw [periodicSymmDecreasingRearr_apply, periodicSymmDecreasingRearr_apply, toIocMod_toIocMod]
  change (shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞) x =
    periodicSymmDecreasingRearr ((shiftedArc z r).indicator 1) (x + z)
  rw [hrearr]
  rcases eq_or_lt_of_le hy_mem.2 with hy_eq | hy_lt
  · have hnotS : x ∉ shiftedArc z r := by
      rw [mem_shiftedArc, mem_circleArc_iff]
      change ¬ |y| < r; rw [hy_eq, abs_of_pos Real.pi_pos]; linarith
    have hval : symmDecreasingRearr volume (Ioo (-π) π)
        ((shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞)) π = 0 := by
      by_contra hne
      have hpos : (0 : ℝ≥0∞) < symmDecreasingRearr volume (Ioo (-π) π)
          ((shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞)) π := pos_iff_ne_zero.2 hne
      rw [lt_symmDecreasingRearr_iff, Real.volume_ball, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos] at hpos
      have hle : volume ({u | (0 : ℝ≥0∞) < (shiftedArc z r).indicator 1 u} ∩ Ioo (-π) π) ≤
          ENNReal.ofReal (2 * π) :=
        (measure_mono inter_subset_right).trans_eq (by
          rw [Real.volume_Ioo, show π - -π = 2 * π by ring])
      exact (hpos.trans_le hle).false
    rw [Set.indicator_of_notMem hnotS, periodicSymmDecreasingRearr_eq_of_mem_Ioc _ hy_mem,
      hy_eq, hval]
  · have hpi := periodicSymmDecreasingRearr_indicator_Ioo (shiftedArc z r) (1 : ℝ≥0∞)
      ⟨hy_mem.1, hy_lt⟩
    rw [neg_div, hI_vol] at hpi
    change (shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞) x =
      periodicSymmDecreasingRearr ((shiftedArc z r).indicator fun _ ↦ 1) y
    rw [hpi]
    by_cases hxS : x ∈ shiftedArc z r
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem (abs_lt.1 (by rwa [mem_shiftedArc,
        mem_circleArc_iff] at hxS))]
      rfl
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem fun h ↦
        hxS (by rw [mem_shiftedArc, mem_circleArc_iff]; exact abs_lt.2 h)]

private lemma shiftedArc_strictCircleKernel_lt :
    (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      (shiftedArc 0 (1 / 2)).indicator (1 : ℝ → ℝ≥0∞) x * strictCircleKernel (x - y) *
        (shiftedArc π (1 / 2)).indicator 1 y) <
    ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      periodicSymmDecreasingRearr ((shiftedArc 0 (1 / 2)).indicator (1 : ℝ → ℝ≥0∞)) x *
        strictCircleKernel (x - y) *
        periodicSymmDecreasingRearr ((shiftedArc π (1 / 2)).indicator 1) y := by
  let f : ℝ → ℝ≥0∞ := (shiftedArc 0 (1 / 2)).indicator 1
  let h : ℝ → ℝ≥0∞ := (shiftedArc π (1 / 2)).indicator 1
  have hf_m : Measurable f := measurable_const.indicator (measurableSet_shiftedArc 0 (1 / 2))
  have hh_m : Measurable h := measurable_const.indicator (measurableSet_shiftedArc π (1 / 2))
  have hfin : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * strictCircleKernel (x - y) * h y) <
      ∞ := lintegral_strictCircleKernel_lt_top f h (Set.indicator_le_self _ _)
    (Set.indicator_le_self _ _)
  refine lt_of_le_of_ne (lintegral_circle_riesz_le hf_m measurable_strictCircleKernel hh_m
    strictCircleKernel_periodic strictCircleKernel_even strictCircleKernel_strictAnti.antitoneOn)
    fun heq ↦ ?_
  rcases (lintegral_circle_riesz_eq_iff hf_m measurable_strictCircleKernel hh_m
      strictCircleKernel_periodic strictCircleKernel_even strictCircleKernel_strictAnti hfin).1
      heq with hc | hc | ⟨z, hfz, hhz⟩
  · exact shiftedArc_not_ae_const 0 one_half_pos (by linarith [Real.pi_gt_three]) hc
  · exact shiftedArc_not_ae_const π one_half_pos (by linarith [Real.pi_gt_three]) hc
  · have hsup : ∀ (c : ℝ),
        (shiftedArc c (1 / 2)).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume.restrict (Ioo (-π) π)]
          (fun x ↦ periodicSymmDecreasingRearr ((shiftedArc c (1 / 2)).indicator 1) (x + z)) →
        shiftedArc c (1 / 2) ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (1 / 2) ∩ Ioo (-π) π := by
      intro c hqz
      have hvol : (volume ({y | ENNReal.ofReal (1 / 2) < (shiftedArc c (1 / 2)).indicator
          (1 : ℝ → ℝ≥0∞) y} ∩ Ioo (-π) π)).toReal = 1 := by
        have hs : {y | ENNReal.ofReal (1 / 2) < (shiftedArc c (1 / 2)).indicator
            (1 : ℝ → ℝ≥0∞) y} = shiftedArc c (1 / 2) := by
          ext u; by_cases hu : u ∈ shiftedArc c (1 / 2)
          · rw [mem_ofPred_eq, Set.indicator_of_mem hu]; exact iff_of_true (by norm_num) hu
          · rw [mem_ofPred_eq, Set.indicator_of_notMem hu]; exact iff_of_false not_lt_zero hu
        rw [hs, volume_shiftedArc_inter_Ioo c (by linarith [Real.pi_gt_three] : (1 / 2 : ℝ) ≤ π),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      have h_eq := superlevel_periodicSymmDecreasingRearr_shift_iff
        (q := (shiftedArc c (1 / 2)).indicator (1 : ℝ → ℝ≥0∞)) (u := 1 / 2) (z := z)
        (by rw [hvol]; exact one_pos) (by rw [hvol]; linarith [Real.pi_gt_three])
      rw [hvol] at h_eq
      have hqz' := hqz
      rw [Filter.EventuallyEq, ae_iff,
        Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet] at hqz'
      have h1 : shiftedArc c (1 / 2) ∩ Ioo (-π) π =ᵐ[volume]
          {x | ENNReal.ofReal (1 / 2) < periodicSymmDecreasingRearr
            ((shiftedArc c (1 / 2)).indicator (1 : ℝ → ℝ≥0∞)) (x + z)} ∩ Ioo (-π) π := by
        rw [← measure_symmDiff_eq_zero_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hqz'
        have hxI : x ∈ Ioo (-π) π := by
          rcases hx with ⟨⟨_, hxI⟩, _⟩ | ⟨⟨_, hxI⟩, _⟩ <;> exact hxI
        refine ⟨fun hxeq ↦ ?_, hxI⟩
        rcases hx with ⟨⟨hxS, _⟩, hnot⟩ | ⟨⟨hxR, _⟩, hnot⟩
        · apply hnot; refine ⟨?_, hxI⟩
          change ENNReal.ofReal (1 / 2) <
            periodicSymmDecreasingRearr ((shiftedArc c (1 / 2)).indicator 1) (x + z)
          rw [← hxeq, Set.indicator_of_mem hxS]; exact ENNReal.ofReal_lt_one.2 (by norm_num)
        · apply hnot; refine ⟨?_, hxI⟩
          by_contra hxS
          have h0 : (shiftedArc c (1 / 2)).indicator (1 : ℝ → ℝ≥0∞) x = 0 :=
            Set.indicator_of_notMem hxS _
          have hxR' : ENNReal.ofReal (1 / 2) <
              periodicSymmDecreasingRearr ((shiftedArc c (1 / 2)).indicator 1) (x + z) := hxR
          rw [← hxeq, h0] at hxR'; exact hxR'.not_ge zero_le
      have h_eq' : {x | ENNReal.ofReal (1 / 2) < periodicSymmDecreasingRearr
            ((shiftedArc c (1 / 2)).indicator (1 : ℝ → ℝ≥0∞)) (x + z)} ∩ Ioo (-π) π =
          shiftedArc z (1 / 2) ∩ Ioo (-π) π := by
        simpa [show (1 : ℝ) / 2 = 1 / 2 from rfl] using h_eq
      rw [← h_eq']; exact h1
    have hAB : shiftedArc 0 (1 / 2) ∩ Ioo (-π) π =ᵐ[volume]
        shiftedArc π (1 / 2) ∩ Ioo (-π) π := (hsup 0 hfz).trans (hsup π hhz).symm
    have hsame := shiftedArc_eq_of_ae_eq (by norm_num) (by linarith [Real.pi_gt_three]) hAB (1 / 2)
    have h0_mem : (0 : ℝ) ∈ shiftedArc 0 (1 / 2) := by
      rw [mem_shiftedArc, mem_circleArc_iff,
        (toIocMod_eq_self (by positivity : (0 : ℝ) < 2 * π)).2
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
      norm_num
    rw [hsame, mem_shiftedArc, mem_circleArc_iff] at h0_mem
    have hmod_negπ : toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) (0 + π) = π := by
      rw [zero_add, toIocMod_eq_self]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [hmod_negπ, abs_of_pos Real.pi_pos] at h0_mem
    linarith [Real.pi_gt_three]

/-- **Non-vacuity witness (constant equality)**: for constant functions `f = h = 1` and the
strictly decreasing periodic kernel `g(x) = 2 + cos(x)`, finite positive equality holds. -/
theorem circle_riesz_eq_const_witness :
    ∃ (f g h : ℝ → ℝ≥0∞),
      Measurable f ∧ Measurable g ∧ Measurable h ∧
      Function.Periodic g (2 * π) ∧ (∀ x, g (-x) = g x) ∧ StrictAntiOn g (Ioo 0 π) ∧
      0 < (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) < ∞ ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
        ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y := by
  have hfin := lintegral_strictCircleKernel_lt_top (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl)
  refine ⟨fun _ ↦ 1, strictCircleKernel, fun _ ↦ 1, measurable_const,
    measurable_strictCircleKernel, measurable_const, strictCircleKernel_periodic,
    strictCircleKernel_even, strictCircleKernel_strictAnti, ?_, hfin, ?_⟩
  · have hpos : (volume (Ioo (-π) π)) * (volume (Ioo (-π) π)) ≤
        ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, (1 : ℝ≥0∞) * strictCircleKernel (x - y) * 1 := by
      have h1 : (volume (Ioo (-π) π)) * (volume (Ioo (-π) π)) =
          ∫⁻ _ in Ioo (-π) π, ∫⁻ _ in Ioo (-π) π, (1 : ℝ≥0∞) := by simp [mul_comm]
      rw [h1]
      exact setLIntegral_mono' measurableSet_Ioo fun x _ ↦
        setLIntegral_mono' measurableSet_Ioo fun y _ ↦ by simpa using strictCircleKernel_pos (x - y)
    have hm : 0 < volume (Ioo (-π) π) * volume (Ioo (-π) π) := by
      rw [Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith [Real.pi_pos])).ne'
        (ENNReal.ofReal_pos.2 (by linarith [Real.pi_pos])).ne'
    exact hm.trans_le hpos
  · exact (lintegral_circle_riesz_eq_iff measurable_const measurable_strictCircleKernel
      measurable_const strictCircleKernel_periodic strictCircleKernel_even
      strictCircleKernel_strictAnti hfin).2 (Or.inl ⟨1, .rfl⟩)

/-- **Strict-inequality witness**: for mismatched shifted arcs `A = shiftedArc 0 (1/2)` and
`B = shiftedArc π (1/2)` with `g(x) = 2 + cos(x)`, the circle Riesz pairing is strictly smaller
than its rearranged counterpart. -/
theorem circle_riesz_strict_lt_witness :
    ∃ (f g h : ℝ → ℝ≥0∞),
      Measurable f ∧ Measurable g ∧ Measurable h ∧
      Function.Periodic g (2 * π) ∧ (∀ x, g (-x) = g x) ∧ StrictAntiOn g (Ioo 0 π) ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) <
        ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y :=
  ⟨_, strictCircleKernel, _,
    measurable_const.indicator (measurableSet_shiftedArc 0 (1 / 2)),
    measurable_strictCircleKernel,
    measurable_const.indicator (measurableSet_shiftedArc π (1 / 2)),
    strictCircleKernel_periodic, strictCircleKernel_even, strictCircleKernel_strictAnti,
    shiftedArc_strictCircleKernel_lt⟩

/-- **Non-vacuity witness (simultaneous shifted-arc equality)**: non-constant simultaneously
shifted arc indicators `f(x) = 1_{shiftedArc 1 (1/2)}(x)` and `h(y) = 1_{shiftedArc 1 1}(y)`
attain positive finite equality with `g(x) = 2 + cos(x)`. -/
theorem circle_riesz_eq_shift_witness :
    ∃ (f g h : ℝ → ℝ≥0∞) (z : ℝ),
      Measurable f ∧ Measurable g ∧ Measurable h ∧
      Function.Periodic g (2 * π) ∧ (∀ x, g (-x) = g x) ∧ StrictAntiOn g (Ioo 0 π) ∧
      (¬ ∃ c : ℝ≥0∞, f =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c) ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) < ∞ ∧
      f =ᵐ[volume.restrict (Ioo (-π) π)] (fun x ↦ periodicSymmDecreasingRearr f (x + z)) ∧
      h =ᵐ[volume.restrict (Ioo (-π) π)] (fun y ↦ periodicSymmDecreasingRearr h (y + z)) ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
        ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y := by
  let f : ℝ → ℝ≥0∞ := (shiftedArc 1 (1 / 2)).indicator 1
  let h : ℝ → ℝ≥0∞ := (shiftedArc 1 1).indicator 1
  have hf_m : Measurable f := measurable_const.indicator (measurableSet_shiftedArc 1 (1 / 2))
  have hh_m : Measurable h := measurable_const.indicator (measurableSet_shiftedArc 1 1)
  have hfin := lintegral_strictCircleKernel_lt_top f h (Set.indicator_le_self _ _)
    (Set.indicator_le_self _ _)
  have hf_shift : f =ᵐ[volume.restrict (Ioo (-π) π)]
      fun x ↦ periodicSymmDecreasingRearr f (x + 1) :=
    shiftedArc_indicator_ae_shift 1 (by norm_num) (by linarith [Real.pi_gt_three])
  have hh_shift : h =ᵐ[volume.restrict (Ioo (-π) π)]
      fun y ↦ periodicSymmDecreasingRearr h (y + 1) :=
    shiftedArc_indicator_ae_shift 1 zero_le_one (by linarith [Real.pi_gt_three])
  refine ⟨f, strictCircleKernel, h, 1, hf_m, measurable_strictCircleKernel, hh_m,
    strictCircleKernel_periodic, strictCircleKernel_even, strictCircleKernel_strictAnti,
    shiftedArc_not_ae_const 1 one_half_pos (by linarith [Real.pi_gt_three]),
    hfin, hf_shift, hh_shift, ?_⟩
  exact (lintegral_circle_riesz_eq_iff hf_m measurable_strictCircleKernel hh_m
    strictCircleKernel_periodic strictCircleKernel_even strictCircleKernel_strictAnti hfin).2
    (Or.inr (Or.inr ⟨1, hf_shift, hh_shift⟩))

/-- **Sharpness witness (necessity of `StrictAntiOn g (Ioo 0 π)`)**: for the constant kernel
`g ≡ 1` (antitone but not strictly antitone on `(0, π)`), mismatched shifted arcs
`A = shiftedArc 0 (1/2)` and `B = shiftedArc π (1/2)` attain finite equality without either
function being a.e. constant or sharing a simultaneous translate. -/
theorem circle_riesz_flat_kernel_counterexample :
    ∃ (f g h : ℝ → ℝ≥0∞),
      Measurable f ∧ Measurable g ∧ Measurable h ∧
      Function.Periodic g (2 * π) ∧ (∀ x, g (-x) = g x) ∧ AntitoneOn g (Ioo 0 π) ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) < ∞ ∧
      (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * g (x - y) * h y) =
        (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
          periodicSymmDecreasingRearr f x * g (x - y) * periodicSymmDecreasingRearr h y) ∧
      ¬ ((∃ c : ℝ≥0∞, f =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c) ∨
         (∃ c : ℝ≥0∞, h =ᵐ[volume.restrict (Ioo (-π) π)] fun _ ↦ c) ∨
         (∃ z : ℝ,
           f =ᵐ[volume.restrict (Ioo (-π) π)] (fun x ↦ periodicSymmDecreasingRearr f (x + z)) ∧
           h =ᵐ[volume.restrict (Ioo (-π) π)]
             (fun y ↦ periodicSymmDecreasingRearr h (y + z)))) := by
  let f : ℝ → ℝ≥0∞ := (shiftedArc 0 (1 / 2)).indicator 1
  let h : ℝ → ℝ≥0∞ := (shiftedArc π (1 / 2)).indicator 1
  have hf_m : Measurable f := measurable_const.indicator (measurableSet_shiftedArc 0 (1 / 2))
  have hh_m : Measurable h := measurable_const.indicator (measurableSet_shiftedArc π (1 / 2))
  have hL : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * (1 : ℝ≥0∞) * h y) =
      (∫⁻ x in Ioo (-π) π, f x) * ∫⁻ y in Ioo (-π) π, h y := by
    simp_rw [mul_one, lintegral_const_mul _ hh_m]; rw [lintegral_mul_const _ hf_m]
  have hR : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * (1 : ℝ≥0∞) * periodicSymmDecreasingRearr h y) =
      (∫⁻ x in Ioo (-π) π, periodicSymmDecreasingRearr f x) *
        ∫⁻ y in Ioo (-π) π, periodicSymmDecreasingRearr h y := by
    simp_rw [mul_one, lintegral_const_mul _ (measurable_periodicSymmDecreasingRearr h)]
    rw [lintegral_mul_const _ (measurable_periodicSymmDecreasingRearr f)]
  have heq : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * (1 : ℝ≥0∞) * h y) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        periodicSymmDecreasingRearr f x * (1 : ℝ≥0∞) * periodicSymmDecreasingRearr h y := by
    rw [hL, hR,
      (periodicSymmDecreasingRearr_equimeasurable_Ioo f).lintegral_eq
        (hf := (measurable_periodicSymmDecreasingRearr f).aemeasurable) (hg := hf_m.aemeasurable),
      (periodicSymmDecreasingRearr_equimeasurable_Ioo h).lintegral_eq
        (hf := (measurable_periodicSymmDecreasingRearr h).aemeasurable) (hg := hh_m.aemeasurable)]
  have hfin : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π, f x * (1 : ℝ≥0∞) * h y) < ∞ := by
    rw [hL, lintegral_indicator_one (measurableSet_shiftedArc 0 (1 / 2)),
      lintegral_indicator_one (measurableSet_shiftedArc π (1 / 2)),
      Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo,
      volume_shiftedArc_inter_Ioo 0 (by linarith [Real.pi_gt_three] : (1 / 2 : ℝ) ≤ π),
      volume_shiftedArc_inter_Ioo π (by linarith [Real.pi_gt_three] : (1 / 2 : ℝ) ≤ π)]
    norm_num
  refine ⟨f, fun _ ↦ 1, h, hf_m, measurable_const, hh_m, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ _ _ _ ↦ le_rfl, hfin, heq, fun hbad ↦ shiftedArc_strictCircleKernel_lt.ne ?_⟩
  exact (lintegral_circle_riesz_eq_iff hf_m measurable_strictCircleKernel hh_m
    strictCircleKernel_periodic strictCircleKernel_even strictCircleKernel_strictAnti
    (lintegral_strictCircleKernel_lt_top f h (Set.indicator_le_self _ _)
      (Set.indicator_le_self _ _))).2 hbad

end Witnesses

end MeasureTheory
