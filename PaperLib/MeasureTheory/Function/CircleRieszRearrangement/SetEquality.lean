module

public import PaperLib.MeasureTheory.Function.CircleRieszRearrangement.Inequality

import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Set-Level Auxiliary Theory for Circle Riesz Equality

This module provides periodic-lift and shifted-arc infrastructure, continuity of
circle convolutions, complement identities, and the strict-inequality case (`|A| < |B|`)
of the Burchard–Hajaiej set-level equality theorem for `circleRieszSet`.

## Main declarations

* `MeasureTheory.periodicLift`, `MeasureTheory.shiftedArc`
* `MeasureTheory.continuous_lintegral_inter_sub`
* `MeasureTheory.circleRieszSet_sdiff_toReal`
* `MeasureTheory.circleRieszSet_eq_case_lt`
-/

@[expose] public section

noncomputable section

open Filter Metric Real Set Topology
open scoped ENNReal symmDiff

namespace MeasureTheory

/-- If two `2 * π`-periodic functions agree almost everywhere on `Ioo (-π) π`,
they agree almost everywhere on `ℝ`. -/
theorem ae_eq_of_periodic_ae_eq_Ioo {u v : ℝ → ℝ≥0∞}
    (hu : Function.Periodic u (2 * π)) (hv : Function.Periodic v (2 * π))
    (hae : u =ᵐ[volume.restrict (Ioo (-π) π)] v) : u =ᵐ[volume] v := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hIoc_ae : u =ᵐ[volume.restrict (Ioc (-π) π)] v := by
    have hsub : {x | u x ≠ v x} ∩ Ioc (-π) π ⊆ ({x | u x ≠ v x} ∩ Ioo (-π) π) ∪ {π} := by
      intro x ⟨hne, hx⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hne, hx.1, hlt⟩
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet]
    refine measure_mono_null hsub (measure_union_null ?_ (measure_singleton π))
    rwa [Filter.EventuallyEq, ae_iff,
      Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet] at hae
  have hcover : {x : ℝ | u x ≠ v x} ⊆
      ⋃ k : ℤ, (fun y ↦ y + k • (2 * π)) '' ({y | u y ≠ v y} ∩ Ioc (-π) π) := by
    intro x hx
    refine mem_iUnion.2 ⟨toIocDiv hp (-π) x, toIocMod hp (-π) x, ⟨?_, ?_⟩, ?_⟩
    · intro heq; apply hx
      conv_lhs => rw [← toIocMod_add_toIocDiv_zsmul hp (-π) x]
      conv_rhs => rw [← toIocMod_add_toIocDiv_zsmul hp (-π) x]
      rw [hu.zsmul, hv.zsmul, heq]
    · simpa [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc hp (-π) x
    · exact toIocMod_add_toIocDiv_zsmul hp (-π) x
  rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_)
  have hnull : volume ({y | u y ≠ v y} ∩ Ioc (-π) π) = 0 := by
    rwa [Filter.EventuallyEq, ae_iff,
      Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet] at hIoc_ae
  have him : (fun y ↦ y + k • (2 * π)) '' ({y | u y ≠ v y} ∩ Ioc (-π) π) =
      (fun y ↦ y + -(k • (2 * π))) ⁻¹' ({y | u y ≠ v y} ∩ Ioc (-π) π) := by
    ext x; simp only [mem_image, mem_preimage]; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x + -(k • (2 * π)), hx, by ring⟩
  rw [him]
  exact ((measurePreserving_add_right volume (-(k • (2 * π)))).measure_preimage
    (s := {y | u y ≠ v y} ∩ Ioc (-π) π) (.of_null hnull)).trans hnull

/-- `circleRieszSet r A B` is always finite. -/
theorem circleRieszSet_ne_top (r : ℝ) (A B : Set ℝ) : circleRieszSet r A B ≠ ∞ := by
  have hle : circleRieszSet r A B ≤ volume (Ioo (-π) π) * volume (Ioo (-π) π) := by
    calc circleRieszSet r A B
        ≤ ∫⁻ _ in Ioo (-π) π, ∫⁻ _ in Ioo (-π) π, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioo fun x _ ↦
            setLIntegral_mono' measurableSet_Ioo fun y _ ↦ by
              by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> by_cases h : x - y ∈ circleArc r <;>
                simp [hx, hy, h]
      _ = volume (Ioo (-π) π) * volume (Ioo (-π) π) := by
          rw [setLIntegral_const, setLIntegral_const]; simp [mul_comm]
  have hV_ne : volume (Ioo (-π) π) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hV_ne hV_ne) hle

private lemma circleRieszSet_le_add_of_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ π) (A B : Set ℝ) :
    circleRieszSet r₂ A B ≤ circleRieszSet r₁ A B + ENNReal.ofReal (4 * π * (r₂ - r₁)) := by
  have hdiff_in : (circleArc r₂ \ circleArc r₁) ∩ Ioo (-π) π = Ioo (-r₂) r₂ \ Ioo (-r₁) r₁ := by
    rw [inter_sdiff_distrib_right, circleArc_inter_Ioo hr₂, circleArc_inter_Ioo (hr₁₂.trans hr₂)]
  have hvol_diff : volume ((circleArc r₂ \ circleArc r₁) ∩ Ioo (-π) π) =
      ENNReal.ofReal (2 * (r₂ - r₁)) := by
    have hsub : Ioo (-r₁) r₁ ⊆ Ioo (-r₂) r₂ := Ioo_subset_Ioo (by linarith) (by linarith)
    rw [hdiff_in, measure_sdiff hsub measurableSet_Ioo.nullMeasurableSet
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top), Real.volume_Ioo, Real.volume_Ioo,
      show r₂ - -r₂ = 2 * r₂ by ring, show r₁ - -r₁ = 2 * r₁ by ring,
      ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring
  have hind_diff : ∀ x : ℝ, (∫⁻ y in Ioo (-π) π,
      (circleArc r₂ \ circleArc r₁).indicator (1 : ℝ → ℝ≥0∞) (x - y)) =
      ENNReal.ofReal (2 * (r₂ - r₁)) := fun x ↦ by
    have hper : Function.Periodic
        (fun u ↦ (circleArc r₂ \ circleArc r₁).indicator (1 : ℝ → ℝ≥0∞) u) (2 * π) := by
      intro u
      have hm : u + 2 * π ∈ circleArc r₂ \ circleArc r₁ ↔ u ∈ circleArc r₂ \ circleArc r₁ := by
        simp only [Set.mem_sdiff, circleArc_add_two_pi]
      by_cases hu : u ∈ circleArc r₂ \ circleArc r₁
      · simp only [Set.indicator_of_mem (hm.2 hu), Set.indicator_of_mem hu, Pi.one_apply]
      · simp only [Set.indicator_of_notMem (mt hm.1 hu), Set.indicator_of_notMem hu]
    have hneg : ∀ y : ℝ, (circleArc r₂ \ circleArc r₁).indicator (1 : ℝ → ℝ≥0∞) (x - y) =
        (circleArc r₂ \ circleArc r₁).indicator 1 (y - x) := fun y ↦ by
      have hm : x - y ∈ circleArc r₂ \ circleArc r₁ ↔ y - x ∈ circleArc r₂ \ circleArc r₁ := by
        rw [show x - y = -(y - x) by ring]
        simp only [Set.mem_sdiff, mem_circleArc_neg_iff]
      by_cases hy : y - x ∈ circleArc r₂ \ circleArc r₁
      · simp only [Set.indicator_of_mem (hm.2 hy), Set.indicator_of_mem hy, Pi.one_apply]
      · simp only [Set.indicator_of_notMem (mt hm.1 hy), Set.indicator_of_notMem hy]
    simp_rw [hneg]
    rw [show (fun y ↦ (circleArc r₂ \ circleArc r₁).indicator (1 : ℝ → ℝ≥0∞) (y - x)) =
        fun y ↦ (circleArc r₂ \ circleArc r₁).indicator 1 (y + (-x)) from funext fun y ↦ by ring_nf,
      lintegral_Ioo_add_of_periodic hper (-x),
      lintegral_indicator_one ((measurableSet_circleArc r₂).diff (measurableSet_circleArc r₁)),
      Measure.restrict_apply' measurableSet_Ioo, hvol_diff]
  calc circleRieszSet r₂ A B
      ≤ ∫⁻ x in Ioo (-π) π,
          ((∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) x *
            (circleArc r₁).indicator 1 (x - y) * B.indicator 1 y) +
          ∫⁻ y in Ioo (-π) π, (circleArc r₂ \ circleArc r₁).indicator (1 : ℝ → ℝ≥0∞) (x - y)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun x _ ↦ ?_
        have hmx : Measurable fun y ↦
            (circleArc r₂ \ circleArc r₁).indicator (1 : ℝ → ℝ≥0∞) (x - y) :=
          (measurable_const.indicator ((measurableSet_circleArc r₂).diff
            (measurableSet_circleArc r₁))).comp (measurable_const.sub measurable_id)
        rw [← lintegral_add_right _ hmx]
        refine setLIntegral_mono' measurableSet_Ioo fun y _ ↦ ?_
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> by_cases h1 : x - y ∈ circleArc r₁ <;>
          by_cases h2 : x - y ∈ circleArc r₂ <;> simp [hx, hy, h1, h2]
    _ = circleRieszSet r₁ A B + ENNReal.ofReal (4 * π * (r₂ - r₁)) := by
        simp_rw [hind_diff]
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
          show π - -π = 2 * π by ring, ← ENNReal.ofReal_mul (by linarith)]
        congr 2; ring

/-- The map `r ↦ (circleRieszSet r A B).toReal` is continuous on `Icc 0 π`. -/
theorem continuousOn_circleRieszSet (A B : Set ℝ) :
    ContinuousOn (fun r ↦ (circleRieszSet r A B).toReal) (Icc 0 π) := by
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  refine ⟨ε / (4 * π + 1), div_pos hε (by linarith [Real.pi_pos]), fun r' hr' hdr ↦ ?_⟩
  rw [Real.dist_eq] at hdr ⊢
  have hle_diff : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π →
      (circleRieszSet b A B).toReal - (circleRieszSet a A B).toReal ≤ 4 * π * (b - a) :=
    fun {a b} ha hab hb ↦ by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨circleRieszSet_ne_top a A B, ENNReal.ofReal_ne_top⟩)
        (circleRieszSet_le_add_of_le ha hab hb A B)
      rw [ENNReal.toReal_add (circleRieszSet_ne_top a A B) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 hab))] at h1
      linarith
  have habs : |(circleRieszSet r' A B).toReal - (circleRieszSet r A B).toReal| ≤
      4 * π * |r' - r| := by
    rcases le_total r r' with hrr | hrr
    · have h0 : (circleRieszSet r A B).toReal ≤ (circleRieszSet r' A B).toReal :=
        ENNReal.toReal_mono (circleRieszSet_ne_top r' A B)
          (circleRieszSet_mono hrr Subset.rfl Subset.rfl)
      rw [abs_of_nonneg (sub_nonneg.2 h0), abs_of_nonneg (sub_nonneg.2 hrr)]
      exact hle_diff hr.1 hrr hr'.2
    · have h0 : (circleRieszSet r' A B).toReal ≤ (circleRieszSet r A B).toReal :=
        ENNReal.toReal_mono (circleRieszSet_ne_top r A B)
          (circleRieszSet_mono hrr Subset.rfl Subset.rfl)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h0), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hrr)]
      exact hle_diff hr'.1 hrr hr.2
  have hpi : 4 * π * |r' - r| ≤ 4 * π * (ε / (4 * π + 1)) :=
    mul_le_mul_of_nonneg_left hdr.le (by positivity)
  have hlt : 4 * π * (ε / (4 * π + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith [Real.pi_pos])]
    nlinarith [Real.pi_pos]
  exact habs.trans_lt (hpi.trans_lt hlt)

/-- `2 * π`-periodic extension of `A ∩ Ioc (-π) π`. -/
def periodicLift (A : Set ℝ) : Set ℝ :=
  ⋃ k : ℤ, (fun y : ℝ ↦ y - k • (2 * π)) ⁻¹' (A ∩ Ioc (-π) π)

/-- Definitional unfolding of `MeasureTheory.periodicLift`. -/
theorem periodicLift_def (A : Set ℝ) :
    periodicLift A = ⋃ k : ℤ, (fun y : ℝ ↦ y - k • (2 * π)) ⁻¹' (A ∩ Ioc (-π) π) := rfl

/-- Membership characterization for `MeasureTheory.periodicLift`. -/
@[simp] theorem mem_periodicLift {A : Set ℝ} {x : ℝ} :
    x ∈ periodicLift A ↔ ∃ k : ℤ, x - k • (2 * π) ∈ A ∩ Ioc (-π) π := by
  simp only [periodicLift, mem_iUnion, mem_preimage]

/-- `periodicLift A` is measurable whenever `A` is measurable. -/
theorem measurableSet_periodicLift {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (periodicLift A) :=
  MeasurableSet.iUnion fun _ ↦ (hA.inter measurableSet_Ioc).preimage (measurable_id.sub_const _)

/-- Periodicity of membership in `periodicLift A`. -/
theorem periodicLift_add_two_pi (A : Set ℝ) (x : ℝ) :
    x + 2 * π ∈ periodicLift A ↔ x ∈ periodicLift A := by
  simp only [periodicLift, mem_iUnion, mem_preimage, zsmul_eq_mul]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩
    rwa [show x - ((k - 1 : ℤ) : ℝ) * (2 * π) = x + 2 * π - (k : ℝ) * (2 * π) by push_cast; ring]
  · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩
    rwa [show x + 2 * π - ((k + 1 : ℤ) : ℝ) * (2 * π) = x - (k : ℝ) * (2 * π) by push_cast; ring]

/-- The indicator of `periodicLift A` is `2 * π`-periodic. -/
theorem periodicLift_periodic_indicator (A : Set ℝ) :
    Function.Periodic ((periodicLift A).indicator (1 : ℝ → ℝ≥0∞)) (2 * π) := fun x ↦ by
  by_cases hx : x ∈ periodicLift A
  · simp [Set.indicator_of_mem ((periodicLift_add_two_pi A x).2 hx), Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem (mt (periodicLift_add_two_pi A x).1 hx),
      Set.indicator_of_notMem hx]

/-- On `Ioo (-π) π`, `periodicLift A` agrees with `A`. -/
theorem periodicLift_inter_Ioo (A : Set ℝ) :
    periodicLift A ∩ Ioo (-π) π = A ∩ Ioo (-π) π := by
  ext x; simp only [mem_inter_iff, periodicLift, mem_iUnion, mem_preimage, zsmul_eq_mul]
  constructor
  · rintro ⟨⟨k, hk, hI⟩, hx⟩
    have h1 : (-1 : ℝ) < k := by
      have : -2 * π < (k : ℝ) * (2 * π) := by linarith [hx.1, hI.2]
      nlinarith [Real.pi_pos]
    have h2 : (k : ℝ) < 1 := by
      have : (k : ℝ) * (2 * π) < 2 * π := by linarith [hx.2, hI.1]
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    subst hk0; simp only [Int.cast_zero, zero_mul, sub_zero] at hk; exact ⟨hk, hx⟩
  · rintro ⟨hxA, hx⟩; exact ⟨⟨0, by simp [hxA, hx.1, hx.2.le]⟩, hx⟩

/-- Membership equivalence for `periodicLift A` on `Ioo (-π) π`. -/
theorem mem_periodicLift_iff_of_mem_Ioo {A : Set ℝ} {x : ℝ} (hx : x ∈ Ioo (-π) π) :
    x ∈ periodicLift A ↔ x ∈ A := by
  have h := Set.ext_iff.1 (periodicLift_inter_Ioo A) x
  simpa [hx] using h

/-- Translation invariance of the measure of `periodicLift A` on any `2 * π`-period. -/
theorem volume_periodicLift_inter_preimage {A : Set ℝ} (hA : MeasurableSet A) (c : ℝ) :
    volume (periodicLift A ∩ (fun y ↦ y + c) ⁻¹' Ioo (-π) π) = volume (A ∩ Ioo (-π) π) := by
  have hL := measurableSet_periodicLift hA
  have hS : MeasurableSet (periodicLift A ∩ (fun y ↦ y + c) ⁻¹' Ioo (-π) π) :=
    hL.inter (measurableSet_Ioo.preimage (measurable_add_const c))
  have hp : ((fun y ↦ y + (-c)) ⁻¹' (periodicLift A ∩ (fun y ↦ y + c) ⁻¹' Ioo (-π) π)) =
      (fun y ↦ y + (-c)) ⁻¹' periodicLift A ∩ Ioo (-π) π := by
    ext y; simp
  rw [← (measurePreserving_add_right volume (-c)).measure_preimage hS.nullMeasurableSet,
    hp, ← Measure.restrict_apply' measurableSet_Ioo,
    ← lintegral_indicator_one (hL.preimage (measurable_add_const (-c)))]
  have hind : ∀ y, ((fun u ↦ u + (-c)) ⁻¹' periodicLift A).indicator (1 : ℝ → ℝ≥0∞) y =
      (periodicLift A).indicator 1 (y + (-c)) := fun y ↦ by
    by_cases hy : y + (-c) ∈ periodicLift A <;> simp [Set.indicator, hy]
  simp_rw [hind, lintegral_Ioo_add_of_periodic (periodicLift_periodic_indicator A) (-c),
    lintegral_indicator_one hL, Measure.restrict_apply' measurableSet_Ioo,
    periodicLift_inter_Ioo]

/-- Simultaneous periodic translation preserves `circleRieszSet`. -/
theorem circleRieszSet_shift (A B : Set ℝ) (c r : ℝ) :
    circleRieszSet r ((fun x ↦ x + c) ⁻¹' periodicLift A) ((fun y ↦ y + c) ⁻¹' periodicLift B) =
      circleRieszSet r A B := by
  have h1 : ∀ (X : Set ℝ) (x : ℝ), ((fun u ↦ u + c) ⁻¹' periodicLift X).indicator
      (1 : ℝ → ℝ≥0∞) x = (periodicLift X).indicator 1 (x + c) := fun X x ↦ by
    by_cases hx : x + c ∈ periodicLift X <;> simp [Set.indicator, hx]
  have hper_x : Function.Periodic (fun x ↦ ∫⁻ y in Ioo (-π) π,
      (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) *
        (periodicLift B).indicator 1 y) (2 * π) := fun x ↦
    lintegral_congr fun y ↦ by
      have hA_p := periodicLift_periodic_indicator A x
      have hC_p : (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x + 2 * π - y) =
          (circleArc r).indicator 1 (x - y) := by
        rw [show x + 2 * π - y = (x - y) + 2 * π by ring]
        by_cases hm : x - y ∈ circleArc r
        · simp [Set.indicator_of_mem ((circleArc_add_two_pi r (x - y)).2 hm),
            Set.indicator_of_mem hm]
        · simp [Set.indicator_of_notMem (mt (circleArc_add_two_pi r (x - y)).1 hm),
            Set.indicator_of_notMem hm]
      change (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) (x + 2 * π) *
          (circleArc r).indicator 1 (x + 2 * π - y) * _ = _
      rw [hA_p, hC_p]
  have hLHS : circleRieszSet r ((fun x ↦ x + c) ⁻¹' periodicLift A)
      ((fun y ↦ y + c) ⁻¹' periodicLift B) =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) (x + c) *
          (circleArc r).indicator 1 (x - y) * (periodicLift B).indicator 1 (y + c) := by
    simp only [circleRieszSet_def, h1]
  have hRHS : circleRieszSet r A B =
      ∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
        (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) *
          (periodicLift B).indicator 1 y := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hxI : (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) x = A.indicator 1 x := by
      by_cases hxA : x ∈ A
      · simp [Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hx).2 hxA),
          Set.indicator_of_mem hxA]
      · simp [Set.indicator_of_notMem (mt (mem_periodicLift_iff_of_mem_Ioo hx).1 hxA),
          Set.indicator_of_notMem hxA]
    have hyI : (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y = B.indicator 1 y := by
      by_cases hyB : y ∈ B
      · simp [Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hy).2 hyB),
          Set.indicator_of_mem hyB]
      · simp [Set.indicator_of_notMem (mt (mem_periodicLift_iff_of_mem_Ioo hy).1 hyB),
          Set.indicator_of_notMem hyB]
    rw [hxI, hyI]
  rw [hLHS, hRHS]
  have hy_shift : ∀ x : ℝ, (∫⁻ y in Ioo (-π) π,
      (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) (x + c) *
        (circleArc r).indicator 1 (x - y) * (periodicLift B).indicator 1 (y + c)) =
      ∫⁻ y in Ioo (-π) π, (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) (x + c) *
        (circleArc r).indicator 1 (x + c - y) * (periodicLift B).indicator 1 y := fun x ↦ by
    have hper_y : Function.Periodic (fun y ↦ (periodicLift A).indicator (1 : ℝ → ℝ≥0∞) (x + c) *
        (circleArc r).indicator 1 (x + c - y) * (periodicLift B).indicator 1 y) (2 * π) :=
      fun y ↦ by
        have hm_iff : x + c - (y + 2 * π) ∈ circleArc r ↔ x + c - y ∈ circleArc r := by
          have h := circleArc_add_two_pi r (x + c - (y + 2 * π))
          rw [show x + c - (y + 2 * π) + 2 * π = x + c - y by ring] at h
          exact h.symm
        have hC_p : (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x + c - (y + 2 * π)) =
            (circleArc r).indicator 1 (x + c - y) := by
          by_cases hm : x + c - y ∈ circleArc r
          · simp [Set.indicator_of_mem (hm_iff.2 hm), Set.indicator_of_mem hm]
          · simp [Set.indicator_of_notMem (mt hm_iff.1 hm), Set.indicator_of_notMem hm]
        change _ * (circleArc r).indicator 1 (x + c - (y + 2 * π)) *
            (periodicLift B).indicator 1 (y + 2 * π) = _
        rw [hC_p, periodicLift_periodic_indicator B y]
    simpa only [show ∀ y : ℝ, x + c - (y + c) = x - y from fun y ↦ by ring] using
      lintegral_Ioo_add_of_periodic hper_y c
  simp_rw [hy_shift]; exact lintegral_Ioo_add_of_periodic hper_x c

/-- Shifted periodic circle arc `{x | x + z ∈ circleArc r}`. -/
def shiftedArc (z r : ℝ) : Set ℝ := (fun x ↦ x + z) ⁻¹' circleArc r

/-- Definitional unfolding of `MeasureTheory.shiftedArc`. -/
theorem shiftedArc_def (z r : ℝ) : shiftedArc z r = (fun x ↦ x + z) ⁻¹' circleArc r := rfl

/-- Membership characterization for `MeasureTheory.shiftedArc`. -/
@[simp] theorem mem_shiftedArc {z r x : ℝ} : x ∈ shiftedArc z r ↔ x + z ∈ circleArc r := Iff.rfl

/-- `shiftedArc z r` is measurable. -/
theorem measurableSet_shiftedArc (z r : ℝ) : MeasurableSet (shiftedArc z r) :=
  (measurableSet_circleArc r).preimage (measurable_id.add_const z)

/-- `shiftedArc z r` is `2 * π`-periodic. -/
theorem shiftedArc_add_two_pi (z r x : ℝ) :
    x + 2 * π ∈ shiftedArc z r ↔ x ∈ shiftedArc z r := by
  simp only [shiftedArc, mem_preimage, show x + 2 * π + z = (x + z) + 2 * π by ring,
    circleArc_add_two_pi]

/-- Measure of `shiftedArc z r ∩ Ioo (-π) π` for `r ≤ π`. -/
theorem volume_shiftedArc_inter_Ioo (z : ℝ) {r : ℝ} (hrπ : r ≤ π) :
    volume (shiftedArc z r ∩ Ioo (-π) π) = ENNReal.ofReal (2 * r) := by
  have hper : Function.Periodic ((shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞)) (2 * π) := fun x ↦ by
    by_cases hx : x ∈ shiftedArc z r
    · simp [Set.indicator_of_mem ((shiftedArc_add_two_pi z r x).2 hx), Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem (mt (shiftedArc_add_two_pi z r x).1 hx),
        Set.indicator_of_notMem hx]
  rw [← Measure.restrict_apply' measurableSet_Ioo,
    ← lintegral_indicator_one (measurableSet_shiftedArc z r),
    ← lintegral_Ioo_add_of_periodic hper (-z)]
  have hind : ∀ x, (shiftedArc z r).indicator (1 : ℝ → ℝ≥0∞) (x + (-z)) =
      (circleArc r).indicator 1 x := fun x ↦ by
    simp [shiftedArc, Set.indicator]
  simp_rw [hind, lintegral_indicator_one (measurableSet_circleArc r),
    Measure.restrict_apply' measurableSet_Ioo, circleArc_inter_Ioo hrπ, Real.volume_Ioo]
  congr 1; ring

/-- Continuity of the circle intersection measure
`z ↦ volume {y ∈ Ioo (-π) π | y ∈ A ∧ z - y ∈ S}`. -/
theorem continuous_lintegral_inter_sub (A : Set ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    Continuous fun z : ℝ ↦
      (∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) y * S.indicator 1 (z - y)).toReal := by
  rw [continuous_iff_continuousAt]; intro z₀
  let S₀ : Set ℝ := S ∩ Ioo (z₀ - 2 * π) (z₀ + 2 * π)
  let Ψ : ℝ → C(ℝ, ℝ) := fun z ↦ ⟨fun y ↦ z - y, by fun_prop⟩
  have hΨ : Continuous Ψ := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous (fun p : ℝ × ℝ ↦ p.1 - p.2) by fun_prop)
  have hS₀_m : NullMeasurableSet S₀ volume := (hS.inter measurableSet_Ioo).nullMeasurableSet
  have hS₀_fin : volume S₀ ≠ ∞ := ne_top_of_le_ne_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
  have hT_tend : Tendsto (fun z ↦ (volume ((Ψ z ⁻¹' S₀) ∆ (Ψ z₀ ⁻¹' S₀))).toReal) (𝓝 z₀) (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_measure_symmDiff_preimage_nhds_zero (hΨ.tendsto z₀)
        (.of_forall (Measure.measurePreserving_sub_left volume))
        (Measure.measurePreserving_sub_left volume z₀) hS₀_m hS₀_fin)
  have hbound : ∀ᶠ z in 𝓝 z₀,
      ‖(∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) y * S.indicator 1 (z - y)).toReal -
        (∫⁻ y in Ioo (-π) π, A.indicator 1 y * S.indicator 1 (z₀ - y)).toReal‖ ≤
      (volume ((Ψ z ⁻¹' S₀) ∆ (Ψ z₀ ⁻¹' S₀))).toReal := by
    filter_upwards [Ioo_mem_nhds (by linarith [Real.pi_pos] : z₀ - π < z₀)
      (by linarith [Real.pi_pos] : z₀ < z₀ + π)] with z hz
    let D := (Ψ z ⁻¹' S₀) ∆ (Ψ z₀ ⁻¹' S₀)
    have hfin : ∀ w : ℝ, (∫⁻ y in Ioo (-π) π,
        A.indicator (1 : ℝ → ℝ≥0∞) y * S.indicator 1 (w - y)) < ∞ := fun w ↦ by
      calc (∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) y * S.indicator 1 (w - y))
          ≤ ∫⁻ _ in Ioo (-π) π, (1 : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioo fun y _ ↦ by
              by_cases ha : y ∈ A <;> by_cases hs : w - y ∈ S <;> simp [ha, hs]
        _ < ∞ := by rw [setLIntegral_const, Real.volume_Ioo]; simp
    have hD_fin : volume D ≠ ∞ := by
      have hsub : D ⊆ (Ψ z ⁻¹' S₀) ∪ (Ψ z₀ ⁻¹' S₀) := symmDiff_subset_union
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
      · rw [show Ψ z ⁻¹' S₀ = (fun y ↦ z - y) ⁻¹' S₀ from rfl,
          (Measure.measurePreserving_sub_left volume z).measure_preimage hS₀_m]
        exact hS₀_fin
      · rw [show Ψ z₀ ⁻¹' S₀ = (fun y ↦ z₀ - y) ⁻¹' S₀ from rfl,
          (Measure.measurePreserving_sub_left volume z₀).measure_preimage hS₀_m]
        exact hS₀_fin
    have hpt : ∀ w₁ w₂ : ℝ, w₁ ∈ Ioo (z₀ - π) (z₀ + π) → w₂ ∈ Ioo (z₀ - π) (z₀ + π) →
        (∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) y * S.indicator 1 (w₁ - y)) ≤
        (∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) y * S.indicator 1 (w₂ - y)) +
          volume ((Ψ w₁ ⁻¹' S₀) ∆ (Ψ w₂ ⁻¹' S₀)) := fun w₁ w₂ hw₁ hw₂ ↦ by
      have h1 : (∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) y * S.indicator 1 (w₁ - y)) ≤
          ∫⁻ y in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) y * S.indicator 1 (w₂ - y) +
            ((Ψ w₁ ⁻¹' S₀) ∆ (Ψ w₂ ⁻¹' S₀)).indicator 1 y := by
        refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
        have hm1 : w₁ - y ∈ Ioo (z₀ - 2 * π) (z₀ + 2 * π) :=
          ⟨by linarith [hw₁.1, hy.2], by linarith [hw₁.2, hy.1]⟩
        have hm2 : w₂ - y ∈ Ioo (z₀ - 2 * π) (z₀ + 2 * π) :=
          ⟨by linarith [hw₂.1, hy.2], by linarith [hw₂.2, hy.1]⟩
        by_cases ha : y ∈ A <;> by_cases hs1 : w₁ - y ∈ S <;> by_cases hs2 : w₂ - y ∈ S
        · simp [ha, hs1, hs2]
        · have hmem : y ∈ (Ψ w₁ ⁻¹' S₀) ∆ (Ψ w₂ ⁻¹' S₀) := Or.inl ⟨⟨hs1, hm1⟩, fun h ↦ hs2 h.1⟩
          simp [ha, hs1, hs2, hmem]
        · simp [ha, hs1, hs2]
        · simp [ha, hs1, hs2]
        · simp [ha, hs1, hs2]
        · simp [ha, hs1, hs2]
        · simp [ha, hs1, hs2]
        · simp [ha, hs1, hs2]
      refine h1.trans ?_
      have hDm' : MeasurableSet ((Ψ w₁ ⁻¹' S₀) ∆ (Ψ w₂ ⁻¹' S₀)) :=
        ((hS.inter measurableSet_Ioo).preimage (measurable_const.sub measurable_id)).symmDiff
          ((hS.inter measurableSet_Ioo).preimage (measurable_const.sub measurable_id))
      have hDm_fn : Measurable (((Ψ w₁ ⁻¹' S₀) ∆ (Ψ w₂ ⁻¹' S₀)).indicator (1 : ℝ → ℝ≥0∞)) :=
        measurable_const.indicator hDm'
      rw [lintegral_add_right _ hDm_fn, lintegral_indicator_one hDm',
        Measure.restrict_apply' measurableSet_Ioo]
      exact add_le_add le_rfl (measure_mono inter_subset_left)
    have hz₀I : z₀ ∈ Ioo (z₀ - π) (z₀ + π) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hfin z₀).ne, hD_fin⟩)
      (hpt z z₀ hz hz₀I)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hfin z).ne,
      by rwa [symmDiff_comm]⟩) (hpt z₀ z hz₀I hz)
    rw [ENNReal.toReal_add (hfin z₀).ne hD_fin] at h1
    rw [symmDiff_comm, ENNReal.toReal_add (hfin z).ne hD_fin] at h2
    rw [Real.norm_eq_abs, abs_sub_le_iff]; constructor <;> linarith
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' hbound (by simpa using hT_tend))

/-- Integral of `(circleArc r).indicator 1 (x - y)` over `Ioo (-π) π` is `2 * r`. -/
theorem lintegral_circleArc_sub {r : ℝ} (hrπ : r ≤ π) (x : ℝ) :
    (∫⁻ y in Ioo (-π) π, (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x - y)) =
      ENNReal.ofReal (2 * r) := by
  have hper : Function.Periodic ((circleArc r).indicator (1 : ℝ → ℝ≥0∞)) (2 * π) := fun u ↦ by
    by_cases hu : u ∈ circleArc r
    · simp [Set.indicator_of_mem ((circleArc_add_two_pi r u).2 hu), Set.indicator_of_mem hu]
    · simp [Set.indicator_of_notMem (mt (circleArc_add_two_pi r u).1 hu),
        Set.indicator_of_notMem hu]
  have hneg : ∀ y : ℝ, (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x - y) =
      (circleArc r).indicator 1 (y + (-x)) := fun y ↦ by
    have hm : x - y ∈ circleArc r ↔ y + (-x) ∈ circleArc r := by
      rw [show x - y = -(y + (-x)) by ring]; exact mem_circleArc_neg_iff
    by_cases hy : y + (-x) ∈ circleArc r
    · simp [Set.indicator_of_mem (hm.2 hy), Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem (mt hm.1 hy), Set.indicator_of_notMem hy]
  simp_rw [hneg]
  rw [lintegral_Ioo_add_of_periodic hper (-x), lintegral_indicator_one (measurableSet_circleArc r),
    Measure.restrict_apply' measurableSet_Ioo, circleArc_inter_Ioo hrπ, Real.volume_Ioo]
  congr 1; ring

/-- Right marginal evaluation `circleRieszSet r A (Ioo (-π) π)`. -/
theorem circleRieszSet_right_full {r : ℝ} (hrπ : r ≤ π)
    {A : Set ℝ} (hA : MeasurableSet A) :
    circleRieszSet r A (Ioo (-π) π) = ENNReal.ofReal (2 * r) * volume (A ∩ Ioo (-π) π) := by
  simp only [circleRieszSet_def]
  have h1 : ∀ x ∈ Ioo (-π) π, (∫⁻ y in Ioo (-π) π,
      A.indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) *
        (Ioo (-π) π).indicator 1 y) =
      A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (2 * r) := fun x _ ↦ by
    have hm : Measurable (fun y ↦ (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x - y)) :=
      (measurable_const.indicator (measurableSet_circleArc r)).comp
        (measurable_const.sub measurable_id)
    rw [setLIntegral_congr_fun measurableSet_Ioo
        (g := fun y ↦ A.indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y))
        (fun y hy ↦ by simp [Set.indicator_of_mem hy]),
      lintegral_const_mul _ hm, lintegral_circleArc_sub hrπ x]
  rw [setLIntegral_congr_fun measurableSet_Ioo h1,
    lintegral_mul_const (f := A.indicator (1 : ℝ → ℝ≥0∞)) _ (measurable_const.indicator hA),
    lintegral_indicator_one hA, Measure.restrict_apply' measurableSet_Ioo, mul_comm]

/-- Symmetry of `circleRieszSet` in its set arguments. -/
theorem circleRieszSet_comm (r : ℝ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    circleRieszSet r A B = circleRieszSet r B A := by
  simp only [circleRieszSet_def]
  have hm : Measurable fun p : ℝ × ℝ ↦ A.indicator (1 : ℝ → ℝ≥0∞) p.1 *
      (circleArc r).indicator 1 (p.1 - p.2) * B.indicator 1 p.2 :=
    ((measurable_const.indicator hA).comp measurable_fst |>.mul
      ((measurable_const.indicator (measurableSet_circleArc r)).comp
        (measurable_fst.sub measurable_snd))).mul
      ((measurable_const.indicator hB).comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦
    setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  have hcm : x - y ∈ circleArc r ↔ y - x ∈ circleArc r := by
    rw [show x - y = -(y - x) by ring]; exact mem_circleArc_neg_iff
  by_cases hxy : y - x ∈ circleArc r
  · simp [Set.indicator_of_mem (hcm.2 hxy), Set.indicator_of_mem hxy]; ring
  · simp [Set.indicator_of_notMem (mt hcm.1 hxy), Set.indicator_of_notMem hxy]

/-- Left marginal evaluation `circleRieszSet r (Ioo (-π) π) B`. -/
theorem circleRieszSet_left_full {r : ℝ} (hrπ : r ≤ π)
    {B : Set ℝ} (hB : MeasurableSet B) :
    circleRieszSet r (Ioo (-π) π) B = ENNReal.ofReal (2 * r) * volume (B ∩ Ioo (-π) π) := by
  rw [circleRieszSet_comm r measurableSet_Ioo hB, circleRieszSet_right_full hrπ hB]

/-- Complement identity for `circleRieszSet` on `Ioo (-π) π`. -/
theorem circleRieszSet_sdiff_toReal {r : ℝ} (hr : 0 ≤ r) (hrπ : r ≤ π)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (circleRieszSet r (Ioo (-π) π \ A) (Ioo (-π) π \ B)).toReal =
      (circleRieszSet r A B).toReal +
        2 * r * (2 * π - (volume (A ∩ Ioo (-π) π)).toReal - (volume (B ∩ Ioo (-π) π)).toReal) := by
  let A' := Ioo (-π) π \ A
  let B' := Ioo (-π) π \ B
  have hA' : MeasurableSet A' := measurableSet_Ioo.diff hA
  have hB' : MeasurableSet B' := measurableSet_Ioo.diff hB
  have hsplit : ∀ {X Y Z : Set ℝ}, MeasurableSet X → MeasurableSet Y → MeasurableSet Z →
      (∀ w ∈ Ioo (-π) π, X.indicator (1 : ℝ → ℝ≥0∞) w + Y.indicator 1 w = 1) →
      circleRieszSet r X Z + circleRieszSet r Y Z = circleRieszSet r (Ioo (-π) π) Z :=
    fun {X Y Z} hX hY hZ hsum ↦ by
      simp only [circleRieszSet_def]
      have hm : ∀ (W : Set ℝ), MeasurableSet W → Measurable fun x ↦ ∫⁻ y in Ioo (-π) π,
          W.indicator (1 : ℝ → ℝ≥0∞) x * (circleArc r).indicator 1 (x - y) * Z.indicator 1 y :=
        fun W hW ↦ Measurable.lintegral_prod_right' (((measurable_const.indicator hW).comp
          measurable_fst |>.mul ((measurable_const.indicator (measurableSet_circleArc r)).comp
          (measurable_fst.sub measurable_snd))).mul ((measurable_const.indicator hZ).comp
          measurable_snd))
      rw [← lintegral_add_left (hm X hX)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hm_y : ∀ (W : Set ℝ), Measurable fun y ↦ W.indicator (1 : ℝ → ℝ≥0∞) x *
          (circleArc r).indicator 1 (x - y) * Z.indicator 1 y := fun W ↦
        (measurable_const.mul ((measurable_const.indicator (measurableSet_circleArc r)).comp
          (measurable_const.sub measurable_id))).mul (measurable_const.indicator hZ)
      rw [← lintegral_add_left (hm_y X)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      have hs := hsum x hx
      rw [Set.indicator_of_mem hx, Pi.one_apply, ← add_mul, ← add_mul, hs, one_mul]
  have h1 : circleRieszSet r A' B' + circleRieszSet r A B' = circleRieszSet r (Ioo (-π) π) B' :=
    hsplit hA' hA hB' fun x hx ↦ by by_cases h : x ∈ A <;> simp [A', hx, h]
  have h2 : circleRieszSet r A B' + circleRieszSet r A B = circleRieszSet r A (Ioo (-π) π) := by
    rw [circleRieszSet_comm r hA hB', circleRieszSet_comm r hA hB,
      circleRieszSet_comm r hA measurableSet_Ioo]
    exact hsplit hB' hB hA fun y hy ↦ by by_cases h : y ∈ B <;> simp [B', hy, h]
  have h1R := congrArg ENNReal.toReal h1
  have h2R := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add (circleRieszSet_ne_top r A' B') (circleRieszSet_ne_top r A B'),
    circleRieszSet_left_full hrπ hB', ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    at h1R
  rw [ENNReal.toReal_add (circleRieszSet_ne_top r A B') (circleRieszSet_ne_top r A B),
    circleRieszSet_right_full hrπ hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    at h2R
  have hV_top : volume (Ioo (-π) π) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hB'v : (volume (B' ∩ Ioo (-π) π)).toReal = 2 * π - (volume (B ∩ Ioo (-π) π)).toReal := by
    have hu : (B' ∩ Ioo (-π) π) ∪ (B ∩ Ioo (-π) π) = Ioo (-π) π := by
      ext y; simp only [mem_union, mem_inter_iff, Set.mem_sdiff, B']; tauto
    have hd : Disjoint (B' ∩ Ioo (-π) π) (B ∩ Ioo (-π) π) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; exact hy1.1.2 hy2.1
    have hm := measure_union (μ := volume) hd (hB.inter measurableSet_Ioo)
    rw [hu, Real.volume_Ioo, show π - -π = 2 * π by ring] at hm
    have hmR := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right)),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hmR
    linarith
  rw [hB'v] at h1R; linarith

/-- Almost-everywhere inclusion plus equal finite measure implies almost-everywhere equality. -/
theorem ae_eq_of_ae_subset_of_volume_eq {X Y : Set ℝ}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hfin : volume Y ≠ ∞)
    (hsub : ∀ᵐ x ∂volume, x ∈ X → x ∈ Y) (hvol : volume X = volume Y) :
    X =ᵐ[volume] Y := by
  have hXY0 : volume (X \ Y) = 0 := by
    rw [ae_iff] at hsub
    refine measure_mono_null (fun x hx ↦ ?_) hsub
    exact fun h ↦ hx.2 (h hx.1)
  have hYX0 : volume (Y \ X) = 0 := by
    have h1 := measure_inter_add_sdiff (μ := volume) X hY
    have h2 := measure_inter_add_sdiff (μ := volume) Y hX
    rw [hXY0, add_zero] at h1
    rw [inter_comm Y X, h1, hvol] at h2
    by_contra hne
    exact (ENNReal.lt_add_right hfin hne).ne h2.symm
  exact ae_eq_set.2 ⟨hXY0, hYX0⟩

/-- Complement of a shifted arc in `Ioo (-π) π` is a shifted arc centered at `z + π`. -/
theorem shiftedArc_sdiff_ae_eq (z : ℝ) {r : ℝ} (hr : 0 ≤ r) (hrπ : r ≤ π) :
    (Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π =ᵐ[volume]
      shiftedArc (z + π) (π - r) ∩ Ioo (-π) π := by
  have hm1 : MeasurableSet ((Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π) :=
    (measurableSet_Ioo.diff (measurableSet_shiftedArc z r)).inter measurableSet_Ioo
  have hm2 : MeasurableSet (shiftedArc (z + π) (π - r) ∩ Ioo (-π) π) :=
    (measurableSet_shiftedArc (z + π) (π - r)).inter measurableSet_Ioo
  have hV_top : volume (Ioo (-π) π) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hfin1 : volume ((Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π) ≠ ∞ :=
    ne_top_of_le_ne_top hV_top (measure_mono inter_subset_right)
  have h_sub : shiftedArc (z + π) (π - r) ∩ Ioo (-π) π ⊆
      (Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π := by
    intro x ⟨hxS, hxI⟩
    refine ⟨⟨hxI, fun hx0 ↦ ?_⟩, hxI⟩
    simp only [shiftedArc, mem_preimage, circleArc_def, mem_ofPred_eq] at hx0 hxS
    have hmod : toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) (x + (z + π)) =
        if toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) (x + z) ≤ 0
        then toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) (x + z) + π
        else toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) (x + z) - π := by
      have hp : (0 : ℝ) < 2 * π := by positivity
      let u := toIocMod hp (-π) (x + z)
      have hu : u ∈ Ioc (-π) π := by
        simpa [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc hp (-π) (x + z)
      have hdiv : x + (z + π) =
          (if u ≤ 0 then u + π else u - π) +
            ((toIocDiv hp (-π) (x + z) + if u ≤ 0 then 0 else 1) • (2 * π)) := by
        have hsum := toIocMod_add_toIocDiv_zsmul hp (-π) (x + z)
        rw [zsmul_eq_mul] at hsum
        split_ifs with h
        · simp only [u, add_zero, zsmul_eq_mul]; linarith
        · simp only [u, zsmul_eq_mul]; push_cast; linarith
      have hmem : (if u ≤ 0 then u + π else u - π) ∈ Ioc (-π) (-π + 2 * π) := by
        split_ifs with h
        · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · push Not at h; exact ⟨by linarith, by linarith [hu.2]⟩
      rw [hdiv, toIocMod_add_zsmul hp, (toIocMod_eq_self hp).2 hmem]
    rw [hmod] at hxS
    split_ifs at hxS with h
    · have := abs_lt.1 hxS; have := abs_lt.1 hx0; linarith
    · have := abs_lt.1 hxS; have := abs_lt.1 hx0; linarith
  have hvol_eq : volume (shiftedArc (z + π) (π - r) ∩ Ioo (-π) π) =
      volume ((Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π) := by
    rw [volume_shiftedArc_inter_Ioo (z + π) (by linarith)]
    have hu : ((Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π) ∪ (shiftedArc z r ∩ Ioo (-π) π) =
        Ioo (-π) π := by ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    have hd : Disjoint ((Ioo (-π) π \ shiftedArc z r) ∩ Ioo (-π) π)
        (shiftedArc z r ∩ Ioo (-π) π) := by
      rw [Set.disjoint_left]; intro x h1 h2; exact h1.1.2 h2.1
    have hm := measure_union (μ := volume) hd
      ((measurableSet_shiftedArc z r).inter measurableSet_Ioo)
    rw [hu, volume_shiftedArc_inter_Ioo z hrπ, Real.volume_Ioo,
      show π - -π = 2 * π by ring] at hm
    have hmR := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hmR
    rw [← ENNReal.ofReal_toReal hfin1]; congr 1; linarith
  exact (ae_eq_of_ae_subset_of_volume_eq hm2 hm1 hfin1 (.of_forall fun _ h ↦ h_sub h)
    hvol_eq).symm

/-- On `Ioo (-2 * π + r) (2 * π - r)`, `circleArc r` coincides with `Ioo (-r) r`. -/
theorem circleArc_inter_Ioo_wide {r : ℝ} (hrπ : r ≤ π) :
    circleArc r ∩ Ioo (-2 * π + r) (2 * π - r) = Ioo (-r) r := by
  ext z; simp only [mem_inter_iff, circleArc_def, mem_Ioo]; constructor
  · rintro ⟨hz1, hz2, hz3⟩
    have hp : (0 : ℝ) < 2 * π := by positivity
    have hr0 : 0 < r := (abs_nonneg _).trans_lt hz1
    rcases le_or_gt z (-π) with hz_le | hz_gt
    · have hmem : z + 2 * π ∈ Ioc (-π) (-π + 2 * π) := ⟨by linarith, by linarith⟩
      have hm : toIocMod hp (-π) z = z + 2 * π := by
        have h1 : toIocMod hp (-π) (z + (1 : ℤ) • (2 * π)) = toIocMod hp (-π) z :=
          toIocMod_add_zsmul hp (-π) z 1
        rw [one_zsmul] at h1
        rw [← h1, (toIocMod_eq_self hp).2 hmem]
      change |toIocMod hp (-π) z| < r at hz1
      rw [hm] at hz1; exfalso; linarith [abs_lt.1 hz1]
    · rcases le_or_gt z π with hz_le2 | hz_gt2
      · have hm : toIocMod hp (-π) z = z := (toIocMod_eq_self hp).2 ⟨hz_gt, by linarith⟩
        change |toIocMod hp (-π) z| < r at hz1
        rw [hm] at hz1; exact abs_lt.1 hz1
      · have hmem : z - 2 * π ∈ Ioc (-π) (-π + 2 * π) := ⟨by linarith, by linarith⟩
        have hm : toIocMod hp (-π) z = z - 2 * π := by
          have h1 : toIocMod hp (-π) (z + (-1 : ℤ) • (2 * π)) = toIocMod hp (-π) z :=
            toIocMod_add_zsmul hp (-π) z (-1)
          rw [neg_one_zsmul, ← sub_eq_add_neg] at h1
          rw [← h1, (toIocMod_eq_self hp).2 hmem]
        change |toIocMod hp (-π) z| < r at hz1
        rw [hm] at hz1; exfalso; linarith [abs_lt.1 hz1]
  · rintro ⟨hz1, hz2⟩
    have hr0 : 0 ≤ r := by linarith
    refine ⟨?_, by linarith, by linarith⟩
    have hm : z ∈ circleArc r ∩ Ioo (-π) π :=
      (circleArc_inter_Ioo hrπ).symm ▸ (⟨hz1, hz2⟩ : z ∈ Ioo (-r) r)
    exact hm.1

private lemma circleRieszSet_Ioo_nested {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 2 * π) :
    circleRieszSet ((b - a) / 2) (Ioo (-a / 2) (a / 2)) (Ioo (-b / 2) (b / 2)) =
      ENNReal.ofReal ((b - a) * a) := by
  let r := (b - a) / 2
  have hr_def : r = (b - a) / 2 := rfl
  have hrπ : r ≤ π := by linarith
  simp only [circleRieszSet_def]
  have hinner : ∀ x ∈ Ioo (-a / 2) (a / 2), (∫⁻ y in Ioo (-π) π,
      (Ioo (-a / 2) (a / 2)).indicator (1 : ℝ → ℝ≥0∞) x *
        (circleArc r).indicator 1 (x - y) * (Ioo (-b / 2) (b / 2)).indicator 1 y) =
      ENNReal.ofReal (b - a) := fun x hx ↦ by
    have hset : ∀ y ∈ Ioo (-π) π,
        (x - y ∈ circleArc r ∧ y ∈ Ioo (-b / 2) (b / 2)) ↔ y ∈ Ioo (x - r) (x + r) := fun y _ ↦ by
      constructor
      · rintro ⟨hxy, hy⟩
        have hwide : x - y ∈ Ioo (-2 * π + r) (2 * π - r) :=
          ⟨by linarith [hx.1, hy.2, hb, hr_def], by linarith [hx.2, hy.1, hb, hr_def]⟩
        have hI := (circleArc_inter_Ioo_wide hrπ ▸ ⟨hxy, hwide⟩ : x - y ∈ Ioo (-r) r)
        exact ⟨by linarith [hI.2], by linarith [hI.1]⟩
      · intro hy
        have hxI : x - y ∈ Ioo (-r) r := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hyB : y ∈ Ioo (-b / 2) (b / 2) :=
          ⟨by linarith [hx.1, hy.1, hr_def], by linarith [hx.2, hy.2, hr_def]⟩
        exact ⟨(circleArc_inter_Ioo hrπ ▸ (show x - y ∈ Ioo (-r) r from hxI)).1, hyB⟩
    have hsubI : Ioo (x - r) (x + r) ⊆ Ioo (-π) π := Ioo_subset_Ioo
      (by linarith [hx.1, hb, hr_def]) (by linarith [hx.2, hb, hr_def])
    rw [setLIntegral_congr_fun measurableSet_Ioo
        (g := (Ioo (x - r) (x + r)).indicator (1 : ℝ → ℝ≥0∞)) (fun y hy ↦ by
        by_cases hyI : y ∈ Ioo (x - r) (x + r)
        · have h1 := (hset y hy).2 hyI
          simp only [Set.indicator_of_mem hx, Set.indicator_of_mem h1.1,
            Set.indicator_of_mem h1.2, Set.indicator_of_mem hyI, Pi.one_apply, mul_one]
        · have h1 : ¬(x - y ∈ circleArc r ∧ y ∈ Ioo (-b / 2) (b / 2)) := mt (hset y hy).1 hyI
          rw [Set.indicator_of_notMem hyI]
          by_cases hc : x - y ∈ circleArc r <;> by_cases hb' : y ∈ Ioo (-b / 2) (b / 2)
          · exact False.elim (h1 ⟨hc, hb'⟩)
          · simp [Set.indicator_of_mem hx, Set.indicator_of_mem hc, Set.indicator_of_notMem hb']
          · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hc]
          · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hc]),
      lintegral_indicator_one measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo,
      inter_eq_left.2 hsubI, Real.volume_Ioo]
    congr 1; linarith [hr_def]
  have hsubA : Ioo (-a / 2) (a / 2) ⊆ Ioo (-π) π :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have houter : (∫⁻ x in Ioo (-π) π, ∫⁻ y in Ioo (-π) π,
      (Ioo (-a / 2) (a / 2)).indicator (1 : ℝ → ℝ≥0∞) x *
        (circleArc ((b - a) / 2)).indicator 1 (x - y) *
        (Ioo (-b / 2) (b / 2)).indicator 1 y) =
      ∫⁻ x in Ioo (-π) π,
        (Ioo (-a / 2) (a / 2)).indicator (fun _ ↦ ENNReal.ofReal (b - a)) x := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    by_cases hxA : x ∈ Ioo (-a / 2) (a / 2)
    · conv_rhs => rw [Set.indicator_of_mem hxA]
      exact hinner x hxA
    · conv_rhs => rw [Set.indicator_of_notMem hxA]
      calc (∫⁻ y in Ioo (-π) π, (Ioo (-a / 2) (a / 2)).indicator (1 : ℝ → ℝ≥0∞) x *
            (circleArc r).indicator 1 (x - y) * (Ioo (-b / 2) (b / 2)).indicator 1 y)
          = ∫⁻ _ in Ioo (-π) π, (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
              simp [Set.indicator_of_notMem hxA]
        _ = 0 := by simp
  rw [houter, lintegral_indicator_const measurableSet_Ioo,
    Measure.restrict_apply' measurableSet_Ioo, inter_eq_left.2 hsubA, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]
  congr 1; ring

private lemma isOpen_circleArc {r : ℝ} (hrπ : r ≤ π) : IsOpen (circleArc r) := by
  by_cases hr : 0 < r
  · have heq : circleArc r = ⋃ k : ℤ, Ioo ((k : ℝ) * (2 * π) - r) ((k : ℝ) * (2 * π) + r) := by
      have hp : (0 : ℝ) < 2 * π := by positivity
      ext z; simp only [circleArc_def, mem_iUnion, mem_Ioo]; constructor
      · intro hz
        refine ⟨toIocDiv hp (-π) z, ?_⟩
        have hmod := toIocMod_add_toIocDiv_zsmul hp (-π) z
        rw [zsmul_eq_mul] at hmod
        change |toIocMod hp (-π) z| < r at hz
        have hab := abs_lt.1 hz
        constructor <;> linarith
      · rintro ⟨k, hk1, hk2⟩
        let u := z - (k : ℝ) * (2 * π)
        have hu : u ∈ Ioc (-π) (-π + 2 * π) := ⟨by linarith, by linarith⟩
        have hmod : toIocMod hp (-π) z = u := by
          have hz : z = u + k • (2 * π) := by dsimp [u]; rw [zsmul_eq_mul]; ring
          rw [hz, toIocMod_add_zsmul, (toIocMod_eq_self hp).2 hu]
        change |toIocMod hp (-π) z| < r
        rw [hmod, abs_lt]; constructor <;> linarith
    rw [heq]; exact isOpen_iUnion fun _ ↦ isOpen_Ioo
  · have hempty : circleArc r = ∅ := by
      ext z; simp only [circleArc_def, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; linarith [abs_nonneg (toIocMod (by positivity : (0 : ℝ) < 2 * π) (-π) z)]
    rw [hempty]; exact isOpen_empty

private lemma closed_sub_Icc_eq_Icc_of_enlargement {S₀ U₀ : Set ℝ}
    (hS₀_closed : IsClosed S₀) {r a : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hS₀_sub : S₀ ⊆ Icc (-π + r) (π - r)) (hS₀_vol : ENNReal.ofReal a ≤ volume S₀)
    (hU₀_sub : ∀ x ∈ S₀, Ioo (x - r) (x + r) ⊆ U₀)
    (hU₀_vol : volume U₀ ≤ ENNReal.ofReal (a + 2 * r)) :
    S₀ = Icc (sInf S₀) (sSup S₀) ∧ sSup S₀ - sInf S₀ = a := by
  have hS₀_ne : S₀.Nonempty := by
    by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hE, measure_empty] at hS₀_vol
    exact (ENNReal.ofReal_pos.2 ha).not_ge hS₀_vol
  let m := sInf S₀
  let M := sSup S₀
  have hBdd_lo : BddBelow S₀ := ⟨-π + r, fun _ hx ↦ (hS₀_sub hx).1⟩
  have hBdd_hi : BddAbove S₀ := ⟨π - r, fun _ hx ↦ (hS₀_sub hx).2⟩
  have hm_mem : m ∈ S₀ := hS₀_closed.csInf_mem hS₀_ne hBdd_lo
  have hM_mem : M ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hBdd_hi
  have hmM : m ≤ M := le_csSup hBdd_hi hm_mem
  have hS₀_eq_Icc : S₀ = Icc m M := by
    refine Subset.antisymm (fun x hx ↦ ⟨csInf_le hBdd_lo hx, le_csSup hBdd_hi hx⟩) ?_
    by_contra hsub; rw [Set.not_subset] at hsub
    obtain ⟨q, hqI, hqN⟩ := hsub
    let S_lo := S₀ ∩ Iic q
    let S_hi := S₀ ∩ Ici q
    have hx₁_mem : sSup S_lo ∈ S₀ :=
      ((hS₀_closed.inter isClosed_Iic).csSup_mem ⟨m, hm_mem, hqI.1⟩
        ⟨q, fun _ hx ↦ hx.2⟩).1
    have hx₂_mem : sInf S_hi ∈ S₀ :=
      ((hS₀_closed.inter isClosed_Ici).csInf_mem ⟨M, hM_mem, hqI.2⟩
        ⟨q, fun _ hx ↦ hx.2⟩).1
    let x₁ := sSup S_lo
    let x₂ := sInf S_hi
    have hx₁_le : x₁ ≤ q := csSup_le ⟨m, hm_mem, hqI.1⟩ fun _ hx ↦ hx.2
    have hq_le_x₂ : q ≤ x₂ := le_csInf ⟨M, hM_mem, hqI.2⟩ fun _ hx ↦ hx.2
    have hx₁_lt : x₁ < q := lt_of_le_of_ne hx₁_le fun heq ↦ hqN (heq ▸ hx₁_mem)
    have hq_lt_x₂ : q < x₂ := lt_of_le_of_ne hq_le_x₂ fun heq ↦ hqN (heq.symm ▸ hx₂_mem)
    have hm_le_x₁ : m ≤ x₁ := csInf_le hBdd_lo hx₁_mem
    have hx₂_le_M : x₂ ≤ M := le_csSup hBdd_hi hx₂_mem
    have hgap : ∀ y ∈ Ioo x₁ x₂, y ∉ S₀ := fun y hy hyS ↦ by
      rcases le_total y q with hyq | hqy
      · exact hy.1.not_ge (le_csSup ⟨q, fun _ hx ↦ hx.2⟩ ⟨hyS, hyq⟩)
      · exact hy.2.not_ge (csInf_le ⟨q, fun _ hx ↦ hx.2⟩ ⟨hyS, hqy⟩)
    let E₁ := Ioo (m - r) m
    let E₂ := S₀
    let E₃ := Ioo x₁ (min (x₁ + r) x₂)
    let E₄ := Ioo M (M + r)
    have hsubU : E₁ ∪ E₂ ∪ E₃ ∪ E₄ ⊆ U₀ := by
      refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
      · exact (Ioo_subset_Ioo_right (by linarith)).trans (hU₀_sub m hm_mem)
      · exact fun x hx ↦ hU₀_sub x hx ⟨by linarith, by linarith⟩
      · exact (Ioo_subset_Ioo (by linarith) (min_le_left _ _)).trans (hU₀_sub x₁ hx₁_mem)
      · exact (Ioo_subset_Ioo_left (by linarith)).trans (hU₀_sub M hM_mem)
    have hdisj12 : Disjoint E₁ E₂ := Set.disjoint_left.2 fun y hy1 hy2 ↦
      hy1.2.not_ge (csInf_le hBdd_lo hy2)
    have hdisj13 : Disjoint E₁ E₃ := Set.disjoint_left.2 fun y hy1 hy3 ↦ by linarith [hy1.2, hy3.1]
    have hdisj14 : Disjoint E₁ E₄ := Set.disjoint_left.2 fun y hy1 hy4 ↦ by linarith [hy1.2, hy4.1]
    have hdisj23 : Disjoint E₂ E₃ := Set.disjoint_left.2 fun y hy2 hy3 ↦
      hgap y ⟨hy3.1, hy3.2.trans_le (min_le_right _ _)⟩ hy2
    have hdisj24 : Disjoint E₂ E₄ := Set.disjoint_left.2 fun y hy2 hy4 ↦
      hy4.1.not_ge (le_csSup hBdd_hi hy2)
    have hdisj34 : Disjoint E₃ E₄ := Set.disjoint_left.2 fun y hy3 hy4 ↦ by
      linarith [hy3.2.trans_le (min_le_right _ _), hy4.1]
    have hm1234 : volume (E₁ ∪ E₂ ∪ E₃ ∪ E₄) =
        volume E₁ + volume E₂ + volume E₃ + volume E₄ := by
      rw [measure_union (Disjoint.union_left (Disjoint.union_left hdisj14 hdisj24) hdisj34)
          measurableSet_Ioo,
        measure_union (Disjoint.union_left hdisj13 hdisj23) measurableSet_Ioo,
        measure_union hdisj12 hS₀_closed.measurableSet]
    have hsum_le : ENNReal.ofReal r + ENNReal.ofReal a +
        ENNReal.ofReal (min r (x₂ - x₁)) + ENNReal.ofReal r ≤ ENNReal.ofReal (a + 2 * r) := by
      calc ENNReal.ofReal r + ENNReal.ofReal a + ENNReal.ofReal (min r (x₂ - x₁)) + ENNReal.ofReal r
          ≤ volume E₁ + volume E₂ + volume E₃ + volume E₄ := by
            refine add_le_add (add_le_add (add_le_add ?_ hS₀_vol) ?_) ?_
            · rw [Real.volume_Ioo]; exact le_of_eq (by congr 1; ring)
            · rw [Real.volume_Ioo]
              exact le_of_eq (by congr 1; rw [← min_sub_sub_right, add_sub_cancel_left])
            · rw [Real.volume_Ioo]; exact le_of_eq (by congr 1; ring)
        _ = volume (E₁ ∪ E₂ ∪ E₃ ∪ E₄) := hm1234.symm
        _ ≤ volume U₀ := measure_mono hsubU
        _ ≤ ENNReal.ofReal (a + 2 * r) := hU₀_vol
    have hgap_pos : 0 < min r (x₂ - x₁) := lt_min hr (by linarith)
    rw [← ENNReal.ofReal_add hr.le ha.le, ← ENNReal.ofReal_add (by positivity) hgap_pos.le,
      ← ENNReal.ofReal_add (by positivity) hr.le, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      at hsum_le
    linarith
  have hIoo_U₀ : Ioo (m - r) (M + r) ⊆ U₀ := fun y hy ↦ by
    let x := min M (max m y)
    have hxS : x ∈ S₀ := by
      rw [hS₀_eq_Icc]; exact ⟨le_min hmM (le_max_left _ _), min_le_left _ _⟩
    have hxy1 : x - r < y := by
      dsimp [x]; rcases le_total y m with hym | hmy
      · rw [max_eq_left hym, min_eq_right hmM]; linarith [hy.1]
      · rw [max_eq_right hmy]; rcases le_total y M with hyM | hMy
        · rw [min_eq_right hyM]; linarith
        · rw [min_eq_left hMy]; linarith
    have hxy2 : y < x + r := by
      dsimp [x]; rcases le_total y M with hyM | hMy
      · rcases le_total y m with hym | hmy
        · rw [max_eq_left hym, min_eq_right hmM]; linarith
        · rw [max_eq_right hmy, min_eq_right hyM]; linarith
      · rw [max_eq_right (hmM.trans hMy), min_eq_left hMy]; linarith [hy.2]
    exact hU₀_sub x hxS ⟨hxy1, hxy2⟩
  have h1 : a ≤ M - m := by
    have hv := hS₀_vol
    rw [hS₀_eq_Icc, Real.volume_Icc] at hv
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hmM)).1 hv
  have h2 : M - m + 2 * r ≤ a + 2 * r := by
    have hv : volume (Ioo (m - r) (M + r)) ≤ ENNReal.ofReal (a + 2 * r) :=
      (measure_mono hIoo_U₀).trans hU₀_vol
    rw [Real.volume_Ioo, show M + r - (m - r) = M - m + 2 * r by ring] at hv
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hv
  exact ⟨hS₀_eq_Icc, by linarith⟩

/-- Burchard–Hajaiej set-level equality for unequal measures `0 < a < b < 2 * π`. -/
theorem circleRieszSet_eq_case_lt {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb2π : b < 2 * π)
    (hA_vol : volume (A ∩ Ioo (-π) π) = ENNReal.ofReal a)
    (hB_vol : volume (B ∩ Ioo (-π) π) = ENNReal.ofReal b)
    (heq : circleRieszSet ((b - a) / 2) A B =
      circleRieszSet ((b - a) / 2) (Ioo (-a / 2) (a / 2)) (Ioo (-b / 2) (b / 2))) :
    ∃ z : ℝ, A ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (a / 2) ∩ Ioo (-π) π ∧
      B ∩ Ioo (-π) π =ᵐ[volume] shiftedArc z (b / 2) ∩ Ioo (-π) π := by
  let r := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrπ : r < π := by dsimp [r]; linarith
  have heq_val : circleRieszSet r A B = ENNReal.ofReal (2 * r * a) := by
    rw [heq, circleRieszSet_Ioo_nested ha0.le hab.le hb2π]; congr 1; dsimp [r]; ring
  let F : ℝ → ℝ := fun x ↦ (∫⁻ y in Ioo (-π) π,
    (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y * (circleArc r).indicator 1 (x - y)).toReal
  have hF_cont : Continuous F :=
    continuous_lintegral_inter_sub (periodicLift B) (measurableSet_circleArc r)
  have hF_per : Function.Periodic F (2 * π) := fun x ↦ by
    dsimp [F]; congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    rw [show x + 2 * π - y = (x - y) + 2 * π by ring]
    by_cases h : x - y ∈ circleArc r
    · simp [Set.indicator_of_mem ((circleArc_add_two_pi r (x - y)).2 h), Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem (mt (circleArc_add_two_pi r (x - y)).1 h),
        Set.indicator_of_notMem h]
  have hF_le : ∀ x : ℝ, (∫⁻ y in Ioo (-π) π, (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y *
      (circleArc r).indicator 1 (x - y)) ≤ ENNReal.ofReal (2 * r) := fun x ↦ by
    calc (∫⁻ y in Ioo (-π) π, (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y *
          (circleArc r).indicator 1 (x - y))
        ≤ ∫⁻ y in Ioo (-π) π, (circleArc r).indicator (1 : ℝ → ℝ≥0∞) (x - y) :=
          setLIntegral_mono' measurableSet_Ioo fun y _ ↦
            mul_le_of_le_one_left bot_le (Set.indicator_le_self _ _ _)
      _ = ENNReal.ofReal (2 * r) := lintegral_circleArc_sub hrπ.le x
  have hF_leR : ∀ x, 0 ≤ F x ∧ F x ≤ 2 * r := fun x ↦
    ⟨ENNReal.toReal_nonneg, by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hF_le x)
      rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * r)] at h1⟩
  have hF_int : (∫⁻ x in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (F x)) =
      ENNReal.ofReal (2 * r * a) := by
    rw [← heq_val, circleRieszSet_def]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    have hfin : (∫⁻ y in Ioo (-π) π, (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y *
        (circleArc r).indicator 1 (x - y)) ≠ ∞ :=
      ((hF_le x).trans_lt ENNReal.ofReal_lt_top).ne
    have hmy : Measurable (fun y ↦ (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y *
        (circleArc r).indicator 1 (x - y)) :=
      (measurable_const.indicator (measurableSet_periodicLift hB)).mul
        ((measurable_const.indicator (measurableSet_circleArc r)).comp
          (measurable_const.sub measurable_id))
    rw [ENNReal.ofReal_toReal hfin, ← lintegral_const_mul _ hmy]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hyB : (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y = B.indicator 1 y := by
      by_cases h1 : y ∈ B
      · simp [Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hy).2 h1),
          Set.indicator_of_mem h1]
      · simp [Set.indicator_of_notMem (mt (mem_periodicLift_iff_of_mem_Ioo hy).1 h1),
          Set.indicator_of_notMem h1]
    rw [hyB]; ring
  have hA_diff0 : (∫⁻ x in Ioo (-π) π,
      A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (2 * r - F x)) = 0 := by
    have hsum : (∫⁻ x in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (F x)) +
        (∫⁻ x in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (2 * r - F x)) =
        ENNReal.ofReal (2 * r * a) := by
      have hm1 : Measurable fun x ↦ A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (F x) :=
        (measurable_const.indicator hA).mul (ENNReal.measurable_ofReal.comp hF_cont.measurable)
      rw [← lintegral_add_left hm1]
      calc (∫⁻ x in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (F x) +
            A.indicator 1 x * ENNReal.ofReal (2 * r - F x))
          = ∫⁻ x in Ioo (-π) π, A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (2 * r) :=
            setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
              rw [← mul_add, ← ENNReal.ofReal_add (hF_leR x).1 (sub_nonneg.2 (hF_leR x).2),
                add_sub_cancel]
        _ = volume (A ∩ Ioo (-π) π) * ENNReal.ofReal (2 * r) := by
            rw [lintegral_mul_const (f := A.indicator (1 : ℝ → ℝ≥0∞)) (ENNReal.ofReal (2 * r))
                (measurable_const.indicator hA),
              lintegral_indicator_one hA, Measure.restrict_apply' measurableSet_Ioo]
        _ = ENNReal.ofReal (2 * r * a) := by
            rw [hA_vol, ← ENNReal.ofReal_mul ha0.le, mul_comm]
    rw [hF_int] at hsum
    by_contra hne
    exact (ENNReal.lt_add_right ENNReal.ofReal_ne_top hne).ne hsum.symm
  let S : Set ℝ := {x : ℝ | F x = 2 * r}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hF_cont
  have hS_per : ∀ x, x + 2 * π ∈ S ↔ x ∈ S := fun x ↦ by simp [S, hF_per x]
  have hA_sub_S : ∀ᵐ x ∂volume, x ∈ A ∩ Ioo (-π) π → x ∈ S := by
    have hm_diff : Measurable (fun x ↦
        A.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (2 * r - F x)) :=
      (measurable_const.indicator hA).mul
        (ENNReal.measurable_ofReal.comp (measurable_const.sub hF_cont.measurable))
    have h0 := (setLIntegral_eq_zero_iff measurableSet_Ioo hm_diff).1 hA_diff0
    filter_upwards [h0] with x hx ⟨hxA, hxI⟩
    have h0x := hx hxI
    rw [Set.indicator_of_mem hxA, Pi.one_apply, one_mul, ENNReal.ofReal_eq_zero] at h0x
    exact le_antisymm (hF_leR x).2 (by linarith)
  let U : Set ℝ := ⋃ x ∈ S, {y : ℝ | x - y ∈ circleArc r}
  have hU_open : IsOpen U := isOpen_biUnion fun x _ ↦
    (isOpen_circleArc hrπ.le).preimage (continuous_const.sub continuous_id)
  have hU_per : ∀ y, y + 2 * π ∈ U ↔ y ∈ U := fun y ↦ by
    simp only [U, mem_iUnion, mem_ofPred_eq]
    constructor <;> rintro ⟨x, hxS, hxy⟩
    · refine ⟨x - 2 * π, (hS_per (x - 2 * π)).1 (by simpa using hxS), ?_⟩
      rwa [show x - 2 * π - y = x - (y + 2 * π) by ring]
    · refine ⟨x + 2 * π, (hS_per x).2 hxS, ?_⟩
      rwa [show x + 2 * π - (y + 2 * π) = x - y by ring]
  have hU_sub_B : volume ((U ∩ Ioo (-π) π) \ (B ∩ Ioo (-π) π)) = 0 := by
    obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset S
    have hUD : U = ⋃ x ∈ D, {y : ℝ | x - y ∈ circleArc r} := by
      refine Subset.antisymm (iUnion₂_subset fun x hxS y hy ↦ ?_)
        (iUnion₂_subset fun d hd ↦
          subset_biUnion_of_mem (u := fun x ↦ {y : ℝ | x - y ∈ circleArc r}) (hD_sub hd))
      have hopen : IsOpen {u : ℝ | u - y ∈ circleArc r} :=
        (isOpen_circleArc hrπ.le).preimage (continuous_id.sub continuous_const)
      obtain ⟨d, hdM, hdD⟩ := mem_closure_iff.1 (hD_dense hxS) _ hopen hy
      exact mem_biUnion hdD hdM
    have hD_null : ∀ x ∈ S,
        volume (({y : ℝ | x - y ∈ circleArc r} ∩ Ioo (-π) π) \ (B ∩ Ioo (-π) π)) = 0 := by
      intro x hxS
      let E := {y : ℝ | x - y ∈ circleArc r} ∩ Ioo (-π) π
      have hEm : MeasurableSet E := ((measurableSet_circleArc r).preimage
        (measurable_const.sub measurable_id)).inter measurableSet_Ioo
      have hE_vol : volume E = ENNReal.ofReal (2 * r) := by
        have hEm0 : MeasurableSet {y : ℝ | x - y ∈ circleArc r} :=
          (measurableSet_circleArc r).preimage (measurable_const.sub measurable_id)
        dsimp only [E]
        rw [← Measure.restrict_apply' measurableSet_Ioo, ← lintegral_indicator_one hEm0]
        simpa [Set.indicator] using lintegral_circleArc_sub hrπ.le x
      have hBE_vol : volume (E ∩ (B ∩ Ioo (-π) π)) = ENNReal.ofReal (2 * r) := by
        have hF_x : F x = 2 * r := hxS
        have h_eq : (∫⁻ y in Ioo (-π) π, (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y *
            (circleArc r).indicator 1 (x - y)) = volume (E ∩ (B ∩ Ioo (-π) π)) := by
          rw [show E ∩ (B ∩ Ioo (-π) π) = (E ∩ B) ∩ Ioo (-π) π by ext y; simp [E]; tauto,
            ← Measure.restrict_apply' measurableSet_Ioo, ← lintegral_indicator_one (hEm.inter hB)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          have hyB : (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y = B.indicator 1 y := by
            by_cases h1 : y ∈ B
            · simp [Set.indicator_of_mem ((mem_periodicLift_iff_of_mem_Ioo hy).2 h1),
                Set.indicator_of_mem h1]
            · simp [Set.indicator_of_notMem (mt (mem_periodicLift_iff_of_mem_Ioo hy).1 h1),
                Set.indicator_of_notMem h1]
          rw [hyB]
          by_cases hy1 : x - y ∈ circleArc r <;> by_cases hy2 : y ∈ B
          · have hmem : y ∈ E ∩ B := ⟨⟨hy1, hy⟩, hy2⟩
            simp only [Set.indicator_of_mem hy2, Set.indicator_of_mem hy1,
              Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
          · have hnot : y ∉ E ∩ B := fun h ↦ hy2 h.2
            rw [Set.indicator_of_notMem hy2, Set.indicator_of_notMem hnot, zero_mul]
          · have hnot : y ∉ E ∩ B := fun h ↦ hy1 h.1.1
            rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hnot, mul_zero]
          · have hnot : y ∉ E ∩ B := fun h ↦ hy2 h.2
            rw [Set.indicator_of_notMem hy2, Set.indicator_of_notMem hnot, zero_mul]
        have hfin : (∫⁻ y in Ioo (-π) π, (periodicLift B).indicator (1 : ℝ → ℝ≥0∞) y *
            (circleArc r).indicator 1 (x - y)) ≠ ∞ :=
          ((hF_le x).trans_lt ENNReal.ofReal_lt_top).ne
        rw [← h_eq, ← ENNReal.ofReal_toReal hfin,
          show (∫⁻ y in Ioo (-π) π, _).toReal = F x from rfl, hF_x]
      have hfin_int : volume (E ∩ (B ∩ Ioo (-π) π)) ≠ ∞ := by
        rw [hBE_vol]; exact ENNReal.ofReal_ne_top
      rw [show E \ (B ∩ Ioo (-π) π) = E \ (E ∩ (B ∩ Ioo (-π) π)) by ext y; simp,
        measure_sdiff inter_subset_left (hEm.inter (hB.inter measurableSet_Ioo)).nullMeasurableSet
          hfin_int, hE_vol, hBE_vol, tsub_self]
    have hEqU : (U ∩ Ioo (-π) π) \ (B ∩ Ioo (-π) π) =
        ⋃ d ∈ D, (({y : ℝ | d - y ∈ circleArc r} ∩ Ioo (-π) π) \ (B ∩ Ioo (-π) π)) := by
      rw [hUD]; ext y
      simp only [Set.mem_sdiff, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨d, hd, hdy⟩, hyI⟩, hnotB⟩; exact ⟨d, hd, ⟨hdy, hyI⟩, hnotB⟩
      · rintro ⟨d, hd, ⟨hdy, hyI⟩, hnotB⟩; exact ⟨⟨⟨d, hd, hdy⟩, hyI⟩, hnotB⟩
    rw [hEqU]
    exact (measure_biUnion_null_iff hD_cnt).2 fun d hd ↦ hD_null d (hD_sub hd)
  have hU_vol_le : volume (U ∩ Ioo (-π) π) ≤ ENNReal.ofReal b := by
    have hsub : U ∩ Ioo (-π) π ⊆ (B ∩ Ioo (-π) π) ∪ ((U ∩ Ioo (-π) π) \ (B ∩ Ioo (-π) π)) :=
      fun y hy ↦ by by_cases h : y ∈ B ∩ Ioo (-π) π <;> [exact Or.inl h; exact Or.inr ⟨hy, h⟩]
    calc volume (U ∩ Ioo (-π) π)
        ≤ volume (B ∩ Ioo (-π) π) + volume ((U ∩ Ioo (-π) π) \ (B ∩ Ioo (-π) π)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ENNReal.ofReal b := by rw [hU_sub_B, add_zero, hB_vol]
  have hp_ex : ∃ p ∈ Ioo (-π) π, p ∉ U := by
    by_contra hE; push Not at hE
    have hfull : Ioo (-π) π ⊆ U ∩ Ioo (-π) π := fun y hy ↦ ⟨hE y hy, hy⟩
    have hge : volume (Ioo (-π) π) ≤ volume (U ∩ Ioo (-π) π) := measure_mono hfull
    have hlt : ENNReal.ofReal b < volume (Ioo (-π) π) := by
      rw [Real.volume_Ioo, show π - -π = 2 * π by ring]
      exact ENNReal.ofReal_lt_ofReal_iff (by linarith [Real.pi_pos]) |>.2 hb2π
    exact (hlt.trans_le (hge.trans hU_vol_le)).false
  obtain ⟨p, _, hpU⟩ := hp_ex
  let c := p + π
  let A₁ := (fun x ↦ x + c) ⁻¹' periodicLift A
  let B₁ := (fun y ↦ y + c) ⁻¹' periodicLift B
  let S₁ := (fun x ↦ x + c) ⁻¹' S
  let U₁ := (fun y ↦ y + c) ⁻¹' U
  let S₀ := S₁ ∩ Ioo (-π) π
  have hA₁m : MeasurableSet A₁ := (measurableSet_periodicLift hA).preimage (measurable_add_const c)
  have hB₁m : MeasurableSet B₁ := (measurableSet_periodicLift hB).preimage (measurable_add_const c)
  have hU₁_npi : -π ∉ U₁ := by simpa [U₁, c] using hpU
  have hU₁_pi : π ∉ U₁ := by
    simp only [U₁, mem_preimage, c, show π + (p + π) = p + 2 * π by ring, hU_per]; exact hpU
  have hIoo_U₁ : ∀ x ∈ S₀, Ioo (x - r) (x + r) ⊆ U₁ := fun x hx y hy ↦ by
    refine mem_biUnion hx.1 ?_
    have hI : x + c - (y + c) ∈ Ioo (-r) r := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact ((circleArc_inter_Ioo hrπ.le).symm ▸ hI).1
  have hS₀_sub : S₀ ⊆ Icc (-π + r) (π - r) := fun x hx ↦ by
    have hxI := hx.2
    have h1 : -π + r ≤ x := by
      by_contra hlt; push Not at hlt
      exact hU₁_npi (hIoo_U₁ x hx ⟨by linarith, by linarith [hxI.1]⟩)
    have h2 : x ≤ π - r := by
      by_contra hlt; push Not at hlt
      exact hU₁_pi (hIoo_U₁ x hx ⟨by linarith [hxI.2], by linarith⟩)
    exact ⟨h1, h2⟩
  have hS₀_eq : S₀ = S₁ ∩ Icc (-π + r) (π - r) :=
    Subset.antisymm (fun x hx ↦ ⟨hx.1, hS₀_sub hx⟩)
      (fun x hx ↦ ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩)
  have hS₀_closed : IsClosed S₀ := by
    rw [hS₀_eq]; exact (hS_closed.preimage (continuous_id.add_const c)).inter isClosed_Icc
  have hA₁_vol : volume (A₁ ∩ Ioo (-π) π) = ENNReal.ofReal a := by
    have hSA : MeasurableSet (periodicLift A ∩ (fun u ↦ u + (-c)) ⁻¹' Ioo (-π) π) :=
      (measurableSet_periodicLift hA).inter (measurableSet_Ioo.preimage (measurable_add_const (-c)))
    have hp : (fun y ↦ y + c) ⁻¹' (periodicLift A ∩ (fun u ↦ u + (-c)) ⁻¹' Ioo (-π) π) =
        A₁ ∩ Ioo (-π) π := by ext y; simp [A₁]
    rw [← hp, (measurePreserving_add_right volume c).measure_preimage hSA.nullMeasurableSet,
      volume_periodicLift_inter_preimage hA (-c), hA_vol]
  have hB₁_vol : volume (B₁ ∩ Ioo (-π) π) = ENNReal.ofReal b := by
    have hSB : MeasurableSet (periodicLift B ∩ (fun u ↦ u + (-c)) ⁻¹' Ioo (-π) π) :=
      (measurableSet_periodicLift hB).inter (measurableSet_Ioo.preimage (measurable_add_const (-c)))
    have hp : (fun y ↦ y + c) ⁻¹' (periodicLift B ∩ (fun u ↦ u + (-c)) ⁻¹' Ioo (-π) π) =
        B₁ ∩ Ioo (-π) π := by ext y; simp [B₁]
    rw [← hp, (measurePreserving_add_right volume c).measure_preimage hSB.nullMeasurableSet,
      volume_periodicLift_inter_preimage hB (-c), hB_vol]
  have h_ae_per_AS : (fun x ↦ (periodicLift A ∩ Sᶜ).indicator (1 : ℝ → ℝ≥0∞) x) =ᵐ[volume] 0 := by
    refine ae_eq_of_periodic_ae_eq_Ioo (fun x ↦ ?_) (fun _ ↦ rfl) ?_
    · have hm : x + 2 * π ∈ periodicLift A ∩ Sᶜ ↔ x ∈ periodicLift A ∩ Sᶜ := by
        simp only [mem_inter_iff, mem_compl_iff, periodicLift_add_two_pi, hS_per]
      by_cases hx : x ∈ periodicLift A ∩ Sᶜ <;> simp [Set.indicator, hm, hx]
    · filter_upwards [ae_restrict_of_ae hA_sub_S, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      have hnot : x ∉ periodicLift A ∩ Sᶜ := fun ⟨hxA, hxS⟩ ↦
        hxS (hx ⟨(mem_periodicLift_iff_of_mem_Ioo hxI).1 hxA, hxI⟩)
      simp [Set.indicator_of_notMem hnot]
  have h_ae_per_UB : (fun y ↦ (U ∩ (periodicLift B)ᶜ).indicator (1 : ℝ → ℝ≥0∞) y) =ᵐ[volume] 0 := by
    refine ae_eq_of_periodic_ae_eq_Ioo (fun y ↦ ?_) (fun _ ↦ rfl) ?_
    · have hm : y + 2 * π ∈ U ∩ (periodicLift B)ᶜ ↔ y ∈ U ∩ (periodicLift B)ᶜ := by
        simp only [mem_inter_iff, mem_compl_iff, hU_per, periodicLift_add_two_pi]
      by_cases hy : y ∈ U ∩ (periodicLift B)ᶜ <;> simp [Set.indicator, hm, hy]
    · rw [Filter.EventuallyEq, ae_iff,
        Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet]
      refine measure_mono_null (fun y ⟨hy, hyI⟩ ↦ ?_) hU_sub_B
      simp only [mem_ofPred_eq, Pi.zero_apply, Set.indicator_apply_eq_zero, Pi.one_apply,
        one_ne_zero, imp_false, not_not, mem_inter_iff, mem_compl_iff] at hy
      exact ⟨⟨hy.1, hyI⟩, fun ⟨hyB, _⟩ ↦ hy.2 ((mem_periodicLift_iff_of_mem_Ioo hyI).2 hyB)⟩
  have hA₁_sub_S₀ : ∀ᵐ x ∂volume, x ∈ A₁ ∩ Ioo (-π) π → x ∈ S₀ := by
    filter_upwards [(measurePreserving_add_right volume c).quasiMeasurePreserving.ae_eq_comp
      h_ae_per_AS] with x hx ⟨hxA, hxI⟩
    refine ⟨?_, hxI⟩
    by_contra hxS
    have hmem : x + c ∈ periodicLift A ∩ Sᶜ := ⟨hxA, hxS⟩
    have h1 : (periodicLift A ∩ Sᶜ).indicator (1 : ℝ → ℝ≥0∞) (x + c) = 1 :=
      Set.indicator_of_mem hmem (1 : ℝ → ℝ≥0∞)
    have hx0 : (periodicLift A ∩ Sᶜ).indicator (1 : ℝ → ℝ≥0∞) (x + c) = 0 := hx
    exact one_ne_zero (h1.symm.trans hx0)
  have hU₁_sub_B₁ : ∀ᵐ y ∂volume, y ∈ U₁ ∩ Ioo (-π) π → y ∈ B₁ ∩ Ioo (-π) π := by
    filter_upwards [(measurePreserving_add_right volume c).quasiMeasurePreserving.ae_eq_comp
      h_ae_per_UB] with y hy ⟨hyU, hyI⟩
    refine ⟨?_, hyI⟩
    by_contra hyB
    have hmem : y + c ∈ U ∩ (periodicLift B)ᶜ := ⟨hyU, hyB⟩
    have h1 : (U ∩ (periodicLift B)ᶜ).indicator (1 : ℝ → ℝ≥0∞) (y + c) = 1 :=
      Set.indicator_of_mem hmem (1 : ℝ → ℝ≥0∞)
    have hy0 : (U ∩ (periodicLift B)ᶜ).indicator (1 : ℝ → ℝ≥0∞) (y + c) = 0 := hy
    exact one_ne_zero (h1.symm.trans hy0)
  have hS₀_vol : ENNReal.ofReal a ≤ volume S₀ := by
    rw [← hA₁_vol]; exact measure_mono_ae hA₁_sub_S₀
  have hU₁_vol : volume (U₁ ∩ Ioo (-π) π) ≤ ENNReal.ofReal (a + 2 * r) := by
    rw [show a + 2 * r = b by dsimp [r]; ring, ← hB₁_vol]
    exact measure_mono_ae hU₁_sub_B₁
  have hIoo_U₁' : ∀ x ∈ S₀, Ioo (x - r) (x + r) ⊆ U₁ ∩ Ioo (-π) π := fun x hx y hy ↦
    ⟨hIoo_U₁ x hx hy, ⟨by linarith [(hS₀_sub hx).1, hy.1], by linarith [(hS₀_sub hx).2, hy.2]⟩⟩
  obtain ⟨hS₀_Icc, hlen⟩ := closed_sub_Icc_eq_Icc_of_enlargement hS₀_closed
    ha0 hr hS₀_sub hS₀_vol hIoo_U₁' hU₁_vol
  let m := sInf S₀
  let M := sSup S₀
  have hIooB_sub : Ioo (m - r) (M + r) ⊆ U₁ ∩ Ioo (-π) π := fun y hy ↦ by
    let x := min M (max m y)
    have hxS : x ∈ S₀ := by
      rw [hS₀_Icc]; exact ⟨le_min (by linarith [hlen]) (le_max_left _ _), min_le_left _ _⟩
    have hxy1 : x - r < y := by
      dsimp [x]; rcases le_total y m with hym | hmy
      · rw [max_eq_left hym, min_eq_right (by linarith [hlen])]; linarith [hy.1]
      · rw [max_eq_right hmy]; rcases le_total y M with hyM | hMy
        · rw [min_eq_right hyM]; linarith
        · rw [min_eq_left hMy]; linarith
    have hxy2 : y < x + r := by
      dsimp [x]; rcases le_total y M with hyM | hMy
      · rcases le_total y m with hym | hmy
        · rw [max_eq_left hym, min_eq_right (by linarith [hlen])]; linarith
        · rw [max_eq_right hmy, min_eq_right hyM]; linarith
      · rw [max_eq_right (by linarith [hlen] : m ≤ y), min_eq_left hMy]; linarith [hy.2]
    exact hIoo_U₁' x hxS ⟨hxy1, hxy2⟩
  have hA₁_eq_Ioo : A₁ ∩ Ioo (-π) π =ᵐ[volume] Ioo m M := by
    have h1 : A₁ ∩ Ioo (-π) π =ᵐ[volume] Icc m M :=
      ae_eq_of_ae_subset_of_volume_eq (hA₁m.inter measurableSet_Ioo) isClosed_Icc.measurableSet
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (hS₀_Icc ▸ hA₁_sub_S₀) (by rw [hA₁_vol, Real.volume_Icc, hlen])
    exact h1.trans Ioo_ae_eq_Icc.symm
  have hB₁_eq_Ioo : B₁ ∩ Ioo (-π) π =ᵐ[volume] Ioo (m - r) (M + r) := by
    have hsub : ∀ᵐ y ∂volume, y ∈ Ioo (m - r) (M + r) → y ∈ B₁ ∩ Ioo (-π) π :=
      hU₁_sub_B₁.mono fun y hy hyI ↦ hy (hIooB_sub hyI)
    have hvol : volume (Ioo (m - r) (M + r)) = volume (B₁ ∩ Ioo (-π) π) := by
      rw [Real.volume_Ioo, hB₁_vol, show M + r - (m - r) = M - m + 2 * r by ring, hlen]
      congr 1; dsimp [r]; ring
    exact (ae_eq_of_ae_subset_of_volume_eq measurableSet_Ioo (hB₁m.inter measurableSet_Ioo)
      (by rw [hB₁_vol]; exact ENNReal.ofReal_ne_top) hsub hvol).symm
  let w := -(m + M) / 2
  have hIoo_arc : ∀ (u v r₀ : ℝ), v - u = 2 * r₀ → r₀ ≤ π →
      -π ≤ u → v ≤ π → -(u + v) / 2 = w →
      Ioo u v = shiftedArc w r₀ ∩ Ioo (-π) π := fun u v r₀ hlen0 hr0 huπ hvπ hmid ↦ by
    ext x; simp only [mem_Ioo, mem_inter_iff, shiftedArc, mem_preimage]
    have hsub : Ioo u v ⊆ Ioo (-π) π := Ioo_subset_Ioo huπ hvπ
    constructor
    · intro hx
      have hxI : x ∈ Ioo (-π) π := hsub hx
      have hxw : x + w ∈ Ioo (-r₀) r₀ := ⟨by linarith, by linarith⟩
      exact ⟨((circleArc_inter_Ioo hr0).symm ▸ hxw).1, hxI⟩
    · rintro ⟨hxS, hxI⟩
      have hxw : x + w ∈ Ioo (-2 * π + r₀) (2 * π - r₀) := by
        have hw1 : -π + r₀ ≤ w := by linarith
        have hw2 : w ≤ π - r₀ := by linarith
        exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      have hI := (circleArc_inter_Ioo_wide hr0 ▸ ⟨hxS, hxw⟩ : x + w ∈ Ioo (-r₀) r₀)
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hm_S₀ : m ∈ S₀ := by rw [hS₀_Icc]; exact ⟨le_rfl, by linarith [hlen]⟩
  have hM_S₀ : M ∈ S₀ := by rw [hS₀_Icc]; exact ⟨by linarith [hlen], le_rfl⟩
  have hm_ge : -π ≤ m := by linarith [(hS₀_sub hm_S₀).1]
  have hM_le : M ≤ π := by linarith [(hS₀_sub hM_S₀).2]
  have hm_r_ge : -π ≤ m - r := by linarith [(hS₀_sub hm_S₀).1]
  have hM_r_le : M + r ≤ π := by linarith [(hS₀_sub hM_S₀).2]
  have hA₁_arc : A₁ ∩ Ioo (-π) π =ᵐ[volume] shiftedArc w (a / 2) ∩ Ioo (-π) π := by
    rw [← hIoo_arc m M (a / 2) (by linarith) (by linarith) hm_ge hM_le rfl]
    exact hA₁_eq_Ioo
  have hB₁_arc : B₁ ∩ Ioo (-π) π =ᵐ[volume] shiftedArc w (b / 2) ∩ Ioo (-π) π := by
    rw [← hIoo_arc (m - r) (M + r) (b / 2) (by dsimp [r]; linarith) (by linarith) hm_r_ge hM_r_le
      (by ring)]
    exact hB₁_eq_Ioo
  have hshift_back : ∀ (X : Set ℝ) (r₀ : ℝ),
      ((fun x ↦ x + c) ⁻¹' periodicLift X) ∩ Ioo (-π) π =ᵐ[volume]
        shiftedArc w r₀ ∩ Ioo (-π) π →
      X ∩ Ioo (-π) π =ᵐ[volume] shiftedArc (w - c) r₀ ∩ Ioo (-π) π := fun X r₀ hX ↦ by
    have hX_per : ((fun x ↦ x + c) ⁻¹' periodicLift X).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume]
        (shiftedArc w r₀).indicator 1 := by
      refine ae_eq_of_periodic_ae_eq_Ioo (fun x ↦ ?_) (fun x ↦ ?_) ?_
      · have hm : x + 2 * π + c ∈ periodicLift X ↔ x + c ∈ periodicLift X := by
          rw [show x + 2 * π + c = x + c + 2 * π by ring]; exact periodicLift_add_two_pi X (x + c)
        by_cases hx : x + c ∈ periodicLift X <;> simp [Set.indicator, hm, hx]
      · by_cases hx : x ∈ shiftedArc w r₀
        · simp [Set.indicator_of_mem ((shiftedArc_add_two_pi w r₀ x).2 hx), Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem (mt (shiftedArc_add_two_pi w r₀ x).1 hx),
            Set.indicator_of_notMem hx]
      · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [eventuallyEqSet_iff.mp hX] with x hx hxI
        by_cases h1 : x ∈ (fun u ↦ u + c) ⁻¹' periodicLift X
        · have h2 : x ∈ shiftedArc w r₀ := ((hx.1 ⟨h1, hxI⟩)).1
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h2 : x ∉ shiftedArc w r₀ := fun h ↦ h1 ((hx.2 ⟨h, hxI⟩)).1
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hback :=
      (measurePreserving_add_right volume (-c)).quasiMeasurePreserving.ae_eq_comp hX_per
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Filter.EventuallyEq, ae_iff] at hback
      refine measure_mono_null (fun x ⟨⟨hxX, hxI⟩, hxS⟩ ↦ ?_) hback
      intro hx
      have h1 : x + -c + c ∈ periodicLift X := by
        simpa using (mem_periodicLift_iff_of_mem_Ioo hxI).2 hxX
      have hnotS : x + -c ∉ shiftedArc w r₀ := by
        intro h; apply hxS; refine ⟨?_, hxI⟩
        simpa [shiftedArc, show x + (w - c) = x + -c + w by ring] using h
      have h2 : (shiftedArc w r₀).indicator (1 : ℝ → ℝ≥0∞) (x + -c) = 0 :=
        Set.indicator_of_notMem hnotS (1 : ℝ → ℝ≥0∞)
      have h1' : ((fun u ↦ u + c) ⁻¹' periodicLift X).indicator (1 : ℝ → ℝ≥0∞) (x + -c) = 1 :=
        Set.indicator_of_mem h1 (1 : ℝ → ℝ≥0∞)
      change ((fun u ↦ u + c) ⁻¹' periodicLift X).indicator (1 : ℝ → ℝ≥0∞) (x + -c) =
        (shiftedArc w r₀).indicator 1 (x + -c) at hx
      rw [h1', h2] at hx; exact one_ne_zero hx
    · rw [Filter.EventuallyEq, ae_iff] at hback
      refine measure_mono_null (fun x ⟨⟨hxS, hxI⟩, hxX⟩ ↦ ?_) hback
      intro hx
      have h1 : x + -c ∉ (fun u ↦ u + c) ⁻¹' periodicLift X := by
        intro h; apply hxX; refine ⟨(mem_periodicLift_iff_of_mem_Ioo hxI).1 ?_, hxI⟩
        simpa using h
      have hmemS : x + -c ∈ shiftedArc w r₀ := by
        simpa [shiftedArc, show x + -c + w = x + (w - c) by ring] using hxS
      have h2 : (shiftedArc w r₀).indicator (1 : ℝ → ℝ≥0∞) (x + -c) = 1 :=
        Set.indicator_of_mem hmemS (1 : ℝ → ℝ≥0∞)
      have h1' : ((fun u ↦ u + c) ⁻¹' periodicLift X).indicator (1 : ℝ → ℝ≥0∞) (x + -c) = 0 :=
        Set.indicator_of_notMem h1 (1 : ℝ → ℝ≥0∞)
      change ((fun u ↦ u + c) ⁻¹' periodicLift X).indicator (1 : ℝ → ℝ≥0∞) (x + -c) =
        (shiftedArc w r₀).indicator 1 (x + -c) at hx
      rw [h1', h2] at hx; exact one_ne_zero hx.symm
  exact ⟨w - c, hshift_back A (a / 2) hA₁_arc, hshift_back B (b / 2) hB₁_arc⟩

end MeasureTheory
