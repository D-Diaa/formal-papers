module

public import PaperLib.Probability.StochasticProcess.Optional.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Measure Supports, 1D Left-Sided Differentiation, and Predictable Supports of Stieltjes Measures

This module introduces measurable supports (`MeasureTheory.IsMeasureSupport`), proves a sharp 1D
minimal open-interval cover lemma of multiplicity at most `2`, establishes left-sided
differentiation of mutually singular finite Borel measures on `ℝ`, proves predictable measurability
of backward time shifts on `ℝ≥0 × Ω`, and constructs canonical predictable supports and disjoint
predictable support decompositions for predictable random Stieltjes measures on `(0, T]` with
`lintegral` / Bochner `setIntegral` vanishing corollaries and non-vacuity/sharpness witnesses.

## Main declarations

* Measure supports: `MeasureTheory.IsMeasureSupport`, `isMeasureSupport_def`,
  `isMeasureSupport_iff`, `isMeasureSupport_univ`, `IsMeasureSupport.mono`,
  `IsMeasureSupport.inter`, `IsMeasureSupport.of_mutuallySingular_compl`,
  `exists_disjoint_isMeasureSupport_of_mutuallySingular`,
  `mutuallySingular_iff_exists_disjoint_isMeasureSupport`.
* 1D cover & left-sided differentiation: `exists_subfinset_union_Ioo_eq_and_card_Ioc_le_two`,
  `ae_measure_Ioc_sub_pos`, `leftRatioENNReal`, `leftRatioLimsup`, `measurable_leftRatioENNReal`,
  `measurable_leftRatioLimsup`, `ae_tendsto_leftRatioENNReal_zero_of_mutuallySingular`,
  `ae_tendsto_leftRatioENNReal_one_of_mutuallySingular`, `measure_leftRatioLimsup_ne_one_eq_zero`,
  `measure_leftRatioLimsup_eq_one_eq_zero`, `isMeasureSupport_leftRatioLimsup`.
* Predictable shift & random Stieltjes supports: `measurable_predictable_sub_const`,
  `measurableSet_timeSlice_of_predictable`, `predictableLeftRatio`, `predictableSupportSet`,
  `measurable_predictableLeftRatio`, `measurableSet_predictableSupportSet`,
  `exists_disjoint_predictable_supports_of_mutuallySingular`,
  `ae_setLIntegral_compl_predictableSupportSet_eq_zero`,
  `ae_setLIntegral_predictableSupportSet_eq_zero`,
  `ae_setIntegral_compl_predictableSupportSet_eq_zero`,
  `ae_setIntegral_predictableSupportSet_eq_zero`,
  `ae_setLIntegral_Ioc_eq_zero_of_vanish_predictableSupportSet`,
  `ae_setLIntegral_Ioc_eq_zero_of_vanish_compl_predictableSupportSet`,
  `ae_setIntegral_Ioc_eq_zero_of_vanish_predictableSupportSet`,
  `ae_setIntegral_Ioc_eq_zero_of_vanish_compl_predictableSupportSet`,
  `exists_predictable_support_stieltjes`.
* Witnesses: `isMeasureSupport_dirac_singleton`, `not_isMeasureSupport_dirac_ne`,
  `exists_mutuallySingular_stieltjes_disjoint_predictable_supports`,
  `not_mutuallySingular_clock_stieltjes_self`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Measure supports -/

section MeasureSupport

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {C D : Set α}

/-- A set `C` is a **measure support** of `μ` if `C` is measurable and `μ Cᶜ = 0`. -/
def IsMeasureSupport (μ : Measure α) (C : Set α) : Prop := MeasurableSet C ∧ μ Cᶜ = 0

/-- Definitional expansion of `IsMeasureSupport`. -/
theorem isMeasureSupport_def (μ : Measure α) (C : Set α) :
    IsMeasureSupport μ C = (MeasurableSet C ∧ μ Cᶜ = 0) := rfl

@[simp, grind =]
theorem isMeasureSupport_iff : IsMeasureSupport μ C ↔ MeasurableSet C ∧ μ Cᶜ = 0 := .rfl

/-- The whole space `Set.univ` is a measure support of every measure `μ`. -/
theorem isMeasureSupport_univ (μ : Measure α) : IsMeasureSupport μ univ := ⟨.univ, by simp⟩

theorem IsMeasureSupport.measurableSet (h : IsMeasureSupport μ C) : MeasurableSet C := h.1

theorem IsMeasureSupport.measure_compl (h : IsMeasureSupport μ C) : μ Cᶜ = 0 := h.2

/-- Any measurable superset of a measure support of `μ` is again a measure support of `μ`. -/
theorem IsMeasureSupport.mono (h : IsMeasureSupport μ C) (hD : MeasurableSet D) (hCD : C ⊆ D) :
    IsMeasureSupport μ D := ⟨hD, measure_mono_null (compl_subset_compl.mpr hCD) h.2⟩

/-- The intersection of two measure supports of `μ` is a measure support of `μ`. -/
theorem IsMeasureSupport.inter (hC : IsMeasureSupport μ C) (hD : IsMeasureSupport μ D) :
    IsMeasureSupport μ (C ∩ D) :=
  ⟨hC.1.inter hD.1, by rw [compl_inter]; exact measure_union_null hC.2 hD.2⟩

/-- Restricting `μ` to one of its measure supports leaves `μ` unchanged. -/
theorem IsMeasureSupport.restrict_eq_self (h : IsMeasureSupport μ C) : μ.restrict C = μ :=
  Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr h.2)

/-- Restricting `μ` to the complement of a measure support gives the zero measure. -/
theorem IsMeasureSupport.restrict_compl_eq_zero (h : IsMeasureSupport μ C) : μ.restrict Cᶜ = 0 :=
  Measure.restrict_eq_zero.mpr h.2

/-- For mutually singular measures `μ ⟂ₘ ν`, `h.nullSetᶜ` is a measure support of `μ`. -/
theorem IsMeasureSupport.of_mutuallySingular_compl (h : μ ⟂ₘ ν) : IsMeasureSupport μ h.nullSetᶜ :=
  ⟨h.measurableSet_nullSet.compl, by simpa only [compl_compl] using h.measure_nullSet⟩

/-- For mutually singular measures `μ ⟂ₘ ν`, `h.nullSet` is a measure support of `ν`. -/
theorem IsMeasureSupport.of_mutuallySingular (h : μ ⟂ₘ ν) : IsMeasureSupport ν h.nullSet :=
  ⟨h.measurableSet_nullSet, h.measure_compl_nullSet⟩

/-- Measures admitting disjoint measure supports are mutually singular. -/
theorem IsMeasureSupport.mutuallySingular_of_disjoint (hμ : IsMeasureSupport μ C)
    (hν : IsMeasureSupport ν D) (hdisj : Disjoint C D) : μ ⟂ₘ ν :=
  ⟨Cᶜ, hμ.1.compl, hμ.2, by rw [compl_compl]; exact measure_mono_null hdisj.subset_compl_right hν.2⟩

/-- Mutually singular measures admit complementary disjoint measure supports partitioning `univ`. -/
theorem exists_disjoint_isMeasureSupport_of_mutuallySingular (h : μ ⟂ₘ ν) :
    ∃ C D, IsMeasureSupport μ C ∧ IsMeasureSupport ν D ∧ Disjoint C D ∧ C ∪ D = univ :=
  ⟨h.nullSetᶜ, h.nullSet, .of_mutuallySingular_compl h, .of_mutuallySingular h,
    disjoint_compl_left, compl_union_self _⟩

/-- Two measures are mutually singular if and only if they admit disjoint measure supports. -/
theorem mutuallySingular_iff_exists_disjoint_isMeasureSupport :
    μ ⟂ₘ ν ↔ ∃ C D, IsMeasureSupport μ C ∧ IsMeasureSupport ν D ∧ Disjoint C D :=
  ⟨fun h ↦ let ⟨C, D, hC, hD, hd, _⟩ := exists_disjoint_isMeasureSupport_of_mutuallySingular h
      ⟨C, D, hC, hD, hd⟩,
    fun ⟨_, _, hC, hD, hd⟩ ↦ hC.mutuallySingular_of_disjoint hD hd⟩

end MeasureSupport

/-! ### 1D minimal interval cover lemma and left-sided differentiation on `ℝ` -/

section IntervalCoverAndDifferentiation

/-- **1D Minimal Interval Cover Lemma**: from any finite family of open intervals
`{(l i, r i) : i ∈ s}` in `ℝ`, one can extract a subfinset `t ⊆ s` covering the exact same open
union such that every point `z : ℝ` belongs to at most `2` half-open intervals `(l i, r i]`
with `i ∈ t`. -/
theorem exists_subfinset_union_Ioo_eq_and_card_Ioc_le_two {ι : Type*} (s : Finset ι)
    (l r : ι → ℝ) :
    ∃ t ⊆ s, (⋃ i ∈ t, Ioo (l i) (r i)) = (⋃ i ∈ s, Ioo (l i) (r i)) ∧
      ∀ z : ℝ, (t.filter fun i ↦ z ∈ Ioc (l i) (r i)).card ≤ 2 := by
  classical
  let covers : Finset (Finset ι) :=
    s.powerset.filter fun u ↦ (⋃ i ∈ u, Ioo (l i) (r i)) = ⋃ i ∈ s, Ioo (l i) (r i)
  obtain ⟨t, ht_mem, ht_min⟩ := covers.exists_min_image Finset.card ⟨s, by simp [covers]⟩
  simp only [covers, Finset.mem_filter, Finset.mem_powerset] at ht_mem
  refine ⟨t, ht_mem.1, ht_mem.2, fun z ↦ ?_⟩
  by_contra hgt; push Not at hgt
  let f : Finset ι := t.filter fun i ↦ z ∈ Ioc (l i) (r i)
  have hf_ne : f.Nonempty := Finset.card_pos.mp (by change 2 < f.card at hgt; omega)
  obtain ⟨imin, himin_mem, himin_le⟩ := f.exists_min_image l hf_ne
  obtain ⟨imax, himax_mem, himax_ge⟩ := f.exists_max_image r hf_ne
  obtain ⟨k, hk_mem, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt Finset.card_le_two (show 2 < f.card from hgt))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
  have himin_er : imin ∈ t.erase k :=
    Finset.mem_erase.mpr ⟨Ne.symm hk_not.1, (Finset.mem_filter.mp himin_mem).1⟩
  have himax_er : imax ∈ t.erase k :=
    Finset.mem_erase.mpr ⟨Ne.symm hk_not.2, (Finset.mem_filter.mp himax_mem).1⟩
  have hcover_er : (⋃ i ∈ t.erase k, Ioo (l i) (r i)) = ⋃ i ∈ s, Ioo (l i) (r i) := by
    rw [← ht_mem.2]
    refine Subset.antisymm (biUnion_subset_biUnion_left fun _ hi ↦ Finset.erase_subset k t hi)
      (iUnion₂_subset fun i hi x hx ↦ ?_)
    by_cases hik : i = k
    · subst hik; rcases lt_or_ge x z with hxz | hzx
      · exact mem_biUnion himin_er ⟨lt_of_le_of_lt (himin_le i hk_mem) hx.1,
          lt_of_lt_of_le hxz (Finset.mem_filter.mp himin_mem).2.2⟩
      · exact mem_biUnion himax_er ⟨lt_of_lt_of_le (Finset.mem_filter.mp himax_mem).2.1 hzx,
          lt_of_lt_of_le hx.2 (himax_ge i hk_mem)⟩
    · exact mem_biUnion (Finset.mem_erase.mpr ⟨hik, hi⟩) hx
  exact (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hk_mem).1).not_ge <|
    ht_min (t.erase k) (by
      simp only [covers, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset k t).trans ht_mem.1, hcover_er⟩)

private lemma sum_measure_Ioc_le_two_mul {ι : Type*} (ρ : Measure ℝ) (t : Finset ι)
    (l r : ι → ℝ) (hmult : ∀ z : ℝ, (t.filter fun i ↦ z ∈ Ioc (l i) (r i)).card ≤ 2) :
    ∑ i ∈ t, ρ (Ioc (l i) (r i)) ≤ 2 * ρ (⋃ i ∈ t, Ioc (l i) (r i)) := by
  have hpt : ∀ z : ℝ, ∑ i ∈ t, (Ioc (l i) (r i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
      (⋃ i ∈ t, Ioc (l i) (r i)).indicator (fun _ ↦ (2 : ℝ≥0∞)) z := fun z ↦ by
    by_cases hz : z ∈ ⋃ i ∈ t, Ioc (l i) (r i)
    · rw [indicator_of_mem hz, show ∑ i ∈ t, (Ioc (l i) (r i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
          ((t.filter fun i ↦ z ∈ Ioc (l i) (r i)).card : ℝ≥0∞) by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : z ∈ Ioc (l i) (r i) <;> simp [h]]
      exact_mod_cast hmult z
    · rw [indicator_of_notMem hz, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff]
      exact fun i hi ↦ indicator_of_notMem (fun hzi ↦ hz (mem_biUnion hi hzi)) _
  rw [show ∑ i ∈ t, ρ (Ioc (l i) (r i)) =
        ∫⁻ z, ∑ i ∈ t, (Ioc (l i) (r i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂ρ by
      rw [lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc]
      exact Finset.sum_congr rfl fun _ _ ↦ (lintegral_indicator_one measurableSet_Ioc).symm,
    ← lintegral_indicator_const (t.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioc)]
  exact lintegral_mono hpt

/-- For any measure `μ` on `ℝ` and any step size `δ > 0`, `μ`-almost every point `x : ℝ` has
strictly positive left-neighborhood mass `0 < μ (Ioc (x - δ) x)`. -/
theorem ae_measure_Ioc_sub_pos (μ : Measure ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂μ, 0 < μ (Ioc (x - δ) x) := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < μ (Ioc (x - δ) x)} =
      ⋃ k : ℤ, ({x : ℝ | μ (Ioc (x - δ) x) = 0} ∩
        Ioc ((k : ℝ) * (δ / 2)) (((k : ℝ) + 1) * (δ / 2))) by
    ext x; simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero, mem_iUnion, mem_inter_iff, mem_Ioc]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    let k : ℤ := ⌈x / (δ / 2)⌉ - 1
    refine ⟨k, hx, (lt_div_iff₀ (half_pos hδ)).mp ?_, (div_le_iff₀ (half_pos hδ)).mp ?_⟩
    · simp only [k, Int.cast_sub, Int.cast_one]; linarith [Int.ceil_lt_add_one (x / (δ / 2))]
    · simp only [k, Int.cast_sub, Int.cast_one, sub_add_cancel]; exact Int.le_ceil _]
  refine measure_iUnion_null fun k ↦ ?_
  let S : Set ℝ := {x : ℝ | μ (Ioc (x - δ) x) = 0} ∩
    Ioc ((k : ℝ) * (δ / 2)) (((k : ℝ) + 1) * (δ / 2))
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [S, hS]
  · have hbdd : BddAbove S := ⟨((k : ℝ) + 1) * (δ / 2), fun _ hy ↦ hy.2.2⟩
    let s : ℝ := sSup S
    have hs_le : s ≤ ((k : ℝ) + 1) * (δ / 2) := csSup_le hS fun _ hy ↦ hy.2.2
    by_cases hs_mem : s ∈ S
    · exact measure_mono_null (s := S) (t := Ioc (s - δ) s)
        (fun y hy ↦ ⟨by linarith [hy.2.1], le_csSup hbdd hy⟩) hs_mem.1
    · choose x hx_mem hx_gt using fun m : ℕ ↦
        exists_lt_of_lt_csSup hS (sub_lt_self s (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity))
      refine measure_mono_null (s := S) (t := ⋃ m : ℕ, Ioc (x m - δ) (x m)) (fun y hy ↦ ?_)
        (measure_iUnion_null fun m ↦ (hx_mem m).1)
      have hylt : y < s := lt_of_le_of_ne (le_csSup hbdd hy) fun hys ↦ hs_mem (hys ▸ hy)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hylt)
      exact mem_iUnion.mpr ⟨m, by linarith [(hx_mem m).2.2, hy.2.1], by linarith [hx_gt m]⟩

/-- The `n`-th left-sided mass ratio `μ (Ioc (x - 1/(n+1)) x) / (μ + ν) (Ioc (x - 1/(n+1)) x)`. -/
noncomputable def leftRatioENNReal (μ ν : Measure ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  μ (Ioc (x - 1 / ((n : ℝ) + 1)) x) / (μ + ν) (Ioc (x - 1 / ((n : ℝ) + 1)) x)

/-- Definitional expansion of `leftRatioENNReal`. -/
theorem leftRatioENNReal_def (μ ν : Measure ℝ) (n : ℕ) (x : ℝ) :
    leftRatioENNReal μ ν n x =
      μ (Ioc (x - 1 / ((n : ℝ) + 1)) x) / (μ + ν) (Ioc (x - 1 / ((n : ℝ) + 1)) x) := rfl

/-- The upper limit along `n → ∞` of `leftRatioENNReal μ ν n x` in `ℝ≥0∞`. -/
noncomputable def leftRatioLimsup (μ ν : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun n ↦ leftRatioENNReal μ ν n x) Filter.atTop

/-- Definitional expansion of `leftRatioLimsup`. -/
theorem leftRatioLimsup_def (μ ν : Measure ℝ) (x : ℝ) :
    leftRatioLimsup μ ν x = Filter.limsup (fun n ↦ leftRatioENNReal μ ν n x) Filter.atTop := rfl

private lemma measurable_measure_Ioc_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ) (hδ : 0 ≤ δ) :
    Measurable fun x : ℝ ↦ μ (Ioc (x - δ) x) := by
  have hcdf : Measurable fun x : ℝ ↦ μ.real (Iic x) :=
    Monotone.measurable fun _ _ hab ↦ measureReal_mono (Iic_subset_Iic.mpr hab) (measure_ne_top μ _)
  exact (show (fun x : ℝ ↦ μ (Ioc (x - δ) x)) =
      fun x : ℝ ↦ ENNReal.ofReal (μ.real (Iic x) - μ.real (Iic (x - δ))) by
    ext x
    rw [← measureReal_sdiff (Iic_subset_Iic.mpr (sub_le_self x hδ)) measurableSet_Iic,
      Iic_sdiff_Iic, ofReal_measureReal]) ▸
    (hcdf.sub (hcdf.comp (measurable_id.sub measurable_const))).ennreal_ofReal

/-- For finite Borel measures `μ, ν` on `ℝ`, `leftRatioENNReal μ ν n` is Borel measurable. -/
theorem measurable_leftRatioENNReal (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) : Measurable (leftRatioENNReal μ ν n) :=
  (measurable_measure_Ioc_sub μ _ (by positivity)).div
    (measurable_measure_Ioc_sub (μ + ν) _ (by positivity))

/-- For finite Borel measures `μ, ν` on `ℝ`, `leftRatioLimsup μ ν` is Borel measurable. -/
theorem measurable_leftRatioLimsup (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Measurable (leftRatioLimsup μ ν) := Measurable.limsup (measurable_leftRatioENNReal μ ν)

private lemma exists_open_interval_ratio_bound {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ≥0} {U : Set ℝ} (hU : IsOpen U) {x : ℝ}
    (hxU : x ∈ U) (hxE : ∀ N : ℕ, ∃ n ≥ N, (c : ℝ≥0∞) < leftRatioENNReal μ ν n x) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ Ioc a b ⊆ U ∧ (c : ℝ≥0∞) * ν (Ioc a b) ≤ μ (Ioc a b) := by
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
  obtain ⟨n, hnN, hcn⟩ := hxE N
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (by dsimp [δ]; gcongr) hN
  let a : ℝ := x - δ
  have hden_ne_zero : (μ + ν) (Ioc a x) ≠ 0 := fun h0 ↦ by
    have hμ0 : μ (Ioc a x) = 0 := (add_eq_zero.mp (add_apply μ ν (Ioc a x) ▸ h0)).1
    dsimp only [leftRatioENNReal] at hcn
    rw [show x - 1 / ((n : ℝ) + 1) = a from rfl, hμ0, ENNReal.zero_div] at hcn
    exact not_lt_of_ge zero_le hcn
  have hstrict : (c : ℝ≥0∞) * (μ + ν) (Ioc a x) < μ (Ioc a x) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hden_ne_zero) (Or.inl (measure_ne_top (μ + ν) _))).mp hcn
  have hinter : (⋂ m : ℕ, Ioc a (x + 1 / ((m : ℝ) + 1))) = Ioc a x := by
    ext y; simp only [mem_iInter, mem_Ioc]
    refine ⟨fun hy ↦ ⟨(hy 0).1, ?_⟩, fun hy m ↦ ⟨hy.1,
      le_trans hy.2 (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])⟩⟩
    by_contra hlt; push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); linarith [(hy m).2]
  have htend : Tendsto (fun m : ℕ ↦ (μ + ν) (Ioc a (x + 1 / ((m : ℝ) + 1)))) atTop
      (𝓝 ((μ + ν) (Ioc a x))) :=
    hinter ▸ tendsto_measure_iInter_atTop (fun _ ↦ nullMeasurableSet_Ioc)
      (fun _ _ hij ↦ Ioc_subset_Ioc_right (by gcongr)) ⟨0, measure_ne_top (μ + ν) _⟩
  obtain ⟨m, hm1, hm2⟩ :=
    (((ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.coe_ne_top)).eventually
      (gt_mem_nhds hstrict)).and
      ((eventually_atTop (p := fun m : ℕ ↦ 1 / ((m : ℝ) + 1) < r)).mpr
        ⟨N, fun m hm ↦ lt_of_le_of_lt (by gcongr) hN⟩)).exists
  let b : ℝ := x + 1 / ((m : ℝ) + 1)
  have hxb : x < b := lt_add_of_pos_right x (by positivity)
  refine ⟨a, b, ⟨sub_lt_self x (by positivity), hxb⟩, fun y hy ↦ hrU ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · calc (c : ℝ≥0∞) * ν (Ioc a b)
        ≤ (c : ℝ≥0∞) * (μ + ν) (Ioc a b) := by rw [add_apply]; gcongr; exact le_add_left le_rfl
      _ ≤ μ (Ioc a x) := hm1.le
      _ ≤ μ (Ioc a b) := measure_mono (Ioc_subset_Ioc_right hxb.le)

private lemma measure_frequently_leftRatioENNReal_gt_eq_zero {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ⟂ₘ ν) {c : ℝ≥0} (hc : 0 < c) :
    ν {x : ℝ | ∀ N : ℕ, ∃ n ≥ N, (c : ℝ≥0∞) < leftRatioENNReal μ ν n x} = 0 := by
  let E : Set ℝ := {x : ℝ | ∀ N : ℕ, ∃ n ≥ N, (c : ℝ≥0∞) < leftRatioENNReal μ ν n x}
  have hE_meas : MeasurableSet E :=
    (show E = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n),
        (leftRatioENNReal μ ν n) ⁻¹' Ioi (c : ℝ≥0∞) by ext x; simp [E]) ▸
      .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun _ ↦
        measurable_leftRatioENNReal μ ν n measurableSet_Ioi
  let A : Set ℝ := E ∩ hμν.nullSet
  suffices hA_zero : ν A = 0 by
    refine le_antisymm ?_ zero_le
    calc ν E ≤ ν (A ∪ hμν.nullSetᶜ) := measure_mono fun x hx ↦
            (Classical.em (x ∈ hμν.nullSet)).imp (fun h ↦ ⟨hx, h⟩) id
      _ ≤ ν A + ν hμν.nullSetᶜ := measure_union_le _ _
      _ = 0 := by simp [hA_zero, hμν.measure_compl_nullSet]
  rw [(hE_meas.inter hμν.measurableSet_nullSet).measure_eq_iSup_isCompact_of_ne_top
    (measure_ne_top ν A)]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun K hKA ↦ iSup_le fun hK_comp ↦ le_of_eq ?_)
  have hmul_zero : (c : ℝ≥0∞) * ν K = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') ENNReal.ofNat_ne_top
    obtain ⟨U, hSU, hU_open, hμU⟩ :=
      hμν.nullSet.exists_isOpen_lt_of_lt ((ε : ℝ≥0∞) / 2) (by rwa [hμν.measure_nullSet])
    choose a b hab using fun x (hxK : x ∈ K) ↦
      exists_open_interval_ratio_bound hU_open (hSU (hKA hxK).2) (hKA hxK).1
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ Ioo (a x.1 x.2) (b x.1 x.2))
      (fun _ ↦ isOpen_Ioo) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, (hab x hx).1⟩)
    obtain ⟨t, _, ht_eq, ht_mult⟩ := exists_subfinset_union_Ioo_eq_and_card_Ioc_le_two s
      (fun x : K ↦ a x.1 x.2) (fun x : K ↦ b x.1 x.2)
    have hK_t : K ⊆ ⋃ i ∈ t, Ioc (a i.1 i.2) (b i.1 i.2) :=
      hs.trans (ht_eq.symm.subset.trans (iUnion₂_mono fun _ _ ↦ Ioo_subset_Ioc_self))
    have ht_U : (⋃ i ∈ t, Ioc (a i.1 i.2) (b i.1 i.2)) ⊆ U :=
      iUnion₂_subset fun i _ ↦ (hab i.1 i.2).2.1
    calc (c : ℝ≥0∞) * ν K
        ≤ (c : ℝ≥0∞) * ν (⋃ i ∈ t, Ioc (a i.1 i.2) (b i.1 i.2)) := by gcongr
      _ ≤ (c : ℝ≥0∞) * ∑ i ∈ t, ν (Ioc (a i.1 i.2) (b i.1 i.2)) := by
          gcongr; exact measure_biUnion_finset_le _ _
      _ = ∑ i ∈ t, (c : ℝ≥0∞) * ν (Ioc (a i.1 i.2) (b i.1 i.2)) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ t, μ (Ioc (a i.1 i.2) (b i.1 i.2)) :=
          Finset.sum_le_sum fun i _ ↦ (hab i.1 i.2).2.2
      _ ≤ 2 * μ (⋃ i ∈ t, Ioc (a i.1 i.2) (b i.1 i.2)) := sum_measure_Ioc_le_two_mul μ t _ _ ht_mult
      _ ≤ 2 * μ U := by gcongr
      _ ≤ 2 * ((ε : ℝ≥0∞) / 2) := by gcongr
      _ = ε := ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top
  exact (mul_eq_zero.mp hmul_zero).resolve_left (ENNReal.coe_ne_zero.mpr hc.ne')

/-- **Left-sided differentiation of mutually singular finite Borel measures (zero limit)**:
if `μ ⟂ₘ ν` are finite Borel measures on `ℝ`, then `leftRatioENNReal μ ν n x → 0` for `ν`-almost
every `x : ℝ`. -/
theorem ae_tendsto_leftRatioENNReal_zero_of_mutuallySingular {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ⟂ₘ ν) :
    ∀ᵐ x ∂ν, Tendsto (fun n ↦ leftRatioENNReal μ ν n x) atTop (𝓝 0) := by
  have hall : ∀ᵐ x ∂ν, ∀ k : ℕ,
      ∃ N : ℕ, ∀ n ≥ N, leftRatioENNReal μ ν n x ≤ ((1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [ae_all_iff]; intro k
    have h0' : ∀ᵐ x ∂ν, ¬ ∀ N : ℕ, ∃ n ≥ N,
        ((1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) < leftRatioENNReal μ ν n x :=
      mem_ae_iff.mpr (by
        simpa only [compl_ofPred, not_not] using
          measure_frequently_leftRatioENNReal_gt_eq_zero hμν
            (c := 1 / ((k : ℝ≥0) + 1)) (by positivity))
    filter_upwards [h0'] with x hx; push Not at hx; exact hx
  filter_upwards [hall] with x hx
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨0, le_top⟩
    · lift ε to ℝ≥0 using hε_top
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hε))
      exact ⟨k, by exact_mod_cast hk.le⟩
  obtain ⟨N, hN⟩ := hx k; exact eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).trans hk⟩

/-- **Left-sided differentiation of mutually singular finite Borel measures (unit limit)**:
if `μ ⟂ₘ ν` are finite Borel measures on `ℝ`, then `leftRatioENNReal μ ν n x → 1` for `μ`-almost
every `x : ℝ`. -/
theorem ae_tendsto_leftRatioENNReal_one_of_mutuallySingular {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ⟂ₘ ν) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ leftRatioENNReal μ ν n x) atTop (𝓝 1) := by
  have hpos : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < μ (Ioc (x - 1 / ((n : ℝ) + 1)) x) :=
    ae_all_iff.mpr fun _ ↦ ae_measure_Ioc_sub_pos μ (by positivity)
  filter_upwards [ae_tendsto_leftRatioENNReal_zero_of_mutuallySingular hμν.symm, hpos]
    with x hxz hxp
  have hsub : ∀ n : ℕ, leftRatioENNReal μ ν n x = 1 - leftRatioENNReal ν μ n x := fun n ↦ by
    let I : Set ℝ := Ioc (x - 1 / ((n : ℝ) + 1)) x
    have hden_ne_zero : (μ + ν) I ≠ 0 := by
      rw [add_apply]; exact ne_of_gt (lt_of_lt_of_le (hxp n) (le_add_right le_rfl))
    have hsum : leftRatioENNReal μ ν n x + leftRatioENNReal ν μ n x = 1 := by
      simp only [leftRatioENNReal, add_comm ν μ]
      rw [← ENNReal.add_div, ← add_apply, ENNReal.div_self hden_ne_zero (measure_ne_top (μ + ν) I)]
    exact ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_left le_rfl)) hsum
  simp_rw [hsub]
  simpa only [tsub_zero] using
    ENNReal.Tendsto.sub tendsto_const_nhds hxz (Or.inl ENNReal.one_ne_top)

/-- For mutually singular finite Borel measures `μ ⟂ₘ ν` on `ℝ`, the complement of
`{x | leftRatioLimsup μ ν x = 1}` has `μ`-measure zero. -/
theorem measure_leftRatioLimsup_ne_one_eq_zero {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ⟂ₘ ν) :
    μ {x : ℝ | leftRatioLimsup μ ν x = 1}ᶜ = 0 := by
  rw [← mem_ae_iff]
  exact (ae_tendsto_leftRatioENNReal_one_of_mutuallySingular hμν).mono fun _ hx ↦ hx.limsup_eq

/-- For mutually singular finite Borel measures `μ ⟂ₘ ν` on `ℝ`, `{x | leftRatioLimsup μ ν x = 1}`
has `ν`-measure zero. -/
theorem measure_leftRatioLimsup_eq_one_eq_zero {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ⟂ₘ ν) :
    ν {x : ℝ | leftRatioLimsup μ ν x = 1} = 0 := by
  rw [← compl_compl {x : ℝ | leftRatioLimsup μ ν x = 1}, ← mem_ae_iff]
  filter_upwards [ae_tendsto_leftRatioENNReal_zero_of_mutuallySingular hμν] with x hx
  simp only [mem_compl_iff, mem_ofPred_eq, leftRatioLimsup, hx.limsup_eq, zero_ne_one,
    not_false_eq_true]

/-- For mutually singular finite Borel measures `μ ⟂ₘ ν` on `ℝ`, `{x | leftRatioLimsup μ ν x = 1}`
is a measure support of `μ`. -/
theorem isMeasureSupport_leftRatioLimsup {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ⟂ₘ ν) :
    IsMeasureSupport μ {x : ℝ | leftRatioLimsup μ ν x = 1} :=
  ⟨measurable_leftRatioLimsup μ ν (measurableSet_singleton 1),
    measure_leftRatioLimsup_ne_one_eq_zero hμν⟩

end IntervalCoverAndDifferentiation

/-! ### Predictable backward time shifts and time slices -/

section PredictableShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Predictable backward time shift**: for any filtration `ℱ` on `ℝ≥0` and lag `δ : ℝ≥0`, the
truncated backward shift `(t, ω) ↦ (t - δ, ω)` is `(ℱ.predictable, ℱ.predictable)`-measurable. -/
theorem measurable_predictable_sub_const (ℱ : Filtration ℝ≥0 mΩ) (δ : ℝ≥0) :
    Measurable[ℱ.predictable, ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 - δ, p.2)) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun i A hA ↦ ?_)
  · rw [MeasurableSpace.map_def,
      show (fun p : ℝ≥0 × Ω ↦ (p.1 - δ, p.2)) ⁻¹' ({⊥} ×ˢ A) = ({⊥} ×ˢ A) ∪ (Ioc 0 δ ×ˢ A) by
        ext ⟨t, ω⟩
        simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_union, mem_Ioc,
          NNReal.bot_eq_zero, tsub_eq_zero_iff_le]
        exact ⟨fun ⟨ht, hω⟩ ↦ (eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t)).elim
            (fun ht0 ↦ Or.inl ⟨ht0.symm, hω⟩) (fun ht0 ↦ Or.inr ⟨⟨ht0, ht⟩, hω⟩),
          fun h ↦ h.elim (fun ⟨ht0, hω⟩ ↦ ⟨ht0 ▸ bot_le, hω⟩) (fun ⟨⟨_, ht⟩, hω⟩ ↦ ⟨ht, hω⟩)⟩]
    exact (measurableSet_predictable_singleton_bot_prod hA).union
      (measurableSet_predictable_Ioc_prod 0 δ hA)
  · rw [MeasurableSpace.map_def,
      show (fun p : ℝ≥0 × Ω ↦ (p.1 - δ, p.2)) ⁻¹' (Ioi i ×ˢ A) = Ioi (i + δ) ×ˢ A by
        ext ⟨t, ω⟩; simp only [mem_preimage, mem_prod, mem_Ioi, lt_tsub_iff_right]]
    exact measurableSet_predictable_Ioi_prod (ℱ.mono le_self_add _ hA)

/-- Every fixed-sample-point time slice `{t : ℝ≥0 | (t, ω) ∈ s}` of a predictable set
`s ∈ ℱ.predictable` is Borel measurable in `ℝ≥0`. -/
theorem measurableSet_timeSlice_of_predictable {ℱ : Filtration ℝ≥0 mΩ} {s : Set (ℝ≥0 × Ω)}
    (hs : MeasurableSet[ℱ.predictable] s) (ω : Ω) :
    MeasurableSet {t : ℝ≥0 | (t, ω) ∈ s} := by
  have hmeas : Measurable[inferInstance, ℱ.predictable] (fun t : ℝ≥0 ↦ (t, ω)) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
    refine measurableSpace_le_predictable_of_measurableSet (fun A _ ↦ ?_) (fun i A _ ↦ ?_)
    · rw [MeasurableSpace.map_def]; by_cases hω : ω ∈ A <;>
        [rw [show (fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' ({⊥} ×ˢ A) = {0} by ext t; simp [hω]];
         rw [show (fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' ({⊥} ×ˢ A) = ∅ by ext t; simp [hω]]] <;> simp
    · rw [MeasurableSpace.map_def]; by_cases hω : ω ∈ A
      · rw [show (fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' (Ioi i ×ˢ A) = Ioi i by ext t; simp [hω]]
        exact measurableSet_Ioi
      · rw [show (fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' (Ioi i ×ˢ A) = ∅ by ext t; simp [hω]]; simp
  exact hmeas hs

end PredictableShift

/-! ### Predictable supports for random Stieltjes measures -/

section PredictableSupportStieltjes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The `n`-th predictable left-sided increment ratio in `ℝ≥0∞` for random Stieltjes functions
`A, B : Ω → StieltjesFunction ℝ`, evaluated at `p = (t, ω) : ℝ≥0 × Ω` using `t - 1 / (n + 1)`
in `ℝ≥0`. -/
noncomputable def predictableLeftRatio (A B : Ω → StieltjesFunction ℝ) (n : ℕ)
    (p : ℝ≥0 × Ω) : ℝ≥0∞ :=
  let δ : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let s : ℝ := ((p.1 - δ : ℝ≥0) : ℝ)
  ENNReal.ofReal (A p.2 (p.1 : ℝ) - A p.2 s) /
    (ENNReal.ofReal (A p.2 (p.1 : ℝ) - A p.2 s) + ENNReal.ofReal (B p.2 (p.1 : ℝ) - B p.2 s))

/-- Definitional expansion of `predictableLeftRatio`. -/
theorem predictableLeftRatio_def (A B : Ω → StieltjesFunction ℝ) (n : ℕ) (p : ℝ≥0 × Ω) :
    predictableLeftRatio A B n p =
      let δ : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
      let s : ℝ := ((p.1 - δ : ℝ≥0) : ℝ)
      ENNReal.ofReal (A p.2 (p.1 : ℝ) - A p.2 s) /
        (ENNReal.ofReal (A p.2 (p.1 : ℝ) - A p.2 s) +
          ENNReal.ofReal (B p.2 (p.1 : ℝ) - B p.2 s)) := rfl

/-- The canonical predictable support set of `A` relative to `B`, defined as the set of `(t, ω)`
where `limsup_{n → ∞} predictableLeftRatio A B n (t, ω) = 1`. -/
noncomputable def predictableSupportSet (A B : Ω → StieltjesFunction ℝ) : Set (ℝ≥0 × Ω) :=
  {p | Filter.limsup (fun n ↦ predictableLeftRatio A B n p) Filter.atTop = 1}

/-- Definitional expansion of `predictableSupportSet`. -/
theorem predictableSupportSet_def (A B : Ω → StieltjesFunction ℝ) :
    predictableSupportSet A B =
      {p | Filter.limsup (fun n ↦ predictableLeftRatio A B n p) Filter.atTop = 1} := rfl

@[simp, grind =]
theorem mem_predictableSupportSet {A B : Ω → StieltjesFunction ℝ} {p : ℝ≥0 × Ω} :
    p ∈ predictableSupportSet A B ↔
      Filter.limsup (fun n ↦ predictableLeftRatio A B n p) Filter.atTop = 1 := .rfl

/-- If `A` and `B` are `ℱ`-predictable random Stieltjes functions, then `predictableLeftRatio A B n`
is `ℱ.predictable`-measurable for every `n : ℕ`. -/
theorem measurable_predictableLeftRatio {ℱ : Filtration ℝ≥0 mΩ}
    {A B : Ω → StieltjesFunction ℝ} (hA : ℱ.IsPredictable (fun t ω ↦ A ω (t : ℝ)))
    (hB : ℱ.IsPredictable (fun t ω ↦ B ω (t : ℝ))) (n : ℕ) :
    Measurable[ℱ.predictable] (predictableLeftRatio A B n) := by
  let hshift := measurable_predictable_sub_const ℱ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hA' : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ A p.2 (p.1 : ℝ)) := hA
  have hB' : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ B p.2 (p.1 : ℝ)) := hB
  exact ((hA'.sub (hA'.comp hshift)).ennreal_ofReal).div
    (((hA'.sub (hA'.comp hshift)).ennreal_ofReal).add ((hB'.sub (hB'.comp hshift)).ennreal_ofReal))

/-- If `A` and `B` are `ℱ`-predictable random Stieltjes functions, then `predictableSupportSet A B`
belongs to `ℱ.predictable`. -/
theorem measurableSet_predictableSupportSet {ℱ : Filtration ℝ≥0 mΩ}
    {A B : Ω → StieltjesFunction ℝ} (hA : ℱ.IsPredictable (fun t ω ↦ A ω (t : ℝ)))
    (hB : ℱ.IsPredictable (fun t ω ↦ B ω (t : ℝ))) :
    MeasurableSet[ℱ.predictable] (predictableSupportSet A B) :=
  (Measurable.limsup (measurable_predictableLeftRatio hA hB)) (measurableSet_singleton 1)

private lemma predictableLeftRatio_eventuallyEq_leftRatioENNReal
    (A B : Ω → StieltjesFunction ℝ) (T : ℝ≥0) (ω : Ω) {t : ℝ≥0}
    (ht : (t : ℝ) ∈ Ioc (0 : ℝ) (T : ℝ)) :
    (fun n ↦ predictableLeftRatio A B n (t, ω)) =ᶠ[atTop]
      fun n ↦ leftRatioENNReal ((A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)))
        ((B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))) n (t : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht.1
  filter_upwards [eventually_ge_atTop N] with n hn
  have hδ_lt : 1 / ((n : ℝ) + 1) < (t : ℝ) := lt_of_le_of_lt (by gcongr) hN
  let δ : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hs_eq : ((t - δ : ℝ≥0) : ℝ) = (t : ℝ) - 1 / ((n : ℝ) + 1) := by
    rw [NNReal.coe_sub (show δ ≤ t from hδ_lt.le)]; rfl
  have hmeas (f : StieltjesFunction ℝ) :
      (f.measure.restrict (Ioc (0 : ℝ) (T : ℝ))) (Ioc ((t : ℝ) - 1 / ((n : ℝ) + 1)) (t : ℝ)) =
        ENNReal.ofReal (f (t : ℝ) - f ((t : ℝ) - 1 / ((n : ℝ) + 1))) := by
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (by linarith) ht.2), f.measure_Ioc]
  simp only [predictableLeftRatio, leftRatioENNReal, add_apply, δ, hs_eq, hmeas]

private lemma measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular
    (A B : Ω → StieltjesFunction ℝ) (T : ℝ≥0) (ω : Ω)
    (hω : (A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)) ⟂ₘ
      (B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))) :
    ((A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)))
      ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ (predictableSupportSet A B)ᶜ}) = 0 ∧
    ((B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)))
      ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ predictableSupportSet A B}) = 0 := by
  let μ := (A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))
  let ν := (B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hrestrict (ρ : Measure ℝ) (S : Set ℝ) :
      (ρ.restrict (Ioc (0 : ℝ) (T : ℝ))) S =
        (ρ.restrict (Ioc (0 : ℝ) (T : ℝ))) (S ∩ Ioc (0 : ℝ) (T : ℝ)) := by
    simp only [Measure.restrict_apply' measurableSet_Ioc, inter_assoc, inter_self]
  refine ⟨(hrestrict _ _).trans (measure_mono_null ?_ (measure_leftRatioLimsup_ne_one_eq_zero hω)),
    (hrestrict _ _).trans (measure_mono_null ?_ (measure_leftRatioLimsup_eq_one_eq_zero hω))⟩
  · rintro x ⟨⟨t, ht, rfl⟩, hx⟩
    have hlim := Filter.limsup_congr (predictableLeftRatio_eventuallyEq_leftRatioENNReal A B T ω hx)
    simp only [mem_ofPred_eq, mem_compl_iff, mem_predictableSupportSet, hlim] at ht ⊢; exact ht
  · rintro x ⟨⟨t, ht, rfl⟩, hx⟩
    have hlim := Filter.limsup_congr (predictableLeftRatio_eventuallyEq_leftRatioENNReal A B T ω hx)
    simp only [mem_ofPred_eq, mem_predictableSupportSet, hlim] at ht ⊢; exact ht

/-- **Disjoint predictable supports for mutually singular random Stieltjes measures**: given
`ℱ`-predictable random Stieltjes functions `A, B` whose restricted measures on `(0, T]` are
`P`-almost surely mutually singular, there exist disjoint `ℱ.predictable`-measurable sets `CA, CB`
partitioning `ℝ≥0 × Ω` such that `P`-almost surely `(A ω).measure.restrict (Ioc 0 T)` vanishes on
the `ω`-section of `CB` and `(B ω).measure.restrict (Ioc 0 T)` vanishes on the `ω`-section of
`CA`. -/
theorem exists_disjoint_predictable_supports_of_mutuallySingular
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (T : ℝ≥0) {A B : Ω → StieltjesFunction ℝ}
    (hA : ℱ.IsPredictable (fun t ω ↦ A ω (t : ℝ)))
    (hB : ℱ.IsPredictable (fun t ω ↦ B ω (t : ℝ)))
    (hAB : ∀ᵐ ω ∂P, (A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)) ⟂ₘ
      (B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))) :
    ∃ CA CB : Set (ℝ≥0 × Ω),
      MeasurableSet[ℱ.predictable] CA ∧ MeasurableSet[ℱ.predictable] CB ∧
      Disjoint CA CB ∧ CA ∪ CB = univ ∧
      (∀ᵐ ω ∂P, (A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))
        ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ CB}) = 0) ∧
      (∀ᵐ ω ∂P, (B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))
        ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ CA}) = 0) := by
  have hCA := measurableSet_predictableSupportSet hA hB
  refine ⟨predictableSupportSet A B, (predictableSupportSet A B)ᶜ, hCA, hCA.compl,
    disjoint_compl_right, union_compl_self _,
    hAB.mono fun ω hω ↦
      (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).1,
    hAB.mono fun ω hω ↦
      (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).2⟩

section IntegralCorollaries

variable {P : Measure Ω} (T : ℝ≥0) {A B : Ω → StieltjesFunction ℝ}

private lemma ae_zero_restrict_Ioc_of_null_section {F : Type*} [Zero F] {μ : Measure ℝ}
    {S : Set ℝ≥0} (hnull : (μ.restrict (Ioc (0 : ℝ) (T : ℝ))) ((fun t : ℝ≥0 ↦ (t : ℝ)) '' S) = 0)
    {g : ℝ → F} (hg : ∀ t : ℝ≥0, t ∉ S → g (t : ℝ) = 0) :
    ∀ᵐ x ∂(μ.restrict (Ioc (0 : ℝ) (T : ℝ))), g x = 0 := by
  have hnot : ∀ᵐ x ∂(μ.restrict (Ioc (0 : ℝ) (T : ℝ))), x ∉ (fun t : ℝ≥0 ↦ (t : ℝ)) '' S :=
    compl_mem_ae_iff.mpr (by simpa only [compl_compl] using hnull)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot] with x hx hxnot
  exact hg ⟨x, le_of_lt hx.1⟩ fun ht ↦ hxnot ⟨⟨x, le_of_lt hx.1⟩, ht, rfl⟩

variable (hAB : ∀ᵐ ω ∂P, (A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)) ⟂ₘ
  (B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)))
include hAB

/-- A.s. vanishing of `∫⁻` over `(predictableSupportSet A B)ᶜ` against `A` on `(0, T]`. -/
theorem ae_setLIntegral_compl_predictableSupportSet_eq_zero (f : ℝ → Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P, ∫⁻ t in (fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ (predictableSupportSet A B)ᶜ},
      f t ω ∂((A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))) = 0 :=
  hAB.mono fun ω hω ↦ setLIntegral_measure_zero _ _
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).1

/-- A.s. vanishing of `∫⁻` over `predictableSupportSet A B` against `B` on `(0, T]`. -/
theorem ae_setLIntegral_predictableSupportSet_eq_zero (f : ℝ → Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P, ∫⁻ t in (fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ predictableSupportSet A B},
      f t ω ∂((B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))) = 0 :=
  hAB.mono fun ω hω ↦ setLIntegral_measure_zero _ _
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).2

/-- A.s. vanishing of Bochner `∫` over `(predictableSupportSet A B)ᶜ` against `A` on `(0, T]`. -/
theorem ae_setIntegral_compl_predictableSupportSet_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → Ω → E) :
    ∀ᵐ ω ∂P, ∫ t in (fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ (predictableSupportSet A B)ᶜ},
      f t ω ∂((A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))) = 0 :=
  hAB.mono fun ω hω ↦ setIntegral_measure_zero _
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).1

/-- A.s. vanishing of Bochner `∫` over `predictableSupportSet A B` against `B` on `(0, T]`. -/
theorem ae_setIntegral_predictableSupportSet_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → Ω → E) :
    ∀ᵐ ω ∂P, ∫ t in (fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ predictableSupportSet A B},
      f t ω ∂((B ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ))) = 0 :=
  hAB.mono fun ω hω ↦ setIntegral_measure_zero _
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).2

/-- A.s. vanishing of `∫⁻` on `(0, T]` against `A` when `f` vanishes on `predictableSupportSet`. -/
theorem ae_setLIntegral_Ioc_eq_zero_of_vanish_predictableSupportSet {f : ℝ → Ω → ℝ≥0∞}
    (hf : ∀ (t : ℝ≥0) (ω : Ω), (t, ω) ∈ predictableSupportSet A B → f (t : ℝ) ω = 0) :
    ∀ᵐ ω ∂P, ∫⁻ t in Ioc (0 : ℝ) (T : ℝ), f t ω ∂(A ω).measure = 0 :=
  hAB.mono fun ω hω ↦ (lintegral_congr_ae (ae_zero_restrict_Ioc_of_null_section T
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).1
    fun t ht ↦ hf t ω (not_not.mp ht))).trans lintegral_zero

/-- A.s. vanishing of `∫⁻` on `(0, T]` against `B` when `f` vanishes on
`(predictableSupportSet A B)ᶜ`. -/
theorem ae_setLIntegral_Ioc_eq_zero_of_vanish_compl_predictableSupportSet {f : ℝ → Ω → ℝ≥0∞}
    (hf : ∀ (t : ℝ≥0) (ω : Ω), (t, ω) ∈ (predictableSupportSet A B)ᶜ → f (t : ℝ) ω = 0) :
    ∀ᵐ ω ∂P, ∫⁻ t in Ioc (0 : ℝ) (T : ℝ), f t ω ∂(B ω).measure = 0 :=
  hAB.mono fun ω hω ↦ (lintegral_congr_ae (ae_zero_restrict_Ioc_of_null_section T
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).2
    fun t ht ↦ hf t ω ht)).trans lintegral_zero

/-- A.s. vanishing of Bochner `∫` on `(0, T]` against `A` when `f` vanishes on
`predictableSupportSet A B`. -/
theorem ae_setIntegral_Ioc_eq_zero_of_vanish_predictableSupportSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Ω → E}
    (hf : ∀ (t : ℝ≥0) (ω : Ω), (t, ω) ∈ predictableSupportSet A B → f (t : ℝ) ω = 0) :
    ∀ᵐ ω ∂P, ∫ t in Ioc (0 : ℝ) (T : ℝ), f t ω ∂(A ω).measure = 0 :=
  hAB.mono fun ω hω ↦ integral_eq_zero_of_ae (ae_zero_restrict_Ioc_of_null_section T
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).1
    fun t ht ↦ hf t ω (not_not.mp ht))

/-- A.s. vanishing of Bochner `∫` on `(0, T]` against `B` when `f` vanishes on
`(predictableSupportSet A B)ᶜ`. -/
theorem ae_setIntegral_Ioc_eq_zero_of_vanish_compl_predictableSupportSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Ω → E}
    (hf : ∀ (t : ℝ≥0) (ω : Ω), (t, ω) ∈ (predictableSupportSet A B)ᶜ → f (t : ℝ) ω = 0) :
    ∀ᵐ ω ∂P, ∫ t in Ioc (0 : ℝ) (T : ℝ), f t ω ∂(B ω).measure = 0 :=
  hAB.mono fun ω hω ↦ integral_eq_zero_of_ae (ae_zero_restrict_Ioc_of_null_section T
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A B T ω hω).2
    fun t ht ↦ hf t ω ht)

end IntegralCorollaries

/-- **Predictable support of a single random Stieltjes measure**: for any `ℱ`-predictable random
Stieltjes function `A : Ω → StieltjesFunction ℝ`, `predictableSupportSet A (fun _ ↦ 0)` is
`ℱ.predictable`-measurable and its `ω`-section is a measure support of
`(A ω).measure.restrict (Ioc 0 T)` for every `ω : Ω` and every horizon `T : ℝ≥0`. -/
theorem exists_predictable_support_stieltjes {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0)
    {A : Ω → StieltjesFunction ℝ} (hA : ℱ.IsPredictable (fun t ω ↦ A ω (t : ℝ))) :
    MeasurableSet[ℱ.predictable] (predictableSupportSet A (fun _ ↦ 0)) ∧
      ∀ ω, IsMeasureSupport ((A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)))
        ((fun t : ℝ≥0 ↦ (t : ℝ)) ''
          {t | (t, ω) ∈ predictableSupportSet A (fun _ ↦ 0)}) := by
  have h0 : ℱ.IsPredictable (fun (t : ℝ≥0) (_ : Ω) ↦ (0 : StieltjesFunction ℝ) (t : ℝ)) :=
    @measurable_const ℝ (ℝ≥0 × Ω) _ ℱ.predictable 0
  have hC := measurableSet_predictableSupportSet hA h0
  refine ⟨hC, fun ω ↦ ⟨(MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr
    (measurableSet_timeSlice_of_predictable hC ω), ?_⟩⟩
  have hms : (A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)) ⟂ₘ
      ((0 : StieltjesFunction ℝ).measure.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
    simp only [StieltjesFunction.measure_zero, Measure.restrict_zero,
      Measure.MutuallySingular.zero_right]
  have hsub : (((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ predictableSupportSet A (fun _ ↦ 0)})ᶜ) ∩
      Ioc (0 : ℝ) (T : ℝ) ⊆
      (fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ (predictableSupportSet A (fun _ ↦ 0))ᶜ} :=
    fun x ⟨hx_c, hx_I⟩ ↦ ⟨⟨x, le_of_lt hx_I.1⟩, fun ht ↦ hx_c ⟨⟨x, le_of_lt hx_I.1⟩, ht, rfl⟩, rfl⟩
  rw [show ((A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)))
      (((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ predictableSupportSet A (fun _ ↦ 0)})ᶜ) =
      ((A ω).measure.restrict (Ioc (0 : ℝ) (T : ℝ)))
        ((((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ predictableSupportSet A (fun _ ↦ 0)})ᶜ) ∩
          Ioc (0 : ℝ) (T : ℝ)) by
      simp only [Measure.restrict_apply' measurableSet_Ioc, inter_assoc, inter_self]]
  exact measure_mono_null hsub
    (measure_restrict_Ioc_compl_predictableSupportSet_of_mutuallySingular A (fun _ ↦ 0) T ω hms).1

end PredictableSupportStieltjes

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsMeasureSupport` on `ℝ`: `{0}` supports `Measure.dirac 0`. -/
theorem isMeasureSupport_dirac_singleton :
    IsMeasureSupport (Measure.dirac (0 : ℝ)) ({0} : Set ℝ) := ⟨measurableSet_singleton 0, by simp⟩

/-- Non-tautology witness for `IsMeasureSupport` on `ℝ`: `{1}` does not support `dirac 0`. -/
theorem not_isMeasureSupport_dirac_ne :
    ¬ IsMeasureSupport (Measure.dirac (0 : ℝ)) ({1} : Set ℝ) := by rintro ⟨_, h⟩; simp at h

private noncomputable def clockStieltjes : StieltjesFunction ℝ where
  toFun t := max 0 t
  mono' _ _ hab := max_le_max_left 0 hab
  right_continuous' _ := (continuous_const.max continuous_id).continuousWithinAt

private noncomputable def unitJumpStieltjes : StieltjesFunction ℝ where
  toFun t := if 1 ≤ t then 1 else 0
  mono' _ _ hab := by dsimp only; split_ifs <;> linarith
  right_continuous' x := by
    by_cases hx : 1 ≤ x
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
        (fun _ hy ↦ by simp [le_trans hx hy]) (by simp [hx])
    · push Not at hx
      exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
        (by filter_upwards [Ico_mem_nhdsGE hx] with _ hy; simp [hy.2.not_ge]) (by simp [hx.not_ge])

/-- Positive non-vacuity witness on `Bool`: the deterministic Lebesgue clock `t ↦ max 0 t` and
unit Dirac jump `t ↦ if 1 ≤ t then 1 else 0` on `(0, 2]` are mutually singular, predictable, and
admit explicit disjoint predictable supports `({1}ᶜ ×ˢ univ)` and `({1} ×ˢ univ)`. -/
theorem exists_mutuallySingular_stieltjes_disjoint_predictable_supports :
    ∃ (ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool)) (A B : Bool → StieltjesFunction ℝ)
      (CA CB : Set (ℝ≥0 × Bool)),
      ℱ.IsPredictable (fun t ω ↦ A ω (t : ℝ)) ∧ ℱ.IsPredictable (fun t ω ↦ B ω (t : ℝ)) ∧
      (∀ ω, (A ω).measure.restrict (Ioc (0 : ℝ) (2 : ℝ)) ⟂ₘ
        (B ω).measure.restrict (Ioc (0 : ℝ) (2 : ℝ))) ∧
      MeasurableSet[ℱ.predictable] CA ∧ MeasurableSet[ℱ.predictable] CB ∧
      Disjoint CA CB ∧ CA ∪ CB = univ ∧
      (∀ ω, (A ω).measure.restrict (Ioc (0 : ℝ) (2 : ℝ))
        ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ CB}) = 0) ∧
      (∀ ω, (B ω).measure.restrict (Ioc (0 : ℝ) (2 : ℝ))
        ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, ω) ∈ CA}) = 0) := by
  let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) :=
    { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  let CA : Set (ℝ≥0 × Bool) := ({(1 : ℝ≥0)} : Set ℝ≥0)ᶜ ×ˢ univ
  let CB : Set (ℝ≥0 × Bool) := ({(1 : ℝ≥0)} : Set ℝ≥0) ×ˢ univ
  have hfst : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Bool ↦ p.1) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map,
      BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioi]
    refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨a, rfl⟩
    rw [MeasurableSpace.map_def,
      show (fun p : ℝ≥0 × Bool ↦ p.1) ⁻¹' Ioi a = Ioi a ×ˢ univ by ext p; simp]
    exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
  have hCB : MeasurableSet[ℱ.predictable] CB :=
    (show CB = (fun p : ℝ≥0 × Bool ↦ p.1) ⁻¹' {1} by ext ⟨t, ω⟩; simp [CB]) ▸
      hfst (measurableSet_singleton 1)
  have hA_one : clockStieltjes.measure.restrict (Ioc (0 : ℝ) 2) {1} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    refine measure_mono_null inter_subset_left ?_
    have hlim : Function.leftLim clockStieltjes 1 = clockStieltjes 1 :=
      (continuous_const.max continuous_id).continuousAt.continuousWithinAt.leftLim_eq
    rw [StieltjesFunction.measure_singleton, hlim]; simp
  have hB_compl : unitJumpStieltjes.measure.restrict (Ioc (0 : ℝ) 2) ({1} : Set ℝ)ᶜ = 0 := by
    have hlim : Function.leftLim unitJumpStieltjes 1 = 0 :=
      tendsto_nhds_unique (unitJumpStieltjes.mono.tendsto_leftLim 1) <| tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with y hy; simp [unitJumpStieltjes, not_le.mpr hy])
    rw [Measure.restrict_apply (measurableSet_singleton 1).compl,
      show ({1} : Set ℝ)ᶜ ∩ Ioc (0 : ℝ) 2 = Ioo (0 : ℝ) 1 ∪ Ioc (1 : ℝ) 2 by
        ext x; simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_Ioc, mem_union,
          mem_Ioo]
        exact ⟨fun ⟨h1, h0, h2⟩ ↦ (lt_or_gt_of_ne h1).elim (fun h ↦ Or.inl ⟨h0, h⟩)
            (fun h ↦ Or.inr ⟨h, h2⟩),
          fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨ne_of_lt h1, h0, by linarith⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨ne_of_gt h1, by linarith, h2⟩)⟩]
    refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
    rw [StieltjesFunction.measure_Ioo, StieltjesFunction.measure_Ioc, hlim]
    norm_num [unitJumpStieltjes]
  refine ⟨ℱ, fun _ ↦ clockStieltjes, fun _ ↦ unitJumpStieltjes, CA, CB,
    ((continuous_const.max continuous_id).measurable.comp NNReal.continuous_coe.measurable).comp
      hfst,
    ((measurable_const.ite measurableSet_Ici measurable_const).comp
      NNReal.continuous_coe.measurable).comp hfst,
    fun _ ↦ ⟨{1}, measurableSet_singleton 1, hA_one, hB_compl⟩,
    (show CA = CBᶜ by ext ⟨t, ω⟩; simp [CA, CB]) ▸ hCB.compl, hCB,
    by rw [disjoint_left]; intro ⟨t, ω⟩ h1 h2; exact h1.1 h2.1,
    by ext ⟨t, ω⟩; simp [CA, CB, em'],
    fun _ ↦ (show ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | (t, _) ∈ CB}) = {1} by ext x; simp [CB]) ▸
      hA_one, fun _ ↦ measure_mono_null ?_ hB_compl⟩
  rintro _ ⟨t, ht, rfl⟩ h1; exact ht.1 (NNReal.coe_injective h1)

/-- Negative sharpness witness: the Lebesgue clock `t ↦ max 0 t` restricted to `(0, 2]` is not
mutually singular with itself and admits no pair of disjoint measure supports. -/
theorem not_mutuallySingular_clock_stieltjes_self :
    ∃ A : StieltjesFunction ℝ,
      ¬ (A.measure.restrict (Ioc (0 : ℝ) 2) ⟂ₘ A.measure.restrict (Ioc (0 : ℝ) 2)) ∧
      ¬ ∃ C D : Set ℝ, IsMeasureSupport (A.measure.restrict (Ioc (0 : ℝ) 2)) C ∧
          IsMeasureSupport (A.measure.restrict (Ioc (0 : ℝ) 2)) D ∧ Disjoint C D := by
  have hne : clockStieltjes.measure.restrict (Ioc (0 : ℝ) 2) ≠ 0 := fun h0 ↦ by
    have hev := congrFun (congrArg DFunLike.coe h0) (Ioc (0 : ℝ) 2)
    rw [Measure.restrict_apply_self, StieltjesFunction.measure_Ioc] at hev
    simp [clockStieltjes] at hev
  exact ⟨clockStieltjes, by rwa [Measure.MutuallySingular.self_iff],
    by rwa [← mutuallySingular_iff_exists_disjoint_isMeasureSupport,
      Measure.MutuallySingular.self_iff]⟩

end Witnesses

end MeasureTheory
