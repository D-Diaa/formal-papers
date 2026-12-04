module

public import PaperLib.Probability.CentralLimitTheorem.NonLatticeLocal.Basic
public import Mathlib.Probability.IdentDistrib
public import TauCeti.MeasureTheory.Group.Convolution.Power

import PaperLib.Probability.CentralLimitTheorem.NonLatticeLocal.Smoothing
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Stone's Non-Lattice Local Central Limit Theorem for Intervals and Random Walks

This module establishes Stone's (1965) uniform non-lattice local central limit theorem on `ℝ` for
convolution powers `μ.convolutionPower n` and i.i.d. random walks `S_n = ∑ i ∈ Finset.range n, X i`:

1. **Uniform `O(n^{-1/2})` interval upper bounds**:
   `√n · (μ.convolutionPower n).real (Set.Icc s (s + h)) ≤ C` and the `Ico` and i.i.d. random
   walk counterparts, valid uniformly for all `n ≥ 1` and `s ∈ ℝ`.
2. **Stone's non-lattice local CLT**: uniform-in-`s` convergence of
   `√n · (μ.convolutionPower n).real (I s (s + h))` to
   `(h / (√(2π) · √(Var[id; μ]))) · exp(-s^2 / (2 · Var[id; μ] · n))` for `Ico`, `Icc`, `Ioc`,
   and `Ioo` (`h > 0`), both in `⨆ s : ℝ` and `∀ ε > 0, ∀ᶠ n, ∀ s : ℝ` forms, together with the
   corresponding i.i.d. random walk theorems.

## Main declarations

* `ProbabilityTheory.exists_pos_forall_sqrt_mul_convolutionPower_Icc_le`,
  `ProbabilityTheory.exists_pos_forall_sqrt_mul_convolutionPower_Ico_le`,
  `ProbabilityTheory.bddAbove_range_abs_sqrt_mul_interval_sub_gaussian`,
  `ProbabilityTheory.tendsto_forall_sqrt_mul_convolutionPower_Ico_sub_gaussian`,
  `ProbabilityTheory.tendsto_iSup_abs_sqrt_mul_convolutionPower_Ico_sub_gaussian`,
  `ProbabilityTheory.tendsto_iSup_abs_sqrt_mul_convolutionPower_Icc_sub_gaussian`,
  `ProbabilityTheory.tendsto_iSup_abs_sqrt_mul_convolutionPower_Ioc_sub_gaussian`,
  `ProbabilityTheory.tendsto_iSup_abs_sqrt_mul_convolutionPower_Ioo_sub_gaussian`.
* `ProbabilityTheory.exists_pos_forall_sqrt_mul_measureReal_finsetSum_Ico_le`,
  `ProbabilityTheory.tendsto_forall_sqrt_mul_measureReal_finsetSum_Ico_sub_gaussian`,
  `ProbabilityTheory.tendsto_iSup_abs_sqrt_mul_measureReal_finsetSum_Ico_sub_gaussian`,
  `ProbabilityTheory.tendsto_iSup_abs_sqrt_mul_measureReal_finsetSum_Icc_sub_gaussian`,
  `ProbabilityTheory.tendsto_iSup_abs_sqrt_mul_measureReal_finsetSum_Ioc_sub_gaussian`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Uniform Interval Upper Bounds -/

section UniformBounds

private lemma exists_pos_forall_sqrt_mul_convolutionPower_Icc_unit_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + 1)) ≤ C := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have htail_lt : ∫ z in {z : ℝ | (1 : ℝ) < |z|}, fejerSincKernel 3 z < 1 / 2 := by
    refine (setIntegral_abs_gt_fejerSincKernel_le (by norm_num) one_pos).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hbox_ge : ∀ y ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ smoothedBoxcar (-1) 2 3 y := fun y hy ↦ by
    rw [smoothedBoxcar_def,
      intervalIntegral.integral_comp_sub_left (fun z ↦ fejerSincKernel 3 z) y,
      intervalIntegral.integral_of_le (by linarith)]
    have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ Set.Ioc (y - 2) (y - -1) := fun z hz ↦
      ⟨by linarith [hy.2, hz.1], by linarith [hy.1, hz.2]⟩
    have hIoc_ge : (1 / 2 : ℝ) ≤ ∫ z in Set.Ioc (-1 : ℝ) 1, fejerSincKernel 3 z := by
      have hadd := integral_add_compl (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc
        (integrable_fejerSincKernel 3)
      have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = {z : ℝ | (1 : ℝ) < |z|} := by
        ext z; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
      rw [integral_fejerSincKernel (by norm_num : (0 : ℝ) < 3), hcompl,
        integral_Icc_eq_integral_Ioc] at hadd
      linarith
    exact hIoc_ge.trans (setIntegral_mono_set (integrable_fejerSincKernel 3).integrableOn
      (ae_of_all _ (fejerSincKernel_nonneg (by norm_num))) (Eventually.of_forall hsub))
  have hconv := tendsto_forall_sqrt_mul_integral_smoothedBoxcar_convolutionPower
    hNonLat hL2 hMean hVar (a := -1) (b := 2) (A := 3) (by norm_num) (by norm_num) 1 zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hconv
  set M : ℝ := 2 * (3 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ)) + 1)
  refine ⟨max (Real.sqrt (N : ℝ) + 1) M, by positivity, fun n hn s ↦ ?_⟩
  by_cases hnN : N ≤ n
  · have hbound := hN n hnN s
    have hmeas_int : (μ.convolutionPower n).real (Set.Icc s (s + 1)) ≤
        2 * ∫ x, smoothedBoxcar (-1) 2 3 (x - s) ∂(μ.convolutionPower n) := by
      have hint1 : Integrable (Set.indicator (Set.Icc s (s + 1)) (fun _ ↦ (1 : ℝ)))
          (μ.convolutionPower n) :=
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Icc
      have hint2 : Integrable (fun x ↦ 2 * smoothedBoxcar (-1) 2 3 (x - s))
          (μ.convolutionPower n) := by
        refine Integrable.of_bound (((measurable_smoothedBoxcar (-1) 2 3).comp
          (measurable_id.sub_const s)).const_mul 2).aestronglyMeasurable 2 (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_two,
          abs_of_nonneg (smoothedBoxcar_nonneg (by norm_num) (by norm_num) _)]
        linarith [smoothedBoxcar_le_one (a := -1) (b := 2) (A := 3) (by norm_num) (by norm_num)
          (x - s)]
      have hmono := integral_mono hint1 hint2 fun x ↦ by
        by_cases hx : x ∈ Set.Icc s (s + 1)
        · rw [Set.indicator_of_mem hx]
          have hy : x - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          linarith [hbox_ge (x - s) hy]
        · rw [Set.indicator_of_notMem hx]
          exact mul_nonneg zero_le_two (smoothedBoxcar_nonneg (by norm_num) (by norm_num) _)
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        integral_const_mul] at hmono
      exact hmono
    have hexp_le : Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s))
        (by positivity))
    have hlt := (abs_lt.mp hbound).2
    have hval : Real.sqrt (n : ℝ) * ∫ x, smoothedBoxcar (-1) 2 3 (x - s) ∂(μ.convolutionPower n) <
        3 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ)) + 1 := by
      have hcoef : (2 - (-1 : ℝ)) / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ)) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ))) ≤
          3 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ)) := by
        rw [show (2 - (-1 : ℝ) : ℝ) = 3 by ring]
        exact mul_le_of_le_one_right (by positivity) hexp_le
      linarith
    have hprod : Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + 1)) ≤ M := by
      calc Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + 1))
          ≤ Real.sqrt (n : ℝ) *
              (2 * ∫ x, smoothedBoxcar (-1) 2 3 (x - s) ∂(μ.convolutionPower n)) :=
            mul_le_mul_of_nonneg_left hmeas_int (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (n : ℝ) *
              ∫ x, smoothedBoxcar (-1) 2 3 (x - s) ∂(μ.convolutionPower n)) := by ring
        _ ≤ M := by linarith
    exact hprod.trans (le_max_right _ _)
  · push Not at hnN
    have h1 : (μ.convolutionPower n).real (Set.Icc s (s + 1)) ≤ 1 := by
      calc (μ.convolutionPower n).real (Set.Icc s (s + 1))
          ≤ (μ.convolutionPower n).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have hle : Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + 1)) ≤
        Real.sqrt (N : ℝ) + 1 := by
      calc Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + 1))
          ≤ Real.sqrt (n : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = Real.sqrt (n : ℝ) := mul_one _
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnN.le)
        _ ≤ Real.sqrt (N : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    exact hle.trans (le_max_left _ _)

/-- **Uniform closed-interval upper bound**: for a centered finite-variance non-lattice probability
measure `μ` on `ℝ` and any `h > 0`, `√n · (μ^{*n})([s, s + h])` is bounded uniformly in `n ≥ 1`
and `s ∈ ℝ`. -/
theorem exists_pos_forall_sqrt_mul_convolutionPower_Icc_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + h)) ≤ C := by
  obtain ⟨C₀, hC₀, hunit⟩ := exists_pos_forall_sqrt_mul_convolutionPower_Icc_unit_le
    hNonLat hL2 hMean hVar
  set k : ℕ := Nat.ceil h
  have hk_pos : 0 < k := Nat.ceil_pos.mpr hh
  refine ⟨C₀ * (k : ℝ), mul_pos hC₀ (Nat.cast_pos.mpr hk_pos), fun n hn s ↦ ?_⟩
  have hcov : Set.Icc s (s + h) ⊆
      ⋃ j ∈ Finset.range k, Set.Icc (s + (j : ℝ)) (s + (j : ℝ) + 1) := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    have hxs_nn : 0 ≤ x - s := by linarith [hx.1]
    have hxs_le : x - s ≤ (k : ℝ) := (by linarith [hx.2] : x - s ≤ h).trans (Nat.le_ceil h)
    rcases hxs_le.eq_or_lt with heq | hlt
    · refine ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one, ?_⟩
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      rw [hk1]
      exact ⟨by linarith, by linarith⟩
    · refine ⟨Nat.floor (x - s), Nat.floor_lt hxs_nn |>.mpr hlt, ?_⟩
      exact ⟨by linarith [Nat.floor_le hxs_nn], by linarith [Nat.lt_floor_add_one (x - s)]⟩
  have hfin_uni : (μ.convolutionPower n)
      (⋃ j ∈ Finset.range k, Set.Icc (s + (j : ℝ)) (s + (j : ℝ) + 1)) ≠ ⊤ :=
    measure_ne_top _ _
  calc Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + h))
      ≤ Real.sqrt (n : ℝ) *
          (μ.convolutionPower n).real
            (⋃ j ∈ Finset.range k, Set.Icc (s + (j : ℝ)) (s + (j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hcov hfin_uni) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (n : ℝ) *
          ∑ j ∈ Finset.range k,
            (μ.convolutionPower n).real (Set.Icc (s + (j : ℝ)) (s + (j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ j ∈ Finset.range k,
          Real.sqrt (n : ℝ) *
            (μ.convolutionPower n).real (Set.Icc (s + (j : ℝ)) (s + (j : ℝ) + 1)) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _j ∈ Finset.range k, C₀ := Finset.sum_le_sum fun j _ ↦ hunit n hn (s + (j : ℝ))
    _ = C₀ * (k : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- **Uniform half-open-interval upper bound**: for a centered finite-variance non-lattice
probability measure `μ` on `ℝ` and any `h > 0`, `√n · (μ^{*n})([s, s + h))` is bounded uniformly
in `n ≥ 1` and `s ∈ ℝ`. -/
theorem exists_pos_forall_sqrt_mul_convolutionPower_Ico_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ico s (s + h)) ≤ C := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_pos_forall_sqrt_mul_convolutionPower_Icc_le hNonLat hL2 hMean hVar hh
  exact ⟨C, hC, fun n hn s ↦
    (mul_le_mul_of_nonneg_left (measureReal_mono Set.Ico_subset_Icc_self)
      (Real.sqrt_nonneg _)).trans (hbd n hn s)⟩

end UniformBounds

/-! ### 2. Stone's Non-Lattice Local Central Limit Theorem -/

section StoneIntervals

/-- `BddAbove` guard for the supremum of interval local-CLT discrepancies over `s : ℝ`. -/
theorem bddAbove_range_abs_sqrt_mul_interval_sub_gaussian
    (ν : Measure ℝ) [IsFiniteMeasure ν] (I : ℝ → ℝ → Set ℝ) (n : ℕ) (h v : ℝ) :
    BddAbove (Set.range fun s : ℝ ↦
      |Real.sqrt (n : ℝ) * ν.real (I s (s + h)) -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
          Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))|) := by
  refine ⟨Real.sqrt (n : ℝ) * ν.real Set.univ + |h| / (Real.sqrt (2 * Real.pi) * Real.sqrt v), ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 : |Real.sqrt (n : ℝ) * ν.real (I s (s + h))| ≤ Real.sqrt (n : ℝ) * ν.real Set.univ := by
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (Real.sqrt_nonneg _)
  have h2 : |(h / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
      Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))| ≤ |h| / (Real.sqrt (2 * Real.pi) * Real.sqrt v) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    by_cases hv : v ≤ 0
    · simp [Real.sqrt_eq_zero_of_nonpos hv]
    · push Not at hv
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma setIntegral_Iic_neg_fejerSincKernel_le {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∫ z in Set.Iic (-η), fejerSincKernel A z ≤ 4 / (Real.pi * A * η) := by
  rw [integral_Iic_eq_integral_Iio]
  have hsub : Set.Iio (-η) ⊆ {z : ℝ | η < |z|} := fun z hz ↦ by
    rw [Set.mem_Iio] at hz
    rw [Set.mem_ofPred_eq, abs_of_neg (by linarith)]; linarith
  exact (setIntegral_mono_set (integrable_fejerSincKernel A).integrableOn
    (ae_of_all _ (fejerSincKernel_nonneg hA.le)) (Eventually.of_forall hsub)).trans
    (setIntegral_abs_gt_fejerSincKernel_le hA hη)

private lemma setIntegral_Ici_fejerSincKernel_le {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∫ z in Set.Ici η, fejerSincKernel A z ≤ 4 / (Real.pi * A * η) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hsub : Set.Ioi η ⊆ {z : ℝ | η < |z|} := fun z hz ↦ by
    rw [Set.mem_Ioi] at hz
    rw [Set.mem_ofPred_eq, abs_of_pos (by linarith)]; linarith
  exact (setIntegral_mono_set (integrable_fejerSincKernel A).integrableOn
    (ae_of_all _ (fejerSincKernel_nonneg hA.le)) (Eventually.of_forall hsub)).trans
    (setIntegral_abs_gt_fejerSincKernel_le hA hη)

private lemma smoothedBoxcar_tail_bound {h η A : ℝ} (hη : 0 < η) (hηh : 2 * η < h)
    (hA : 0 < A) :
    ∀ y : ℝ,
      (y ∈ Set.Icc (-1 : ℝ) 0 ∨ y ∈ Set.Icc h (h + 1) →
        smoothedBoxcar η (h - η) A y ≤ 4 / (Real.pi * A * η)) ∧
      (∀ m : ℕ, y ∈ Set.Icc (-(m : ℝ) - 2) (-(m : ℝ) - 1) ∨
          y ∈ Set.Icc (h + (m : ℝ) + 1) (h + (m : ℝ) + 2) →
        smoothedBoxcar η (h - η) A y ≤ 2 * h / (Real.pi * A * ((m : ℝ) + 1) ^ 2)) := by
  intro y
  have hle : η ≤ h - η := by linarith
  constructor
  · rintro (hy | hy)
    · rw [smoothedBoxcar_def, intervalIntegral.integral_comp_sub_left (fejerSincKernel A) y,
        intervalIntegral.integral_of_le (by linarith)]
      have hsub : Set.Ioc (y - (h - η)) (y - η) ⊆ Set.Iic (-η) :=
        fun z hz ↦ by rw [Set.mem_Iic]; linarith [hy.2, hz.2]
      exact (setIntegral_mono_set (integrable_fejerSincKernel A).integrableOn
        (ae_of_all _ (fejerSincKernel_nonneg hA.le)) (Eventually.of_forall hsub)).trans
        (setIntegral_Iic_neg_fejerSincKernel_le hA hη)
    · rw [smoothedBoxcar_def, intervalIntegral.integral_comp_sub_left (fejerSincKernel A) y,
        intervalIntegral.integral_of_le (by linarith)]
      have hsub : Set.Ioc (y - (h - η)) (y - η) ⊆ Set.Ici η :=
        fun z hz ↦ by rw [Set.mem_Ici]; linarith [hy.1, hz.1]
      exact (setIntegral_mono_set (integrable_fejerSincKernel A).integrableOn
        (ae_of_all _ (fejerSincKernel_nonneg hA.le)) (Eventually.of_forall hsub)).trans
        (setIntegral_Ici_fejerSincKernel_le hA hη)
  · intro m hm
    have hpt : ∀ u ∈ Set.Icc η (h - η),
        fejerSincKernel A (y - u) ≤ 2 / (Real.pi * A * ((m : ℝ) + 1) ^ 2) := fun u hu ↦ by
      have hdist : (m : ℝ) + 1 ≤ |y - u| := by
        rcases hm with hy | hy
        · have hneg : y - u < 0 := by linarith [hy.2, hu.1]
          rw [abs_of_neg hneg]; linarith [hy.2, hu.1]
        · have hpos : 0 < y - u := by linarith [hy.1, hu.2]
          rw [abs_of_pos hpos]; linarith [hy.1, hu.2]
      have hne : y - u ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hdist)
      have hsq : ((m : ℝ) + 1) ^ 2 ≤ (y - u) ^ 2 := by
        rw [← sq_abs (y - u)]
        exact pow_le_pow_left₀ (by positivity) hdist 2
      exact (fejerSincKernel_le_two_div hA hne).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hsq (by positivity)))
    rw [smoothedBoxcar_def]
    calc ∫ u in η..(h - η), fejerSincKernel A (y - u)
        ≤ ∫ _ in η..(h - η), 2 / (Real.pi * A * ((m : ℝ) + 1) ^ 2) :=
          intervalIntegral.integral_mono_on hle
            ((continuous_fejerSincKernel A).comp
              (continuous_const.sub continuous_id) |>.intervalIntegrable _ _)
            intervalIntegrable_const hpt
      _ = (h - 2 * η) * (2 / (Real.pi * A * ((m : ℝ) + 1) ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ h * (2 / (Real.pi * A * ((m : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * h / (Real.pi * A * ((m : ℝ) + 1) ^ 2) := by ring

private lemma notMem_Ioo_covered {h : ℝ} {y : ℝ} (hy : y ∉ Set.Ioo (0 : ℝ) h) :
    y ∈ Set.Icc (-1 : ℝ) 0 ∨ y ∈ Set.Icc h (h + 1) ∨
      ∃ m : ℕ, y ∈ Set.Icc (-(m : ℝ) - 2) (-(m : ℝ) - 1) ∨
        y ∈ Set.Icc (h + (m : ℝ) + 1) (h + (m : ℝ) + 2) := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
  rcases hy with hy0 | hyh
  · by_cases hy1 : -1 ≤ y
    · exact Or.inl ⟨hy1, hy0⟩
    · push Not at hy1
      refine Or.inr (Or.inr ⟨Nat.floor (-y - 1), Or.inl ?_⟩)
      have hnn : 0 ≤ -y - 1 := by linarith
      exact ⟨by linarith [Nat.lt_floor_add_one (-y - 1)], by linarith [Nat.floor_le hnn]⟩
  · by_cases hy1 : y ≤ h + 1
    · exact Or.inr (Or.inl ⟨hyh, hy1⟩)
    · push Not at hy1
      refine Or.inr (Or.inr ⟨Nat.floor (y - h - 1), Or.inr ?_⟩)
      have hnn : 0 ≤ y - h - 1 := by linarith
      exact ⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (y - h - 1)]⟩

private lemma tendsto_forall_sqrt_mul_convolutionPower_Ioo_Icc_sandwich
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {h : ℝ} (hh : 0 < h) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ))) - ε <
        Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioo s (s + h)) ∧
      Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + h)) <
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ))) + ε := by
  intro ε hε
  set v : ℝ := variance id μ
  set D : ℝ := (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹
  have hD : 0 < D := by positivity
  obtain ⟨C, hC, hunit⟩ := exists_pos_forall_sqrt_mul_convolutionPower_Icc_unit_le
    hNonLat hL2 hMean hVar
  have hsum2 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) := by
    have hs := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
    simpa only [Function.comp_def, Nat.cast_succ] using hs
  set S2 : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun m ↦ by positivity
  set η : ℝ := min (h / 4) (ε / (16 * D))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηh : 2 * η < h := by linarith [min_le_left (h / 4) (ε / (16 * D))]
  have hηD : 2 * η * D ≤ ε / 8 := by
    have h1 : η ≤ ε / (16 * D) := min_le_right _ _
    calc 2 * η * D ≤ 2 * (ε / (16 * D)) * D := by gcongr
      _ = ε / 8 := by field_simp [hD.ne']; ring
  set K_tail : ℝ := 8 * C / (Real.pi * η) + 4 * C * h * S2 / Real.pi
  have hK_tail_nn : 0 ≤ K_tail := by positivity
  set A : ℝ := max (16 / (Real.pi * η))
    (max (32 * (h + 2 * η) * D / (Real.pi * η * ε)) (4 * K_tail / ε + 1))
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set q : ℝ := ∫ z in {z : ℝ | η < |z|}, fejerSincKernel A z
  have hq_nn : 0 ≤ q := setIntegral_nonneg
    (measurableSet_lt measurable_const continuous_abs.measurable)
    fun _ _ ↦ fejerSincKernel_nonneg hA.le _
  have hq_le : q ≤ 4 / (Real.pi * A * η) := setIntegral_abs_gt_fejerSincKernel_le hA hη
  have hq_half : q ≤ 1 / 4 := by
    have h1 : 16 / (Real.pi * η) ≤ A := le_max_left _ _
    have h2 : 4 / (Real.pi * A * η) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc (4 : ℝ) = (16 / (Real.pi * η)) * (Real.pi * η) * (1 / 4) := by
            field_simp [Real.pi_ne_zero, hη.ne']; norm_num
        _ ≤ A * (Real.pi * η) * (1 / 4) := by gcongr
        _ = 1 / 4 * (Real.pi * A * η) := by ring
    exact hq_le.trans h2
  have h1mq_pos : 0 < 1 - q := by linarith
  have hinv_le : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀' h1mq_pos]; linarith
  have hup_err : ((1 - q)⁻¹ * (h + 2 * η) - h) * D < ε / 2 := by
    have hq_eps : q * (h + 2 * η) * D ≤ ε / 8 := by
      have hA1 : 32 * (h + 2 * η) * D / (Real.pi * η * ε) ≤ A :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hq_bd : 4 / (Real.pi * A * η) ≤ ε / (8 * (h + 2 * η) * D) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc 4 * (8 * (h + 2 * η) * D) = (32 * (h + 2 * η) * D / (Real.pi * η * ε)) *
              (Real.pi * η * ε) := by field_simp [Real.pi_ne_zero, hη.ne', hε.ne']; norm_num
          _ ≤ A * (Real.pi * η * ε) := mul_le_mul_of_nonneg_right hA1 (by positivity)
          _ = ε * (Real.pi * A * η) := by ring
      calc q * (h + 2 * η) * D ≤ (ε / (8 * (h + 2 * η) * D)) * (h + 2 * η) * D := by
            gcongr; exact hq_le.trans hq_bd
        _ = ε / 8 := by field_simp [(by positivity : 0 < h + 2 * η).ne', hD.ne']
    have hdiff_id : ((1 - q)⁻¹ * (h + 2 * η) - h) * D =
        (1 - q)⁻¹ * (q * (h + 2 * η) * D) + 2 * η * D := by
      field_simp [h1mq_pos.ne']; ring
    rw [hdiff_id]
    calc (1 - q)⁻¹ * (q * (h + 2 * η) * D) + 2 * η * D
        ≤ 2 * (ε / 8) + ε / 8 :=
          add_le_add (mul_le_mul hinv_le hq_eps (by positivity) zero_le_two) hηD
      _ < ε / 2 := by linarith
  have htail_err : K_tail / A < ε / 2 := by
    have hA2 : 4 * K_tail / ε + 1 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_lt_iff₀ hA]
    calc K_tail = (4 * K_tail / ε) * (ε / 4) := by field_simp [hε.ne']
      _ < A * (ε / 2) := by nlinarith
      _ = ε / 2 * A := by ring
  have hconv_up := tendsto_forall_sqrt_mul_integral_smoothedBoxcar_convolutionPower
    hNonLat hL2 hMean hVar (a := -η) (b := h + η) (A := A) (by linarith) hA (ε / 4) (by positivity)
  have hconv_lo := tendsto_forall_sqrt_mul_integral_smoothedBoxcar_convolutionPower
    hNonLat hL2 hMean hVar (a := η) (b := h - η) (A := A) (by linarith) hA (ε / 4) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop 1, hconv_up, hconv_lo] with n hn hup hlo s
  have hup_s := hup s; have hlo_s := hlo s
  have hexp_le : Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s)) (by positivity))
  have hbox_up : ∀ y ∈ Set.Icc (0 : ℝ) h, 1 - q ≤ smoothedBoxcar (-η) (h + η) A y := fun y hy ↦ by
    rw [smoothedBoxcar_def,
      intervalIntegral.integral_comp_sub_left (fun z ↦ fejerSincKernel A z) y,
      intervalIntegral.integral_of_le (by linarith)]
    have hsub : Set.Ioc (-η) η ⊆ Set.Ioc (y - (h + η)) (y - -η) := fun z hz ↦
      ⟨by linarith [hy.2, hz.1], by linarith [hy.1, hz.2]⟩
    have hIoc_eq : ∫ z in Set.Ioc (-η) η, fejerSincKernel A z = 1 - q := by
      have hadd := integral_add_compl (s := Set.Icc (-η) η) measurableSet_Icc
        (integrable_fejerSincKernel A)
      have hcompl : (Set.Icc (-η) η)ᶜ = {z : ℝ | η < |z|} := by
        ext z; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
      rw [integral_fejerSincKernel hA, hcompl, integral_Icc_eq_integral_Ioc] at hadd
      linarith
    rw [← hIoc_eq]
    exact setIntegral_mono_set (integrable_fejerSincKernel A).integrableOn
      (ae_of_all _ (fejerSincKernel_nonneg hA.le)) (Eventually.of_forall hsub)
  have hIcc_int : (1 - q) * (μ.convolutionPower n).real (Set.Icc s (s + h)) ≤
      ∫ x, smoothedBoxcar (-η) (h + η) A (x - s) ∂(μ.convolutionPower n) := by
    have hint1 : Integrable (Set.indicator (Set.Icc s (s + h)) (fun _ ↦ 1 - q))
        (μ.convolutionPower n) :=
      (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Icc
    have hint2 : Integrable (fun x ↦ smoothedBoxcar (-η) (h + η) A (x - s))
        (μ.convolutionPower n) := by
      refine Integrable.of_bound ((measurable_smoothedBoxcar (-η) (h + η) A).comp
        (measurable_id.sub_const s)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothedBoxcar_nonneg (by linarith) hA.le _)]
      exact smoothedBoxcar_le_one (by linarith) hA _
    have hmono := integral_mono hint1 hint2 fun x ↦ by
      by_cases hx : x ∈ Set.Icc s (s + h)
      · rw [Set.indicator_of_mem hx]
        exact hbox_up (x - s) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [Set.indicator_of_notMem hx]
        exact smoothedBoxcar_nonneg (by linarith) hA.le _
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hIcc_lt : Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + h)) <
      (h / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
        Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) + ε := by
    have h1 : Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + h)) ≤
        (1 - q)⁻¹ * (Real.sqrt (n : ℝ) *
          ∫ x, smoothedBoxcar (-η) (h + η) A (x - s) ∂(μ.convolutionPower n)) := by
      rw [← mul_le_mul_iff_right₀ h1mq_pos, mul_inv_cancel_left₀ h1mq_pos.ne']
      calc (1 - q) * (Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + h)))
          = Real.sqrt (n : ℝ) * ((1 - q) * (μ.convolutionPower n).real (Set.Icc s (s + h))) := by
            ring
        _ ≤ Real.sqrt (n : ℝ) *
              ∫ x, smoothedBoxcar (-η) (h + η) A (x - s) ∂(μ.convolutionPower n) :=
            mul_le_mul_of_nonneg_left hIcc_int (Real.sqrt_nonneg _)
    have hup_lt := (abs_lt.mp hup_s).2
    have h2 : Real.sqrt (n : ℝ) *
          ∫ x, smoothedBoxcar (-η) (h + η) A (x - s) ∂(μ.convolutionPower n) <
        (h + 2 * η) * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) + ε / 4 := by
      have hrew : ((h + η) - (-η)) / (Real.sqrt (2 * Real.pi) * Real.sqrt v) =
          (h + 2 * η) * D := by dsimp only [D]; ring
      rw [← hrew]; linarith
    have h3 : (1 - q)⁻¹ * ((h + 2 * η) * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) + ε / 4) ≤
        ((1 - q)⁻¹ * (h + 2 * η) * D) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) + ε / 2 := by
      rw [mul_add]
      refine add_le_add (le_of_eq (by ring)) ?_
      calc (1 - q)⁻¹ * (ε / 4) ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = ε / 2 := by ring
    have h4 : ((1 - q)⁻¹ * (h + 2 * η) * D) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) -
          (h / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
            Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) < ε / 2 := by
      have hrew2 : h / (Real.sqrt (2 * Real.pi) * Real.sqrt v) = h * D := by dsimp only [D]; ring
      rw [hrew2, show ((1 - q)⁻¹ * (h + 2 * η) * D) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) -
          h * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) =
          (((1 - q)⁻¹ * (h + 2 * η) - h) * D) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) by ring]
      calc (((1 - q)⁻¹ * (h + 2 * η) - h) * D) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ)))
          ≤ (((1 - q)⁻¹ * (h + 2 * η) - h) * D) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by
              have hle : h ≤ (1 - q)⁻¹ * (h + 2 * η) := by
                calc h ≤ h + 2 * η := by linarith
                  _ ≤ (1 - q)⁻¹ * (h + 2 * η) := le_mul_of_one_le_left (by positivity)
                      (by rw [one_le_inv₀ h1mq_pos]; linarith)
              exact mul_nonneg (sub_nonneg.mpr hle) hD.le)
        _ < ε / 2 := by simpa only [mul_one] using hup_err
    have h5 : (1 - q)⁻¹ * (Real.sqrt (n : ℝ) *
          ∫ x, smoothedBoxcar (-η) (h + η) A (x - s) ∂(μ.convolutionPower n)) <
        ((1 - q)⁻¹ * (h + 2 * η) * D) * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) + ε / 2 :=
      (mul_lt_mul_of_pos_left h2 (inv_pos.mpr h1mq_pos)).trans_le h3
    linarith
  -- Lower bound via `Ioo s (s + h)` and unit-interval tail bound
  let φ : ℝ → ℝ := fun x ↦ smoothedBoxcar η (h - η) A (x - s)
  have hφ_meas : Measurable φ := (measurable_smoothedBoxcar η (h - η) A).comp
    (measurable_id.sub_const s)
  have hφ_int : Integrable φ (μ.convolutionPower n) := by
    refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothedBoxcar_nonneg (by linarith) hA.le _)]
    exact smoothedBoxcar_le_one (by linarith) hA _
  have hsplit_φ := (integral_add_compl (s := Set.Ioo s (s + h)) measurableSet_Ioo hφ_int).symm
  have hin_le : ∫ x in Set.Ioo s (s + h), φ x ∂(μ.convolutionPower n) ≤
      (μ.convolutionPower n).real (Set.Ioo s (s + h)) := by
    calc ∫ x in Set.Ioo s (s + h), φ x ∂(μ.convolutionPower n)
        ≤ ∫ _ in Set.Ioo s (s + h), (1 : ℝ) ∂(μ.convolutionPower n) :=
          setIntegral_mono_on hφ_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            measurableSet_Ioo fun x _ ↦ smoothedBoxcar_le_one (by linarith) hA _
      _ = (μ.convolutionPower n).real (Set.Ioo s (s + h)) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
  set M₀ : ℝ := 4 / (Real.pi * A * η)
  let Mm : ℕ → ℝ := fun m ↦ 2 * h / (Real.pi * A * ((m : ℝ) + 1) ^ 2)
  let Ineg : ℕ → Set ℝ := fun m ↦ Set.Icc (s - (m : ℝ) - 2) (s - (m : ℝ) - 1)
  let Ipos : ℕ → Set ℝ := fun m ↦ Set.Icc (s + h + (m : ℝ) + 1) (s + h + (m : ℝ) + 2)
  have htail_pt : ∀ x : ℝ,
      (Set.Ioo s (s + h))ᶜ.indicator (fun x ↦ ENNReal.ofReal (φ x)) x ≤
        (Set.Icc (s - 1) s).indicator (fun _ ↦ ENNReal.ofReal M₀) x +
        (Set.Icc (s + h) (s + h + 1)).indicator (fun _ ↦ ENNReal.ofReal M₀) x +
        ∑' m : ℕ, ((Ineg m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x +
          (Ipos m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x) := fun x ↦ by
    by_cases hx : x ∈ (Set.Ioo s (s + h))ᶜ
    · rw [Set.indicator_of_mem hx]
      have hxs : x - s ∉ Set.Ioo (0 : ℝ) h :=
        fun hmem ↦ hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hcov := notMem_Ioo_covered hxs
      have hbd := smoothedBoxcar_tail_bound hη hηh hA (x - s)
      rcases hcov with hL | hR | ⟨m, hmL | hmR⟩
      · have hxI : x ∈ Set.Icc (s - 1) s := ⟨by linarith [hL.1], by linarith [hL.2]⟩
        calc ENNReal.ofReal (φ x) ≤ ENNReal.ofReal M₀ :=
              ENNReal.ofReal_le_ofReal (hbd.1 (Or.inl hL))
          _ = (Set.Icc (s - 1) s).indicator (fun _ ↦ ENNReal.ofReal M₀) x :=
              (Set.indicator_of_mem hxI (fun _ ↦ ENNReal.ofReal M₀)).symm
          _ ≤ _ := le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le) zero_le
      · have hxI : x ∈ Set.Icc (s + h) (s + h + 1) := ⟨by linarith [hR.1], by linarith [hR.2]⟩
        calc ENNReal.ofReal (φ x) ≤ ENNReal.ofReal M₀ :=
              ENNReal.ofReal_le_ofReal (hbd.1 (Or.inr hR))
          _ = (Set.Icc (s + h) (s + h + 1)).indicator (fun _ ↦ ENNReal.ofReal M₀) x :=
              (Set.indicator_of_mem hxI (fun _ ↦ ENNReal.ofReal M₀)).symm
          _ ≤ _ := le_add_of_le_of_nonneg (le_add_of_nonneg_of_le zero_le le_rfl) zero_le
      · have hxI : x ∈ Ineg m := ⟨by linarith [hmL.1], by linarith [hmL.2]⟩
        calc ENNReal.ofReal (φ x) ≤ ENNReal.ofReal (Mm m) :=
              ENNReal.ofReal_le_ofReal (hbd.2 m (Or.inl hmL))
          _ = (Ineg m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x :=
              (Set.indicator_of_mem hxI (fun _ ↦ ENNReal.ofReal (Mm m))).symm
          _ ≤ (Ineg m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x +
                (Ipos m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x := le_self_add
          _ ≤ ∑' k : ℕ, ((Ineg k).indicator (fun _ ↦ ENNReal.ofReal (Mm k)) x +
                (Ipos k).indicator (fun _ ↦ ENNReal.ofReal (Mm k)) x) :=
              le_tsum (f := fun k : ℕ ↦ (Ineg k).indicator (fun _ ↦ ENNReal.ofReal (Mm k)) x +
                (Ipos k).indicator (fun _ ↦ ENNReal.ofReal (Mm k)) x) m
          _ ≤ _ := le_add_of_nonneg_left zero_le
      · have hxI : x ∈ Ipos m := ⟨by linarith [hmR.1], by linarith [hmR.2]⟩
        calc ENNReal.ofReal (φ x) ≤ ENNReal.ofReal (Mm m) :=
              ENNReal.ofReal_le_ofReal (hbd.2 m (Or.inr hmR))
          _ = (Ipos m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x :=
              (Set.indicator_of_mem hxI (fun _ ↦ ENNReal.ofReal (Mm m))).symm
          _ ≤ (Ineg m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x +
                (Ipos m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x := le_add_self
          _ ≤ ∑' k : ℕ, ((Ineg k).indicator (fun _ ↦ ENNReal.ofReal (Mm k)) x +
                (Ipos k).indicator (fun _ ↦ ENNReal.ofReal (Mm k)) x) :=
              le_tsum (f := fun k : ℕ ↦ (Ineg k).indicator (fun _ ↦ ENNReal.ofReal (Mm k)) x +
                (Ipos k).indicator (fun _ ↦ ENNReal.ofReal (Mm k)) x) m
          _ ≤ _ := le_add_of_nonneg_left zero_le
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hunit_enn : ∀ u : ℝ,
      ENNReal.ofReal (Real.sqrt (n : ℝ)) * (μ.convolutionPower n) (Set.Icc u (u + 1)) ≤
        ENNReal.ofReal C := fun u ↦ by
    have hfin : (μ.convolutionPower n) (Set.Icc u (u + 1)) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hunit n hn u)
  have htail_real : Real.sqrt (n : ℝ) * ∫ x in (Set.Ioo s (s + h))ᶜ, φ x ∂(μ.convolutionPower n) ≤
      K_tail / A := by
    have hnonneg_φ : ∀ x, 0 ≤ φ x := fun x ↦ smoothedBoxcar_nonneg (by linarith) hA.le (x - s)
    have hlint_eq : ENNReal.ofReal (∫ x in (Set.Ioo s (s + h))ᶜ, φ x ∂(μ.convolutionPower n)) =
        ∫⁻ x, (Set.Ioo s (s + h))ᶜ.indicator (fun x ↦ ENNReal.ofReal (φ x)) x
          ∂(μ.convolutionPower n) := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn (ae_of_all _ fun _ ↦ hnonneg_φ _),
        lintegral_indicator measurableSet_Ioo.compl]
    have hlint_le : ∫⁻ x, (Set.Ioo s (s + h))ᶜ.indicator (fun x ↦ ENNReal.ofReal (φ x)) x
          ∂(μ.convolutionPower n) ≤
        ENNReal.ofReal M₀ * (μ.convolutionPower n) (Set.Icc (s - 1) s) +
        ENNReal.ofReal M₀ * (μ.convolutionPower n) (Set.Icc (s + h) (s + h + 1)) +
        ∑' m : ℕ, (ENNReal.ofReal (Mm m) * (μ.convolutionPower n) (Ineg m) +
          ENNReal.ofReal (Mm m) * (μ.convolutionPower n) (Ipos m)) := by
      have hm1 : Measurable (fun x : ℝ ↦
          (Set.Icc (s - 1) s).indicator (fun _ ↦ ENNReal.ofReal M₀) x) :=
        measurable_const.indicator measurableSet_Icc
      have hm2 : Measurable (fun x : ℝ ↦
          (Set.Icc (s + h) (s + h + 1)).indicator (fun _ ↦ ENNReal.ofReal M₀) x) :=
        measurable_const.indicator measurableSet_Icc
      have hm12 : Measurable (fun x : ℝ ↦
          (Set.Icc (s - 1) s).indicator (fun _ ↦ ENNReal.ofReal M₀) x +
            (Set.Icc (s + h) (s + h + 1)).indicator (fun _ ↦ ENNReal.ofReal M₀) x) :=
        hm1.add hm2
      have hm3 (m : ℕ) : Measurable (fun x : ℝ ↦
          (Ineg m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x) :=
        measurable_const.indicator measurableSet_Icc
      have hm34 (m : ℕ) : Measurable (fun x : ℝ ↦
          (Ineg m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x +
            (Ipos m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x) :=
        (hm3 m).add (measurable_const.indicator measurableSet_Icc)
      calc ∫⁻ x, (Set.Ioo s (s + h))ᶜ.indicator (fun x ↦ ENNReal.ofReal (φ x)) x
            ∂(μ.convolutionPower n)
          ≤ ∫⁻ x, ((Set.Icc (s - 1) s).indicator (fun _ ↦ ENNReal.ofReal M₀) x +
              (Set.Icc (s + h) (s + h + 1)).indicator (fun _ ↦ ENNReal.ofReal M₀) x +
              ∑' m : ℕ, ((Ineg m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x +
                (Ipos m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x))
              ∂(μ.convolutionPower n) := lintegral_mono htail_pt
        _ = (∫⁻ x, (Set.Icc (s - 1) s).indicator (fun _ ↦ ENNReal.ofReal M₀) x
              ∂(μ.convolutionPower n)) +
            (∫⁻ x, (Set.Icc (s + h) (s + h + 1)).indicator (fun _ ↦ ENNReal.ofReal M₀) x
              ∂(μ.convolutionPower n)) +
            ∑' m : ℕ, ((∫⁻ x, (Ineg m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x
                ∂(μ.convolutionPower n)) +
              (∫⁻ x, (Ipos m).indicator (fun _ ↦ ENNReal.ofReal (Mm m)) x
                ∂(μ.convolutionPower n))) := by
            rw [lintegral_add_left hm12, lintegral_add_left hm1,
              lintegral_tsum (fun m ↦ (hm34 m).aemeasurable)]
            congr 1
            exact tsum_congr fun m ↦ lintegral_add_left (hm3 m) _
        _ = _ := by
            dsimp only [Ineg, Ipos]
            simp only [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    have hmul_enn : ENNReal.ofReal (Real.sqrt (n : ℝ) *
          ∫ x in (Set.Ioo s (s + h))ᶜ, φ x ∂(μ.convolutionPower n)) ≤
        ENNReal.ofReal (K_tail / A) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), hlint_eq]
      calc ENNReal.ofReal (Real.sqrt (n : ℝ)) *
            ∫⁻ x, (Set.Ioo s (s + h))ᶜ.indicator (fun x ↦ ENNReal.ofReal (φ x)) x
              ∂(μ.convolutionPower n)
          ≤ ENNReal.ofReal (Real.sqrt (n : ℝ)) *
              (ENNReal.ofReal M₀ * (μ.convolutionPower n) (Set.Icc (s - 1) s) +
              ENNReal.ofReal M₀ * (μ.convolutionPower n) (Set.Icc (s + h) (s + h + 1)) +
              ∑' m : ℕ, (ENNReal.ofReal (Mm m) * (μ.convolutionPower n) (Ineg m) +
                ENNReal.ofReal (Mm m) * (μ.convolutionPower n) (Ipos m))) := by gcongr
        _ = ENNReal.ofReal M₀ * (ENNReal.ofReal (Real.sqrt (n : ℝ)) *
              (μ.convolutionPower n) (Set.Icc (s - 1) ((s - 1) + 1))) +
            ENNReal.ofReal M₀ * (ENNReal.ofReal (Real.sqrt (n : ℝ)) *
              (μ.convolutionPower n) (Set.Icc (s + h) ((s + h) + 1))) +
            ∑' m : ℕ, (ENNReal.ofReal (Mm m) * (ENNReal.ofReal (Real.sqrt (n : ℝ)) *
                (μ.convolutionPower n) (Set.Icc (s - (m : ℝ) - 2) ((s - (m : ℝ) - 2) + 1))) +
              ENNReal.ofReal (Mm m) * (ENNReal.ofReal (Real.sqrt (n : ℝ)) *
                (μ.convolutionPower n) (Set.Icc (s + h + (m : ℝ) + 1)
                  ((s + h + (m : ℝ) + 1) + 1)))) := by
            rw [mul_add, mul_add, ← ENNReal.tsum_mul_left]
            have h1 : (s - 1) + 1 = s := by ring
            rw [h1]
            congr 1
            · congr 1 <;> ring
            · refine tsum_congr fun m ↦ ?_
              have h2 : (s - (m : ℝ) - 2) + 1 = s - (m : ℝ) - 1 := by ring
              have h3 : (s + h + (m : ℝ) + 1) + 1 = s + h + (m : ℝ) + 2 := by ring
              dsimp only [Ineg, Ipos]
              rw [h2, h3, mul_add]
              congr 1 <;> ring
        _ ≤ ENNReal.ofReal M₀ * ENNReal.ofReal C + ENNReal.ofReal M₀ * ENNReal.ofReal C +
              ∑' m : ℕ, (ENNReal.ofReal (Mm m) * ENNReal.ofReal C +
                ENNReal.ofReal (Mm m) * ENNReal.ofReal C) := by
            refine add_le_add (add_le_add (by gcongr; exact hunit_enn (s - 1))
              (by gcongr; exact hunit_enn (s + h))) (tsum_le_tsum fun m ↦ ?_)
            exact add_le_add (by gcongr; exact hunit_enn _) (by gcongr; exact hunit_enn _)
        _ = ENNReal.ofReal (2 * M₀ * C + ∑' m : ℕ, 2 * Mm m * C) := by
            have hsum_mm : Summable (fun m : ℕ ↦ 2 * Mm m * C) := by
              have hEq : (fun m : ℕ ↦ 2 * Mm m * C) =
                  fun m : ℕ ↦ (4 * C * h / (Real.pi * A)) * (1 / ((m : ℝ) + 1) ^ 2) := by
                ext m; dsimp only [Mm]; field_simp [Real.pi_ne_zero, hA.ne']; ring
              rw [hEq]; exact hsum2.mul_left _
            have hterm_eq : ∀ m : ℕ,
                ENNReal.ofReal (Mm m) * ENNReal.ofReal C +
                  ENNReal.ofReal (Mm m) * ENNReal.ofReal C =
                  ENNReal.ofReal (2 * Mm m * C) := fun m ↦ by
              rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Mm m),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
            simp_rw [hterm_eq]
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ M₀),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_mm,
              ← ENNReal.ofReal_add (by positivity) (tsum_nonneg fun m ↦ by positivity)]
            congr 1; ring
        _ = ENNReal.ofReal (K_tail / A) := by
            congr 1
            have hsum_rw : (∑' m : ℕ, 2 * Mm m * C) = (4 * C * h / (Real.pi * A)) * S2 := by
              rw [← tsum_mul_left]
              refine tsum_congr fun m ↦ ?_
              dsimp only [Mm]; field_simp [Real.pi_ne_zero, hA.ne']; ring
            rw [hsum_rw]
            dsimp only [K_tail, M₀]
            field_simp [Real.pi_ne_zero, hA.ne', hη.ne']
            ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_enn
  have hIoo_gt : (h / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
        Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) - ε <
      Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioo s (s + h)) := by
    have hlo_gt := (abs_lt.mp hlo_s).1
    have hrew : ((h - η) - η) / (Real.sqrt (2 * Real.pi) * Real.sqrt v) =
        (h - 2 * η) * D := by dsimp only [D]; ring
    have hrew2 : h / (Real.sqrt (2 * Real.pi) * Real.sqrt v) = h * D := by dsimp only [D]; ring
    rw [hrew] at hlo_gt
    rw [hrew2]
    have hsqrt_split : Real.sqrt (n : ℝ) * ∫ x, φ x ∂(μ.convolutionPower n) ≤
        Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioo s (s + h)) + K_tail / A := by
      calc Real.sqrt (n : ℝ) * ∫ x, φ x ∂(μ.convolutionPower n)
          = Real.sqrt (n : ℝ) * (∫ x in Set.Ioo s (s + h), φ x ∂(μ.convolutionPower n)) +
              Real.sqrt (n : ℝ) * (∫ x in (Set.Ioo s (s + h))ᶜ, φ x ∂(μ.convolutionPower n)) := by
            rw [hsplit_φ, mul_add]
        _ ≤ Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioo s (s + h)) + K_tail / A :=
            add_le_add (mul_le_mul_of_nonneg_left hin_le (Real.sqrt_nonneg _)) htail_real
    have h_eta_bd : (h - 2 * η) * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) ≥
        h * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) - ε / 8 := by
      have hdiff_le : 2 * η * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) ≤ ε / 8 :=
        (mul_le_of_le_one_right (by positivity) hexp_le).trans hηD
      linarith [show (h - 2 * η) * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) =
        h * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) -
          2 * η * D * Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) by ring]
    linarith
  exact ⟨hIoo_gt, hIcc_lt⟩

private lemma tendsto_forall_sqrt_mul_convolutionPower_interval_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    (I : ℝ → ℝ → Set ℝ)
    (hI_sub : ∀ s h : ℝ, 0 < h → Set.Ioo s (s + h) ⊆ I s (s + h) ∧ I s (s + h) ⊆ Set.Icc s (s + h))
    {h : ℝ} (hh : 0 < h) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (I s (s + h)) -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))| < ε := by
  intro ε hε
  filter_upwards [tendsto_forall_sqrt_mul_convolutionPower_Ioo_Icc_sandwich
    hNonLat hL2 hMean hVar hh ε hε] with n hn s
  obtain ⟨hlo, hhi⟩ := hn s
  have h1 : (μ.convolutionPower n).real (Set.Ioo s (s + h)) ≤
      (μ.convolutionPower n).real (I s (s + h)) :=
    measureReal_mono (hI_sub s h hh).1
  have h2 : (μ.convolutionPower n).real (I s (s + h)) ≤
      (μ.convolutionPower n).real (Set.Icc s (s + h)) :=
    measureReal_mono (hI_sub s h hh).2
  have hm1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
  have hm2 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (n : ℝ))
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_iSup_abs_of_forall_eventually {f : ℕ → ℝ → ℝ}
    (hbdd : ∀ n, BddAbove (Set.range fun s : ℝ ↦ |f n s|))
    (hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |f n s| < ε) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ, |f n s|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ s : ℝ, |f n s| :=
    le_ciSup_of_le (hbdd n) 0 (abs_nonneg _)
  have hsup_le : (⨆ s : ℝ, |f n s|) ≤ ε / 2 :=
    ciSup_le fun s ↦ (hN n hn s).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

/-- **Stone's Non-Lattice Local Central Limit Theorem (uniform `∀ ε, ∀ᶠ n, ∀ s` form)** on
half-open intervals `Set.Ico s (s + h)`. -/
theorem tendsto_forall_sqrt_mul_convolutionPower_Ico_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {h : ℝ} (hh : 0 < h) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ico s (s + h)) -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))| < ε :=
  tendsto_forall_sqrt_mul_convolutionPower_interval_sub_gaussian hNonLat hL2 hMean hVar Set.Ico
    (fun _ _ _ ↦ ⟨Set.Ioo_subset_Ico_self, Set.Ico_subset_Icc_self⟩) hh

/-- **Stone's Non-Lattice Local Central Limit Theorem (`Set.Ico`)**:
`⨆ s : ℝ, |√n · (μ^{*n})([s, s + h)) - (h / (√(2π) σ)) · exp(-s^2 / (2 σ^2 n))| → 0`. -/
theorem tendsto_iSup_abs_sqrt_mul_convolutionPower_Ico_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
      |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ico s (s + h)) -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))|)
      atTop (𝓝 0) :=
  tendsto_iSup_abs_of_forall_eventually
    (fun n ↦ bddAbove_range_abs_sqrt_mul_interval_sub_gaussian
      (μ.convolutionPower n) Set.Ico n h (variance id μ))
    (tendsto_forall_sqrt_mul_convolutionPower_Ico_sub_gaussian hNonLat hL2 hMean hVar hh)

/-- **Stone's Non-Lattice Local Central Limit Theorem (`Set.Icc`)**:
`⨆ s : ℝ, |√n · (μ^{*n})([s, s + h]) - (h / (√(2π) σ)) · exp(-s^2 / (2 σ^2 n))| → 0`. -/
theorem tendsto_iSup_abs_sqrt_mul_convolutionPower_Icc_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
      |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Icc s (s + h)) -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))|)
      atTop (𝓝 0) :=
  tendsto_iSup_abs_of_forall_eventually
    (fun n ↦ bddAbove_range_abs_sqrt_mul_interval_sub_gaussian
      (μ.convolutionPower n) Set.Icc n h (variance id μ))
    (tendsto_forall_sqrt_mul_convolutionPower_interval_sub_gaussian hNonLat hL2 hMean hVar Set.Icc
      (fun _ _ _ ↦ ⟨Set.Ioo_subset_Icc_self, le_rfl⟩) hh)

/-- **Stone's Non-Lattice Local Central Limit Theorem (`Set.Ioc`)**:
`⨆ s : ℝ, |√n · (μ^{*n})((s, s + h]) - (h / (√(2π) σ)) · exp(-s^2 / (2 σ^2 n))| → 0`. -/
theorem tendsto_iSup_abs_sqrt_mul_convolutionPower_Ioc_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
      |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioc s (s + h)) -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))|)
      atTop (𝓝 0) :=
  tendsto_iSup_abs_of_forall_eventually
    (fun n ↦ bddAbove_range_abs_sqrt_mul_interval_sub_gaussian
      (μ.convolutionPower n) Set.Ioc n h (variance id μ))
    (tendsto_forall_sqrt_mul_convolutionPower_interval_sub_gaussian hNonLat hL2 hMean hVar Set.Ioc
      (fun _ _ _ ↦ ⟨Set.Ioo_subset_Ioc_self, Set.Ioc_subset_Icc_self⟩) hh)

/-- **Stone's Non-Lattice Local Central Limit Theorem (`Set.Ioo`)**:
`⨆ s : ℝ, |√n · (μ^{*n})((s, s + h)) - (h / (√(2π) σ)) · exp(-s^2 / (2 σ^2 n))| → 0`. -/
theorem tendsto_iSup_abs_sqrt_mul_convolutionPower_Ioo_sub_gaussian
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
      |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ioo s (s + h)) -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))|)
      atTop (𝓝 0) :=
  tendsto_iSup_abs_of_forall_eventually
    (fun n ↦ bddAbove_range_abs_sqrt_mul_interval_sub_gaussian
      (μ.convolutionPower n) Set.Ioo n h (variance id μ))
    (tendsto_forall_sqrt_mul_convolutionPower_interval_sub_gaussian hNonLat hL2 hMean hVar Set.Ioo
      (fun _ _ _ ↦ ⟨le_rfl, Set.Ioo_subset_Icc_self⟩) hh)

end StoneIntervals

/-! ### 3. I.I.D. Random Walk Stone Local Central Limit Theorem -/

section RandomWalk

private lemma iid_finsetSum_law_and_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hMean : ∫ ω, X 0 ω ∂P = 0) :
    IsProbabilityMeasure (P.map (X 0)) ∧
    MemLp id 2 (P.map (X 0)) ∧
    ∫ x, x ∂(P.map (X 0)) = 0 ∧
    variance id (P.map (X 0)) = variance (X 0) P ∧
    (∀ n : ℕ, HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)
      ((P.map (X 0)).convolutionPower n) P) := by
  have hX0 : AEMeasurable (X 0) P := (hIdent 0).aemeasurable_fst
  have hprob : IsProbabilityMeasure (P.map (X 0)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX0 MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hL2_map : MemLp id 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX0).mpr hL2
  have hMean_map : ∫ x, x ∂(P.map (X 0)) = 0 := by
    simpa only [id_eq] using (integral_map hX0 aestronglyMeasurable_id).trans hMean
  have hVar_map : variance id (P.map (X 0)) = variance (X 0) P :=
    (HasLaw.variance_eq ⟨hX0, rfl⟩).symm
  have hLaw : ∀ n : ℕ, HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)
      ((P.map (X 0)).convolutionPower n) P := fun n ↦ by
    simpa only [Finset.sum_fn, Finset.card_range] using
      hindep.hasLaw_finset_sum_convolutionPower
        (fun i ↦ ⟨(hIdent i).aemeasurable_fst, (hIdent i).map_eq⟩) (Finset.range n)
  exact ⟨hprob, hL2_map, hMean_map, hVar_map, hLaw⟩

private lemma measureReal_finsetSum_eq_convolutionPower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hLaw : ∀ n : ℕ, HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (μ.convolutionPower n) P)
    (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real {ω | (∑ i ∈ Finset.range n, X i ω) ∈ s} = (μ.convolutionPower n).real s := by
  rw [measureReal_def, measureReal_def, ← (hLaw n).map_eq,
    Measure.map_apply_of_aemeasurable (hLaw n).aemeasurable hs]
  rfl

/-- **Uniform half-open-interval upper bound for i.i.d. random walks**: for centered i.i.d.
square-integrable non-lattice increments `(X i)` with positive variance and `h > 0`,
`√n · P(∑_{i < n} X_i ∈ [s, s + h))` is bounded uniformly in `n ≥ 1` and `s ∈ ℝ`. -/
theorem exists_pos_forall_sqrt_mul_measureReal_finsetSum_Ico_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P) {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      Real.sqrt (n : ℝ) * P.real {ω | (∑ i ∈ Finset.range n, X i ω) ∈ Set.Ico s (s + h)} ≤ C := by
  obtain ⟨_, hL2m, hMm, hVm, hLaw⟩ := iid_finsetSum_law_and_moments hindep hIdent hL2 hMean
  obtain ⟨C, hC, hbd⟩ := exists_pos_forall_sqrt_mul_convolutionPower_Ico_le
    hNonLat hL2m hMm (hVm.symm ▸ hVar) hh
  exact ⟨C, hC, fun n hn s ↦ by
    rw [measureReal_finsetSum_eq_convolutionPower hLaw n measurableSet_Ico]; exact hbd n hn s⟩

/-- **Stone's Non-Lattice Local CLT for i.i.d. random walks (uniform `∀ ε, ∀ᶠ n, ∀ s` form,
`Set.Ico`)**. -/
theorem tendsto_forall_sqrt_mul_measureReal_finsetSum_Ico_sub_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P) {h : ℝ} (hh : 0 < h) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |Real.sqrt (n : ℝ) * P.real {ω | (∑ i ∈ Finset.range n, X i ω) ∈ Set.Ico s (s + h)} -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance (X 0) P))) *
          Real.exp (-s ^ 2 / (2 * variance (X 0) P * (n : ℝ)))| < ε := by
  obtain ⟨_, hL2m, hMm, hVm, hLaw⟩ := iid_finsetSum_law_and_moments hindep hIdent hL2 hMean
  have hlim := tendsto_forall_sqrt_mul_convolutionPower_Ico_sub_gaussian
    hNonLat hL2m hMm (hVm.symm ▸ hVar) hh
  intro ε hε
  filter_upwards [hlim ε hε] with n hn s
  rw [measureReal_finsetSum_eq_convolutionPower hLaw n measurableSet_Ico, ← hVm]; exact hn s

/-- **Stone's Non-Lattice Local CLT for i.i.d. random walks (`Set.Ico`)**. -/
theorem tendsto_iSup_abs_sqrt_mul_measureReal_finsetSum_Ico_sub_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
      |Real.sqrt (n : ℝ) * P.real {ω | (∑ i ∈ Finset.range n, X i ω) ∈ Set.Ico s (s + h)} -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance (X 0) P))) *
          Real.exp (-s ^ 2 / (2 * variance (X 0) P * (n : ℝ)))|)
      atTop (𝓝 0) := by
  obtain ⟨_, hL2m, hMm, hVm, hLaw⟩ := iid_finsetSum_law_and_moments hindep hIdent hL2 hMean
  refine (tendsto_iSup_abs_sqrt_mul_convolutionPower_Ico_sub_gaussian
    hNonLat hL2m hMm (hVm.symm ▸ hVar) hh).congr fun n ↦ ?_
  congr 1; ext s
  rw [measureReal_finsetSum_eq_convolutionPower hLaw n measurableSet_Ico, hVm]

/-- **Stone's Non-Lattice Local CLT for i.i.d. random walks (`Set.Icc`)**. -/
theorem tendsto_iSup_abs_sqrt_mul_measureReal_finsetSum_Icc_sub_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
      |Real.sqrt (n : ℝ) * P.real {ω | (∑ i ∈ Finset.range n, X i ω) ∈ Set.Icc s (s + h)} -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance (X 0) P))) *
          Real.exp (-s ^ 2 / (2 * variance (X 0) P * (n : ℝ)))|)
      atTop (𝓝 0) := by
  obtain ⟨_, hL2m, hMm, hVm, hLaw⟩ := iid_finsetSum_law_and_moments hindep hIdent hL2 hMean
  refine (tendsto_iSup_abs_sqrt_mul_convolutionPower_Icc_sub_gaussian
    hNonLat hL2m hMm (hVm.symm ▸ hVar) hh).congr fun n ↦ ?_
  congr 1; ext s
  rw [measureReal_finsetSum_eq_convolutionPower hLaw n measurableSet_Icc, hVm]

/-- **Stone's Non-Lattice Local CLT for i.i.d. random walks (`Set.Ioc`)**. -/
theorem tendsto_iSup_abs_sqrt_mul_measureReal_finsetSum_Ioc_sub_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
      |Real.sqrt (n : ℝ) * P.real {ω | (∑ i ∈ Finset.range n, X i ω) ∈ Set.Ioc s (s + h)} -
        (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance (X 0) P))) *
          Real.exp (-s ^ 2 / (2 * variance (X 0) P * (n : ℝ)))|)
      atTop (𝓝 0) := by
  obtain ⟨_, hL2m, hMm, hVm, hLaw⟩ := iid_finsetSum_law_and_moments hindep hIdent hL2 hMean
  refine (tendsto_iSup_abs_sqrt_mul_convolutionPower_Ioc_sub_gaussian
    hNonLat hL2m hMm (hVm.symm ▸ hVar) hh).congr fun n ↦ ?_
  congr 1; ext s
  rw [measureReal_finsetSum_eq_convolutionPower hLaw n measurableSet_Ioc, hVm]

end RandomWalk

end ProbabilityTheory
