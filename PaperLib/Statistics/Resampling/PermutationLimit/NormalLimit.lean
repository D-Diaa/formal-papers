/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Resampling.PermutationLimit.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

/-!
# Two-Sample Difference-in-Means CLT and Normal-Location Likelihood Ratios

This module establishes the unconditional two-sample difference-in-means central limit theorem
via the Lindeberg–Feller central limit theorem, together with the normal-location quantile
calibration and exact log-likelihood ratio identities. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProbabilityTheory.tendstoInDistribution_twoSampleDiffInMeans`: for row-wise independent
  observations with `IdentDistrib` to `Y₁₀` (mean `μ₁`, variance `σ₁²`) on `i < m k` and to `Y₀₀`
  (mean `μ₀`, variance `σ₀²`) on `m k ≤ i`, under `N k → ∞`, `m k / N k → p₁ > 0`, and
  `n k / N k → p₀ > 0`,
  `√(N k) * (twoSampleDiffInMeans (m k) (n k) 1 (fun i ↦ Y k i ω) - (μ₁ - μ₀))`
  converges in distribution to `gaussianReal 0 (Real.toNNReal (σ₁² / p₁ + σ₀² / p₀))`.
* `PaperLib.ProbabilityTheory.cdf_gaussianReal_zero_sqrt_mul_stdNormalQuantile`: evaluates
  `cdf (gaussianReal 0 (Real.toNNReal V)) (√V * stdNormalQuantile p) = p` for `V > 0` and
  `p ∈ (0, 1)`.
* `PaperLib.ProbabilityTheory.log_gaussianPDFReal_div_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.log_gaussianPDFReal_div_gaussianPDFReal_stdNormalQuantile`: exact
  log-likelihood ratio between `gaussianReal h (Real.toNNReal V)` and
  `gaussianReal 0 (Real.toNNReal V)` at any real `x` and at `√V * stdNormalQuantile p`.
* `PaperLib.ProbabilityTheory.normalLocation_cdf_and_log_lr_stdNormalQuantile`: combined
  normal-location quantile calibration and log-likelihood ratio identity.

## References

* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, Springer, New York, 2005,
  Theorem 15.2.3, `doi:10.1007/0-387-27605-x`.
* E. Chung and J. P. Romano, *Exact and asymptotically robust permutation tests*, The Annals of
  Statistics (2013), `doi:10.1214/13-aos1090`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, Cambridge, 1998,
  `doi:10.1017/cbo9780511802256`.

## Tags

central limit theorem, two-sample difference in means, Lindeberg-Feller, Gaussian quantile,
log-likelihood ratio
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Two-Sample Difference-in-Means Central Limit Theorem -/

section TwoSampleCLT

private lemma tendsto_tail_integral_sq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Z : Ω₀ → ℝ} (hZ : MemLp Z 2 P₀) :
    Tendsto (fun M : ℝ ↦ ∫ ω in {ω | M < |Z ω|}, Z ω ^ 2 ∂P₀) atTop (𝓝 0) := by
  let μ₀ : Measure ℝ := P₀.map Z
  have hsq_μ₀ : Integrable (fun x : ℝ ↦ x ^ 2) μ₀ :=
    (integrable_map_measure (by fun_prop) hZ.aemeasurable).mpr hZ.integrable_sq
  have hnat : Tendsto (fun M : ℕ ↦ ∫ ω in {ω | (M : ℝ) < |Z ω|}, Z ω ^ 2 ∂P₀) atTop (𝓝 0) := by
    have hset : (fun M : ℕ ↦ ∫ ω in {ω | (M : ℝ) < |Z ω|}, Z ω ^ 2 ∂P₀) =
        fun M : ℕ ↦ ∫ x, {y : ℝ | (M : ℝ) < |y|}.indicator (fun y ↦ y ^ 2) x ∂μ₀ := by
      funext M
      have hopen : MeasurableSet {y : ℝ | (M : ℝ) < |y|} :=
        (isOpen_lt continuous_const continuous_abs).measurableSet
      change ∫ ω in Z ⁻¹' {y : ℝ | (M : ℝ) < |y|}, Z ω ^ 2 ∂P₀ = _
      rw [← setIntegral_map hopen (continuous_pow 2).aestronglyMeasurable hZ.aemeasurable,
        ← integral_indicator hopen]
    rw [hset]
    simpa [integral_zero] using tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ x ^ 2)
      (fun M : ℕ ↦ ((continuous_pow 2).aestronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_abs).measurableSet)) hsq_μ₀
      (fun M ↦ .of_forall fun x ↦ by
        by_cases hx : (M : ℝ) < |x|
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg x)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact sq_nonneg x)
      (.of_forall fun x ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr' <|
        (eventually_gt_atTop ⌊|x|⌋₊).mono fun M hM ↦ by
          have h1 : (⌊|x|⌋₊ : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
          exact (Set.indicator_of_notMem (f := fun y : ℝ ↦ y ^ 2)
            (not_lt.mpr ((Nat.lt_floor_add_one |x|).le.trans h1))).symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnat.comp tendsto_nat_floor_atTop) (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  exact setIntegral_mono_set hZ.integrable_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
    (.of_forall fun _ hω ↦ (Nat.floor_le hM).trans_lt hω)

private lemma tendsto_inv_div_atTop {m : ℕ → ℕ} {N : ℕ → ℝ} {p : ℝ}
    (hp : 0 < p) (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p)) :
    Tendsto (fun k ↦ N k / (m k : ℝ)) atTop (𝓝 p⁻¹) :=
  ((tendsto_inv₀ hp.ne').comp hm_lim).congr fun _ ↦ by simp [inv_div]

private lemma tendsto_sqrt_div_atTop_zero {m : ℕ → ℕ} {N : ℕ → ℝ} {p : ℝ}
    (hN_top : Tendsto N atTop atTop) (hp : 0 < p)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p)) :
    Tendsto (fun k ↦ √(N k) / (m k : ℝ)) atTop (𝓝 0) := by
  have hm_top : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop :=
    (hm_lim.pos_mul_atTop hp hN_top).congr' <| (hN_top.eventually_gt_atTop 0).mono fun _ hk ↦
      div_mul_cancel₀ _ hk.ne'
  have hdiv : Tendsto (fun k ↦ √(N k / (m k : ℝ)) / √(m k : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using
      ((Real.continuous_sqrt.tendsto p⁻¹).comp (tendsto_inv_div_atTop hp hm_lim)).mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hm_top))
  refine hdiv.congr' ?_
  filter_upwards [hN_top.eventually_gt_atTop 0, hm_top.eventually_gt_atTop 0] with k hNk hmk
  rw [Real.sqrt_div hNk.le, div_div, ← Real.sqrt_mul hmk.le, Real.sqrt_mul_self hmk.le]

private lemma setIntegral_sq_eq_of_identDistrib {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {X : Ω → ℝ} {Z : Ω₀ → ℝ} {c ε : ℝ}
    (hc : c ≠ 0) (hX : IdentDistrib X (fun ω ↦ c * Z ω) P P₀) :
    ∫ ω in {ω | ε < |X ω|}, X ω ^ 2 ∂P =
      c ^ 2 * ∫ ω in {ω | ε / |c| < |Z ω|}, Z ω ^ 2 ∂P₀ := by
  have hB : MeasurableSet {x : ℝ | ε < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hL : ∫ y in {x | ε < |x|}, y ^ 2 ∂P.map X = ∫ ω in {ω | ε < |X ω|}, X ω ^ 2 ∂P :=
    setIntegral_map hB (continuous_pow 2).aestronglyMeasurable hX.aemeasurable_fst
  have hR : ∫ y in {x | ε < |x|}, y ^ 2 ∂P₀.map (fun ω ↦ c * Z ω) =
      ∫ ω in {ω | ε < |c * Z ω|}, (c * Z ω) ^ 2 ∂P₀ :=
    setIntegral_map hB (continuous_pow 2).aestronglyMeasurable hX.aemeasurable_snd
  rw [← hL, hX.map_eq, hR]
  simp_rw [show {ω : Ω₀ | ε < |c * Z ω|} = {ω : Ω₀ | ε / |c| < |Z ω|} from
    Set.ext fun ω ↦ by simp [abs_mul, div_lt_iff₀' (abs_pos.mpr hc)], mul_pow, integral_const_mul]

private lemma integral_sq_eq_of_identDistrib {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {X : Ω → ℝ} {Z : Ω₀ → ℝ} {c : ℝ}
    (hX : IdentDistrib X (fun ω ↦ c * Z ω) P P₀) :
    ∫ ω, X ω ^ 2 ∂P = c ^ 2 * ∫ ω, Z ω ^ 2 ∂P₀ := by
  have hi := (hX.comp (u := fun y : ℝ ↦ y ^ 2) (by fun_prop)).integral_eq
  dsimp only [Function.comp_def] at hi
  rw [hi]
  simp_rw [mul_pow, integral_const_mul]

private noncomputable def twoSampleArray {Ω : ℕ → Type*} (m n : ℕ → ℕ) (N : ℕ → ℝ)
    (Y : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ) (μ₁ μ₀ : ℝ) (k j : ℕ) (ω : Ω k) : ℝ :=
  if hj : j < m k + n k then
    if j < m k then (√(N k) / (m k : ℝ)) * (Y k ⟨j, hj⟩ ω - μ₁)
    else -(√(N k) / (n k : ℝ)) * (Y k ⟨j, hj⟩ ω - μ₀)
  else 0

private lemma twoSampleArray_identDistrib_left {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    {m n : ℕ → ℕ} (N : ℕ → ℝ) {Y : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    {Y₁₀ : Ω₁ → ℝ} (μ₁ μ₀ : ℝ)
    (hident₁ : ∀ k, ∀ i : Fin (m k + n k), i.val < m k → IdentDistrib (Y k i) Y₁₀ (P k) P₁)
    {k j : ℕ} (hj : j < m k) :
    IdentDistrib (twoSampleArray m n N Y μ₁ μ₀ k j)
      (fun ω ↦ (√(N k) / (m k : ℝ)) * (Y₁₀ ω - μ₁)) (P k) P₁ := by
  have hj' : j < m k + n k := lt_of_lt_of_le hj (Nat.le_add_right _ _)
  rw [show twoSampleArray m n N Y μ₁ μ₀ k j =
      fun ω ↦ (√(N k) / (m k : ℝ)) * (Y k ⟨j, hj'⟩ ω - μ₁) from
    funext fun ω ↦ by dsimp only [twoSampleArray]; rw [dite_eq_left hj', ite_eq_left hj]]
  exact (hident₁ k ⟨j, hj'⟩ hj).comp (u := fun y ↦ (√(N k) / (m k : ℝ)) * (y - μ₁)) (by fun_prop)

private lemma twoSampleArray_identDistrib_right {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {m n : ℕ → ℕ} (N : ℕ → ℝ) {Y : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    {Y₀₀ : Ω₀ → ℝ} (μ₁ μ₀ : ℝ)
    (hident₀ : ∀ k, ∀ i : Fin (m k + n k), m k ≤ i.val → IdentDistrib (Y k i) Y₀₀ (P k) P₀)
    {k j : ℕ} (hjm : m k ≤ j) (hj : j < m k + n k) :
    IdentDistrib (twoSampleArray m n N Y μ₁ μ₀ k j)
      (fun ω ↦ -(√(N k) / (n k : ℝ)) * (Y₀₀ ω - μ₀)) (P k) P₀ := by
  rw [show twoSampleArray m n N Y μ₁ μ₀ k j =
      fun ω ↦ -(√(N k) / (n k : ℝ)) * (Y k ⟨j, hj⟩ ω - μ₀) from
    funext fun ω ↦ by
      dsimp only [twoSampleArray]; rw [dite_eq_left hj, ite_eq_right (not_lt.mpr hjm)]]
  exact (hident₀ k ⟨j, hj⟩ hjm).comp (u := fun y ↦ -(√(N k) / (n k : ℝ)) * (y - μ₀)) (by fun_prop)

private lemma sum_range_twoSampleArray_eq {Ω : ℕ → Type*} {m n : ℕ → ℕ}
    (hm : ∀ k, 1 ≤ m k) (hn : ∀ k, 1 ≤ n k) {N : ℕ → ℝ}
    {Y : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ} {μ₁ μ₀ : ℝ} (k : ℕ) (ω : Ω k) :
    ∑ j ∈ Finset.range (m k + n k), twoSampleArray m n N Y μ₁ μ₀ k j ω =
      √(N k) * (twoSampleDiffInMeans (m k) (n k) 1 (fun i ↦ Y k i ω) - (μ₁ - μ₀)) := by
  have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hm k))
  have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k))
  rw [Finset.sum_range_add, twoSampleDiffInMeans_one]
  have h1 : ∑ j ∈ Finset.range (m k), twoSampleArray m n N Y μ₁ μ₀ k j ω =
      ∑ i : Fin (m k), (√(N k) / (m k : ℝ)) * (Y k (Fin.castAdd (n k) i) ω - μ₁) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ twoSampleArray m n N Y μ₁ μ₀ k j ω)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [twoSampleArray]
    rw [dite_eq_left (lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)), ite_eq_left i.isLt]
    rfl
  have h0 : ∑ j ∈ Finset.range (n k), twoSampleArray m n N Y μ₁ μ₀ k (m k + j) ω =
      ∑ j : Fin (n k), -(√(N k) / (n k : ℝ)) * (Y k (Fin.natAdd (m k) j) ω - μ₀) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ twoSampleArray m n N Y μ₁ μ₀ k (m k + j) ω)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [twoSampleArray]
    rw [dite_eq_left (Nat.add_lt_add_left j.isLt _),
      ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))]
    rfl
  rw [h1, h0, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  field_simp [hm_ne, hn_ne]
  ring

private lemma isLindebergArray_twoSampleArray {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} {Ω₁ Ω₀ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₀]
    {P₁ : Measure Ω₁} [IsFiniteMeasure P₁] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    {m n : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (hn : ∀ k, 1 ≤ n k)
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop)
    {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p₁))
    (hn_lim : Tendsto (fun k ↦ (n k : ℝ) / N k) atTop (𝓝 p₀))
    {Y : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    {Y₁₀ : Ω₁ → ℝ} {Y₀₀ : Ω₀ → ℝ} (hY₁₀ : MemLp Y₁₀ 2 P₁) (hY₀₀ : MemLp Y₀₀ 2 P₀)
    {μ₁ μ₀ : ℝ}
    (hident₁ : ∀ k, ∀ i : Fin (m k + n k), i.val < m k → IdentDistrib (Y k i) Y₁₀ (P k) P₁)
    (hident₀ : ∀ k, ∀ i : Fin (m k + n k), m k ≤ i.val → IdentDistrib (Y k i) Y₀₀ (P k) P₀) :
    IsLindebergArray (twoSampleArray m n N Y μ₁ μ₀) (fun k ↦ m k + n k) P := by
  let Z₁ : Ω₁ → ℝ := fun ω ↦ Y₁₀ ω - μ₁
  let Z₀ : Ω₀ → ℝ := fun ω ↦ Y₀₀ ω - μ₀
  have hZ₁_mem : MemLp Z₁ 2 P₁ := hY₁₀.sub (memLp_const μ₁)
  have hZ₀_mem : MemLp Z₀ 2 P₀ := hY₀₀.sub (memLp_const μ₀)
  let c₁ : ℕ → ℝ := fun k ↦ √(N k) / (m k : ℝ)
  let c₀ : ℕ → ℝ := fun k ↦ √(N k) / (n k : ℝ)
  have hc₁_pos (k : ℕ) : 0 < c₁ k := div_pos (Real.sqrt_pos.mpr (hN k)) (Nat.cast_pos.mpr (hm k))
  have hc₀_pos (k : ℕ) : 0 < c₀ k := div_pos (Real.sqrt_pos.mpr (hN k)) (Nat.cast_pos.mpr (hn k))
  rw [isLindebergArray_iff]
  refine ⟨fun k j hj ↦ ?_, fun ε hε ↦ ?_⟩
  · by_cases hjm : j < m k
    · exact (twoSampleArray_identDistrib_left N μ₁ μ₀ hident₁ hjm).memLp_iff.mpr
        (hZ₁_mem.const_mul (c₁ k))
    · exact (twoSampleArray_identDistrib_right N μ₁ μ₀ hident₀ (not_lt.mp hjm) hj).memLp_iff.mpr
        (hZ₀_mem.const_mul (-c₀ k))
  · have hsum_eq : (fun k ↦ ∑ j ∈ Finset.range (m k + n k),
          ∫ ω in {ω | ε < |twoSampleArray m n N Y μ₁ μ₀ k j ω|},
            twoSampleArray m n N Y μ₁ μ₀ k j ω ^ 2 ∂P k) =
        fun k ↦ (N k / (m k : ℝ)) * ∫ ω in {ω | ε / c₁ k < |Z₁ ω|}, Z₁ ω ^ 2 ∂P₁ +
          (N k / (n k : ℝ)) * ∫ ω in {ω | ε / c₀ k < |Z₀ ω|}, Z₀ ω ^ 2 ∂P₀ := by
      funext k
      have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hm k))
      have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k))
      have hmc₁ : (m k : ℝ) * c₁ k ^ 2 = N k / (m k : ℝ) := by
        dsimp only [c₁]; rw [div_pow, Real.sq_sqrt (hN k).le]; field_simp [hm_ne]
      have hnc₀ : (n k : ℝ) * c₀ k ^ 2 = N k / (n k : ℝ) := by
        dsimp only [c₀]; rw [div_pow, Real.sq_sqrt (hN k).le]; field_simp [hn_ne]
      rw [Finset.sum_range_add]
      congr 1
      · rw [Finset.sum_congr rfl fun j hj ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← mul_assoc, hmc₁]
        simpa [abs_of_pos (hc₁_pos k)] using setIntegral_sq_eq_of_identDistrib (hc₁_pos k).ne'
          (twoSampleArray_identDistrib_left N μ₁ μ₀ hident₁ (Finset.mem_range.mp hj))
      · rw [Finset.sum_congr rfl fun j hj ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← mul_assoc, hnc₀]
        have hid := twoSampleArray_identDistrib_right N μ₁ μ₀ hident₀ (Nat.le_add_right _ _)
          (Nat.add_lt_add_left (Finset.mem_range.mp hj) _)
        simpa [abs_neg, abs_of_pos (hc₀_pos k), neg_sq] using
          setIntegral_sq_eq_of_identDistrib (neg_ne_zero.mpr (hc₀_pos k).ne') hid
    rw [hsum_eq]
    have hdiv (c : ℕ → ℝ) (hc_pos : ∀ k, 0 < c k) (hc_lim : Tendsto c atTop (𝓝 0)) :
        Tendsto (fun k ↦ ε / c k) atTop atTop := by
      simpa only [Function.comp_def, div_eq_mul_inv] using tendsto_const_nhds.pos_mul_atTop hε
        (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hc_lim, .of_forall hc_pos⟩))
    simpa using ((tendsto_inv_div_atTop hp₁ hm_lim).mul ((tendsto_tail_integral_sq hZ₁_mem).comp
      (hdiv c₁ hc₁_pos (tendsto_sqrt_div_atTop_zero hN_top hp₁ hm_lim)))).add
      ((tendsto_inv_div_atTop hp₀ hn_lim).mul ((tendsto_tail_integral_sq hZ₀_mem).comp
      (hdiv c₀ hc₀_pos (tendsto_sqrt_div_atTop_zero hN_top hp₀ hn_lim))))

/-- **Two-sample difference-in-means central limit theorem**:
for row-wise independent observations `Y k i` with `IdentDistrib` to `Y₁₀` (mean `μ₁`, variance
`σ₁²`) on `i < m k` and to `Y₀₀` (mean `μ₀`, variance `σ₀²`) on `m k ≤ i`, under
`N k → ∞`, `m k / N k → p₁ > 0`, and `n k / N k → p₀ > 0`, the centered scaled statistic
`√(N k) * (twoSampleDiffInMeans (m k) (n k) 1 (fun i ↦ Y k i ω) - (μ₁ - μ₀))` converges in
distribution to `gaussianReal 0 ⟨σ₁² / p₁ + σ₀² / p₀, ...⟩`. -/
theorem tendstoInDistribution_twoSampleDiffInMeans
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω₁ Ω₀ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₀]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {m n : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (hn : ∀ k, 1 ≤ n k)
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop)
    {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    (hm_lim : Tendsto (fun k ↦ (m k : ℝ) / N k) atTop (𝓝 p₁))
    (hn_lim : Tendsto (fun k ↦ (n k : ℝ) / N k) atTop (𝓝 p₀))
    {Y : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    {Y₁₀ : Ω₁ → ℝ} {Y₀₀ : Ω₀ → ℝ}
    (hY₁₀ : MemLp Y₁₀ 2 P₁) (hY₀₀ : MemLp Y₀₀ 2 P₀)
    {μ₁ μ₀ σ₁ σ₀ : ℝ}
    (hμ₁ : ∫ ω, Y₁₀ ω ∂P₁ = μ₁) (hμ₀ : ∫ ω, Y₀₀ ω ∂P₀ = μ₀)
    (hσ₁ : Var[Y₁₀; P₁] = σ₁ ^ 2) (hσ₀ : Var[Y₀₀; P₀] = σ₀ ^ 2)
    (hindep : ∀ k, iIndepFun (Y k) (P k))
    (hident₁ : ∀ k, ∀ i : Fin (m k + n k), i.val < m k →
      IdentDistrib (Y k i) Y₁₀ (P k) P₁)
    (hident₀ : ∀ k, ∀ i : Fin (m k + n k), m k ≤ i.val →
      IdentDistrib (Y k i) Y₀₀ (P k) P₀) :
    TendstoInDistribution
      (fun k ω ↦ √(N k) * (twoSampleDiffInMeans (m k) (n k) 1 (fun i ↦ Y k i ω) - (μ₁ - μ₀)))
      atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (Real.toNNReal (σ₁ ^ 2 / p₁ + σ₀ ^ 2 / p₀))) := by
  let X := twoSampleArray m n N Y μ₁ μ₀
  let v : ℝ≥0 := Real.toNNReal (σ₁ ^ 2 / p₁ + σ₀ ^ 2 / p₀)
  -- Step 1: Verify the Lindeberg condition for the centered scaled triangular array `X`.
  have hLind : IsLindebergArray X (fun k ↦ m k + n k) P :=
    isLindebergArray_twoSampleArray hm hn hN hN_top hp₁ hp₀ hm_lim hn_lim hY₁₀ hY₀₀
      hident₁ hident₀
  -- Step 2: Establish row-wise independence and zero means.
  have hX_ind (k : ℕ) : iIndepFun ((Finset.range (m k + n k)).restrict (X k)) (P k) := by
    let emb : Finset.range (m k + n k) → Fin (m k + n k) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    let φ : Finset.range (m k + n k) → ℝ → ℝ := fun j y ↦
      if j.1 < m k then (√(N k) / (m k : ℝ)) * (y - μ₁) else -(√(N k) / (n k : ℝ)) * (y - μ₀)
    rw [show (Finset.range (m k + n k)).restrict (X k) = fun j ω ↦ φ j (Y k (emb j) ω) from
      funext₂ fun j ω ↦ by
        dsimp only [Finset.restrict, X, twoSampleArray, φ, emb]
        rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp j.2))]]
    exact ((hindep k).precomp fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)).comp φ
      fun _ ↦ by fun_prop
  have hX_mean (k j : ℕ) (hj : j < m k + n k) : ∫ ω, X k j ω ∂P k = 0 := by
    by_cases hjm : j < m k
    · rw [(twoSampleArray_identDistrib_left N μ₁ μ₀ hident₁ hjm).integral_eq, integral_const_mul,
        integral_sub (hY₁₀.integrable one_le_two) (integrable_const μ₁), hμ₁, integral_const,
        probReal_univ, one_smul, sub_self, mul_zero]
    · rw [(twoSampleArray_identDistrib_right N μ₁ μ₀ hident₀ (not_lt.mp hjm) hj).integral_eq,
        integral_const_mul, integral_sub (hY₀₀.integrable one_le_two) (integrable_const μ₀),
        hμ₀, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  -- Step 3: Compute the limit of the row variance sums.
  have hZ₁_sq : ∫ ω, (Y₁₀ ω - μ₁) ^ 2 ∂P₁ = σ₁ ^ 2 := by
    rw [← hσ₁, variance_eq_integral hY₁₀.aemeasurable, hμ₁]
  have hZ₀_sq : ∫ ω, (Y₀₀ ω - μ₀) ^ 2 ∂P₀ = σ₀ ^ 2 := by
    rw [← hσ₀, variance_eq_integral hY₀₀.aemeasurable, hμ₀]
  have hX_var : Tendsto (fun k ↦ ∑ j ∈ Finset.range (m k + n k), ∫ ω, X k j ω ^ 2 ∂P k)
      atTop (𝓝 (v : ℝ)) := by
    have hvar_eq : (fun k ↦ ∑ j ∈ Finset.range (m k + n k), ∫ ω, X k j ω ^ 2 ∂P k) =
        fun k ↦ (N k / (m k : ℝ)) * σ₁ ^ 2 + (N k / (n k : ℝ)) * σ₀ ^ 2 := by
      funext k
      have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hm k))
      have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k))
      rw [Finset.sum_range_add]
      congr 1
      · rw [Finset.sum_congr rfl fun j hj ↦ by
            rw [integral_sq_eq_of_identDistrib
              (twoSampleArray_identDistrib_left N μ₁ μ₀ hident₁ (Finset.mem_range.mp hj)),
              hZ₁_sq],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, Real.sq_sqrt (hN k).le]
        field_simp [hm_ne]
      · rw [Finset.sum_congr rfl fun j hj ↦ by
            rw [integral_sq_eq_of_identDistrib (twoSampleArray_identDistrib_right N μ₁ μ₀ hident₀
              (Nat.le_add_right _ _) (Nat.add_lt_add_left (Finset.mem_range.mp hj) _)), hZ₀_sq],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, neg_sq, div_pow,
          Real.sq_sqrt (hN k).le]
        field_simp [hn_ne]
    rw [hvar_eq, show (v : ℝ) = p₁⁻¹ * σ₁ ^ 2 + p₀⁻¹ * σ₀ ^ 2 by
      dsimp only [v]
      rw [Real.coe_toNNReal _ (add_nonneg (div_nonneg (sq_nonneg σ₁) hp₁.le)
        (div_nonneg (sq_nonneg σ₀) hp₀.le))]
      simp only [div_eq_inv_mul]]
    exact ((tendsto_inv_div_atTop hp₁ hm_lim).mul_const (σ₁ ^ 2)).add
      ((tendsto_inv_div_atTop hp₀ hn_lim).mul_const (σ₀ ^ 2))
  -- Step 4: Identify the scaled statistic with the row sum and apply Lindeberg–Feller.
  rw [show (fun k ω ↦ √(N k) *
        (twoSampleDiffInMeans (m k) (n k) 1 (fun i ↦ Y k i ω) - (μ₁ - μ₀))) =
      fun k ω ↦ ∑ j ∈ Finset.range (m k + n k), X k j ω from
    funext₂ fun k ω ↦ (sum_range_twoSampleArray_eq hm hn k ω).symm]
  exact hLind.tendstoInDistribution_sum hX_ind hX_mean hX_var (HasLaw.id (μ := gaussianReal 0 v))

end TwoSampleCLT

/-! ### 2. Normal-Location Quantile and Log-Likelihood Ratio Identity -/

section NormalLocationLR

/-- At `b = √V * stdNormalQuantile p` (`V > 0`, `p ∈ (0, 1)`), the centered Gaussian CDF of
variance `V` evaluates to `p`. -/
theorem cdf_gaussianReal_zero_sqrt_mul_stdNormalQuantile {V : ℝ} (hV : 0 < V)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 (Real.toNNReal V)) (√V * stdNormalQuantile p) = p := by
  have hv : Real.toNNReal V ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv, Real.coe_toNNReal V hV.le,
    sub_zero, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hV).ne']
  exact cdf_gaussianReal_stdNormalQuantile hp.1 hp.2

/-- Exact log-likelihood ratio between `N(h, V)` and `N(0, V)` at any real point `x` (`V > 0`).
-/
theorem log_gaussianPDFReal_div_gaussianPDFReal {V : ℝ} (hV : 0 < V) (h x : ℝ) :
    Real.log (gaussianPDFReal h (Real.toNNReal V) x / gaussianPDFReal 0 (Real.toNNReal V) x) =
      h * x / V - h ^ 2 / (2 * V) := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def, Real.coe_toNNReal V hV.le]
  have hc : (√(2 * Real.pi * V))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only
  rw [sub_zero, mul_div_mul_left _ _ hc, ← Real.exp_sub, Real.log_exp]
  field_simp [hV.ne']; ring

/-- Normal-location log-likelihood ratio evaluated at the scaled standard normal quantile
`b = √V * stdNormalQuantile p`. -/
theorem log_gaussianPDFReal_div_gaussianPDFReal_stdNormalQuantile {V : ℝ} (hV : 0 < V)
    (h p : ℝ) :
    Real.log (gaussianPDFReal h (Real.toNNReal V) (√V * stdNormalQuantile p) /
        gaussianPDFReal 0 (Real.toNNReal V) (√V * stdNormalQuantile p)) =
      h * V ^ (-(1 / 2 : ℝ)) * stdNormalQuantile p - h ^ 2 / (2 * V) := by
  rw [log_gaussianPDFReal_div_gaussianPDFReal hV h (√V * stdNormalQuantile p)]
  have hsqrt_rpow : √V / V = V ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => arg 1; rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 2; rw [← Real.rpow_one V]
    rw [← Real.rpow_sub hV]; congr 1; norm_num
  rw [show h * (√V * stdNormalQuantile p) / V = h * (√V / V) * stdNormalQuantile p by ring,
    hsqrt_rpow]

/-- Combined normal-location quantile calibration and log-likelihood ratio identity for `V > 0` and
`p ∈ Set.Ioo 0 1`. -/
theorem normalLocation_cdf_and_log_lr_stdNormalQuantile {V : ℝ} (hV : 0 < V) (h : ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 (Real.toNNReal V)) (√V * stdNormalQuantile p) = p ∧
      Real.log (gaussianPDFReal h (Real.toNNReal V) (√V * stdNormalQuantile p) /
          gaussianPDFReal 0 (Real.toNNReal V) (√V * stdNormalQuantile p)) =
        h * V ^ (-(1 / 2 : ℝ)) * stdNormalQuantile p - h ^ 2 / (2 * V) :=
  ⟨cdf_gaussianReal_zero_sqrt_mul_stdNormalQuantile hV hp,
    log_gaussianPDFReal_div_gaussianPDFReal_stdNormalQuantile hV h p⟩

end NormalLocationLR

end PaperLib.ProbabilityTheory
