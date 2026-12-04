/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.CentralLimitTheorem.FractionalHeatSmoothing.Stage1Reduction
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Haeusler's Martingale Berry–Esséen Bound under `(2 + 2 * δ)`-Moments

This module proves Haeusler's (1988) quantitative martingale Berry–Esséen theorem
`ProbabilityTheory.haeusler_martingale_berry_esseen` under standard Lean axioms across all
fractional moment exponents `0 < δ`, achieving the optimal exponent `1 / (3 + 2 * δ)` in the sum of
the conditional Lyapunov sum and the `L^(1 + δ)` deviation of predictable quadratic variation from
`1`.

The proof combines:
1. Truncation and predictable recentering at the balanced scale `τ = Λ ^ (1 / (3 + 2 * δ))`,
   controlling the truncation remainder via Markov's inequality and Gaussian Slutsky perturbation;
2. Stopping at predictable quadratic variation `1` together with adaptive-step fractional
   Rademacher padding and logarithm-free dyadic Gaussian heat smoothing
   (`PaperLib.Probability.CentralLimitTheorem.FractionalHeatSmoothing.Stage1Reduction`).

It also provides `1`-indexed `Finset.Icc 1 N` interfaces, general positive variance `v ≠ 0` and
variance `1 / 2` corollaries, row-level `ProbabilityTheory.IsMartingaleDiffArray` bounds, and
base-case and hypothesis-sharpness witnesses (`N = 0` exact evaluation, adapted non-martingale
drift counterexample, and failure of any universal bound at `δ = -1 / 2`).

## Main results

* `ProbabilityTheory.memLp_of_integrable_abs_rpow_two_add`,
  `ProbabilityTheory.memLp_two_of_integrable_abs_rpow_two_add`,
  `ProbabilityTheory.integrable_sq_of_integrable_abs_rpow_two_add`,
  `ProbabilityTheory.integrable_abs_sum_condExp_sq_sub_rpow`: `L^(2 + 2 * δ)` and
  conditional-variance `L^(1 + δ)` integrability guarantees ensuring every integral in
  Haeusler's bound is genuinely finite.
* `ProbabilityTheory.kolmogorovSmirnovDist_map_const_mul_gaussianReal`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_sqrt_two_mul_gaussianReal_one`: Gaussian
  Kolmogorov–Smirnov scale invariance.
* `ProbabilityTheory.haeusler_martingale_berry_esseen`: Haeusler's (1988) martingale Berry–Esséen
  theorem on `Filtration ℕ mΩ` and `Finset.range N` for `0 < δ`.
* `ProbabilityTheory.haeusler_martingale_berry_esseen_Icc`,
  `ProbabilityTheory.haeusler_martingale_berry_esseen_Icc_nnreal`,
  `ProbabilityTheory.haeusler_martingale_berry_esseen_Icc_half`,
  `ProbabilityTheory.IsMartingaleDiffArray.kolmogorovSmirnovDist_sum_le_haeusler`:
  corollaries for `1`-indexed `Finset.Icc 1 N` filtrations, general positive variance `v ≠ 0`,
  variance `1 / 2`, and `IsMartingaleDiffArray` rows.
* `ProbabilityTheory.kolmogorovSmirnovDist_map_zero_gaussianReal_one`,
  `ProbabilityTheory.kolmogorovSmirnovDist_haeusler_zero_horizon_le`,
  `ProbabilityTheory.not_exists_haeusler_bound_without_condExp_zero`,
  `ProbabilityTheory.not_exists_haeusler_bound_neg_half`: base-case and hypothesis-sharpness
  witnesses.

## References

* E. Haeusler, *On the rate of convergence in the central limit theorem for martingales with
  discrete and continuous time*, *Annals of Probability* **16** (1988), no. 1, 275–299,
  Theorem 1.

## Tags

martingale central limit theorem, Berry-Esseen bound, fractional moments, predictable quadratic
variation, Kolmogorov-Smirnov distance
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Integrability and Gaussian Scale-Invariance Infrastructure (under standard Lean axioms) -/

section IntegrabilityAndScaling

/-- On a measure space, a.e.-strong measurability and integrability of `|f ω| ^ (2 + 2 * δ)`
with `0 ≤ δ` imply `MemLp f (ENNReal.ofReal (2 + 2 * δ)) μ`. -/
theorem memLp_of_integrable_abs_rpow_two_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ (2 + 2 * δ)) μ) :
    MemLp f (ENNReal.ofReal (2 + 2 * δ)) μ := by
  have hp_pos : 0 < 2 + 2 * δ := by linarith
  have hq0 : ENNReal.ofReal (2 + 2 * δ) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have h1 : MemLp (fun x ↦ ‖f x‖ ^ (2 + 2 * δ))
      (ENNReal.ofReal (2 + 2 * δ) / ENNReal.ofReal (2 + 2 * δ)) μ := by
    rw [ENNReal.div_self hq0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
    exact hf_int.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])
  rw [← memLp_norm_rpow_iff hf_meas hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  exact h1

/-- On a finite measure space, a.e.-strong measurability and integrability of `|f ω| ^ (2 + 2 * δ)`
with `0 ≤ δ` imply square-integrability `MemLp f 2 μ`. -/
theorem memLp_two_of_integrable_abs_rpow_two_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ (2 + 2 * δ)) μ) :
    MemLp f 2 μ := by
  have hmem := memLp_of_integrable_abs_rpow_two_add hδ hf_meas hf_int
  refine hmem.mono_exponent ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- On a finite measure space, a.e.-strong measurability and integrability of `|f ω| ^ (2 + 2 * δ)`
with `0 ≤ δ` imply Bochner integrability of `fun ω ↦ (f ω) ^ 2`. -/
theorem integrable_sq_of_integrable_abs_rpow_two_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ (2 + 2 * δ)) μ) :
    Integrable (fun ω ↦ (f ω) ^ 2) μ :=
  (memLp_two_of_integrable_abs_rpow_two_add hδ hf_meas hf_int).integrable_sq

/-- On a finite measure space, if `|X n ω| ^ (2 + 2 * δ)` is integrable for every `n ∈ s` (`0 ≤ δ`),
then the predictable quadratic-variation deviation `|∑ n ∈ s, μ[(X n)^2 | m n] ω - v| ^ (1 + δ)` is
Bochner integrable for every sub-σ-algebra family `m : ι → MeasurableSpace Ω` and target variance
`v : ℝ`. This guarantees that the second term in Haeusler's bound never silently degenerates via
totalized Bochner integration. -/
theorem integrable_abs_sum_condExp_sq_sub_rpow {Ω ι : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {m : ι → MeasurableSpace Ω}
    {X : ι → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (v : ℝ)
    (hX_meas : ∀ n ∈ s, AEStronglyMeasurable (X n) μ)
    (hX_int : ∀ n ∈ s, Integrable (fun ω ↦ |X n ω| ^ (2 + 2 * δ)) μ) :
    Integrable (fun ω ↦ |(∑ n ∈ s, μ[fun ω' ↦ (X n ω') ^ 2 | m n] ω) - v| ^ (1 + δ)) μ := by
  let q : ℝ≥0∞ := ENNReal.ofReal (1 + δ)
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h1δ_ge : 1 ≤ 1 + δ := by linarith
  have hq_ge : 1 ≤ q := by
    dsimp [q]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1δ_ge
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq_ge).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcond_lp : ∀ n ∈ s, MemLp (μ[fun ω' ↦ (X n ω') ^ 2 | m n]) q μ := by
    intro n hn
    have hsq_meas : AEStronglyMeasurable (fun ω' ↦ (X n ω') ^ 2) μ := (hX_meas n hn).pow 2
    have hsq_lp : MemLp (fun ω' ↦ (X n ω') ^ 2) q μ := by
      have h1 : MemLp (fun x ↦ ‖(X n x) ^ 2‖ ^ (1 + δ)) (q / q) μ := by
        rw [ENNReal.div_self hq0 hq_top, memLp_one_iff_integrable]
        refine (hX_int n hn).congr (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast |X n ω| 2,
          ← Real.rpow_mul (abs_nonneg _)]
        ring_nf
      rw [← memLp_norm_rpow_iff hsq_meas hq0 hq_top, ENNReal.toReal_ofReal h1δ_pos.le]
      exact h1
    exact hsq_lp.condExp hq_ge
  have hsum_lp : MemLp (fun ω ↦ (∑ n ∈ s, μ[fun ω' ↦ (X n ω') ^ 2 | m n] ω) - v) q μ :=
    (memLp_finsetSum s hcond_lp).sub (memLp_const v)
  have hnorm_lp : MemLp (fun x ↦ ‖(∑ n ∈ s, μ[fun ω' ↦ (X n ω') ^ 2 | m n] x) - v‖ ^ (1 + δ))
      (q / q) μ := by
    rw [← ENNReal.toReal_ofReal h1δ_pos.le]
    exact (memLp_norm_rpow_iff hsum_lp.aestronglyMeasurable hq0 hq_top).mpr hsum_lp
  rw [ENNReal.div_self hq0 hq_top, memLp_one_iff_integrable] at hnorm_lp
  exact hnorm_lp.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])

private lemma cdf_map_const_mul_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    cdf (P.map (fun ω ↦ c * Y ω)) x = cdf (P.map Y) (x / c) := by
  rw [cdf_eq_real, cdf_eq_real,
    map_measureReal_apply_of_aemeasurable (hY.const_mul c) measurableSet_Iic,
    map_measureReal_apply_of_aemeasurable hY measurableSet_Iic]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_Iic, mul_comm c (Y ω), le_div_iff₀ hc]

private lemma cdf_gaussianReal_const_sq_mul_eq (v : ℝ≥0) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    cdf (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * v)) x =
      cdf (gaussianReal 0 v) (x / c) := by
  have hmap : gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * v) =
      (gaussianReal 0 v).map (fun t ↦ c * id t) := by
    simpa [mul_zero] using (gaussianReal_map_const_mul (μ := 0) (v := v) c).symm
  rw [hmap, cdf_map_const_mul_eq (gaussianReal 0 v) measurable_id.aemeasurable hc x,
    Measure.map_id]

/-- **Scale invariance of `kolmogorovSmirnovDist`** between a pushforward law `P.map Y` and a
centered Gaussian measure `gaussianReal 0 v` under multiplication by any `0 < c`. -/
theorem kolmogorovSmirnovDist_map_const_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (v : ℝ≥0)
    {c : ℝ} (hc : 0 < c) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ c * Y ω))
        (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * v)) =
      kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 v) := by
  rw [kolmogorovSmirnovDist_def, sSup_range, kolmogorovSmirnovDist_def, sSup_range]
  simp_rw [cdf_map_const_mul_eq P hY hc, cdf_gaussianReal_const_sq_mul_eq v hc]
  exact (Equiv.mulRight₀ c hc.ne').symm.iSup_congr fun _ ↦ rfl

/-- Special case of `kolmogorovSmirnovDist_map_const_mul_gaussianReal` at `c = √2` and `v = 1 / 2`:
rescaling `Y` by `√2` identifies the Kolmogorov–Smirnov distance to `gaussianReal 0 1` with the
Kolmogorov–Smirnov distance of `Y` to `gaussianReal 0 (1 / 2)`. -/
theorem kolmogorovSmirnovDist_map_sqrt_two_mul_gaussianReal_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ √2 * Y ω)) (gaussianReal 0 1) =
      kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 (1 / 2)) := by
  have h1 : NNReal.mk ((√2) ^ 2) (sq_nonneg (√2)) * (1 / 2 : ℝ≥0) = 1 := by
    ext; push_cast; rw [Real.sq_sqrt zero_le_two]; ring
  have h :=
    kolmogorovSmirnovDist_map_const_mul_gaussianReal P hY (1 / 2) (Real.sqrt_pos.mpr zero_lt_two)
  rwa [h1] at h

end IntegrabilityAndScaling

/-! ### Haeusler's Martingale Berry–Esséen Theorem and Variance-Rescaled Corollaries -/

section HaeuslerMartingaleBerryEsseen

/-- **Haeusler's Martingale Berry–Esséen Theorem** (Haeusler 1988, *Ann. Probab.* **16**(1),
275–299, Theorem 1, `L_n = |x|^{2\delta}`): for every `0 < δ`, there exists a universal constant
`0 < C` depending only on `δ` such that for every probability space `(Ω, P)`, filtration
`ℱ : Filtration ℕ mΩ`, horizon `N : ℕ`, and martingale difference sequence `(X j)_{0 ≤ j < N}`
adapted to `(ℱ (j + 1))` with integrable `(2 + 2 * δ)`-moments and `P[X j | ℱ j] =ᵐ[P] 0`,
`kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, X j ω)) (gaussianReal 0 1) ≤
  C * ((∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) +
    ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P) ^
    (1 / (3 + 2 * δ))`. -/
theorem haeusler_martingale_berry_esseen.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : ℕ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ),
        (∀ j < N, StronglyMeasurable[ℱ (j + 1)] (X j)) →
        (∀ j < N, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) P) →
        (∀ j < N, P[X j | ℱ j] =ᵐ[P] 0) →
        kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, X j ω)) (gaussianReal 0 1) ≤
          C * ((∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) +
            ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^
              (1 + δ) ∂P) ^ (1 / (3 + 2 * δ)) := by
  refine ⟨haeuslerUniversalConst δ, haeuslerUniversalConst_pos δ, ?_⟩
  intro Ω mΩ P _ N ℱ X hsm hint hmart
  exact kolmogorovSmirnovDist_haeusler_martingale_le hδ P N ℱ X hsm hint hmart

private lemma sum_Icc_eq_range {α : Type*} [AddCommMonoid α] (N : ℕ) (g : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 N, g n = ∑ j ∈ Finset.range N, g (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- **1-indexed `Finset.Icc 1 N` corollary of Haeusler's martingale Berry–Esséen theorem** for
unbundled monotone sub-σ-algebra families `ℱ : ℕ → MeasurableSpace Ω` (`∀ n, ℱ n ≤ m₀`,
`Monotone ℱ`) and variance `1`. -/
theorem haeusler_martingale_berry_esseen_Icc.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : ℕ) (ℱ : ℕ → MeasurableSpace Ω),
        (∀ n, ℱ n ≤ m₀) → Monotone ℱ → ∀ (X : ℕ → Ω → ℝ),
        (∀ n ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ n] (X n)) →
        (∀ n ∈ Finset.Icc 1 N, Integrable (fun ω ↦ |X n ω| ^ (2 + 2 * δ)) P) →
        (∀ n ∈ Finset.Icc 1 N, P[X n | ℱ (n - 1)] =ᵐ[P] 0) →
        kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, X n ω)) (gaussianReal 0 1) ≤
          C * ((∑ n ∈ Finset.Icc 1 N, ∫ ω, |X n ω| ^ (2 + 2 * δ) ∂P) +
            ∫ ω, |(∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) - 1| ^
              (1 + δ) ∂P) ^ (1 / (3 + 2 * δ)) := by
  obtain ⟨C, hC_pos, hH⟩ := haeusler_martingale_berry_esseen.{u} hδ
  refine ⟨C, hC_pos, ?_⟩
  intro Ω m₀ P hP N ℱ hℱ_le hℱ_mono X hX_meas hX_int hX_mart
  let 𝒢 : Filtration ℕ m₀ := ⟨ℱ, hℱ_mono, hℱ_le⟩
  let Y : ℕ → Ω → ℝ := fun j ↦ X (j + 1)
  have hmem_iff (j : ℕ) : j < N ↔ j + 1 ∈ Finset.Icc 1 N := by simp [Finset.mem_Icc]
  have hbound := hH P N 𝒢 Y
    (fun j hj ↦ hX_meas (j + 1) ((hmem_iff j).mp hj))
    (fun j hj ↦ hX_int (j + 1) ((hmem_iff j).mp hj))
    (fun j hj ↦ by simpa [𝒢, Y] using hX_mart (j + 1) ((hmem_iff j).mp hj))
  have hsumX : (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, X n ω) =
      fun ω ↦ ∑ j ∈ Finset.range N, Y j ω := by
    ext ω; exact sum_Icc_eq_range N (fun n ↦ X n ω)
  have hsum_int : (∑ n ∈ Finset.Icc 1 N, ∫ ω, |X n ω| ^ (2 + 2 * δ) ∂P) =
      ∑ j ∈ Finset.range N, ∫ ω, |Y j ω| ^ (2 + 2 * δ) ∂P :=
    sum_Icc_eq_range N (fun n ↦ ∫ ω, |X n ω| ^ (2 + 2 * δ) ∂P)
  have hsum_cond (ω : Ω) :
      (∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) =
        ∑ j ∈ Finset.range N, P[fun ω' ↦ (Y j ω') ^ 2 | 𝒢 j] ω := by
    rw [sum_Icc_eq_range N (fun n ↦ P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω)]
    rfl
  simpa only [hsumX, hsum_int, hsum_cond] using hbound

/-- **Arbitrary positive variance `v : ℝ≥0` (`v ≠ 0`) corollary of Haeusler's martingale
Berry–Esséen theorem** on `Finset.Icc 1 N`: rescaling `X_n` by `(√v)⁻¹` transfers the variance-`1`
bound to `gaussianReal 0 v` with constant `C * (v : ℝ) ^ (-(1 + δ) / (3 + 2 * δ))`. -/
theorem haeusler_martingale_berry_esseen_Icc_nnreal.{u} {δ : ℝ} (hδ : 0 < δ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : ℕ) (ℱ : ℕ → MeasurableSpace Ω),
        (∀ n, ℱ n ≤ m₀) → Monotone ℱ → ∀ (X : ℕ → Ω → ℝ),
        (∀ n ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ n] (X n)) →
        (∀ n ∈ Finset.Icc 1 N, Integrable (fun ω ↦ |X n ω| ^ (2 + 2 * δ)) P) →
        (∀ n ∈ Finset.Icc 1 N, P[X n | ℱ (n - 1)] =ᵐ[P] 0) →
        kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, X n ω)) (gaussianReal 0 v) ≤
          C * ((∑ n ∈ Finset.Icc 1 N, ∫ ω, |X n ω| ^ (2 + 2 * δ) ∂P) +
            ∫ ω, |(∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) - (v : ℝ)| ^
              (1 + δ) ∂P) ^ (1 / (3 + 2 * δ)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hc_pos : 0 < (√(v : ℝ))⁻¹ := inv_pos.mpr hsqrt_pos
  obtain ⟨C, hC_pos, hH⟩ := haeusler_martingale_berry_esseen_Icc.{u} hδ
  refine ⟨C * ((v : ℝ)⁻¹) ^ ((1 + δ) / (3 + 2 * δ)), by positivity, ?_⟩
  intro Ω m₀ P hP N ℱ hℱ_le hℱ_mono X hX_meas hX_int hX_mart
  let c : ℝ := (√(v : ℝ))⁻¹
  let Y : ℕ → Ω → ℝ := fun n ω ↦ c * X n ω
  -- Step 1: Verify measurability, fractional moment integrability, and centering for `Y = c * X`.
  have hY_meas : ∀ n ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ n] (Y n) :=
    fun n hn ↦ (hX_meas n hn).const_mul c
  have hY_int : ∀ n ∈ Finset.Icc 1 N, Integrable (fun ω ↦ |Y n ω| ^ (2 + 2 * δ)) P := by
    intro n hn
    have hfn : (fun ω ↦ |Y n ω| ^ (2 + 2 * δ)) =
        fun ω ↦ |c| ^ (2 + 2 * δ) * |X n ω| ^ (2 + 2 * δ) := by
      ext ω; dsimp [Y]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hfn]; exact (hX_int n hn).const_mul _
  have hY_mart : ∀ n ∈ Finset.Icc 1 N, P[Y n | ℱ (n - 1)] =ᵐ[P] 0 := by
    intro n hn
    filter_upwards [condExp_smul c (X n) (ℱ (n - 1)), hX_mart n hn] with ω h1 h2
    change P[c • X n | ℱ (n - 1)] ω = 0
    simp [h1, h2]
  -- Step 2: Transfer Kolmogorov–Smirnov distance from `gaussianReal 0 v` to `gaussianReal 0 1`.
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, X n ω) P :=
    Finset.aemeasurable_fun_sum _ fun n hn ↦
      ((hX_meas n hn).mono (hℱ_le n)).measurable.aemeasurable
  have hc2v : NNReal.mk (c ^ 2) (sq_nonneg c) * v = 1 := by
    ext; push_cast
    dsimp [c]; rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hdist : kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, X n ω))
      (gaussianReal 0 v) =
      kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, Y n ω)) (gaussianReal 0 1) := by
    have hsum_eq : (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, Y n ω) =
        fun ω ↦ c * ∑ n ∈ Finset.Icc 1 N, X n ω := by
      ext ω; dsimp [Y]; rw [Finset.mul_sum]
    rw [hsum_eq, ← hc2v, kolmogorovSmirnovDist_map_const_mul_gaussianReal P hsum_meas v hc_pos]
  rw [hdist]
  -- Step 3: Apply the unit-variance `Icc` bound to `Y` and factor out `(v⁻¹) ^ (1 + δ)`.
  have hbound := hH P N ℱ hℱ_le hℱ_mono Y hY_meas hY_int hY_mart
  have hc_pow : ∀ x : ℝ, 0 ≤ x → |c * x| ^ (2 + 2 * δ) =
      ((v : ℝ)⁻¹) ^ (1 + δ) * x ^ (2 + 2 * δ) := by
    intro x hx
    rw [abs_mul, abs_of_pos hc_pos, abs_of_nonneg hx, Real.mul_rpow hc_pos.le hx]
    congr 1
    rw [Real.inv_rpow hsqrt_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hv_pos.le,
      show (1 / 2 : ℝ) * (2 + 2 * δ) = 1 + δ by ring, Real.inv_rpow hv_pos.le]
  have hterm1 : (∑ n ∈ Finset.Icc 1 N, ∫ ω, |Y n ω| ^ (2 + 2 * δ) ∂P) =
      ((v : ℝ)⁻¹) ^ (1 + δ) * ∑ n ∈ Finset.Icc 1 N, ∫ ω, |X n ω| ^ (2 + 2 * δ) ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfn : (fun ω ↦ |Y n ω| ^ (2 + 2 * δ)) =
        fun ω ↦ ((v : ℝ)⁻¹) ^ (1 + δ) * |X n ω| ^ (2 + 2 * δ) := by
      ext ω; dsimp [Y]
      simpa [abs_abs] using hc_pow |X n ω| (abs_nonneg _)
    rw [hfn, integral_const_mul]
  have hae2 : (fun ω ↦ |(∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (Y n ω') ^ 2 | ℱ (n - 1)] ω) - 1| ^
      (1 + δ)) =ᵐ[P]
      fun ω ↦ ((v : ℝ)⁻¹) ^ (1 + δ) *
        |(∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) - (v : ℝ)| ^ (1 + δ) := by
    have hcond : ∀ n ∈ Finset.Icc 1 N,
        P[fun ω' ↦ (Y n ω') ^ 2 | ℱ (n - 1)] =ᵐ[P]
          (v : ℝ)⁻¹ • P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] := by
      intro n _
      have hsq : (fun ω' ↦ (Y n ω') ^ 2) = (v : ℝ)⁻¹ • fun ω' ↦ (X n ω') ^ 2 := by
        ext ω'; dsimp [Y, c]
        rw [mul_pow, inv_pow, Real.sq_sqrt hv_pos.le]
      rw [hsq]; exact condExp_smul (v : ℝ)⁻¹ (fun ω' ↦ (X n ω') ^ 2) (ℱ (n - 1))
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hcond] with ω hω
    have hsum : (∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (Y n ω') ^ 2 | ℱ (n - 1)] ω) =
        (v : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦ hω n hn
    have hsub : (v : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) - 1 =
        (v : ℝ)⁻¹ * ((∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) -
          (v : ℝ)) := by
      field_simp [hv_pos.ne']
    rw [hsum, hsub, abs_mul, abs_of_pos (inv_pos.mpr hv_pos),
      Real.mul_rpow (inv_nonneg.mpr hv_pos.le) (abs_nonneg _)]
  have hterm2 :
      (∫ ω, |(∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (Y n ω') ^ 2 | ℱ (n - 1)] ω) - 1| ^ (1 + δ) ∂P) =
        ((v : ℝ)⁻¹) ^ (1 + δ) *
          ∫ ω, |(∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) - (v : ℝ)| ^
            (1 + δ) ∂P := by
    rw [integral_congr_ae hae2, integral_const_mul]
  have hnonneg : 0 ≤ (∑ n ∈ Finset.Icc 1 N, ∫ ω, |X n ω| ^ (2 + 2 * δ) ∂P) +
      ∫ ω, |(∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) - (v : ℝ)| ^
        (1 + δ) ∂P :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      (integral_nonneg fun _ ↦ by positivity)
  refine hbound.trans_eq ?_
  rw [hterm1, hterm2, ← mul_add, Real.mul_rpow (by positivity) hnonneg,
    ← Real.rpow_mul (inv_nonneg.mpr hv_pos.le), mul_one_div, ← mul_assoc]

/-- **Variance-`1 / 2` corollary of Haeusler's martingale Berry–Esséen theorem** on
`Finset.Icc 1 N`, directly tailored to complex-analytic and Fourier martingale reductions whose real
projections have asymptotic variance `1 / 2`. -/
theorem haeusler_martingale_berry_esseen_Icc_half.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : ℕ) (ℱ : ℕ → MeasurableSpace Ω),
        (∀ n, ℱ n ≤ m₀) → Monotone ℱ → ∀ (X : ℕ → Ω → ℝ),
        (∀ n ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ n] (X n)) →
        (∀ n ∈ Finset.Icc 1 N, Integrable (fun ω ↦ |X n ω| ^ (2 + 2 * δ)) P) →
        (∀ n ∈ Finset.Icc 1 N, P[X n | ℱ (n - 1)] =ᵐ[P] 0) →
        kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, X n ω))
          (gaussianReal 0 (1 / 2)) ≤
          C * ((∑ n ∈ Finset.Icc 1 N, ∫ ω, |X n ω| ^ (2 + 2 * δ) ∂P) +
            ∫ ω, |(∑ n ∈ Finset.Icc 1 N, P[fun ω' ↦ (X n ω') ^ 2 | ℱ (n - 1)] ω) - 1 / 2| ^
              (1 + δ) ∂P) ^ (1 / (3 + 2 * δ)) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  simpa using haeusler_martingale_berry_esseen_Icc_nnreal.{u} hδ hv

/-- **Row-level Haeusler Martingale Berry–Esséen Corollary** for
`ProbabilityTheory.IsMartingaleDiffArray` expressed in terms of
`ProbabilityTheory.rowPredictableQuadVar`. -/
theorem IsMartingaleDiffArray.kolmogorovSmirnovDist_sum_le_haeusler.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : ℕ → Type u} {mΩ : ∀ n, MeasurableSpace (Ω n)}
        {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
        {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)],
        IsMartingaleDiffArray ξ ℱ k P → ∀ (n : ℕ),
        (∀ j < k n, Integrable (fun ω ↦ |ξ n j ω| ^ (2 + 2 * δ)) (P n)) →
        kolmogorovSmirnovDist ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω))
          (gaussianReal 0 1) ≤
          C * ((∑ j ∈ Finset.range (k n), ∫ ω, |ξ n j ω| ^ (2 + 2 * δ) ∂P n) +
            ∫ ω, |rowPredictableQuadVar ξ ℱ k P n ω - 1| ^ (1 + δ) ∂P n) ^ (1 / (3 + 2 * δ)) := by
  obtain ⟨C, hC_pos, hH⟩ := haeusler_martingale_berry_esseen.{u} hδ
  refine ⟨C, hC_pos, ?_⟩
  intro Ω mΩ ξ ℱ k P _ hM n hInt
  simpa only [rowPredictableQuadVar_def] using hH (P n) (k n) (ℱ n) (ξ n)
    (fun j hj ↦ hM.stronglyMeasurable n hj) hInt (fun j hj ↦ hM.condExp_ae_eq_zero n hj)

end HaeuslerMartingaleBerryEsseen

/-! ### Base Cases and Hypothesis-Sharpness Witnesses (under standard Lean axioms) -/

section BaseAndSharpnessWitnesses

/-- **Exact Kolmogorov–Smirnov distance between the zero pushforward and `gaussianReal 0 1`**:
for any probability measure `P`,
`kolmogorovSmirnovDist (P.map (fun _ ↦ 0)) (gaussianReal 0 1) = 1 / 2`. -/
theorem kolmogorovSmirnovDist_map_zero_gaussianReal_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    kolmogorovSmirnovDist (P.map (fun _ : Ω ↦ (0 : ℝ))) (gaussianReal 0 1) = 1 / 2 := by
  let μ : Measure ℝ := P.map (fun _ : Ω ↦ (0 : ℝ))
  have hcdf_zero_at_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]
    intro x
    have hμ : cdf μ x = if 0 ≤ x then 1 else 0 := by
      rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable aemeasurable_const measurableSet_Iic]
      by_cases hx : 0 ≤ x
      · have hpre : ((fun _ : Ω ↦ (0 : ℝ)) ⁻¹' Set.Iic x) = Set.univ := by ext ω; simp [hx]
        simp [hx, hpre, probReal_univ]
      · have hpre : ((fun _ : Ω ↦ (0 : ℝ)) ⁻¹' Set.Iic x) = ∅ := by ext ω; simp [hx]
        simp [hx, hpre]
    rw [hμ]
    split_ifs with hx
    · have hge : 1 / 2 ≤ cdf (gaussianReal 0 1) x :=
        hcdf_zero_at_zero ▸ (cdf (gaussianReal 0 1)).mono hx
      have hle : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ x
      rw [abs_sub_le_iff]; constructor <;> linarith
    · push Not at hx
      have hle : cdf (gaussianReal 0 1) x ≤ 1 / 2 :=
        hcdf_zero_at_zero ▸ (cdf (gaussianReal 0 1)).mono hx.le
      have hge : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ x
      rw [abs_sub_le_iff]; constructor <;> linarith
  · have hμ0 : cdf μ 0 = 1 := by
      rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable aemeasurable_const measurableSet_Iic]
      have hpre : ((fun _ : Ω ↦ (0 : ℝ)) ⁻¹' Set.Iic (0 : ℝ)) = Set.univ := by ext ω; simp
      simp [hpre, probReal_univ]
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist μ (gaussianReal 0 1) 0
    rw [hμ0, hcdf_zero_at_zero] at hle
    norm_num at hle
    exact hle

/-- **`N = 0` Base Case of Haeusler's Martingale Berry–Esséen Bound (under standard Lean axioms)**:
at horizon `N = 0`, for every `δ : ℝ`, Haeusler's inequality holds unconditionally under standard
Lean axioms with explicit constant `C = 1` (since the left-hand side equals `1 / 2` while the
right-hand side equals `1`). -/
theorem kolmogorovSmirnovDist_haeusler_zero_horizon_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (δ : ℝ) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range 0, X j ω)) (gaussianReal 0 1) ≤
      1 * ((∑ j ∈ Finset.range 0, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) +
        ∫ ω, |(∑ j ∈ Finset.range 0, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^
          (1 + δ) ∂P) ^ (1 / (3 + 2 * δ)) := by
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, zero_sub, abs_neg, abs_one,
    Real.one_rpow, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [kolmogorovSmirnovDist_map_zero_gaussianReal_one P]
  norm_num

/-- **Hypothesis-Sharpness Counterexample 1 (Necessity of `P[X j | ℱ j] =ᵐ[P] 0`)**:
for every `0 < δ` and every candidate constant `C : ℝ`, dropping the martingale-difference
centering hypothesis `P[X j | ℱ j] =ᵐ[P] 0` falsifies Haeusler's bound even for bounded
deterministic adapted increments: taking `X j ≡ (N : ℝ) ^ (-1 / 2 : ℝ)` gives exact unit quadratic
variation `∑ j, P[(X j)^2 | ℱ j] = 1` and vanishing Lyapunov sum `N ^ (-δ) → 0`, whereas
`∑ j < N, X j = √N` pushes mass to `+∞` so `D_KS(δ_{√N}, N(0, 1)) ≥ 1 / 2`. -/
theorem not_exists_haeusler_bound_without_condExp_zero {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
        (X : ℕ → ℝ → ℝ),
        (∀ j < N, StronglyMeasurable[ℱ (j + 1)] (X j)) →
        (∀ j < N, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) (Measure.dirac (0 : ℝ))) →
        kolmogorovSmirnovDist
          ((Measure.dirac (0 : ℝ)).map (fun ω ↦ ∑ j ∈ Finset.range N, X j ω))
          (gaussianReal 0 1) ≤
          C * ((∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂Measure.dirac (0 : ℝ)) +
            ∫ ω, |(∑ j ∈ Finset.range N,
              (Measure.dirac (0 : ℝ))[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ)
              ∂Measure.dirac (0 : ℝ)) ^ (1 / (3 + 2 * δ)) := by
  rintro ⟨C, hC⟩
  have hexp_pos : 0 < δ / (3 + 2 * δ) := by positivity
  have htend : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) ^ (-(δ / (3 + 2 * δ))))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_rpow_neg_atTop hexp_pos |>.comp tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨N, hCN⟩ := ((tendsto_order.mp htend).2 (1 / 2) (by norm_num)).exists_forall_of_atTop
  set M : ℕ := max N 1
  have hM_ge1 : 1 ≤ M := le_max_right N 1
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM_ge1
  have hCM : C * (M : ℝ) ^ (-(δ / (3 + 2 * δ))) < 1 / 2 := hCN M (le_max_left N 1)
  let m₀ : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration ℕ m₀ := Filtration.const ℕ m₀ le_rfl
  let c : ℝ := 1 / √(M : ℝ)
  have hc_pos : 0 < c := div_pos one_pos (Real.sqrt_pos.mpr hM_pos)
  have hc_sq : c ^ 2 = (M : ℝ)⁻¹ := by
    dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt hM_pos.le, one_div]
  let X : ℕ → ℝ → ℝ := fun _ _ ↦ c
  let P : Measure ℝ := Measure.dirac 0
  have hsm : ∀ j < M, StronglyMeasurable[ℱ (j + 1)] (X j) := fun _ _ ↦ stronglyMeasurable_const
  have hint : ∀ j < M, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) P :=
    fun _ _ ↦ integrable_const (|c| ^ (2 + 2 * δ))
  have hbound := hC M ℱ X hsm hint
  have hlyap : (∑ j ∈ Finset.range M, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) = (M : ℝ) ^ (-δ) := by
    simp only [X, abs_of_pos hc_pos, integral_const, probReal_univ, smul_eq_mul, one_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hc_rpow : c ^ (2 + 2 * δ) = (M : ℝ) ^ (-(1 + δ)) := by
      dsimp [c]
      rw [one_div, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hM_pos.le, ← Real.rpow_neg hM_pos.le]
      congr 1; ring
    rw [hc_rpow, ← Real.rpow_one_add' hM_pos.le (by linarith)]
    congr 1; ring
  have hqv : ∫ ω, |(∑ j ∈ Finset.range M, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P =
      0 := by
    have hce : ∀ j, P[fun ω' : ℝ ↦ (X j ω') ^ 2 | ℱ j] = fun _ ↦ c ^ 2 := fun j ↦
      condExp_const (ℱ.le j) (c ^ 2)
    simp only [hce, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc_sq,
      mul_inv_cancel₀ hM_pos.ne', sub_self, abs_zero]
    rw [Real.zero_rpow (by positivity), integral_zero]
  have hrhs : ((∑ j ∈ Finset.range M, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) +
      ∫ ω, |(∑ j ∈ Finset.range M, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P) ^
      (1 / (3 + 2 * δ)) = (M : ℝ) ^ (-(δ / (3 + 2 * δ))) := by
    rw [hlyap, hqv, add_zero, ← Real.rpow_mul hM_pos.le]
    congr 1; ring
  have hlhs : 1 / 2 ≤
      kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range M, X j ω)) (gaussianReal 0 1) := by
    have hsum_pos : 0 < (M : ℝ) * c := mul_pos hM_pos hc_pos
    have hmap_cdf0 : cdf (P.map (fun ω ↦ ∑ j ∈ Finset.range M, X j ω)) 0 = 0 := by
      dsimp only [X]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable aemeasurable_const measurableSet_Iic]
      have hpre : ((fun _ : ℝ ↦ (M : ℝ) * c) ⁻¹' Set.Iic (0 : ℝ)) = ∅ := by
        ext ω; simp [not_le.mpr hsum_pos]
      rw [hpre, measureReal_empty]
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (P.map (fun ω ↦ ∑ j ∈ Finset.range M, X j ω)) (gaussianReal 0 1) 0
    rw [hmap_cdf0, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hle
    norm_num at hle
    exact hle
  rw [hrhs] at hbound
  linarith

private lemma integral_three_point_dirac {M p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {g : ℝ → ℝ} (hg : Measurable g) :
    let P : Measure ℝ :=
      ENNReal.ofReal p • Measure.dirac M + ENNReal.ofReal p • Measure.dirac (-M) +
        ENNReal.ofReal q • Measure.dirac 0
    Integrable g P ∧ ∫ x, g x ∂P = p * g M + p * g (-M) + q * g 0 := by
  intro P
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hg_sm : StronglyMeasurable g := hg.stronglyMeasurable
  have h1 : Integrable g (ENNReal.ofReal p • Measure.dirac M) :=
    (integrable_dirac' hg_sm eNorm_lt_top).smul_measure hp_top
  have h2 : Integrable g (ENNReal.ofReal p • Measure.dirac (-M)) :=
    (integrable_dirac' hg_sm eNorm_lt_top).smul_measure hp_top
  have h3 : Integrable g (ENNReal.ofReal q • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac' hg_sm eNorm_lt_top).smul_measure hq_top
  refine ⟨(h1.add_measure h2).add_measure h3, ?_⟩
  dsimp only [P]
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hg_sm, integral_dirac' _ _ hg_sm, integral_dirac' _ _ hg_sm,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq]

/-- **Hypothesis-Sharpness Counterexample 2 (Necessity of `0 < δ`)**:
at `δ = -1 / 2` (where `2 + 2 * δ = 1`, `1 + δ = 1 / 2`, and `3 + 2 * δ = 2`), no constant `C : ℝ`
can bound the Kolmogorov–Smirnov distance by Haeusler's formula even for genuine centered bounded
martingale differences: a single centered symmetric sparse jump `X_0` taking values `±M` each with
probability `1 / (2 * M ^ 2)` and `0` with probability `1 - 1 / M ^ 2` (`M ≥ 2`) has
deterministic unit conditional variance `E[X_0^2 | ⊥] = 1` and first moment `E[|X_0|] = 1 / M → 0`,
yet assigns mass `1 - 1 / M ^ 2 → 1` to `{0}` so `D_KS(P.map X_0, N(0, 1)) ≥ 1 / 2 - 1 / (2 * M^2)`.
Thus `0 < δ` is strictly required for Haeusler's universal martingale Berry–Esséen bound. -/
theorem not_exists_haeusler_bound_neg_half :
    let δ : ℝ := -(1 / 2 : ℝ)
    ¬ ∃ C : ℝ, ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : ℕ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ),
        (∀ j < N, StronglyMeasurable[ℱ (j + 1)] (X j)) →
        (∀ j < N, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) P) →
        (∀ j < N, P[X j | ℱ j] =ᵐ[P] 0) →
        kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range N, X j ω)) (gaussianReal 0 1) ≤
          C * ((∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) +
            ∫ ω, |(∑ j ∈ Finset.range N, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^
              (1 + δ) ∂P) ^ (1 / (3 + 2 * δ)) := by
  intro δ
  rintro ⟨C, hC⟩
  -- Step 1: Choose `M ≥ 2` large enough that `C * M ^ (-1/2) ≤ 1/4`.
  set M : ℝ := max 2 (16 * max C 1 ^ 2)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hC_lt : C * M ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 := by
    rcases le_or_gt C 0 with hC0 | hC_pos
    · have hnonpos : C * M ^ (-(1 / 2 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hM_pos.le _)
      linarith
    · have hC1 : C ≤ max C 1 := le_max_left C 1
      have hM_geC : 16 * C ^ 2 ≤ M := by
        have h1 : C ^ 2 ≤ max C 1 ^ 2 := pow_le_pow_left₀ hC_pos.le hC1 2
        exact (by nlinarith : 16 * C ^ 2 ≤ 16 * max C 1 ^ 2).trans (le_max_right _ _)
      have hsqrt_ge : 4 * C ≤ √M := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C)]
        exact Real.sqrt_le_sqrt (by ring_nf; linarith)
      have hrpow_eq : M ^ (-(1 / 2 : ℝ)) = (√M)⁻¹ := by
        rw [Real.rpow_neg hM_pos.le, Real.sqrt_eq_rpow, one_div]
      rw [hrpow_eq, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hM_pos)]
      linarith
  -- Step 2: Construct the symmetric 3-point probability measure `P` on `ℝ` and verify hypotheses.
  let p : ℝ := (2 * M ^ 2)⁻¹
  let q : ℝ := 1 - (M ^ 2)⁻¹
  have hp_nonneg : 0 ≤ p := by positivity
  have hq_nonneg : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith))
  have hpq_sum : p + p + q = 1 := by
    dsimp only [p, q]; field_simp [hM_pos.ne']; ring
  let P : Measure ℝ :=
    ENNReal.ofReal p • Measure.dirac M + ENNReal.ofReal p • Measure.dirac (-M) +
      ENNReal.ofReal q • Measure.dirac 0
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add hp_nonneg hp_nonneg,
      ← ENNReal.ofReal_add (add_nonneg hp_nonneg hp_nonneg) hq_nonneg, hpq_sum, ENNReal.ofReal_one]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) := rademacherStepFiltration
  let X : ℕ → ℝ → ℝ := fun _ x ↦ x
  have hsm : ∀ j < 1, StronglyMeasurable[ℱ (j + 1)] (X j) := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [rademacherStepFiltration_succ]; exact stronglyMeasurable_id
  have hexp1 : 2 + 2 * δ = 1 := by dsimp [δ]; ring
  have hexp2 : 1 + δ = 1 / 2 := by dsimp [δ]; ring
  have hexp3 : 1 / (3 + 2 * δ) = 1 / 2 := by dsimp [δ]; ring
  have hint : ∀ j < 1, Integrable (fun ω ↦ |X j ω| ^ (2 + 2 * δ)) P := fun _ _ ↦ by
    rw [hexp1]
    exact (integral_three_point_dirac hp_nonneg hq_nonneg (g := fun x : ℝ ↦ |x| ^ (1 : ℝ))
      (by fun_prop)).1
  have hmart : ∀ j < 1, P[X j | ℱ j] =ᵐ[P] 0 := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    dsimp only [ℱ, X]
    rw [rademacherStepFiltration_zero, condExp_bot]
    have hm0 : ∫ x, x ∂P = 0 := by
      rw [(integral_three_point_dirac hp_nonneg hq_nonneg (g := fun x : ℝ ↦ x) measurable_id).2]
      dsimp only [p, q]; ring
    simp [hm0]; rfl
  -- Step 3: Evaluate the upper bound at `N = 1`, obtaining `≤ 1 / 4`.
  have hbound := hC P 1 ℱ X hsm hint hmart
  have hlyap : (∑ j ∈ Finset.range 1, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) = M⁻¹ := by
    rw [Finset.sum_range_one, hexp1]
    simp only [X, Real.rpow_one]
    rw [(integral_three_point_dirac hp_nonneg hq_nonneg (g := fun x : ℝ ↦ |x|)
      continuous_abs.measurable).2]
    simp only [abs_of_pos hM_pos, abs_neg, abs_zero, mul_zero, add_zero, p]
    field_simp [hM_pos.ne']; ring
  have hqv : ∫ ω, |(∑ j ∈ Finset.range 1, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P =
      0 := by
    have hsq_int : ∫ x, x ^ 2 ∂P = 1 := by
      rw [(integral_three_point_dirac hp_nonneg hq_nonneg (g := fun x : ℝ ↦ x ^ 2)
        (measurable_id.pow_const 2)).2]
      dsimp only [p, q]; field_simp [hM_pos.ne']; ring
    have hce : P[fun ω' : ℝ ↦ (X 0 ω') ^ 2 | ℱ 0] = fun _ ↦ (1 : ℝ) := by
      dsimp only [ℱ, X]
      rw [rademacherStepFiltration_zero, condExp_bot]
      ext _; simp [hsq_int]
    simp only [Finset.sum_range_one, hce, sub_self, abs_zero, hexp2]
    rw [Real.zero_rpow (by positivity), integral_zero]
  have hrhs : C * ((∑ j ∈ Finset.range 1, ∫ ω, |X j ω| ^ (2 + 2 * δ) ∂P) +
      ∫ ω, |(∑ j ∈ Finset.range 1, P[fun ω' ↦ (X j ω') ^ 2 | ℱ j] ω) - 1| ^ (1 + δ) ∂P) ^
      (1 / (3 + 2 * δ)) ≤ 1 / 4 := by
    rw [hlyap, hqv, add_zero, hexp3, Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
    exact hC_lt
  -- Step 4: Lower-bound the Kolmogorov–Smirnov distance at `0` by `3 / 8` to reach a contradiction.
  have hlhs : 3 / 8 ≤
      kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range 1, X j ω)) (gaussianReal 0 1) := by
    have hsum_id : (fun ω : ℝ ↦ ∑ j ∈ Finset.range 1, X j ω) = id := by ext ω; simp [X]
    rw [hsum_id, Measure.map_id]
    have hcdf0 : cdf P 0 = 1 - p := by
      rw [cdf_eq_real, measureReal_def]
      have hM_not : M ∉ Set.Iic (0 : ℝ) := by simp [not_le.mpr hM_pos]
      have hnM_in : -M ∈ Set.Iic (0 : ℝ) := by simp [hM_pos.le]
      have h0_in : (0 : ℝ) ∈ Set.Iic (0 : ℝ) := by simp
      have hmeas : P (Set.Iic (0 : ℝ)) = ENNReal.ofReal (p + q) := by
        simp only [P, add_apply, smul_apply,
          Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem hM_not,
          Set.indicator_of_mem hnM_in, Set.indicator_of_mem h0_in, Pi.one_apply, smul_eq_mul,
          mul_zero, mul_one, zero_add, ← ENNReal.ofReal_add hp_nonneg hq_nonneg]
      rw [hmeas, ENNReal.toReal_ofReal (add_nonneg hp_nonneg hq_nonneg)]
      linarith
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist P (gaussianReal 0 1) 0
    rw [hcdf0, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hle
    have hp_le : p ≤ 1 / 8 := by
      dsimp only [p]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hdiff : 3 / 8 ≤ (1 - p) - 1 / 2 := by linarith
    exact hdiff.trans ((le_abs_self _).trans hle)
  linarith

end BaseAndSharpnessWitnesses

end ProbabilityTheory

end
