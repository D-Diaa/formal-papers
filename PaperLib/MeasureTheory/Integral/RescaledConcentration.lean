/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Rescaled Probability-Measure Concentration Sequence Extraction

This module establishes Markov-inequality sequence extraction for rescaled integrals on an arbitrary
real normed space `E` equipped with its Borel $\sigma$-algebra, under an arbitrary strictly positive
scaling sequence `r : ℕ → ℝ` (`0 < r k`). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

When a probability measure `ω` on `E` charges every punctured ball `{ζ : E | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε}`
around the origin and a sequence of functions `h k : E → ℝ` bounded above by `V : ℝ` satisfies
$\int_E h_k(r_k \zeta)\,\mathrm{d}\omega(\zeta) \to V$ (or merely
$V \le \liminf_{k \to \infty} \int_E h_k(r_k \zeta)\,\mathrm{d}\omega(\zeta)$ with lower-bounded
integrals), Markov's inequality on shrinking punctured balls extracts a sequence `τ : ℕ → E` such
that `τ k ≠ 0` for all `k`, `(r k)⁻¹ • τ k → 0` in `E`, and `h k (τ k) → V`. A pushforward
(`Measure.map`) corollary transfers the extraction to a random variable `φ : X → E` on an arbitrary
probability space `(X, μ)`.

## Main results

* `PaperLib.MeasureTheory.exists_seq_rescaled_tendsto_of_tendsto_integral`:
  limit-form rescaled concentration sequence extraction for a Borel probability measure `ω` on `E`
  charging every punctured ball around `0`.
* `PaperLib.MeasureTheory.exists_seq_rescaled_tendsto_of_liminf_integral_ge`:
  limit-inferior form under lower-boundedness and `V ≤ liminf_k ∫ ζ, h k (r k • ζ) ∂ω`.
* `PaperLib.MeasureTheory.exists_seq_map_rescaled_tendsto_of_liminf_integral_ge`:
  pushforward (`Measure.map`) corollary for an `AEMeasurable` map `φ : X → E` on a probability
  space `(X, μ)`.

## References

* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007, ISBN `978-3-540-34513-8`,
  `doi:10.1007/978-3-540-34514-5`.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill Book Company, New York, 1987,
  ISBN `0-07-100276-6`.

## Tags

rescaled concentration, Markov inequality, probability measure, pushforward, normed space
-/

public section

open Filter _root_.MeasureTheory Metric Set
open scoped Topology

namespace PaperLib.MeasureTheory

noncomputable section

/-- **Rescaled probability-measure concentration extraction (`Tendsto` form):** on an arbitrary real
normed Borel space `E`, if `ω : Measure E` is a probability measure charging every punctured ball
`{ζ : E | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε}` around `0`, `r : ℕ → ℝ` is strictly positive, `h : ℕ → E → ℝ`
satisfies `h k τ ≤ V` everywhere, and `∫ ζ, h k (r k • ζ) ∂ω → V`, then there exists a sequence
`τ : ℕ → E` with `τ k ≠ 0` for all `k`, `(r k)⁻¹ • τ k → 0`, and `h k (τ k) → V`. -/
theorem exists_seq_rescaled_tendsto_of_tendsto_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ω : Measure E) [IsProbabilityMeasure ω]
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < ω {ζ : E | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε})
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {h : ℕ → E → ℝ} {V : ℝ}
    (hint : ∀ k, Integrable (fun ζ : E ↦ h k (r k • ζ)) ω)
    (hle : ∀ k τ, h k τ ≤ V)
    (htend : Filter.Tendsto (fun k : ℕ ↦ ∫ ζ : E, h k (r k • ζ) ∂ω) Filter.atTop (𝓝 V)) :
    ∃ τ : ℕ → E, (∀ k, τ k ≠ 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ (r k)⁻¹ • τ k) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ h k (τ k)) Filter.atTop (𝓝 V) := by
  classical
  -- Step 1: Pass to the nonnegative defect `g k ζ = V - h k (r k • ζ)` whose integral tends to `0`.
  let g : ℕ → E → ℝ := fun k ζ ↦ V - h k (r k • ζ)
  have hg_nonneg : ∀ k ζ, 0 ≤ g k ζ := fun k ζ ↦ sub_nonneg.mpr (hle k _)
  have hg_int : ∀ k, Integrable (g k) ω := fun k ↦ (integrable_const V).sub (hint k)
  have hg_tend : Filter.Tendsto (fun k : ℕ ↦ ∫ ζ : E, g k ζ ∂ω) Filter.atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ∫ ζ : E, g k ζ ∂ω) =
        fun k : ℕ ↦ V - ∫ ζ : E, h k (r k • ζ) ∂ω := funext fun k ↦ by
      simp only [g, integral_sub (integrable_const V) (hint k), integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    rw [heq, ← sub_self V]
    exact tendsto_const_nhds.sub htend
  -- Step 2: Shrinking punctured balls `A n` have positive finite measure, hence Markov yields
  -- points in `A n` with `g k ζ < (n + 1)⁻¹` eventually in `k`.
  let A : ℕ → Set E := fun n ↦ {ζ : E | 0 < ‖ζ‖ ∧ ‖ζ‖ < ((n + 1 : ℕ) : ℝ)⁻¹}
  have hA_pos : ∀ n : ℕ, 0 < ω (A n) := fun n ↦ hpos _ (by positivity)
  have hA_nonempty : ∀ n : ℕ, (A n).Nonempty := fun n ↦ by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 := hA_pos n
    rw [hempty, measure_empty] at h0
    exact lt_irrefl 0 h0
  let P : ℕ → ℕ → Prop := fun k n ↦ ∃ ζ ∈ A n, g k ζ < ((n + 1 : ℕ) : ℝ)⁻¹
  have hP_ev : ∀ n : ℕ, ∀ᶠ k in Filter.atTop, P k n := by
    intro n
    have hδ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ * (ω (A n)).toReal :=
      mul_pos (by positivity) (ENNReal.toReal_pos (hA_pos n).ne' (measure_ne_top ω (A n)))
    filter_upwards [hg_tend.eventually (gt_mem_nhds hδ)] with k hk
    by_contra hno
    simp only [P, not_exists, not_and, not_lt] at hno
    have hset : ∫ _ζ in A n, (((n + 1 : ℕ) : ℝ)⁻¹) ∂ω ≤ ∫ ζ in A n, g k ζ ∂ω :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top ω (A n))) (hg_int k).integrableOn
        ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isOpen_lt continuous_norm continuous_const).measurableSet) hno
    have hle_tot : ∫ ζ in A n, g k ζ ∂ω ≤ ∫ ζ : E, g k ζ ∂ω :=
      setIntegral_le_integral (hg_int k) (Eventually.of_forall (hg_nonneg k))
    have hconst : ∫ _ζ in A n, (((n + 1 : ℕ) : ℝ)⁻¹) ∂ω =
        ((n + 1 : ℕ) : ℝ)⁻¹ * (ω (A n)).toReal := by
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    linarith
  -- Step 3: At index `k`, select `ζ k` witnessing the largest qualifying `n ≤ k`.
  let s : ℕ → Finset ℕ := fun k ↦ (Finset.range (k + 1)).filter (P k)
  let ζ : ℕ → E := fun k ↦
    if hs : (s k).Nonempty then (Finset.mem_filter.mp ((s k).max'_mem hs)).2.choose
    else (hA_nonempty 0).choose
  have hζ_mem : ∀ k, (hs : (s k).Nonempty) →
      ζ k ∈ A ((s k).max' hs) ∧ g k (ζ k) < ((((s k).max' hs) + 1 : ℕ) : ℝ)⁻¹ := fun k hs ↦ by
    simp only [ζ, hs, ↓reduceDIte]
    exact (Finset.mem_filter.mp ((s k).max'_mem hs)).2.choose_spec
  have hζ_ne : ∀ k, ζ k ≠ 0 := fun k ↦ by
    by_cases hs : (s k).Nonempty
    · exact norm_pos_iff.mp (hζ_mem k hs).1.1
    · simp only [ζ, hs, ↓reduceDIte]
      exact norm_pos_iff.mp (hA_nonempty 0).choose_spec.1
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ‖ζ k‖ < ε ∧ g k (ζ k) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hP_ev N)
    refine Filter.eventually_atTop.mpr ⟨max K N, fun k hk ↦ ?_⟩
    have hN_mem : N ∈ s k := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := le_trans (le_max_right K N) hk; omega),
        hK k (le_trans (le_max_left K N) hk)⟩
    have hs : (s k).Nonempty := ⟨N, hN_mem⟩
    have hN_le : N ≤ (s k).max' hs := Finset.le_max' (s k) N hN_mem
    have hinv_le : ((((s k).max' hs) + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by gcongr
    have hε' : ((N + 1 : ℕ) : ℝ)⁻¹ < ε := by simpa [one_div] using hN
    exact ⟨(hζ_mem k hs).1.2.trans_le hinv_le |>.trans hε',
      (hζ_mem k hs).2.trans_le hinv_le |>.trans hε'⟩
  -- Step 4: Rescale `τ k := r k • ζ k` and verify all three conclusions.
  refine ⟨fun k ↦ r k • ζ k, ?_, ?_, ?_⟩
  · intro k
    exact smul_ne_zero (hr k).ne' (hζ_ne k)
  · have hcancel : (fun k : ℕ ↦ (r k)⁻¹ • (r k • ζ k)) = ζ := funext fun k ↦
      inv_smul_smul₀ (hr k).ne' (ζ k)
    rw [hcancel, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hbound ε hε)
    exact ⟨K, fun k hk ↦ by rw [dist_zero_right]; exact (hK k hk).1⟩
  · have hsub : (fun k : ℕ ↦ h k (r k • ζ k)) = fun k : ℕ ↦ V - g k (ζ k) :=
      funext fun k ↦ by simp only [g]; ring
    rw [hsub]
    have hgζ : Filter.Tendsto (fun k : ℕ ↦ g k (ζ k)) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hbound ε hε)
      exact ⟨K, fun k hk ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg k (ζ k))]
        exact (hK k hk).2⟩
    simpa using tendsto_const_nhds.sub hgζ

/-- **Rescaled probability-measure concentration extraction (`liminf` form):** on an arbitrary real
normed Borel space `E`, if `ω : Measure E` is a probability measure charging every punctured ball
around `0`, `r : ℕ → ℝ` is strictly positive, `h k ≤ V`, the rescaled integrals are bounded below
along `atTop` (guarding against the `ℝ`-valued `liminf` default on unbounded-below sequences), and
`V ≤ liminf_k ∫ ζ, h k (r k • ζ) ∂ω`, then there exists a sequence `τ : ℕ → E` with `τ k ≠ 0` for
all `k`, `(r k)⁻¹ • τ k → 0`, and `h k (τ k) → V`. -/
theorem exists_seq_rescaled_tendsto_of_liminf_integral_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ω : Measure E) [IsProbabilityMeasure ω]
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < ω {ζ : E | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε})
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {h : ℕ → E → ℝ} {V : ℝ}
    (hint : ∀ k, Integrable (fun ζ : E ↦ h k (r k • ζ)) ω)
    (hle : ∀ k τ, h k τ ≤ V)
    (hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ ∫ ζ : E, h k (r k • ζ) ∂ω))
    (hlim : V ≤ Filter.liminf (fun k : ℕ ↦ ∫ ζ : E, h k (r k • ζ) ∂ω) Filter.atTop) :
    ∃ τ : ℕ → E, (∀ k, τ k ≠ 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ (r k)⁻¹ • τ k) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ h k (τ k)) Filter.atTop (𝓝 V) := by
  refine exists_seq_rescaled_tendsto_of_tendsto_integral ω hpos hr hint hle ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_add_neg_lt_of_le_liminf hbdd hlim (neg_lt_zero.mpr hε))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlo := hK k hk
  have hhi : ∫ ζ : E, h k (r k • ζ) ∂ω ≤ V := by
    simpa [Measure.real, measure_univ] using
      integral_mono (hint k) (integrable_const V) (fun ζ ↦ hle k _)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Pushforward rescaled concentration extraction (`Measure.map` corollary):** if `(X, μ)` is a
probability space, `φ : X → E` is `AEMeasurable` with positive mass on every punctured preimage
`{x : X | 0 < ‖φ x‖ ∧ ‖φ x‖ < ε}`, `r : ℕ → ℝ` is strictly positive, `h k ≤ V` everywhere with
`AEStronglyMeasurable (fun ζ ↦ h k (r k • ζ)) (μ.map φ)`, and the rescaled `μ`-integrals are
bounded below with `V ≤ liminf`, then there exists `τ : ℕ → E` with `τ k ≠ 0` for all `k`,
`(r k)⁻¹ • τ k → 0`, and `h k (τ k) → V`. -/
theorem exists_seq_map_rescaled_tendsto_of_liminf_integral_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {φ : X → E} (hφ : AEMeasurable φ μ)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < μ {x : X | 0 < ‖φ x‖ ∧ ‖φ x‖ < ε})
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {h : ℕ → E → ℝ} {V : ℝ}
    (hm : ∀ k, AEStronglyMeasurable (fun ζ : E ↦ h k (r k • ζ)) (μ.map φ))
    (hint : ∀ k, Integrable (fun x : X ↦ h k (r k • φ x)) μ)
    (hle : ∀ k τ, h k τ ≤ V)
    (hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ ∫ x : X, h k (r k • φ x) ∂μ))
    (hlim : V ≤ Filter.liminf (fun k : ℕ ↦ ∫ x : X, h k (r k • φ x) ∂μ) Filter.atTop) :
    ∃ τ : ℕ → E, (∀ k, τ k ≠ 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ (r k)⁻¹ • τ k) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ h k (τ k)) Filter.atTop (𝓝 V) := by
  have hpos_map : ∀ ε : ℝ, 0 < ε → 0 < (μ.map φ) {ζ : E | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε} := fun ε hε ↦ by
    have hmeas : MeasurableSet {ζ : E | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    rw [Measure.map_apply_of_aemeasurable hφ hmeas]
    exact hpos ε hε
  have hint_map : ∀ k, Integrable (fun ζ : E ↦ h k (r k • ζ)) (μ.map φ) := fun k ↦
    (integrable_map_measure (hm k) hφ).mpr (hint k)
  have heq : (fun k : ℕ ↦ ∫ ζ : E, h k (r k • ζ) ∂(μ.map φ)) =
      fun k : ℕ ↦ ∫ x : X, h k (r k • φ x) ∂μ :=
    funext fun k ↦ integral_map hφ (hm k)
  rw [← heq] at hbdd hlim
  exact exists_seq_rescaled_tendsto_of_liminf_integral_ge
    (μ.map φ) hpos_map hr hint_map hle hbdd hlim

-- Non-degenerate joint-hypothesis witness on `E = ℝ` with `ω = volume.restrict (Icc 0 1)`,
-- `r k = (k + 1)⁻¹`, `h k τ = 1 - |τ|`, and `V = 1`.
example :
    let r : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
    let h : ℕ → ℝ → ℝ := fun _ τ ↦ 1 - |τ|
    ∃ τ : ℕ → ℝ, (∀ k, τ k ≠ 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ (r k)⁻¹ • τ k) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ h k (τ k)) Filter.atTop (𝓝 (1 : ℝ)) := by
  intro r h
  let ω : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hω_univ : ω Set.univ = 1 := by
    simp [ω, Measure.restrict_apply, Real.volume_Icc]
  have hprob : IsProbabilityMeasure ω := ⟨hω_univ⟩
  refine exists_seq_rescaled_tendsto_of_liminf_integral_ge ω ?_ ?_ ?_ ?_ ?_ ?_
  · intro ε hε
    have hsub : Set.Ioo (0 : ℝ) (min ε 1) ⊆
        {ζ : ℝ | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε} ∩ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      refine ⟨⟨?_, ?_⟩, ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩⟩
      · rw [Real.norm_eq_abs, abs_of_pos hx.1]
        exact hx.1
      · rw [Real.norm_eq_abs, abs_of_pos hx.1]
        exact hx.2.trans_le (min_le_left _ _)
    have hvol : 0 < volume (Set.Ioo (0 : ℝ) (min ε 1)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hε one_pos))
    calc
      0 < volume (Set.Ioo (0 : ℝ) (min ε 1)) := hvol
      _ ≤ volume ({ζ : ℝ | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε} ∩ Set.Icc (0 : ℝ) 1) := measure_mono hsub
      _ = ω {ζ : ℝ | 0 < ‖ζ‖ ∧ ‖ζ‖ < ε} := by
        dsimp [ω]
        rw [Measure.restrict_apply' measurableSet_Icc]
  · intro k
    positivity
  · intro k
    have hcont : Continuous (fun ζ : ℝ ↦ h k (r k • ζ)) :=
      continuous_const.sub (continuous_abs.comp (continuous_const_smul (r k)))
    dsimp [ω]
    exact hcont.integrableOn_Icc.integrable
  · intro k τ
    linarith [abs_nonneg τ]
  · refine ⟨0, Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩⟩
    have hlo : ∀ ζ ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ h k (r k • ζ) := fun ζ hζ ↦ by
      have hpos_r : 0 < r k := by positivity
      have hr1 : r k ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
      have hnonneg : 0 ≤ r k * ζ := mul_nonneg hpos_r.le hζ.1
      have hle1 : r k * ζ ≤ 1 := (mul_le_of_le_one_right hpos_r.le hζ.2).trans hr1
      simp only [h, smul_eq_mul, abs_of_nonneg hnonneg]
      linarith
    have hset : 0 ≤ ∫ ζ in Set.Icc (0 : ℝ) 1, h k (r k • ζ) :=
      setIntegral_nonneg measurableSet_Icc hlo
    simpa [ω] using hset
  · have htend_int : Filter.Tendsto (fun k : ℕ ↦ ∫ ζ : ℝ, h k (r k • ζ) ∂ω)
        Filter.atTop (𝓝 (1 : ℝ)) := by
      have hle_int : ∀ k, (1 : ℝ) - r k ≤ ∫ ζ : ℝ, h k (r k • ζ) ∂ω ∧
          ∫ ζ : ℝ, h k (r k • ζ) ∂ω ≤ 1 := fun k ↦ by
        have hintk : Integrable (fun ζ : ℝ ↦ h k (r k • ζ)) ω := by
          have hcont : Continuous (fun ζ : ℝ ↦ h k (r k • ζ)) :=
            continuous_const.sub (continuous_abs.comp (continuous_const_smul (r k)))
          dsimp [ω]
          exact hcont.integrableOn_Icc.integrable
        refine ⟨?_, ?_⟩
        · have hpt : ∀ᵐ ζ ∂ω, (1 : ℝ) - r k ≤ h k (r k • ζ) := by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with ζ hζ
            have hpos_r : 0 < r k := by positivity
            have hnonneg : 0 ≤ r k * ζ := mul_nonneg hpos_r.le hζ.1
            have hmul : r k * ζ ≤ r k := mul_le_of_le_one_right hpos_r.le hζ.2
            simp only [h, smul_eq_mul, abs_of_nonneg hnonneg]
            linarith
          have hmono := integral_mono_ae (integrable_const _) hintk hpt
          simpa [Measure.real, hω_univ] using hmono
        · have hmono := integral_mono hintk (integrable_const (1 : ℝ))
            (fun ζ ↦ sub_le_self 1 (abs_nonneg (r k • ζ)))
          simpa [Measure.real, hω_univ] using hmono
      have hsub_tend : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - r k) Filter.atTop (𝓝 1) := by
        have hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0) := by
          simpa [r, one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0))
        simpa using tendsto_const_nhds.sub hr_tend
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tend tendsto_const_nhds
        (fun k ↦ (hle_int k).1) (fun k ↦ (hle_int k).2)
    exact htend_int.liminf_eq.ge

end

end PaperLib.MeasureTheory
