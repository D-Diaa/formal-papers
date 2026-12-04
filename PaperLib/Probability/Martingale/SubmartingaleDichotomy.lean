/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.OptionalStopping
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Bounded-Increment Submartingale Dichotomy

This module formalizes, under standard Lean axioms, the Bandeira–Scheinberg–Vicente dichotomy for
discrete-time real submartingales with one-sided almost-everywhere bounded upward increments, its
non-convergent increment corollary, and nontrivial witnesses on `ℕ → Bool`:

1. **Bounded-increment submartingale dichotomy**: if `W` is a real-valued submartingale on a finite
   measure space with `W (k + 1) - W k ≤ C` almost everywhere for every `k`, then almost every
   sample path either converges in `ℝ` to a finite limit or is unbounded above
   (`∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω`, equivalently
   `Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤`).
2. **Non-convergent increment dichotomy**: if in addition `δ ≤ |W (k + 1) - W k|` almost everywhere
   for some `δ > 0`, then no path in the full-measure event can converge in `ℝ`, so almost surely
   `∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω` and `Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤`.
3. **Positive witness and upward-bound sharpness counterexample**: on `ℕ → Bool`, the fair-coin
   symmetric random walk satisfies all hypotheses of the non-convergent increment corollary and
   hence has `limsup = ⊤` almost surely, while an inhomogeneous product martingale with increments
   bounded below by `-1` and unbounded above satisfies `W k ω → -∞` almost surely by the first
   Borel–Cantelli lemma, showing the upward increment bound cannot be dropped.

## Main results

* `MeasureTheory.Submartingale.ae_exists_tendsto_or_not_bddAbove_of_sub_le`,
  `MeasureTheory.Submartingale.ae_exists_tendsto_or_limsup_eq_top_of_sub_le`,
  `MeasureTheory.Submartingale.ae_exists_tendsto_or_not_bddAbove_of_abs_sub_le`,
  `MeasureTheory.Submartingale.ae_exists_tendsto_or_limsup_eq_top_of_abs_sub_le`: one-sided and
  two-sided bounded-increment submartingale dichotomies.
* `MeasureTheory.Submartingale.ae_not_bddAbove_of_abs_sub_ge`,
  `MeasureTheory.Submartingale.ae_limsup_eq_top_of_abs_sub_ge`: non-convergent increment
  dichotomy corollaries forcing almost-sure divergence to `+∞` along a subsequence.
* `MeasureTheory.fairCoinWalk_martingale_and_ae_limsup_eq_top`,
  `MeasureTheory.skewedCoinWalk_martingale_and_ae_tendsto_atBot`: nontrivial fair-coin positive
  witness and Borel–Cantelli sharpness counterexample on `ℕ → Bool`.

## References

* A. S. Bandeira, K. Scheinberg, and L. N. Vicente (2014), bounded-increment submartingale
  dichotomy in the analysis of stochastic trust-region methods.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Ch. 9,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

submartingale, martingale, bounded increments, dichotomy, stopping time, random walk
-/

public section

open Filter Finset Set
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Bandeira–Scheinberg–Vicente submartingale dichotomy -/

section SubmartingaleDichotomy

private lemma frequently_le_iff_limsup_ereal_eq_top {f : ℕ → ℝ} :
    (∀ M : ℝ, ∃ᶠ k in atTop, M ≤ f k) ↔
      Filter.limsup (fun k ↦ (f k : EReal)) atTop = ⊤ := by
  rw [← top_le_iff, le_limsup_iff']
  refine ⟨fun h y hy ↦ ?_, fun h M ↦ ?_⟩
  · cases y using EReal.rec with
    | bot => exact Eventually.frequently (Eventually.of_forall fun _ ↦ bot_le)
    | top => exact absurd hy (lt_irrefl ⊤)
    | coe b => exact (h b).mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk
  · exact (h (M : EReal) (EReal.coe_lt_top M)).mono fun _ hk ↦ EReal.coe_le_coe_iff.mp hk

private lemma frequently_le_of_forall_nat_exists_le {f : ℕ → ℝ}
    (h : ∀ M : ℕ, ∃ k, (M : ℝ) ≤ f k) :
    ∀ M : ℝ, ∃ᶠ k in atTop, M ≤ f k := by
  have hprefix : ∀ n : ℕ, ∃ B : ℝ, ∀ k < n, f k ≤ B := by
    intro n
    induction n with
    | zero => exact ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨max B (f n), fun k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (hB k hlt).trans (le_max_left _ _)
        · exact le_max_right _ _⟩
  intro M
  rw [frequently_atTop]
  intro N
  obtain ⟨B, hB⟩ := hprefix N
  obtain ⟨m, hm⟩ := exists_nat_ge (max M B + 1)
  obtain ⟨k, hk⟩ := h m
  have hkN : N ≤ k := by
    by_contra! hlt
    have hkB : f k ≤ B := hB k hlt
    linarith [le_max_right M B]
  exact ⟨k, hkN, by linarith [le_max_left M B]⟩

private lemma stoppedProcess_hittingAfter_Ici_le {Ω : Type*} {W : ℕ → Ω → ℝ} {C : ℝ} {ω : Ω}
    (hω : ∀ k, W (k + 1) ω - W k ω ≤ C) (M k : ℕ) :
    stoppedProcess W (hittingAfter W (Set.Ici (M : ℝ)) 0) k ω ≤
      max (W 0 ω) ((M : ℝ) + max C 0) := by
  set τ := hittingAfter W (Set.Ici (M : ℝ)) 0
  have hmin_ne : min (WithTop.some k) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hmin_ne
  have ht_eq : stoppedProcess W τ k ω = W t ω := by
    rw [stoppedProcess]
    change W (min (WithTop.some k) (τ ω)).untopA ω = W t ω
    rw [← ht, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rw [ht_eq]
  cases t with
  | zero => exact le_max_left _ _
  | succ n =>
    have hlt : ((n : ℕ) : WithTop ℕ) < τ ω :=
      (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)).trans_le (ht ▸ min_le_right _ _)
    have hnot : W n ω ∉ Set.Ici (M : ℝ) :=
      notMem_of_lt_hittingAfter hlt (Nat.zero_le n)
    simp only [Set.mem_Ici, not_le] at hnot
    have hstep := hω n
    exact le_trans (by linarith [le_max_left C 0]) (le_max_right _ _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {W : ℕ → Ω → ℝ} {C : ℝ}

/-- **Bandeira–Scheinberg–Vicente submartingale dichotomy (one-sided increment bound)**: if `W` is
a real-valued submartingale on a finite measure space satisfying `W (k + 1) - W k ≤ C` `μ`-almost
everywhere for every `k : ℕ`, then for `μ`-almost every `ω`, either `W · ω` converges to a finite
real limit or `W · ω` is unbounded above (`∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω`). -/
theorem Submartingale.ae_exists_tendsto_or_not_bddAbove_of_sub_le [IsFiniteMeasure μ]
    (hW : Submartingale W ℱ μ) (hinc : ∀ k, ∀ᵐ ω ∂μ, W (k + 1) ω - W k ω ≤ C) :
    ∀ᵐ ω ∂μ, (∃ l : ℝ, Tendsto (fun k ↦ W k ω) atTop (𝓝 l)) ∨
      (∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω) := by
  -- Step 1: For each `M : ℕ`, stop `W` upon hitting `[M, ∞)` so `U - W^{τ_M}` is a nonnegative
  -- supermartingale, yielding almost-sure convergence of the stopped process.
  have hconv : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      ∃ l : ℝ, Tendsto (fun k ↦ stoppedProcess W (hittingAfter W (Set.Ici (M : ℝ)) 0) k ω)
        atTop (𝓝 l) := by
    intro M
    let τ : Ω → WithTop ℕ := hittingAfter W (Set.Ici (M : ℝ)) 0
    have hτ : IsStoppingTime ℱ τ :=
      hW.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Ici
    have hY : Submartingale (stoppedProcess W τ) ℱ μ := hW.stoppedProcess hτ
    let U : Ω → ℝ := fun ω ↦ max (W 0 ω) ((M : ℝ) + max C 0)
    have hU_sm : StronglyMeasurable[ℱ 0] U :=
      @StronglyMeasurable.sup _ _ _ _ (ℱ 0) _ _ _ (hW.stronglyAdapted 0) stronglyMeasurable_const
    have hU_int : Integrable U μ := (hW.integrable 0).sup (integrable_const _)
    have hU_mg : Martingale (fun _ ↦ U) ℱ μ := martingale_const_fun ℱ μ hU_sm hU_int
    have hZ : Supermartingale (fun k ω ↦ U ω - stoppedProcess W τ k ω) ℱ μ :=
      hU_mg.supermartingale.sub_submartingale hY
    have hZ_nonneg : ∀ k, 0 ≤ᵐ[μ] (fun ω ↦ U ω - stoppedProcess W τ k ω) := fun k ↦ by
      filter_upwards [ae_all_iff.mpr hinc] with ω hω
      simp only [Pi.zero_apply, sub_nonneg]
      exact stoppedProcess_hittingAfter_Ici_le hω M k
    filter_upwards [hZ.exists_nonneg_ae_tendsto hZ_nonneg] with ω ⟨z, _, hz⟩
    exact ⟨U ω - z, (tendsto_const_nhds.sub hz).congr fun k ↦ by ring⟩
  -- Step 2: Intersect over `M : ℕ`; either `W · ω` exceeds every integer or `τ_M ω = ⊤` for some
  -- `M`, in which case `W · ω` coincides with the convergent stopped process.
  filter_upwards [ae_all_iff.mpr hconv] with ω hω
  by_cases h_unbdd : ∀ M : ℕ, ∃ k, (M : ℝ) ≤ W k ω
  · exact Or.inr (frequently_le_of_forall_nat_exists_le h_unbdd)
  · push Not at h_unbdd
    obtain ⟨M, hM⟩ := h_unbdd
    have hτ_top : hittingAfter W (Set.Ici (M : ℝ)) 0 ω = ⊤ :=
      hittingAfter_eq_top_iff.mpr fun j _ ↦ not_le.mpr (hM j)
    have hY_eq : ∀ k, stoppedProcess W (hittingAfter W (Set.Ici (M : ℝ)) 0) k ω = W k ω :=
      fun k ↦ stoppedProcess_eq_of_le (hτ_top ▸ le_top)
    obtain ⟨l, hl⟩ := hω M
    exact Or.inl ⟨l, by simpa only [hY_eq] using hl⟩

/-- **`EReal` `limsup = ⊤` form of the one-sided bounded-increment submartingale dichotomy**:
if `W` is a real-valued submartingale on a finite measure space with `W (k + 1) - W k ≤ C` `μ`-a.e.,
then `μ`-almost everywhere either `W · ω` converges to a finite real limit or
`Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤`. -/
theorem Submartingale.ae_exists_tendsto_or_limsup_eq_top_of_sub_le [IsFiniteMeasure μ]
    (hW : Submartingale W ℱ μ) (hinc : ∀ k, ∀ᵐ ω ∂μ, W (k + 1) ω - W k ω ≤ C) :
    ∀ᵐ ω ∂μ, (∃ l : ℝ, Tendsto (fun k ↦ W k ω) atTop (𝓝 l)) ∨
      Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤ := by
  filter_upwards [hW.ae_exists_tendsto_or_not_bddAbove_of_sub_le hinc] with ω hω
  exact hω.imp_right frequently_le_iff_limsup_ereal_eq_top.mp

/-- **Two-sided bounded-increment submartingale dichotomy**: if `W` is a real-valued submartingale
on a finite measure space satisfying `|W (k + 1) - W k| ≤ C` `μ`-a.e., then `μ`-almost everywhere
either `W · ω` converges to a finite real limit or `∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω`. -/
theorem Submartingale.ae_exists_tendsto_or_not_bddAbove_of_abs_sub_le [IsFiniteMeasure μ]
    (hW : Submartingale W ℱ μ) (hinc : ∀ k, ∀ᵐ ω ∂μ, |W (k + 1) ω - W k ω| ≤ C) :
    ∀ᵐ ω ∂μ, (∃ l : ℝ, Tendsto (fun k ↦ W k ω) atTop (𝓝 l)) ∨
      (∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω) :=
  hW.ae_exists_tendsto_or_not_bddAbove_of_sub_le fun k ↦
    (hinc k).mono fun _ hω ↦ (le_abs_self _).trans hω

/-- **`EReal` `limsup = ⊤` form of the two-sided bounded-increment submartingale dichotomy**:
if `W` is a real-valued submartingale on a finite measure space with `|W (k + 1) - W k| ≤ C`
`μ`-a.e., then `μ`-almost everywhere either `W · ω` converges to a finite real limit or
`Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤`. -/
theorem Submartingale.ae_exists_tendsto_or_limsup_eq_top_of_abs_sub_le [IsFiniteMeasure μ]
    (hW : Submartingale W ℱ μ) (hinc : ∀ k, ∀ᵐ ω ∂μ, |W (k + 1) ω - W k ω| ≤ C) :
    ∀ᵐ ω ∂μ, (∃ l : ℝ, Tendsto (fun k ↦ W k ω) atTop (𝓝 l)) ∨
      Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤ :=
  hW.ae_exists_tendsto_or_limsup_eq_top_of_sub_le fun k ↦
    (hinc k).mono fun _ hω ↦ (le_abs_self _).trans hω

end SubmartingaleDichotomy

/-! ### Non-convergent increment dichotomy corollaries -/

section NonConvergentIncrement

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {W : ℕ → Ω → ℝ} {C : ℝ}

/-- **Non-convergent increment dichotomy (`∃ᶠ` unbounded-above form)**: if `W` is a real-valued
submartingale on a finite measure space with `W (k + 1) - W k ≤ C` `μ`-a.e. and increments bounded
away from zero by `δ ≤ |W (k + 1) - W k|` `μ`-a.e. for some `δ > 0`, then no path in the
full-measure dichotomy event can converge in `ℝ`, so `∀ᵐ ω ∂μ, ∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω`.
-/
theorem Submartingale.ae_not_bddAbove_of_abs_sub_ge [IsFiniteMeasure μ]
    (hW : Submartingale W ℱ μ) (hinc : ∀ k, ∀ᵐ ω ∂μ, W (k + 1) ω - W k ω ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hlb : ∀ k, ∀ᵐ ω ∂μ, δ ≤ |W (k + 1) ω - W k ω|) :
    ∀ᵐ ω ∂μ, ∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω := by
  filter_upwards [hW.ae_exists_tendsto_or_not_bddAbove_of_sub_le hinc,
    ae_all_iff.mpr hlb] with ω hdic hω_lb
  rcases hdic with ⟨l, hl⟩ | hfreq
  · have hdiff : Tendsto (fun k ↦ |W (k + 1) ω - W k ω|) atTop (𝓝 |l - l|) :=
      ((hl.comp (tendsto_add_atTop_nat 1)).sub hl).abs
    rw [sub_self, abs_zero] at hdiff
    have hlt : ∀ᶠ k in atTop, |W (k + 1) ω - W k ω| < δ := hdiff (Iio_mem_nhds hδ)
    obtain ⟨k, hk⟩ := hlt.exists
    exact absurd (hω_lb k) (not_le.mpr hk)
  · exact hfreq

/-- **Non-convergent increment dichotomy (`EReal` `limsup = ⊤` form)**: under the hypotheses of
`MeasureTheory.Submartingale.ae_not_bddAbove_of_abs_sub_ge`, `μ`-almost every path satisfies
`Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤`. -/
theorem Submartingale.ae_limsup_eq_top_of_abs_sub_ge [IsFiniteMeasure μ]
    (hW : Submartingale W ℱ μ) (hinc : ∀ k, ∀ᵐ ω ∂μ, W (k + 1) ω - W k ω ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hlb : ∀ k, ∀ᵐ ω ∂μ, δ ≤ |W (k + 1) ω - W k ω|) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤ := by
  filter_upwards [hW.ae_not_bddAbove_of_abs_sub_ge hinc hδ hlb] with ω hω
  exact frequently_le_iff_limsup_ereal_eq_top.mp hω

end NonConvergentIncrement

/-! ### Positive witness and upward-bound sharpness counterexample on `ℕ → Bool` -/

section Witnesses

private noncomputable def coordFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq k := ⨆ i ∈ Set.Iio k, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance
  mono' _ _ hjk := iSup_le_iSup_of_subset (Set.Iio_subset_Iio hjk)
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private lemma boolMeasure_isProbabilityMeasure {p q : ℝ≥0∞} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) where
  measure_univ := by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, hpq]

private noncomputable def fairCoinBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instFairCoinBoolMeasure : IsProbabilityMeasure fairCoinBoolMeasure :=
  boolMeasure_isProbabilityMeasure (ENNReal.add_halves 1)

private noncomputable def skewedBoolMeasure (k : ℕ) : Measure Bool :=
  ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac true +
    (1 - (2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac false

private instance instSkewedBoolMeasure (k : ℕ) : IsProbabilityMeasure (skewedBoolMeasure k) :=
  boolMeasure_isProbabilityMeasure
    (add_tsub_cancel_of_le (pow_le_one₀ (by norm_num) (by norm_num)))

private lemma integral_boolMeasure {p q : ℝ≥0∞} (hp_ne : p ≠ ⊤) (hq_ne : q ≠ ⊤)
    (f : Bool → ℝ) :
    ∫ b, f b ∂(p • Measure.dirac true + q • Measure.dirac false) =
      p.toReal * f true + q.toReal * f false := by
  have hint_t : Integrable f (p • Measure.dirac true) :=
    (Integrable.of_finite : Integrable f (Measure.dirac true)).smul_measure hp_ne
  have hint_f : Integrable f (q • Measure.dirac false) :=
    (Integrable.of_finite : Integrable f (Measure.dirac false)).smul_measure hq_ne
  rw [integral_add_measure hint_t hint_f,
    integral_smul_measure, integral_smul_measure,
    integral_dirac' _ true (measurable_of_countable _).stronglyMeasurable,
    integral_dirac' _ false (measurable_of_countable _).stronglyMeasurable,
    smul_eq_mul, smul_eq_mul]

private lemma integral_eval_infinitePi_bool (P : ℕ → Measure Bool)
    [∀ k, IsProbabilityMeasure (P k)] (f : Bool → ℝ) (k : ℕ) :
    ∫ ω : ℕ → Bool, f (ω k) ∂(Measure.infinitePi P) = ∫ b, f b ∂(P k) := by
  have hmap := integral_map (μ := Measure.infinitePi P) (φ := fun ω : ℕ → Bool ↦ ω k)
    (measurable_pi_apply k).aemeasurable (measurable_of_countable f).aestronglyMeasurable
  rw [Measure.infinitePi_map_eval P k] at hmap
  exact hmap.symm

private lemma martingale_sum_eval_infinitePi_bool (P : ℕ → Measure Bool)
    [∀ k, IsProbabilityMeasure (P k)] (X : ℕ → Bool → ℝ)
    (hcenter : ∀ k, ∫ b, X k b ∂(P k) = 0) :
    Martingale (fun k (ω : ℕ → Bool) ↦ ∑ i ∈ Finset.range k, X i (ω i))
      coordFiltration (Measure.infinitePi P) := by
  have hadp : StronglyAdapted coordFiltration
      (fun k (ω : ℕ → Bool) ↦ ∑ i ∈ Finset.range k, X i (ω i)) := by
    intro k
    refine Finset.stronglyMeasurable_fun_sum (Finset.range k) fun i hi ↦ ?_
    have hi_lt : i ∈ Set.Iio k := Finset.mem_range.mp hi
    have hcoord : Measurable[coordFiltration k] (fun ω : ℕ → Bool ↦ ω i) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio k) ↦
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) i hi_lt)
    exact ((measurable_of_countable (X i)).comp hcoord).stronglyMeasurable
  have hint_term : ∀ i, Integrable (fun ω : ℕ → Bool ↦ X i (ω i)) (Measure.infinitePi P) :=
    fun i ↦ by
      refine Integrable.of_bound
        (((measurable_of_countable (X i)).comp (measurable_pi_apply i)).aestronglyMeasurable)
        (max |X i true| |X i false|) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      cases ω i <;> [exact le_max_right _ _; exact le_max_left _ _]
  have hint : ∀ k,
      Integrable (fun ω : ℕ → Bool ↦ ∑ i ∈ Finset.range k, X i (ω i)) (Measure.infinitePi P) :=
    fun k ↦ by
      have hsum : (fun ω : ℕ → Bool ↦ ∑ i ∈ Finset.range k, X i (ω i)) =
          ∑ i ∈ Finset.range k, fun ω : ℕ → Bool ↦ X i (ω i) := by
        ext ω
        simp only [Finset.sum_apply]
      rw [hsum]
      exact integrable_finsetSum' (Finset.range k) fun i _ ↦ hint_term i
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hsub : (fun ω : ℕ → Bool ↦ ∑ i ∈ Finset.range (k + 1), X i (ω i)) -
      (fun ω : ℕ → Bool ↦ ∑ i ∈ Finset.range k, X i (ω i)) = fun ω ↦ X k (ω k) := by
    ext ω
    simp [Finset.sum_range_succ]
  rw [hsub]
  have hmk_le : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance ≤
      (inferInstance : MeasurableSpace (ℕ → Bool)) := (measurable_pi_apply k).comap_le
  have hXk_sm : StronglyMeasurable[
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance]
      (fun ω : ℕ → Bool ↦ X k (ω k)) :=
    ((measurable_of_countable (X k)).comp (comap_measurable _)).stronglyMeasurable
  have hindep : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance)
      (coordFiltration k) (Measure.infinitePi P) := by
    have hi : ProbabilityTheory.iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) (Measure.infinitePi P) :=
      ProbabilityTheory.iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
    have hdisj : ProbabilityTheory.Indep (⨆ i ∈ ({k} : Set ℕ),
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance)
        (coordFiltration k) (Measure.infinitePi P) :=
      ProbabilityTheory.indep_iSup_of_disjoint
        (fun i ↦ (measurable_pi_apply i).comap_le) hi.iIndep
        (Set.disjoint_singleton_left.mpr Set.self_notMem_Iio)
    simpa only [_root_.iSup_singleton] using hdisj
  refine (condExp_indep_eq hmk_le (coordFiltration.le k) hXk_sm hindep).trans ?_
  have hint_eq : ∫ ω, X k (ω k) ∂(Measure.infinitePi P) = 0 :=
    (integral_eval_infinitePi_bool P (X k) k).trans (hcenter k)
  simp only [hint_eq]
  rfl

/-- **Positive witness on `ℕ → Bool`**: under the fair-coin product measure
`Measure.infinitePi (fun _ ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) •
Measure.dirac false)`, the symmetric random walk
`W k ω = ∑ i ∈ Finset.range k, (if ω i then (1 / 2 : ℝ) else (-1 / 2 : ℝ))` is a martingale (hence
a submartingale) with `|W (k + 1) ω - W k ω| = 1 / 2`, so the non-convergent increment dichotomy
yields `Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤` almost surely. -/
theorem fairCoinWalk_martingale_and_ae_limsup_eq_top :
    let μ : Measure (ℕ → Bool) :=
      Measure.infinitePi (fun _ : ℕ ↦
        (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
    let W : ℕ → (ℕ → Bool) → ℝ :=
      fun k ω ↦ ∑ i ∈ Finset.range k, (if ω i then (1 / 2 : ℝ) else (-1 / 2 : ℝ))
    IsProbabilityMeasure μ ∧
      (∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)), Martingale W ℱ μ) ∧
      (∀ k ω, |W (k + 1) ω - W k ω| = 1 / 2) ∧
      (∀ᵐ ω ∂μ, Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤) := by
  let P : ℕ → Measure Bool := fun _ ↦ fairCoinBoolMeasure
  let μ : Measure (ℕ → Bool) := Measure.infinitePi P
  let X : ℕ → Bool → ℝ := fun _ b ↦ if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  let W : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, X i (ω i)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hcenter : ∀ k, ∫ b, X k b ∂(P k) = 0 := fun k ↦ by
    dsimp [P, fairCoinBoolMeasure]
    rw [integral_boolMeasure (by simp) (by simp)]
    simp only [X, ↓reduceIte]
    norm_num
  have hmg : Martingale W coordFiltration μ :=
    martingale_sum_eval_infinitePi_bool P X hcenter
  have hstep : ∀ k ω, |W (k + 1) ω - W k ω| = 1 / 2 := fun k ω ↦ by
    have hdiff : W (k + 1) ω - W k ω = X k (ω k) := by
      simp [W, Finset.sum_range_succ]
    rw [hdiff]
    cases ω k <;> norm_num [X]
  have hlimsup : ∀ᵐ ω ∂μ, Filter.limsup (fun k ↦ (W k ω : EReal)) atTop = ⊤ :=
    hmg.submartingale.ae_limsup_eq_top_of_abs_sub_ge (C := 1 / 2)
      (fun k ↦ ae_of_all _ fun ω ↦ (le_abs_self _).trans (hstep k ω).le)
      (δ := 1 / 2) (by norm_num)
      (fun k ↦ ae_of_all _ fun ω ↦ (hstep k ω).ge)
  exact ⟨hprob, ⟨coordFiltration, hmg⟩, hstep, hlimsup⟩

/-- **Upward-bound sharpness counterexample on `ℕ → Bool`**: under the inhomogeneous product
measure where coordinate `k` has `P(true) = 2⁻¹ ^ (k + 1)` and `P(false) = 1 - 2⁻¹ ^ (k + 1)`, the
centered increments `X k ω = if ω k then (2 : ℝ) ^ (k + 1) - 1 else -1` have `E[X k] = 0` and
their partial sums `W k ω = ∑ j ∈ Finset.range k, X j ω` form a martingale (hence submartingale)
with increments bounded below by `-1`, yet by the first Borel–Cantelli lemma `W k ω → -∞`
almost surely—so neither a finite real limit nor `limsup = ⊤` holds. -/
theorem skewedCoinWalk_martingale_and_ae_tendsto_atBot :
    let P : ℕ → Measure Bool := fun k ↦
      ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac true +
        (1 - (2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac false
    let μ : Measure (ℕ → Bool) := Measure.infinitePi P
    let X : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if ω k then (2 : ℝ) ^ (k + 1) - 1 else -1
    let W : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, X j ω
    IsProbabilityMeasure μ ∧
      (∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)), Martingale W ℱ μ) ∧
      (∀ k, ∫ ω, X k ω ∂μ = 0) ∧
      (∀ k ω, -1 ≤ W (k + 1) ω - W k ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ W k ω) atTop atBot ∧
        (¬ ∃ l : ℝ, Tendsto (fun k ↦ W k ω) atTop (𝓝 l)) ∧
        Filter.limsup (fun k ↦ (W k ω : EReal)) atTop ≠ ⊤ ∧
        ¬ ∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω) := by
  let P : ℕ → Measure Bool := skewedBoolMeasure
  have hp_le : ∀ k, (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ 1 := fun k ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  let μ : Measure (ℕ → Bool) := Measure.infinitePi P
  have hprob : IsProbabilityMeasure μ := inferInstance
  let step : ℕ → Bool → ℝ := fun k b ↦ if b then (2 : ℝ) ^ (k + 1) - 1 else -1
  let X : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ step k (ω k)
  let W : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, X j ω
  have hcenter_P : ∀ k, ∫ b, step k b ∂(P k) = 0 := fun k ↦ by
    have hp_ne : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hp_le k)
    have hq_ne : 1 - (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    dsimp [P, skewedBoolMeasure]
    rw [integral_boolMeasure hp_ne hq_ne]
    simp only [step, ↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.toReal_sub_of_le (hp_le k) ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hpow : ((2 : ℝ)⁻¹) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    linarith
  have hmg : Martingale W coordFiltration μ :=
    martingale_sum_eval_infinitePi_bool P step hcenter_P
  have hcenter_X : ∀ k, ∫ ω, X k ω ∂μ = 0 := fun k ↦
    (integral_eval_infinitePi_bool P (step k) k).trans (hcenter_P k)
  have hlower : ∀ k ω, -1 ≤ W (k + 1) ω - W k ω := fun k ω ↦ by
    have hdiff : W (k + 1) ω - W k ω = step k (ω k) := by
      simp [W, X, Finset.sum_range_succ]
    rw [hdiff]
    cases ω k
    · simp [step]
    · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      simp only [step, ↓reduceIte]
      linarith
  let E : ℕ → Set (ℕ → Bool) := fun k ↦ {ω | ω k = true}
  have hE_meas : ∀ k, μ (E k) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    have hpre : E k = (fun ω : ℕ → Bool ↦ ω k) ⁻¹' ({true} : Set Bool) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true),
      Measure.infinitePi_map_eval P k]
    simp [P, skewedBoolMeasure]
  have hE_sum : (∑' k, μ (E k)) ≠ ∞ := by
    simp_rw [hE_meas, pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (by simp) (by
      rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
        rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
          ENNReal.toReal_sub_of_le (by norm_num) (by simp)]
        norm_num]
      simp)
  have hbc := ae_eventually_notMem hE_sum
  refine ⟨hprob, ⟨coordFiltration, hmg⟩, hcenter_X, hlower, ?_⟩
  filter_upwards [hbc] with ω hω
  rw [eventually_atTop] at hω
  obtain ⟨N, hN⟩ := hω
  have hW_eq : ∀ k ≥ N, W k ω = W N ω - ((k : ℝ) - (N : ℝ)) := by
    intro k hk
    have hsplit : W k ω = W N ω + ∑ j ∈ Finset.Ico N k, X j ω := by
      simp only [W]
      rw [← Finset.sum_range_add_sum_Ico (fun j ↦ X j ω) hk]
    rw [hsplit]
    have hsum_neg : ∑ j ∈ Finset.Ico N k, X j ω = -((k : ℝ) - (N : ℝ)) := by
      have hterm : ∀ j ∈ Finset.Ico N k, X j ω = -1 := fun j hj ↦ by
        have hfalse : ω j = false := Bool.eq_false_iff.mpr fun ht ↦ hN j (Finset.mem_Ico.mp hj).1 ht
        simp [X, step, hfalse]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg_one,
        Nat.cast_sub hk]
    linarith
  have hbot : Tendsto (fun k ↦ W k ω) atTop atBot := by
    have hneg : Tendsto (fun k : ℕ ↦ -((k : ℝ) - (N : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atBot_iff.mpr
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -(N : ℝ))))
    have hlin : Tendsto (fun k : ℕ ↦ W N ω + -((k : ℝ) - (N : ℝ))) atTop atBot :=
      tendsto_const_nhds.add_atBot hneg
    exact hlin.congr' ((eventually_ge_atTop N).mono fun k hk ↦ by
      dsimp only
      rw [hW_eq k hk]
      ring)
  have hnot_nhds : ¬ ∃ l : ℝ, Tendsto (fun k ↦ W k ω) atTop (𝓝 l) :=
    fun ⟨l, hl⟩ ↦ not_tendsto_nhds_of_tendsto_atBot hbot l hl
  have hnot_freq : ¬ ∀ M : ℝ, ∃ᶠ k in atTop, M ≤ W k ω := by
    intro hfreq
    obtain ⟨k, hk⟩ := ((hfreq 0).and_eventually (hbot.eventually_lt_atBot 0)).exists
    linarith
  have hnot_limsup : Filter.limsup (fun k ↦ (W k ω : EReal)) atTop ≠ ⊤ :=
    fun htop ↦ hnot_freq (frequently_le_iff_limsup_ereal_eq_top.mpr htop)
  exact ⟨hbot, hnot_nhds, hnot_limsup, hnot_freq⟩

end Witnesses

end MeasureTheory
