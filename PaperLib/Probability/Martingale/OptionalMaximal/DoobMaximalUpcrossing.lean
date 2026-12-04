/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Martingale.Upcrossing
public import Mathlib.Probability.Process.LimitProcess

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Discrete-Time Martingale Optional Sampling, Maximal Inequalities, and Upcrossings

This module develops discrete-time (`ℕ`) martingale optional sampling, weak and `L^p` maximal
inequalities, Ville's supermartingale bounds, supermartingale upcrossing inequalities, and
`L¹⁺`/`L¹⁻`-bounded almost-sure convergence under standard Lean axioms in
`namespace PaperLib.Probability.Martingale`, complementing `Mathlib.Probability.Martingale` and
`TauCeti.Probability.Martingale`.

## Main results

### Bounded Optional Sampling
* `PaperLib.Probability.Martingale.supermartingale_integral_stoppedValue_antitone`:
  expectation antitonicity `𝔼[Y_π] ≤ 𝔼[Y_τ]` for bounded stopping times `τ ≤ π ≤ N`.
* `PaperLib.Probability.Martingale.submartingale_stoppedValue_ae_le_condExp`:
  conditional optional sampling `X_τ ≤ᵐ[μ] μ[X_π | τ]` for real submartingales.
* `PaperLib.Probability.Martingale.supermartingale_condExp_stoppedValue_ae_le`:
  conditional optional sampling `μ[Y_π | τ] ≤ᵐ[μ] Y_τ` for real supermartingales.
* `PaperLib.Probability.Martingale.martingale_integral_stoppedValue_eq`:
  expectation invariance `𝔼[M_τ] = 𝔼[M_π]` for Banach-valued martingales.

### Doob Weak `(1, 1)` Maximal Inequalities and Ville's Bound
* `PaperLib.Probability.Martingale.submartingale_weak_maximal_setIntegral_le`,
  `PaperLib.Probability.Martingale.submartingale_weak_maximal_le`,
  `PaperLib.Probability.Martingale.submartingale_weak_maximal_ennreal_le`:
  event-refined, positive-part, and `ℝ≥0∞` weak `(1, 1)` maximal inequalities for general (not
  necessarily nonnegative) submartingales.
* `PaperLib.Probability.Martingale.martingale_norm_weak_maximal_le`,
  `PaperLib.Probability.Martingale.martingale_weak_maximal_le`,
  `PaperLib.Probability.Martingale.martingale_weak_maximal_ennreal_le`:
  weak `(1, 1)` maximal inequalities for Banach-valued and real-valued martingales.
* `PaperLib.Probability.Martingale.supermartingale_ville_maximal_le`,
  `PaperLib.Probability.Martingale.supermartingale_ville_maximal_ennreal_le`,
  `PaperLib.Probability.Martingale.supermartingale_ville_iUnion_maximal_le`:
  finite-horizon and infinite-horizon Ville maximal inequalities for a.e.-nonnegative
  supermartingales.

### Doob `L^p` (`p > 1`) Maximal Moment-Root Norm Bounds
* `PaperLib.Probability.Martingale.submartingale_doob_lp_rpow_norm_le`:
  `L^p` maximal Bochner norm inequality `(𝔼[(X_N^*)^p])^(1/p) ≤ (p / (p - 1)) * (𝔼[X_N^p])^(1/p)`
  for submartingales with `0 ≤ᵐ[μ] X N`, deduced from
  `MeasureTheory.Submartingale.integral_rpow_partialSups_le`.
* `PaperLib.Probability.Martingale.martingale_norm_doob_lp_rpow_norm_le`,
  `PaperLib.Probability.Martingale.martingale_doob_lp_rpow_norm_le`:
  Doob `L^p` Bochner norm inequalities for Banach-valued and real-valued martingales.

### Supermartingale Upcrossings and `L¹⁺`/`L¹⁻`-Bounded Convergence
* `PaperLib.Probability.Martingale.supermartingale_upcrossing_expectation_le`:
  Doob's upcrossing inequality `(b - a) * 𝔼[U_N[a, b]] ≤ 𝔼[(a - Y_N)⁺]` for supermartingales.
* `PaperLib.Probability.Martingale.submartingale_ae_tendsto_of_bdd_pos`,
  `PaperLib.Probability.Martingale.submartingale_ae_tendsto_limitProcess_of_bdd_pos`:
  almost-sure convergence (and identification with `limitProcess`) for `L¹⁺`-bounded
  submartingales.
* `PaperLib.Probability.Martingale.supermartingale_ae_tendsto_of_bdd_neg`,
  `PaperLib.Probability.Martingale.supermartingale_ae_tendsto_of_nonneg`:
  almost-sure convergence for `L¹⁻`-bounded and a.e.-nonnegative supermartingales.

## References

* J. L. Doob, *Stochastic Processes*, John Wiley & Sons, New York, 1953, Ch. VII.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer
  Nature Switzerland, Ch. 9, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* D. Williams, *Probability with Martingales*, Cambridge University Press, 1991, Ch. 10–14,
  ISBN 0-521-40605-6.
* J. Ville, *Étude critique de la notion de collectif*, Monographies des probabilités, Fascicule 3,
  Gauthier-Villars, Paris, 1939.

## Tags

martingale, submartingale, supermartingale, optional sampling, Doob maximal inequality,
Ville inequality, upcrossing inequality, martingale convergence
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory

namespace PaperLib.Probability.Martingale

/-! ### 1. Bounded Optional Sampling -/

section BoundedOptionalSampling

private lemma isStoppingTime_piecewise_const_of_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N)
    {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet[hτ.measurableSpace] A) :
    IsStoppingTime ℱ (A.piecewise τ (fun _ ↦ (N : WithTop ℕ))) := by
  intro k
  by_cases hk : k < N
  · have hset : {ω | A.piecewise τ (fun _ ↦ (N : WithTop ℕ)) ω ≤ (k : WithTop ℕ)} =
        A ∩ {ω | τ ω ≤ (k : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      by_cases hω : ω ∈ A
      · simp [hω]
      · have hNk : ¬ ((N : WithTop ℕ) ≤ (k : WithTop ℕ)) := by
          exact_mod_cast (not_le.mpr hk)
        simp [hω, hNk]
    change MeasurableSet[ℱ k]
      {ω | A.piecewise τ (fun _ ↦ (N : WithTop ℕ)) ω ≤ (k : WithTop ℕ)}
    rw [hset]
    exact ((hτ.measurableSet A).mp hA).2 k
  · have hNk : N ≤ k := not_lt.mp hk
    have hset : {ω | A.piecewise τ (fun _ ↦ (N : WithTop ℕ)) ω ≤ (k : WithTop ℕ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hω : ω ∈ A
      · rw [Set.piecewise_eq_of_mem _ _ _ hω]
        exact (hbdd ω).trans (WithTop.coe_le_coe.mpr hNk)
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
        exact WithTop.coe_le_coe.mpr hNk
    change MeasurableSet[ℱ k]
      {ω | A.piecewise τ (fun _ ↦ (N : WithTop ℕ)) ω ≤ (k : WithTop ℕ)}
    rw [hset]
    exact MeasurableSet.univ

/-- **Bounded Optional Sampling (Supermartingale Expectation)**: for a discrete-time
ordered-Banach-valued supermartingale `Y` and stopping times `τ ≤ π` bounded above by `N`,
`∫ ω, stoppedValue Y π ω ∂μ ≤ ∫ ω, stoppedValue Y τ ω ∂μ`. -/
theorem supermartingale_integral_stoppedValue_antitone
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [ClosedIciTopology E]
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → E} (hY : Supermartingale Y ℱ μ)
    {τ π : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π)
    (hle : τ ≤ π) {N : ℕ} (hbdd : ∀ ω, π ω ≤ N) :
    ∫ ω, stoppedValue Y π ω ∂μ ≤ ∫ ω, stoppedValue Y τ ω ∂μ := by
  have hneg : Submartingale (-Y) ℱ μ := by
    simpa using hY.smul_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
  have hmono := hneg.expected_stoppedValue_mono hτ hπ hle hbdd
  have hstop : ∀ σ : Ω → WithTop ℕ, stoppedValue (-Y) σ = -stoppedValue Y σ := fun σ ↦ by
    ext ω
    simp [stoppedValue]
  simp only [hstop, Pi.neg_apply, integral_neg, neg_le_neg_iff] at hmono
  exact hmono

/-- **Bounded Optional Sampling (Submartingale Conditional Expectation)**: for a discrete-time
real-valued submartingale `X` and stopping times `τ ≤ π` bounded above by `N`,
`stoppedValue X τ ≤ᵐ[μ] μ[stoppedValue X π | hτ.measurableSpace]`. -/
theorem submartingale_stoppedValue_ae_le_condExp
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {τ π : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π)
    (hle : τ ≤ π) {N : ℕ} (hbdd : ∀ ω, π ω ≤ N) :
    stoppedValue X τ ≤ᵐ[μ] μ[stoppedValue X π | hτ.measurableSpace] := by
  classical
  -- Step 1: Establish integrability and `hτ.measurableSpace`-measurability for the trimmed measure.
  have hτ_bdd : ∀ ω, τ ω ≤ N := fun ω ↦ (hle ω).trans (hbdd ω)
  have hτ_int : Integrable (stoppedValue X τ) μ := hX.integrable_stoppedValue hτ hτ_bdd
  have hπ_int : Integrable (stoppedValue X π) μ := hX.integrable_stoppedValue hπ hbdd
  have hτ_sm : StronglyMeasurable[hτ.measurableSpace] (stoppedValue X τ) :=
    (measurable_stoppedValue
      hX.stronglyAdapted.isStronglyProgressive_of_discrete hτ).stronglyMeasurable
  have hce_sm : StronglyMeasurable[hτ.measurableSpace]
      (μ[stoppedValue X π | hτ.measurableSpace]) := stronglyMeasurable_condExp
  have hce_int : Integrable (μ[stoppedValue X π | hτ.measurableSpace]) μ := integrable_condExp
  have h0τ : ℱ 0 ≤ hτ.measurableSpace := by
    rw [← IsStoppingTime.measurableSpace_const ℱ 0]
    exact (isStoppingTime_const ℱ 0).measurableSpace_mono hτ fun ω ↦ by
      cases h : τ ω with
      | top => exact le_top
      | coe n => exact WithTop.coe_le_coe.mpr (Nat.zero_le n)
  have : SigmaFinite (μ.trim hτ.measurableSpace_le) :=
    sigmaFiniteTrim_mono hτ.measurableSpace_le h0τ
  -- Step 2: Check set integrals over every finite-measure `A ∈ hτ.measurableSpace` via piecewise
  -- stopping times spliced at `N`.
  have hle_trim :
      stoppedValue X τ ≤ᵐ[μ.trim hτ.measurableSpace_le]
        μ[stoppedValue X π | hτ.measurableSpace] := by
    refine ae_le_of_forall_setIntegral_le (hτ_int.trim hτ.measurableSpace_le hτ_sm)
      (hce_int.trim hτ.measurableSpace_le hce_sm) ?_
    intro A hA _
    rw [← setIntegral_trim hτ.measurableSpace_le hτ_sm hA,
      ← setIntegral_trim hτ.measurableSpace_le hce_sm hA,
      setIntegral_condExp hτ.measurableSpace_le hπ_int hA]
    let τA : Ω → WithTop ℕ := A.piecewise τ (fun _ ↦ (N : WithTop ℕ))
    let πA : Ω → WithTop ℕ := A.piecewise π (fun _ ↦ (N : WithTop ℕ))
    have hτA : IsStoppingTime ℱ τA := isStoppingTime_piecewise_const_of_le hτ hτ_bdd hA
    have hAπ : MeasurableSet[hπ.measurableSpace] A := hτ.measurableSpace_mono hπ hle _ hA
    have hπA : IsStoppingTime ℱ πA := isStoppingTime_piecewise_const_of_le hπ hbdd hAπ
    have hleA : τA ≤ πA := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp only [τA, πA, Set.piecewise_eq_of_mem _ _ _ hω]
        exact hle ω
      · simp only [τA, πA, Set.piecewise_eq_of_notMem _ _ _ hω, le_refl]
    have hbddA : ∀ ω, πA ω ≤ N := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simpa [πA, Set.piecewise_eq_of_mem _ _ _ hω] using hbdd ω
      · simp [πA, Set.piecewise_eq_of_notMem _ _ _ hω]
    have hmono := hX.expected_stoppedValue_mono hτA hπA hleA hbddA
    have hdiff : stoppedValue X πA - stoppedValue X τA =
        A.indicator (stoppedValue X π - stoppedValue X τ) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [stoppedValue, τA, πA, Set.piecewise_eq_of_mem _ _ _ hω,
          Set.indicator_of_mem hω]
      · simp [stoppedValue, τA, πA, Set.piecewise_eq_of_notMem _ _ _ hω,
          Set.indicator_of_notMem hω]
    have hsub_int : 0 ≤ ∫ ω in A, (stoppedValue X π ω - stoppedValue X τ ω) ∂μ := by
      rw [← integral_indicator (hτ.measurableSpace_le _ hA)]
      rw [show (fun ω ↦ A.indicator (fun x ↦ stoppedValue X π x - stoppedValue X τ x) ω) =
          stoppedValue X πA - stoppedValue X τA from hdiff.symm]
      change 0 ≤ ∫ ω, (stoppedValue X πA ω - stoppedValue X τA ω) ∂μ
      rw [integral_sub (hX.integrable_stoppedValue hπA hbddA)
        (hX.integrable_stoppedValue hτA fun ω ↦ (hleA ω).trans (hbddA ω))]
      exact sub_nonneg.mpr hmono
    rw [integral_sub hπ_int.integrableOn hτ_int.integrableOn, sub_nonneg] at hsub_int
    exact hsub_int
  -- Step 3: Lift from the trimmed σ-algebra back to `μ`.
  exact ae_le_of_ae_le_trim hle_trim

/-- **Bounded Optional Sampling (Supermartingale Conditional Expectation)**: for a discrete-time
real-valued supermartingale `Y` and stopping times `τ ≤ π` bounded above by `N`,
`μ[stoppedValue Y π | hτ.measurableSpace] ≤ᵐ[μ] stoppedValue Y τ`. -/
theorem supermartingale_condExp_stoppedValue_ae_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    {τ π : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π)
    (hle : τ ≤ π) {N : ℕ} (hbdd : ∀ ω, π ω ≤ N) :
    μ[stoppedValue Y π | hτ.measurableSpace] ≤ᵐ[μ] stoppedValue Y τ := by
  have hneg : Submartingale (-Y) ℱ μ := by
    simpa using hY.smul_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
  have hae := submartingale_stoppedValue_ae_le_condExp hneg hτ hπ hle hbdd
  have hstop : ∀ σ : Ω → WithTop ℕ, stoppedValue (-Y) σ = -stoppedValue Y σ := fun σ ↦ by
    ext ω
    simp [stoppedValue]
  rw [hstop τ, hstop π] at hae
  filter_upwards [hae, condExp_neg (stoppedValue Y π) hτ.measurableSpace (μ := μ)] with ω h1 h2
  change -stoppedValue Y τ ω ≤ μ[-stoppedValue Y π | hτ.measurableSpace] ω at h1
  rw [h2, Pi.neg_apply, neg_le_neg_iff] at h1
  exact h1

/-- **Bounded Optional Sampling (Martingale Expectation)**: for a Banach-valued discrete-time
martingale `M` and stopping times `τ ≤ π` bounded above by `N`,
`∫ ω, stoppedValue M τ ω ∂μ = ∫ ω, stoppedValue M π ω ∂μ`. -/
theorem martingale_integral_stoppedValue_eq
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {τ π : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π)
    (hle : τ ≤ π) {N : ℕ} (hbdd : ∀ ω, π ω ≤ N) :
    ∫ ω, stoppedValue M τ ω ∂μ = ∫ ω, stoppedValue M π ω ∂μ := by
  rw [integral_congr_ae (hM.stoppedValue_ae_eq_condExp_of_le hπ hτ hle hbdd),
    integral_condExp hτ.measurableSpace_le]

end BoundedOptionalSampling

/-! ### 2. Doob's Weak `(1, 1)` Maximal Inequalities and Ville's Bound -/

section WeakMaximalInequalities

private lemma partialSups_eq_sup'_range_nat {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    partialSups X N ω =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k ↦ X k ω := by
  rw [Pi.partialSups_apply, partialSups_eq_sup'_range]

private lemma stronglyAdapted_partialSups
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (N : ℕ) :
    StronglyMeasurable[ℱ N] (partialSups X N) := by
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (p := fun g ↦ StronglyMeasurable[ℱ N] g)
    (fun _ hf _ hg ↦ let _ := ℱ N; hf.sup hg)
    (fun k hk ↦ (hX k).mono (ℱ.mono (Finset.mem_Iic.mp hk)))

private lemma mul_measure_le_ofReal_of_mul_measureReal_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : Set Ω} {ε : ℝ≥0} {R : ℝ} (hreal : (ε : ℝ) * μ.real s ≤ R) :
    (ε : ℝ≥0∞) * μ s ≤ ENNReal.ofReal R := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
    ← ENNReal.ofReal_mul ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Event-Refined Doob Weak `(1, 1)` Maximal Inequality (General Submartingale)**: for an
arbitrary (not necessarily nonnegative) discrete-time submartingale `X` on a finite measure space
and any threshold `ε : ℝ`,
`ε * μ.real {ω | ε ≤ partialSups X N ω} ≤ ∫ ω in {ω | ε ≤ partialSups X N ω}, X N ω ∂μ`. -/
theorem submartingale_weak_maximal_setIntegral_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    (N : ℕ) (ε : ℝ) :
    ε * μ.real {ω | ε ≤ partialSups X N ω} ≤
      ∫ ω in {ω | ε ≤ partialSups X N ω}, X N ω ∂μ := by
  -- Step 1: First hitting time `τ` of `[ε, ∞)` up to horizon `N`, truncated at `N`.
  let E : Set Ω := {ω | ε ≤ partialSups X N ω}
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn X {y : ℝ | ε ≤ y} 0 N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hX.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτ_le : ∀ ω, τ ω ≤ N := fun ω ↦ WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      ((stronglyAdapted_partialSups hX.stronglyAdapted N).mono (ℱ.le N)).measurable
  have hstop_ge : ∀ ω ∈ E, ε ≤ stoppedValue X τ ω := by
    intro ω hω
    change ε ≤ partialSups X N ω at hω
    rw [partialSups_eq_sup'_range_nat, Finset.le_sup'_iff] at hω
    obtain ⟨k, hk, hxk⟩ := hω
    exact stoppedValue_hittingBtwn_mem (s := {y : ℝ | ε ≤ y})
      ⟨k, ⟨Nat.zero_le k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, hxk⟩
  have hstop_out : ∀ ω ∉ E, stoppedValue X τ ω = X N ω := by
    intro ω hω
    have hnot : ¬ (ε ≤ partialSups X N ω) := hω
    have hhit : hittingBtwn X {y : ℝ | ε ≤ y} 0 N ω = N := by
      simp only [hittingBtwn, Set.mem_ofPred_eq, ite_eq_right_iff, forall_exists_index, and_imp]
      intro m hm hεm
      exfalso
      apply hnot
      rw [partialSups_eq_sup'_range_nat, Finset.le_sup'_iff]
      exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm.2), hεm⟩
    simp only [stoppedValue, τ, hhit]
    rfl
  -- Step 2: Compare `𝔼[X_τ] ≤ 𝔼[X_N]` via optional stopping and cancel `Eᶜ`.
  have hopt := hX.expected_stoppedValue_mono hτ (isStoppingTime_const ℱ N)
    hτ_le (fun _ ↦ le_rfl)
  rw [stoppedValue_const] at hopt
  have hτ_int : Integrable (stoppedValue X τ) μ := hX.integrable_stoppedValue hτ hτ_le
  have hN_int : Integrable (X N) μ := hX.integrable N
  have hind_eq : (fun ω ↦ E.indicator (fun a ↦ stoppedValue X τ a - X N a) ω) =
      fun ω ↦ stoppedValue X τ ω - X N ω := by
    ext ω
    by_cases hω : ω ∈ E
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω, hstop_out ω hω]
  have hset_le : ∫ ω in E, stoppedValue X τ ω ∂μ ≤ ∫ ω in E, X N ω ∂μ := by
    rw [← sub_nonpos, ← integral_sub hτ_int.integrableOn hN_int.integrableOn,
      ← integral_indicator hE_meas, hind_eq, integral_sub hτ_int hN_int, sub_nonpos]
    exact hopt
  -- Step 3: Bound the stopped integral below on `E` by `ε * μ.real E`.
  have hconst_le : ε * μ.real E ≤ ∫ ω in E, stoppedValue X τ ω ∂μ := by
    have h1 : ε * μ.real E = ∫ _ in E, ε ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    exact setIntegral_mono_on (integrable_const ε).integrableOn hτ_int.integrableOn hE_meas
      hstop_ge
  exact hconst_le.trans hset_le

/-- **Doob Weak `(1, 1)` Maximal Inequality (General Submartingale)**: for an arbitrary (not
necessarily nonnegative) discrete-time submartingale `X` on a finite measure space and any `ε : ℝ`,
`ε * μ.real {ω | ε ≤ partialSups X N ω} ≤ ∫ ω, (X N ω)⁺ ∂μ`. -/
theorem submartingale_weak_maximal_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    (N : ℕ) (ε : ℝ) :
    ε * μ.real {ω | ε ≤ partialSups X N ω} ≤ ∫ ω, (X N ω)⁺ ∂μ := by
  refine (submartingale_weak_maximal_setIntegral_le hX N ε).trans ?_
  have hpos_int : Integrable (fun ω ↦ (X N ω)⁺) μ := Integrable.pos_part (hX.integrable N)
  calc
    ∫ ω in {ω | ε ≤ partialSups X N ω}, X N ω ∂μ
      ≤ ∫ ω in {ω | ε ≤ partialSups X N ω}, (X N ω)⁺ ∂μ :=
        setIntegral_mono (hX.integrable N).integrableOn hpos_int.integrableOn
          fun ω ↦ le_posPart (X N ω)
    _ ≤ ∫ ω, (X N ω)⁺ ∂μ :=
        setIntegral_le_integral hpos_int (ae_of_all _ fun ω ↦ posPart_nonneg (X N ω))

/-- **Doob Weak `(1, 1)` Maximal Inequality (`ℝ≥0∞` Form)**: for a discrete-time submartingale `X`
on a finite measure space and `ε : ℝ≥0`,
`(ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups X N ω} ≤ ENNReal.ofReal (∫ ω, (X N ω)⁺ ∂μ)`. -/
theorem submartingale_weak_maximal_ennreal_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    (N : ℕ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups X N ω} ≤
      ENNReal.ofReal (∫ ω, (X N ω)⁺ ∂μ) :=
  mul_measure_le_ofReal_of_mul_measureReal_le (submartingale_weak_maximal_le hX N (ε : ℝ))

/-- **Doob Weak `(1, 1)` Maximal Inequality (Banach-Valued Martingale)**: for a Banach-valued
martingale `M` on a finite measure space and any `ε : ℝ`,
`ε * μ.real {ω | ε ≤ partialSups (fun k ω ↦ ‖M k ω‖) N ω} ≤ ∫ ω, ‖M N ω‖ ∂μ`. -/
theorem martingale_norm_weak_maximal_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    (N : ℕ) (ε : ℝ) :
    ε * μ.real {ω | ε ≤ partialSups (fun k ω ↦ ‖M k ω‖) N ω} ≤ ∫ ω, ‖M N ω‖ ∂μ := by
  have hbound := submartingale_weak_maximal_le hM.norm N ε
  simpa only [posPart_eq_self.mpr (norm_nonneg (M N _))] using hbound

/-- **Doob Weak `(1, 1)` Maximal Inequality (Real Martingale)**: for a real-valued martingale `M`
on a finite measure space and any `ε : ℝ`,
`ε * μ.real {ω | ε ≤ partialSups (fun k ω ↦ |M k ω|) N ω} ≤ ∫ ω, |M N ω| ∂μ`. -/
theorem martingale_weak_maximal_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (N : ℕ) (ε : ℝ) :
    ε * μ.real {ω | ε ≤ partialSups (fun k ω ↦ |M k ω|) N ω} ≤ ∫ ω, |M N ω| ∂μ :=
  martingale_norm_weak_maximal_le hM N ε

/-- **Doob Weak `(1, 1)` Maximal Inequality (Real Martingale, `ℝ≥0∞` Form)**: for a real-valued
martingale `M` on a finite measure space and `ε : ℝ≥0`,
`(ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups (fun k ω ↦ |M k ω|) N ω} ≤
ENNReal.ofReal (∫ ω, |M N ω| ∂μ)`. -/
theorem martingale_weak_maximal_ennreal_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (N : ℕ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups (fun k ω ↦ |M k ω|) N ω} ≤
      ENNReal.ofReal (∫ ω, |M N ω| ∂μ) :=
  mul_measure_le_ofReal_of_mul_measureReal_le (martingale_weak_maximal_le hM N (ε : ℝ))

/-- **Ville's Maximal Inequality (Finite Horizon)**: for an a.e.-nonnegative discrete-time
supermartingale `Y` on a finite measure space and any `ε : ℝ`,
`ε * μ.real {ω | ε ≤ partialSups Y N ω} ≤ ∫ ω, Y 0 ω ∂μ`. -/
theorem supermartingale_ville_maximal_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (hnn : ∀ k, 0 ≤ᵐ[μ] Y k) (N : ℕ) (ε : ℝ) :
    ε * μ.real {ω | ε ≤ partialSups Y N ω} ≤ ∫ ω, Y 0 ω ∂μ := by
  let E : Set Ω := {ω | ε ≤ partialSups Y N ω}
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn Y {y : ℝ | ε ≤ y} 0 N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hY.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have h0_le : (fun _ : Ω ↦ (0 : WithTop ℕ)) ≤ τ :=
    fun ω ↦ WithTop.coe_le_coe.mpr (Nat.zero_le _)
  have hτ_le : ∀ ω, τ ω ≤ N := fun ω ↦ WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      ((stronglyAdapted_partialSups hY.stronglyAdapted N).mono (ℱ.le N)).measurable
  have hopt := supermartingale_integral_stoppedValue_antitone hY
    (isStoppingTime_const ℱ 0) hτ h0_le hτ_le
  rw [stoppedValue_const] at hopt
  have hneg : Submartingale (-Y) ℱ μ := by
    simpa using hY.smul_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
  have hτ_int : Integrable (stoppedValue Y τ) μ := by
    simpa [stoppedValue] using (hneg.integrable_stoppedValue hτ hτ_le).neg
  have hind_le : E.indicator (fun _ ↦ ε) ≤ᵐ[μ] stoppedValue Y τ := by
    filter_upwards [ae_all_iff.mpr hnn] with ω hω_nn
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      change ε ≤ partialSups Y N ω at hω
      rw [partialSups_eq_sup'_range_nat, Finset.le_sup'_iff] at hω
      obtain ⟨k, hk, hxk⟩ := hω
      exact stoppedValue_hittingBtwn_mem (s := {y : ℝ | ε ≤ y})
        ⟨k, ⟨Nat.zero_le k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, hxk⟩
    · rw [Set.indicator_of_notMem hω]
      exact hω_nn (hittingBtwn Y {y : ℝ | ε ≤ y} 0 N ω)
  have h1 : ε * μ.real E = ∫ ω, E.indicator (fun _ ↦ ε) ω ∂μ := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
  rw [h1]
  exact (integral_mono_ae ((integrable_const ε).indicator hE_meas) hτ_int hind_le).trans hopt

/-- **Ville's Maximal Inequality (`ℝ≥0∞` Form)**: for an a.e.-nonnegative discrete-time
supermartingale `Y` on a finite measure space and `ε : ℝ≥0`,
`(ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups Y N ω} ≤ ENNReal.ofReal (∫ ω, Y 0 ω ∂μ)`. -/
theorem supermartingale_ville_maximal_ennreal_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (hnn : ∀ k, 0 ≤ᵐ[μ] Y k) (N : ℕ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups Y N ω} ≤
      ENNReal.ofReal (∫ ω, Y 0 ω ∂μ) :=
  mul_measure_le_ofReal_of_mul_measureReal_le (supermartingale_ville_maximal_le hY hnn N (ε : ℝ))

/-- **Ville's Maximal Inequality (Infinite Horizon)**: for an a.e.-nonnegative discrete-time
supermartingale `Y` on a finite measure space and any `ε : ℝ`,
`ε * μ.real {ω | ∃ k : ℕ, ε ≤ Y k ω} ≤ ∫ ω, Y 0 ω ∂μ`. -/
theorem supermartingale_ville_iUnion_maximal_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (hnn : ∀ k, 0 ≤ᵐ[μ] Y k) (ε : ℝ) :
    ε * μ.real {ω | ∃ k : ℕ, ε ≤ Y k ω} ≤ ∫ ω, Y 0 ω ∂μ := by
  let E : ℕ → Set Ω := fun N ↦ {ω | ε ≤ partialSups Y N ω}
  have hmono : Monotone E := fun m n hmn ω (hω : ε ≤ partialSups Y m ω) ↦
    hω.trans (partialSups_monotone Y hmn ω)
  have hunion : {ω | ∃ k : ℕ, ε ≤ Y k ω} = ⋃ N : ℕ, E N := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.trans (le_partialSups Y k ω)⟩
    · rintro ⟨N, hN⟩
      rw [partialSups_eq_sup'_range_nat, Finset.le_sup'_iff] at hN
      obtain ⟨k, _, hk⟩ := hN
      exact ⟨k, hk⟩
  rw [hunion]
  have htend : Tendsto (fun N ↦ ε * μ.real (E N)) atTop (𝓝 (ε * μ.real (⋃ N : ℕ, E N))) := by
    refine Tendsto.const_mul ε ?_
    simp only [Measure.real_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hmono)
  exact le_of_tendsto htend (Eventually.of_forall fun N ↦
    supermartingale_ville_maximal_le hY hnn N ε)

end WeakMaximalInequalities

/-! ### 3. Doob's `L^p` (`p > 1`) Maximal Bochner-Norm Bounds -/

section DoobLpMaximal

private lemma rpow_inv_le_mul_of_integral_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Ω → ℝ} {p : ℝ}
    (hp : 1 < p) (hU_nn : 0 ≤ᵐ[μ] U) (hV_nn : 0 ≤ᵐ[μ] V)
    (hint : ∫ ω, U ω ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, V ω ^ p ∂μ) :
    (∫ ω, U ω ^ p ∂μ) ^ (1 / p) ≤ (p / (p - 1)) * (∫ ω, V ω ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hconst_nn : 0 ≤ p / (p - 1) := div_nonneg hp0.le hp1.le
  have hlhs_nn : 0 ≤ ∫ ω, U ω ^ p ∂μ :=
    integral_nonneg_of_ae (hU_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)
  have hrhs_nn : 0 ≤ ∫ ω, V ω ^ p ∂μ :=
    integral_nonneg_of_ae (hV_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)
  calc
    (∫ ω, U ω ^ p ∂μ) ^ (1 / p)
      ≤ ((p / (p - 1)) ^ p * ∫ ω, V ω ^ p ∂μ) ^ (1 / p) :=
        Real.rpow_le_rpow hlhs_nn hint (one_div_nonneg.mpr hp0.le)
    _ = ((p / (p - 1)) ^ p) ^ (1 / p) * (∫ ω, V ω ^ p ∂μ) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg hconst_nn p) hrhs_nn
    _ = (p / (p - 1)) * (∫ ω, V ω ^ p ∂μ) ^ (1 / p) := by
        rw [← Real.rpow_mul hconst_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Doob's `L^p` Maximal Bochner-Norm Inequality (Submartingale)**: for a discrete-time
submartingale `X` on a finite measure space that is a.e.-nonnegative at time `N` and `1 < p`,
`(∫ ω, partialSups X N ω ^ p ∂μ) ^ (1 / p) ≤ (p / (p - 1)) * (∫ ω, X N ω ^ p ∂μ) ^ (1 / p)`. -/
theorem submartingale_doob_lp_rpow_norm_le
    {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {ℱ : Filtration ι m0} {X : ι → Ω → ℝ} {p : ℝ}
    (hX : Submartingale X ℱ μ) {N : ι} (hnn : 0 ≤ᵐ[μ] X N) (hp : 1 < p)
    (hN : MemLp (X N) (ENNReal.ofReal p) μ) :
    (∫ ω, partialSups X N ω ^ p ∂μ) ^ (1 / p) ≤
      (p / (p - 1)) * (∫ ω, X N ω ^ p ∂μ) ^ (1 / p) :=
  rpow_inv_le_mul_of_integral_rpow_le hp
    (hnn.mono fun ω hω ↦ hω.trans (le_partialSups X N ω)) hnn
    (hX.integral_rpow_partialSups_le hnn hp hN)

/-- **Doob's `L^p` Maximal Bochner-Norm Inequality (Banach-Valued Martingale)**: for a
Banach-valued martingale `M` on a finite measure space and `1 < p`,
`(∫ ω, partialSups (fun k ω ↦ ‖M k ω‖) N ω ^ p ∂μ) ^ (1 / p) ≤
(p / (p - 1)) * (∫ ω, ‖M N ω‖ ^ p ∂μ) ^ (1 / p)`. -/
theorem martingale_norm_doob_lp_rpow_norm_le
    {Ω E ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {ℱ : Filtration ι m0} {M : ι → Ω → E} {p : ℝ}
    (hM : Martingale M ℱ μ) (hp : 1 < p) (N : ι) (hN : MemLp (M N) (ENNReal.ofReal p) μ) :
    (∫ ω, partialSups (fun k ω ↦ ‖M k ω‖) N ω ^ p ∂μ) ^ (1 / p) ≤
      (p / (p - 1)) * (∫ ω, ‖M N ω‖ ^ p ∂μ) ^ (1 / p) :=
  submartingale_doob_lp_rpow_norm_le hM.norm (ae_of_all _ fun _ ↦ norm_nonneg _) hp hN.norm

/-- **Doob's `L^p` Maximal Bochner-Norm Inequality (Real Martingale)**: for a real-valued
martingale `M` on a finite measure space and `1 < p`,
`(∫ ω, partialSups (fun k ω ↦ |M k ω|) N ω ^ p ∂μ) ^ (1 / p) ≤
(p / (p - 1)) * (∫ ω, |M N ω| ^ p ∂μ) ^ (1 / p)`. -/
theorem martingale_doob_lp_rpow_norm_le
    {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {ℱ : Filtration ι m0} {M : ι → Ω → ℝ} {p : ℝ}
    (hM : Martingale M ℱ μ) (hp : 1 < p) (N : ι) (hN : MemLp (M N) (ENNReal.ofReal p) μ) :
    (∫ ω, partialSups (fun k ω ↦ |M k ω|) N ω ^ p ∂μ) ^ (1 / p) ≤
      (p / (p - 1)) * (∫ ω, |M N ω| ^ p ∂μ) ^ (1 / p) :=
  martingale_norm_doob_lp_rpow_norm_le hM hp N hN

end DoobLpMaximal

/-! ### 4. Supermartingale Upcrossing Inequality and `L¹⁺`-Bounded Convergence -/

section UpcrossingsAndConvergence

private lemma sum_range_upcrossingStrat_mul_sub
    {Ω : Type*} (a b : ℝ) (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range N, upcrossingStrat a b f N k ω * (f (k + 1) - f k) ω =
      ∑ k ∈ Finset.range N,
        (stoppedValue f (fun ω ↦ (upperCrossingTime a b f N (k + 1) ω : ℕ)) ω -
          stoppedValue f (fun ω ↦ (lowerCrossingTime a b f N k ω : ℕ)) ω) := by
  simp_rw [upcrossingStrat, Finset.sum_mul,
    ← Set.indicator_mul_left _ _ (fun x ↦ (f (x + 1) - f x) ω),
    Pi.one_apply, Pi.sub_apply, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_indicator_eq_sum_filter,
    show Finset.filter (fun i ↦ i ∈ Set.Ico (lowerCrossingTime a b f N k ω)
      (upperCrossingTime a b f N (k + 1) ω)) (Finset.range N) =
      Finset.Ico (lowerCrossingTime a b f N k ω) (upperCrossingTime a b f N (k + 1) ω) by
      ext i
      simp only [Set.mem_Ico, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h.2 upperCrossingTime_le, h⟩⟩,
    Finset.sum_Ico_eq_add_neg _ lowerCrossingTime_le_upperCrossingTime_succ,
    Finset.sum_range_sub fun n ↦ f n ω, Finset.sum_range_sub fun n ↦ f n ω, neg_sub,
    sub_add_sub_cancel]
  rfl

private lemma mul_upcrossingsBefore_sub_posPart_le
    {Ω : Type*} {a b : ℝ} (hab : a < b) (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (b - a) * (upcrossingsBefore a b f N ω : ℝ) - (a - f N ω)⁺ ≤
      ∑ k ∈ Finset.range N, upcrossingStrat a b f N k ω * (f (k + 1) - f k) ω := by
  by_cases hN : N = 0
  · subst hN
    simp [posPart_nonneg]
  rw [sum_range_upcrossingStrat_mul_sub]
  set U := upcrossingsBefore a b f N ω
  have hU_le : U ≤ N := upcrossingsBefore_le f ω hab
  -- Step 1: Each completed upcrossing `k < U` contributes at least `b - a`.
  have hhead : (b - a) * (U : ℝ) ≤
      ∑ k ∈ Finset.range U,
        (stoppedValue f (fun ω ↦ (upperCrossingTime a b f N (k + 1) ω : ℕ)) ω -
          stoppedValue f (fun ω ↦ (lowerCrossingTime a b f N k ω : ℕ)) ω) := by
    calc
      (b - a) * (U : ℝ) = ∑ _k ∈ Finset.range U, (b - a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.range U,
          (stoppedValue f (fun ω ↦ (upperCrossingTime a b f N (k + 1) ω : ℕ)) ω -
            stoppedValue f (fun ω ↦ (lowerCrossingTime a b f N k ω : ℕ)) ω) := by
        gcongr ∑ k ∈ _, ?_ with i hi
        exact le_sub_of_le_upcrossingsBefore (zero_lt_iff.2 hN) hab (Finset.mem_range.mp hi)
  -- Step 2: Any final incomplete crossing at `k = U` is bounded below by `-(a - f N ω)⁺`.
  have htail : -(a - f N ω)⁺ ≤
      ∑ k ∈ Finset.range N \ Finset.range U,
        (stoppedValue f (fun ω ↦ (upperCrossingTime a b f N (k + 1) ω : ℕ)) ω -
          stoppedValue f (fun ω ↦ (lowerCrossingTime a b f N k ω : ℕ)) ω) := by
    by_cases hUN : U = N
    · rw [hUN, sdiff_self, Finset.bot_eq_empty, Finset.sum_empty, neg_nonpos]
      exact posPart_nonneg _
    · have hU_lt : U < N := lt_of_le_of_ne hU_le hUN
      have hU_mem : U ∈ Finset.range N \ Finset.range U :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hU_lt, Finset.notMem_range_self⟩
      rw [← Finset.add_sum_erase _ _ hU_mem]
      have hzero : ∑ k ∈ (Finset.range N \ Finset.range U).erase U,
          (stoppedValue f (fun ω ↦ (upperCrossingTime a b f N (k + 1) ω : ℕ)) ω -
            stoppedValue f (fun ω ↦ (lowerCrossingTime a b f N k ω : ℕ)) ω) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_ne : i ≠ U := Finset.ne_of_mem_erase hi
        have hi_nlt : ¬ i < U := fun hlt ↦
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).2 (Finset.mem_range.mpr hlt)
        exact sub_eq_zero_of_upcrossingsBefore_lt hab (lt_of_le_of_ne (not_lt.mp hi_nlt) hi_ne.symm)
      rw [hzero, add_zero]
      simp only [stoppedValue]
      rw [upperCrossingTime_eq_of_upcrossingsBefore_lt hab (Nat.lt_succ_self U)]
      by_cases heq : lowerCrossingTime a b f N U ω = N
      · rw [heq, sub_self, neg_nonpos]
        exact posPart_nonneg _
      · have hlow := stoppedValue_lowerCrossingTime heq
        have huntop : (↑N : WithTop ℕ).untopA = N := rfl
        simp only [stoppedValue, huntop] at hlow ⊢
        have hpos_ge : a - f N ω ≤ (a - f N ω)⁺ := le_posPart (a - f N ω)
        linarith
  have hsplit := Finset.sum_sdiff (f := fun k ↦
      stoppedValue f (fun ω ↦ (upperCrossingTime a b f N (k + 1) ω : ℕ)) ω -
        stoppedValue f (fun ω ↦ (lowerCrossingTime a b f N k ω : ℕ)) ω)
    (Finset.range_subset_range.mpr hU_le)
  linarith

/-- **Doob's Upcrossing Inequality (Supermartingale)**: for a discrete-time real-valued
supermartingale `Y` on a finite measure space and any `a b : ℝ`, `N : ℕ`,
`(b - a) * ∫ ω, (upcrossingsBefore a b Y N ω : ℝ) ∂μ ≤ ∫ ω, (a - Y N ω)⁺ ∂μ`. -/
theorem supermartingale_upcrossing_expectation_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (a b : ℝ) (N : ℕ) :
    (b - a) * ∫ ω, (upcrossingsBefore a b Y N ω : ℝ) ∂μ ≤
      ∫ ω, (a - Y N ω)⁺ ∂μ := by
  by_cases hab : a < b
  · have hneg : Submartingale (-Y) ℱ μ := by
      simpa using hY.smul_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
    have hsub := hneg.sum_mul_sub (ξ := upcrossingStrat a b Y N)
      hY.stronglyAdapted.upcrossingStrat (fun _ _ ↦ upcrossingStrat_le_one)
      (fun _ _ ↦ upcrossingStrat_nonneg)
    have hS0 : (fun ω ↦ ∑ k ∈ Finset.range 0,
        upcrossingStrat a b Y N k ω * ((-Y) (k + 1) ω - (-Y) k ω)) = 0 := by ext ω; simp
    have hS_nonneg : 0 ≤ ∫ ω, ∑ k ∈ Finset.range N,
        upcrossingStrat a b Y N k ω * ((-Y) (k + 1) ω - (-Y) k ω) ∂μ := by
      simpa [hS0] using hsub.setIntegral_le (Nat.zero_le N) MeasurableSet.univ
    have hS_neg : (fun ω ↦ ∑ k ∈ Finset.range N,
        upcrossingStrat a b Y N k ω * (Y (k + 1) ω - Y k ω)) =
        fun ω ↦ -(∑ k ∈ Finset.range N,
          upcrossingStrat a b Y N k ω * ((-Y) (k + 1) ω - (-Y) k ω)) := by
      ext ω; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [Pi.neg_apply]; ring
    have hS_sub_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range N,
        upcrossingStrat a b Y N k ω * ((-Y) (k + 1) ω - (-Y) k ω)) μ := by
      have heq : (fun ω ↦ ∑ k ∈ Finset.range N,
          upcrossingStrat a b Y N k ω * ((-Y) (k + 1) ω - (-Y) k ω)) =
          ∑ k ∈ Finset.range N, upcrossingStrat a b Y N k * ((-Y) (k + 1) - (-Y) k) := by
        ext ω; simp
      rw [heq]; exact hsub.integrable N
    have hS_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range N,
        upcrossingStrat a b Y N k ω * (Y (k + 1) ω - Y k ω)) μ := by
      rw [hS_neg]; exact hS_sub_int.neg
    have hS_nonpos : ∫ ω, ∑ k ∈ Finset.range N,
        upcrossingStrat a b Y N k ω * (Y (k + 1) ω - Y k ω) ∂μ ≤ 0 := by
      rw [hS_neg, integral_neg, neg_nonpos]; exact hS_nonneg
    have hpos_int : Integrable (fun ω ↦ (a - Y N ω)⁺) μ :=
      Integrable.pos_part ((integrable_const a).sub (hY.integrable N))
    have hup_int : Integrable (fun ω ↦ (b - a) * (upcrossingsBefore a b Y N ω : ℝ)) μ :=
      (hY.stronglyAdapted.integrable_upcrossingsBefore hab).const_mul (b - a)
    have hint_le := integral_mono (hup_int.sub hpos_int) hS_int
      (mul_upcrossingsBefore_sub_posPart_le hab Y N)
    dsimp only [Pi.sub_apply] at hint_le
    rw [integral_sub hup_int hpos_int, integral_const_mul] at hint_le
    linarith
  · have hab' : b - a ≤ 0 := sub_nonpos.mpr (not_lt.mp hab)
    exact (mul_nonpos_of_nonpos_of_nonneg hab'
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)).trans
      (integral_nonneg fun _ ↦ posPart_nonneg _)

private lemma submartingale_iSup_eLpNorm_one_lt_top_of_bdd_pos
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {C : ℝ} (hbdd : ∀ n, ∫ ω, (X n ω)⁺ ∂μ ≤ C) :
    ⨆ n, eLpNorm (X n) 1 μ < ∞ := by
  let R : ℝ≥0 := Real.toNNReal (2 * C - ∫ ω, X 0 ω ∂μ)
  refine lt_of_le_of_lt (iSup_le (a := (R : ℝ≥0∞)) fun n ↦ ?_) ENNReal.coe_lt_top
  have hpos_int : Integrable (fun ω ↦ (X n ω)⁺) μ := Integrable.pos_part (hX.integrable n)
  have habs_eq : (fun ω ↦ |X n ω|) = fun ω ↦ 2 * (X n ω)⁺ - X n ω := by
    ext ω; by_cases h : 0 ≤ X n ω
    · rw [abs_of_nonneg h, posPart_eq_self.mpr h]; ring
    · have hlt : X n ω < 0 := not_le.mp h; rw [abs_of_neg hlt, posPart_eq_zero.mpr hlt.le]; ring
  have hX0_le : ∫ ω, X 0 ω ∂μ ≤ ∫ ω, X n ω ∂μ := by
    simpa using hX.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  have habs_int : ∫ ω, |X n ω| ∂μ ≤ max (2 * C - ∫ ω, X 0 ω ∂μ) 0 := by
    rw [habs_eq, integral_sub (hpos_int.const_mul 2) (hX.integrable n), integral_const_mul]
    linarith [hbdd n, le_max_left (2 * C - ∫ ω, X 0 ω ∂μ) 0]
  rw [eLpNorm_one_eq_lintegral_eNorm (hX.integrable n).aestronglyMeasurable]
  have hnorm_eq : (∫⁻ ω, ‖X n ω‖ₑ ∂μ) = ENNReal.ofReal (∫ ω, |X n ω| ∂μ) := by
    simpa [Real.norm_eq_abs] using
      (ofReal_integral_norm_eq_lintegral_eNorm (hX.integrable n)).symm
  have hofreal_eq : ENNReal.ofReal (max (2 * C - ∫ ω, X 0 ω ∂μ) 0) = (R : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (le_max_right _ _)]; rfl
  rw [hnorm_eq, ← hofreal_eq]
  exact ENNReal.ofReal_le_ofReal habs_int

/-- **Doob's `L¹⁺`-Bounded Submartingale Convergence Theorem**: if a discrete-time real-valued
submartingale `X` on a finite measure space satisfies `∀ n, ∫ ω, (X n ω)⁺ ∂μ ≤ C`, then `X`
converges `μ`-almost everywhere to a finite real limit. -/
theorem submartingale_ae_tendsto_of_bdd_pos
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {C : ℝ} (hbdd : ∀ n, ∫ ω, (X n ω)⁺ ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) :=
  hX.exists_ae_tendsto_of_bdd (submartingale_iSup_eLpNorm_one_lt_top_of_bdd_pos hX hbdd)

/-- **Doob's `L¹⁺`-Bounded Submartingale Convergence to `limitProcess`**: if a discrete-time
real-valued submartingale `X` on a finite measure space satisfies `∀ n, ∫ ω, (X n ω)⁺ ∂μ ≤ C`,
then `X n ω → ℱ.limitProcess X μ ω` `μ`-almost everywhere. -/
theorem submartingale_ae_tendsto_limitProcess_of_bdd_pos
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {C : ℝ} (hbdd : ∀ n, ∫ ω, (X n ω)⁺ ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) :=
  hX.ae_tendsto_limitProcess (submartingale_iSup_eLpNorm_one_lt_top_of_bdd_pos hX hbdd)

/-- **Doob's `L¹⁻`-Bounded Supermartingale Convergence Theorem**: if a discrete-time real-valued
supermartingale `Y` on a finite measure space satisfies `∀ n, ∫ ω, (Y n ω)⁻ ∂μ ≤ C`, then `Y`
converges `μ`-almost everywhere to a finite real limit. -/
theorem supermartingale_ae_tendsto_of_bdd_neg
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    {C : ℝ} (hbdd : ∀ n, ∫ ω, (Y n ω)⁻ ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 c) := by
  have hneg : Submartingale (-Y) ℱ μ := by simpa using hY.smul_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
  filter_upwards [submartingale_ae_tendsto_of_bdd_pos hneg fun n ↦ by
    simpa [posPart_neg] using hbdd n] with ω ⟨c, hc⟩
  exact ⟨-c, by simpa using hc.neg⟩

/-- **Doob's Nonnegative Supermartingale Convergence Theorem**: any a.e.-nonnegative discrete-time
real-valued supermartingale `Y` on a finite measure space converges `μ`-almost everywhere to a
finite real limit. -/
theorem supermartingale_ae_tendsto_of_nonneg
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (hnn : ∀ n, 0 ≤ᵐ[μ] Y n) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 c) := by
  refine supermartingale_ae_tendsto_of_bdd_neg hY (C := 0) fun n ↦ ?_
  rw [integral_congr_ae ((hnn n).mono fun ω hω ↦ negPart_eq_zero.mpr hω)]
  simp

end UpcrossingsAndConvergence

/-! ### 5. Non-Vacuity Example -/

section Witnesses

-- Non-vacuity witness on `Bool` under the fair Bernoulli measure and `fairCoinFiltration`:
-- `fairCoinWalk` is a nontrivial martingale satisfying exact optional stopping invariance, the
-- Doob `L²` maximal Bochner-norm bound, and the supermartingale upcrossing bound on `[-1, 1]`.
example :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 1 true ≠ M 1 false ∧
        (∀ τ π : Bool → WithTop ℕ, IsStoppingTime ℱ τ → IsStoppingTime ℱ π →
          τ ≤ π → (∀ b, π b ≤ 1) →
          ∫ b, stoppedValue M τ b ∂μ = ∫ b, stoppedValue M π b ∂μ) ∧
        (∫ b, partialSups (fun k b ↦ |M k b|) 1 b ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
          2 * (∫ b, |M 1 b| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ∧
        2 * ∫ b, (upcrossingsBefore (-1) 1 (-M) 1 b : ℝ) ∂μ ≤
          ∫ b, (-1 - (-M) 1 b)⁺ ∂μ := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  have hmart : Martingale fairCoinWalk fairCoinFiltration μ := martingale_fairCoinWalk
  have hne : fairCoinWalk 1 true ≠ fairCoinWalk 1 false := by simp [fairCoinWalk_succ]; norm_num
  have hL2 : MemLp (fairCoinWalk 1) (ENNReal.ofReal 2) μ :=
    MemLp.of_bound ((hmart.stronglyAdapted 1).mono (fairCoinFiltration.le 1)).aestronglyMeasurable
      1 (ae_of_all _ fun b ↦ by cases b <;> simp [fairCoinWalk_succ])
  have hdoob := martingale_doob_lp_rpow_norm_le hmart one_lt_two 1 hL2
  rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at hdoob
  have hsup : Supermartingale (-fairCoinWalk) fairCoinFiltration μ := by
    simpa using hmart.submartingale.smul_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
  have hup := supermartingale_upcrossing_expectation_le hsup (-1) 1 1
  rw [show (1 : ℝ) - (-1) = 2 by norm_num] at hup
  exact ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, hmart, hne,
    fun τ π hτ hπ hle hbdd ↦ martingale_integral_stoppedValue_eq hmart hτ hπ hle hbdd, hdoob, hup⟩

end Witnesses

end PaperLib.Probability.Martingale

end
