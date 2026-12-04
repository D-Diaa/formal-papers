module

public import PaperLib.Probability.OptimalStopping.SnellEnvelope
public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Martingale.OptionalSampling
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Process.StoppedValue

/-!
# Extremal Optimal Stopping Rules, Doob Decomposition of the Snell Envelope, and Markovian Bellman

This module extends the finite-horizon discrete-time Snell envelope
`ProbabilityTheory.snellEnvelope` with extremal optimal stopping times, the Doob supermartingale
decomposition of the Snell envelope, the monotone one-step lookahead (OLA) stopping rule, and
the Markovian Bellman dynamic programming reduction.

For a reward process `Z : ℕ → Ω → ℝ`, filtration `ℱ : Filtration ℕ m0`, measure `μ`, and horizon
`N : ℕ`, let `Ũ_k := snellStopped Z ℱ μ N k = snellEnvelope Z ℱ μ N (min k N)`. We construct the
pointwise predictable nondecreasing compensator `A := snellCompensator Z ℱ μ N` and martingale
part `M := snellMartingalePart Z ℱ μ N` satisfying `Ũ = M - A` pointwise and matching Mathlib's
`MeasureTheory.predictablePart` and `MeasureTheory.martingalePart` a.e. We define the minimal and
maximal optimal stopping times `minimalOptStopping` and `maximalOptStopping` on `[n, N]`, prove
that stopping `Ũ` at either yields an `(ℱ, μ)`-martingale, characterize all optimal stopping times
on `[0, N]` via `Z_σ = U_σ` a.e., `τ_min ≤ σ ≤ τ_max` a.e., and the martingale property of
`Ũ_{· ∧ σ}`, prove OLA optimality in the monotone case (`oneStepLookahead`), and prove that for a
filtered Markov chain (`TauCeti.Probability.IsMarkovChain`), the Snell envelope coincides a.e.
with the deterministic Markovian Bellman value function `markovBellmanValue`.

## Main declarations

* `ProbabilityTheory.SnellProphet.snellStopped`, `snellCompensator`, `snellMartingalePart`:
  horizon-stopped Snell envelope and its Doob decomposition `Ũ = M - A`, agreeing a.e. with
  `MeasureTheory.predictablePart` and `MeasureTheory.martingalePart`.
* `ProbabilityTheory.SnellProphet.IsOptimalStopping`, `minimalOptStopping`, `maximalOptStopping`:
  optimality on `[n, N]` and minimal/maximal optimal stopping times.
* `ProbabilityTheory.SnellProphet.snell_stopped_isMartingale_upTo_minOpt`,
  `snell_stopped_isMartingale_upTo_maxOpt`, `isOptimalStopping_iff_between_and_martingale`:
  stopped martingale properties and complete characterization of optimal stopping times on `[0, N]`.
* `ProbabilityTheory.SnellProphet.oneStepLookahead`, `IsMonotoneStoppingProblem`,
  `oneStepLookahead_ae_eq_minimalOptStopping`, `isOptimalStopping_oneStepLookahead`: monotone
  one-step lookahead (OLA) optimality theorem.
* `ProbabilityTheory.SnellProphet.markovBellmanValue`, `markovian_bellman_value_eq_snell`:
  Markovian backward Bellman recursion and a.e. coincidence with the Snell envelope.
* `ProbabilityTheory.SnellProphet.exists_strictly_separated_extremal_optimal_stopping`,
  `exists_isMonotoneStoppingProblem_nonconst`, `exists_not_isMonotoneStoppingProblem`,
  `exists_markovian_bellman_witness`: non-vacuity and sharpness witnesses.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.SnellProphet

private lemma backward_induction {N : ℕ} {P : ℕ → Prop} (hbase : P N)
    (hstep : ∀ m < N, P (m + 1) → P m) {k : ℕ} (hk : k ≤ N) : P k := by
  suffices ∀ d m, m ≤ N → N - m = d → P m from this (N - k) k hk rfl
  intro d
  induction d with
  | zero => intro m _ hsub; exact (by omega : m = N) ▸ hbase
  | succ _ ih => intro m _ hsub; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

private lemma martingale_stoppedProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess f τ) ℱ μ := by
  rw [martingale_iff]
  refine ⟨?_, hf.submartingale.stoppedProcess hτ⟩
  have hsup : Supermartingale (-stoppedProcess (-f) τ) ℱ μ :=
    (hf.neg.submartingale.stoppedProcess hτ).neg
  rwa [show -stoppedProcess (-f) τ = stoppedProcess f τ by ext k ω; simp [stoppedProcess]] at hsup

private lemma martingale_of_succ_condExp {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → Ω → ℝ} (hadp : StronglyAdapted ℱ f) (hint : ∀ k, Integrable (f k) μ)
    (hstep : ∀ k, μ[f (k + 1) | ℱ k] =ᵐ[μ] f k) : Martingale f ℱ μ := by
  refine ⟨hadp, fun i j hij ↦ ?_⟩
  induction j, hij using Nat.le_induction with
  | base =>
    exact ae_of_all μ fun _ ↦ by rw [condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)]
  | succ m him ih =>
    exact ((ℱ.condExp_condExp (f (m + 1)) him).symm.trans (condExp_congr_ae (hstep m))).trans ih

/-! ### Horizon-stopped Snell envelope and Doob supermartingale decomposition -/

section DoobDecomposition

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The horizon-stopped Snell envelope `k ↦ snellEnvelope Z ℱ μ N (min k N)` obtained by stopping
`snellEnvelope Z ℱ μ N` at the deterministic horizon `N`. -/
noncomputable def snellStopped (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N : ℕ) : ℕ → Ω → ℝ :=
  stoppedProcess (snellEnvelope Z ℱ μ N) (fun _ ↦ (N : WithTop ℕ))

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.snellStopped`. -/
theorem snellStopped_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (N : ℕ) :
    snellStopped Z ℱ μ N = stoppedProcess (snellEnvelope Z ℱ μ N) (fun _ ↦ (N : WithTop ℕ)) := by
  rfl

/-- Pointwise evaluation of `snellStopped` via `min k N`. -/
@[simp, grind =]
theorem snellStopped_apply (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N k : ℕ) (ω : Ω) : snellStopped Z ℱ μ N k ω = snellEnvelope Z ℱ μ N (min k N) ω := by
  rw [snellStopped_def]
  rcases le_or_gt k N with hk | hk
  · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (N : WithTop ℕ)) (WithTop.coe_le_coe.mpr hk),
      min_eq_left hk]
  · rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (N : WithTop ℕ)) (WithTop.coe_le_coe.mpr hk.le),
      min_eq_right hk.le]; rfl

/-- For `k ≤ N`, `snellStopped Z ℱ μ N k` coincides pointwise with `snellEnvelope Z ℱ μ N k`. -/
theorem snellStopped_of_le (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    {N k : ℕ} (hk : k ≤ N) (ω : Ω) : snellStopped Z ℱ μ N k ω = snellEnvelope Z ℱ μ N k ω := by
  rw [snellStopped_apply, min_eq_left hk]

/-- For `N ≤ k`, `snellStopped Z ℱ μ N k` equals the terminal reward `Z N`. -/
theorem snellStopped_of_ge (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    {N k : ℕ} (hk : N ≤ k) (ω : Ω) : snellStopped Z ℱ μ N k ω = Z N ω := by
  rw [snellStopped_apply, min_eq_right hk, snellEnvelope_self]

/-- For any stopping time `τ` bounded by `N`, the stopped value of `snellStopped` equals the
stopped value of `snellEnvelope`. -/
theorem stoppedValue_snellStopped_eq {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N : ℕ} {τ : Ω → WithTop ℕ} (hτ : ∀ ω, τ ω ≤ (N : WithTop ℕ)) (ω : Ω) :
    stoppedValue (snellStopped Z ℱ μ N) τ ω = stoppedValue (snellEnvelope Z ℱ μ N) τ ω := by
  lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτ ω) with k hk
  rw [stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm,
    snellStopped_of_le Z ℱ μ (WithTop.coe_le_coe.mp (hk ▸ hτ ω))]

/-- The horizon-stopped Snell envelope is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_snellStopped {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N : ℕ} (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) :
    StronglyAdapted ℱ (snellStopped Z ℱ μ N) := fun k ↦ by
  rw [show snellStopped Z ℱ μ N k = snellEnvelope Z ℱ μ N (min k N) from
    funext (snellStopped_apply Z ℱ μ N k)]
  exact (stronglyMeasurable_snellEnvelope hZ_meas (min_le_right k N)).mono
    (ℱ.mono (min_le_left k N))

/-- The horizon-stopped Snell envelope is integrable at every time `k : ℕ`. -/
theorem integrable_snellStopped {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N : ℕ} (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) (k : ℕ) :
    Integrable (snellStopped Z ℱ μ N k) μ := by
  rw [show snellStopped Z ℱ μ N k = snellEnvelope Z ℱ μ N (min k N) from
    funext (snellStopped_apply Z ℱ μ N k)]
  exact integrable_snellEnvelope hZ_int (min_le_right k N)

/-- The horizon-stopped Snell envelope is an `(ℱ, μ)`-supermartingale. -/
theorem supermartingale_snellStopped {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    Supermartingale (snellStopped Z ℱ μ N) ℱ μ :=
  supermartingale_stoppedProcess_snellEnvelope hZ_meas hZ_int

/-- The predictable nondecreasing **compensator** `A` in the Doob supermartingale decomposition
`Ũ = M - A` of the finite-horizon Snell envelope, defined pointwise by
`A_k(ω) = ∑_{i < min(k, N)} (U_i(ω) - μ[U_{i+1} | ℱ i](ω))`. -/
noncomputable def snellCompensator (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (min k N),
    (snellEnvelope Z ℱ μ N i ω - μ[snellEnvelope Z ℱ μ N (i + 1) | ℱ i] ω)

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.snellCompensator`. -/
theorem snellCompensator_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N k : ℕ) (ω : Ω) :
    snellCompensator Z ℱ μ N k ω =
      ∑ i ∈ Finset.range (min k N),
        (snellEnvelope Z ℱ μ N i ω - μ[snellEnvelope Z ℱ μ N (i + 1) | ℱ i] ω) := by rfl

/-- The Snell compensator vanishes identically at time `0`. -/
@[simp, grind =]
theorem snellCompensator_zero (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N : ℕ) (ω : Ω) : snellCompensator Z ℱ μ N 0 ω = 0 := by simp [snellCompensator_def]

/-- One-step increment formula for `snellCompensator` at any pre-horizon date `k < N`. -/
theorem snellCompensator_succ_of_lt (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    {N k : ℕ} (hk : k < N) (ω : Ω) :
    snellCompensator Z ℱ μ N (k + 1) ω =
      snellCompensator Z ℱ μ N k ω +
        (snellEnvelope Z ℱ μ N k ω - μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] ω) := by
  rw [snellCompensator_def, snellCompensator_def, min_eq_left hk, min_eq_left hk.le,
    Finset.sum_range_succ]

/-- Beyond the horizon (`N ≤ k`), `snellCompensator` remains constant at its value at `N`. -/
theorem snellCompensator_of_ge (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    {N k : ℕ} (hk : N ≤ k) (ω : Ω) :
    snellCompensator Z ℱ μ N k ω = snellCompensator Z ℱ μ N N ω := by
  rw [snellCompensator_def, snellCompensator_def, min_eq_right hk, min_self]

/-- For every `ω`, the path `k ↦ snellCompensator Z ℱ μ N k ω` is pointwise nondecreasing. -/
theorem monotone_snellCompensator (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N : ℕ) (ω : Ω) : Monotone (fun k ↦ snellCompensator Z ℱ μ N k ω) := fun i j hij ↦ by
  dsimp only; rw [snellCompensator_def, snellCompensator_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_min_right N hij))
    fun m hm _ ↦ sub_nonneg.mpr (condExp_snellEnvelope_succ_le
      (lt_of_lt_of_le (Finset.mem_range.mp hm) (min_le_right j N)) ω)

/-- `snellCompensator` is pointwise nonnegative at every time `k : ℕ`. -/
theorem snellCompensator_nonneg (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N k : ℕ) (ω : Ω) : 0 ≤ snellCompensator Z ℱ μ N k ω := by
  simpa using monotone_snellCompensator Z ℱ μ N ω (Nat.zero_le k)

/-- `snellCompensator Z ℱ μ N (k + 1)` is strongly `ℱ k`-measurable (predictability). -/
theorem stronglyMeasurable_snellCompensator_succ {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N : ℕ} (hZ_meas : ∀ j ≤ N, StronglyMeasurable[ℱ j] (Z j)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (snellCompensator Z ℱ μ N (k + 1)) := by
  rw [show snellCompensator Z ℱ μ N (k + 1) = ∑ i ∈ Finset.range (min (k + 1) N),
      (snellEnvelope Z ℱ μ N i - μ[snellEnvelope Z ℱ μ N (i + 1) | ℱ i]) by
    ext ω; simp [snellCompensator_def]]
  refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
  have hi_lt : i < min (k + 1) N := Finset.mem_range.mp hi
  exact ((stronglyMeasurable_snellEnvelope hZ_meas
    (lt_of_lt_of_le hi_lt (min_le_right _ _)).le).sub stronglyMeasurable_condExp).mono
    (ℱ.mono (Nat.lt_succ_iff.mp (lt_of_lt_of_le hi_lt (min_le_left _ _))))

/-- `snellCompensator Z ℱ μ N` is strongly predictable with respect to `ℱ`. -/
theorem isStronglyPredictable_snellCompensator {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N : ℕ} (hZ_meas : ∀ j ≤ N, StronglyMeasurable[ℱ j] (Z j)) :
    IsStronglyPredictable ℱ (snellCompensator Z ℱ μ N) := by
  refine IsStronglyPredictable.of_measurable_add_one ?_
    (stronglyMeasurable_snellCompensator_succ hZ_meas)
  rw [show snellCompensator Z ℱ μ N 0 = 0 from funext (snellCompensator_zero Z ℱ μ N)]
  exact stronglyMeasurable_const

/-- `snellCompensator Z ℱ μ N k` is strongly `ℱ k`-measurable for every `k : ℕ`. -/
theorem stronglyAdapted_snellCompensator {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N : ℕ} (hZ_meas : ∀ j ≤ N, StronglyMeasurable[ℱ j] (Z j)) :
    StronglyAdapted ℱ (snellCompensator Z ℱ μ N) :=
  (isStronglyPredictable_snellCompensator hZ_meas).stronglyAdapted

/-- `snellCompensator Z ℱ μ N k` is `μ`-integrable for every `k : ℕ`. -/
theorem integrable_snellCompensator {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N : ℕ} (hZ_int : ∀ j ≤ N, Integrable (Z j) μ) (k : ℕ) :
    Integrable (snellCompensator Z ℱ μ N k) μ := by
  rw [show snellCompensator Z ℱ μ N k = ∑ i ∈ Finset.range (min k N),
      (snellEnvelope Z ℱ μ N i - μ[snellEnvelope Z ℱ μ N (i + 1) | ℱ i]) by
    ext ω; simp [snellCompensator_def]]
  exact integrable_finsetSum' _ fun i hi ↦ (integrable_snellEnvelope hZ_int
    (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)).le).sub integrable_condExp

/-- `snellCompensator` agrees almost everywhere with the negated Mathlib `predictablePart` of
the horizon-stopped Snell envelope. -/
theorem snellCompensator_ae_eq_neg_predictablePart {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_meas : ∀ j ≤ N, StronglyMeasurable[ℱ j] (Z j))
    (hZ_int : ∀ j ≤ N, Integrable (Z j) μ) (k : ℕ) :
    snellCompensator Z ℱ μ N k =ᵐ[μ] -(predictablePart (snellStopped Z ℱ μ N) ℱ μ k) := by
  induction k with
  | zero => exact ae_of_all μ fun _ ↦ by simp [predictablePart_zero]
  | succ m ih =>
    have hpred := predictablePart_add_one (f := snellStopped Z ℱ μ N) (ℱ := ℱ) (μ := μ) m
    rcases lt_or_ge m N with hm | hm
    · have hdiff : μ[snellStopped Z ℱ μ N (m + 1) - snellStopped Z ℱ μ N m | ℱ m] =ᵐ[μ]
          μ[snellStopped Z ℱ μ N (m + 1) | ℱ m] - snellStopped Z ℱ μ N m :=
        (condExp_sub (integrable_snellStopped hZ_int (m + 1))
          (integrable_snellStopped hZ_int m) (ℱ m)).trans <| ae_of_all μ fun ω ↦ by
            simp [condExp_of_stronglyMeasurable (ℱ.le m)
              (stronglyAdapted_snellStopped hZ_meas m) (integrable_snellStopped hZ_int m)]
      have hU1 := funext (snellStopped_of_le Z ℱ μ hm)
      have hU0 := funext (snellStopped_of_le Z ℱ μ hm.le)
      filter_upwards [ih, hdiff] with ω h1 h2
      rw [snellCompensator_succ_of_lt Z ℱ μ hm ω, h1, hpred]
      simp only [Pi.neg_apply, Pi.add_apply] at h2 ⊢
      rw [h2, Pi.sub_apply, hU1, hU0]; ring
    · have hUeq : snellStopped Z ℱ μ N (m + 1) = snellStopped Z ℱ μ N m := by
        ext ω; rw [snellStopped_of_ge Z ℱ μ (hm.trans (Nat.le_succ m)), snellStopped_of_ge Z ℱ μ hm]
      have hzero : μ[snellStopped Z ℱ μ N (m + 1) - snellStopped Z ℱ μ N m | ℱ m] =ᵐ[μ] 0 := by
        rw [hUeq, sub_self, condExp_zero]
      filter_upwards [ih, hzero] with ω h1 h2
      rw [snellCompensator_of_ge Z ℱ μ (hm.trans (Nat.le_succ m)) ω,
        ← snellCompensator_of_ge Z ℱ μ hm ω, h1, hpred]
      simp only [Pi.neg_apply, Pi.add_apply, h2, Pi.zero_apply, add_zero]

/-- The **martingale part** `M := Ũ + A` in the Doob decomposition `Ũ = M - A` of the
horizon-stopped Snell envelope. -/
noncomputable def snellMartingalePart (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N k : ℕ) (ω : Ω) : ℝ :=
  snellStopped Z ℱ μ N k ω + snellCompensator Z ℱ μ N k ω

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.snellMartingalePart`. -/
theorem snellMartingalePart_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N k : ℕ) (ω : Ω) :
    snellMartingalePart Z ℱ μ N k ω =
      snellStopped Z ℱ μ N k ω + snellCompensator Z ℱ μ N k ω := by rfl

/-- At time `0`, `snellMartingalePart` coincides with `snellEnvelope Z ℱ μ N 0`. -/
@[simp, grind =]
theorem snellMartingalePart_zero (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N : ℕ) (ω : Ω) : snellMartingalePart Z ℱ μ N 0 ω = snellEnvelope Z ℱ μ N 0 ω := by
  simp [snellMartingalePart_def]

/-- Exact pointwise Doob decomposition `Ũ = M - A` of the horizon-stopped Snell envelope. -/
theorem snellStopped_eq_sub_compensator (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N k : ℕ) (ω : Ω) :
    snellStopped Z ℱ μ N k ω = snellMartingalePart Z ℱ μ N k ω - snellCompensator Z ℱ μ N k ω := by
  rw [snellMartingalePart_def]; ring

/-- `snellMartingalePart Z ℱ μ N` is an `(ℱ, μ)`-martingale. -/
theorem martingale_snellMartingalePart {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_meas : ∀ j ≤ N, StronglyMeasurable[ℱ j] (Z j))
    (hZ_int : ∀ j ≤ N, Integrable (Z j) μ) :
    Martingale (snellMartingalePart Z ℱ μ N) ℱ μ := by
  have hsum : ∀ k, snellMartingalePart Z ℱ μ N k =
      snellStopped Z ℱ μ N k + snellCompensator Z ℱ μ N k :=
    fun k ↦ funext (snellMartingalePart_def Z ℱ μ N k)
  have hadp : StronglyAdapted ℱ (snellMartingalePart Z ℱ μ N) := fun k ↦
    hsum k ▸ (stronglyAdapted_snellStopped hZ_meas k).add
      (stronglyAdapted_snellCompensator hZ_meas k)
  have hint : ∀ k, Integrable (snellMartingalePart Z ℱ μ N k) μ := fun k ↦
    hsum k ▸ (integrable_snellStopped hZ_int k).add (integrable_snellCompensator hZ_int k)
  refine martingale_of_succ_condExp hadp hint fun k ↦ ?_
  rcases lt_or_ge k N with hk | hk
  · have hfn : snellMartingalePart Z ℱ μ N (k + 1) =
        snellEnvelope Z ℱ μ N (k + 1) + snellCompensator Z ℱ μ N (k + 1) := by
      ext ω; rw [snellMartingalePart_def, snellStopped_of_le Z ℱ μ hk, Pi.add_apply]
    have hcond_add := condExp_add (integrable_snellEnvelope (ℱ := ℱ) hZ_int hk)
      (integrable_snellCompensator (ℱ := ℱ) hZ_int (k + 1)) (ℱ k)
    have hcond_A : μ[snellCompensator Z ℱ μ N (k + 1) | ℱ k] = snellCompensator Z ℱ μ N (k + 1) :=
      condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_snellCompensator_succ hZ_meas k)
        (integrable_snellCompensator (ℱ := ℱ) hZ_int (k + 1))
    rw [hfn]; filter_upwards [hcond_add] with ω hω
    rw [hω, Pi.add_apply, hcond_A, snellCompensator_succ_of_lt Z ℱ μ hk ω,
      snellMartingalePart_def, snellStopped_of_le Z ℱ μ hk.le ω]; ring
  · have hfn : snellMartingalePart Z ℱ μ N (k + 1) = snellMartingalePart Z ℱ μ N k := by
      ext ω
      rw [snellMartingalePart_def, snellMartingalePart_def,
        snellStopped_of_ge Z ℱ μ (hk.trans (Nat.le_succ k)), snellStopped_of_ge Z ℱ μ hk,
        snellCompensator_of_ge Z ℱ μ (hk.trans (Nat.le_succ k)), snellCompensator_of_ge Z ℱ μ hk]
    rw [hfn]
    exact ae_of_all μ fun _ ↦ by rw [condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hint k)]

/-- `snellMartingalePart` agrees almost everywhere with Mathlib's `martingalePart` of the
horizon-stopped Snell envelope. -/
theorem snellMartingalePart_ae_eq_martingalePart {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_meas : ∀ j ≤ N, StronglyMeasurable[ℱ j] (Z j))
    (hZ_int : ∀ j ≤ N, Integrable (Z j) μ) (k : ℕ) :
    snellMartingalePart Z ℱ μ N k =ᵐ[μ] martingalePart (snellStopped Z ℱ μ N) ℱ μ k := by
  have hsum := martingalePart_add_predictablePart ℱ μ (snellStopped Z ℱ μ N)
  filter_upwards [snellCompensator_ae_eq_neg_predictablePart hZ_meas hZ_int k] with ω hω
  have hpoint := congrFun (congrFun hsum k) ω
  simp only [Pi.add_apply] at hpoint
  rw [snellMartingalePart_def, hω, Pi.neg_apply, ← hpoint]; ring

end DoobDecomposition

/-! ### Minimal and maximal optimal stopping times and full characterization -/

section ExtremalRules

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- An `[n, N]`-admissible stopping time `σ` is **optimal** for `(Z, ℱ, μ)` on `[n, N]` if it
maximizes the expected stopped reward `∫ ω, stoppedValue Z τ ω ∂μ` over all `[n, N]`-admissible
stopping times `τ`. -/
def IsOptimalStopping (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n N : ℕ) (σ : Ω → WithTop ℕ) : Prop :=
  IsAdmissibleStoppingTime ℱ n N σ ∧
    ∀ τ, IsAdmissibleStoppingTime ℱ n N τ →
      ∫ ω, stoppedValue Z τ ω ∂μ ≤ ∫ ω, stoppedValue Z σ ω ∂μ

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.IsOptimalStopping`. -/
theorem isOptimalStopping_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n N : ℕ) (σ : Ω → WithTop ℕ) :
    IsOptimalStopping Z ℱ μ n N σ =
      (IsAdmissibleStoppingTime ℱ n N σ ∧
        ∀ τ, IsAdmissibleStoppingTime ℱ n N τ →
          ∫ ω, stoppedValue Z τ ω ∂μ ≤ ∫ ω, stoppedValue Z σ ω ∂μ) := by rfl

/-- Characterization of `ProbabilityTheory.SnellProphet.IsOptimalStopping`. -/
@[simp, grind =]
theorem isOptimalStopping_iff {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {n N : ℕ} {σ : Ω → WithTop ℕ} :
    IsOptimalStopping Z ℱ μ n N σ ↔
      IsAdmissibleStoppingTime ℱ n N σ ∧
        ∀ τ, IsAdmissibleStoppingTime ℱ n N τ →
          ∫ ω, stoppedValue Z τ ω ∂μ ≤ ∫ ω, stoppedValue Z σ ω ∂μ := by rfl

/-- An `[n, N]`-admissible stopping time `σ` is optimal if and only if its expected stopped reward
equals the expected Snell envelope at date `n`. -/
theorem isOptimalStopping_iff_integral_eq_snellEnvelope {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {n N : ℕ} {σ : Ω → WithTop ℕ} (hnN : n ≤ N)
    (hσ : IsAdmissibleStoppingTime ℱ n N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    IsOptimalStopping Z ℱ μ n N σ ↔
      ∫ ω, stoppedValue Z σ ω ∂μ = ∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ := by
  refine ⟨fun hopt ↦ le_antisymm (integral_stoppedValue_le_snellEnvelope hnN hσ hZ_meas hZ_int) ?_,
    fun heq ↦ ⟨hσ, fun τ hτ ↦ heq ▸ integral_stoppedValue_le_snellEnvelope hnN hτ hZ_meas hZ_int⟩⟩
  rw [integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int]
  exact hopt.2 _ (isAdmissibleStoppingTime_firstOptimalStoppingTime hnN hZ_meas)

/-- The **minimal optimal stopping time** `τ_min = inf {k ∈ [n, N] | U_k = Z_k}` from date `n`
to horizon `N` (equal to `ProbabilityTheory.firstOptimalStoppingTime Z ℱ μ N n`). -/
noncomputable def minimalOptStopping (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : WithTop ℕ :=
  firstOptimalStoppingTime Z ℱ μ N n ω

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.minimalOptStopping`. -/
theorem minimalOptStopping_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) :
    minimalOptStopping Z ℱ μ N n ω = firstOptimalStoppingTime Z ℱ μ N n ω := by rfl

/-- `minimalOptStopping` coincides pointwise with `firstOptimalStoppingTime`. -/
@[simp, grind =]
theorem minimalOptStopping_eq_firstOptimalStoppingTime (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (N n : ℕ) :
    minimalOptStopping Z ℱ μ N n = firstOptimalStoppingTime Z ℱ μ N n := by rfl

/-- Sublevel characterization of `minimalOptStopping` via equality `U_k = Z_k`. -/
theorem minimalOptStopping_le_iff {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) {ω : Ω} :
    minimalOptStopping Z ℱ μ N n ω ≤ (m : WithTop ℕ) ↔
      ∃ k ∈ Finset.Icc n m, snellEnvelope Z ℱ μ N k ω = Z k ω := by
  rw [minimalOptStopping_def, firstOptimalStoppingTime_le_iff hn hm]
  exact ⟨fun ⟨k, hk, hle⟩ ↦ ⟨k, hk, le_antisymm hle (le_snellEnvelope Z ℱ μ N k ω)⟩,
    fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, heq.le⟩⟩

/-- `minimalOptStopping Z ℱ μ N n` is `[n, N]`-admissible whenever `n ≤ N`. -/
theorem isAdmissibleStoppingTime_minimalOptStopping {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N n : ℕ} (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) :
    IsAdmissibleStoppingTime ℱ n N (minimalOptStopping Z ℱ μ N n) :=
  isAdmissibleStoppingTime_firstOptimalStoppingTime hnN hZ_meas

/-- `minimalOptStopping Z ℱ μ N n` is an optimal stopping time on `[n, N]`. -/
theorem isOptimalStopping_minimalOptStopping {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    IsOptimalStopping Z ℱ μ n N (minimalOptStopping Z ℱ μ N n) :=
  (isOptimalStopping_iff_integral_eq_snellEnvelope hnN
    (isAdmissibleStoppingTime_minimalOptStopping hnN hZ_meas) hZ_meas hZ_int).mpr
    (integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int).symm

private noncomputable def maximalOptNat (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if hn : n ≤ N then
    ({k ∈ Finset.Icc n N |
      k = N ∨ snellCompensator Z ℱ μ N n ω < snellCompensator Z ℱ μ N (k + 1) ω}).min'
      ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, Or.inl rfl⟩⟩
  else n

/-- The **maximal optimal stopping time** `τ_max = inf {k ∈ [n, N] | k = N ∨ A_{k+1} > A_n}`
from date `n` to horizon `N`, defined from the predictable compensator `A = snellCompensator` of
the Doob decomposition `Ũ = M - A` (and defaulting to `n` when `N < n`). -/
noncomputable def maximalOptStopping (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : WithTop ℕ :=
  (maximalOptNat Z ℱ μ N n ω : WithTop ℕ)

/-- Explicit unfolding of `ProbabilityTheory.SnellProphet.maximalOptStopping`. -/
theorem maximalOptStopping_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) :
    maximalOptStopping Z ℱ μ N n ω = by
      classical
      exact if hn : n ≤ N then
        ((({k ∈ Finset.Icc n N |
          k = N ∨ snellCompensator Z ℱ μ N n ω < snellCompensator Z ℱ μ N (k + 1) ω}).min'
          ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, Or.inl rfl⟩⟩ : ℕ) : WithTop ℕ)
      else (n : WithTop ℕ) := by
  classical
  by_cases hn : n ≤ N <;> simp [maximalOptStopping, maximalOptNat, hn]

private lemma maximalOptNat_mem_filter {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n : ℕ} (hn : n ≤ N) (ω : Ω) :
    maximalOptNat Z ℱ μ N n ω ∈ by
      classical exact {k ∈ Finset.Icc n N |
        k = N ∨ snellCompensator Z ℱ μ N n ω < snellCompensator Z ℱ μ N (k + 1) ω} := by
  classical
  simp only [maximalOptNat, hn, ↓reduceDIte]; exact Finset.min'_mem _ _

/-- `maximalOptStopping Z ℱ μ N n` is pointwise bounded below by `n`. -/
theorem le_maximalOptStopping (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : (n : WithTop ℕ) ≤ maximalOptStopping Z ℱ μ N n ω := by
  classical
  rw [maximalOptStopping]; norm_cast
  by_cases hn : n ≤ N
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (maximalOptNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω)).1).1
  · simp [maximalOptNat, hn]

/-- When `n ≤ N`, `maximalOptStopping Z ℱ μ N n` is pointwise bounded above by `N`. -/
theorem maximalOptStopping_le (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    {N n : ℕ} (hn : n ≤ N) (ω : Ω) : maximalOptStopping Z ℱ μ N n ω ≤ (N : WithTop ℕ) := by
  classical
  rw [maximalOptStopping]; norm_cast
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
    (maximalOptNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω)).1).2

/-- At the terminal horizon `n = N`, `maximalOptStopping Z ℱ μ N N` equals `N`. -/
@[simp, grind =]
theorem maximalOptStopping_self (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N : ℕ) (ω : Ω) : maximalOptStopping Z ℱ μ N N ω = (N : WithTop ℕ) :=
  le_antisymm (maximalOptStopping_le Z ℱ μ le_rfl ω) (le_maximalOptStopping Z ℱ μ N N ω)

/-- Sublevel characterization of `maximalOptStopping` at any pre-horizon date `m < N` with
`n ≤ m`: `τ_max ≤ m` if and only if the compensator has strictly increased by `m + 1`. -/
theorem maximalOptStopping_le_iff_of_lt {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n m : ℕ} (hnm : n ≤ m) (hmN : m < N) {ω : Ω} :
    maximalOptStopping Z ℱ μ N n ω ≤ (m : WithTop ℕ) ↔
      snellCompensator Z ℱ μ N n ω < snellCompensator Z ℱ μ N (m + 1) ω := by
  classical
  have hnN : n ≤ N := hnm.trans hmN.le
  rw [maximalOptStopping]; norm_cast
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hlt := (Finset.mem_filter.mp
      (maximalOptNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hnN ω)).2.resolve_left (by omega)
    exact lt_of_lt_of_le hlt
      (monotone_snellCompensator Z ℱ μ N ω (Nat.add_le_add_right hle 1))
  · simp only [maximalOptNat, hnN, ↓reduceDIte]
    exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnm, hmN.le⟩, Or.inr hlt⟩)

/-- `maximalOptStopping Z ℱ μ N n` is an `ℱ`-stopping time whenever `n ≤ N` and `Z` is adapted
up to `N`. -/
theorem isStoppingTime_maximalOptStopping {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n : ℕ} (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) :
    IsStoppingTime ℱ (maximalOptStopping Z ℱ μ N n) := fun m ↦ by
  let : MeasurableSpace Ω := ℱ m
  change MeasurableSet {ω : Ω | maximalOptStopping Z ℱ μ N n ω ≤ (m : WithTop ℕ)}
  rcases lt_or_ge m n with hmn | hnm
  · convert MeasurableSet.empty using 1; ext ω
    simpa using (WithTop.coe_lt_coe.mpr hmn).trans_le (le_maximalOptStopping Z ℱ μ N n ω)
  · rcases lt_or_ge m N with hmN | hNm
    · rw [show {ω | maximalOptStopping Z ℱ μ N n ω ≤ (m : WithTop ℕ)} =
        {ω | snellCompensator Z ℱ μ N n ω < snellCompensator Z ℱ μ N (m + 1) ω} from
        Set.ext fun _ ↦ maximalOptStopping_le_iff_of_lt hnm hmN]
      exact measurableSet_lt
        ((stronglyAdapted_snellCompensator hZ_meas n).mono (ℱ.mono hnm)).measurable
        (stronglyMeasurable_snellCompensator_succ hZ_meas m).measurable
    · convert MeasurableSet.univ using 1; ext ω
      simpa using (maximalOptStopping_le Z ℱ μ hnN ω).trans (WithTop.coe_le_coe.mpr hNm)

/-- `maximalOptStopping Z ℱ μ N n` is `[n, N]`-admissible whenever `n ≤ N`. -/
theorem isAdmissibleStoppingTime_maximalOptStopping {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N n : ℕ} (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) :
    IsAdmissibleStoppingTime ℱ n N (maximalOptStopping Z ℱ μ N n) :=
  ⟨isStoppingTime_maximalOptStopping hnN hZ_meas,
    le_maximalOptStopping Z ℱ μ N n, maximalOptStopping_le Z ℱ μ hnN⟩

/-- The compensator does not increase between `n` and `maximalOptStopping Z ℱ μ N n`:
`A_{τ_max}(ω) = A_n(ω)` pointwise for every `ω`. -/
theorem snellCompensator_maximalOptStopping_eq (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) {N n : ℕ} (hnN : n ≤ N) (ω : Ω) :
    stoppedValue (snellCompensator Z ℱ μ N) (maximalOptStopping Z ℱ μ N n) ω =
      snellCompensator Z ℱ μ N n ω := by
  classical
  have hcoe : maximalOptStopping Z ℱ μ N n ω = WithTop.some (maximalOptNat Z ℱ μ N n ω) := rfl
  rw [stoppedValue_of_eq hcoe]
  have hmem := maximalOptNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hnN ω
  generalize hk : maximalOptNat Z ℱ μ N n ω = k at hcoe hmem ⊢
  obtain ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1
  refine le_antisymm ?_ (monotone_snellCompensator Z ℱ μ N ω hk_ge)
  rcases eq_or_lt_of_le hk_ge with rfl | hlt
  · exact le_rfl
  · have hnot_le : ¬ maximalOptStopping Z ℱ μ N n ω ≤ ((k - 1 : ℕ) : WithTop ℕ) := by
      rw [hcoe]; exact not_le.mpr (by simpa using (show k - 1 < k by omega))
    have hnot_lt := (maximalOptStopping_le_iff_of_lt (by omega : n ≤ k - 1)
      (by omega : k - 1 < N)).not.mp hnot_le
    rwa [show k - 1 + 1 = k by omega, not_lt] at hnot_lt

/-- At `maximalOptStopping Z ℱ μ N n`, the Snell envelope coincides pointwise with the reward
`Z` whenever `n ≤ N`. -/
theorem stoppedValue_snellEnvelope_maximalOptStopping (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) {N n : ℕ} (hnN : n ≤ N) (ω : Ω) :
    stoppedValue (snellEnvelope Z ℱ μ N) (maximalOptStopping Z ℱ μ N n) ω =
      stoppedValue Z (maximalOptStopping Z ℱ μ N n) ω := by
  classical
  have hcoe : maximalOptStopping Z ℱ μ N n ω = WithTop.some (maximalOptNat Z ℱ μ N n ω) := rfl
  have hAk := snellCompensator_maximalOptStopping_eq Z ℱ μ hnN ω
  rw [stoppedValue_of_eq hcoe] at hAk; rw [stoppedValue_of_eq hcoe, stoppedValue_of_eq hcoe]
  have hmem := maximalOptNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hnN ω
  generalize hk : maximalOptNat Z ℱ μ N n ω = k at hmem hAk ⊢
  obtain ⟨hIcc, hcond⟩ := Finset.mem_filter.mp hmem
  rcases hcond with hN | hlt
  · rw [hN, snellEnvelope_self]
  · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hIcc).2 with hN | hkN
    · rw [hN, snellEnvelope_self]
    · rw [← hAk, snellCompensator_succ_of_lt Z ℱ μ hkN ω] at hlt
      have hbell := snellEnvelope_of_lt Z ℱ μ hkN ω
      rcases le_total (Z k ω) (μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] ω) with hle | hge
      · rw [hbell, max_eq_right hle] at hlt; linarith
      · rw [hbell, max_eq_left hge]

/-- Pointwise extremal ordering: `minimalOptStopping ≤ maximalOptStopping` everywhere for `n ≤ N`.
-/
theorem minimalOptStopping_le_maximalOptStopping (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) {N n : ℕ} (hnN : n ≤ N) (ω : Ω) :
    minimalOptStopping Z ℱ μ N n ω ≤ maximalOptStopping Z ℱ μ N n ω := by
  have hcoe : maximalOptStopping Z ℱ μ N n ω = WithTop.some (maximalOptNat Z ℱ μ N n ω) := rfl
  obtain ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp
    (Finset.mem_filter.mp (maximalOptNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hnN ω)).1
  refine (minimalOptStopping_le_iff hnN hk_le).mpr
    ⟨maximalOptNat Z ℱ μ N n ω, Finset.mem_Icc.mpr ⟨hk_ge, le_rfl⟩, ?_⟩
  have heq := stoppedValue_snellEnvelope_maximalOptStopping Z ℱ μ hnN ω
  rwa [stoppedValue_of_eq hcoe, stoppedValue_of_eq hcoe] at heq

private lemma snellCompensator_stoppedProcess_eq_zero_of_le_maxOpt {Z : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {N : ℕ} {σ : Ω → WithTop ℕ}
    (hσ : ∀ ω, σ ω ≤ maximalOptStopping Z ℱ μ N 0 ω) (k : ℕ) (ω : Ω) :
    stoppedProcess (snellCompensator Z ℱ μ N) σ k ω = 0 := by
  have hle_max := (min_le_right (k : WithTop ℕ) (σ ω)).trans (hσ ω)
  have hle_N := hle_max.trans (maximalOptStopping_le Z ℱ μ (Nat.zero_le N) ω)
  lift min (k : WithTop ℕ) (σ ω) to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle_N with m hm
  change stoppedValue (snellCompensator Z ℱ μ N) (fun ω' ↦ min (k : WithTop ℕ) (σ ω')) ω = 0
  rw [stoppedValue_of_eq (τ := fun ω' ↦ min (k : WithTop ℕ) (σ ω')) hm.symm]
  have hAmax := snellCompensator_maximalOptStopping_eq Z ℱ μ (Nat.zero_le N) ω
  have hcoe : maximalOptStopping Z ℱ μ N 0 ω = WithTop.some (maximalOptNat Z ℱ μ N 0 ω) := rfl
  rw [stoppedValue_of_eq hcoe, snellCompensator_zero] at hAmax
  exact le_antisymm
    ((monotone_snellCompensator Z ℱ μ N ω (WithTop.coe_le_coe.mp hle_max)).trans_eq hAmax)
    (snellCompensator_nonneg Z ℱ μ N m ω)

private lemma martingale_stoppedProcess_snellStopped_of_le_maxOpt {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N : ℕ} {σ : Ω → WithTop ℕ}
    (hσ_stop : IsStoppingTime ℱ σ) (hσ_le : ∀ ω, σ ω ≤ maximalOptStopping Z ℱ μ N 0 ω)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    Martingale (stoppedProcess (snellStopped Z ℱ μ N) σ) ℱ μ := by
  rw [show stoppedProcess (snellStopped Z ℱ μ N) σ =
      stoppedProcess (snellMartingalePart Z ℱ μ N) σ by
    ext k ω
    have hA0 := snellCompensator_stoppedProcess_eq_zero_of_le_maxOpt hσ_le k ω
    have hdecomp : stoppedProcess (snellStopped Z ℱ μ N) σ k ω =
        stoppedProcess (snellMartingalePart Z ℱ μ N) σ k ω -
          stoppedProcess (snellCompensator Z ℱ μ N) σ k ω := by
      unfold stoppedProcess; exact snellStopped_eq_sub_compensator Z ℱ μ N _ ω
    rw [hdecomp, hA0, sub_zero]]
  exact martingale_stoppedProcess (martingale_snellMartingalePart hZ_meas hZ_int) hσ_stop

/-- Stopping the horizon-stopped Snell envelope at `minimalOptStopping Z ℱ μ N 0` yields an
`(ℱ, μ)`-martingale. -/
theorem snell_stopped_isMartingale_upTo_minOpt {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    Martingale (stoppedProcess (snellStopped Z ℱ μ N) (minimalOptStopping Z ℱ μ N 0)) ℱ μ :=
  martingale_stoppedProcess_snellStopped_of_le_maxOpt
    (isAdmissibleStoppingTime_minimalOptStopping (Nat.zero_le N) hZ_meas).1
    (minimalOptStopping_le_maximalOptStopping Z ℱ μ (Nat.zero_le N)) hZ_meas hZ_int

/-- Stopping the horizon-stopped Snell envelope at `maximalOptStopping Z ℱ μ N 0` yields an
`(ℱ, μ)`-martingale. -/
theorem snell_stopped_isMartingale_upTo_maxOpt {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    Martingale (stoppedProcess (snellStopped Z ℱ μ N) (maximalOptStopping Z ℱ μ N 0)) ℱ μ :=
  martingale_stoppedProcess_snellStopped_of_le_maxOpt
    (isAdmissibleStoppingTime_maximalOptStopping (μ := μ) (Nat.zero_le N) hZ_meas).1
    (fun _ ↦ le_rfl) hZ_meas hZ_int

private lemma integral_stoppedValue_snellMartingalePart_eq {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {n N : ℕ} {σ : Ω → WithTop ℕ} (hnN : n ≤ N)
    (hσ : IsAdmissibleStoppingTime ℱ n N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    ∫ ω, stoppedValue (snellMartingalePart Z ℱ μ N) σ ω ∂μ =
      ∫ ω, snellMartingalePart Z ℱ μ N n ω ∂μ := by
  have hset := (martingale_stoppedProcess (martingale_snellMartingalePart hZ_meas hZ_int)
    hσ.1).setIntegral_eq hnN (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hset
  rw [show stoppedProcess (snellMartingalePart Z ℱ μ N) σ n = snellMartingalePart Z ℱ μ N n by
        ext ω; exact stoppedProcess_eq_of_le (hσ.2.1 ω),
      show stoppedProcess (snellMartingalePart Z ℱ μ N) σ N =
          stoppedValue (snellMartingalePart Z ℱ μ N) σ by
        ext ω; exact stoppedProcess_eq_of_ge (hσ.2.2 ω)] at hset
  exact hset.symm

/-- Decomposition of expected Snell envelope at any `[n, N]`-admissible stopping time `σ`:
`∫ U_σ dμ + ∫ (A_σ - A_n) dμ = ∫ U_n dμ`. -/
theorem integral_stoppedValue_snellEnvelope_add_compensator_eq {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {n N : ℕ} {σ : Ω → WithTop ℕ}
    (hnN : n ≤ N) (hσ : IsAdmissibleStoppingTime ℱ n N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    ∫ ω, stoppedValue (snellEnvelope Z ℱ μ N) σ ω ∂μ +
        ∫ ω, (stoppedValue (snellCompensator Z ℱ μ N) σ ω - snellCompensator Z ℱ μ N n ω) ∂μ =
      ∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ := by
  have hint_Uσ := integrable_stoppedValue_snellEnvelope_of_isAdmissibleStoppingTime hσ hZ_int
  have hint_Aσ := integrable_stoppedValue_of_isAdmissibleStoppingTime hσ
    (fun k _ ↦ integrable_snellCompensator (ℱ := ℱ) hZ_int k)
  have hint_An := integrable_snellCompensator (ℱ := ℱ) hZ_int n
  have hint_Un := integrable_snellEnvelope (ℱ := ℱ) hZ_int hnN
  have hMeq := integral_stoppedValue_snellMartingalePart_eq hnN hσ hZ_meas hZ_int
  rw [show stoppedValue (snellMartingalePart Z ℱ μ N) σ =
      stoppedValue (snellEnvelope Z ℱ μ N) σ + stoppedValue (snellCompensator Z ℱ μ N) σ by
      ext ω; rw [Pi.add_apply, ← stoppedValue_snellStopped_eq (Z := Z) (ℱ := ℱ) (μ := μ) hσ.2.2 ω]
      unfold stoppedValue; exact snellMartingalePart_def Z ℱ μ N _ ω,
    show snellMartingalePart Z ℱ μ N n = snellEnvelope Z ℱ μ N n + snellCompensator Z ℱ μ N n by
      ext ω; rw [snellMartingalePart_def, snellStopped_of_le Z ℱ μ hnN ω, Pi.add_apply]] at hMeq
  simp only [Pi.add_apply] at hMeq
  rw [integral_add hint_Uσ hint_Aσ, integral_add hint_Un hint_An] at hMeq
  rw [integral_sub hint_Aσ hint_An]; linarith

/-- `maximalOptStopping Z ℱ μ N n` is an optimal stopping time on `[n, N]`. -/
theorem isOptimalStopping_maximalOptStopping {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    IsOptimalStopping Z ℱ μ n N (maximalOptStopping Z ℱ μ N n) := by
  have hadm := isAdmissibleStoppingTime_maximalOptStopping (μ := μ) hnN hZ_meas
  rw [isOptimalStopping_iff_integral_eq_snellEnvelope hnN hadm hZ_meas hZ_int,
    show stoppedValue Z (maximalOptStopping Z ℱ μ N n) =
      stoppedValue (snellEnvelope Z ℱ μ N) (maximalOptStopping Z ℱ μ N n) from
      funext fun ω ↦ (stoppedValue_snellEnvelope_maximalOptStopping Z ℱ μ hnN ω).symm]
  have hdecomp := integral_stoppedValue_snellEnvelope_add_compensator_eq hnN hadm hZ_meas hZ_int
  have hAeq : ∀ ω, stoppedValue (snellCompensator Z ℱ μ N) (maximalOptStopping Z ℱ μ N n) ω -
      snellCompensator Z ℱ μ N n ω = 0 := fun ω ↦ by
    simp [snellCompensator_maximalOptStopping_eq Z ℱ μ hnN ω]
  simpa [hAeq] using hdecomp

/-- Every optimal stopping time `σ` on `[n, N]` satisfies `Z_σ = U_σ` almost everywhere. -/
theorem IsOptimalStopping.stoppedValue_ae_eq_snellEnvelope {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {n N : ℕ} {σ : Ω → WithTop ℕ} (hnN : n ≤ N)
    (hopt : IsOptimalStopping Z ℱ μ n N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    stoppedValue Z σ =ᵐ[μ] stoppedValue (snellEnvelope Z ℱ μ N) σ := by
  have hint_Z := integrable_stoppedValue_of_isAdmissibleStoppingTime hopt.1 hZ_int
  have hint_U := integrable_stoppedValue_snellEnvelope_of_isAdmissibleStoppingTime hopt.1 hZ_int
  have hle : stoppedValue Z σ ≤ᵐ[μ] stoppedValue (snellEnvelope Z ℱ μ N) σ :=
    ae_of_all μ fun ω ↦ by
      lift σ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hopt.1.2.2 ω) with k hk
      rw [stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm]
      exact le_snellEnvelope Z ℱ μ N k ω
  have hUZ_eq :
      ∫ ω, stoppedValue Z σ ω ∂μ = ∫ ω, stoppedValue (snellEnvelope Z ℱ μ N) σ ω ∂μ := by
    have hZ_Un :=
      (isOptimalStopping_iff_integral_eq_snellEnvelope hnN hopt.1 hZ_meas hZ_int).mp hopt
    have hU_le_Un : ∫ ω, stoppedValue (snellEnvelope Z ℱ μ N) σ ω ∂μ ≤
        ∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ := by
      rw [← integral_condExp (ℱ.le n) (f := stoppedValue (snellEnvelope Z ℱ μ N) σ)]
      exact integral_mono_ae integrable_condExp (integrable_snellEnvelope hZ_int hnN)
        (condExp_stoppedValue_snellEnvelope_ae_le hopt.1 hZ_meas hZ_int)
    exact le_antisymm (integral_mono_ae hint_Z hint_U hle) (hZ_Un ▸ hU_le_Un)
  have hnonneg : 0 ≤ᵐ[μ] fun ω ↦
      stoppedValue (snellEnvelope Z ℱ μ N) σ ω - stoppedValue Z σ ω := by
    filter_upwards [hle] with ω hω using sub_nonneg.mpr hω
  have hzero : ∫ ω, (stoppedValue (snellEnvelope Z ℱ μ N) σ ω - stoppedValue Z σ ω) ∂μ = 0 := by
    rw [integral_sub hint_U hint_Z, hUZ_eq, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg (hint_U.sub hint_Z)).mp hzero] with
    ω hω using (sub_eq_zero.mp hω).symm

/-- Every optimal stopping time `σ` on `[n, N]` satisfies `A_σ = A_n` almost everywhere. -/
theorem IsOptimalStopping.snellCompensator_stoppedValue_ae_eq {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {n N : ℕ} {σ : Ω → WithTop ℕ}
    (hnN : n ≤ N) (hopt : IsOptimalStopping Z ℱ μ n N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    stoppedValue (snellCompensator Z ℱ μ N) σ =ᵐ[μ] snellCompensator Z ℱ μ N n := by
  have hint_Aσ := integrable_stoppedValue_of_isAdmissibleStoppingTime hopt.1
    (fun k _ ↦ integrable_snellCompensator (ℱ := ℱ) hZ_int k)
  have hint_An := integrable_snellCompensator (ℱ := ℱ) hZ_int n
  have hnonneg : 0 ≤ᵐ[μ] fun ω ↦
      stoppedValue (snellCompensator Z ℱ μ N) σ ω - snellCompensator Z ℱ μ N n ω :=
    ae_of_all μ fun ω ↦ by
      lift σ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hopt.1.2.2 ω) with k hk
      rw [stoppedValue_of_eq hk.symm]
      exact sub_nonneg.mpr (monotone_snellCompensator Z ℱ μ N ω
        (WithTop.coe_le_coe.mp (hk ▸ hopt.1.2.1 ω)))
  have hdecomp := integral_stoppedValue_snellEnvelope_add_compensator_eq hnN hopt.1 hZ_meas hZ_int
  have hZ_Un := (isOptimalStopping_iff_integral_eq_snellEnvelope hnN hopt.1 hZ_meas hZ_int).mp hopt
  have hZU := integral_congr_ae (hopt.stoppedValue_ae_eq_snellEnvelope hnN hZ_meas hZ_int)
  have hzero : ∫ ω, (stoppedValue (snellCompensator Z ℱ μ N) σ ω -
      snellCompensator Z ℱ μ N n ω) ∂μ = 0 := by linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg (hint_Aσ.sub hint_An)).mp hzero] with
    ω hω using sub_eq_zero.mp hω

/-- Every optimal stopping time `σ` on `[n, N]` lies almost everywhere between the minimal and
maximal optimal stopping times: `τ_min ≤ σ ≤ τ_max` a.e. -/
theorem IsOptimalStopping.ae_between_minOpt_maxOpt {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {n N : ℕ} {σ : Ω → WithTop ℕ} (hnN : n ≤ N)
    (hopt : IsOptimalStopping Z ℱ μ n N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    ∀ᵐ ω ∂μ, minimalOptStopping Z ℱ μ N n ω ≤ σ ω ∧ σ ω ≤ maximalOptStopping Z ℱ μ N n ω := by
  filter_upwards [hopt.stoppedValue_ae_eq_snellEnvelope hnN hZ_meas hZ_int,
    hopt.snellCompensator_stoppedValue_ae_eq hnN hZ_meas hZ_int] with ω hZU hA
  lift σ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hopt.1.2.2 ω) with k hk
  have hnk : n ≤ k := WithTop.coe_le_coe.mp (hk ▸ hopt.1.2.1 ω)
  have hkN : k ≤ N := WithTop.coe_le_coe.mp (hk ▸ hopt.1.2.2 ω)
  rw [stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm] at hZU
  rw [stoppedValue_of_eq hk.symm] at hA
  refine ⟨(minimalOptStopping_le_iff hnN hkN).mpr
    ⟨k, Finset.mem_Icc.mpr ⟨hnk, le_rfl⟩, hZU.symm⟩, ?_⟩
  by_contra! hlt
  have hmk : maximalOptNat Z ℱ μ N n ω < k := WithTop.coe_lt_coe.mp hlt
  have hcond := (Finset.mem_filter.mp
    (maximalOptNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hnN ω)).2.resolve_left
    (lt_of_lt_of_le hmk hkN).ne
  have hmono := monotone_snellCompensator Z ℱ μ N ω (Nat.succ_le_of_lt hmk)
  linarith

/-- **Complete characterization of optimal stopping times on `[0, N]`**: an `[0, N]`-admissible
stopping time `σ` is optimal if and only if (i) `Z_σ = U_σ` almost everywhere, (ii) `σ` lies
almost everywhere between `minimalOptStopping` and `maximalOptStopping`, and (iii) the stopped
Snell envelope `k ↦ Ũ_{k ∧ σ}` is an `(ℱ, μ)`-martingale. -/
theorem isOptimalStopping_iff_between_and_martingale {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N : ℕ} {σ : Ω → WithTop ℕ}
    (hσ : IsAdmissibleStoppingTime ℱ 0 N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    IsOptimalStopping Z ℱ μ 0 N σ ↔
      stoppedValue Z σ =ᵐ[μ] stoppedValue (snellEnvelope Z ℱ μ N) σ ∧
      (∀ᵐ ω ∂μ, minimalOptStopping Z ℱ μ N 0 ω ≤ σ ω ∧ σ ω ≤ maximalOptStopping Z ℱ μ N 0 ω) ∧
      Martingale (stoppedProcess (snellStopped Z ℱ μ N) σ) ℱ μ := by
  constructor
  · intro hopt
    refine ⟨hopt.stoppedValue_ae_eq_snellEnvelope (Nat.zero_le N) hZ_meas hZ_int,
      hopt.ae_between_minOpt_maxOpt (Nat.zero_le N) hZ_meas hZ_int, ?_⟩
    have hM := martingale_stoppedProcess (martingale_snellMartingalePart hZ_meas hZ_int) hσ.1
    have hadp : StronglyAdapted ℱ (stoppedProcess (snellStopped Z ℱ μ N) σ) := fun k ↦ by
      have hneg := ((supermartingale_snellStopped hZ_meas hZ_int).neg.stoppedProcess
        hσ.1).stronglyAdapted k
      convert hneg.neg using 1; ext ω; simp [stoppedProcess]
    refine hM.congr hadp fun k ↦ ?_
    filter_upwards [hopt.snellCompensator_stoppedValue_ae_eq (Nat.zero_le N) hZ_meas hZ_int] with
      ω hω
    rw [snellCompensator_zero] at hω
    have hle_σ : min (k : WithTop ℕ) (σ ω) ≤ σ ω := min_le_right _ _
    have hle_N := hle_σ.trans (hσ.2.2 ω)
    lift min (k : WithTop ℕ) (σ ω) to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle_N with m hm
    lift σ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hσ.2.2 ω) with j hj
    rw [stoppedValue_of_eq hj.symm] at hω
    have hAm : snellCompensator Z ℱ μ N m ω = 0 :=
      le_antisymm ((monotone_snellCompensator Z ℱ μ N ω (WithTop.coe_le_coe.mp hle_σ)).trans_eq hω)
        (snellCompensator_nonneg Z ℱ μ N m ω)
    have hm' : min (k : WithTop ℕ) (σ ω) = WithTop.some m := by rw [← hj, ← hm]
    change stoppedValue (snellMartingalePart Z ℱ μ N) (fun ω' ↦ min (k : WithTop ℕ) (σ ω')) ω =
      stoppedValue (snellStopped Z ℱ μ N) (fun ω' ↦ min (k : WithTop ℕ) (σ ω')) ω
    rw [stoppedValue_of_eq (τ := fun ω' ↦ min (k : WithTop ℕ) (σ ω')) hm',
      stoppedValue_of_eq (τ := fun ω' ↦ min (k : WithTop ℕ) (σ ω')) hm',
      snellMartingalePart_def, hAm, add_zero]
  · rintro ⟨hZU, _, hmart⟩
    rw [isOptimalStopping_iff_integral_eq_snellEnvelope (Nat.zero_le N) hσ hZ_meas hZ_int]
    have hset := hmart.setIntegral_eq (Nat.zero_le N) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hset
    rw [show stoppedProcess (snellStopped Z ℱ μ N) σ 0 = snellEnvelope Z ℱ μ N 0 by
        ext ω; rw [stoppedProcess_eq_of_le (i := (0 : ℕ)) (hσ.2.1 ω),
          snellStopped_of_le Z ℱ μ (Nat.zero_le N) ω],
      show stoppedProcess (snellStopped Z ℱ μ N) σ N = stoppedValue (snellEnvelope Z ℱ μ N) σ by
        ext ω; rw [stoppedProcess_eq_of_ge (i := N) (hσ.2.2 ω)]
        exact stoppedValue_snellStopped_eq hσ.2.2 ω] at hset
    exact (integral_congr_ae hZU).trans hset.symm

end ExtremalRules

/-! ### Monotone One-Step Lookahead (OLA) Stopping Rule -/

section OneStepLookahead

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private noncomputable def oneStepLookaheadNat (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (N n : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if hn : n ≤ N then
    ({k ∈ Finset.Icc n N | k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω}).min'
      ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, Or.inl rfl⟩⟩
  else n

/-- The **one-step lookahead (OLA) stopping time** from date `n` to horizon `N`: stops at the
earliest date `k ∈ [n, N]` where either `k = N` or the one-step continuation expectation
`μ[Z (k + 1) | ℱ k]` does not exceed the immediate reward `Z k`. -/
noncomputable def oneStepLookahead (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : WithTop ℕ :=
  (oneStepLookaheadNat Z ℱ μ N n ω : WithTop ℕ)

/-- Explicit unfolding of `ProbabilityTheory.SnellProphet.oneStepLookahead`. -/
theorem oneStepLookahead_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) :
    oneStepLookahead Z ℱ μ N n ω = by
      classical
      exact if hn : n ≤ N then
        ((({k ∈ Finset.Icc n N | k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω}).min'
          ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, Or.inl rfl⟩⟩ : ℕ) : WithTop ℕ)
      else (n : WithTop ℕ) := by
  classical
  by_cases hn : n ≤ N <;> simp [oneStepLookahead, oneStepLookaheadNat, hn]

private lemma oneStepLookaheadNat_mem_filter {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N n : ℕ} (hn : n ≤ N) (ω : Ω) :
    oneStepLookaheadNat Z ℱ μ N n ω ∈ by
      classical exact {k ∈ Finset.Icc n N | k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω} := by
  classical
  simp only [oneStepLookaheadNat, hn, ↓reduceDIte]; exact Finset.min'_mem _ _

/-- `oneStepLookahead Z ℱ μ N n` is pointwise bounded below by `n`. -/
theorem le_oneStepLookahead (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : (n : WithTop ℕ) ≤ oneStepLookahead Z ℱ μ N n ω := by
  classical
  rw [oneStepLookahead]; norm_cast
  by_cases hn : n ≤ N
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (oneStepLookaheadNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω)).1).1
  · simp [oneStepLookaheadNat, hn]

/-- When `n ≤ N`, `oneStepLookahead Z ℱ μ N n` is pointwise bounded above by `N`. -/
theorem oneStepLookahead_le (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    {N n : ℕ} (hn : n ≤ N) (ω : Ω) : oneStepLookahead Z ℱ μ N n ω ≤ (N : WithTop ℕ) := by
  classical
  rw [oneStepLookahead]; norm_cast
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
    (oneStepLookaheadNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω)).1).2

/-- Sublevel characterization of `oneStepLookahead` at any pre-horizon date `m < N`. -/
theorem oneStepLookahead_le_iff_of_lt {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n m : ℕ} (hn : n ≤ N) (hm : m < N) {ω : Ω} :
    oneStepLookahead Z ℱ μ N n ω ≤ (m : WithTop ℕ) ↔
      ∃ k ∈ Finset.Icc n m, μ[Z (k + 1) | ℱ k] ω ≤ Z k ω := by
  classical
  rw [oneStepLookahead]; norm_cast
  refine ⟨fun hle ↦ ?_, fun ⟨k, hk, hcond⟩ ↦ ?_⟩
  · obtain ⟨hIcc, hcond⟩ := Finset.mem_filter.mp
      (oneStepLookaheadNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω)
    exact ⟨_, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hle⟩, hcond.resolve_left (by omega)⟩
  · obtain ⟨hnk, hkm⟩ := Finset.mem_Icc.mp hk
    refine (?_ : oneStepLookaheadNat Z ℱ μ N n ω ≤ k).trans hkm
    simp only [oneStepLookaheadNat, hn, ↓reduceDIte]
    exact Finset.min'_le _ k
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnk, hkm.trans hm.le⟩, Or.inr hcond⟩)

/-- `oneStepLookahead Z ℱ μ N n` is an `ℱ`-stopping time whenever `n ≤ N` and `Z` is adapted up
to `N`. -/
theorem isStoppingTime_oneStepLookahead {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n : ℕ} (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) :
    IsStoppingTime ℱ (oneStepLookahead Z ℱ μ N n) := fun m ↦ by
  let : MeasurableSpace Ω := ℱ m
  change MeasurableSet {ω : Ω | oneStepLookahead Z ℱ μ N n ω ≤ (m : WithTop ℕ)}
  rcases lt_or_ge m n with hmn | hnm
  · convert MeasurableSet.empty using 1; ext ω
    simpa using (WithTop.coe_lt_coe.mpr hmn).trans_le (le_oneStepLookahead Z ℱ μ N n ω)
  · rcases lt_or_ge m N with hmN | hNm
    · rw [show {ω | oneStepLookahead Z ℱ μ N n ω ≤ (m : WithTop ℕ)} =
          ⋃ k ∈ Finset.Icc n m, {ω | μ[Z (k + 1) | ℱ k] ω ≤ Z k ω} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        exact oneStepLookahead_le_iff_of_lt hnN hmN]
      refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      let : MeasurableSpace Ω := ℱ k
      exact ℱ.mono hkm _ (measurableSet_le stronglyMeasurable_condExp.measurable
        (hZ_meas k (hkm.trans hmN.le)).measurable)
    · convert MeasurableSet.univ using 1; ext ω
      simpa using (oneStepLookahead_le Z ℱ μ hnN ω).trans (WithTop.coe_le_coe.mpr hNm)

/-- `oneStepLookahead Z ℱ μ N n` is `[n, N]`-admissible whenever `n ≤ N`. -/
theorem isAdmissibleStoppingTime_oneStepLookahead {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N n : ℕ} (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) :
    IsAdmissibleStoppingTime ℱ n N (oneStepLookahead Z ℱ μ N n) :=
  ⟨isStoppingTime_oneStepLookahead hnN hZ_meas,
    le_oneStepLookahead Z ℱ μ N n, oneStepLookahead_le Z ℱ μ hnN⟩

/-- **Monotone stopping problem** (Chow–Robbins–Siegmund monotone case): the one-step lookahead
stopping regions `A_k = {ω | μ[Z (k + 1) | ℱ k] ω ≤ Z k ω}` are almost-everywhere nested
(`A_k ⊆ᵐ[μ] A_{k+1}`) for all `n ≤ k` with `k + 1 < N`. -/
def IsMonotoneStoppingProblem (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n N : ℕ) : Prop :=
  ∀ k, n ≤ k → k + 1 < N →
    ∀ᵐ ω ∂μ, μ[Z (k + 1) | ℱ k] ω ≤ Z k ω → μ[Z (k + 2) | ℱ (k + 1)] ω ≤ Z (k + 1) ω

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.IsMonotoneStoppingProblem`. -/
theorem isMonotoneStoppingProblem_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n N : ℕ) :
    IsMonotoneStoppingProblem Z ℱ μ n N =
      ∀ k, n ≤ k → k + 1 < N →
        ∀ᵐ ω ∂μ, μ[Z (k + 1) | ℱ k] ω ≤ Z k ω → μ[Z (k + 2) | ℱ (k + 1)] ω ≤ Z (k + 1) ω := by rfl

/-- Equivalence characterization of `ProbabilityTheory.SnellProphet.IsMonotoneStoppingProblem`. -/
@[simp, grind =]
theorem isMonotoneStoppingProblem_iff {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {n N : ℕ} :
    IsMonotoneStoppingProblem Z ℱ μ n N ↔
      ∀ k, n ≤ k → k + 1 < N →
        ∀ᵐ ω ∂μ, μ[Z (k + 1) | ℱ k] ω ≤ Z k ω → μ[Z (k + 2) | ℱ (k + 1)] ω ≤ Z (k + 1) ω := by rfl

private lemma snellEnvelope_eq_reward_on_ola {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {Z : ℕ → Ω → ℝ} {n N : ℕ}
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hmono : IsMonotoneStoppingProblem Z ℱ μ n N) {k : ℕ} (hnk : n ≤ k) (hkN : k < N) :
    ∀ᵐ ω ∂μ, μ[Z (k + 1) | ℱ k] ω ≤ Z k ω ↔ snellEnvelope Z ℱ μ N k ω = Z k ω := by
  have hmain : ∀ m, m ≤ N → n ≤ m →
      ∀ᵐ ω ∂μ, m < N → μ[Z (m + 1) | ℱ m] ω ≤ Z m ω → snellEnvelope Z ℱ μ N m ω = Z m ω := by
    intro m hmN
    refine backward_induction (P := fun j ↦ n ≤ j →
      ∀ᵐ ω ∂μ, j < N → μ[Z (j + 1) | ℱ j] ω ≤ Z j ω → snellEnvelope Z ℱ μ N j ω = Z j ω)
      (fun _ ↦ ae_of_all μ fun _ hlt ↦ absurd hlt (lt_irrefl _)) ?_ hmN
    intro j hjN ih hnj
    let A : Set Ω := {ω | μ[Z (j + 1) | ℱ j] ω ≤ Z j ω}
    have hA_meas : MeasurableSet[ℱ j] A := by
      let : MeasurableSpace Ω := ℱ j
      exact measurableSet_le stronglyMeasurable_condExp.measurable (hZ_meas j hjN.le).measurable
    have hUZ_on_A :
        A.indicator (snellEnvelope Z ℱ μ N (j + 1)) =ᵐ[μ] A.indicator (Z (j + 1)) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjN) with heq | hlt
      · exact ae_of_all μ fun ω ↦ by
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, ← Nat.succ_eq_add_one, heq,
              snellEnvelope_self]
          · simp [hω]
      · filter_upwards [hmono j hnj hlt, ih (hnj.trans (Nat.le_succ j))] with ω hstep hih
        by_cases hω : ω ∈ A
        · simpa [Set.indicator_of_mem hω] using hih hlt (hstep hω)
        · simp [hω]
    have hcond_eq : A.indicator (μ[snellEnvelope Z ℱ μ N (j + 1) | ℱ j]) =ᵐ[μ]
        A.indicator (μ[Z (j + 1) | ℱ j]) :=
      ((condExp_indicator (m := ℱ j) (integrable_snellEnvelope hZ_int hjN) hA_meas).symm.trans
        (condExp_congr_ae (m := ℱ j) hUZ_on_A)).trans
        (condExp_indicator (m := ℱ j) (hZ_int (j + 1) hjN) hA_meas)
    filter_upwards [hcond_eq] with ω hω _ hle
    have hcond_ω : μ[snellEnvelope Z ℱ μ N (j + 1) | ℱ j] ω = μ[Z (j + 1) | ℱ j] ω := by
      simpa [Set.indicator_of_mem (show ω ∈ A from hle)] using hω
    rw [snellEnvelope_of_lt Z ℱ μ hjN ω, hcond_ω, max_eq_left hle]
  have hrev := condExp_mono (m := ℱ k) (hZ_int (k + 1) hkN) (integrable_snellEnvelope hZ_int hkN)
    (ae_of_all μ (le_snellEnvelope Z ℱ μ N (k + 1)))
  filter_upwards [hmain k hkN.le hnk, hrev] with ω hfwd hle
  exact ⟨hfwd hkN, fun heq ↦ hle.trans ((condExp_snellEnvelope_succ_le hkN ω).trans_eq heq)⟩

/-- **Monotone One-Step Lookahead (OLA) coincidence**: in a monotone stopping problem on `[n, N]`,
the one-step lookahead rule coincides almost everywhere with `minimalOptStopping Z ℱ μ N n`. -/
theorem oneStepLookahead_ae_eq_minimalOptStopping {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {Z : ℕ → Ω → ℝ} {n N : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hmono : IsMonotoneStoppingProblem Z ℱ μ n N) :
    oneStepLookahead Z ℱ μ N n =ᵐ[μ] minimalOptStopping Z ℱ μ N n := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Ico n N,
      (μ[Z (k + 1) | ℱ k] ω ≤ Z k ω ↔ snellEnvelope Z ℱ μ N k ω = Z k ω) :=
    (Finset.eventually_all (Finset.Ico n N)).mpr fun k hk ↦
      snellEnvelope_eq_reward_on_ola hZ_meas hZ_int hmono
        (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  filter_upwards [hall] with ω hω
  refine le_antisymm ?_ ?_
  · have hmin_le := (isAdmissibleStoppingTime_minimalOptStopping (μ := μ) hnN hZ_meas).2.2 ω
    lift minimalOptStopping Z ℱ μ N n ω to ℕ using
      ne_top_of_le_ne_top WithTop.coe_ne_top hmin_le with m hm
    rcases eq_or_lt_of_le (show m ≤ N by simpa using WithTop.coe_le_coe.mp hmin_le) with rfl | hm_lt
    · exact oneStepLookahead_le Z ℱ μ hnN ω
    · refine (oneStepLookahead_le_iff_of_lt hnN hm_lt).mpr ?_
      obtain ⟨k, hk, heq⟩ := (minimalOptStopping_le_iff hnN hm_lt.le).mp (by rw [← hm]; simp)
      exact ⟨k, hk, (hω k (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Icc.mp hk).1, lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hm_lt⟩)).mpr heq⟩
  · have hola_le := oneStepLookahead_le Z ℱ μ hnN ω
    lift oneStepLookahead Z ℱ μ N n ω to ℕ using
      ne_top_of_le_ne_top WithTop.coe_ne_top hola_le with m hm
    rcases eq_or_lt_of_le (show m ≤ N by simpa using WithTop.coe_le_coe.mp hola_le) with rfl | hm_lt
    · exact (isAdmissibleStoppingTime_minimalOptStopping (μ := μ) hnN hZ_meas).2.2 ω
    · refine (minimalOptStopping_le_iff hnN hm_lt.le).mpr ?_
      obtain ⟨k, hk, hle⟩ := (oneStepLookahead_le_iff_of_lt hnN hm_lt).mp (by rw [← hm]; simp)
      exact ⟨k, hk, (hω k (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Icc.mp hk).1, lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hm_lt⟩)).mp hle⟩

/-- **Monotone One-Step Lookahead (OLA) optimality theorem**: in any monotone stopping problem on
`[n, N]`, `oneStepLookahead Z ℱ μ N n` is an optimal stopping time. -/
theorem isOptimalStopping_oneStepLookahead {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {n N : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hmono : IsMonotoneStoppingProblem Z ℱ μ n N) :
    IsOptimalStopping Z ℱ μ n N (oneStepLookahead Z ℱ μ N n) := by
  have hadm := isAdmissibleStoppingTime_oneStepLookahead (μ := μ) hnN hZ_meas
  rw [isOptimalStopping_iff_integral_eq_snellEnvelope hnN hadm hZ_meas hZ_int]
  have hae : stoppedValue Z (oneStepLookahead Z ℱ μ N n) =ᵐ[μ]
      stoppedValue Z (minimalOptStopping Z ℱ μ N n) := by
    filter_upwards [oneStepLookahead_ae_eq_minimalOptStopping hnN hZ_meas hZ_int hmono] with ω hω
    simp [stoppedValue, hω]
  exact (integral_congr_ae hae).trans
    (integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int).symm

end OneStepLookahead

/-! ### Markovian Bellman Value Function and Snell Envelope Reduction -/

section MarkovianBellman

variable {Ω S : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace S]

private noncomputable def markovBellmanAux (g : ℕ → S → ℝ) (κ : Kernel S S) (N : ℕ) : ℕ → S → ℝ
  | 0 => g N
  | k + 1 => fun x ↦ max (g (N - (k + 1)) x) (∫ y, markovBellmanAux g κ N k y ∂κ x)

/-- Finite-horizon **Markovian Bellman value function** `V_n(x)` for a (possibly time-dependent)
state reward `g : ℕ → S → ℝ` and Markov transition kernel `κ : Kernel S S`: equals `g n x` for
`N ≤ n`, and satisfies the backward dynamic programming equation
`V_n(x) = max (g n x) (∫ y, V_{n+1} y ∂κ x)` for `n < N`. -/
noncomputable def markovBellmanValue (g : ℕ → S → ℝ) (κ : Kernel S S) (N n : ℕ) (x : S) : ℝ :=
  if n ≤ N then markovBellmanAux g κ N (N - n) x else g n x

/-- Backward dynamic programming characterization of `markovBellmanValue`. -/
theorem markovBellmanValue_def (g : ℕ → S → ℝ) (κ : Kernel S S) (N n : ℕ) (x : S) :
    markovBellmanValue g κ N n x =
      if n ≤ N then
        if n = N then g N x
        else max (g n x) (∫ y, markovBellmanValue g κ N (n + 1) y ∂κ x)
      else g n x := by
  by_cases hn : n ≤ N
  · by_cases heq : n = N
    · subst heq; simp [markovBellmanValue, markovBellmanAux]
    · have hlt : n < N := lt_of_le_of_ne hn heq
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      have hfn : markovBellmanValue g κ N (n + 1) = markovBellmanAux g κ N k := by
        ext y; simp [markovBellmanValue, show n + 1 ≤ N from hlt, show N - (n + 1) = k by omega]
      rw [markovBellmanValue, ite_eq_left_iff.mpr fun h ↦ absurd hn h,
        ite_eq_left_iff.mpr fun h ↦ absurd hn h, ite_eq_right_iff.mpr fun h ↦ absurd h heq,
        hk, markovBellmanAux, show N - (k + 1) = n by omega, ← hfn]
  · simp [markovBellmanValue, hn]

/-- At the terminal horizon `N`, `markovBellmanValue g κ N N` equals `g N`. -/
@[simp, grind =]
theorem markovBellmanValue_self (g : ℕ → S → ℝ) (κ : Kernel S S) (N : ℕ) (x : S) :
    markovBellmanValue g κ N N x = g N x := by simp [markovBellmanValue_def]

/-- Beyond the horizon (`N ≤ n`), `markovBellmanValue g κ N n` equals `g n`. -/
theorem markovBellmanValue_of_ge (g : ℕ → S → ℝ) (κ : Kernel S S) {N n : ℕ} (hn : N ≤ n) (x : S) :
    markovBellmanValue g κ N n x = g n x := by
  rw [markovBellmanValue_def]; rcases eq_or_lt_of_le hn with rfl | hlt <;> simp [not_le_of_gt, *]

/-- One-step Markovian Bellman recursion for `n < N`. -/
theorem markovBellmanValue_of_lt (g : ℕ → S → ℝ) (κ : Kernel S S) {N n : ℕ} (hn : n < N) (x : S) :
    markovBellmanValue g κ N n x = max (g n x) (∫ y, markovBellmanValue g κ N (n + 1) y ∂κ x) := by
  rw [markovBellmanValue_def]; simp [hn.le, hn.ne]

/-- If `g k` is measurable and bounded for every `k ≤ N` and `κ` is a Markov kernel, then
`markovBellmanValue g κ N k` is measurable and bounded for every `k ≤ N`. -/
theorem measurable_and_bounded_markovBellmanValue {g : ℕ → S → ℝ} {κ : Kernel S S}
    [IsMarkovKernel κ] {N : ℕ} (hg_meas : ∀ k ≤ N, Measurable (g k))
    (hg_bdd : ∀ k ≤ N, ∃ C : ℝ, ∀ x, ‖g k x‖ ≤ C) {k : ℕ} (hk : k ≤ N) :
    Measurable (markovBellmanValue g κ N k) ∧
      ∃ C : ℝ, ∀ x, ‖markovBellmanValue g κ N k x‖ ≤ C := by
  refine backward_induction
    (P := fun m ↦ Measurable (markovBellmanValue g κ N m) ∧
      ∃ C : ℝ, ∀ x, ‖markovBellmanValue g κ N m x‖ ≤ C) ?_ ?_ hk
  · rw [show markovBellmanValue g κ N N = g N from funext (markovBellmanValue_self g κ N)]
    exact ⟨hg_meas N le_rfl, hg_bdd N le_rfl⟩
  · intro m hm ⟨hm1_meas, C1, hC1⟩
    obtain ⟨C0, hC0⟩ := hg_bdd m hm.le
    have hint_meas : Measurable (fun x ↦ ∫ y, markovBellmanValue g κ N (m + 1) y ∂κ x) :=
      ((hm1_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable
    rw [show markovBellmanValue g κ N m =
        fun x ↦ max (g m x) (∫ y, markovBellmanValue g κ N (m + 1) y ∂κ x) from
      funext (markovBellmanValue_of_lt g κ hm)]
    refine ⟨(hg_meas m hm.le).max hint_meas, max C0 C1, fun x ↦ ?_⟩
    have hI_le : ‖∫ y, markovBellmanValue g κ N (m + 1) y ∂κ x‖ ≤ C1 :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const C1) (ae_of_all _ hC1)).trans_eq (by simp)
    rw [Real.norm_eq_abs, abs_le]
    have hg_abs := abs_le.mp (by simpa [Real.norm_eq_abs] using hC0 x)
    have hI_abs := abs_le.mp (by simpa [Real.norm_eq_abs] using hI_le)
    exact ⟨le_trans (by linarith [le_max_left C0 C1]) (le_max_left _ _),
      max_le (hg_abs.2.trans (le_max_left C0 C1)) (hI_abs.2.trans (le_max_right C0 C1))⟩

/-- **Markovian Bellman reduction**: for any filtered homogeneous Markov chain
`TauCeti.Probability.IsMarkovChain ℱ X κ μ` and bounded measurable state rewards
`g : ℕ → S → ℝ`, the finite-horizon Snell envelope of `k ↦ g k (X k)` coincides almost everywhere
with `k ↦ markovBellmanValue g κ N k (X k)`. -/
theorem markovian_bellman_value_eq_snell {ℱ : Filtration ℕ m0} {X : ℕ → Ω → S}
    {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure Ω}
    (hX : TauCeti.Probability.IsMarkovChain ℱ X κ μ) {g : ℕ → S → ℝ} {N : ℕ}
    (hg_meas : ∀ k ≤ N, Measurable (g k))
    (hg_bdd : ∀ k ≤ N, ∃ C : ℝ, ∀ x, ‖g k x‖ ≤ C) {k : ℕ} (hk : k ≤ N) :
    snellEnvelope (fun m ω ↦ g m (X m ω)) ℱ μ N k =ᵐ[μ]
      fun ω ↦ markovBellmanValue g κ N k (X k ω) := by
  refine backward_induction
    (P := fun m ↦ snellEnvelope (fun j ω ↦ g j (X j ω)) ℱ μ N m =ᵐ[μ]
      fun ω ↦ markovBellmanValue g κ N m (X m ω))
    (ae_of_all μ fun _ ↦ by simp [snellEnvelope_self, markovBellmanValue_self]) ?_ hk
  intro m hm ih
  obtain ⟨hV_meas, hV_bdd⟩ := measurable_and_bounded_markovBellmanValue (κ := κ) hg_meas hg_bdd hm
  have hcond := (condExp_congr_ae (m := ℱ m) ih).trans
    (hX.condExp_eq m (markovBellmanValue g κ N (m + 1)) hV_meas hV_bdd)
  filter_upwards [hcond] with ω hω
  rw [snellEnvelope_of_lt _ ℱ μ hm ω, markovBellmanValue_of_lt g κ hm (X m ω), hω]

end MarkovianBellman

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩

private def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i <;> cases j <;> first | exact bot_le | exact le_rfl | omega
  le' i := by cases i <;> first | exact bot_le | exact le_top

private lemma integral_coinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂coinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [coinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]; simp [smul_eq_mul]

private lemma condExp_coinFiltration_zero (f : Bool → ℝ) :
    coinMeasure[f | coinFiltration 0] = fun _ ↦ (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  change coinMeasure[f | ⊥] = _; simp [condExp_bot, integral_coinMeasure]

private def fairMartingaleReward : ℕ → Bool → ℝ
  | 0, _ => 1
  | _, b => if b then 2 else 0

private lemma stronglyAdapted_coinFiltration {Z : ℕ → Bool → ℝ} (c : ℝ)
    (hZ0 : ∀ b, Z 0 b = c) : StronglyAdapted coinFiltration Z := fun k ↦ by
  cases k with
  | zero => change StronglyMeasurable[⊥] (Z 0); rw [funext hZ0]; exact stronglyMeasurable_const
  | succ _ =>
    change StronglyMeasurable[⊤] (Z (_ + 1)); let : MeasurableSpace Bool := ⊤
    exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

/-- Sharpness witness for strict separation `minimalOptStopping < maximalOptStopping`: on the
fair-coin space `Bool` with horizon `N = 1`, `Z 0 ≡ 1` and `Z 1 b = if b then 2 else 0`, both
`0` (`minimalOptStopping`) and `1` (`maximalOptStopping`) are optimal stopping times with
`minimalOptStopping < maximalOptStopping` everywhere. -/
theorem exists_strictly_separated_extremal_optimal_stopping :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧ Z 1 true ≠ Z 1 false ∧
      minimalOptStopping Z ℱ μ 1 0 = (fun _ ↦ (0 : WithTop ℕ)) ∧
      maximalOptStopping Z ℱ μ 1 0 = (fun _ ↦ (1 : WithTop ℕ)) ∧
      (∀ b, minimalOptStopping Z ℱ μ 1 0 b < maximalOptStopping Z ℱ μ 1 0 b) ∧
      IsOptimalStopping Z ℱ μ 0 1 (minimalOptStopping Z ℱ μ 1 0) ∧
      IsOptimalStopping Z ℱ μ 0 1 (maximalOptStopping Z ℱ μ 1 0) := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have hadp := stronglyAdapted_coinFiltration (Z := fairMartingaleReward) 1 (fun _ ↦ rfl)
  have hint : ∀ k ≤ 1, Integrable (fairMartingaleReward k) coinMeasure := fun _ _ ↦ .of_finite
  have hcond1 : coinMeasure[snellEnvelope fairMartingaleReward coinFiltration coinMeasure 1 1 |
      coinFiltration 0] = fun _ ↦ (1 : ℝ) := by
    rw [funext (snellEnvelope_self fairMartingaleReward coinFiltration coinMeasure 1),
      condExp_coinFiltration_zero]; ext _; norm_num [fairMartingaleReward]
  have hU0 : ∀ b, snellEnvelope fairMartingaleReward coinFiltration coinMeasure 1 0 b = 1 :=
    fun b ↦ by
      rw [snellEnvelope_of_lt _ coinFiltration coinMeasure zero_lt_one, zero_add, hcond1]
      norm_num [fairMartingaleReward]
  have hmin : minimalOptStopping fairMartingaleReward coinFiltration coinMeasure 1 0 =
      fun _ ↦ (0 : WithTop ℕ) := by
    ext b; exact firstOptimalStoppingTime_eq_of_snellEnvelope_le zero_le_one
      (by simp [hU0 b, fairMartingaleReward])
  have hA1 : ∀ b, snellCompensator fairMartingaleReward coinFiltration coinMeasure 1 1 b = 0 :=
    fun b ↦ by
      rw [snellCompensator_succ_of_lt _ coinFiltration coinMeasure zero_lt_one,
        snellCompensator_zero, hU0 b, hcond1]; norm_num
  have hmax : maximalOptStopping fairMartingaleReward coinFiltration coinMeasure 1 0 =
      fun _ ↦ (1 : WithTop ℕ) := by
    ext b
    refine le_antisymm (maximalOptStopping_le _ coinFiltration coinMeasure zero_le_one b) ?_
    by_contra! hlt
    have hle0 : maximalOptStopping fairMartingaleReward coinFiltration coinMeasure 1 0 b ≤
        (0 : WithTop ℕ) := by
      have hcoe : maximalOptStopping fairMartingaleReward coinFiltration coinMeasure 1 0 b =
          (maximalOptNat fairMartingaleReward coinFiltration coinMeasure 1 0 b : WithTop ℕ) := rfl
      rw [hcoe] at hlt ⊢; norm_cast at hlt ⊢; omega
    have hgt := (maximalOptStopping_le_iff_of_lt le_rfl zero_lt_one).mp hle0
    rw [snellCompensator_zero, zero_add, hA1 b] at hgt; exact lt_irrefl 0 hgt
  exact ⟨coinMeasure, coinFiltration, fairMartingaleReward, isProbabilityMeasure_coinMeasure,
    hadp, by simp [fairMartingaleReward], hmin, hmax, fun b ↦ by rw [hmin, hmax]; simp,
    isOptimalStopping_minimalOptStopping zero_le_one (fun k _ ↦ hadp k) hint,
    isOptimalStopping_maximalOptStopping zero_le_one (fun k _ ↦ hadp k) hint⟩

/-- Positive non-constant witness for `IsMonotoneStoppingProblem` on `Bool` over horizon `N = 2`. -/
theorem exists_isMonotoneStoppingProblem_nonconst :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧ Z 1 true ≠ Z 1 false ∧
      IsMonotoneStoppingProblem Z ℱ μ 0 2 ∧
      IsOptimalStopping Z ℱ μ 0 2 (oneStepLookahead Z ℱ μ 2 0) := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let Z : ℕ → Bool → ℝ := fun k b ↦ match k with
    | 0 => 0 | 1 => if b then 2 else 0 | _ => if b then 1 else 0
  have hadp : StronglyAdapted coinFiltration Z := stronglyAdapted_coinFiltration 0 (fun _ ↦ rfl)
  have hint : ∀ k ≤ 2, Integrable (Z k) coinMeasure := fun _ _ ↦ .of_finite
  have hmono : IsMonotoneStoppingProblem Z coinFiltration coinMeasure 0 2 := by
    intro k _ hk1
    obtain rfl : k = 0 := by omega
    have hcond0 : coinMeasure[Z 1 | coinFiltration 0] = fun _ ↦ (1 : ℝ) := by
      rw [condExp_coinFiltration_zero]; ext _; norm_num [Z]
    exact ae_of_all coinMeasure fun b hle ↦ by rw [hcond0] at hle; norm_num [Z] at hle
  exact ⟨coinMeasure, coinFiltration, Z, isProbabilityMeasure_coinMeasure, hadp, by simp [Z],
    hmono, isOptimalStopping_oneStepLookahead (Nat.zero_le 2) (fun k _ ↦ hadp k) hint hmono⟩

/-- Negative witness for `IsMonotoneStoppingProblem`: a reward process whose one-step lookahead
region shrinks from date `0` (`Z 0 = 2 ≥ E[Z 1] = 1`) to date `1` (`Z 1 = 1 < Z 2 = 3`). -/
theorem exists_not_isMonotoneStoppingProblem :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧ ¬ IsMonotoneStoppingProblem Z ℱ μ 0 2 := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let Z : ℕ → Bool → ℝ := fun k _ ↦ match k with | 0 => 2 | 1 => 1 | _ => 3
  have hadp : StronglyAdapted coinFiltration Z := stronglyAdapted_coinFiltration 2 (fun _ ↦ rfl)
  refine ⟨coinMeasure, coinFiltration, Z, isProbabilityMeasure_coinMeasure, hadp, fun hmono ↦ ?_⟩
  have hcond0 : coinMeasure[Z 1 | coinFiltration 0] = fun _ ↦ (1 : ℝ) := by
    rw [condExp_coinFiltration_zero]; ext _; norm_num [Z]
  have hcond1 : coinMeasure[Z 2 | coinFiltration 1] = Z 2 :=
    condExp_of_stronglyMeasurable (coinFiltration.le 1) (hadp 2) .of_finite
  have hfalse : ∀ᵐ b ∂coinMeasure, False := by
    filter_upwards [hmono 0 le_rfl (by omega : 0 + 1 < 2)] with b hb
    rw [hcond0, hcond1] at hb; have : (3 : ℝ) ≤ 1 := hb (by norm_num [Z]); linarith
  have huniv : coinMeasure Set.univ = 0 := by simpa [ae_iff] using hfalse
  rw [measure_univ] at huniv; exact one_ne_zero huniv

/-- Non-vacuity witness for `markovian_bellman_value_eq_snell`: the canonical two-state Markov
chain `TauCeti.Probability.markovChainLaw` on `Bool` with flip kernel `κ b = dirac (!b)` and
reward `g _ b = if b then 2 else 0` over horizon `N = 1` attains `markovBellmanValue g κ 1 0 b = 2`
for both states `b : Bool`. -/
theorem exists_markovian_bellman_witness :
    ∃ (ν : Measure Bool) (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (g : ℕ → Bool → ℝ),
      IsProbabilityMeasure ν ∧
      (∀ b, markovBellmanValue g κ 1 0 b = 2) ∧
      snellEnvelope (fun m (x : ℕ → Bool) ↦ g m (x m)) Filtration.piLE
        (TauCeti.Probability.markovChainLaw ν κ) 1 0 =ᵐ[TauCeti.Probability.markovChainLaw ν κ]
        fun x ↦ markovBellmanValue g κ 1 0 (x 0) := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let κ : Kernel Bool Bool := Kernel.deterministic (fun b : Bool ↦ !b) (by fun_prop)
  let g : ℕ → Bool → ℝ := fun _ b ↦ if b then 2 else 0
  have hV0 : ∀ b : Bool, markovBellmanValue g κ 1 0 b = 2 := fun b ↦ by
    rw [markovBellmanValue_of_lt g κ zero_lt_one, zero_add,
      funext (markovBellmanValue_self g κ 1)]
    simp [κ, g, Kernel.deterministic_apply, integral_dirac]; cases b <;> norm_num
  have hchain := TauCeti.Probability.isMarkovChain_markovChainLaw coinMeasure κ
  have hae := markovian_bellman_value_eq_snell hchain (g := g) (N := 1)
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ ⟨2, fun b ↦ by cases b <;> norm_num [g]⟩) (Nat.zero_le 1)
  exact ⟨coinMeasure, κ, inferInstance, g, isProbabilityMeasure_coinMeasure, hV0, hae⟩

end Witnesses

end ProbabilityTheory.SnellProphet
