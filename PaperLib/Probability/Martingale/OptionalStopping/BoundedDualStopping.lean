module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Dual-Pairing Conditional Expectations and Bounded Optional Stopping

Continuous-dual conditional expectation integrability and vanishing under strongly measurable
bounded pairings on real normed spaces, together with bounded optional-stopping identities for
discrete-time martingale and supermartingale difference sums:

- `MeasureTheory.integrable_dual_apply`: integrability of `ω ↦ Δ ω (X ω)` for integrable
  `Δ : Ω → StrongDual ℝ E` and `m`-strongly measurable uniformly bounded `X : Ω → E` (`m ≤ m0`).
- `MeasureTheory.condExp_dual_apply`: pull-out identity
  `μ[fun ω ↦ Δ ω (X ω) | m] =ᵐ[μ] fun ω ↦ μ[Δ | m] ω (X ω)` for `m`-strongly measurable a.e.
  bounded `X : Ω → E`.
- `MeasureTheory.condExp_dual_apply_eq_zero`: `μ[fun ω ↦ Δ ω (X ω) | m] =ᵐ[μ] 0` when
  `μ[Δ | m] =ᵐ[μ] 0`.
- `MeasureTheory.integral_sum_range_lt_stopping_eq_sum_condExp`: bounded optional-stopping
  decomposition expressing `∫ ω, ∑ i ∈ Finset.range (τ ω), β i ω ∂μ` as a sum of set integrals
  of `μ[β i | ℱ i]` over `{ω | i < τ ω}`.
- `MeasureTheory.integral_sum_range_lt_stopping_eq_zero` and
  `MeasureTheory.integral_sum_range_lt_stopping_le_zero`: bounded optional-stopping vanishing and
  nonpositivity for sums `∑ i ∈ Finset.range (τ ω), β i ω` up to a bounded stopping time `τ ≤ K`.

## Main declarations

- `MeasureTheory.integrable_dual_apply`,
  `MeasureTheory.condExp_dual_apply`,
  `MeasureTheory.condExp_dual_apply_eq_zero`,
  `MeasureTheory.integral_sum_range_lt_stopping_eq_sum_condExp`,
  `MeasureTheory.integral_sum_range_lt_stopping_eq_zero`,
  `MeasureTheory.integral_sum_range_lt_stopping_le_zero`.
-/

public section

open Filter Set
open scoped MeasureTheory Topology

namespace MeasureTheory

section DualCondExp

variable {Ω E : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual pairing `ω ↦ Δ ω (X ω)` is integrable when `Δ : Ω → StrongDual ℝ E` is integrable
and `X : Ω → E` is `m`-strongly measurable and uniformly bounded (`m ≤ m0`). -/
theorem integrable_dual_apply (hm : m ≤ m0) {Δ : Ω → StrongDual ℝ E} {X : Ω → E}
    (hΔ : Integrable Δ μ) (hX_meas : StronglyMeasurable[m] X)
    (hX_bdd : ∃ R, ∀ ω, ‖X ω‖ ≤ R) :
    Integrable (fun ω ↦ Δ ω (X ω)) μ := by
  obtain ⟨R, hR⟩ := hX_bdd
  have h := (ContinuousLinearMap.apply ℝ ℝ).integrable_of_bilin_of_bdd_left R
    (hX_meas.mono hm).aestronglyMeasurable (ae_of_all _ hR) hΔ
  simpa only [ContinuousLinearMap.apply_apply] using h

/-- Pull-out identity for continuous-dual pairings: if `Δ : Ω → StrongDual ℝ E` is integrable
and `X : Ω → E` is `m`-strongly measurable and a.e. bounded (`m ≤ m0`), then
`μ[fun ω ↦ Δ ω (X ω) | m] =ᵐ[μ] fun ω ↦ μ[Δ | m] ω (X ω)`. -/
theorem condExp_dual_apply (hm : m ≤ m0) [IsFiniteMeasure μ] {Δ : Ω → StrongDual ℝ E}
    {X : Ω → E} (hΔ : Integrable Δ μ) (hX_meas : StronglyMeasurable[m] X)
    (hX_bdd : ∃ R, ∀ᵐ ω ∂μ, ‖X ω‖ ≤ R) :
    μ[fun ω ↦ Δ ω (X ω) | m] =ᵐ[μ] fun ω ↦ μ[Δ | m] ω (X ω) := by
  obtain ⟨R, hR⟩ := hX_bdd
  have h := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.apply ℝ ℝ) hm
    hX_meas hΔ R hR
  simpa only [ContinuousLinearMap.apply_apply] using h

/-- If `μ[Δ | m] =ᵐ[μ] 0` and `X` is `m`-strongly measurable and uniformly bounded, then
`μ[fun ω ↦ Δ ω (X ω) | m] =ᵐ[μ] 0`. -/
theorem condExp_dual_apply_eq_zero (hm : m ≤ m0) [IsFiniteMeasure μ]
    {Δ : Ω → StrongDual ℝ E} {X : Ω → E} (hΔ : Integrable Δ μ)
    (hΔ_cond : μ[Δ | m] =ᵐ[μ] 0) (hX_meas : StronglyMeasurable[m] X)
    (hX_bdd : ∃ R, ∀ ω, ‖X ω‖ ≤ R) :
    μ[fun ω ↦ Δ ω (X ω) | m] =ᵐ[μ] 0 := by
  obtain ⟨R, hR⟩ := hX_bdd
  filter_upwards [condExp_dual_apply hm hΔ hX_meas ⟨R, ae_of_all μ hR⟩, hΔ_cond] with ω hω hω0
  rw [hω, hω0]
  simp

end DualCondExp

section OptionalStopping

/-- **Bounded optional-stopping decomposition**: if `τ ≤ K` is a bounded stopping time for
`ℱ : Filtration ℕ m0` and `β : ℕ → Ω → ℝ` is integrable for `i < K`, then
`∫ ω, ∑ i ∈ Finset.range (τ ω), β i ω ∂μ` equals
`∑ i ∈ Finset.range K, ∫ ω in {ω | i < τ ω}, μ[β i | ℱ i] ω ∂μ`. -/
theorem integral_sum_range_lt_stopping_eq_sum_condExp {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0)
    {τ : Ω → ℕ} {K : ℕ} (hτ_le : ∀ ω, τ ω ≤ K)
    (hτ_meas : ∀ n, MeasurableSet[ℱ n] {ω | τ ω ≤ n}) {β : ℕ → Ω → ℝ}
    (hβ_int : ∀ i < K, Integrable (β i) μ) :
    ∫ ω, ∑ i ∈ Finset.range (τ ω), β i ω ∂μ =
      ∑ i ∈ Finset.range K, ∫ ω in {ω | i < τ ω}, μ[β i | ℱ i] ω ∂μ := by
  have hrew :
      (fun ω ↦ ∑ i ∈ Finset.range (τ ω), β i ω) =
        fun ω ↦ ∑ i ∈ Finset.range K, ({ω' | i < τ ω'}.indicator (β i)) ω := by
    ext ω
    have hfilt : (Finset.range K).filter (fun i ↦ i < τ ω) = Finset.range (τ ω) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (hτ_le ω), h⟩⟩
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i < τ ω
    · simp [Set.indicator_of_mem, hi]
    · simp [Set.indicator_of_notMem, hi]
  have hAi : ∀ i, MeasurableSet[ℱ i] {ω | i < τ ω} := fun i ↦ by
    have hset : {ω | i < τ ω} = {ω | τ ω ≤ i}ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hset]
    exact (hτ_meas i).compl
  rw [hrew, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiK : i < K := Finset.mem_range.mp hi
    rw [integral_indicator (ℱ.le i _ (hAi i)),
      setIntegral_condExp (ℱ.le i) (hβ_int i hiK) (hAi i)]
  · intro i hi
    have hiK : i < K := Finset.mem_range.mp hi
    exact (hβ_int i hiK).indicator (ℱ.le i _ (hAi i))

/-- **Bounded optional-stopping martingale vanishing**: if `τ ≤ K` is a bounded stopping time for
`ℱ : Filtration ℕ m0` and `β : ℕ → Ω → ℝ` is an integrable martingale difference sequence
(`μ[β i | ℱ i] =ᵐ[μ] 0` for `i < K`), then `∫ ω, ∑ i ∈ Finset.range (τ ω), β i ω ∂μ = 0`. -/
theorem integral_sum_range_lt_stopping_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {τ : Ω → ℕ} {K : ℕ}
    (hτ_le : ∀ ω, τ ω ≤ K) (hτ_meas : ∀ n, MeasurableSet[ℱ n] {ω | τ ω ≤ n})
    {β : ℕ → Ω → ℝ} (hβ_int : ∀ i < K, Integrable (β i) μ)
    (hβ_cond : ∀ i < K, μ[β i | ℱ i] =ᵐ[μ] 0) :
    ∫ ω, ∑ i ∈ Finset.range (τ ω), β i ω ∂μ = 0 := by
  rw [integral_sum_range_lt_stopping_eq_sum_condExp ℱ hτ_le hτ_meas hβ_int]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hiK : i < K := Finset.mem_range.mp hi
  have hAi_m0 : MeasurableSet[m0] {ω | i < τ ω} := by
    have hset : {ω | i < τ ω} = {ω | τ ω ≤ i}ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hset]
    exact ℱ.le i _ (hτ_meas i).compl
  rw [setIntegral_congr_ae hAi_m0 ((hβ_cond i hiK).mono fun _ h _ ↦ h)]
  simp

/-- **Bounded optional-stopping supermartingale inequality**: if `τ ≤ K` is a bounded stopping
time for `ℱ : Filtration ℕ m0` and `β : ℕ → Ω → ℝ` satisfies `μ[β i | ℱ i] ≤ᵐ[μ] 0` for
`i < K`, then `∫ ω, ∑ i ∈ Finset.range (τ ω), β i ω ∂μ ≤ 0`. -/
theorem integral_sum_range_lt_stopping_le_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {τ : Ω → ℕ} {K : ℕ}
    (hτ_le : ∀ ω, τ ω ≤ K) (hτ_meas : ∀ n, MeasurableSet[ℱ n] {ω | τ ω ≤ n})
    {β : ℕ → Ω → ℝ} (hβ_int : ∀ i < K, Integrable (β i) μ)
    (hβ_cond : ∀ i < K, μ[β i | ℱ i] ≤ᵐ[μ] 0) :
    ∫ ω, ∑ i ∈ Finset.range (τ ω), β i ω ∂μ ≤ 0 := by
  rw [integral_sum_range_lt_stopping_eq_sum_condExp ℱ hτ_le hτ_meas hβ_int]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  have hiK : i < K := Finset.mem_range.mp hi
  have hAi_m0 : MeasurableSet[m0] {ω | i < τ ω} := by
    have hset : {ω | i < τ ω} = {ω | τ ω ≤ i}ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hset]
    exact ℱ.le i _ (hτ_meas i).compl
  exact setIntegral_nonpos_ae hAi_m0 ((hβ_cond i hiK).mono fun _ h _ ↦ h)

end OptionalStopping

end MeasureTheory
