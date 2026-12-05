module

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import PaperLib.Statistics.Sequential.StitchedBoundary
public import PaperLib.Statistics.CoinBetting.MixtureMartingale
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Sub-Gaussian, Normal-Mixture, Stitched LIL, Empirical-Variance, and Betting CS

Anytime-valid confidence sequences on filtered probability spaces, building on
`PaperLib.Statistics.Sequential` and `PaperLib.Statistics.CoinBetting.MixtureMartingale`:

1. **Coverage API**: simultaneous coverage on `ℕ` and `t ≥ 1`, bidirectional equivalence, and
   optional stopping (`measureReal_stoppedValue_mem_ge_of_isConfidenceSequence`).
2. **Conditionally sub-Gaussian supermartingales**: `subgaussianExpSupermartingale` and conditional
   MGF test supermartingale / e-process criteria for additive increments.
3. **Robbins normal-mixture CS**: `gaussianMixtureProcess`, exact Gaussian mixture integral identity
   `gaussianMixtureProcess_eq_integral`, `gaussianMixtureRadius`, `gaussianMixtureMeanCS`, and
   `gaussianMixture_confidenceSequence`.
4. **Epoch-geometric stitched LIL CS**: `stitchedLILConfidenceSeq`,
   `stitched_iteratedLog_confidenceSequence`, and `O(√((log log v + log(1/α)) / v))` bounds.
5. **Empirical-variance & bounded-betting CS**: `empiricalVarianceConfidenceSeq`,
   `empiricalVariance_confidenceSequence`, `boundedBettingConfidenceSeq`, and
   `boundedBetting_confidenceSequence`.
6. **Non-degenerate infinite-horizon witnesses**: shifted i.i.d. Rademacher and i.i.d. Bernoulli
   product-space witnesses for all four confidence sequences.

All proofs use standard Lean axioms only.
-/

namespace PaperLib.Statistics.Confidence.AnytimeValid

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
public section
/-! ### Section 1: Time-uniform confidence sequence coverage API -/

section CoverageAPI
variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω} {C : ℕ → Ω → Set Θ} {α : ℝ}
/-- The time-uniform miscoverage event `{ω | ∃ t : ℕ, θ ∉ C t ω}` of a confidence sequence is
measurable. -/
theorem measurableSet_exists_notMem_of_isConfidenceSequence
    (h : IsConfidenceSequence ℱ P C α) (θ : Θ) :
    MeasurableSet {ω | ∃ t : ℕ, θ ∉ C t ω} := by
  have heq : {ω | ∃ t : ℕ, θ ∉ C t ω} = ⋃ t : ℕ, {ω | θ ∉ C t ω} := by ext ω; simp
  rw [heq]; exact MeasurableSet.iUnion fun t ↦ ℱ.le t _ (h.measurableSet_notMem θ t)

/-- The time-uniform coverage event `{ω | ∀ t : ℕ, θ ∈ C t ω}` of a confidence sequence is
measurable. -/
theorem measurableSet_forall_mem_of_isConfidenceSequence
    (h : IsConfidenceSequence ℱ P C α) (θ : Θ) :
    MeasurableSet {ω | ∀ t : ℕ, θ ∈ C t ω} := by
  have heq : {ω | ∀ t : ℕ, θ ∈ C t ω} = ({ω | ∃ t : ℕ, θ ∉ C t ω})ᶜ := by ext ω; simp
  rw [heq]; exact (measurableSet_exists_notMem_of_isConfidenceSequence h θ).compl

/-- **Simultaneous time-uniform coverage**: every `(1 - α)`-confidence sequence covers the true
parameter simultaneously at all times `t : ℕ` with probability at least `1 - α`. -/
theorem measureReal_forall_mem_ge_of_isConfidenceSequence
    (h : IsConfidenceSequence ℱ P C α) (θ : Θ) [IsProbabilityMeasure (P θ)] :
    1 - α ≤ (P θ).real {ω | ∀ t : ℕ, θ ∈ C t ω} := by
  have hcompl : {ω | ∀ t : ℕ, θ ∈ C t ω} = ({ω | ∃ t : ℕ, θ ∉ C t ω})ᶜ := by ext ω; simp
  rw [hcompl, measureReal_compl (measurableSet_exists_notMem_of_isConfidenceSequence h θ),
    probReal_univ]
  linarith [h.measureReal_exists_notMem_le θ]

/-- **Simultaneous positive-time coverage**: every `(1 - α)`-confidence sequence covers the true
parameter simultaneously at all times `t ≥ 1` with probability at least `1 - α`. -/
theorem measureReal_forall_pos_mem_ge_of_isConfidenceSequence
    (h : IsConfidenceSequence ℱ P C α) (θ : Θ) [IsProbabilityMeasure (P θ)] :
    1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ C t ω} :=
  (measureReal_forall_mem_ge_of_isConfidenceSequence h θ).trans
    (measureReal_mono (fun _ hω t _ ↦ hω t) (measure_ne_top (P θ) _))

/-- **Bidirectional coverage characterization of confidence sequences**: for probability measures
`P θ`, `C` is a time-uniform `(1 - α)`-confidence sequence if and only if each coverage event
`{ω | θ ∈ C n ω}` is `ℱ n`-measurable and simultaneous coverage holds with probability at least
`1 - α`. -/
theorem isConfidenceSequence_iff_measureReal_forall_mem_ge [∀ θ, IsProbabilityMeasure (P θ)] :
    IsConfidenceSequence ℱ P C α ↔
      (∀ θ n, MeasurableSet[ℱ n] {ω | θ ∈ C n ω}) ∧
        ∀ θ, 1 - α ≤ (P θ).real {ω | ∀ t : ℕ, θ ∈ C t ω} := by
  refine ⟨fun h ↦ ⟨h.1, fun θ ↦ measureReal_forall_mem_ge_of_isConfidenceSequence h θ⟩, ?_⟩
  rintro ⟨hm, hcov⟩
  refine ⟨hm, fun θ ↦ ?_⟩
  have hm_ex : MeasurableSet {ω | ∃ t : ℕ, θ ∉ C t ω} := by
    have heq : {ω | ∃ t : ℕ, θ ∉ C t ω} = ⋃ t : ℕ, {ω | θ ∉ C t ω} := by ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion fun t ↦ ℱ.le t _ (hm θ t).compl
  have hcompl : {ω | ∀ t : ℕ, θ ∈ C t ω} = ({ω | ∃ t : ℕ, θ ∉ C t ω})ᶜ := by ext ω; simp
  have hθ := hcov θ; rw [hcompl, measureReal_compl hm_ex, probReal_univ] at hθ; linarith

/-- **Optional-stopping coverage (general `WithTop ℕ`-valued stopping or random time)**: for any
confidence sequence `C` and any random time `τ : Ω → WithTop ℕ`, whenever `τ` is finite the
stopped confidence set contains `θ` with probability at least `1 - α`. -/
theorem measureReal_stoppedValue_mem_ge_of_isConfidenceSequence
    (h : IsConfidenceSequence ℱ P C α) (θ : Θ) [IsProbabilityMeasure (P θ)] (τ : Ω → WithTop ℕ) :
    1 - α ≤ (P θ).real {ω | τ ω ≠ ⊤ → θ ∈ stoppedValue C τ ω} := by
  have hsub : {ω | ∀ t : ℕ, θ ∈ C t ω} ⊆ {ω | τ ω ≠ ⊤ → θ ∈ stoppedValue C τ ω} := by
    intro ω hω htop
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hval : stoppedValue C τ ω = C k ω := by simp [stoppedValue, ← hk]; rfl
    rw [hval]; exact hω k
  exact (measureReal_forall_mem_ge_of_isConfidenceSequence h θ).trans
    (measureReal_mono hsub (measure_ne_top (P θ) _))

/-- **Optional-stopping coverage for a.s. finite random times**: if `τ : Ω → WithTop ℕ` is `P
θ`-a.s. finite, then `{ω | τ ω ≠ ⊤ ∧ θ ∈ stoppedValue C τ ω}` has probability at least `1 - α`. -/
theorem measureReal_stoppedValue_mem_ge_of_isConfidenceSequence_of_ae_ne_top
    (h : IsConfidenceSequence ℱ P C α) (θ : Θ) [IsProbabilityMeasure (P θ)]
    {τ : Ω → WithTop ℕ} (hfin : ∀ᵐ ω ∂(P θ), τ ω ≠ ⊤) :
    1 - α ≤ (P θ).real {ω | τ ω ≠ ⊤ ∧ θ ∈ stoppedValue C τ ω} := by
  have hae : ∀ᵐ ω ∂(P θ),
      ω ∈ {ω | ∀ t : ℕ, θ ∈ C t ω} → ω ∈ {ω | τ ω ≠ ⊤ ∧ θ ∈ stoppedValue C τ ω} := by
    filter_upwards [hfin] with ω htop hω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hval : stoppedValue C τ ω = C k ω := by simp [stoppedValue, ← hk]; rfl
    exact ⟨htop, hval ▸ hω k⟩
  refine (measureReal_forall_mem_ge_of_isConfidenceSequence h θ).trans ?_
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top (P θ) _) (measure_mono_ae hae)

/-- **Finite random-time coverage**: for any `ℕ`-valued random time `τ : Ω → ℕ`, a `(1 - α)`
confidence sequence covers `θ` at time `τ` with probability at least `1 - α`. -/
theorem measureReal_randomTime_mem_ge_of_isConfidenceSequence
    (h : IsConfidenceSequence ℱ P C α) (θ : Θ) [IsProbabilityMeasure (P θ)] (τ : Ω → ℕ) :
    1 - α ≤ (P θ).real {ω | θ ∈ C (τ ω) ω} :=
  (measureReal_forall_mem_ge_of_isConfidenceSequence h θ).trans
    (measureReal_mono (fun _ hω ↦ hω _) (measure_ne_top (P θ) _))
end CoverageAPI

/-! ### Section 2: Conditionally sub-Gaussian exponential supermartingales -/

section SubgaussianExpSupermartingale
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- The general sub-Gaussian exponential process `M n ω = exp (lam * S n ω - (lam ^ 2 / 2) * V n
ω)` for a cumulative sum process `S` and intrinsic variance process `V`. -/
noncomputable def subgaussianExpSupermartingale (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ)
    (ω : Ω) : ℝ := Real.exp (lam * S n ω - lam ^ 2 / 2 * V n ω)

/-- Definitional formula for `subgaussianExpSupermartingale`. -/
theorem subgaussianExpSupermartingale_def (S V : ℕ → Ω → ℝ) (lam : ℝ) :
    subgaussianExpSupermartingale S V lam =
      fun n ω ↦ Real.exp (lam * S n ω - lam ^ 2 / 2 * V n ω) := by rfl

/-- Pointwise evaluation of `subgaussianExpSupermartingale`. -/
@[simp, grind =]
theorem subgaussianExpSupermartingale_apply (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    subgaussianExpSupermartingale S V lam n ω =
      Real.exp (lam * S n ω - lam ^ 2 / 2 * V n ω) := by rfl

/-- At time `0`, `subgaussianExpSupermartingale` equals `1` whenever `S 0 ω = 0` and `V 0 ω = 0`. -/
theorem subgaussianExpSupermartingale_zero {S V : ℕ → Ω → ℝ} {lam : ℝ} {ω : Ω}
    (hS0 : S 0 ω = 0) (hV0 : V 0 ω = 0) :
    subgaussianExpSupermartingale S V lam 0 ω = 1 := by simp [hS0, hV0]

/-- `subgaussianExpSupermartingale` is strictly positive everywhere. -/
theorem subgaussianExpSupermartingale_pos (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 < subgaussianExpSupermartingale S V lam n ω := Real.exp_pos _

/-- `subgaussianExpSupermartingale` is nonnegative everywhere. -/
theorem subgaussianExpSupermartingale_nonneg (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ subgaussianExpSupermartingale S V lam n ω :=
  (subgaussianExpSupermartingale_pos S V lam n ω).le

/-- **Sub-Gaussian exponential test supermartingale**: if `S` and `V` are `ℱ`-adapted starting at
`0` and each incremental factor `exp (lam * (S (n + 1) - S n) - (lam ^ 2 / 2) * (V (n + 1) - V n))`
is integrable with conditional expectation at most `1` given `ℱ n`, then
`subgaussianExpSupermartingale S V lam` is a test supermartingale. -/
theorem isTestSupermartingale_subgaussianExpSupermartingale
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {S V : ℕ → Ω → ℝ} {lam : ℝ}
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V)
    (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0) (hint : ∀ n, Integrable
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - lam ^ 2 / 2 * (V (n + 1) ω - V n ω))) P)
    (hcond : ∀ n,
      P[fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - lam ^ 2 / 2 * (V (n + 1) ω - V n ω))
        | ℱ n] ≤ᵐ[P] 1) :
    IsTestSupermartingale (subgaussianExpSupermartingale S V lam) ℱ P :=
  isTestSupermartingale_exp_sub hS_adp hV_adp hS0 hV0 hint hcond

/-- Under the hypotheses of `isTestSupermartingale_subgaussianExpSupermartingale`,
`subgaussianExpSupermartingale S V lam` is an e-process. -/
theorem isEProcess_subgaussianExpSupermartingale
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {S V : ℕ → Ω → ℝ} {lam : ℝ}
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V)
    (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0) (hint : ∀ n, Integrable
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - lam ^ 2 / 2 * (V (n + 1) ω - V n ω))) P)
    (hcond : ∀ n,
      P[fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - lam ^ 2 / 2 * (V (n + 1) ω - V n ω))
        | ℱ n] ≤ᵐ[P] 1) :
    IsEProcess (subgaussianExpSupermartingale S V lam) ℱ P :=
  (isTestSupermartingale_subgaussianExpSupermartingale hS_adp hV_adp hS0 hV0 hint hcond).isEProcess

private lemma stronglyAdapted_finset_sum_prev {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y n)) :
    StronglyAdapted ℱ fun m ω ↦ ∑ k ∈ Finset.range m, Y k ω := fun _ ↦
  Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
    (hY k).mono (ℱ.mono (Finset.mem_range.mp hk))

/-- **Conditionally `σ_k`-sub-Gaussian additive increments**: if `X k` is `ℱ (k + 1)`-measurable,
`σ k` is predictable (`ℱ k`-measurable), `exp (lam * (X k - θ))` is integrable, and
`P[exp (lam * (X k - θ)) | ℱ k] ≤ᵐ exp ((lam ^ 2 / 2) * (σ k) ^ 2)`, then the cumulative sum
`S_t = ∑_{k < t} (X_k - θ)` with variance process `V_t = ∑_{k < t} σ_k ^ 2` yields a test
supermartingale. -/
theorem isTestSupermartingale_subgaussianExpSupermartingale_of_condMGF
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X σ : ℕ → Ω → ℝ} {θ lam : ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hσ_meas : ∀ n, StronglyMeasurable[ℱ n] (σ n))
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lam * (X n ω - θ))) P)
    (hmgf : ∀ n, P[fun ω ↦ Real.exp (lam * (X n ω - θ)) | ℱ n] ≤ᵐ[P]
      fun ω ↦ Real.exp (lam ^ 2 / 2 * (σ n ω) ^ 2)) :
    IsTestSupermartingale
      (subgaussianExpSupermartingale
        (fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω - θ))
        (fun n ω ↦ ∑ k ∈ Finset.range n, (σ k ω) ^ 2) lam) ℱ P := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω - θ)
  let V : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (σ k ω) ^ 2
  have hS_adp : StronglyAdapted ℱ S :=
    stronglyAdapted_finset_sum_prev fun n ↦ (hX_meas n).sub stronglyMeasurable_const
  have hV_adp : StronglyAdapted ℱ V :=
    stronglyAdapted_finset_sum_prev fun n ↦ ((hσ_meas n).pow 2).mono (ℱ.mono n.le_succ)
  have hstep : ∀ n,
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - lam ^ 2 / 2 * (V (n + 1) ω - V n ω))) =
        fun ω ↦ Real.exp (-(lam ^ 2 / 2 * (σ n ω) ^ 2)) * Real.exp (lam * (X n ω - θ)) := by
    intro n; ext ω
    simp only [S, V, Finset.sum_range_succ, add_sub_cancel_left, ← Real.exp_add]; congr 1; ring
  have hsm : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ Real.exp (-(lam ^ 2 / 2 * (σ n ω) ^ 2))) :=
    fun n ↦ Real.continuous_exp.comp_stronglyMeasurable
      (((hσ_meas n).pow 2).const_mul (lam ^ 2 / 2)).neg
  have hstep_int : ∀ n, Integrable
      (fun ω ↦ Real.exp (-(lam ^ 2 / 2 * (σ n ω) ^ 2)) * Real.exp (lam * (X n ω - θ))) P := by
    intro n; refine (hint n).mono'
      (((hsm n).mono (ℱ.le n)).aestronglyMeasurable.mul (hint n).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine isTestSupermartingale_subgaussianExpSupermartingale hS_adp hV_adp
    (fun _ ↦ by simp only [Finset.range_zero, Finset.sum_empty])
    (fun _ ↦ by simp only [Finset.range_zero, Finset.sum_empty])
    (fun n ↦ hstep n ▸ hstep_int n) (fun n ↦ ?_)
  rw [hstep n]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hsm n) (hstep_int n) (hint n), hmgf n]
    with ω h1 h2
  have h1' : P[fun x ↦ Real.exp (-(lam ^ 2 / 2 * (σ n x) ^ 2)) *
      Real.exp (lam * (X n x - θ)) | ℱ n] ω =
      Real.exp (-(lam ^ 2 / 2 * (σ n ω) ^ 2)) *
        P[fun x ↦ Real.exp (lam * (X n x - θ)) | ℱ n] ω := h1
  rw [h1', Pi.one_apply]
  exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- E-process form of `isTestSupermartingale_subgaussianExpSupermartingale_of_condMGF`. -/
theorem isEProcess_subgaussianExpSupermartingale_of_condMGF
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X σ : ℕ → Ω → ℝ} {θ lam : ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hσ_meas : ∀ n, StronglyMeasurable[ℱ n] (σ n))
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lam * (X n ω - θ))) P)
    (hmgf : ∀ n, P[fun ω ↦ Real.exp (lam * (X n ω - θ)) | ℱ n] ≤ᵐ[P]
      fun ω ↦ Real.exp (lam ^ 2 / 2 * (σ n ω) ^ 2)) :
    IsEProcess
      (subgaussianExpSupermartingale
        (fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω - θ))
        (fun n ω ↦ ∑ k ∈ Finset.range n, (σ k ω) ^ 2) lam) ℱ P :=
  (isTestSupermartingale_subgaussianExpSupermartingale_of_condMGF
    hX_meas hσ_meas hint hmgf).isEProcess

/-- Constant-variance specialization of
`isTestSupermartingale_subgaussianExpSupermartingale_of_condMGF` with deterministic parameter
`σ : ℝ` and variance process `V n ω = n * σ ^ 2`. -/
theorem isTestSupermartingale_subgaussianExpSupermartingale_of_condMGF_const
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {σ θ lam : ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lam * (X n ω - θ))) P)
    (hmgf : ∀ n, P[fun ω ↦ Real.exp (lam * (X n ω - θ)) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam ^ 2 / 2 * σ ^ 2)) :
    IsTestSupermartingale
      (subgaussianExpSupermartingale
        (fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω - θ))
        (fun n _ ↦ (n : ℝ) * σ ^ 2) lam) ℱ P := by
  have h := isTestSupermartingale_subgaussianExpSupermartingale_of_condMGF
    (σ := fun _ _ ↦ σ) hX_meas (fun _ ↦ stronglyMeasurable_const) hint hmgf
  convert h using 3 with n ω; simp [Finset.sum_const, nsmul_eq_mul]
end SubgaussianExpSupermartingale

/-! ### Section 3: Robbins' Gaussian-prior method of mixtures and exact normal-mixture CS -/

section GaussianMixtureCS
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
private lemma measurableSet_pos_interval_cs {m : MeasurableSpace Ω} {f g r : Ω → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) (hr : Measurable[m] r) (c : ℝ) :
    MeasurableSet[m] ({ω | 0 < g ω}ᶜ ∪ {ω | |f ω / g ω - c| ≤ r ω}) :=
  (measurableSet_lt measurable_const hg).compl.union
    (measurableSet_le (continuous_abs.measurable.comp ((hf.div hg).sub measurable_const)) hr)

private lemma mem_Icc_sub_add_iff {a b r : ℝ} : a ∈ Set.Icc (b - r) (b + r) ↔ |b - a| ≤ r := by
  rw [Set.mem_Icc, abs_sub_le_iff]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Robbins' normal-mixture process
`M_τ(n, ω) = √(τ / (V n ω + τ)) * exp ((S n ω) ^ 2 / (2 * (V n ω + τ)))`,
obtained by mixing `subgaussianExpSupermartingale S V lam` over `lam ~ N(0, 1 / τ)`. -/
noncomputable def gaussianMixtureProcess (S V : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (τ / (V n ω + τ)) * Real.exp ((S n ω) ^ 2 / (2 * (V n ω + τ)))

/-- Definitional formula for `gaussianMixtureProcess`. -/
theorem gaussianMixtureProcess_def (S V : ℕ → Ω → ℝ) (τ : ℝ) : gaussianMixtureProcess S V τ =
      fun n ω ↦ Real.sqrt (τ / (V n ω + τ)) * Real.exp ((S n ω) ^ 2 / (2 * (V n ω + τ))) := by rfl

/-- Pointwise evaluation of `gaussianMixtureProcess`. -/
@[simp, grind =]
theorem gaussianMixtureProcess_apply (S V : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) (ω : Ω) :
    gaussianMixtureProcess S V τ n ω =
      Real.sqrt (τ / (V n ω + τ)) * Real.exp ((S n ω) ^ 2 / (2 * (V n ω + τ))) := by rfl

/-- At time `0`, `gaussianMixtureProcess` equals `1` when `S 0 ω = 0`, `V 0 ω = 0`, and `0 < τ`. -/
theorem gaussianMixtureProcess_zero {S V : ℕ → Ω → ℝ} {τ : ℝ} {ω : Ω}
    (hτ : 0 < τ) (hS0 : S 0 ω = 0) (hV0 : V 0 ω = 0) :
    gaussianMixtureProcess S V τ 0 ω = 1 := by simp [hS0, hV0, div_self hτ.ne']

/-- `gaussianMixtureProcess` is strictly positive whenever `0 < τ` and `0 ≤ V n ω`. -/
theorem gaussianMixtureProcess_pos {S V : ℕ → Ω → ℝ} {τ : ℝ} {n : ℕ} {ω : Ω}
    (hτ : 0 < τ) (hV : 0 ≤ V n ω) : 0 < gaussianMixtureProcess S V τ n ω := by
  rw [gaussianMixtureProcess_apply]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hτ (by linarith))) (Real.exp_pos _)

/-- `gaussianMixtureProcess` is nonnegative everywhere. -/
theorem gaussianMixtureProcess_nonneg (S V : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ gaussianMixtureProcess S V τ n ω := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

private noncomputable def invPrecisionNNReal (τ : ℝ) (hτ : 0 < τ) : ℝ≥0 :=
  ⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩

private lemma invPrecisionNNReal_ne_zero {τ : ℝ} (hτ : 0 < τ) : invPrecisionNNReal τ hτ ≠ 0 :=
  fun h ↦ (inv_pos.mpr hτ).ne' (congrArg NNReal.toReal h)

private lemma gaussian_mixture_integrand_eq {s v τ : ℝ} (hτ : 0 < τ) (hv : 0 ≤ v) (lam : ℝ) :
    gaussianPDFReal 0 (invPrecisionNNReal τ hτ) lam * Real.exp (lam * s - lam ^ 2 / 2 * v) =
      ((Real.sqrt (2 * Real.pi * (1 / τ)))⁻¹ * Real.exp (s ^ 2 / (2 * (v + τ)))) *
        Real.exp (-((v + τ) / 2) * (lam - s / (v + τ)) ^ 2) := by
  have hvt : v + τ ≠ 0 := by linarith
  rw [gaussianPDFReal_def]
  change (√(2 * Real.pi * τ⁻¹))⁻¹ * Real.exp (-(lam - 0) ^ 2 / (2 * τ⁻¹)) *
      Real.exp (lam * s - lam ^ 2 / 2 * v) =
    ((Real.sqrt (2 * Real.pi * (1 / τ)))⁻¹ * Real.exp (s ^ 2 / (2 * (v + τ)))) *
      Real.exp (-((v + τ) / 2) * (lam - s / (v + τ)) ^ 2)
  have hexp :
      Real.exp (-(lam - 0) ^ 2 / (2 * τ⁻¹)) * Real.exp (lam * s - lam ^ 2 / 2 * v) =
        Real.exp (s ^ 2 / (2 * (v + τ))) *
          Real.exp (-((v + τ) / 2) * (lam - s / (v + τ)) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hvt, hτ.ne']; ring
  rw [one_div, mul_assoc, hexp, ← mul_assoc]

private lemma integrable_subgaussianExp_gaussianReal {s v τ : ℝ} (hτ : 0 < τ) (hv : 0 ≤ v) :
    Integrable (fun lam : ℝ ↦ Real.exp (lam * s - lam ^ 2 / 2 * v))
      (gaussianReal 0 (invPrecisionNNReal τ hτ)) := by
  rw [gaussianReal_of_var_ne_zero 0 (invPrecisionNNReal_ne_zero hτ),
    integrable_withDensity_iff (measurable_gaussianPDF 0 _)
      (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
  have hfun : (fun x : ℝ ↦ Real.exp (x * s - x ^ 2 / 2 * v) *
        (gaussianPDF 0 (invPrecisionNNReal τ hτ) x).toReal) =
      fun lam : ℝ ↦ ((Real.sqrt (2 * Real.pi * (1 / τ)))⁻¹ * Real.exp (s ^ 2 / (2 * (v + τ)))) *
        Real.exp (-((v + τ) / 2) * (lam - s / (v + τ)) ^ 2) := by
    ext lam; rw [toReal_gaussianPDF, mul_comm, gaussian_mixture_integrand_eq hτ hv lam]
  rw [hfun]; exact ((integrable_exp_neg_mul_sq (by linarith : 0 < (v + τ) / 2)).comp_sub_right
    (s / (v + τ))).const_mul _

/-- **Exact closed-form Gaussian mixture integral identity (Robbins' normal mixture)**: for `0 <
τ` and `0 ≤ V n ω`, integrating `exp (lam * S n ω - (lam ^ 2 / 2) * V n ω)` against the centered
Gaussian prior `N(0, 1 / τ)` evaluates in closed form to `gaussianMixtureProcess S V τ n ω`. -/
theorem gaussianMixtureProcess_eq_integral (S V : ℕ → Ω → ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ} {ω : Ω} (hV : 0 ≤ V n ω) : gaussianMixtureProcess S V τ n ω =
      ∫ lam, Real.exp (lam * S n ω - lam ^ 2 / 2 * V n ω)
        ∂(gaussianReal 0 ⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩) := by
  rw [show (⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩ : ℝ≥0) = invPrecisionNNReal τ hτ from rfl,
    integral_gaussianReal_eq_integral_smul (invPrecisionNNReal_ne_zero hτ)]
  have hfun : (fun lam : ℝ ↦ gaussianPDFReal 0 (invPrecisionNNReal τ hτ) lam •
        Real.exp (lam * S n ω - lam ^ 2 / 2 * V n ω)) =
      fun lam : ℝ ↦ ((Real.sqrt (2 * Real.pi * (1 / τ)))⁻¹ *
          Real.exp ((S n ω) ^ 2 / (2 * (V n ω + τ)))) *
        Real.exp (-((V n ω + τ) / 2) * (lam - S n ω / (V n ω + τ)) ^ 2) := by
    ext lam; rw [smul_eq_mul, gaussian_mixture_integrand_eq hτ hV lam]
  rw [hfun, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ ↦ Real.exp (-((V n ω + τ) / 2) * u ^ 2)) (S n ω / (V n ω + τ)),
    integral_gaussian ((V n ω + τ) / 2), gaussianMixtureProcess_apply]
  have hsqrt :
      (Real.sqrt (2 * Real.pi * (1 / τ)))⁻¹ * Real.sqrt (Real.pi / ((V n ω + τ) / 2)) =
        Real.sqrt (τ / (V n ω + τ)) := by
    have hvt : 0 < V n ω + τ := by linarith
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [Real.pi_pos.ne', hvt.ne', hτ.ne']
  rw [← hsqrt]; ring

/-- Pointwise identification of `gaussianMixtureProcess` with `ProbabilityTheory.mixtureProcess`
under the centered Gaussian prior `N(0, 1 / τ)`. -/
theorem gaussianMixtureProcess_eq_mixtureProcess (S V : ℕ → Ω → ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ} {ω : Ω} (hV : 0 ≤ V n ω) : gaussianMixtureProcess S V τ n ω =
      mixtureProcess (gaussianReal 0 ⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩)
        (fun lam ↦ subgaussianExpSupermartingale S V lam) n ω := by
  rw [show (⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩ : ℝ≥0) = invPrecisionNNReal τ hτ from rfl,
    mixtureProcess_apply, mixtureLProcess_apply]
  have hint := integrable_subgaussianExp_gaussianReal (s := S n ω) hτ hV
  have hnn : 0 ≤ᵐ[gaussianReal 0 (invPrecisionNNReal τ hτ)]
      fun lam : ℝ ↦ Real.exp (lam * S n ω - lam ^ 2 / 2 * V n ω) :=
    Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  simp only [subgaussianExpSupermartingale_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    gaussianMixtureProcess_eq_integral S V hτ hV]; rfl

private lemma measurable_uncurry_subgaussianExpSupermartingale
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {S V : ℕ → Ω → ℝ}
    (hM : ∀ lam : ℝ, IsTestSupermartingale (subgaussianExpSupermartingale S V lam) ℱ P) (n : ℕ) :
    Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)]
      (Function.uncurry fun lam ω ↦ subgaussianExpSupermartingale S V lam n ω) := by
  have h1 := ((hM 1).stronglyAdapted n).measurable
  have hm1 := ((hM (-1)).stronglyAdapted n).measurable
  have hS_m : Measurable[ℱ n] (S n) := by
    rw [show S n = fun ω ↦ (Real.log (subgaussianExpSupermartingale S V 1 n ω) -
        Real.log (subgaussianExpSupermartingale S V (-1) n ω)) / 2 by
      ext ω; simp only [subgaussianExpSupermartingale_apply, Real.log_exp]; ring]
    exact ((Real.measurable_log.comp h1).sub (Real.measurable_log.comp hm1)).div_const 2
  have hV_m : Measurable[ℱ n] (V n) := by
    rw [show V n = fun ω ↦ -(Real.log (subgaussianExpSupermartingale S V 1 n ω) +
        Real.log (subgaussianExpSupermartingale S V (-1) n ω)) by
      ext ω; simp only [subgaussianExpSupermartingale_apply, Real.log_exp]; ring]
    exact ((Real.measurable_log.comp h1).add (Real.measurable_log.comp hm1)).neg
  exact Real.measurable_exp.comp
    ((measurable_fst.mul (hS_m.comp measurable_snd)).sub
      (((measurable_fst.pow_const 2).div_const 2).mul (hV_m.comp measurable_snd)))

/-- **Robbins' normal-mixture test supermartingale theorem**: if
`subgaussianExpSupermartingale S V lam` is a test supermartingale for every `lam : ℝ`, `0 < τ`,
and `0 ≤ V n ω` everywhere, then `gaussianMixtureProcess S V τ` is a test supermartingale. -/
theorem isTestSupermartingale_gaussianMixtureProcess
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {S V : ℕ → Ω → ℝ} {τ : ℝ} (hτ : 0 < τ) (hV_nn : ∀ n ω, 0 ≤ V n ω)
    (hM : ∀ lam : ℝ, IsTestSupermartingale (subgaussianExpSupermartingale S V lam) ℱ P) :
    IsTestSupermartingale (gaussianMixtureProcess S V τ) ℱ P := by
  have heq : gaussianMixtureProcess S V τ =
      mixtureProcess (gaussianReal 0 (invPrecisionNNReal τ hτ))
        (fun lam ↦ subgaussianExpSupermartingale S V lam) := by
    ext n ω; exact gaussianMixtureProcess_eq_mixtureProcess S V hτ (hV_nn n ω)
  rw [heq]; exact isTestSupermartingale_mixtureProcess
    (measurable_uncurry_subgaussianExpSupermartingale hM) hM

/-- E-process form of `isTestSupermartingale_gaussianMixtureProcess`. -/
theorem isEProcess_gaussianMixtureProcess
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {S V : ℕ → Ω → ℝ} {τ : ℝ} (hτ : 0 < τ) (hV_nn : ∀ n ω, 0 ≤ V n ω)
    (hM : ∀ lam : ℝ, IsTestSupermartingale (subgaussianExpSupermartingale S V lam) ℱ P) :
    IsEProcess (gaussianMixtureProcess S V τ) ℱ P :=
  (isTestSupermartingale_gaussianMixtureProcess hτ hV_nn hM).isEProcess

/-- The exact closed-form Robbins normal-mixture confidence radius:
`r(v, τ, α) = √(((v + τ) / v ^ 2) * (2 * log (1 / α) + log (1 + v / τ)))`. -/
noncomputable def gaussianMixtureRadius (v τ α : ℝ) : ℝ :=
  Real.sqrt ((v + τ) / v ^ 2 * (2 * Real.log (1 / α) + Real.log (1 + v / τ)))

/-- Definitional formula for `gaussianMixtureRadius`. -/
theorem gaussianMixtureRadius_def (v τ α : ℝ) : gaussianMixtureRadius v τ α =
      Real.sqrt ((v + τ) / v ^ 2 * (2 * Real.log (1 / α) + Real.log (1 + v / τ))) := by rfl

/-- `gaussianMixtureRadius` is always nonnegative. -/
@[simp]
theorem gaussianMixtureRadius_nonneg (v τ α : ℝ) : 0 ≤ gaussianMixtureRadius v τ α :=
  Real.sqrt_nonneg _

/-- `gaussianMixtureRadius` is strictly positive for `0 < v`, `0 < τ`, and `0 < α ≤ 1`. -/
theorem gaussianMixtureRadius_pos {v τ α : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (hα : 0 < α) (hα1 : α ≤ 1) : 0 < gaussianMixtureRadius v τ α := by
  rw [gaussianMixtureRadius_def]
  refine Real.sqrt_pos.mpr (mul_pos (div_pos (by linarith) (sq_pos_of_pos hv)) ?_)
  have h1 : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have h2 : 0 < Real.log (1 + v / τ) := Real.log_pos (by linarith [div_pos hv hτ]); linarith

/-- `gaussianMixtureRadius` is antitone in the significance level `α` on `(0, ∞)`. -/
theorem gaussianMixtureRadius_antitone_alpha {v τ α₁ α₂ : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ)
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    gaussianMixtureRadius v τ α₂ ≤ gaussianMixtureRadius v τ α₁ := by
  rw [gaussianMixtureRadius_def, gaussianMixtureRadius_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (sq_nonneg v)))
  have hlog : Real.log (1 / α₂) ≤ Real.log (1 / α₁) :=
    Real.log_le_log (one_div_pos.mpr (hα₁.trans_le hα)) (one_div_le_one_div_of_le hα₁ hα)
  linarith

/-- Scaling identity for `gaussianMixtureRadius`: rescaling both `v` and `τ` by `1 / σ ^ 2`
multiplies the radius by `σ`. -/
theorem gaussianMixtureRadius_div_sq {v τ α σ : ℝ} (hσ : 0 < σ) :
    gaussianMixtureRadius (v / σ ^ 2) (τ / σ ^ 2) α = σ * gaussianMixtureRadius v τ α := by
  rw [gaussianMixtureRadius_def, gaussianMixtureRadius_def, ← Real.sqrt_sq hσ.le,
    ← Real.sqrt_mul (sq_nonneg σ)]
  congr 1
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [Real.sqrt_sq hσ.le, div_div_div_cancel_right₀ hσ2]; field_simp [hσ2]

/-- The exact closed-form Robbins normal-mixture mean confidence sequence centered at
`S_obs t ω / V t ω` with radius `gaussianMixtureRadius (V t ω) τ α` when `0 < V t ω`, and
`Set.univ` when `V t ω ≤ 0`. -/
noncomputable def gaussianMixtureMeanCS (S_obs V : ℕ → Ω → ℝ) (τ α : ℝ) (t : ℕ)
    (ω : Ω) : Set ℝ :=
  if 0 < V t ω then
    Set.Icc (S_obs t ω / V t ω - gaussianMixtureRadius (V t ω) τ α)
      (S_obs t ω / V t ω + gaussianMixtureRadius (V t ω) τ α)
  else Set.univ

/-- Definitional formula for `gaussianMixtureMeanCS`. -/
theorem gaussianMixtureMeanCS_def (S_obs V : ℕ → Ω → ℝ) (τ α : ℝ) :
    gaussianMixtureMeanCS S_obs V τ α = fun t ω ↦
      if 0 < V t ω then
        Set.Icc (S_obs t ω / V t ω - gaussianMixtureRadius (V t ω) τ α)
          (S_obs t ω / V t ω + gaussianMixtureRadius (V t ω) τ α)
      else Set.univ := by rfl

/-- Pointwise evaluation of `gaussianMixtureMeanCS`. -/
theorem gaussianMixtureMeanCS_apply (S_obs V : ℕ → Ω → ℝ) (τ α : ℝ) (t : ℕ) (ω : Ω) :
    gaussianMixtureMeanCS S_obs V τ α t ω =
      if 0 < V t ω then
        Set.Icc (S_obs t ω / V t ω - gaussianMixtureRadius (V t ω) τ α)
          (S_obs t ω / V t ω + gaussianMixtureRadius (V t ω) τ α)
      else Set.univ := by rfl

/-- Membership characterization for `gaussianMixtureMeanCS`. -/
theorem mem_gaussianMixtureMeanCS_iff {S_obs V : ℕ → Ω → ℝ} {τ α : ℝ} {t : ℕ} {ω : Ω} {θ : ℝ} :
    θ ∈ gaussianMixtureMeanCS S_obs V τ α t ω ↔
      0 < V t ω → |S_obs t ω / V t ω - θ| ≤ gaussianMixtureRadius (V t ω) τ α := by
  rw [gaussianMixtureMeanCS_apply]
  split_ifs with hV
  · simpa only [hV, true_implies] using mem_Icc_sub_add_iff
  · simp [hV]

private lemma gaussianMixtureProcess_ge_of_notMem {S_obs V : ℕ → Ω → ℝ} {τ α θ : ℝ}
    {t : ℕ} {ω : Ω} (hτ : 0 < τ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hnot : θ ∉ gaussianMixtureMeanCS S_obs V τ α t ω) :
    1 / α ≤ gaussianMixtureProcess (fun n x ↦ S_obs n x - θ * V n x) V τ t ω := by
  rw [mem_gaussianMixtureMeanCS_iff, not_imp, not_le] at hnot
  rcases hnot with ⟨hV, hgt⟩
  set v : ℝ := V t ω
  set s : ℝ := S_obs t ω - θ * v
  have hvt : 0 < v + τ := by linarith
  have h1 : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have h2 : 0 < Real.log (1 + v / τ) := Real.log_pos (by linarith [div_pos hV hτ])
  have hdiv : S_obs t ω / v - θ = s / v := by dsimp only [s]; field_simp [hV.ne']
  rw [hdiv] at hgt
  have hsq_lt : (v + τ) / v ^ 2 * (2 * Real.log (1 / α) + Real.log (1 + v / τ)) < (s / v) ^ 2 := by
    have hnn : 0 ≤ (v + τ) / v ^ 2 * (2 * Real.log (1 / α) + Real.log (1 + v / τ)) :=
      mul_nonneg (div_nonneg hvt.le (sq_nonneg v)) (by linarith)
    calc (v + τ) / v ^ 2 * (2 * Real.log (1 / α) + Real.log (1 + v / τ))
        = (gaussianMixtureRadius v τ α) ^ 2 := by rw [gaussianMixtureRadius_def, Real.sq_sqrt hnn]
      _ < |s / v| ^ 2 := sq_lt_sq' (by linarith [gaussianMixtureRadius_nonneg v τ α]) hgt
      _ = (s / v) ^ 2 := sq_abs _
  have hlog_le : Real.log (1 / α) + Real.log (Real.sqrt ((v + τ) / τ)) ≤ s ^ 2 / (2 * (v + τ)) := by
    have hv2 : 0 < v ^ 2 := sq_pos_of_pos hV
    have hmul : (v + τ) * (2 * Real.log (1 / α) + Real.log (1 + v / τ)) < s ^ 2 := by
      have h := mul_lt_mul_of_pos_left hsq_lt hv2
      have hL : v ^ 2 * ((v + τ) / v ^ 2 * (2 * Real.log (1 / α) + Real.log (1 + v / τ))) =
          (v + τ) * (2 * Real.log (1 / α) + Real.log (1 + v / τ)) := by field_simp [hv2.ne']
      have hR : v ^ 2 * (s / v) ^ 2 = s ^ 2 := by field_simp [hV.ne']
      linarith
    rw [Real.log_sqrt (div_nonneg hvt.le hτ.le), show (v + τ) / τ = 1 + v / τ by
      field_simp [hτ.ne']; ring, le_div_iff₀ (by positivity : 0 < 2 * (v + τ))]
    linarith
  have hexp_le : (1 / α) * Real.sqrt ((v + τ) / τ) ≤ Real.exp (s ^ 2 / (2 * (v + τ))) := by
    have hpos1 : 0 < 1 / α := one_div_pos.mpr hα
    have hpos2 : 0 < Real.sqrt ((v + τ) / τ) := Real.sqrt_pos.mpr (div_pos hvt hτ)
    rw [← Real.exp_log (mul_pos hpos1 hpos2), Real.log_mul hpos1.ne' hpos2.ne']
    exact Real.exp_le_exp.mpr hlog_le
  rw [gaussianMixtureProcess_apply]
  have hcancel : Real.sqrt (τ / (v + τ)) * Real.sqrt ((v + τ) / τ) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hτ.le hvt.le),
      show τ / (v + τ) * ((v + τ) / τ) = 1 by field_simp [hτ.ne', hvt.ne'], Real.sqrt_one]
  calc 1 / α = Real.sqrt (τ / (v + τ)) * ((1 / α) * Real.sqrt ((v + τ) / τ)) := by
        rw [mul_left_comm, hcancel, mul_one]
    _ ≤ Real.sqrt (τ / (v + τ)) * Real.exp (s ^ 2 / (2 * (v + τ))) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)

/-- **Robbins' normal-mixture confidence sequence theorem**: if `S_obs` and `V` are `ℱ`-adapted
with `V ≥ 0` and for every `θ : ℝ` and `lam : ℝ` the tilted process
`subgaussianExpSupermartingale (fun t ω ↦ S_obs t ω - θ * V t ω) V lam` is a test
supermartingale under `P θ`, then `gaussianMixtureMeanCS S_obs V τ α` is a time-uniform `(1 -
α)`-confidence sequence with simultaneous positive-time coverage `≥ 1 - α`. -/
theorem gaussianMixture_confidenceSequence
    {ℱ : Filtration ℕ mΩ} {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {S_obs V : ℕ → Ω → ℝ} {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hS_adp : StronglyAdapted ℱ S_obs) (hV_adp : StronglyAdapted ℱ V) (hV_nn : ∀ t ω, 0 ≤ V t ω)
    (hM : ∀ θ lam : ℝ,
      IsTestSupermartingale
        (subgaussianExpSupermartingale (fun t ω ↦ S_obs t ω - θ * V t ω) V lam) ℱ (P θ)) :
    IsConfidenceSequence ℱ P (gaussianMixtureMeanCS S_obs V τ α) α ∧
      ∀ θ : ℝ, 1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ gaussianMixtureMeanCS S_obs V τ α t ω} := by
  have hCS : IsConfidenceSequence ℱ P (gaussianMixtureMeanCS S_obs V τ α) α := by
    refine ⟨fun θ t ↦ ?_, fun θ ↦ ?_⟩
    · have hmeas_S : Measurable[ℱ t] (S_obs t) := (hS_adp t).measurable
      have hmeas_V : Measurable[ℱ t] (V t) := (hV_adp t).measurable
      have hmeas_r : Measurable[ℱ t] (fun ω ↦ gaussianMixtureRadius (V t ω) τ α) := by
        unfold gaussianMixtureRadius
        exact ((((hmeas_V.add measurable_const).div (hmeas_V.pow_const 2)).mul
          (measurable_const.add
            (Real.measurable_log.comp (measurable_const.add (hmeas_V.div_const τ)))))).sqrt
      have hset : {ω | θ ∈ gaussianMixtureMeanCS S_obs V τ α t ω} =
          {ω | 0 < V t ω}ᶜ ∪
            {ω | |S_obs t ω / V t ω - θ| ≤ gaussianMixtureRadius (V t ω) τ α} := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_gaussianMixtureMeanCS_iff, Set.mem_union,
          Set.mem_compl_iff, imp_iff_not_or]
      rw [hset]; exact measurableSet_pos_interval_cs hmeas_S hmeas_V hmeas_r θ
    · by_cases hα1 : 1 ≤ α
      · exact measureReal_le_one.trans hα1
      · have hα_le : α ≤ 1 := (lt_of_not_ge hα1).le
        have hE := isEProcess_gaussianMixtureProcess hτ hV_nn (hM θ)
        have hsub : {ω | ∃ t : ℕ, θ ∉ gaussianMixtureMeanCS S_obs V τ α t ω} ⊆
            {ω | ∃ t : ℕ, 1 / α ≤
              gaussianMixtureProcess (fun n x ↦ S_obs n x - θ * V n x) V τ t ω} := by
          rintro ω ⟨t, ht⟩; exact ⟨t, gaussianMixtureProcess_ge_of_notMem hτ hα hα_le ht⟩
        exact (measureReal_mono hsub (measure_ne_top (P θ) _)).trans
          (hE.measureReal_exists_one_div_le hα)
  exact ⟨hCS, fun θ ↦ measureReal_forall_pos_mem_ge_of_isConfidenceSequence hCS θ⟩

/-- **Unweighted constant-`σ` sub-Gaussian normal-mixture confidence sequence**: for conditionally
`σ`-sub-Gaussian observations `X k` (`σ > 0`), the unweighted sample mean
`X̄_t = (∑ k < t, X k) / t` with exact closed-form radius `σ * gaussianMixtureRadius t τ α` forms
a time-uniform `(1 - α)`-confidence sequence. -/
theorem gaussianMixture_constSubgaussian_confidenceSequence
    {ℱ : Filtration ℕ mΩ} {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {X : ℕ → Ω → ℝ} {σ τ α : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hint : ∀ θ : ℝ, ∀ lam : ℝ, ∀ n, Integrable (fun ω ↦ Real.exp (lam * (X n ω - θ))) (P θ))
    (hmgf : ∀ θ : ℝ, ∀ lam : ℝ, ∀ n,
      (P θ)[fun ω ↦ Real.exp (lam * (X n ω - θ)) | ℱ n] ≤ᵐ[P θ]
        fun _ ↦ Real.exp (lam ^ 2 / 2 * σ ^ 2)) :
    let C : ℕ → Ω → Set ℝ := fun t ω ↦
      if 0 < t then
        Set.Icc ((∑ k ∈ Finset.range t, X k ω) / t - σ * gaussianMixtureRadius t τ α)
          ((∑ k ∈ Finset.range t, X k ω) / t + σ * gaussianMixtureRadius t τ α)
      else Set.univ
    IsConfidenceSequence ℱ P C α ∧ ∀ θ : ℝ, 1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ C t ω} := by
  let S_obs : ℕ → Ω → ℝ := fun t ω ↦ (∑ k ∈ Finset.range t, X k ω) / σ ^ 2
  let V : ℕ → Ω → ℝ := fun t _ ↦ (t : ℝ) / σ ^ 2
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hS_adp : StronglyAdapted ℱ S_obs := fun t ↦
    ((stronglyAdapted_finset_sum_prev hX_meas t).measurable.div_const (σ ^ 2)).stronglyMeasurable
  have hV_adp : StronglyAdapted ℱ V := fun _ ↦ stronglyMeasurable_const
  have hV_nn : ∀ t ω, 0 ≤ V t ω := fun t _ ↦ div_nonneg (Nat.cast_nonneg t) hσ2.le
  have hM : ∀ θ : ℝ, ∀ lam : ℝ,
      IsTestSupermartingale
        (subgaussianExpSupermartingale (fun t ω ↦ S_obs t ω - θ * V t ω) V lam) ℱ (P θ) := by
    intro θ lam
    have hbase := isTestSupermartingale_subgaussianExpSupermartingale_of_condMGF_const
      (σ := σ) (θ := θ) (lam := lam / σ ^ 2) hX_meas (hint θ (lam / σ ^ 2)) (hmgf θ (lam / σ ^ 2))
    convert hbase using 1
    ext t ω; simp only [subgaussianExpSupermartingale_apply, S_obs, V, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1; field_simp [hσ2.ne']
  have hmain := gaussianMixture_confidenceSequence (P := P) (S_obs := S_obs) (V := V)
    (τ := τ / σ ^ 2) (α := α) (div_pos hτ hσ2) hα hS_adp hV_adp hV_nn hM
  have hC_eq : gaussianMixtureMeanCS S_obs V (τ / σ ^ 2) α =
      fun t ω ↦
        if 0 < t then
          Set.Icc ((∑ k ∈ Finset.range t, X k ω) / t - σ * gaussianMixtureRadius t τ α)
            ((∑ k ∈ Finset.range t, X k ω) / t + σ * gaussianMixtureRadius t τ α)
        else Set.univ := by
    ext t ω θ; rw [gaussianMixtureMeanCS_apply]
    dsimp only [S_obs, V]
    have hpos_iff : (0 < (t : ℝ) / σ ^ 2) ↔ 0 < t := by
      rw [div_pos_iff_of_pos_right hσ2, Nat.cast_pos]
    simp only [hpos_iff]
    split_ifs with ht
    · rw [div_div_div_cancel_right₀ hσ2.ne', gaussianMixtureRadius_div_sq hσ]
    · rfl
  simpa only [hC_eq] using hmain
end GaussianMixtureCS

/-! ### Section 4: Epoch-geometric stitched LIL-rate confidence sequence -/

section StitchedLILCS
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- The epoch-geometric stitched LIL-rate confidence sequence centered at `S_obs t ω / V t ω`
with radius `stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω` when `0 < V t ω`, and
`Set.univ` otherwise. -/
noncomputable def stitchedLILConfidenceSeq (S_obs V : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ)
    (ω : Ω) : Set ℝ :=
  if 0 < V t ω then
    Set.Icc (S_obs t ω / V t ω - stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω)
      (S_obs t ω / V t ω + stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω)
  else Set.univ

/-- Definitional formula for `stitchedLILConfidenceSeq`. -/
theorem stitchedLILConfidenceSeq_def (S_obs V : ℕ → Ω → ℝ) (α : ℝ) :
    stitchedLILConfidenceSeq S_obs V α = fun t ω ↦
      if 0 < V t ω then
        Set.Icc (S_obs t ω / V t ω - stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω)
          (S_obs t ω / V t ω + stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω)
      else Set.univ := by rfl

/-- Pointwise evaluation of `stitchedLILConfidenceSeq`. -/
theorem stitchedLILConfidenceSeq_apply (S_obs V : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    stitchedLILConfidenceSeq S_obs V α t ω =
      if 0 < V t ω then
        Set.Icc (S_obs t ω / V t ω - stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω)
          (S_obs t ω / V t ω + stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω)
      else Set.univ := by rfl

/-- Membership characterization for `stitchedLILConfidenceSeq`. -/
theorem mem_stitchedLILConfidenceSeq_iff {S_obs V : ℕ → Ω → ℝ} {α : ℝ} {t : ℕ} {ω : Ω} {θ : ℝ} :
    θ ∈ stitchedLILConfidenceSeq S_obs V α t ω ↔
      0 < V t ω → |S_obs t ω / V t ω - θ| ≤
        stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω := by
  rw [stitchedLILConfidenceSeq_apply]
  split_ifs with hV
  · simpa only [hV, true_implies] using mem_Icc_sub_add_iff
  · simp [hV]

private lemma measurable_stitchedLog {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m] f) (β : ℝ) : Measurable[m] (fun ω ↦ stitchedLog (f ω) β) := by
  simp_rw [stitchedLog_def]; exact (Real.measurable_log.comp
    (Real.measurable_log.comp (measurable_const.mul (hf.max measurable_const)))).add
    measurable_const

/-- **Epoch-geometric stitched LIL-rate confidence sequence theorem**: if `S_obs` and `V` are
`ℱ`-adapted and for every `θ : ℝ` and `lam ≥ 0` both one-sided sub-Gaussian exponential processes
for `±(S_obs - θ * V)` are e-processes under `P θ`, then `stitchedLILConfidenceSeq S_obs V α` is a
time-uniform `(1 - α)`-confidence sequence with simultaneous coverage at least `1 - α` for all
`t ≥ 1`. -/
theorem stitched_iteratedLog_confidenceSequence
    {ℱ : Filtration ℕ mΩ} {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {S_obs V : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hS_adp : StronglyAdapted ℱ S_obs) (hV_adp : StronglyAdapted ℱ V)
    (hE_pos : ∀ θ : ℝ, ∀ lam : ℝ, 0 ≤ lam →
      IsEProcess (subgaussianExpSupermartingale (fun t ω ↦ S_obs t ω - θ * V t ω) V lam) ℱ (P θ))
    (hE_neg : ∀ θ : ℝ, ∀ lam : ℝ, 0 ≤ lam →
      IsEProcess
        (subgaussianExpSupermartingale (fun t ω ↦ -(S_obs t ω - θ * V t ω)) V lam) ℱ (P θ)) :
    IsConfidenceSequence ℱ P (stitchedLILConfidenceSeq S_obs V α) α ∧
      ∀ θ : ℝ, 1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ stitchedLILConfidenceSeq S_obs V α t ω} := by
  have hCS : IsConfidenceSequence ℱ P (stitchedLILConfidenceSeq S_obs V α) α := by
    refine ⟨fun θ t ↦ ?_, fun θ ↦ ?_⟩
    · have hmeas_S : Measurable[ℱ t] (S_obs t) := (hS_adp t).measurable
      have hmeas_V : Measurable[ℱ t] (V t) := (hV_adp t).measurable
      have hmeas_b : Measurable[ℱ t] (fun ω ↦ stitchedSubgaussianBoundary (V t ω) (α / 2)) := by
        simp_rw [stitchedSubgaussianBoundary_def]; exact measurable_const.mul
          ((hmeas_V.max measurable_const).mul (measurable_stitchedLog hmeas_V (α / 2))).sqrt
      have hset : {ω | θ ∈ stitchedLILConfidenceSeq S_obs V α t ω} =
          {ω | 0 < V t ω}ᶜ ∪
            {ω | |S_obs t ω / V t ω - θ| ≤
              stitchedSubgaussianBoundary (V t ω) (α / 2) / V t ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_stitchedLILConfidenceSeq_iff, Set.mem_union,
          Set.mem_compl_iff, imp_iff_not_or]
      rw [hset]; exact (measurableSet_lt measurable_const hmeas_V).compl.union
        (measurableSet_le (continuous_abs.measurable.comp
          ((hmeas_S.div hmeas_V).sub measurable_const)) (hmeas_b.div hmeas_V))
    · have hcross := measureReal_exists_abs_ge_stitchedSubgaussianBoundary_le
        (ℱ := ℱ) (P := P θ) (S := fun t ω ↦ S_obs t ω - θ * V t ω) (V := V) hα
        (fun lam hlam ↦ by simpa [subgaussianExpSupermartingale_def] using hE_pos θ lam hlam)
        (fun lam hlam ↦ by simpa [subgaussianExpSupermartingale_def] using hE_neg θ lam hlam)
      have hsub : {ω | ∃ t : ℕ, θ ∉ stitchedLILConfidenceSeq S_obs V α t ω} ⊆
          {ω | ∃ t : ℕ,
            stitchedSubgaussianBoundary (V t ω) (α / 2) ≤ |S_obs t ω - θ * V t ω|} := by
        rintro ω ⟨t, ht⟩
        rw [mem_stitchedLILConfidenceSeq_iff, not_imp, not_le] at ht
        rcases ht with ⟨hV, hgt⟩
        refine ⟨t, le_of_lt ?_⟩
        have hmul := mul_lt_mul_of_pos_right hgt hV
        rw [div_mul_cancel₀ _ hV.ne', ← abs_of_pos hV, ← abs_mul] at hmul
        have hident : (S_obs t ω / V t ω - θ) * V t ω = S_obs t ω - θ * V t ω := by
          field_simp [hV.ne']
        simpa only [abs_of_pos hV, hident] using hmul
      exact (measureReal_mono hsub (measure_ne_top (P θ) _)).trans hcross
  exact ⟨hCS, fun θ ↦ measureReal_forall_pos_mem_ge_of_isConfidenceSequence hCS θ⟩

/-- **Explicit LIL-rate growth bound** for the stitched sub-Gaussian boundary: for all `v ≥ 1`
and `α ∈ (0, 1]`, `stitchedSubgaussianBoundary v (α / 2) ≤ (17 / 10) * √(v * (log (log (2 * v))
+ log (1 / α) + 3))`. -/
theorem stitchedSubgaussianBoundary_lil_le {v α : ℝ} (hv : 1 ≤ v) (hα : 0 < α) (hα1 : α ≤ 1) :
    stitchedSubgaussianBoundary v (α / 2) ≤
      (17 / 10 : ℝ) * Real.sqrt (v * (Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3)) := by
  rw [stitchedSubgaussianBoundary_def, stitchedLog_def, max_eq_left hv]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    (by norm_num)
  have hlog_alpha : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have hdiv_eq : (52 / 10 : ℝ) / (α / 2) = (52 / 5 : ℝ) * (1 / α) := by field_simp [hα.ne']; ring
  rw [hdiv_eq, Real.log_mul (by norm_num) (one_div_pos.mpr hα).ne']
  have hlog52 : Real.log (52 / 5 : ℝ) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (271 / 100 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by gcongr
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp3] at hpow; norm_num at hpow; linarith
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 52 / 5 by norm_num)]

/-- **Explicit LIL-rate radius bound**: dividing the stitched sub-Gaussian boundary by `v ≥ 1`
gives a radius of order `O(√((log log (2 * v) + log (1 / α) + 3) / v))`. -/
theorem stitchedLILConfidenceSeq_radius_lil_le {v α : ℝ} (hv : 1 ≤ v) (hα : 0 < α) (hα1 : α ≤ 1) :
    stitchedSubgaussianBoundary v (α / 2) / v ≤
      (17 / 10 : ℝ) * Real.sqrt ((Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3) / v) := by
  have hvpos : 0 < v := by linarith
  have h1 := div_le_div_of_nonneg_right (stitchedSubgaussianBoundary_lil_le hv hα hα1) hvpos.le
  refine h1.trans_eq ?_
  rw [mul_div_assoc]; congr 1
  have hlog_alpha : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have hlog_ge : (-1 : ℝ) ≤ Real.log (Real.log (2 * v)) := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog2v : Real.log 2 ≤ Real.log (2 * v) := Real.log_le_log zero_lt_two (by linarith)
    have hpos_lv : 0 < Real.log (2 * v) := by linarith
    have hsub := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_lv); rw [Real.log_inv] at hsub
    have hinv_le : (Real.log (2 * v))⁻¹ ≤ 2 := by rw [inv_le_comm₀ hpos_lv zero_lt_two]; linarith
    linarith
  have hnum_nn : 0 ≤ Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3 := by linarith
  calc Real.sqrt (v * (Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3)) / v
      = Real.sqrt (v * (Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3)) /
          Real.sqrt (v ^ 2) := by rw [Real.sqrt_sq hvpos.le]
    _ = Real.sqrt ((v * (Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3)) / v ^ 2) := by
          rw [← Real.sqrt_div (mul_nonneg hvpos.le hnum_nn)]
    _ = Real.sqrt ((Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3) / v) := by
          congr 1; field_simp [hvpos.ne']
end StitchedLILCS

/-! ### Section 5: Empirical-variance (empirical-Bernstein) and bounded-betting CS -/

section EmpiricalVarianceAndBettingCS
variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}
/-- The empirical variance proxy `V_t = ∑_{k < t} (X_k - μ̂_k) ^ 2` formed from predictable mean
estimates `μ̂_k`. -/
noncomputable def empiricalVarianceProcess (X μ_hat : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range t, (X k ω - μ_hat k ω) ^ 2

/-- Definitional formula for `empiricalVarianceProcess`. -/
theorem empiricalVarianceProcess_def (X μ_hat : ℕ → Ω → ℝ) : empiricalVarianceProcess X μ_hat =
      fun t ω ↦ ∑ k ∈ Finset.range t, (X k ω - μ_hat k ω) ^ 2 := by rfl

/-- Pointwise evaluation of `empiricalVarianceProcess`. -/
@[simp, grind =]
theorem empiricalVarianceProcess_apply (X μ_hat : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    empiricalVarianceProcess X μ_hat t ω = ∑ k ∈ Finset.range t, (X k ω - μ_hat k ω) ^ 2 := by rfl

/-- At time `0`, `empiricalVarianceProcess` vanishes. -/
theorem empiricalVarianceProcess_zero (X μ_hat : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalVarianceProcess X μ_hat 0 ω = 0 := by simp

/-- `empiricalVarianceProcess` is nonnegative everywhere. -/
theorem empiricalVarianceProcess_nonneg (X μ_hat : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ empiricalVarianceProcess X μ_hat t ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The empirical-variance (empirical-Bernstein) confidence sequence centered at the sample mean
`(∑_{k < t} X_k) / t` with stitched sub-gamma radius
`stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t` for `t ≥ 1`. -/
noncomputable def empiricalVarianceConfidenceSeq (X μ_hat : ℕ → Ω → ℝ) (B α : ℝ)
    (t : ℕ) (ω : Ω) : Set ℝ :=
  if 0 < t then
    Set.Icc
      ((∑ k ∈ Finset.range t, X k ω) / t -
        stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t)
      ((∑ k ∈ Finset.range t, X k ω) / t +
        stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t)
  else Set.univ

/-- Definitional formula for `empiricalVarianceConfidenceSeq`. -/
theorem empiricalVarianceConfidenceSeq_def (X μ_hat : ℕ → Ω → ℝ) (B α : ℝ) :
    empiricalVarianceConfidenceSeq X μ_hat B α = fun t ω ↦
      if 0 < t then
        Set.Icc
          ((∑ k ∈ Finset.range t, X k ω) / t -
            stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t)
          ((∑ k ∈ Finset.range t, X k ω) / t +
            stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t)
      else Set.univ := by rfl

/-- Pointwise evaluation of `empiricalVarianceConfidenceSeq`. -/
theorem empiricalVarianceConfidenceSeq_apply (X μ_hat : ℕ → Ω → ℝ) (B α : ℝ) (t : ℕ) (ω : Ω) :
    empiricalVarianceConfidenceSeq X μ_hat B α t ω =
      if 0 < t then
        Set.Icc
          ((∑ k ∈ Finset.range t, X k ω) / t -
            stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t)
          ((∑ k ∈ Finset.range t, X k ω) / t +
            stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t)
      else Set.univ := by rfl

/-- Membership characterization for `empiricalVarianceConfidenceSeq`. -/
theorem mem_empiricalVarianceConfidenceSeq_iff {X μ_hat : ℕ → Ω → ℝ} {B α : ℝ} {t : ℕ}
    {ω : Ω} {m : ℝ} :
    m ∈ empiricalVarianceConfidenceSeq X μ_hat B α t ω ↔
      0 < t → |(∑ k ∈ Finset.range t, X k ω) / t - m| ≤
        stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t := by
  rw [empiricalVarianceConfidenceSeq_apply]
  split_ifs with ht
  · simpa only [ht, true_implies] using mem_Icc_sub_add_iff
  · simp [ht]

/-- **Empirical-variance confidence sequence for a general mean map `μ : Θ → ℝ`**: for
observations `X k` with conditional mean `μ θ` under `P θ` and predictable mean estimates `μ_hat k`
satisfying `|X k - μ_hat k| ≤ B` a.s., `t ↦ μ ⁻¹' empiricalVarianceConfidenceSeq X μ_hat B α t`
is a time-uniform `(1 - α)`-confidence sequence. -/
theorem empiricalVariance_confidenceSequence_of_mean
    {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Θ → ℝ} {X μ_hat : ℕ → Ω → ℝ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hμ_meas : ∀ n, StronglyMeasurable[ℱ n] (μ_hat n)) (hX_int : ∀ θ n, Integrable (X n) (P θ))
    (hR_bd : ∀ θ n, ∀ᵐ ω ∂(P θ), |X n ω - μ_hat n ω| ≤ B)
    (hcond : ∀ θ n, (P θ)[X n | ℱ n] =ᵐ[P θ] fun _ ↦ μ θ) :
    IsConfidenceSequence ℱ P
        (fun t ω ↦ μ ⁻¹' empiricalVarianceConfidenceSeq X μ_hat B α t ω) α ∧
      ∀ θ : Θ, 1 - α ≤
        (P θ).real {ω | ∀ t ≥ 1, μ θ ∈ empiricalVarianceConfidenceSeq X μ_hat B α t ω} := by
  have hCS : IsConfidenceSequence ℱ P
      (fun t ω ↦ μ ⁻¹' empiricalVarianceConfidenceSeq X μ_hat B α t ω) α := by
    refine ⟨fun θ t ↦ ?_, fun θ ↦ ?_⟩
    · by_cases ht : 0 < t
      · have hS_m : Measurable[ℱ t] (fun ω ↦ ∑ k ∈ Finset.range t, X k ω) :=
          (stronglyAdapted_finset_sum_prev hX_meas t).measurable
        have hV_m : Measurable[ℱ t] (empiricalVarianceProcess X μ_hat t) :=
          (stronglyAdapted_finset_sum_prev (ℱ := ℱ)
            (Y := fun k ω ↦ (X k ω - μ_hat k ω) ^ 2)
            (fun k ↦ ((hX_meas k).sub ((hμ_meas k).mono (ℱ.mono k.le_succ))).pow 2) t).measurable
        have hb : Measurable[ℱ t]
            (fun ω ↦ stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2))
              := by
          simp_rw [stitchedSubgammaBoundary_def, stitchedSubgaussianBoundary_def]
          exact (measurable_const.mul ((hV_m.max measurable_const).mul
            (measurable_stitchedLog hV_m (α / 2))).sqrt).add
            (measurable_const.mul (measurable_stitchedLog hV_m (α / 2)))
        have hset : {ω | θ ∈ μ ⁻¹' empiricalVarianceConfidenceSeq X μ_hat B α t ω} =
            {ω | |(∑ k ∈ Finset.range t, X k ω) / t - μ θ| ≤
              stitchedSubgammaBoundary B (empiricalVarianceProcess X μ_hat t ω) (α / 2) / t} := by
          ext ω; simp [mem_empiricalVarianceConfidenceSeq_iff, ht]
        rw [hset]; exact measurableSet_le
          (continuous_abs.measurable.comp ((hS_m.div_const (t : ℝ)).sub measurable_const))
          (hb.div_const (t : ℝ))
      · have hset : {ω | θ ∈ μ ⁻¹' empiricalVarianceConfidenceSeq X μ_hat B α t ω} = Set.univ := by
          ext ω; simp [empiricalVarianceConfidenceSeq_apply, ht]
        rw [hset]; exact MeasurableSet.univ
    · let R : ℕ → Ω → ℝ := fun n ω ↦ X n ω - μ_hat n ω
      let μ_cond : ℕ → Ω → ℝ := fun n ω ↦ μ θ - μ_hat n ω
      have hR_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (R n) := fun n ↦
        (hX_meas n).sub ((hμ_meas n).mono (ℱ.mono n.le_succ))
      have hR_int : ∀ n, Integrable (R n) (P θ) := fun n ↦ by
        refine (integrable_const B).mono' ((hR_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable ?_
        filter_upwards [hR_bd θ n] with ω hω
        simpa [Real.norm_eq_abs, abs_of_nonneg hB] using hω
      have hμ_int : ∀ n, Integrable (μ_hat n) (P θ) := fun n ↦ by
        have heq : μ_hat n = fun ω ↦ X n ω - R n ω := by ext ω; simp [R]
        rw [heq]; exact (hX_int θ n).sub (hR_int n)
      have hμc_eq : ∀ n, (P θ)[R n | ℱ n] =ᵐ[P θ] μ_cond n := fun n ↦ by
        have hsub := condExp_sub (hX_int θ n) (hμ_int n) (ℱ n)
        have hself := condExp_of_stronglyMeasurable (ℱ.le n) (hμ_meas n) (hμ_int n)
        filter_upwards [hsub, hcond θ n] with ω h1 h2
        have h1' : (P θ)[R n | ℱ n] ω = (P θ)[X n | ℱ n] ω - (P θ)[μ_hat n | ℱ n] ω := h1
        rw [h1', h2, hself]
      have hcross := measureReal_exists_abs_ge_stitchedSubgammaBoundary_of_abs_le
        (ℱ := ℱ) (P := P θ) (R := R) (μ_cond := μ_cond) (I := fun _ _ ↦ 1)
        hB hα hR_meas (hR_bd θ) (fun n ↦ stronglyMeasurable_const.sub (hμ_meas n)) hμc_eq
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ Eventually.of_forall fun _ ↦ Or.inr rfl)
      have hsub : {ω | ∃ t : ℕ, θ ∉ μ ⁻¹' empiricalVarianceConfidenceSeq X μ_hat B α t ω} ⊆
          {ω | ∃ t : ℕ,
            stitchedSubgammaBoundary B (∑ k ∈ Finset.range t, (1 : ℝ) * R k ω ^ 2) (α / 2) ≤
              |∑ k ∈ Finset.range t, (1 : ℝ) * (R k ω - μ_cond k ω)|} := by
        rintro ω ⟨t, ht⟩
        simp only [Set.mem_preimage, mem_empiricalVarianceConfidenceSeq_iff, not_imp, not_le] at ht
        rcases ht with ⟨htpos, hgt⟩
        refine ⟨t, le_of_lt ?_⟩
        have htR : (0 : ℝ) < t := Nat.cast_pos.mpr htpos
        have hmul := mul_lt_mul_of_pos_right hgt htR
        rw [div_mul_cancel₀ _ htR.ne', ← abs_of_pos htR, ← abs_mul] at hmul
        have hident1 : ∑ k ∈ Finset.range t, (1 : ℝ) * R k ω ^ 2 =
            empiricalVarianceProcess X μ_hat t ω := by simp [empiricalVarianceProcess, R]
        have hident2 : ∑ k ∈ Finset.range t, (1 : ℝ) * (R k ω - μ_cond k ω) =
            ((∑ k ∈ Finset.range t, X k ω) / t - μ θ) * t := by
          have hsum : ∑ k ∈ Finset.range t, (1 : ℝ) * (R k ω - μ_cond k ω) =
              (∑ k ∈ Finset.range t, X k ω) - t * μ θ := by
            simp only [one_mul, R, μ_cond, sub_sub_sub_cancel_right, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hsum]; field_simp [htR.ne']
        simpa only [abs_of_pos htR, hident1, hident2] using hmul
      exact (measureReal_mono hsub (measure_ne_top (P θ) _)).trans hcross
  exact ⟨hCS, fun θ ↦ by
    simpa only [Set.mem_preimage] using
      measureReal_forall_pos_mem_ge_of_isConfidenceSequence hCS θ⟩

/-- **Empirical-variance (empirical-Bernstein) confidence sequence theorem**: for real-parameter
laws `P θ` with conditional mean `θ` and predictable mean estimates `μ_hat k` satisfying
`|X k - μ_hat k| ≤ B` a.s., `empiricalVarianceConfidenceSeq X μ_hat B α` is a time-uniform
`(1 - α)`-confidence sequence. -/
theorem empiricalVariance_confidenceSequence
    {ℱ : Filtration ℕ mΩ} {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {X μ_hat : ℕ → Ω → ℝ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hμ_meas : ∀ n, StronglyMeasurable[ℱ n] (μ_hat n)) (hX_int : ∀ θ n, Integrable (X n) (P θ))
    (hR_bd : ∀ θ n, ∀ᵐ ω ∂(P θ), |X n ω - μ_hat n ω| ≤ B)
    (hcond : ∀ θ n, (P θ)[X n | ℱ n] =ᵐ[P θ] fun _ ↦ θ) :
    IsConfidenceSequence ℱ P (empiricalVarianceConfidenceSeq X μ_hat B α) α ∧
      ∀ θ : ℝ, 1 - α ≤
        (P θ).real {ω | ∀ t ≥ 1, θ ∈ empiricalVarianceConfidenceSeq X μ_hat B α t ω} :=
  empiricalVariance_confidenceSequence_of_mean (μ := id) hB hα hX_meas hμ_meas hX_int hR_bd hcond

/-- **Empirical-variance CS under `|X_k - θ| ≤ B` and `|μ̂_k - θ| ≤ B`**: if both the
observations and the predictable mean estimates stay within `B` of `θ` a.s., then
`|X_k - μ̂_k| ≤ 2 * B` a.s. and `empiricalVarianceConfidenceSeq X μ_hat (2 * B) α` is a
time-uniform `(1 - α)`-confidence sequence. -/
theorem empiricalVariance_confidenceSequence_of_abs_sub_le
    {ℱ : Filtration ℕ mΩ} {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {X μ_hat : ℕ → Ω → ℝ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hμ_meas : ∀ n, StronglyMeasurable[ℱ n] (μ_hat n))
    (hX_bd : ∀ θ n, ∀ᵐ ω ∂(P θ), |X n ω - θ| ≤ B)
    (hμ_bd : ∀ θ n, ∀ᵐ ω ∂(P θ), |μ_hat n ω - θ| ≤ B)
    (hcond : ∀ θ n, (P θ)[X n | ℱ n] =ᵐ[P θ] fun _ ↦ θ) :
    IsConfidenceSequence ℱ P (empiricalVarianceConfidenceSeq X μ_hat (2 * B) α) α ∧
      ∀ θ : ℝ, 1 - α ≤
        (P θ).real {ω | ∀ t ≥ 1, θ ∈ empiricalVarianceConfidenceSeq X μ_hat (2 * B) α t ω} := by
  have hX_int : ∀ θ n, Integrable (X n) (P θ) := fun θ n ↦ by
    refine (integrable_const (B + |θ|)).mono'
      ((hX_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable ?_
    filter_upwards [hX_bd θ n] with ω hω
    rw [Real.norm_eq_abs]
    calc |X n ω| = |(X n ω - θ) + θ| := by ring_nf
      _ ≤ |X n ω - θ| + |θ| := abs_add_le _ _
      _ ≤ B + |θ| := by linarith
  have hR_bd : ∀ θ n, ∀ᵐ ω ∂(P θ), |X n ω - μ_hat n ω| ≤ 2 * B := fun θ n ↦ by
    filter_upwards [hX_bd θ n, hμ_bd θ n] with ω h1 h2
    calc |X n ω - μ_hat n ω| = |(X n ω - θ) - (μ_hat n ω - θ)| := by ring_nf
      _ ≤ |X n ω - θ| + |μ_hat n ω - θ| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  exact empiricalVariance_confidenceSequence (by positivity) hα hX_meas hμ_meas hX_int hR_bd hcond

/-- **Bounded-betting confidence sequence** for `[0, 1]`-valued observations, obtained by
inverting the predictable betting wealth e-processes `bettingWealthProcess X (lam θ) θ` at
threshold `1 / α`. -/
noncomputable def boundedBettingConfidenceSeq (X : ℕ → Ω → ℝ)
    (lam : Set.Icc (0 : ℝ) 1 → ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) : Set (Set.Icc (0 : ℝ) 1) :=
  eProcessConfidenceSeq (fun θ ↦ bettingWealthProcess X (lam θ) (θ : ℝ)) α t ω

/-- Definitional formula for `boundedBettingConfidenceSeq`. -/
theorem boundedBettingConfidenceSeq_def (X : ℕ → Ω → ℝ)
    (lam : Set.Icc (0 : ℝ) 1 → ℕ → Ω → ℝ) (α : ℝ) : boundedBettingConfidenceSeq X lam α =
      eProcessConfidenceSeq (fun θ ↦ bettingWealthProcess X (lam θ) (θ : ℝ)) α := by rfl

/-- Pointwise evaluation of `boundedBettingConfidenceSeq`. -/
@[simp, grind =]
theorem boundedBettingConfidenceSeq_apply (X : ℕ → Ω → ℝ)
    (lam : Set.Icc (0 : ℝ) 1 → ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    boundedBettingConfidenceSeq X lam α t ω =
      {θ : Set.Icc (0 : ℝ) 1 | bettingWealthProcess X (lam θ) (θ : ℝ) t ω < 1 / α} := by rfl

/-- Membership characterization for `boundedBettingConfidenceSeq`. -/
@[grind =]
theorem mem_boundedBettingConfidenceSeq_iff {X : ℕ → Ω → ℝ}
    {lam : Set.Icc (0 : ℝ) 1 → ℕ → Ω → ℝ} {α : ℝ} {t : ℕ} {ω : Ω} {θ : Set.Icc (0 : ℝ) 1} :
    θ ∈ boundedBettingConfidenceSeq X lam α t ω ↔
      bettingWealthProcess X (lam θ) (θ : ℝ) t ω < 1 / α := Iff.rfl

/-- **Bounded-betting confidence sequence theorem**: for `[0, 1]`-valued observations `X k` with
conditional mean `θ ∈ [0, 1]` under `P θ` and predictable stakes `lam θ k` satisfying the
no-bankruptcy constraints `lam θ k * θ ≤ 1` and `-1 ≤ lam θ k * (1 - θ)` a.s.,
`boundedBettingConfidenceSeq X lam α` is a time-uniform `(1 - α)`-confidence sequence with
simultaneous coverage at least `1 - α` for all `t ≥ 1`. -/
theorem boundedBetting_confidenceSequence
    {ℱ : Filtration ℕ mΩ} {P : Set.Icc (0 : ℝ) 1 → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {X : ℕ → Ω → ℝ} {lam : Set.Icc (0 : ℝ) 1 → ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_unit : ∀ θ n, ∀ᵐ ω ∂(P θ), X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hlam_meas : ∀ θ n, StronglyMeasurable[ℱ n] (lam θ n))
    (hlam_bd : ∀ θ n, ∀ᵐ ω ∂(P θ),
      lam θ n ω * (θ : ℝ) ≤ 1 ∧ -(1 : ℝ) ≤ lam θ n ω * (1 - (θ : ℝ)))
    (hcond : ∀ θ n, (P θ)[X n | ℱ n] =ᵐ[P θ] fun _ ↦ (θ : ℝ)) :
    IsConfidenceSequence ℱ P (boundedBettingConfidenceSeq X lam α) α ∧
      ∀ θ : Set.Icc (0 : ℝ) 1,
        1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ boundedBettingConfidenceSeq X lam α t ω} := by
  have hE : ∀ θ : Set.Icc (0 : ℝ) 1,
      IsEProcess (bettingWealthProcess X (lam θ) (θ : ℝ)) ℱ (P θ) := fun θ ↦ by
    have hX_int : ∀ n, Integrable (X n) (P θ) := fun n ↦ by
      refine (integrable_const (1 : ℝ)).mono'
        ((hX_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable ?_
      filter_upwards [hX_unit θ n] with ω hω
      simp only [Real.norm_eq_abs, abs_of_nonneg hω.1]
      exact hω.2
    have hfac_nn : ∀ n, 0 ≤ᵐ[P θ] fun ω ↦ 1 + lam θ n ω * (X n ω - (θ : ℝ)) := fun n ↦ by
      filter_upwards [hX_unit θ n, hlam_bd θ n] with ω ⟨hx0, hx1⟩ ⟨h1, h2⟩
      have hconv : 1 + lam θ n ω * (X n ω - (θ : ℝ)) =
          (1 - X n ω) * (1 - lam θ n ω * (θ : ℝ)) +
            X n ω * (1 + lam θ n ω * (1 - (θ : ℝ))) := by ring
      rw [hconv]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hx0 (by linarith))
    exact isEProcess_bettingWealthProcess_of_condExp_eq hX_meas hX_int (hlam_meas θ) hfac_nn
      (hcond θ)
  have hCS : IsConfidenceSequence ℱ P (boundedBettingConfidenceSeq X lam α) α :=
    isConfidenceSequence_eProcessConfidenceSeq hα hE
  exact ⟨hCS, fun θ ↦ measureReal_forall_pos_mem_ge_of_isConfidenceSequence hCS θ⟩

/-- Specialization of `boundedBetting_confidenceSequence` for predictable stakes bounded in
absolute value by `1` (`|lam θ n ω| ≤ 1`). -/
theorem boundedBetting_confidenceSequence_of_abs_le_one
    {ℱ : Filtration ℕ mΩ} {P : Set.Icc (0 : ℝ) 1 → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {X : ℕ → Ω → ℝ} {lam : Set.Icc (0 : ℝ) 1 → ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_unit : ∀ θ n, ∀ᵐ ω ∂(P θ), X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hlam_meas : ∀ θ n, StronglyMeasurable[ℱ n] (lam θ n))
    (hlam_abs : ∀ θ n, ∀ᵐ ω ∂(P θ), |lam θ n ω| ≤ 1)
    (hcond : ∀ θ n, (P θ)[X n | ℱ n] =ᵐ[P θ] fun _ ↦ (θ : ℝ)) :
    IsConfidenceSequence ℱ P (boundedBettingConfidenceSeq X lam α) α ∧
      ∀ θ : Set.Icc (0 : ℝ) 1,
        1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ boundedBettingConfidenceSeq X lam α t ω} := by
  refine boundedBetting_confidenceSequence hα hX_meas hX_unit hlam_meas (fun θ n ↦ ?_) hcond
  filter_upwards [hlam_abs θ n] with ω hω
  rcases abs_le.mp hω with ⟨_, _⟩
  have hθ0 : 0 ≤ (θ : ℝ) := θ.2.1
  have hθ1 : (θ : ℝ) ≤ 1 := θ.2.2; exact ⟨by nlinarith, by nlinarith⟩

end EmpiricalVarianceAndBettingCS

/-! ### Section 6: Non-degenerate infinite-horizon i.i.d. witnesses -/

section Witnesses
private lemma interval_cs_ne_univ (c r : ℝ) : Set.Icc (c - r) (c + r) ≠ Set.univ := fun h ↦ by
  have hmem : c + r + 1 ∈ Set.Icc (c - r) (c + r) := h ▸ Set.mem_univ _; linarith [hmem.2]

private def iidNaturalFiltration (α : Type*) [mα : MeasurableSpace α] :
    Filtration ℕ (MeasurableSpace.pi (m := fun _ : ℕ ↦ mα)) where
  seq n := ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun ω : ℕ → α ↦ ω k) mα
  mono' _ _ hij := biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hij
  le' _ := iSup₂_le fun k _ ↦ Measurable.comap_le (measurable_pi_apply k)

private lemma stronglyMeasurable_eval_iidNaturalFiltration {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) (n : ℕ) :
    StronglyMeasurable[iidNaturalFiltration α (n + 1)] (fun ω : ℕ → α ↦ f (ω n)) :=
  (hf.comp ((comap_measurable (fun ω : ℕ → α ↦ ω n)).mono
    (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl) le_rfl)).stronglyMeasurable

private lemma condExp_eval_infinitePi {α : Type*} [mα : MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Measurable f) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν))[fun ω : ℕ → α ↦ f (ω n) | iidNaturalFiltration α n]
      =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ ν)] fun _ ↦ ∫ x, f x ∂ν := by
  let P : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hind_all : iIndep (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → α ↦ ω k) mα) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (fun _ ↦ measurable_id)).iIndep
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → α ↦ ω n) mα)
      (iidNaturalFiltration α n) P := by
    have hdisj : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} :=
      Set.disjoint_singleton_left.mpr (by simp)
    have h := indep_iSup_of_disjoint (fun k ↦ Measurable.comap_le (measurable_pi_apply k)) hind_all
      hdisj
    simpa only [iSup_singleton, Set.mem_ofPred_eq, iidNaturalFiltration] using h
  have hce := MeasureTheory.condExp_indep_eq (Measurable.comap_le (measurable_pi_apply n))
    ((iidNaturalFiltration α).le n)
    ((hf.comp (comap_measurable (fun ω : ℕ → α ↦ ω n))).stronglyMeasurable) hind
  have hint_eq : ∫ ω, f (ω n) ∂P = ∫ x, f x ∂ν := by
    rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) n,
      integral_map (measurable_pi_apply n).aemeasurable hf.aestronglyMeasurable]
  filter_upwards [hce] with ω hω
  exact hω.trans hint_eq

private lemma infinitePi_const_ne {α : Type*} [mα : MeasurableSpace α]
    {ν₁ ν₂ : Measure α} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (s : Set α) (hne : ν₁ s ≠ ν₂ s) :
    Measure.infinitePi (fun _ : ℕ ↦ ν₁) ≠ Measure.infinitePi (fun _ : ℕ ↦ ν₂) := fun h ↦ by
  have h1 : (Measure.infinitePi (fun _ : ℕ ↦ ν₁)).map (fun ω ↦ ω 0) =
      (Measure.infinitePi (fun _ : ℕ ↦ ν₂)).map (fun ω ↦ ω 0) :=
    congrArg (Measure.map fun ω ↦ ω 0) h
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at h1
  exact hne (congrArg (fun μ : Measure α ↦ μ s) h1)

private noncomputable def rademacherMeasure (θ : ℝ) : Measure ℝ :=
  bernoulliMeasure (θ + 1) (θ - 1) ⟨1 / 2, by norm_num⟩

private instance instIsProbabilityMeasureRademacher (θ : ℝ) :
    IsProbabilityMeasure (rademacherMeasure θ) := by
  dsimp only [rademacherMeasure]; infer_instance

private lemma rademacher_infinitePi_ne : Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure 0) ≠
      Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure 1) := by
  refine infinitePi_const_ne {1} (fun h ↦ ?_)
  dsimp only [rademacherMeasure] at h
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) (by norm_num)
      (by norm_num),
    bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton 1) (by norm_num)
      (by norm_num)] at h
  have hreal := congrArg ENNReal.toReal h; norm_num at hreal

private lemma isTestSupermartingale_rademacher (θ lam : ℝ) : IsTestSupermartingale
      (subgaussianExpSupermartingale
        (fun t ω ↦ (∑ k ∈ Finset.range t, ω k) - θ * (t : ℝ)) (fun t _ ↦ (t : ℝ)) lam)
      (iidNaturalFiltration ℝ) (Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure θ)) := by
  let ν : Measure ℝ := rademacherMeasure θ
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hf : Measurable (fun x : ℝ ↦ Real.exp (lam * (x - θ))) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_id.sub measurable_const))
  have hint : ∀ n, Integrable (fun ω : ℕ → ℝ ↦ Real.exp (lam * (ω n - θ))) P := fun n ↦ by
    have hi : Integrable (fun x : ℝ ↦ Real.exp (lam * (x - θ)))
        (P.map (fun ω : ℕ → ℝ ↦ ω n)) := by
      rw [Measure.infinitePi_map_eval]; exact integrable_bernoulliMeasure _ _ _ _
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_pi_apply n).aemeasurable).mp hi
  have hmgf : ∀ n, P[fun ω : ℕ → ℝ ↦ Real.exp (lam * (ω n - θ)) | iidNaturalFiltration ℝ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam ^ 2 / 2 * (1 : ℝ) ^ 2) := fun n ↦ by
    filter_upwards [condExp_eval_infinitePi ν hf n] with ω hω
    rw [hω]; dsimp only [ν, rademacherMeasure]; rw [integral_bernoulliMeasure]
    simp only [smul_eq_mul, one_pow, mul_one]
    have hcosh : (1 / 2 : ℝ) * Real.exp (lam * (θ + 1 - θ)) +
        (1 - (1 / 2 : ℝ)) * Real.exp (lam * (θ - 1 - θ)) = Real.cosh lam := by
      rw [Real.cosh_eq, show lam * (θ + 1 - θ) = lam by ring,
        show lam * (θ - 1 - θ) = -lam by ring]; ring
    simpa only [hcosh] using Real.cosh_le_exp_half_sq lam
  have h := isTestSupermartingale_subgaussianExpSupermartingale_of_condMGF_const
    (ℱ := iidNaturalFiltration ℝ) (P := P) (X := fun n ω ↦ ω n) (σ := 1) (θ := θ) (lam := lam)
    (stronglyMeasurable_eval_iidNaturalFiltration measurable_id) hint hmgf
  convert h using 1; ext t ω
  simp only [subgaussianExpSupermartingale_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, one_pow, mul_one]; congr 1; ring

/-- **Non-degenerate i.i.d. shifted Rademacher witness** for
`gaussianMixture_confidenceSequence`. -/
theorem exists_nontrivial_gaussianMixture_confidenceSequence :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (P : ℝ → Measure (ℕ → ℝ)) (S_obs V : ℕ → (ℕ → ℝ) → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ P 0 ≠ P 1 ∧
      gaussianMixtureMeanCS S_obs V 1 (1 / 2) 1 (fun _ ↦ 0) ≠ Set.univ ∧
      IsConfidenceSequence ℱ P (gaussianMixtureMeanCS S_obs V 1 (1 / 2)) (1 / 2) ∧
      ∀ θ : ℝ, 1 - (1 / 2 : ℝ) ≤
        (P θ).real {ω | ∀ t ≥ 1, θ ∈ gaussianMixtureMeanCS S_obs V 1 (1 / 2) t ω} := by
  let S_obs : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range t, ω k
  let V : ℕ → (ℕ → ℝ) → ℝ := fun t _ ↦ (t : ℝ)
  have hne : gaussianMixtureMeanCS S_obs V 1 (1 / 2) 1 (fun _ ↦ 0) ≠ Set.univ := by
    simpa [gaussianMixtureMeanCS_apply, S_obs, V] using interval_cs_ne_univ 0 _
  have hmain := gaussianMixture_confidenceSequence (ℱ := iidNaturalFiltration ℝ)
    (P := fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure θ))
    (S_obs := S_obs) (V := V) (τ := 1) (α := 1 / 2) zero_lt_one (by norm_num)
    (stronglyAdapted_finset_sum_prev (stronglyMeasurable_eval_iidNaturalFiltration measurable_id))
    (fun _ ↦ stronglyMeasurable_const) (fun t _ ↦ Nat.cast_nonneg t)
    isTestSupermartingale_rademacher
  exact ⟨_, _, S_obs, V, fun _ ↦ inferInstance, rademacher_infinitePi_ne, hne, hmain.1, hmain.2⟩

/-- **Non-degenerate i.i.d. shifted Rademacher witness** for
`stitched_iteratedLog_confidenceSequence`. -/
theorem exists_nontrivial_stitched_iteratedLog_confidenceSequence :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (P : ℝ → Measure (ℕ → ℝ)) (S_obs V : ℕ → (ℕ → ℝ) → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ P 0 ≠ P 1 ∧
      stitchedLILConfidenceSeq S_obs V (1 / 2) 1 (fun _ ↦ 0) ≠ Set.univ ∧
      IsConfidenceSequence ℱ P (stitchedLILConfidenceSeq S_obs V (1 / 2)) (1 / 2) ∧
      ∀ θ : ℝ, 1 - (1 / 2 : ℝ) ≤
        (P θ).real {ω | ∀ t ≥ 1, θ ∈ stitchedLILConfidenceSeq S_obs V (1 / 2) t ω} := by
  let S_obs : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range t, ω k
  let V : ℕ → (ℕ → ℝ) → ℝ := fun t _ ↦ (t : ℝ)
  have hne : stitchedLILConfidenceSeq S_obs V (1 / 2) 1 (fun _ ↦ 0) ≠ Set.univ := by
    simpa [stitchedLILConfidenceSeq_apply, S_obs, V] using interval_cs_ne_univ 0 _
  have hE_neg : ∀ θ lam : ℝ, 0 ≤ lam → IsEProcess
      (subgaussianExpSupermartingale (fun t ω ↦ -(S_obs t ω - θ * V t ω)) V lam)
      (iidNaturalFiltration ℝ)
      (Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure θ)) := fun θ lam _ ↦ by
    have h := (isTestSupermartingale_rademacher θ (-lam)).isEProcess
    convert h using 1; ext t ω; simp only [subgaussianExpSupermartingale_apply]; congr 1; ring
  have hmain := stitched_iteratedLog_confidenceSequence (ℱ := iidNaturalFiltration ℝ)
    (P := fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure θ))
    (S_obs := S_obs) (V := V) (α := 1 / 2) (by norm_num)
    (stronglyAdapted_finset_sum_prev (stronglyMeasurable_eval_iidNaturalFiltration measurable_id))
    (fun _ ↦ stronglyMeasurable_const)
    (fun θ lam _ ↦ (isTestSupermartingale_rademacher θ lam).isEProcess) hE_neg
  exact ⟨_, _, S_obs, V, fun _ ↦ inferInstance, rademacher_infinitePi_ne, hne, hmain.1, hmain.2⟩

private noncomputable def bernoulliBoolMeasure (θ : Set.Icc (0 : ℝ) 1) : Measure Bool :=
  bernoulliMeasure true false θ

private instance instIsProbabilityMeasureBernoulliBool (θ : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure θ) := by
  dsimp only [bernoulliBoolMeasure]; infer_instance

private lemma bernoulliBool_infinitePi_ne :
    Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure ⟨0, by norm_num⟩) ≠
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure ⟨1, by norm_num⟩) := by
  refine infinitePi_const_ne {true} (fun h ↦ ?_)
  simp only [bernoulliBoolMeasure, bernoulliMeasure_apply _ (measurableSet_singleton true)] at h
  norm_num at h

private lemma bernoulliBool_X_meas (n : ℕ) :
    StronglyMeasurable[iidNaturalFiltration Bool (n + 1)]
      (fun ω : ℕ → Bool ↦ if ω n then (1 : ℝ) else 0) :=
  stronglyMeasurable_eval_iidNaturalFiltration
    (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) Measurable.of_discrete n

private lemma bernoulliBool_X_int (θ : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Integrable (fun ω : ℕ → Bool ↦ if ω n then (1 : ℝ) else 0)
      (Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure θ)) :=
  (integrable_const (1 : ℝ)).mono'
    ((bernoulliBool_X_meas n).mono ((iidNaturalFiltration Bool).le (n + 1))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)

private lemma bernoulliBool_condExp (θ : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure θ))[
      fun ω : ℕ → Bool ↦ if ω n then (1 : ℝ) else 0 | iidNaturalFiltration Bool n]
      =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure θ)] fun _ ↦ (θ : ℝ) := by
  filter_upwards [condExp_eval_infinitePi (bernoulliBoolMeasure θ)
    (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) Measurable.of_discrete n] with ω hω
  rw [hω]; dsimp only [bernoulliBoolMeasure]; rw [integral_bernoulliMeasure]; simp

/-- **Non-degenerate i.i.d. Bernoulli witness** for `empiricalVariance_confidenceSequence`. -/
theorem exists_nontrivial_empiricalVariance_confidenceSequence :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Set.Icc (0 : ℝ) 1 → Measure (ℕ → Bool)) (X μ_hat : ℕ → (ℕ → Bool) → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ P ⟨0, by norm_num⟩ ≠ P ⟨1, by norm_num⟩ ∧
      empiricalVarianceConfidenceSeq X μ_hat 1 (1 / 2) 1 (fun _ ↦ false) ≠ Set.univ ∧
      IsConfidenceSequence ℱ P
        (fun t ω ↦ Subtype.val ⁻¹' empiricalVarianceConfidenceSeq X μ_hat 1 (1 / 2) t ω) (1 / 2) ∧
      ∀ θ : Set.Icc (0 : ℝ) 1, 1 - (1 / 2 : ℝ) ≤
        (P θ).real {ω | ∀ t ≥
          1, (θ : ℝ) ∈ empiricalVarianceConfidenceSeq X μ_hat 1 (1 / 2) t ω} := by
  let X : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ if ω n then 1 else 0
  let μ_hat : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1 / 2
  have hne : empiricalVarianceConfidenceSeq X μ_hat 1 (1 / 2) 1 (fun _ ↦ false) ≠ Set.univ := by
    simpa [empiricalVarianceConfidenceSeq_apply, X] using interval_cs_ne_univ 0 _
  have hmain := empiricalVariance_confidenceSequence_of_mean (ℱ := iidNaturalFiltration Bool)
    (P := fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure θ)) (μ := Subtype.val)
    (X := X) (μ_hat := μ_hat) (B := 1) (α := 1 / 2) zero_le_one (by norm_num)
    bernoulliBool_X_meas (fun _ ↦ stronglyMeasurable_const) bernoulliBool_X_int
    (fun _ _ ↦ Eventually.of_forall fun ω ↦ by dsimp only [X, μ_hat]; split_ifs <;> norm_num)
    bernoulliBool_condExp
  exact ⟨_, _, X, μ_hat, fun _ ↦ inferInstance, bernoulliBool_infinitePi_ne, hne, hmain.1, hmain.2⟩

/-- **Non-degenerate i.i.d. Bernoulli witness** for `boundedBetting_confidenceSequence`. -/
theorem exists_nontrivial_boundedBetting_confidenceSequence :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Set.Icc (0 : ℝ) 1 → Measure (ℕ → Bool))
      (X : ℕ → (ℕ → Bool) → ℝ) (lam : Set.Icc (0 : ℝ) 1 → ℕ → (ℕ → Bool) → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ P ⟨0, by norm_num⟩ ≠ P ⟨1, by norm_num⟩ ∧
      boundedBettingConfidenceSeq X lam (2 / 3) 1 (fun _ ↦ true) ≠ Set.univ ∧
      IsConfidenceSequence ℱ P (boundedBettingConfidenceSeq X lam (2 / 3)) (2 / 3) ∧
      ∀ θ : Set.Icc (0 : ℝ) 1, 1 - (2 / 3 : ℝ) ≤
        (P θ).real {ω | ∀ t ≥ 1, θ ∈ boundedBettingConfidenceSeq X lam (2 / 3) t ω} := by
  let X : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ if ω n then 1 else 0
  let lam : Set.Icc (0 : ℝ) 1 → ℕ → (ℕ → Bool) → ℝ := fun _ _ _ ↦ 1
  have hne : boundedBettingConfidenceSeq X lam (2 / 3) 1 (fun _ ↦ true) ≠ Set.univ := by
    intro h
    have hmem : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
        boundedBettingConfidenceSeq X lam (2 / 3) 1 (fun _ ↦ true) := h ▸ Set.mem_univ _
    rw [mem_boundedBettingConfidenceSeq_iff, bettingWealthProcess_succ, bettingWealthProcess_zero]
      at hmem
    simp only [X, lam, Pi.one_apply, ↓reduceIte, sub_zero, mul_one, one_mul] at hmem
    norm_num at hmem
  have hmain := boundedBetting_confidenceSequence_of_abs_le_one (ℱ := iidNaturalFiltration Bool)
    (P := fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure θ))
    (X := X) (lam := lam) (α := 2 / 3) (by norm_num) bernoulliBool_X_meas
    (fun _ _ ↦ Eventually.of_forall fun ω ↦ by dsimp only [X]; split_ifs <;> norm_num)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ by norm_num [lam]) bernoulliBool_condExp
  exact ⟨_, _, X, lam, fun _ ↦ inferInstance, bernoulliBool_infinitePi_ne, hne, hmain.1, hmain.2⟩

end Witnesses
end
end PaperLib.Statistics.Confidence.AnytimeValid
