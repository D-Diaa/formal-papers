module

public import PaperLib.Probability.Process.BalancedAllocation.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Allocation Processes: Noisy Two-Choice Models and Simulation Hierarchy

Reusable theory of one-choice and two-sample balls-into-bins allocation processes over a filtered
probability space `(Ω, ℱ, μ)`, including adversarial comparison errors, adversarial load estimation,
greedy-bounded and myopic comparison models, delayed and batched information models, general noisy
comparison models, and Gaussian load-noise probabilities.

## Main declarations

- `ProbabilityTheory.BalancedAllocation.IsOneChoice` and
  `ProbabilityTheory.BalancedAllocation.IsOneChoice.hasProbAllocVec`: uniform one-choice processes
  and their canonical uniform probability allocation vector.
- `ProbabilityTheory.BalancedAllocation.TwoSampleProcess`: sequential allocation processes that
  sample two independent uniform candidate bins per step and allocate to one of them, with marginal
  identities (`TwoSampleProcess.condExp_sample₁_eq`, `TwoSampleProcess.condExp_sample₂_eq`) and the
  universal `2 / n` allocation bound (`TwoSampleProcess.condExp_ballBin_le_two_div`,
  `TwoSampleProcess.probAllocVec_le_two_div`).
- `ProbabilityTheory.BalancedAllocation.IsTwoChoice`,
  `ProbabilityTheory.BalancedAllocation.IsAdvComp`,
  `ProbabilityTheory.BalancedAllocation.IsAdvLoad`,
  `ProbabilityTheory.BalancedAllocation.IsGreedyBounded`,
  `ProbabilityTheory.BalancedAllocation.IsMyopicComp`,
  `ProbabilityTheory.BalancedAllocation.IsDelay`,
  `ProbabilityTheory.BalancedAllocation.IsBatched`,
  `ProbabilityTheory.BalancedAllocation.IsNoisyComp`,
  `ProbabilityTheory.BalancedAllocation.gaussianNoiseProb`, and
  `ProbabilityTheory.BalancedAllocation.IsGaussianNoisyLoad`: noiseless, adversarial, delayed,
  batched, and probabilistic noisy two-choice comparison models.
- Simulation hierarchy theorems (`isAdvComp_mono`, `isAdvComp_zero_iff_isTwoChoice`,
  `IsTwoChoice.isAdvComp`, `IsAdvLoad.isAdvComp_two_mul`, `IsGreedyBounded.isAdvComp`,
  `IsMyopicComp.isAdvComp`, `IsBatched.isDelay`, `isDelay_one_iff_isTwoChoice`,
  `IsBatched.isTwoChoice_of_one`, `IsDelay.isAdvComp_pred`, `IsBatched.isAdvComp_pred`) and
  Gaussian noise probability properties (`gaussianNoiseProb_mem_Icc`, `gaussianNoiseProb_monotone`,
  `tendsto_gaussianNoiseProb_atTop`).
- `ProbabilityTheory.BalancedAllocation.exists_nontrivial_twoChoiceProcess`: explicit non-vacuity
  witness on the infinite product probability space `(ℕ → (Fin 2 × Fin 2) × Bool)`.
-/

open MeasureTheory Finset Filter

namespace ProbabilityTheory.BalancedAllocation

noncomputable section

/-! ### Private conditional-expectation helpers -/

private theorem condExp_finset_sum {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (μ[f i | m]) ω := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      have hfun : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = f a + (fun ω ↦ ∑ i ∈ t, f i ω) := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hfun]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (condExp_const (m := m) (μ := μ) hm (0 : ℝ)).eventuallyEq
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + (fun ω ↦ ∑ i ∈ s, f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hfun]
    filter_upwards [condExp_add (m := m) (μ := μ) hfa (hint_sum s hfs), ih hfs] with ω h1 h2
    simp only [Pi.add_apply, Finset.sum_insert ha] at h1 ⊢
    rw [h1, h2]

private theorem integrable_ind_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    {X Y : Ω → Fin n} (hX : Measurable X) (hY : Measurable Y) :
    Integrable (fun ω ↦ if X ω = Y ω then (1 : ℝ) else 0) μ := by
  have hsm : StronglyMeasurable (fun ω ↦ if X ω = Y ω then (1 : ℝ) else 0) :=
    (Measurable.ite (measurableSet_eq_fun hX hY) measurable_const
      measurable_const).stronglyMeasurable
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
  filter_upwards with ω
  split_ifs <;> norm_num

private theorem integrable_ind_and {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    {X Y : Ω → Fin n} (hX : Measurable X) (hY : Measurable Y) (a b : Fin n) :
    Integrable (fun ω ↦ if X ω = a ∧ Y ω = b then (1 : ℝ) else 0) μ := by
  have hset : MeasurableSet {ω | X ω = a ∧ Y ω = b} :=
    (measurableSet_eq_fun hX measurable_const).inter (measurableSet_eq_fun hY measurable_const)
  have hsm : StronglyMeasurable (fun ω ↦ if X ω = a ∧ Y ω = b then (1 : ℝ) else 0) :=
    (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
  filter_upwards with ω
  split_ifs <;> norm_num

private theorem integrable_mul_ind {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    {X Y Z W : Ω → Fin n} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (hW : Measurable W) :
    Integrable (fun ω ↦
      (if X ω = Y ω then (1 : ℝ) else 0) * (if Z ω = W ω then (1 : ℝ) else 0)) μ := by
  have hsm1 : StronglyMeasurable (fun ω ↦ if X ω = Y ω then (1 : ℝ) else 0) :=
    (Measurable.ite (measurableSet_eq_fun hX hY) measurable_const
      measurable_const).stronglyMeasurable
  have hsm2 : StronglyMeasurable (fun ω ↦ if Z ω = W ω then (1 : ℝ) else 0) :=
    (Measurable.ite (measurableSet_eq_fun hZ hW) measurable_const
      measurable_const).stronglyMeasurable
  refine Integrable.of_bound (hsm1.mul hsm2).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  split_ifs <;> norm_num

public section

/-! ### One-choice allocation process -/

/-- A sequential allocation process `P` is a one-choice process if at every step `t`, given `ℱ t`,
each bin `i : Fin n` is selected with conditional probability `1 / n`. -/
def IsOneChoice {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : AllocationProcess μ ℱ n) : Prop :=
  ∀ t (i : Fin n),
    μ[fun ω ↦ if P.ballBin t ω = i then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ] fun _ ↦ 1 / (n : ℝ)

theorem isOneChoice_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : AllocationProcess μ ℱ n) :
    IsOneChoice P ↔
      ∀ t (i : Fin n),
        μ[fun ω ↦ if P.ballBin t ω = i then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
          fun _ ↦ 1 / (n : ℝ) := by rfl

/-- Every one-choice allocation process on `n > 0` bins over a finite measure space admits the
constant uniform probability allocation vector `oneChoiceProbVec n`. -/
theorem IsOneChoice.hasProbAllocVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {P : AllocationProcess μ ℱ n} (hP : IsOneChoice P) (hn : 0 < n) :
    HasProbAllocVec P (fun _ _ ↦ oneChoiceProbVec n) := by
  rw [hasProbAllocVec_def]
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ isProbAllocVec_oneChoice hn, fun t i ↦ ?_⟩
  have hdecomp : (fun ω ↦ if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0) =
      fun ω ↦ ∑ j : Fin n,
        (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) *
          (if P.ballBin t ω = j then (1 : ℝ) else 0) := by
    ext ω
    rw [Finset.sum_eq_single (rankPerm (P.load t ω) i)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  have hm_ball : Measurable (P.ballBin t) := (P.measurable_ballBin t).mono (ℱ.le (t + 1)) le_rfl
  have hm_rank : Measurable[ℱ t] (fun ω ↦ rankPerm (P.load t ω) i) :=
    (measurable_of_countable (fun x : Fin n → ℕ ↦ rankPerm x i)).comp (P.measurable_load t)
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦
        (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) *
          (if P.ballBin t ω = j then (1 : ℝ) else 0)) μ :=
    fun j _ ↦ integrable_mul_ind (hm_rank.mono (ℱ.le t) le_rfl) measurable_const
      hm_ball measurable_const
  have hsum := condExp_finset_sum (μ := μ) (ℱ.le t) Finset.univ hint
  have hterm : ∀ j : Fin n,
      μ[fun ω ↦ (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) *
        (if P.ballBin t ω = j then (1 : ℝ) else 0) | ℱ t] =ᵐ[μ]
      fun ω ↦ (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) * (1 / (n : ℝ)) := by
    intro j
    have hsm : StronglyMeasurable[ℱ t]
        (fun ω ↦ if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) :=
      (Measurable.ite (measurableSet_eq_fun hm_rank measurable_const) measurable_const
        measurable_const).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (μ := μ) hsm
      (hint j (Finset.mem_univ j)) (integrable_ind_eq hm_ball measurable_const)
    filter_upwards [hpull, hP t j] with ω h1 h2
    have h1' : (μ[fun ω' ↦ (if rankPerm (P.load t ω') i = j then (1 : ℝ) else 0) *
          (if P.ballBin t ω' = j then (1 : ℝ) else 0) | ℱ t]) ω =
        (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) *
          (μ[fun ω' ↦ if P.ballBin t ω' = j then (1 : ℝ) else 0 | ℱ t]) ω := h1
    rw [h1', h2]
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω h1 h2
  rw [h1, Finset.sum_congr rfl (fun j _ ↦ h2 j), Finset.sum_eq_single (rankPerm (P.load t ω) i)]
  · simp [oneChoiceProbVec_apply]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Two-sample allocation process -/

/-- A sequential allocation process that at each step `t` draws two conditionally independent
uniform candidate bins `sample₁ t` and `sample₂ t` (given `ℱ t`) and places the ball into one of
those two sampled bins. -/
structure TwoSampleProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ) extends AllocationProcess μ ℱ n where
  /-- First sampled candidate bin at step `t`. -/
  sample₁ : ℕ → Ω → Fin n
  /-- Second sampled candidate bin at step `t`. -/
  sample₂ : ℕ → Ω → Fin n
  /-- The first sample at step `t` is `ℱ (t + 1)`-measurable. -/
  measurable_sample₁ : ∀ t, Measurable[ℱ (t + 1)] (sample₁ t)
  /-- The second sample at step `t` is `ℱ (t + 1)`-measurable. -/
  measurable_sample₂ : ∀ t, Measurable[ℱ (t + 1)] (sample₂ t)
  /-- Given `ℱ t`, `(sample₁ t, sample₂ t)` is uniformly distributed on `Fin n × Fin n`. -/
  condExp_samples : ∀ t (i j : Fin n),
    μ[fun ω ↦ if sample₁ t ω = i ∧ sample₂ t ω = j then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
      fun _ ↦ 1 / ((n : ℝ) ^ 2)
  /-- Every allocated ball is placed into one of the two sampled candidate bins. -/
  ballBin_mem_samples : ∀ t ω, ballBin t ω = sample₁ t ω ∨ ballBin t ω = sample₂ t ω

namespace TwoSampleProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}

/-- Marginal conditional distribution of `sample₁ t` given `ℱ t` is uniform on `Fin n`. -/
theorem condExp_sample₁_eq [IsFiniteMeasure μ] (P : TwoSampleProcess μ ℱ n)
    (hn : 0 < n) (t : ℕ) (i : Fin n) :
    μ[fun ω ↦ if P.sample₁ t ω = i then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ] fun _ ↦ 1 / (n : ℝ) := by
  have hdecomp : (fun ω ↦ if P.sample₁ t ω = i then (1 : ℝ) else 0) =
      fun ω ↦ ∑ j : Fin n, if P.sample₁ t ω = i ∧ P.sample₂ t ω = j then (1 : ℝ) else 0 := by
    ext ω
    rw [Finset.sum_eq_single (P.sample₂ t ω)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  have hm1 : Measurable (P.sample₁ t) := (P.measurable_sample₁ t).mono (ℱ.le (t + 1)) le_rfl
  have hm2 : Measurable (P.sample₂ t) := (P.measurable_sample₂ t).mono (ℱ.le (t + 1)) le_rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ if P.sample₁ t ω = i ∧ P.sample₂ t ω = j then (1 : ℝ) else 0) μ :=
    fun j _ ↦ integrable_ind_and hm1 hm2 i j
  have hsum := condExp_finset_sum (μ := μ) (ℱ.le t) Finset.univ hint
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  filter_upwards [hsum, ae_all_iff.mpr (fun j ↦ P.condExp_samples t i j)] with ω h1 h2
  rw [h1, Finset.sum_congr rfl (fun j _ ↦ h2 j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Marginal conditional distribution of `sample₂ t` given `ℱ t` is uniform on `Fin n`. -/
theorem condExp_sample₂_eq [IsFiniteMeasure μ] (P : TwoSampleProcess μ ℱ n)
    (hn : 0 < n) (t : ℕ) (j : Fin n) :
    μ[fun ω ↦ if P.sample₂ t ω = j then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ] fun _ ↦ 1 / (n : ℝ) := by
  have hdecomp : (fun ω ↦ if P.sample₂ t ω = j then (1 : ℝ) else 0) =
      fun ω ↦ ∑ i : Fin n, if P.sample₁ t ω = i ∧ P.sample₂ t ω = j then (1 : ℝ) else 0 := by
    ext ω
    rw [Finset.sum_eq_single (P.sample₁ t ω)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  have hm1 : Measurable (P.sample₁ t) := (P.measurable_sample₁ t).mono (ℱ.le (t + 1)) le_rfl
  have hm2 : Measurable (P.sample₂ t) := (P.measurable_sample₂ t).mono (ℱ.le (t + 1)) le_rfl
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ if P.sample₁ t ω = i ∧ P.sample₂ t ω = j then (1 : ℝ) else 0) μ :=
    fun i _ ↦ integrable_ind_and hm1 hm2 i j
  have hsum := condExp_finset_sum (μ := μ) (ℱ.le t) Finset.univ hint
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  filter_upwards [hsum, ae_all_iff.mpr (fun i ↦ P.condExp_samples t i j)] with ω h1 h2
  rw [h1, Finset.sum_congr rfl (fun i _ ↦ h2 i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- In any two-sample allocation process, each fixed bin `i` receives the ball at step `t` with
conditional probability at most `2 / n` given `ℱ t`. -/
theorem condExp_ballBin_le_two_div [IsFiniteMeasure μ] (P : TwoSampleProcess μ ℱ n)
    (hn : 0 < n) (t : ℕ) (i : Fin n) :
    μ[fun ω ↦ if P.ballBin t ω = i then (1 : ℝ) else 0 | ℱ t] ≤ᵐ[μ] fun _ ↦ 2 / (n : ℝ) := by
  have hm_ball : Measurable (P.ballBin t) := (P.measurable_ballBin t).mono (ℱ.le (t + 1)) le_rfl
  have hm1 : Measurable (P.sample₁ t) := (P.measurable_sample₁ t).mono (ℱ.le (t + 1)) le_rfl
  have hm2 : Measurable (P.sample₂ t) := (P.measurable_sample₂ t).mono (ℱ.le (t + 1)) le_rfl
  have h_int_b := integrable_ind_eq (μ := μ) hm_ball (measurable_const (a := i))
  have h_int_1 := integrable_ind_eq (μ := μ) hm1 (measurable_const (a := i))
  have h_int_2 := integrable_ind_eq (μ := μ) hm2 (measurable_const (a := i))
  have hle : (fun ω ↦ if P.ballBin t ω = i then (1 : ℝ) else 0) ≤ᵐ[μ]
      (fun ω ↦ if P.sample₁ t ω = i then (1 : ℝ) else 0) +
      (fun ω ↦ if P.sample₂ t ω = i then (1 : ℝ) else 0) := by
    filter_upwards with ω
    simp only [Pi.add_apply]
    rcases P.ballBin_mem_samples t ω with h | h <;> rw [h] <;> split_ifs <;> linarith
  have hmono := condExp_mono (m := ℱ t) h_int_b (h_int_1.add h_int_2) hle
  have hadd := condExp_add (m := ℱ t) h_int_1 h_int_2
  filter_upwards [hmono, hadd, P.condExp_sample₁_eq hn t i, P.condExp_sample₂_eq hn t i]
    with ω h1 h2 h3 h4
  have h2' : (μ[(fun ω' ↦ if P.sample₁ t ω' = i then (1 : ℝ) else 0) +
      (fun ω' ↦ if P.sample₂ t ω' = i then (1 : ℝ) else 0) | ℱ t]) ω =
      (μ[fun ω' ↦ if P.sample₁ t ω' = i then (1 : ℝ) else 0 | ℱ t]) ω +
      (μ[fun ω' ↦ if P.sample₂ t ω' = i then (1 : ℝ) else 0 | ℱ t]) ω := h2
  have htwo : (1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) := by ring
  linarith [h1, h2', h3, h4, htwo]

/-- In any two-sample allocation process, the `i`-th most loaded bin `rankPerm (P.load t ω) i`
receives the ball at step `t` with conditional probability at most `2 / n` given `ℱ t`. -/
theorem condExp_ballBin_rankPerm_le_two_div [IsFiniteMeasure μ] (P : TwoSampleProcess μ ℱ n)
    (hn : 0 < n) (t : ℕ) (i : Fin n) :
    μ[fun ω ↦ if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0 | ℱ t] ≤ᵐ[μ]
      fun _ ↦ 2 / (n : ℝ) := by
  have hdecomp : (fun ω ↦ if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0) =
      fun ω ↦ ∑ j : Fin n,
        (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) *
          (if P.ballBin t ω = j then (1 : ℝ) else 0) := by
    ext ω
    rw [Finset.sum_eq_single (rankPerm (P.load t ω) i)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  have hm_ball : Measurable (P.ballBin t) := (P.measurable_ballBin t).mono (ℱ.le (t + 1)) le_rfl
  have hm_rank : Measurable[ℱ t] (fun ω ↦ rankPerm (P.load t ω) i) :=
    (measurable_of_countable (fun x : Fin n → ℕ ↦ rankPerm x i)).comp (P.measurable_load t)
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦
        (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) *
          (if P.ballBin t ω = j then (1 : ℝ) else 0)) μ :=
    fun j _ ↦ integrable_mul_ind (hm_rank.mono (ℱ.le t) le_rfl) measurable_const
      hm_ball measurable_const
  have hsum := condExp_finset_sum (μ := μ) (ℱ.le t) Finset.univ hint
  have hterm : ∀ j : Fin n,
      μ[fun ω ↦ (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) *
        (if P.ballBin t ω = j then (1 : ℝ) else 0) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) * (2 / (n : ℝ)) := by
    intro j
    have hsm : StronglyMeasurable[ℱ t]
        (fun ω ↦ if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) :=
      (Measurable.ite (measurableSet_eq_fun hm_rank measurable_const) measurable_const
        measurable_const).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (μ := μ) hsm
      (hint j (Finset.mem_univ j)) (integrable_ind_eq hm_ball measurable_const)
    filter_upwards [hpull, P.condExp_ballBin_le_two_div hn t j] with ω h1 h2
    have h1' : (μ[fun ω' ↦ (if rankPerm (P.load t ω') i = j then (1 : ℝ) else 0) *
          (if P.ballBin t ω' = j then (1 : ℝ) else 0) | ℱ t]) ω =
        (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) *
          (μ[fun ω' ↦ if P.ballBin t ω' = j then (1 : ℝ) else 0 | ℱ t]) ω := h1
    rw [h1']
    exact mul_le_mul_of_nonneg_left h2 (by split_ifs <;> norm_num)
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω h1 h2
  rw [h1]
  calc ∑ j : Fin n, (μ[fun ω' ↦ (if rankPerm (P.load t ω') i = j then (1 : ℝ) else 0) *
          (if P.ballBin t ω' = j then (1 : ℝ) else 0) | ℱ t]) ω
      ≤ ∑ j : Fin n, (if rankPerm (P.load t ω) i = j then (1 : ℝ) else 0) * (2 / (n : ℝ)) :=
        Finset.sum_le_sum (fun j _ ↦ h2 j)
    _ = 2 / (n : ℝ) := by
        rw [Finset.sum_eq_single (rankPerm (P.load t ω) i)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Every probability allocation vector `r` of a two-sample process satisfies `r t ω i ≤ 2 / n`
almost surely for every step `t` and rank `i`. -/
theorem probAllocVec_le_two_div [IsFiniteMeasure μ] (P : TwoSampleProcess μ ℱ n)
    (hn : 0 < n) {r : ℕ → Ω → Fin n → ℝ} (hr : HasProbAllocVec P.toAllocationProcess r) :
    ∀ t (i : Fin n), ∀ᵐ ω ∂μ, r t ω i ≤ 2 / (n : ℝ) := by
  have hr' := (hasProbAllocVec_def P.toAllocationProcess r).mp hr
  intro t i
  filter_upwards [hr'.2.2 t i, P.condExp_ballBin_rankPerm_le_two_div hn t i] with ω h1 h2
  rw [← h1]
  exact h2

end TwoSampleProcess

/-! ### Noiseless, adversarial, delayed, batched, and noisy comparison models -/

/-- Exact (noiseless) two-choice allocation: the ball is always placed in a sampled bin of minimum
current load. -/
def IsTwoChoice {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) : Prop :=
  ∀ t ω, P.load t ω (P.ballBin t ω) =
    min (P.load t ω (P.sample₁ t ω)) (P.load t ω (P.sample₂ t ω))

theorem isTwoChoice_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} (P : TwoSampleProcess μ ℱ n) :
    IsTwoChoice P ↔
      ∀ t ω, P.load t ω (P.ballBin t ω) =
        min (P.load t ω (P.sample₁ t ω)) (P.load t ω (P.sample₂ t ω)) := by rfl

/-- `g`-adversarial comparison model: whenever the two sampled loads differ by strictly more than
`g`, the process chooses the lighter bin; otherwise the choice between the two sampled bins is
arbitrary. -/
def IsAdvComp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (g : ℝ) : Prop :=
  ∀ t ω, g < |(P.load t ω (P.sample₁ t ω) : ℝ) - (P.load t ω (P.sample₂ t ω) : ℝ)| →
    P.load t ω (P.ballBin t ω) =
      min (P.load t ω (P.sample₁ t ω)) (P.load t ω (P.sample₂ t ω))

theorem isAdvComp_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} (P : TwoSampleProcess μ ℱ n) (g : ℝ) :
    IsAdvComp P g ↔
      ∀ t ω, g < |(P.load t ω (P.sample₁ t ω) : ℝ) - (P.load t ω (P.sample₂ t ω) : ℝ)| →
        P.load t ω (P.ballBin t ω) =
          min (P.load t ω (P.sample₁ t ω)) (P.load t ω (P.sample₂ t ω)) := by rfl

/-- `g`-adversarial load estimation model: at each step `t`, before sampling, there is an
`ℱ t`-measurable load estimate `est t` within additive error `g` of the true load vector at every
bin such that the process allocates to a sampled bin of minimum estimated load. -/
def IsAdvLoad {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (g : ℝ) : Prop :=
  ∃ est : ℕ → Ω → Fin n → ℝ,
    (∀ t, StronglyMeasurable[ℱ t] (est t)) ∧
    (∀ t ω k, |est t ω k - (P.load t ω k : ℝ)| ≤ g) ∧
    (∀ t ω, est t ω (P.ballBin t ω) =
      min (est t ω (P.sample₁ t ω)) (est t ω (P.sample₂ t ω)))

theorem isAdvLoad_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} (P : TwoSampleProcess μ ℱ n) (g : ℝ) :
    IsAdvLoad P g ↔
      ∃ est : ℕ → Ω → Fin n → ℝ,
        (∀ t, StronglyMeasurable[ℱ t] (est t)) ∧
        (∀ t ω k, |est t ω k - (P.load t ω k : ℝ)| ≤ g) ∧
        (∀ t ω, est t ω (P.ballBin t ω) =
          min (est t ω (P.sample₁ t ω)) (est t ω (P.sample₂ t ω))) := by rfl

/-- `g`-greedy-bounded model: whenever the two sampled loads differ by at most `g`, the process
adversarially chooses the heavier sampled bin; otherwise it chooses the lighter sampled bin. -/
def IsGreedyBounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (g : ℝ) : Prop :=
  ∀ t ω,
    if |(P.load t ω (P.sample₁ t ω) : ℝ) - (P.load t ω (P.sample₂ t ω) : ℝ)| ≤ g then
      P.load t ω (P.ballBin t ω) =
        max (P.load t ω (P.sample₁ t ω)) (P.load t ω (P.sample₂ t ω))
    else
      P.load t ω (P.ballBin t ω) =
        min (P.load t ω (P.sample₁ t ω)) (P.load t ω (P.sample₂ t ω))

theorem isGreedyBounded_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} (P : TwoSampleProcess μ ℱ n) (g : ℝ) :
    IsGreedyBounded P g ↔
      ∀ t ω,
        if |(P.load t ω (P.sample₁ t ω) : ℝ) - (P.load t ω (P.sample₂ t ω) : ℝ)| ≤ g then
          P.load t ω (P.ballBin t ω) =
            max (P.load t ω (P.sample₁ t ω)) (P.load t ω (P.sample₂ t ω))
        else
          P.load t ω (P.ballBin t ω) =
            min (P.load t ω (P.sample₁ t ω)) (P.load t ω (P.sample₂ t ω)) := by rfl

/-- `g`-myopic comparison model: whenever the two sampled loads differ by strictly more than `g`,
the lighter bin is chosen; whenever two distinct sampled bins differ in load by at most `g`, each
is chosen with conditional probability `1 / 2` given `ℱ t` and the sampled pair. -/
def IsMyopicComp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (g : ℝ) : Prop :=
  IsAdvComp P g ∧
  (∀ t (i₁ i₂ : Fin n), i₁ ≠ i₂ →
    μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
        |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₁
      then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
    fun ω ↦ if |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g
      then 1 / (2 * (n : ℝ) ^ 2) else 0) ∧
  (∀ t (i₁ i₂ : Fin n), i₁ ≠ i₂ →
    μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
        |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₂
      then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
    fun ω ↦ if |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g
      then 1 / (2 * (n : ℝ) ^ 2) else 0)

theorem isMyopicComp_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} (P : TwoSampleProcess μ ℱ n) (g : ℝ) :
    IsMyopicComp P g ↔
      IsAdvComp P g ∧
      (∀ t (i₁ i₂ : Fin n), i₁ ≠ i₂ →
        μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₁
          then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun ω ↦ if |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g
          then 1 / (2 * (n : ℝ) ^ 2) else 0) ∧
      (∀ t (i₁ i₂ : Fin n), i₁ ≠ i₂ →
        μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₂
          then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun ω ↦ if |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g
          then 1 / (2 * (n : ℝ) ^ 2) else 0) := by rfl

/-- `τ`-delayed information model (`τ ≥ 1`): at each step `t`, the process compares stale load
values `e₁, e₂` of the two sampled bins lying between their loads at time `t + 1 - τ` and time
`t`, allocating to a sampled bin with the smaller stale value. -/
def IsDelay {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (τ : ℕ) : Prop :=
  1 ≤ τ ∧ ∀ t ω, ∃ e₁ e₂ : ℕ,
    P.load (t + 1 - τ) ω (P.sample₁ t ω) ≤ e₁ ∧ e₁ ≤ P.load t ω (P.sample₁ t ω) ∧
    P.load (t + 1 - τ) ω (P.sample₂ t ω) ≤ e₂ ∧ e₂ ≤ P.load t ω (P.sample₂ t ω) ∧
    ((P.ballBin t ω = P.sample₁ t ω ∧ e₁ ≤ e₂) ∨
     (P.ballBin t ω = P.sample₂ t ω ∧ e₂ ≤ e₁))

theorem isDelay_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} (P : TwoSampleProcess μ ℱ n) (τ : ℕ) :
    IsDelay P τ ↔
      1 ≤ τ ∧ ∀ t ω, ∃ e₁ e₂ : ℕ,
        P.load (t + 1 - τ) ω (P.sample₁ t ω) ≤ e₁ ∧ e₁ ≤ P.load t ω (P.sample₁ t ω) ∧
        P.load (t + 1 - τ) ω (P.sample₂ t ω) ≤ e₂ ∧ e₂ ≤ P.load t ω (P.sample₂ t ω) ∧
        ((P.ballBin t ω = P.sample₁ t ω ∧ e₁ ≤ e₂) ∨
         (P.ballBin t ω = P.sample₂ t ω ∧ e₂ ≤ e₁)) := by rfl

/-- `b`-batched allocation model (`b ≥ 1`): load information is refreshed only at multiples of `b`,
at every step `t` the ball is placed in a sampled bin minimizing the load at time `(t / b) * b`,
and ties between distinct sampled bins with equal stale loads are broken uniformly at random
given `ℱ t`. -/
def IsBatched {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (b : ℕ) : Prop :=
  1 ≤ b ∧
  (∀ t ω,
    P.load ((t / b) * b) ω (P.ballBin t ω) =
      min (P.load ((t / b) * b) ω (P.sample₁ t ω))
        (P.load ((t / b) * b) ω (P.sample₂ t ω))) ∧
  (∀ t (i₁ i₂ : Fin n), i₁ ≠ i₂ →
    μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
        P.load ((t / b) * b) ω i₁ = P.load ((t / b) * b) ω i₂ ∧ P.ballBin t ω = i₁
      then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
    fun ω ↦ if P.load ((t / b) * b) ω i₁ = P.load ((t / b) * b) ω i₂
      then 1 / (2 * (n : ℝ) ^ 2) else 0) ∧
  (∀ t (i₁ i₂ : Fin n), i₁ ≠ i₂ →
    μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
        P.load ((t / b) * b) ω i₁ = P.load ((t / b) * b) ω i₂ ∧ P.ballBin t ω = i₂
      then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
    fun ω ↦ if P.load ((t / b) * b) ω i₁ = P.load ((t / b) * b) ω i₂
      then 1 / (2 * (n : ℝ) ^ 2) else 0)

theorem isBatched_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} (P : TwoSampleProcess μ ℱ n) (b : ℕ) :
    IsBatched P b ↔
      1 ≤ b ∧
      (∀ t ω,
        P.load ((t / b) * b) ω (P.ballBin t ω) =
          min (P.load ((t / b) * b) ω (P.sample₁ t ω))
            (P.load ((t / b) * b) ω (P.sample₂ t ω))) ∧
      (∀ t (i₁ i₂ : Fin n), i₁ ≠ i₂ →
        μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load ((t / b) * b) ω i₁ = P.load ((t / b) * b) ω i₂ ∧ P.ballBin t ω = i₁
          then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun ω ↦ if P.load ((t / b) * b) ω i₁ = P.load ((t / b) * b) ω i₂
          then 1 / (2 * (n : ℝ) ^ 2) else 0) ∧
      (∀ t (i₁ i₂ : Fin n), i₁ ≠ i₂ →
        μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load ((t / b) * b) ω i₁ = P.load ((t / b) * b) ω i₂ ∧ P.ballBin t ω = i₂
          then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun ω ↦ if P.load ((t / b) * b) ω i₁ = P.load ((t / b) * b) ω i₂
          then 1 / (2 * (n : ℝ) ^ 2) else 0) := by rfl

/-- General probabilistic noisy comparison model with monotone accuracy function `ρ : ℕ → [0, 1]`:
when two sampled bins have strictly different loads separated by `δ`, the lighter bin is chosen
with conditional probability `ρ δ` given `ℱ t` and the sampled pair. -/
def IsNoisyComp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (ρ : ℕ → ℝ) : Prop :=
  Monotone ρ ∧ (∀ δ, ρ δ ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ t (i₁ i₂ : Fin n),
    μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
        P.load t ω i₁ < P.load t ω i₂ ∧ P.ballBin t ω = i₁
      then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
    fun ω ↦ if P.load t ω i₁ < P.load t ω i₂
      then ρ (P.load t ω i₂ - P.load t ω i₁) / ((n : ℝ) ^ 2) else 0) ∧
  (∀ t (i₁ i₂ : Fin n),
    μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
        P.load t ω i₂ < P.load t ω i₁ ∧ P.ballBin t ω = i₂
      then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
    fun ω ↦ if P.load t ω i₂ < P.load t ω i₁
      then ρ (P.load t ω i₁ - P.load t ω i₂) / ((n : ℝ) ^ 2) else 0)

theorem isNoisyComp_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (ρ : ℕ → ℝ) :
    IsNoisyComp P ρ ↔
      Monotone ρ ∧ (∀ δ, ρ δ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t (i₁ i₂ : Fin n),
        μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load t ω i₁ < P.load t ω i₂ ∧ P.ballBin t ω = i₁
          then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun ω ↦ if P.load t ω i₁ < P.load t ω i₂
          then ρ (P.load t ω i₂ - P.load t ω i₁) / ((n : ℝ) ^ 2) else 0) ∧
      (∀ t (i₁ i₂ : Fin n),
        μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load t ω i₂ < P.load t ω i₁ ∧ P.ballBin t ω = i₂
          then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun ω ↦ if P.load t ω i₂ < P.load t ω i₁
          then ρ (P.load t ω i₁ - P.load t ω i₂) / ((n : ℝ) ^ 2) else 0) := by rfl

/-- Gaussian comparison accuracy profile `1 - (1 / 2) * exp(-(δ / σ)^2)` at load separation `δ`
and noise scale `σ`. -/
def gaussianNoiseProb (σ : ℝ) (δ : ℕ) : ℝ :=
  1 - (1 / 2) * Real.exp (-((δ : ℝ) / σ) ^ 2)

theorem gaussianNoiseProb_def (σ : ℝ) :
    gaussianNoiseProb σ = fun δ : ℕ ↦ 1 - (1 / 2) * Real.exp (-((δ : ℝ) / σ) ^ 2) := by rfl

@[simp]
theorem gaussianNoiseProb_apply (σ : ℝ) (δ : ℕ) :
    gaussianNoiseProb σ δ = 1 - (1 / 2) * Real.exp (-((δ : ℝ) / σ) ^ 2) := by rfl

/-- Gaussian noisy-load model with noise scale `σ > 0`: a noisy comparison process with accuracy
profile `gaussianNoiseProb σ`. -/
def IsGaussianNoisyLoad {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (σ : ℝ) : Prop :=
  0 < σ ∧ IsNoisyComp P (gaussianNoiseProb σ)

theorem isGaussianNoisyLoad_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ} (P : TwoSampleProcess μ ℱ n) (σ : ℝ) :
    IsGaussianNoisyLoad P σ ↔ 0 < σ ∧ IsNoisyComp P (gaussianNoiseProb σ) := by rfl

/-! ### Simulation hierarchy and Gaussian noise properties -/

section Hierarchy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
variable {P : TwoSampleProcess μ ℱ n}

/-- Increasing the adversarial comparison threshold `g` weakens the `IsAdvComp` condition. -/
theorem isAdvComp_mono {g₁ g₂ : ℝ} (hg : g₁ ≤ g₂) (hP : IsAdvComp P g₁) :
    IsAdvComp P g₂ :=
  fun t ω hlt ↦ hP t ω (lt_of_le_of_lt hg hlt)

/-- Zero-threshold adversarial comparison coincides with noiseless two-choice allocation. -/
theorem isAdvComp_zero_iff_isTwoChoice : IsAdvComp P 0 ↔ IsTwoChoice P := by
  constructor
  · intro hP t ω
    by_cases heq : P.load t ω (P.sample₁ t ω) = P.load t ω (P.sample₂ t ω)
    · rcases P.ballBin_mem_samples t ω with h | h <;> rw [h, heq, min_self]
    · refine hP t ω (abs_pos.mpr (fun hsub ↦ heq (Nat.cast_injective (sub_eq_zero.mp hsub))))
  · intro hP t ω _
    exact hP t ω

/-- Every noiseless two-choice process satisfies `IsAdvComp P g` for all `g ≥ 0`. -/
theorem IsTwoChoice.isAdvComp {g : ℝ} (hg : 0 ≤ g) (hP : IsTwoChoice P) :
    IsAdvComp P g :=
  isAdvComp_mono hg (isAdvComp_zero_iff_isTwoChoice.mpr hP)

/-- Any `g`-adversarial load estimation process is a `(2 * g)`-adversarial comparison process. -/
theorem IsAdvLoad.isAdvComp_two_mul {g : ℝ} (hP : IsAdvLoad P g) :
    IsAdvComp P (2 * g) := by
  rcases hP with ⟨est, _, herr, hmin⟩
  intro t ω hdiff
  set s₁ := P.sample₁ t ω
  set s₂ := P.sample₂ t ω
  set x₁ := P.load t ω s₁
  set x₂ := P.load t ω s₂
  have h1 := abs_le.mp (herr t ω s₁)
  have h2 := abs_le.mp (herr t ω s₂)
  rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
  · have hltR : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hlt
    have habs : |(x₁ : ℝ) - (x₂ : ℝ)| = (x₂ : ℝ) - (x₁ : ℝ) := by
      rw [abs_of_neg (by linarith)]; ring
    have hest : est t ω s₁ < est t ω s₂ := by linarith
    have hmin_eq : min (est t ω s₁) (est t ω s₂) = est t ω s₁ := min_eq_left (le_of_lt hest)
    have hball : P.ballBin t ω = s₁ := by
      rcases P.ballBin_mem_samples t ω with hb | hb
      · exact hb
      · exfalso; have h' := hmin t ω; rw [hb, hmin_eq] at h'; linarith
    rw [hball, min_eq_left (le_of_lt hlt)]
  · exfalso
    have h0 : |(x₁ : ℝ) - (x₂ : ℝ)| = 0 := by rw [heq]; simp
    have hg0 : 0 ≤ g := le_trans (abs_nonneg _) (herr t ω s₁)
    linarith
  · have hgtR : (x₂ : ℝ) < (x₁ : ℝ) := by exact_mod_cast hgt
    have habs : |(x₁ : ℝ) - (x₂ : ℝ)| = (x₁ : ℝ) - (x₂ : ℝ) := abs_of_pos (by linarith)
    have hest : est t ω s₂ < est t ω s₁ := by linarith
    have hmin_eq : min (est t ω s₁) (est t ω s₂) = est t ω s₂ := min_eq_right (le_of_lt hest)
    have hball : P.ballBin t ω = s₂ := by
      rcases P.ballBin_mem_samples t ω with hb | hb
      · exfalso; have h' := hmin t ω; rw [hb, hmin_eq] at h'; linarith
      · exact hb
    rw [hball, min_eq_right (le_of_lt hgt)]

/-- Every `g`-greedy-bounded process is a `g`-adversarial comparison process. -/
theorem IsGreedyBounded.isAdvComp {g : ℝ} (hP : IsGreedyBounded P g) :
    IsAdvComp P g := by
  intro t ω hdiff
  have h := hP t ω
  rwa [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hdiff))] at h

/-- Every `g`-myopic comparison process is a `g`-adversarial comparison process. -/
theorem IsMyopicComp.isAdvComp {g : ℝ} (hP : IsMyopicComp P g) :
    IsAdvComp P g :=
  hP.1

/-- Every `b`-batched allocation process is a `b`-delayed allocation process. -/
theorem IsBatched.isDelay {b : ℕ} (hP : IsBatched P b) :
    IsDelay P b := by
  rcases hP with ⟨hb, hbatch, _, _⟩
  refine ⟨hb, fun t ω ↦ ?_⟩
  set t₀ : ℕ := (t / b) * b
  have hmod : t % b < b := Nat.mod_lt t hb
  have hdiv : t₀ + t % b = t := by dsimp only [t₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod t b
  have ht₀_le : t₀ ≤ t := by omega
  have hsub_le : t + 1 - b ≤ t₀ := by omega
  refine ⟨P.load t₀ ω (P.sample₁ t ω), P.load t₀ ω (P.sample₂ t ω), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [AllocationProcess.load_def] using loadVec_mono P.ballBin ω (P.sample₁ t ω) hsub_le
  · simpa only [AllocationProcess.load_def] using loadVec_mono P.ballBin ω (P.sample₁ t ω) ht₀_le
  · simpa only [AllocationProcess.load_def] using loadVec_mono P.ballBin ω (P.sample₂ t ω) hsub_le
  · simpa only [AllocationProcess.load_def] using loadVec_mono P.ballBin ω (P.sample₂ t ω) ht₀_le
  · have hmin := hbatch t ω
    rcases P.ballBin_mem_samples t ω with h | h
    · left; exact ⟨h, by rw [h] at hmin; exact hmin ▸ min_le_right _ _⟩
    · right; exact ⟨h, by rw [h] at hmin; exact hmin ▸ min_le_left _ _⟩

/-- Delay `τ = 1` coincides with noiseless two-choice allocation. -/
theorem isDelay_one_iff_isTwoChoice : IsDelay P 1 ↔ IsTwoChoice P := by
  constructor
  · rintro ⟨_, hdel⟩ t ω
    rcases hdel t ω with ⟨e₁, e₂, h1l, h1u, h2l, h2u, hch⟩
    simp only [Nat.add_sub_cancel] at h1l h2l
    have he₁ : e₁ = P.load t ω (P.sample₁ t ω) := le_antisymm h1u h1l
    have he₂ : e₂ = P.load t ω (P.sample₂ t ω) := le_antisymm h2u h2l
    subst he₁; subst he₂
    rcases hch with ⟨hb, hle⟩ | ⟨hb, hle⟩
    · rw [hb, min_eq_left hle]
    · rw [hb, min_eq_right hle]
  · intro hP
    refine ⟨le_rfl, fun t ω ↦
      ⟨P.load t ω (P.sample₁ t ω), P.load t ω (P.sample₂ t ω),
        by simp, le_rfl, by simp, le_rfl, ?_⟩⟩
    have hmin := hP t ω
    rcases P.ballBin_mem_samples t ω with hb | hb
    · left; exact ⟨hb, by rw [hb] at hmin; exact hmin ▸ min_le_right _ _⟩
    · right; exact ⟨hb, by rw [hb] at hmin; exact hmin ▸ min_le_left _ _⟩

/-- Every `1`-batched allocation process is a noiseless two-choice process. -/
theorem IsBatched.isTwoChoice_of_one (hP : IsBatched P 1) : IsTwoChoice P := by
  rcases hP with ⟨_, hbatch, _, _⟩
  intro t ω
  simpa [Nat.div_one, mul_one] using hbatch t ω

/-- Every `τ`-delayed process is a `(τ - 1)`-adversarial comparison process. -/
theorem IsDelay.isAdvComp_pred {τ : ℕ} (hP : IsDelay P τ) :
    IsAdvComp P ((τ - 1 : ℕ) : ℝ) := by
  rcases hP with ⟨hτ, hdel⟩
  intro t ω hdiff
  rcases hdel t ω with ⟨e₁, e₂, h1l, h1u, h2l, h2u, hch⟩
  set s₁ := P.sample₁ t ω
  set s₂ := P.sample₂ t ω
  set x₁ := P.load t ω s₁
  set x₂ := P.load t ω s₂
  have hsub_le : t + 1 - τ ≤ t := by omega
  have hgap : t - (t + 1 - τ) ≤ τ - 1 := by omega
  have hx1_sub : x₁ - P.load (t + 1 - τ) ω s₁ ≤ τ - 1 := by
    dsimp only [x₁]
    simpa only [AllocationProcess.load_def] using
      (loadVec_sub_le P.ballBin hsub_le ω s₁).trans hgap
  have hx2_sub : x₂ - P.load (t + 1 - τ) ω s₂ ≤ τ - 1 := by
    dsimp only [x₂]
    simpa only [AllocationProcess.load_def] using
      (loadVec_sub_le P.ballBin hsub_le ω s₂).trans hgap
  have hx1_le : x₁ ≤ e₁ + (τ - 1) := by omega
  have hx2_le : x₂ ≤ e₂ + (τ - 1) := by omega
  rcases le_total x₁ x₂ with hle | hle
  · have habs : |(x₁ : ℝ) - (x₂ : ℝ)| = (x₂ : ℝ) - (x₁ : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]; ring
    have hlt_real : (x₁ : ℝ) + ((τ - 1 : ℕ) : ℝ) < (x₂ : ℝ) := by linarith
    have hlt_nat : x₁ + (τ - 1) < x₂ := by exact_mod_cast hlt_real
    have he_lt : e₁ < e₂ := by omega
    rcases hch with ⟨hb, _⟩ | ⟨_, h21⟩
    · rw [hb, min_eq_left hle]
    · omega
  · have habs : |(x₁ : ℝ) - (x₂ : ℝ)| = (x₁ : ℝ) - (x₂ : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))
    have hlt_real : (x₂ : ℝ) + ((τ - 1 : ℕ) : ℝ) < (x₁ : ℝ) := by linarith
    have hlt_nat : x₂ + (τ - 1) < x₁ := by exact_mod_cast hlt_real
    have he_lt : e₂ < e₁ := by omega
    rcases hch with ⟨_, h12⟩ | ⟨hb, _⟩
    · omega
    · rw [hb, min_eq_right hle]

/-- Every `b`-batched process is a `(b - 1)`-adversarial comparison process. -/
theorem IsBatched.isAdvComp_pred {b : ℕ} (hP : IsBatched P b) :
    IsAdvComp P ((b - 1 : ℕ) : ℝ) :=
  hP.isDelay.isAdvComp_pred

/-- Every Gaussian noisy-load process is a noisy comparison process with profile
`gaussianNoiseProb σ`. -/
theorem IsGaussianNoisyLoad.isNoisyComp {σ : ℝ} (hP : IsGaussianNoisyLoad P σ) :
    IsNoisyComp P (gaussianNoiseProb σ) :=
  hP.2

end Hierarchy

/-- The Gaussian comparison accuracy probability always lies in `[0, 1]`. -/
theorem gaussianNoiseProb_mem_Icc (σ : ℝ) (δ : ℕ) :
    gaussianNoiseProb σ δ ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [gaussianNoiseProb_apply, Set.mem_Icc]
  have hexp_pos : 0 < Real.exp (-((δ : ℝ) / σ) ^ 2) := Real.exp_pos _
  have hexp_le : Real.exp (-((δ : ℝ) / σ) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  constructor <;> linarith

/-- The Gaussian comparison accuracy profile is monotonically non-decreasing in load separation. -/
theorem gaussianNoiseProb_monotone (σ : ℝ) : Monotone (gaussianNoiseProb σ) := by
  intro δ₁ δ₂ hδ
  simp only [gaussianNoiseProb_apply]
  have hcast : (δ₁ : ℝ) ≤ (δ₂ : ℝ) := Nat.cast_le.mpr hδ
  have hsq : ((δ₁ : ℝ) / σ) ^ 2 ≤ ((δ₂ : ℝ) / σ) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2) (sq_nonneg σ)
  have hexp : Real.exp (-((δ₂ : ℝ) / σ) ^ 2) ≤ Real.exp (-((δ₁ : ℝ) / σ) ^ 2) :=
    Real.exp_le_exp.mpr (neg_le_neg hsq)
  linarith

/-- For any positive noise scale `σ > 0`, the Gaussian comparison accuracy converges to `1` as the
load separation tends to infinity. -/
theorem tendsto_gaussianNoiseProb_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (gaussianNoiseProb σ) atTop (nhds 1) := by
  have h1 : Tendsto (fun δ : ℕ ↦ (δ : ℝ) / σ) atTop atTop :=
    Tendsto.atTop_div_const hσ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun δ : ℕ ↦ ((δ : ℝ) / σ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  have h3 : Tendsto (fun δ : ℕ ↦ Real.exp (-((δ : ℝ) / σ) ^ 2)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)
  have h4 : Tendsto (fun δ : ℕ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-((δ : ℝ) / σ) ^ 2))
      atTop (nhds (1 - (1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul h3)
  simpa [gaussianNoiseProb_def] using h4

/-! ### Non-vacuity witness -/

end

private abbrev StepSample := (Fin 2 × Fin 2) × Bool

private def stepUniform : Measure StepSample :=
  (1 / 8 : ENNReal) • Measure.count

private theorem stepUniform_univ : stepUniform Set.univ = 1 := by
  simp only [stepUniform, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  norm_num [ENNReal.inv_mul_cancel]

private theorem stepUniform_isProb : IsProbabilityMeasure stepUniform :=
  ⟨stepUniform_univ⟩

private def chooseStepBin (x : Fin 2 → ℕ) (s : StepSample) : Fin 2 :=
  if x s.1.1 < x s.1.2 then s.1.1
  else if x s.1.2 < x s.1.1 then s.1.2
  else if s.2 then s.1.1 else s.1.2

private theorem chooseStepBin_mem (x : Fin 2 → ℕ) (s : StepSample) :
    chooseStepBin x s = s.1.1 ∨ chooseStepBin x s = s.1.2 := by
  dsimp only [chooseStepBin]; split_ifs <;> simp

private theorem chooseStepBin_load_eq_min (x : Fin 2 → ℕ) (s : StepSample) :
    x (chooseStepBin x s) = min (x s.1.1) (x s.1.2) := by
  dsimp only [chooseStepBin]
  split_ifs with h1 h2 h3
  · exact (min_eq_left (le_of_lt h1)).symm
  · exact (min_eq_right (le_of_lt h2)).symm
  · have heq : x s.1.1 = x s.1.2 := by omega
    rw [heq, min_self]
  · have heq : x s.1.1 = x s.1.2 := by omega
    rw [heq, min_self]

private def twoChoiceState (ω : ℕ → StepSample) : ℕ → (Fin 2 → ℕ) × Fin 2
  | 0 =>
    let x : Fin 2 → ℕ := 0
    (x, chooseStepBin x (ω 1))
  | t + 1 =>
    let prev := twoChoiceState ω t
    let x := Function.update prev.1 prev.2 (prev.1 prev.2 + 1)
    (x, chooseStepBin x (ω (t + 2)))

private theorem twoChoiceState_snd_eq (ω : ℕ → StepSample) (t : ℕ) :
    (twoChoiceState ω t).2 = chooseStepBin (twoChoiceState ω t).1 (ω (t + 1)) := by
  cases t <;> rfl

private theorem twoChoiceState_fst_eq_loadVec (ω : ℕ → StepSample) (t : ℕ) :
    (twoChoiceState ω t).1 = loadVec (fun s ω' ↦ (twoChoiceState ω' s).2) t ω := by
  induction t with
  | zero => ext i; simp [twoChoiceState]
  | succ t ih => rw [loadVec_succ_eq_update, ← ih]; rfl

private theorem eval_measurable_piLE (k : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ StepSample) k]
      (fun ω : ℕ → StepSample ↦ ω k) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply ⟨k, by simp⟩).comp
    (comap_measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ StepSample) k))

private theorem twoChoiceState_measurable (t : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ StepSample) t]
      (fun ω ↦ (twoChoiceState ω t).1) ∧
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ StepSample) (t + 1)]
      (fun ω ↦ (twoChoiceState ω t).2) := by
  induction t with
  | zero =>
    refine ⟨measurable_const, ?_⟩
    exact (measurable_of_countable (fun p : StepSample ↦ chooseStepBin 0 p)).comp
      (eval_measurable_piLE 1)
  | succ t ih =>
    have hfst : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ StepSample) (t + 1)]
        (fun ω ↦ (twoChoiceState ω (t + 1)).1) := by
      have hm_prev1 := ih.1.mono
        ((Filtration.piLE (X := fun _ : ℕ ↦ StepSample)).mono (Nat.le_succ t)) le_rfl
      exact (measurable_of_countable (fun p : (Fin 2 → ℕ) × Fin 2 ↦
        Function.update p.1 p.2 (p.1 p.2 + 1))).comp (hm_prev1.prodMk ih.2)
    refine ⟨hfst, ?_⟩
    have hm_x := hfst.mono
      ((Filtration.piLE (X := fun _ : ℕ ↦ StepSample)).mono (Nat.le_succ (t + 1))) le_rfl
    exact (measurable_of_countable (fun p : (Fin 2 → ℕ) × StepSample ↦
      chooseStepBin p.1 p.2)).comp (hm_x.prodMk (eval_measurable_piLE (t + 2)))

private theorem piLE_eq_iSup_comap (t : ℕ) :
    (Filtration.piLE (X := fun _ : ℕ ↦ StepSample) t) =
      ⨆ k ∈ Set.Iic t, MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ ω k) inferInstance := by
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_
    have hj : (j : ℕ) ∈ Set.Iic t := Set.mem_Iic.mpr (Finset.mem_Iic.mp j.2)
    exact le_iSup_of_le (j : ℕ) (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun k ↦ iSup_le fun hk ↦ ?_
    exact le_iSup_of_le (⟨k, Finset.mem_Iic.mpr (Set.mem_Iic.mp hk)⟩ : Finset.Iic t) le_rfl

public section

/-- Non-vacuity witness: there exists a filtered probability space `(Ω, mΩ, μ, ℱ)` and a
two-sample allocation process `P` on `2` bins satisfying `IsTwoChoice`, `IsAdvComp P g` for
every `g ≥ 0`, `IsDelay P 1`, and `IsBatched P 1` (with uniform random tie-breaking), such that
the two sampled bins at step `0` are distinct on a set of positive measure. -/
theorem exists_nontrivial_twoChoiceProcess :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (P : TwoSampleProcess μ ℱ 2),
      IsTwoChoice P ∧ (∀ g : ℝ, 0 ≤ g → IsAdvComp P g) ∧
      IsDelay P 1 ∧ IsBatched P 1 ∧
      0 < μ {ω | P.sample₁ 0 ω ≠ P.sample₂ 0 ω} := by
  have _ : IsProbabilityMeasure stepUniform := stepUniform_isProb
  let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ : ℕ ↦ stepUniform)
  let ℱ : Filtration ℕ MeasurableSpace.pi := Filtration.piLE (X := fun _ : ℕ ↦ StepSample)
  have hce_step : ∀ t (g : StepSample → ℝ),
      μ[fun ω ↦ g (ω (t + 1)) | ℱ t] =ᵐ[μ] fun _ ↦ ∫ p, g p ∂stepUniform := by
    intro t g
    have hm₁_le : MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ ω (t + 1)) inferInstance ≤
        MeasurableSpace.pi := (measurable_pi_apply (t + 1)).comap_le
    have hsm : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : ℕ → StepSample ↦ ω (t + 1)) inferInstance]
        (fun ω : ℕ → StepSample ↦ g (ω (t + 1))) :=
      ((measurable_of_countable g).comp (comap_measurable _)).stronglyMeasurable
    have hind : ProbabilityTheory.Indep
        (MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ ω (t + 1)) inferInstance) (ℱ t) μ := by
      have hiind : ProbabilityTheory.iIndep
          (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ ω k) inferInstance) μ :=
        ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepUniform)
          (X := fun _ : ℕ ↦ (id : StepSample → StepSample)) (fun _ ↦ measurable_id)
      have hdisj : Disjoint ({t + 1} : Set ℕ) (Set.Iic t) := by
        rw [Set.disjoint_singleton_left, Set.mem_Iic]; omega
      have hind_sup := ProbabilityTheory.indep_iSup_of_disjoint
        (fun k ↦ (measurable_pi_apply k).comap_le) hiind hdisj
      rw [_root_.iSup_singleton, ← piLE_eq_iSup_comap t] at hind_sup
      exact hind_sup
    have hce := condExp_indep_eq hm₁_le (ℱ.le t) hsm hind
    have hmap : μ.map (fun ω : ℕ → StepSample ↦ ω (t + 1)) = stepUniform :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ stepUniform) (t + 1)
    have hchg : ∫ ω, g (ω (t + 1)) ∂μ = ∫ p, g p ∂stepUniform := by
      rw [← hmap, integral_map (measurable_pi_apply (t + 1)).aemeasurable
        (measurable_of_countable g).aestronglyMeasurable]
    filter_upwards [hce] with ω hω
    simpa only [hchg] using hω
  have hcond : ∀ t (i j : Fin 2),
      μ[fun ω ↦ if (ω (t + 1)).1.1 = i ∧ (ω (t + 1)).1.2 = j then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun _ ↦ 1 / ((2 : ℝ) ^ 2) := by
    intro t i j
    let g : StepSample → ℝ := fun p ↦ if p.1.1 = i ∧ p.1.2 = j then (1 : ℝ) else 0
    have hint : ∫ p, g p ∂stepUniform = 1 / ((2 : ℝ) ^ 2) := by
      have hpair : g = Set.indicator ({((i, j), false), ((i, j), true)} : Set StepSample)
          (fun _ ↦ (1 : ℝ)) := by
        ext ⟨⟨a, b⟩, c⟩
        cases c <;> simp [g, Set.indicator_apply]
      rw [hpair, integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul, mul_one]
      have hne : (((i, j), false) : StepSample) ≠ ((i, j), true) := by simp
      have hmeas : stepUniform ({((i, j), false), ((i, j), true)} : Set StepSample) =
          (2 / 8 : ENNReal) := by
        rw [show ({((i, j), false), ((i, j), true)} : Set StepSample) =
            {((i, j), false)} ∪ {((i, j), true)} by ext x; simp [or_comm]]
        rw [measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton _)]
        simp only [stepUniform, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
        rw [← two_mul, mul_div_assoc', mul_one]
      rw [Measure.real, hmeas]
      norm_num
    filter_upwards [hce_step t g] with ω hω
    simpa only [g, hint] using hω
  let P : TwoSampleProcess μ ℱ 2 :=
    { ballBin := fun t ω ↦ (twoChoiceState ω t).2
      measurable_ballBin := fun t ↦ (twoChoiceState_measurable t).2
      sample₁ := fun t ω ↦ (ω (t + 1)).1.1
      sample₂ := fun t ω ↦ (ω (t + 1)).1.2
      measurable_sample₁ := fun t ↦
        measurable_fst.comp (measurable_fst.comp (eval_measurable_piLE (t + 1)))
      measurable_sample₂ := fun t ↦
        measurable_snd.comp (measurable_fst.comp (eval_measurable_piLE (t + 1)))
      condExp_samples := hcond
      ballBin_mem_samples := fun t ω ↦ by
        rw [twoChoiceState_snd_eq]
        exact chooseStepBin_mem _ _ }
  have hload_eq : ∀ t ω, P.load t ω = (twoChoiceState ω t).1 := fun t ω ↦ by
    rw [AllocationProcess.load_def, twoChoiceState_fst_eq_loadVec]
  have hTC : IsTwoChoice P := by
    intro t ω
    rw [hload_eq]
    change (twoChoiceState ω t).1 (twoChoiceState ω t).2 = _
    rw [twoChoiceState_snd_eq]
    exact chooseStepBin_load_eq_min _ _
  have htie : ∀ (c : Bool) t (i₁ i₂ : Fin 2), i₁ ≠ i₂ →
      μ[fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
          P.load ((t / 1) * 1) ω i₁ = P.load ((t / 1) * 1) ω i₂ ∧
          P.ballBin t ω = (if c then i₁ else i₂)
        then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
      fun ω ↦ if P.load ((t / 1) * 1) ω i₁ = P.load ((t / 1) * 1) ω i₂
        then 1 / (2 * (2 : ℝ) ^ 2) else 0 := by
    intro c t i₁ i₂ hne
    simp only [Nat.div_one, mul_one]
    let f : (ℕ → StepSample) → ℝ :=
      fun ω ↦ if P.load t ω i₁ = P.load t ω i₂ then (1 : ℝ) else 0
    let g : StepSample → ℝ :=
      fun p ↦ if p.1.1 = i₁ ∧ p.1.2 = i₂ ∧ p.2 = c then (1 : ℝ) else 0
    have hfn : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
        P.load t ω i₁ = P.load t ω i₂ ∧ P.ballBin t ω = (if c then i₁ else i₂)
        then (1 : ℝ) else 0) = f * fun ω ↦ g (ω (t + 1)) := by
      ext ω
      have hball : P.ballBin t ω = chooseStepBin (P.load t ω) (ω (t + 1)) := by
        change (twoChoiceState ω t).2 = _
        rw [twoChoiceState_snd_eq, ← hload_eq t ω]
      have hs1_def : P.sample₁ t ω = (ω (t + 1)).1.1 := rfl
      have hs2_def : P.sample₂ t ω = (ω (t + 1)).1.2 := rfl
      simp only [Pi.mul_apply, f, g, hs1_def, hs2_def, hball]
      by_cases heq : P.load t ω i₁ = P.load t ω i₂
      · by_cases hs1 : (ω (t + 1)).1.1 = i₁
        · by_cases hs2 : (ω (t + 1)).1.2 = i₂
          · have hch : chooseStepBin (P.load t ω) (ω (t + 1)) =
                if (ω (t + 1)).2 then i₁ else i₂ := by
              dsimp only [chooseStepBin]
              rw [hs1, hs2, heq]
              simp
            simp only [hch, hs1, hs2, heq, true_and, ↓reduceIte, one_mul]
            cases (ω (t + 1)).2 <;> cases c <;> simp [hne, hne.symm]
          · simp [heq, hs1, hs2]
        · simp [heq, hs1]
      · simp [heq]
    rw [hfn]
    have hf_sm : StronglyMeasurable[ℱ t] f := by
      have hm1 : Measurable[ℱ t] (fun ω ↦ P.load t ω i₁) :=
        (measurable_pi_apply i₁).comp (P.measurable_load t)
      have hm2 : Measurable[ℱ t] (fun ω ↦ P.load t ω i₂) :=
        (measurable_pi_apply i₂).comp (P.measurable_load t)
      exact (StronglyMeasurable.ite (measurableSet_eq_fun hm1 hm2)
        stronglyMeasurable_const stronglyMeasurable_const)
    have hg_meas : Measurable (fun ω : ℕ → StepSample ↦ g (ω (t + 1))) :=
      (measurable_of_countable g).comp (measurable_pi_apply (t + 1))
    have hg_int : Integrable (fun ω : ℕ → StepSample ↦ g (ω (t + 1))) μ :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by dsimp only [g]; split_ifs <;> norm_num)
    have hfg_int : Integrable (f * fun ω ↦ g (ω (t + 1))) μ :=
      Integrable.of_bound
        ((hf_sm.mono (ℱ.le t)).mul hg_meas.stronglyMeasurable).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply, f, g]; split_ifs <;> norm_num)
    have hpull := condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int
    have hint : ∫ p, g p ∂stepUniform = 1 / (2 * (2 : ℝ) ^ 2) := by
      have hsing : g = Set.indicator ({((i₁, i₂), c)} : Set StepSample) (fun _ ↦ (1 : ℝ)) := by
        ext ⟨⟨a, b⟩, d⟩
        simp only [g, Set.indicator_apply, Set.mem_singleton_iff, Prod.mk.injEq, and_assoc]
      rw [hsing, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one]
      have hmeas : stepUniform ({((i₁, i₂), c)} : Set StepSample) = (1 / 8 : ENNReal) := by
        simp [stepUniform]
      rw [Measure.real, hmeas]
      norm_num
    filter_upwards [hpull, hce_step t g] with ω hω1 hω2
    rw [hω1, Pi.mul_apply, hω2, hint]
    dsimp only [f]
    split_ifs <;> ring
  have hBat : IsBatched P 1 := by
    refine ⟨le_rfl, fun t ω ↦ by simpa [Nat.div_one, mul_one] using hTC t ω, ?_, ?_⟩
    · intro t i₁ i₂ hne; simpa using htie true t i₁ i₂ hne
    · intro t i₁ i₂ hne; simpa using htie false t i₁ i₂ hne
  refine ⟨ℕ → StepSample, MeasurableSpace.pi, μ, inferInstance, ℱ, P, hTC,
    fun g hg ↦ hTC.isAdvComp hg, isDelay_one_iff_isTwoChoice.mpr hTC, hBat, ?_⟩
  have hmap : μ.map (fun ω : ℕ → StepSample ↦ ω 1) = stepUniform :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ stepUniform) 1
  have hpre : {ω : ℕ → StepSample | P.sample₁ 0 ω ≠ P.sample₂ 0 ω} =
      (fun ω : ℕ → StepSample ↦ ω 1) ⁻¹' {p : StepSample | p.1.1 ≠ p.1.2} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) (MeasurableSet.of_discrete), hmap]
  have hmem : (((0 : Fin 2), (1 : Fin 2)), true) ∈ {p : StepSample | p.1.1 ≠ p.1.2} := by decide
  calc (0 : ENNReal) < stepUniform {(((0 : Fin 2), (1 : Fin 2)), true)} := by
        simp [stepUniform]
    _ ≤ stepUniform {p : StepSample | p.1.1 ≠ p.1.2} :=
        measure_mono (Set.singleton_subset_iff.mpr hmem)

end

end

end ProbabilityTheory.BalancedAllocation
