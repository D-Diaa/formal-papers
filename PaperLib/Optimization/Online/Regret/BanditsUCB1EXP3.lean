module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic and Adversarial Multi-Armed Bandits: UCB1 and EXP3 Regret Bounds

Finite-time regret theory of multi-armed bandits in stochastic and adversarial settings under
standard Lean axioms.

## Main declarations
- **Stochastic decomposition**: `suboptimalityGap`, `armPullCount`, `stochasticPseudoRegret`,
  `stochasticPseudoRegret_eq_sum_gap_mul_pullCount`, `expectedStochasticRegret`.
- **Sub-Gaussian concentration**: `empiricalMean`, `hasSubgaussianMGF_empiricalMean_sub`,
  `measureReal_empiricalMean_sub_ge_le`, `measureReal_sub_empiricalMean_ge_le`,
  `measureReal_abs_empiricalMean_sub_ge_le`.
- **UCB1 policy**: `ucb1Index`, `argmaxFin`, `ucb1Arm`, `measurable_ucb1Arm`,
  `ucb1_expected_pullCount_le`, `ucb1_expected_pullCount_le_half`,
  `ucb1_gapDependent_and_gapFree_regret`.
- **Adversarial EXP3**: `exp3Prob`, `exp3ImportanceWeightedLoss`, `exp3WeightUpdate`,
  `exp3Weights`, `exp3TrajProb`, `exp3ExpectedRegret`, `exp3_iw_unbiased`,
  `exp3_iw_secondMoment_le`, `exp3_exploratory_regret_le`,
  `exp3_adversarialBandit_regret_sqrtKTLogK`.

## Source correspondence
1-to-1 with `BanditsUCB1EXP3.tex`:
`\label{def:bandits_ucb1_exp3_gap}`–`\label{prop:bandits_ucb1_exp3_decomp}`,
`\label{def:bandits_ucb1_exp3_emp_mean}`–`\label{thm:bandits_ucb1_exp3_subg}`,
`\label{def:bandits_ucb1_exp3_index}`–`\label{thm:bandits_ucb1_exp3_regret}`,
`\label{def:bandits_ucb1_exp3_exp3_defs}`–`\label{thm:bandits_ucb1_exp3_exp3_regret}`,
and `\label{prop:bandits_ucb1_exp3_witnesses}`.

## Formalization notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal

namespace PaperLib.Optimization.Online.Regret

/-! ### 1. Stochastic Multi-Armed Bandits & Regret Decomposition -/

section StochasticDecomposition

/-- Suboptimality gap `Δ_i = max_j μ_j - μ_i` of arm `i` relative to mean rewards `μ` over `K`
arms (`[NeZero K]`). -/
def suboptimalityGap {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (i : Fin K) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty μ) - μ i

/-- Definitional unfolding of `suboptimalityGap`. -/
theorem suboptimalityGap_def {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (i : Fin K) :
    suboptimalityGap μ i = (Finset.univ.sup' Finset.univ_nonempty μ) - μ i := by rfl

/-- Every arm has nonnegative suboptimality gap. -/
@[simp] theorem suboptimalityGap_nonneg {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (i : Fin K) :
    0 ≤ suboptimalityGap μ i := sub_nonneg.mpr (Finset.le_sup' μ (Finset.mem_univ i))

/-- Any arm achieving the maximal mean reward has zero suboptimality gap. -/
theorem suboptimalityGap_optimal_eq_zero {K : ℕ} [NeZero K] (μ : Fin K → ℝ) {i : Fin K}
    (hi : ∀ j : Fin K, μ j ≤ μ i) : suboptimalityGap μ i = 0 := by
  simp [suboptimalityGap, le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hi j)
    (Finset.le_sup' μ (Finset.mem_univ i))]

/-- There exists an optimal arm with zero suboptimality gap. -/
theorem exists_suboptimalityGap_eq_zero {K : ℕ} [NeZero K] (μ : Fin K → ℝ) :
    ∃ i : Fin K, suboptimalityGap μ i = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  exact ⟨i, suboptimalityGap_optimal_eq_zero μ fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Positivity characterization of the suboptimality gap. -/
theorem suboptimalityGap_pos_iff {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (i : Fin K) :
    0 < suboptimalityGap μ i ↔ ∃ j : Fin K, μ i < μ j := by
  simp only [suboptimalityGap, sub_pos, Finset.lt_sup'_iff, Finset.mem_univ, true_and]

/-- Number of times arm `i` is selected during rounds `0, ..., T - 1`. -/
def armPullCount {K : ℕ} (arm : ℕ → Fin K) (T : ℕ) (i : Fin K) : ℕ :=
  ∑ t ∈ Finset.range T, if arm t = i then 1 else 0

/-- Definitional unfolding of `armPullCount`. -/
theorem armPullCount_def {K : ℕ} (arm : ℕ → Fin K) (T : ℕ) (i : Fin K) :
    armPullCount arm T i = ∑ t ∈ Finset.range T, if arm t = i then 1 else 0 := by rfl

/-- At horizon `T = 0`, every arm has pull count `0`. -/
@[simp] theorem armPullCount_zero {K : ℕ} (arm : ℕ → Fin K) (i : Fin K) :
    armPullCount arm 0 i = 0 := by simp [armPullCount]

/-- One-step recurrence for `armPullCount`. -/
@[simp] theorem armPullCount_succ {K : ℕ} (arm : ℕ → Fin K) (T : ℕ) (i : Fin K) :
    armPullCount arm (T + 1) i = armPullCount arm T i + if arm T = i then 1 else 0 := by
  simp only [armPullCount, Finset.sum_range_succ]

/-- Pulling arm `arm T` at round `T` increments its pull count by `1`. -/
theorem armPullCount_succ_self {K : ℕ} (arm : ℕ → Fin K) (T : ℕ) :
    armPullCount arm (T + 1) (arm T) = armPullCount arm T (arm T) + 1 := by simp

/-- Pulling an arm other than `i` at round `T` leaves `i`'s pull count unchanged. -/
theorem armPullCount_succ_ne {K : ℕ} (arm : ℕ → Fin K) (T : ℕ) {i : Fin K} (hi : i ≠ arm T) :
    armPullCount arm (T + 1) i = armPullCount arm T i := by simp [hi.symm]

/-- Across all `K` arms, pull counts after `T` rounds sum to `T`. -/
@[simp] theorem sum_armPullCount_eq {K : ℕ} (arm : ℕ → Fin K) (T : ℕ) :
    ∑ i : Fin K, armPullCount arm T i = T := by simp only [armPullCount]; rw [Finset.sum_comm]; simp

/-- Each arm is pulled at most `T` times during `T` rounds. -/
theorem armPullCount_le {K : ℕ} (arm : ℕ → Fin K) (T : ℕ) (i : Fin K) :
    armPullCount arm T i ≤ T :=
  (Finset.single_le_sum (f := fun j : Fin K ↦ armPullCount arm T j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq (sum_armPullCount_eq arm T)

/-- Pull count of any fixed arm is monotone in the horizon `T`. -/
theorem armPullCount_mono {K : ℕ} (arm : ℕ → Fin K) (i : Fin K) :
    Monotone (fun T ↦ armPullCount arm T i) := fun _ T₂ hle ↦ by
  dsimp only
  induction T₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ _ _ ih => rw [armPullCount_succ]; exact ih.trans (Nat.le_add_right _ _)

/-- Cumulative stochastic pseudo-regret `∑_{t=0}^{T-1} Δ_{arm(t)}`. -/
def stochasticPseudoRegret {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (arm : ℕ → Fin K) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, suboptimalityGap μ (arm t)

/-- Definitional unfolding of `stochasticPseudoRegret`. -/
theorem stochasticPseudoRegret_def {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (arm : ℕ → Fin K) (T : ℕ) :
    stochasticPseudoRegret μ arm T = ∑ t ∈ Finset.range T, suboptimalityGap μ (arm t) := by rfl

/-- Stochastic pseudo-regret at horizon `T = 0` is `0`. -/
@[simp] theorem stochasticPseudoRegret_zero {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (arm : ℕ → Fin K) :
    stochasticPseudoRegret μ arm 0 = 0 := by simp [stochasticPseudoRegret]

/-- One-step recurrence for `stochasticPseudoRegret`. -/
@[simp] theorem stochasticPseudoRegret_succ {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (arm : ℕ → Fin K)
    (T : ℕ) : stochasticPseudoRegret μ arm (T + 1) =
      stochasticPseudoRegret μ arm T + suboptimalityGap μ (arm T) := by
  simp [stochasticPseudoRegret, Finset.sum_range_succ]

/-- Cumulative stochastic pseudo-regret is nonnegative. -/
theorem stochasticPseudoRegret_nonneg {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (arm : ℕ → Fin K) (T : ℕ) :
    0 ≤ stochasticPseudoRegret μ arm T := Finset.sum_nonneg fun _ _ ↦ suboptimalityGap_nonneg μ _

/-- **Exact Stochastic Regret Decomposition**: cumulative pseudo-regret equals the sum over arms
of suboptimality gap times pull count. -/
theorem stochasticPseudoRegret_eq_sum_gap_mul_pullCount {K : ℕ} [NeZero K] (μ : Fin K → ℝ)
    (arm : ℕ → Fin K) (T : ℕ) :
    ∑ t ∈ Finset.range T, suboptimalityGap μ (arm t) =
      ∑ i : Fin K, suboptimalityGap μ i * (armPullCount arm T i : ℝ) := by
  calc ∑ t ∈ Finset.range T, suboptimalityGap μ (arm t)
      = ∑ t ∈ Finset.range T, ∑ i : Fin K, if arm t = i then suboptimalityGap μ i else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by simp
    _ = ∑ i : Fin K, ∑ t ∈ Finset.range T, if arm t = i then suboptimalityGap μ i else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin K, suboptimalityGap μ i * (armPullCount arm T i : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [armPullCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
            Finset.mul_sum, mul_ite, mul_one, mul_zero]

/-- Regret decomposition restricted to strictly suboptimal arms (`0 < suboptimalityGap μ i`). -/
theorem stochasticPseudoRegret_eq_sum_suboptimal {K : ℕ} [NeZero K] (μ : Fin K → ℝ)
    (arm : ℕ → Fin K) (T : ℕ) :
    stochasticPseudoRegret μ arm T =
      ∑ i : Fin K,
        if 0 < suboptimalityGap μ i then suboptimalityGap μ i * (armPullCount arm T i : ℝ)
        else 0 := by
  rw [stochasticPseudoRegret_def, stochasticPseudoRegret_eq_sum_gap_mul_pullCount]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < suboptimalityGap μ i
  · simp [hi]
  · simp [le_antisymm (not_lt.mp hi) (suboptimalityGap_nonneg μ i)]

end StochasticDecomposition

/-! ### 2. Sub-Gaussian Concentration for Empirical Arm Means -/

section SubGaussianConcentration

/-- Empirical sample mean `(1 / s) ∑_{r=0}^{s-1} X_r(ω)` of the first `s` observations, returning
`0` when `s = 0`. -/
noncomputable def empiricalMean {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : ℝ :=
  (∑ r ∈ Finset.range s, X r ω) / (s : ℝ)

/-- Unapplied definitional equality for `empiricalMean`. -/
theorem empiricalMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) :
    empiricalMean X = fun (s : ℕ) ω ↦ (∑ r ∈ Finset.range s, X r ω) / (s : ℝ) := by rfl

/-- Applied evaluation of `empiricalMean`. -/
theorem empiricalMean_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) :
    empiricalMean X s ω = (∑ r ∈ Finset.range s, X r ω) / (s : ℝ) := by rfl

/-- Empirical mean over zero samples is `0`. -/
theorem empiricalMean_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalMean X 0 ω = 0 := by simp [empiricalMean]

/-- Empirical mean over a single sample equals `X 0 ω`. -/
theorem empiricalMean_one {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalMean X 1 ω = X 0 ω := by simp [empiricalMean]

/-- Centered empirical mean of `s ≥ 1` independent `σ^2`-sub-Gaussian observations is
`(σ^2 / s)`-sub-Gaussian. -/
theorem hasSubgaussianMGF_empiricalMean_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) {μ σ : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (h_subG : ∀ r < s, HasSubgaussianMGF (fun ω ↦ X r ω - μ) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    HasSubgaussianMGF (fun ω ↦ empiricalMean X s ω - μ) ⟨σ ^ 2 / (s : ℝ), by positivity⟩ P := by
  have : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hs)
  have h_scaled := (HasSubgaussianMGF.sum_of_iIndepFun
    (h_indep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub measurable_const))
    (c := fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩) (s := Finset.range s)
    (fun r hr ↦ h_subG r (Finset.mem_range.mp hr))).const_mul ((s : ℝ)⁻¹)
  refine (congrArg₂ (fun f (c : ℝ≥0) ↦ HasSubgaussianMGF f c P) ?_ ?_).mp h_scaled
  · funext ω
    simp only [Function.comp_apply, empiricalMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]; field_simp
  · change (⟨((s : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ : ℝ≥0) *
      ∑ _ ∈ Finset.range s, (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = _
    ext; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp

/-- Finite-sample upper-tail Hoeffding inequality for the empirical mean of `s ≥ 1` independent
`σ^2`-sub-Gaussian observations (`σ > 0`). -/
theorem measureReal_empiricalMean_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) {μ σ : ℝ} (hσ : 0 < σ) {s : ℕ} (hs : 1 ≤ s)
    (h_subG : ∀ r < s, HasSubgaussianMGF (fun ω ↦ X r ω - μ) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ empiricalMean X s ω - μ} ≤ Real.exp (- (s : ℝ) * ε ^ 2 / (2 * σ ^ 2)) := by
  have : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hs)
  refine ((hasSubgaussianMGF_empiricalMean_sub h_indep hs h_subG).measure_ge_le hε).trans_eq ?_
  change Real.exp (-ε ^ 2 / (2 * (σ ^ 2 / (s : ℝ)))) = _
  congr 1; field_simp

/-- Finite-sample lower-tail Hoeffding inequality for the empirical mean of `s ≥ 1` independent
`σ^2`-sub-Gaussian observations (`σ > 0`). -/
theorem measureReal_sub_empiricalMean_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) {μ σ : ℝ} (hσ : 0 < σ) {s : ℕ} (hs : 1 ≤ s)
    (h_subG : ∀ r < s, HasSubgaussianMGF (fun ω ↦ X r ω - μ) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ μ - empiricalMean X s ω} ≤ Real.exp (- (s : ℝ) * ε ^ 2 / (2 * σ ^ 2)) := by
  have h_subG_neg : ∀ r < s,
      HasSubgaussianMGF (fun ω ↦ ((fun x ↦ -x) ∘ X r) ω - (-μ)) ⟨σ ^ 2, sq_nonneg σ⟩ P :=
    fun r hr ↦ by
      rw [show (fun ω ↦ ((fun x ↦ -x) ∘ X r) ω - (-μ)) = -(fun ω ↦ X r ω - μ) from
        funext fun ω ↦ by simp; ring]
      exact (h_subG r hr).neg
  have h_tail := measureReal_empiricalMean_sub_ge_le
    (h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) hσ hs h_subG_neg hε
  rwa [show {ω | ε ≤ empiricalMean (fun i ↦ (fun x ↦ -x) ∘ X i) s ω - (-μ)} =
      {ω | ε ≤ μ - empiricalMean X s ω} by
    ext ω; simp only [Set.mem_ofPred_eq, empiricalMean_apply, Function.comp_apply,
      Finset.sum_neg_distrib, neg_div]; constructor <;> intro h <;> linarith] at h_tail

/-- Two-sided Hoeffding deviation bound for the empirical mean of `s ≥ 1` independent
`σ^2`-sub-Gaussian observations (`σ > 0`). -/
theorem measureReal_abs_empiricalMean_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) {μ σ : ℝ} (hσ : 0 < σ)
    {s : ℕ} (hs : 1 ≤ s)
    (h_subG : ∀ r < s, HasSubgaussianMGF (fun ω ↦ X r ω - μ) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |empiricalMean X s ω - μ|} ≤
      2 * Real.exp (- (s : ℝ) * ε ^ 2 / (2 * σ ^ 2)) := by
  have h_sub : {ω | ε ≤ |empiricalMean X s ω - μ|} ⊆
      {ω | ε ≤ empiricalMean X s ω - μ} ∪ {ω | ε ≤ μ - empiricalMean X s ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, le_abs,
      Set.mem_union] at hω ⊢; exact hω.imp id fun h ↦ by linarith
  calc P.real {ω | ε ≤ |empiricalMean X s ω - μ|}
      ≤ P.real ({ω | ε ≤ empiricalMean X s ω - μ} ∪ {ω | ε ≤ μ - empiricalMean X s ω}) :=
        measureReal_mono h_sub
    _ ≤ P.real {ω | ε ≤ empiricalMean X s ω - μ} + P.real {ω | ε ≤ μ - empiricalMean X s ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (- (s : ℝ) * ε ^ 2 / (2 * σ ^ 2)) +
          Real.exp (- (s : ℝ) * ε ^ 2 / (2 * σ ^ 2)) :=
        add_le_add (measureReal_empiricalMean_sub_ge_le h_indep hσ hs h_subG hε)
          (measureReal_sub_empiricalMean_ge_le h_indep hσ hs h_subG hε)
    _ = 2 * Real.exp (- (s : ℝ) * ε ^ 2 / (2 * σ ^ 2)) := by ring

end SubGaussianConcentration

/-! ### 3. UCB1 Index & Auer–Cesa-Bianchi–Fischer Finite-Time Regret Guarantees -/

section UCB1

/-- Upper-confidence-bound index `μHat + σ * √(8 * log (t + 1) / s)` for a `σ`-sub-Gaussian arm at
round `t` after `s` pulls. -/
noncomputable def ucb1Index (μHat σ : ℝ) (t s : ℕ) : ℝ :=
  μHat + σ * Real.sqrt (8 * Real.log ((t : ℝ) + 1) / (s : ℝ))

/-- Definitional unfolding of `ucb1Index`. -/
theorem ucb1Index_def (μHat σ : ℝ) (t s : ℕ) :
    ucb1Index μHat σ t s = μHat + σ * Real.sqrt (8 * Real.log ((t : ℝ) + 1) / (s : ℝ)) := by rfl

/-- Applied evaluation of `ucb1Index`. -/
theorem ucb1Index_apply (μHat σ : ℝ) (t s : ℕ) :
    ucb1Index μHat σ t s = μHat + σ * Real.sqrt (8 * Real.log ((t : ℝ) + 1) / (s : ℝ)) := by rfl

/-- `ucb1Index` is monotone in the empirical mean `μHat`. -/
theorem ucb1Index_mono_mean {μHat₁ μHat₂ : ℝ} (hμ : μHat₁ ≤ μHat₂) (σ : ℝ) (t s : ℕ) :
    ucb1Index μHat₁ σ t s ≤ ucb1Index μHat₂ σ t s := by simp only [ucb1Index]; linarith

/-- For `0 ≤ σ`, `ucb1Index` is monotone in the round index `t`. -/
theorem ucb1Index_mono_round (μHat : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (s : ℕ) :
    ucb1Index μHat σ t₁ s ≤ ucb1Index μHat σ t₂ s := by
  simp only [ucb1Index]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg s))) hσ) μHat
  linarith [Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr ht) (1 : ℝ))]

/-- For `0 ≤ σ`, `ucb1Index` is antitone in the sample count `s` on `1 ≤ s`. -/
theorem ucb1Index_antitone_count (μHat : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (t : ℕ) {s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) : ucb1Index μHat σ t s₂ ≤ ucb1Index μHat σ t s₁ := by
  simp only [ucb1Index]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])))
      (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hs₁)) (Nat.cast_le.mpr hs))) hσ) μHat

/-- Canonical least-index maximizer of a real-valued function on `Fin K` (`[NeZero K]`). -/
noncomputable def argmaxFin {K : ℕ} [NeZero K] (f : Fin K → ℝ) : Fin K :=
  (Finset.univ.filter fun i : Fin K ↦ ∀ j : Fin K, f j ≤ f i).min' <| by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩

/-- Definitional unfolding of `argmaxFin`. -/
theorem argmaxFin_def {K : ℕ} [NeZero K] (f : Fin K → ℝ) :
    argmaxFin f = (Finset.univ.filter fun i : Fin K ↦ ∀ j : Fin K, f j ≤ f i).min'
      (let h := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
       ⟨h.choose, Finset.mem_filter.mpr
         ⟨Finset.mem_univ _, fun j ↦ h.choose_spec.2 j (Finset.mem_univ j)⟩⟩) := by rfl

/-- `argmaxFin f` attains at least the value of every index `i : Fin K`. -/
theorem le_argmaxFin {K : ℕ} [NeZero K] (f : Fin K → ℝ) (i : Fin K) :
    f i ≤ f (argmaxFin f) := by
  rw [argmaxFin_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun k : Fin K ↦ ∀ j : Fin K, f j ≤ f k) _)).2 i

private theorem argmaxFin_eq_iff {K : ℕ} [NeZero K] (f : Fin K → ℝ) (i : Fin K) :
    argmaxFin f = i ↔ (∀ j : Fin K, f j ≤ f i) ∧ ∀ j : Fin K, j < i → f j < f i := by
  let S := Finset.univ.filter fun k : Fin K ↦ ∀ j : Fin K, f j ≤ f k
  have hmem : ∀ k, k ∈ S ↔ ∀ j : Fin K, f j ≤ f k := fun k ↦ by simp [S]
  rw [argmaxFin_def]; constructor
  · intro h; have hiS : i ∈ S := h ▸ Finset.min'_mem S _
    refine ⟨(hmem i).mp hiS, fun j hj ↦ lt_of_not_ge fun hge ↦ not_lt_of_ge (h ▸ Finset.min'_le S j
      ((hmem j).mpr fun m ↦ ((hmem i).mp hiS m).trans hge)) hj⟩
  · rintro ⟨hmax, hlt⟩
    exact le_antisymm (Finset.min'_le S i ((hmem i).mpr hmax)) (le_of_not_gt fun hlt' ↦
      not_lt_of_ge ((hmem _).mp (Finset.min'_mem S _) i) (hlt _ hlt'))

private theorem measurable_argmaxFin {K : ℕ} [NeZero K] : Measurable (argmaxFin (K := K)) :=
  measurable_to_countable' fun i ↦ by
    rw [show (argmaxFin (K := K)) ⁻¹' {i} = (⋂ j : Fin K, {f : Fin K → ℝ | f j ≤ f i}) ∩
        (⋂ j : Fin K, ⋂ (_ : j < i), {f : Fin K → ℝ | f j < f i}) by ext f; simp [argmaxFin_eq_iff]]
    exact (MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))

/-- Deterministic UCB1 arm-selection sequence: pulls each arm `0, ..., K - 1` once during rounds
`t < K`, and for `K ≤ t` selects an arm maximizing `ucb1Index`. -/
noncomputable def ucb1Arm {K : ℕ} [NeZero K] {Ω : Type*} (X : Fin K → ℕ → Ω → ℝ) (σ : ℝ) :
    ℕ → Ω → Fin K
  | t, ω =>
    if ht : t < K then ⟨t, ht⟩
    else argmaxFin fun i : Fin K ↦
      let s := (Finset.range t).attach.sum fun r ↦
        have : r.1 < t := Finset.mem_range.mp r.2
        if ucb1Arm X σ r.1 ω = i then 1 else 0
      ucb1Index (empiricalMean (X i) s ω) σ t s

/-- During the initialization phase `t < K`, `ucb1Arm` pulls arm `⟨t, ht⟩`. -/
theorem ucb1Arm_of_lt {K : ℕ} [NeZero K] {Ω : Type*} (X : Fin K → ℕ → Ω → ℝ) (σ : ℝ)
    {t : ℕ} (ht : t < K) (ω : Ω) : ucb1Arm X σ t ω = ⟨t, ht⟩ := by rw [ucb1Arm]; simp [ht]

/-- After initialization (`K ≤ t`), `ucb1Arm` maximizes `ucb1Index`. -/
theorem ucb1Arm_of_le {K : ℕ} [NeZero K] {Ω : Type*} (X : Fin K → ℕ → Ω → ℝ) (σ : ℝ)
    {t : ℕ} (ht : K ≤ t) (ω : Ω) :
    ucb1Arm X σ t ω = argmaxFin fun i : Fin K ↦
      ucb1Index (empiricalMean (X i) (armPullCount (fun r ↦ ucb1Arm X σ r ω) t i) ω)
        σ t (armPullCount (fun r ↦ ucb1Arm X σ r ω) t i) := by
  rw [ucb1Arm]; simp only [Nat.not_lt.mpr ht, ↓reduceDIte]; congr 1; funext i
  rw [Finset.sum_attach (Finset.range t) (fun r ↦ if ucb1Arm X σ r ω = i then 1 else 0),
    ← armPullCount_def]

/-- Every round map `ucb1Arm X σ t` is measurable when the reward tables `X i r` are measurable. -/
theorem measurable_ucb1Arm {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin K → ℕ → Ω → ℝ) (hX : ∀ i r, Measurable (X i r)) (σ : ℝ) (t : ℕ) :
    Measurable (ucb1Arm X σ t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < K
    · rw [show ucb1Arm X σ t = fun _ ↦ ⟨t, ht⟩ from funext fun ω ↦ ucb1Arm_of_lt X σ ht ω]
      exact measurable_const
    · have hle : K ≤ t := Nat.not_lt.mp ht
      let counts : Ω → Fin K → ℕ := fun ω i ↦ armPullCount (fun r ↦ ucb1Arm X σ r ω) t i
      have hcounts_meas : Measurable counts := measurable_pi_iff.mpr fun i ↦ by
        simp only [counts, armPullCount]
        exact Finset.measurable_sum (Finset.range t) fun r hr ↦
          Measurable.ite ((ih r (Finset.mem_range.mp hr)) (measurableSet_singleton i))
            measurable_const measurable_const
      rw [show ucb1Arm X σ t = (fun p : (Fin K → ℕ) × Ω ↦ argmaxFin fun i : Fin K ↦
            ucb1Index (empiricalMean (X i) (p.1 i) p.2) σ t (p.1 i)) ∘ fun ω ↦ (counts ω, ω)
          from funext fun ω ↦ ucb1Arm_of_le X σ hle ω]
      refine Measurable.comp (measurable_from_prod_countable_right fun c ↦
        measurable_argmaxFin.comp (measurable_pi_iff.mpr fun i ↦ ?_))
        (hcounts_meas.prodMk measurable_id)
      dsimp only [ucb1Index, empiricalMean]
      exact ((Finset.measurable_sum (Finset.range (c i)) fun r _ ↦ hX i r).div
        measurable_const).add measurable_const

private theorem armPullCount_ucb1Arm_of_le {K : ℕ} [NeZero K] {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℝ) (σ : ℝ) {t : ℕ} (ht : t ≤ K) (i : Fin K) (ω : Ω) :
    armPullCount (fun r ↦ ucb1Arm X σ r ω) t i = if (i : ℕ) < t then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [armPullCount_succ, ih (Nat.le_of_lt ht), ucb1Arm_of_lt X σ ht ω]
    split_ifs with h1 h2 h3 h4 <;> simp_all [Fin.ext_iff] <;> omega

private theorem one_le_armPullCount_ucb1Arm {K : ℕ} [NeZero K] {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℝ) (σ : ℝ) {t : ℕ} (ht : K ≤ t) (i : Fin K) (ω : Ω) :
    1 ≤ armPullCount (fun r ↦ ucb1Arm X σ r ω) t i := by
  have hK : armPullCount (fun r ↦ ucb1Arm X σ r ω) K i = 1 := by
    rw [armPullCount_ucb1Arm_of_le X σ le_rfl i ω]; simp [i.2]
  exact hK ▸ armPullCount_mono (fun r ↦ ucb1Arm X σ r ω) i ht

private theorem armPullCount_ucb1Arm_le_sub {K : ℕ} [NeZero K] {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℝ) (σ : ℝ) {t : ℕ} (ht : K ≤ t) (hK : 2 ≤ K) (i : Fin K) (ω : Ω) :
    armPullCount (fun r ↦ ucb1Arm X σ r ω) t i ≤ t - 1 := by
  have hsum : armPullCount (fun r ↦ ucb1Arm X σ r ω) t i +
      ∑ j ∈ Finset.univ.erase i, armPullCount (fun r ↦ ucb1Arm X σ r ω) t j = t := by
    rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sum_armPullCount_eq]
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 1 ≤ (Finset.univ.erase i).card by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
  have := Finset.single_le_sum (f := fun m ↦ armPullCount (fun r ↦ ucb1Arm X σ r ω) t m)
    (fun _ _ ↦ Nat.zero_le _) hj
  have := one_le_armPullCount_ucb1Arm X σ ht j ω; omega

private theorem armPullCount_ucb1Arm_le_add_Ico {K : ℕ} [NeZero K] {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℝ) (σ : ℝ) (i : Fin K) {u : ℕ} (hu : 1 ≤ u) (T : ℕ) (ω : Ω) :
    armPullCount (fun r ↦ ucb1Arm X σ r ω) T i ≤ u + ∑ t ∈ Finset.Ico K T,
      if ucb1Arm X σ t ω = i ∧ u ≤ armPullCount (fun r ↦ ucb1Arm X σ r ω) t i then 1 else 0 := by
  by_cases hTK : T ≤ K
  · exact (show armPullCount (fun r ↦ ucb1Arm X σ r ω) T i ≤ 1 by
      rw [armPullCount_ucb1Arm_of_le X σ hTK i ω]; split_ifs <;> omega).trans
      (hu.trans (Nat.le_add_right u _))
  · have hKT : K ≤ T := Nat.le_of_not_ge hTK; clear hTK
    induction T, hKT using Nat.le_induction with
    | base =>
      rw [armPullCount_ucb1Arm_of_le X σ le_rfl i ω]; simp [i.2, hu]
    | succ T hKT ih =>
      rw [Nat.Ico_succ_right_eq_insert_Ico hKT, Finset.sum_insert Finset.right_notMem_Ico,
        armPullCount_succ]
      split_ifs <;> omega

private theorem sum_Ico_inv_add_one_sq_le_one (K T : ℕ) (hK : 1 ≤ K) :
    ∑ t ∈ Finset.Ico K T, ((t : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by
  by_cases hKT : T ≤ K
  · simp [Finset.Ico_eq_empty_of_le hKT]
  · calc ∑ t ∈ Finset.Ico K T, ((t : ℝ) + 1)⁻¹ ^ 2
        ≤ ∑ t ∈ Finset.Ico K T, (-((t + 1 : ℕ) : ℝ)⁻¹ - -(t : ℝ)⁻¹) :=
          Finset.sum_le_sum fun t ht ↦ by
            have ht_pos : (0 : ℝ) < (t : ℝ) :=
              Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hK.trans (Finset.mem_Ico.mp ht).1))
            rw [show -((t + 1 : ℕ) : ℝ)⁻¹ - -(t : ℝ)⁻¹ = ((t : ℝ) * ((t : ℝ) + 1))⁻¹ by
              push_cast; field_simp; ring, sq, ← mul_inv]
            exact inv_anti₀ (mul_pos ht_pos (by positivity)) (by nlinarith)
      _ = -(T : ℝ)⁻¹ - -(K : ℝ)⁻¹ :=
          Finset.sum_Ico_sub (fun t : ℕ ↦ -((t : ℝ)⁻¹)) (Nat.le_of_lt (Nat.lt_of_not_ge hKT))
      _ ≤ 1 := by
          linarith [inv_le_one_of_one_le₀ ((Nat.one_le_cast (α := ℝ)).mpr hK),
            inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) T)]

private theorem exp_neg_four_log_div {t s : ℕ} (hs : 1 ≤ s) {σ : ℝ} (hσ : 0 < σ) :
    Real.exp (- (s : ℝ) * (σ * Real.sqrt (8 * Real.log ((t : ℝ) + 1) / (s : ℝ))) ^ 2 /
      (2 * σ ^ 2)) = ((t : ℝ) + 1)⁻¹ ^ 4 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hs)
  have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hlog_nn : 0 ≤ 8 * Real.log ((t : ℝ) + 1) / (s : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t]))) hs_pos.le
  rw [mul_pow, Real.sq_sqrt hlog_nn,
    show - (s : ℝ) * (σ ^ 2 * (8 * Real.log ((t : ℝ) + 1) / (s : ℝ))) / (2 * σ ^ 2) =
      -(Real.log ((t : ℝ) + 1) * (4 : ℕ)) by push_cast; field_simp; ring,
    Real.exp_neg, Real.exp_mul, Real.exp_log ht_pos, Real.rpow_natCast, inv_pow]

/-- Expected cumulative stochastic pseudo-regret `𝔼[∑_{t=0}^{T-1} Δ_{arm(t)}]`. -/
noncomputable def expectedStochasticRegret {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Fin K → ℝ) (arm : ℕ → Ω → Fin K) (T : ℕ) (P : Measure Ω) : ℝ :=
  ∫ ω, stochasticPseudoRegret μ (fun t ↦ arm t ω) T ∂P

/-- Definitional unfolding of `expectedStochasticRegret`. -/
theorem expectedStochasticRegret_def {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Fin K → ℝ) (arm : ℕ → Ω → Fin K) (T : ℕ) (P : Measure Ω) :
    expectedStochasticRegret μ arm T P =
      ∫ ω, stochasticPseudoRegret μ (fun t ↦ arm t ω) T ∂P := by rfl

/-- Expected stochastic pseudo-regret at horizon `T = 0` is `0`. -/
@[simp] theorem expectedStochasticRegret_zero {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Fin K → ℝ) (arm : ℕ → Ω → Fin K) (P : Measure Ω) :
    expectedStochasticRegret μ arm 0 P = 0 := by simp [expectedStochasticRegret]

private theorem integrable_natCast_armPullCount {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (arm : ℕ → Ω → Fin K)
    (harm : ∀ t, Measurable (arm t)) (T : ℕ) (i : Fin K) :
    Integrable (fun ω ↦ (armPullCount (fun t ↦ arm t ω) T i : ℝ)) P := by
  simp only [armPullCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact integrable_finsetSum (Finset.range T) fun t _ ↦
    ((integrable_const (1 : ℝ)).indicator ((harm t) (measurableSet_singleton i))).congr
      (ae_of_all _ fun ω ↦ by simp [Set.indicator])

/-- Expected stochastic regret decomposes as `∑_i Δ_i * 𝔼[N_i(T)]`. -/
theorem expectedStochasticRegret_eq_sum_gap_mul_expectedPullCount {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : Fin K → ℝ) (arm : ℕ → Ω → Fin K) (T : ℕ) (harm : ∀ t, Measurable (arm t)) :
    expectedStochasticRegret μ arm T P =
      ∑ i : Fin K, suboptimalityGap μ i *
        ∫ ω, (armPullCount (fun t ↦ arm t ω) T i : ℝ) ∂P := by
  rw [expectedStochasticRegret_def]
  simp_rw [stochasticPseudoRegret_def, stochasticPseudoRegret_eq_sum_gap_mul_pullCount]
  rw [integral_finsetSum _ fun i _ ↦
    (integrable_natCast_armPullCount (P := P) arm harm T i).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

/-- Expected stochastic pseudo-regret is nonnegative. -/
theorem expectedStochasticRegret_nonneg {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Fin K → ℝ) (arm : ℕ → Ω → Fin K) (T : ℕ) (P : Measure Ω) :
    0 ≤ expectedStochasticRegret μ arm T P :=
  integral_nonneg fun ω ↦ stochasticPseudoRegret_nonneg μ (fun t ↦ arm t ω) T

/-- **Auer–Cesa-Bianchi–Fischer Finite-Time UCB1 Pull-Count Bound**: for `σ`-sub-Gaussian rewards
(`σ > 0`), horizon `1 ≤ T`, and any suboptimal arm `i` with `Δ_i = suboptimalityGap μ i > 0`, the
expected number of pulls of arm `i` in `T` rounds satisfies
`𝔼[N_i(T)] ≤ 32 * σ^2 * log T / Δ_i^2 + 4`. -/
theorem ucb1_expected_pullCount_le {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin K → ℕ → Ω → ℝ) (hX : ∀ i r, Measurable (X i r))
    (μ : Fin K → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (h_indep : ∀ i, iIndepFun (X i) P)
    (h_subG : ∀ i r, HasSubgaussianMGF (fun ω ↦ X i r ω - μ i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {i : Fin K} (hi : 0 < suboptimalityGap μ i) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (armPullCount (fun t ↦ ucb1Arm X σ t ω) T i : ℝ) ∂P ≤
      32 * σ ^ 2 * Real.log (T : ℝ) / (suboptimalityGap μ i) ^ 2 + 4 := by
  classical
  have hK1 : 1 ≤ K := Nat.succ_le_iff.mpr (NeZero.pos K)
  let N : ℕ → Fin K → Ω → ℕ := fun t j ω ↦ armPullCount (fun r ↦ ucb1Arm X σ r ω) t j
  by_cases hTK : T ≤ K
  · have hle1 : ∫ ω, (N T i ω : ℝ) ∂P ≤ 1 := (integral_mono
      (integrable_natCast_armPullCount (P := P) (ucb1Arm X σ) (measurable_ucb1Arm X hX σ) T i)
      (integrable_const (1 : ℝ)) fun ω ↦ by
        exact_mod_cast (show N T i ω ≤ 1 by
          dsimp only [N]; rw [armPullCount_ucb1Arm_of_le X σ hTK i ω]; split_ifs <;> omega)
      ).trans_eq (by simp)
    have := Real.log_nonneg (Nat.one_le_cast.mpr hT)
    linarith [show 0 ≤ 32 * σ ^ 2 * Real.log (T : ℝ) / (suboptimalityGap μ i) ^ 2 by positivity]
  · have hKT : K < T := Nat.lt_of_not_ge hTK
    obtain ⟨iOpt, hiOpt0⟩ := exists_suboptimalityGap_eq_zero μ
    have hgap_eq : suboptimalityGap μ i = μ iOpt - μ i := by
      have : Finset.univ.sup' Finset.univ_nonempty μ - μ iOpt = 0 := hiOpt0
      rw [suboptimalityGap_def]; linarith
    have hK2 : 2 ≤ K := Nat.succ_le_of_lt <| by
      have hne : iOpt ≠ i := fun h ↦ by rw [h] at hiOpt0; linarith
      simpa using Finset.one_lt_card.mpr ⟨iOpt, Finset.mem_univ iOpt, i, Finset.mem_univ i, hne⟩
    set Δ := suboptimalityGap μ i
    have : 0 ≤ Real.log (T : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hK1.trans (Nat.le_of_lt hKT))
    set thresh : ℝ := 32 * σ ^ 2 * Real.log (T : ℝ) / Δ ^ 2
    have hthresh_nn : 0 ≤ thresh := by positivity
    set u : ℕ := max 1 ⌈thresh⌉₊
    have hu1 : 1 ≤ u := le_max_left 1 _
    have hu_ge : thresh ≤ (u : ℝ) := (Nat.le_ceil thresh).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hu_le : (u : ℝ) ≤ thresh + 1 := by
      dsimp only [u]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (Nat.ceil_lt_add_one hthresh_nn).le
    let bonus : ℕ → ℕ → ℝ := fun t s ↦ σ * Real.sqrt (8 * Real.log ((t : ℝ) + 1) / (s : ℝ))
    let E₁ : ℕ → ℕ → Set Ω := fun t s ↦ {ω | μ i + bonus t s ≤ empiricalMean (X i) s ω}
    let E₂ : ℕ → ℕ → Set Ω :=
      fun t sOpt ↦ {ω | empiricalMean (X iOpt) sOpt ω ≤ μ iOpt - bonus t sOpt}
    have hE₁_meas : ∀ t s, MeasurableSet (E₁ t s) := fun t s ↦ measurableSet_le measurable_const
      ((Finset.measurable_sum (Finset.range s) fun r _ ↦ hX i r).div measurable_const)
    have hE₂_meas : ∀ t sOpt, MeasurableSet (E₂ t sOpt) := fun t sOpt ↦ measurableSet_le
      ((Finset.measurable_sum (Finset.range sOpt) fun r _ ↦ hX iOpt r).div measurable_const)
      measurable_const
    let ind : ℕ → ℕ → ℕ → Ω → ℝ := fun t sOpt s ω ↦
      (E₁ t s).indicator (fun _ ↦ (1 : ℝ)) ω + (E₂ t sOpt).indicator (fun _ ↦ (1 : ℝ)) ω
    have hind_int : ∀ t sOpt s, Integrable (ind t sOpt s) P := fun t sOpt s ↦
      ((integrable_const (1 : ℝ)).indicator (hE₁_meas t s)).add
        ((integrable_const (1 : ℝ)).indicator (hE₂_meas t sOpt))
    have hind_nn : ∀ t sOpt s ω, 0 ≤ ind t sOpt s ω := fun _ _ _ _ ↦
      add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hpt : ∀ ω, (N T i ω : ℝ) ≤ (u : ℝ) +
        ∑ t ∈ Finset.Ico K T, ∑ sOpt ∈ Finset.Icc 1 t, ∑ s ∈ Finset.Icc u t, ind t sOpt s ω := by
      intro ω
      have hdet : (N T i ω : ℝ) ≤ (u : ℝ) + ∑ t ∈ Finset.Ico K T,
          if ucb1Arm X σ t ω = i ∧ u ≤ N t i ω then (1 : ℝ) else 0 := by
        exact_mod_cast armPullCount_ucb1Arm_le_add_Ico X σ i hu1 T ω
      refine hdet.trans (add_le_add_right (Finset.sum_le_sum fun t ht ↦ ?_) (u : ℝ))
      obtain ⟨htK, htT⟩ := Finset.mem_Ico.mp ht
      by_cases hcond : ucb1Arm X σ t ω = i ∧ u ≤ N t i ω
      · simp only [hcond, and_self, ↓reduceIte]; set sOpt₀ := N t iOpt ω; set s₀ := N t i ω
        have hsOpt_mem : sOpt₀ ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr
          ⟨one_le_armPullCount_ucb1Arm X σ htK iOpt ω,
           (armPullCount_ucb1Arm_le_sub X σ htK hK2 iOpt ω).trans (Nat.sub_le t 1)⟩
        have hs_mem : s₀ ∈ Finset.Icc u t := Finset.mem_Icc.mpr
          ⟨hcond.2, (armPullCount_ucb1Arm_le_sub X σ htK hK2 i ω).trans (Nat.sub_le t 1)⟩
        have hidx : empiricalMean (X iOpt) sOpt₀ ω + bonus t sOpt₀ ≤
            empiricalMean (X i) s₀ ω + bonus t s₀ := by
          have hle := le_argmaxFin
            (fun j : Fin K ↦ ucb1Index (empiricalMean (X j) (N t j ω) ω) σ t (N t j ω)) iOpt
          rw [show argmaxFin (fun j : Fin K ↦
              ucb1Index (empiricalMean (X j) (N t j ω) ω) σ t (N t j ω)) = i by
            rw [← ucb1Arm_of_le X σ htK ω]; exact hcond.1] at hle
          simpa [sOpt₀, s₀, ucb1Index, bonus] using hle
        have hbonus_le : 2 * bonus t s₀ ≤ Δ := by
          have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) :=
            Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hu1.trans hcond.2))
          have hlog_le := Real.log_le_log (by positivity)
            (by exact_mod_cast Nat.succ_le_of_lt htT : (t : ℝ) + 1 ≤ (T : ℝ))
          have hdiv_le : 8 * Real.log ((t : ℝ) + 1) / (s₀ : ℝ) ≤ (Δ / (2 * σ)) ^ 2 := by
            rw [div_le_iff₀ hs₀_pos]
            have h1 : 8 * Real.log (T : ℝ) = (Δ / (2 * σ)) ^ 2 * thresh := by
              dsimp only [thresh]; field_simp; ring
            linarith [mul_le_mul_of_nonneg_left (hu_ge.trans (Nat.cast_le.mpr hcond.2))
              (sq_nonneg (Δ / (2 * σ)))]
          have hsqrt : Real.sqrt (8 * Real.log ((t : ℝ) + 1) / (s₀ : ℝ)) ≤ Δ / (2 * σ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ Δ / (2 * σ))]; exact Real.sqrt_le_sqrt hdiv_le
          calc 2 * bonus t s₀ ≤ 2 * (σ * (Δ / (2 * σ))) := by dsimp only [bonus]; gcongr
            _ = Δ := by field_simp
        have hcase : ω ∈ E₁ t s₀ ∨ ω ∈ E₂ t sOpt₀ := by
          by_contra hnot; push Not at hnot
          simp only [E₁, E₂, Set.mem_ofPred_eq, not_le] at hnot; linarith
        have h1_ge : 1 ≤ ind t sOpt₀ s₀ ω := by
          dsimp only [ind]; rcases hcase with h1 | h2
          · rw [Set.indicator_of_mem h1]
            linarith [Set.indicator_nonneg (s := E₂ t sOpt₀) (f := fun _ ↦ (1 : ℝ))
              (fun _ _ ↦ zero_le_one) ω]
          · rw [Set.indicator_of_mem h2]
            linarith [Set.indicator_nonneg (s := E₁ t s₀) (f := fun _ ↦ (1 : ℝ))
              (fun _ _ ↦ zero_le_one) ω]
        exact h1_ge.trans ((Finset.single_le_sum (fun s _ ↦ hind_nn t sOpt₀ s ω) hs_mem).trans
          (Finset.single_le_sum (fun sOpt _ ↦ Finset.sum_nonneg fun s _ ↦ hind_nn t sOpt s ω)
            hsOpt_mem))
      · simp only [hcond, ↓reduceIte]
        exact Finset.sum_nonneg fun sOpt _ ↦ Finset.sum_nonneg fun s _ ↦ hind_nn t sOpt s ω
    have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico K T, ∑ sOpt ∈ Finset.Icc 1 t,
        ∑ s ∈ Finset.Icc u t, ind t sOpt s ω) P := integrable_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun sOpt _ ↦ integrable_finsetSum _ fun s _ ↦ hind_int t sOpt s
    have hrhs_int : Integrable (fun ω ↦ (u : ℝ) + ∑ t ∈ Finset.Ico K T, ∑ sOpt ∈ Finset.Icc 1 t,
        ∑ s ∈ Finset.Icc u t, ind t sOpt s ω) P := (integrable_const (u : ℝ)).add hsum_int
    have hint_le : ∫ ω, (N T i ω : ℝ) ∂P ≤ (u : ℝ) + ∑ t ∈ Finset.Ico K T,
        ∑ sOpt ∈ Finset.Icc 1 t, ∑ s ∈ Finset.Icc u t, (P.real (E₁ t s) + P.real (E₂ t sOpt)) := by
      refine (integral_mono (integrable_natCast_armPullCount (P := P)
        (ucb1Arm X σ) (measurable_ucb1Arm X hX σ) T i) hrhs_int hpt).trans_eq ?_
      rw [integral_add (integrable_const (u : ℝ)) hsum_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_finsetSum _ fun t _ ↦
          integrable_finsetSum _ fun sOpt _ ↦ integrable_finsetSum _ fun s _ ↦ hind_int t sOpt s]
      refine congrArg ((u : ℝ) + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
      rw [integral_finsetSum _ fun sOpt _ ↦ integrable_finsetSum _ fun s _ ↦ hind_int t sOpt s]
      refine Finset.sum_congr rfl fun sOpt _ ↦ ?_
      rw [integral_finsetSum _ fun s _ ↦ hind_int t sOpt s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [ind]
      rw [integral_add ((integrable_const (1 : ℝ)).indicator (hE₁_meas t s))
        ((integrable_const (1 : ℝ)).indicator (hE₂_meas t sOpt))]
      simp [integral_indicator (hE₁_meas t s), integral_indicator (hE₂_meas t sOpt),
        measureReal_restrict_apply]
    have htail_sum : ∑ t ∈ Finset.Ico K T, ∑ sOpt ∈ Finset.Icc 1 t, ∑ s ∈ Finset.Icc u t,
        (P.real (E₁ t s) + P.real (E₂ t sOpt)) ≤ 2 :=
      calc ∑ t ∈ Finset.Ico K T, ∑ sOpt ∈ Finset.Icc 1 t, ∑ s ∈ Finset.Icc u t,
            (P.real (E₁ t s) + P.real (E₂ t sOpt))
          ≤ ∑ t ∈ Finset.Ico K T, ∑ sOpt ∈ Finset.Icc 1 t, ∑ s ∈ Finset.Icc u t,
              (2 * ((t : ℝ) + 1)⁻¹ ^ 4) := Finset.sum_le_sum fun t _ ↦
            Finset.sum_le_sum fun sOpt hsOpt ↦ Finset.sum_le_sum fun s hs ↦ by
              have hsOpt1 : 1 ≤ sOpt := (Finset.mem_Icc.mp hsOpt).1
              have hs1 : 1 ≤ s := hu1.trans (Finset.mem_Icc.mp hs).1
              have hbonus_nn : ∀ r, 0 ≤ bonus t r := fun _ ↦ by dsimp only [bonus]; positivity
              have hE₁_eq : E₁ t s = {ω | bonus t s ≤ empiricalMean (X i) s ω - μ i} := by
                ext ω; simp only [E₁, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
              have hE₂_eq : E₂ t sOpt =
                  {ω | bonus t sOpt ≤ μ iOpt - empiricalMean (X iOpt) sOpt ω} := by
                ext ω; simp only [E₂, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
              linarith [
                (hE₁_eq ▸ measureReal_empiricalMean_sub_ge_le (h_indep i) hσ hs1
                  (fun r _ ↦ h_subG i r) (hbonus_nn s)).trans_eq (exp_neg_four_log_div hs1 hσ),
                (hE₂_eq ▸ measureReal_sub_empiricalMean_ge_le (h_indep iOpt) hσ hsOpt1
                  (fun r _ ↦ h_subG iOpt r) (hbonus_nn sOpt)).trans_eq
                  (exp_neg_four_log_div hsOpt1 hσ)]
        _ ≤ ∑ t ∈ Finset.Ico K T, 2 * ((t : ℝ) + 1)⁻¹ ^ 2 := Finset.sum_le_sum fun t _ ↦ by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard1 : ((t + 1 - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by simp
            have hcard2 : ((t + 1 - u : ℕ) : ℝ) ≤ (t : ℝ) := by
              exact_mod_cast Nat.sub_le_sub_left hu1 (t + 1)
            have hprod : ((t + 1 - 1 : ℕ) : ℝ) * ((t + 1 - u : ℕ) : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (t + 1 - 1),
                Nat.cast_nonneg (α := ℝ) (t + 1 - u), Nat.cast_nonneg (α := ℝ) t]
            have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
            calc ((t + 1 - 1 : ℕ) : ℝ) * (((t + 1 - u : ℕ) : ℝ) * (2 * ((t : ℝ) + 1)⁻¹ ^ 4))
                ≤ ((t : ℝ) + 1) ^ 2 * (2 * ((t : ℝ) + 1)⁻¹ ^ 4) := by
                  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hprod (by positivity)
              _ = 2 * ((t : ℝ) + 1)⁻¹ ^ 2 := by field_simp
        _ = 2 * ∑ t ∈ Finset.Ico K T, ((t : ℝ) + 1)⁻¹ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (sum_Ico_inv_add_one_sq_le_one K T hK1) (by norm_num)
        _ = 2 := by ring
    linarith

/-- Specialization of `ucb1_expected_pullCount_le` to `(1 / 2)`-sub-Gaussian rewards (`[0, 1]`
bounded rewards via Hoeffding's lemma) for horizon `1 ≤ T`, yielding
`𝔼[N_i(T)] ≤ 8 * log T / Δ_i^2 + 4`. -/
theorem ucb1_expected_pullCount_le_half {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin K → ℕ → Ω → ℝ)
    (hX : ∀ i r, Measurable (X i r)) (μ : Fin K → ℝ) (h_indep : ∀ i, iIndepFun (X i) P)
    (h_subG : ∀ i r, HasSubgaussianMGF (fun ω ↦ X i r ω - μ i) ⟨(1 / 2) ^ 2, by norm_num⟩ P)
    {i : Fin K} (hi : 0 < suboptimalityGap μ i) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (armPullCount (fun t ↦ ucb1Arm X (1 / 2) t ω) T i : ℝ) ∂P ≤
      8 * Real.log (T : ℝ) / (suboptimalityGap μ i) ^ 2 + 4 :=
  (ucb1_expected_pullCount_le X hX μ (by norm_num : (0 : ℝ) < 1 / 2) h_indep h_subG hi hT).trans_eq
    (by ring)

/-- **UCB1 Instance-Dependent and Minimax Instance-Independent Regret Guarantees**: for
`σ`-sub-Gaussian rewards (`σ > 0`) and horizon `1 ≤ T`, `ucb1Arm` satisfies both:
1. the logarithmic instance-dependent bound
   `∑_{i : Δ_i > 0} (32 * σ^2 * log T / Δ_i + 4 * Δ_i)`, and
2. the minimax `O(σ √(K T log T))` bound
   `2 * σ * √(32 * K * T * log T) + 4 * K * Δ_max`. -/
theorem ucb1_gapDependent_and_gapFree_regret {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin K → ℕ → Ω → ℝ)
    (hX : ∀ i r, Measurable (X i r)) (μ : Fin K → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (h_indep : ∀ i, iIndepFun (X i) P)
    (h_subG : ∀ i r, HasSubgaussianMGF (fun ω ↦ X i r ω - μ i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {T : ℕ} (hT : 1 ≤ T) :
    (expectedStochasticRegret μ (ucb1Arm X σ) T P ≤
      ∑ i : Fin K, if 0 < suboptimalityGap μ i then
        32 * σ ^ 2 * Real.log (T : ℝ) / suboptimalityGap μ i + 4 * suboptimalityGap μ i
      else 0) ∧
    (expectedStochasticRegret μ (ucb1Arm X σ) T P ≤
      2 * σ * Real.sqrt (32 * (K : ℝ) * (T : ℝ) * Real.log (T : ℝ)) +
        4 * (K : ℝ) * (Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap μ))) := by
  classical
  have h_decomp := expectedStochasticRegret_eq_sum_gap_mul_expectedPullCount (P := P)
    μ (ucb1Arm X σ) T (measurable_ucb1Arm X hX σ)
  let EN : Fin K → ℝ := fun i ↦ ∫ ω, (armPullCount (fun t ↦ ucb1Arm X σ t ω) T i : ℝ) ∂P
  let instTerm : Fin K → ℝ :=
    fun i ↦ 32 * σ ^ 2 * Real.log (T : ℝ) / suboptimalityGap μ i + 4 * suboptimalityGap μ i
  have h_gap_pull : ∀ i : Fin K, 0 < suboptimalityGap μ i →
      suboptimalityGap μ i * EN i ≤ instTerm i := fun i hi ↦ by
    refine (mul_le_mul_of_nonneg_left
      (ucb1_expected_pullCount_le X hX μ hσ h_indep h_subG hi hT) hi.le).trans_eq ?_
    have hi_ne : suboptimalityGap μ i ≠ 0 := hi.ne'; dsimp only [instTerm]; field_simp
  have h_inst : expectedStochasticRegret μ (ucb1Arm X σ) T P ≤
      ∑ i : Fin K, if 0 < suboptimalityGap μ i then instTerm i else 0 := by
    rw [h_decomp]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : 0 < suboptimalityGap μ i
    · simp [hi, EN, h_gap_pull i hi]
    · simp [le_antisymm (not_lt.mp hi) (suboptimalityGap_nonneg μ i)]
  refine ⟨h_inst, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hT)
  set Δ₀ : ℝ := σ * Real.sqrt (32 * (K : ℝ) * Real.log (T : ℝ) / (T : ℝ))
  have hΔ₀_nn : 0 ≤ Δ₀ := by positivity
  set Δ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap μ)
  have hΔ_max_nn : 0 ≤ Δ_max :=
    (suboptimalityGap_nonneg μ ⟨0, NeZero.pos K⟩).trans (Finset.le_sup' _ (Finset.mem_univ _))
  let B := σ * Real.sqrt (32 * (K : ℝ) * (T : ℝ) * Real.log (T : ℝ))
  have hΔ₀T : Δ₀ * (T : ℝ) = B :=
    calc Δ₀ * (T : ℝ) = σ * (Real.sqrt (32 * (K : ℝ) * Real.log (T : ℝ) / (T : ℝ)) *
            Real.sqrt ((T : ℝ) ^ 2)) := by dsimp only [Δ₀]; rw [Real.sqrt_sq hT_pos.le]; ring
      _ = B := by dsimp only [B]; rw [← Real.sqrt_mul (by positivity)]; congr 2; field_simp
  have hsplit : expectedStochasticRegret μ (ucb1Arm X σ) T P ≤
      (∑ i : Fin K, if suboptimalityGap μ i ≤ Δ₀ then suboptimalityGap μ i * EN i else 0) +
      (∑ i : Fin K, if Δ₀ < suboptimalityGap μ i then instTerm i else 0) := by
    rw [h_decomp, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hle : suboptimalityGap μ i ≤ Δ₀
    · simp [EN, hle, not_lt.mpr hle]
    · have hlt : Δ₀ < suboptimalityGap μ i := lt_of_not_ge hle
      simp only [hle, hlt, ↓reduceIte, zero_add]; exact h_gap_pull i (lt_of_le_of_lt hΔ₀_nn hlt)
  have hsmall :
      (∑ i : Fin K, if suboptimalityGap μ i ≤ Δ₀ then suboptimalityGap μ i * EN i else 0) ≤ B := by
    have hpull_nn : ∀ i : Fin K, 0 ≤ EN i := fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
    calc (∑ i : Fin K, if suboptimalityGap μ i ≤ Δ₀ then suboptimalityGap μ i * EN i else 0)
        ≤ ∑ i : Fin K, Δ₀ * EN i := Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hle
          · exact mul_le_mul_of_nonneg_right hle (hpull_nn i)
          · exact mul_nonneg hΔ₀_nn (hpull_nn i)
      _ = Δ₀ * ∫ ω, ∑ i : Fin K, (armPullCount (fun t ↦ ucb1Arm X σ t ω) T i : ℝ) ∂P := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦
            integrable_natCast_armPullCount (P := P) (ucb1Arm X σ) (measurable_ucb1Arm X hX σ) T i]
      _ = Δ₀ * (T : ℝ) := by
          rw [show (fun ω ↦ ∑ i : Fin K, (armPullCount (fun t ↦ ucb1Arm X σ t ω) T i : ℝ)) =
            fun _ ↦ (T : ℝ) from funext fun ω ↦ by
              exact_mod_cast sum_armPullCount_eq (fun t ↦ ucb1Arm X σ t ω) T,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = B := hΔ₀T
  have hlarge : (∑ i : Fin K, if Δ₀ < suboptimalityGap μ i then instTerm i else 0) ≤
      B + 4 * (K : ℝ) * Δ_max :=
    calc (∑ i : Fin K, if Δ₀ < suboptimalityGap μ i then instTerm i else 0)
        ≤ ∑ _ : Fin K, (B / (K : ℝ) + 4 * Δ_max) := Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hlt
          · by_cases hT1_eq : T = 1
            · subst hT1_eq; simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, zero_add,
                Real.sqrt_zero, instTerm, B]
              linarith [Finset.le_sup' (suboptimalityGap μ) (Finset.mem_univ i)]
            · have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
              have hΔ₀_pos : 0 < Δ₀ := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
              have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤
                32 * σ ^ 2 * Real.log (T : ℝ)) hΔ₀_pos hlt.le
              have hΔ₀_sq : Δ₀ ^ 2 = 32 * σ ^ 2 * (K : ℝ) * Real.log (T : ℝ) / (T : ℝ) := by
                dsimp only [Δ₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
              have hterm1 : 32 * σ ^ 2 * Real.log (T : ℝ) / Δ₀ = B / (K : ℝ) := by
                rw [← hΔ₀T, div_eq_div_iff hΔ₀_pos.ne' hK_pos.ne']
                have : 32 * σ ^ 2 * Real.log (T : ℝ) * (K : ℝ) = Δ₀ ^ 2 * (T : ℝ) := by
                  rw [hΔ₀_sq]; field_simp
                rw [this]; ring
              dsimp only [instTerm]
              linarith [Finset.le_sup' (suboptimalityGap μ) (Finset.mem_univ i)]
          · positivity
      _ = B + 4 * (K : ℝ) * Δ_max := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  dsimp only [B] at hsmall hlarge; linarith

end UCB1

/-! ### 4. Adversarial Multi-Armed Bandits & EXP3 Regret Bound -/

section EXP3

/-- EXP3 arm-selection distribution `(1 - γ) * (w_i / ∑_j w_j) + γ / K`. -/
noncomputable def exp3Prob {K : ℕ} (w : Fin K → ℝ) (γ : ℝ) (i : Fin K) : ℝ :=
  (1 - γ) * (w i / ∑ j : Fin K, w j) + γ / (K : ℝ)

/-- Definitional unfolding of `exp3Prob`. -/
theorem exp3Prob_def {K : ℕ} (w : Fin K → ℝ) (γ : ℝ) (i : Fin K) :
    exp3Prob w γ i = (1 - γ) * (w i / ∑ j : Fin K, w j) + γ / (K : ℝ) := by rfl

/-- Applied simplification for `exp3Prob`. -/
@[simp] theorem exp3Prob_apply {K : ℕ} (w : Fin K → ℝ) (γ : ℝ) (i : Fin K) :
    exp3Prob w γ i = (1 - γ) * (w i / ∑ j : Fin K, w j) + γ / (K : ℝ) := by rfl

/-- Every EXP3 arm probability is nonnegative when `γ ∈ [0, 1]` and weights `w` are nonnegative. -/
theorem exp3Prob_nonneg {K : ℕ} {w : Fin K → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw : ∀ j : Fin K, 0 ≤ w j) (i : Fin K) : 0 ≤ exp3Prob w γ i :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hγ1)
    (div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hw j))) (div_nonneg hγ0 (Nat.cast_nonneg K))

/-- The EXP3 probabilities over `Fin K` sum to `1` whenever `[NeZero K]` and `∑ j, w j ≠ 0`. -/
theorem sum_exp3Prob_eq_one {K : ℕ} [NeZero K] {w : Fin K → ℝ} (hw : ∑ j : Fin K, w j ≠ 0)
    (γ : ℝ) : ∑ i : Fin K, exp3Prob w γ i = 1 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp only [exp3Prob, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_self hw, mul_one, mul_div_cancel_left₀ γ hK_ne]; ring

/-- When `0 ≤ γ < 1` and all weights `w j > 0`, every EXP3 arm probability is strictly positive. -/
theorem exp3Prob_pos_of_pos {K : ℕ} [NeZero K] {w : Fin K → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ j : Fin K, 0 < w j) (i : Fin K) : 0 < exp3Prob w γ i :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hγ1)
    (div_pos (hw i) (Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty)))
    (div_nonneg hγ0 (Nat.cast_nonneg K))

/-- When `0 < γ ≤ 1` and `w j ≥ 0`, every EXP3 arm probability is strictly positive (`≥ γ / K`). -/
theorem exp3Prob_pos_of_gamma_pos {K : ℕ} [NeZero K] {w : Fin K → ℝ} {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hw : ∀ j : Fin K, 0 ≤ w j) (i : Fin K) : 0 < exp3Prob w γ i :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hγ1)
    (div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hw j)))
    (div_pos hγ0 (Nat.cast_pos.mpr (NeZero.pos K)))

/-- Importance-weighted loss estimator `ℓ̂_{a, i} = ℓ_a / p_a` if `a = i` and `0` otherwise. -/
noncomputable def exp3ImportanceWeightedLoss {K : ℕ} (p ℓ : Fin K → ℝ) (a i : Fin K) : ℝ :=
  if a = i then ℓ a / p a else 0

/-- Definitional unfolding of `exp3ImportanceWeightedLoss`. -/
theorem exp3ImportanceWeightedLoss_def {K : ℕ} (p ℓ : Fin K → ℝ) (a i : Fin K) :
    exp3ImportanceWeightedLoss p ℓ a i = if a = i then ℓ a / p a else 0 := by rfl

/-- Applied simplification for `exp3ImportanceWeightedLoss`. -/
@[simp] theorem exp3ImportanceWeightedLoss_apply {K : ℕ} (p ℓ : Fin K → ℝ) (a i : Fin K) :
    exp3ImportanceWeightedLoss p ℓ a i = if a = i then ℓ a / p a else 0 := by rfl

/-- Diagonal evaluation `exp3ImportanceWeightedLoss p ℓ i i = ℓ i / p i`. -/
theorem exp3ImportanceWeightedLoss_self {K : ℕ} (p ℓ : Fin K → ℝ) (i : Fin K) :
    exp3ImportanceWeightedLoss p ℓ i i = ℓ i / p i := by simp

/-- Off-diagonal evaluation `exp3ImportanceWeightedLoss p ℓ a i = 0` for `a ≠ i`. -/
theorem exp3ImportanceWeightedLoss_ne {K : ℕ} (p ℓ : Fin K → ℝ) {a i : Fin K} (h : a ≠ i) :
    exp3ImportanceWeightedLoss p ℓ a i = 0 := by simp [h]

/-- **Unbiasedness of EXP3 Importance-Weighted Loss**: `∑_a p_a * ℓ̂_{a, i} = ℓ_i` whenever
`p_i ≠ 0`. -/
theorem exp3_iw_unbiased {K : ℕ} (p ℓ : Fin K → ℝ) {i : Fin K} (hp : p i ≠ 0) :
    ∑ a : Fin K, p a * exp3ImportanceWeightedLoss p ℓ a i = ℓ i := by
  simp only [exp3ImportanceWeightedLoss, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; exact mul_div_cancel₀ (ℓ i) hp

/-- **Second-Moment Upper Bound for EXP3 Importance-Weighted Loss**: for `0 < p_i` and
`ℓ_i ∈ [0, 1]`, `∑_a p_a * ℓ̂_{a, i}^2 ≤ 1 / p_i`. -/
theorem exp3_iw_secondMoment_le {K : ℕ} (p ℓ : Fin K → ℝ) {i : Fin K} (hp : 0 < p i)
    (hℓ : ℓ i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ a : Fin K, p a * (exp3ImportanceWeightedLoss p ℓ a i) ^ 2 ≤ 1 / p i := by
  simp only [exp3ImportanceWeightedLoss, ite_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show p i * (ℓ i / p i) ^ 2 = (ℓ i) ^ 2 / p i by have := hp.ne'; field_simp]
  exact div_le_div_of_nonneg_right (by nlinarith [hℓ.1, hℓ.2]) hp.le

/-- Expected probability-weighted sum of squared importance-weighted losses over all `K` arms is
at most `K` whenever `ℓ_a ∈ [0, 1]` and `p_a > 0`. -/
theorem sum_exp3_iw_weighted_secondMoment_le {K : ℕ} (p ℓ : Fin K → ℝ) (hp : ∀ a : Fin K, 0 < p a)
    (hℓ : ∀ a : Fin K, ℓ a ∈ Set.Icc (0 : ℝ) 1) :
    ∑ a : Fin K, p a * ∑ i : Fin K, p i * (exp3ImportanceWeightedLoss p ℓ a i) ^ 2 ≤ (K : ℝ) :=
  calc ∑ a : Fin K, p a * ∑ i : Fin K, p i * (exp3ImportanceWeightedLoss p ℓ a i) ^ 2
      = ∑ i : Fin K, p i * ∑ a : Fin K, p a * (exp3ImportanceWeightedLoss p ℓ a i) ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Fin K, p i * (1 / p i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (exp3_iw_secondMoment_le p ℓ (hp i) (hℓ i)) (hp i).le
    _ = ∑ _ : Fin K, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ mul_one_div_cancel (hp i).ne'
    _ = (K : ℝ) := by simp

/-- Multiplicative exponential weight update `w'_i = w_i * exp(-η * ℓ̂_i)`. -/
noncomputable def exp3WeightUpdate {K : ℕ} (η : ℝ) (w ℓHat : Fin K → ℝ) (i : Fin K) : ℝ :=
  w i * Real.exp (-η * ℓHat i)

/-- Definitional unfolding of `exp3WeightUpdate`. -/
theorem exp3WeightUpdate_def {K : ℕ} (η : ℝ) (w ℓHat : Fin K → ℝ) (i : Fin K) :
    exp3WeightUpdate η w ℓHat i = w i * Real.exp (-η * ℓHat i) := by rfl

/-- Elementary quadratic upper bound `exp (-x) ≤ 1 - x + x^2 / 2` valid for all `x ≥ 0`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hprod : 1 ≤ Real.exp x * (1 - x + x ^ 2 / 2) :=
    (by nlinarith [sq_nonneg (x ^ 2)] : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2)).trans
      (mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hx) (by nlinarith))
  rw [Real.exp_neg]; have hexp_pos := Real.exp_pos x
  calc (Real.exp x)⁻¹ = (Real.exp x)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Real.exp x)⁻¹ * (Real.exp x * (1 - x + x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hexp_pos.le)
    _ = 1 - x + x ^ 2 / 2 := inv_mul_cancel_left₀ hexp_pos.ne' _

/-- Recursive EXP3 weight table `w_{t, i}` initialized at `w_{0, i} = 1`. -/
noncomputable def exp3Weights {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ) :
    ℕ → (ℕ → Fin K) → Fin K → ℝ
  | 0, _, _ => 1
  | t + 1, a, i =>
    exp3WeightUpdate η (exp3Weights ℓ η γ t a)
      (exp3ImportanceWeightedLoss (exp3Prob (exp3Weights ℓ η γ t a) γ) (ℓ t) (a t)) i

/-- Definitional unfolding of `exp3Weights`. -/
theorem exp3Weights_def {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ) (t : ℕ)
    (a : ℕ → Fin K) (i : Fin K) : exp3Weights ℓ η γ t a i = match t with
      | 0 => 1
      | t + 1 => exp3WeightUpdate η (exp3Weights ℓ η γ t a)
          (exp3ImportanceWeightedLoss (exp3Prob (exp3Weights ℓ η γ t a) γ) (ℓ t) (a t)) i := by
  cases t <;> rfl

/-- Initial EXP3 weights equal `1`. -/
@[simp] theorem exp3Weights_zero {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (a : ℕ → Fin K) (i : Fin K) : exp3Weights ℓ η γ 0 a i = 1 := by rfl

/-- One-step multiplicative update recurrence for `exp3Weights`. -/
@[simp] theorem exp3Weights_succ {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ) (t : ℕ)
    (a : ℕ → Fin K) (i : Fin K) :
    exp3Weights ℓ η γ (t + 1) a i = exp3WeightUpdate η (exp3Weights ℓ η γ t a)
      (exp3ImportanceWeightedLoss (exp3Prob (exp3Weights ℓ η γ t a) γ) (ℓ t) (a t)) i := by rfl

/-- Every EXP3 weight is strictly positive. -/
theorem exp3Weights_pos {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (t : ℕ) (a : ℕ → Fin K) (i : Fin K) : 0 < exp3Weights ℓ η γ t a i := by
  induction t with
  | zero => simp
  | succ _ ih => simp only [exp3Weights_succ, exp3WeightUpdate]; exact mul_pos ih (Real.exp_pos _)

/-- Closed-form exponential formula for `exp3Weights` in terms of cumulative estimated loss. -/
theorem exp3Weights_eq_exp_neg_sum {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (t : ℕ) (a : ℕ → Fin K) (i : Fin K) :
    exp3Weights ℓ η γ t a i = Real.exp (-η * ∑ r ∈ Finset.range t,
      exp3ImportanceWeightedLoss (exp3Prob (exp3Weights ℓ η γ r a) γ) (ℓ r) (a r) i) := by
  induction t with
  | zero => simp
  | succ _ ih =>
    simp only [exp3Weights_succ, exp3WeightUpdate, ih, Finset.sum_range_succ, mul_add, Real.exp_add]

private theorem exp3Weights_congr {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    {t : ℕ} {a₁ a₂ : ℕ → Fin K} (h : ∀ r < t, a₁ r = a₂ r) :
    exp3Weights ℓ η γ t a₁ = exp3Weights ℓ η γ t a₂ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun r hr ↦ h r (Nat.lt_succ_of_lt hr)
    funext i; simp only [exp3Weights_succ, ih', h t (Nat.lt_succ_self t)]

private def extendFinTraj {K : ℕ} [NeZero K] (T : ℕ) (τ : Fin T → Fin K) (t : ℕ) : Fin K :=
  if ht : t < T then τ ⟨t, ht⟩ else ⟨0, NeZero.pos K⟩

private theorem extendFinTraj_snoc_lt {K : ℕ} [NeZero K] {T : ℕ} (σ : Fin T → Fin K)
    (a : Fin K) {r : ℕ} (hr : r < T) :
    extendFinTraj (T + 1) (Fin.snoc σ a) r = extendFinTraj T σ r := by
  simp only [extendFinTraj, hr, Nat.lt_succ_of_lt hr, ↓reduceDIte]
  exact Fin.snoc_castSucc (α := fun _ ↦ Fin K) a σ ⟨r, hr⟩

private theorem extendFinTraj_succ_lt {K : ℕ} [NeZero K] {T : ℕ} (τ : Fin (T + 1) → Fin K)
    {r : ℕ} (hr : r < T) : extendFinTraj (T + 1) τ r = extendFinTraj T (Fin.init τ) r := by
  conv_lhs => rw [← Fin.snoc_init_self τ]
  exact extendFinTraj_snoc_lt (Fin.init τ) (τ (Fin.last T)) hr

private theorem exp3Weights_extendFinTraj_succ {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ)
    (η γ : ℝ) {T t : ℕ} (ht : t ≤ T) (τ : Fin (T + 1) → Fin K) :
    exp3Weights ℓ η γ t (extendFinTraj (T + 1) τ) =
      exp3Weights ℓ η γ t (extendFinTraj T (Fin.init τ)) :=
  exp3Weights_congr (t := t) ℓ η γ fun _ hr ↦ extendFinTraj_succ_lt τ (hr.trans_le ht)

/-- Exact probability of a finite `T`-round arm trajectory `τ : Fin T → Fin K` under EXP3. -/
noncomputable def exp3TrajProb {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ) (T : ℕ)
    (τ : Fin T → Fin K) : ℝ :=
  ∏ t : Fin T, exp3Prob (exp3Weights ℓ η γ t.1 (extendFinTraj T τ)) γ (τ t)

/-- Definitional unfolding of `exp3TrajProb`. -/
theorem exp3TrajProb_def {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ) (T : ℕ)
    (τ : Fin T → Fin K) : exp3TrajProb ℓ η γ T τ = ∏ t : Fin T, exp3Prob
      (exp3Weights ℓ η γ t.1 (fun r ↦ if hr : r < T then τ ⟨r, hr⟩ else ⟨0, NeZero.pos K⟩))
      γ (τ t) := by rfl

/-- The empty trajectory (`T = 0`) has EXP3 probability `1`. -/
@[simp] theorem exp3TrajProb_zero {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (τ : Fin 0 → Fin K) : exp3TrajProb ℓ η γ 0 τ = 1 := by simp [exp3TrajProb]

/-- One-step factorization of `exp3TrajProb` upon appending arm `a` to a `T`-round prefix `σ`. -/
theorem exp3TrajProb_snoc {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (T : ℕ) (σ : Fin T → Fin K) (a : Fin K) :
    exp3TrajProb ℓ η γ (T + 1) (Fin.snoc σ a) = exp3TrajProb ℓ η γ T σ * exp3Prob
      (exp3Weights ℓ η γ T (fun r ↦ if hr : r < T then σ ⟨r, hr⟩ else ⟨0, NeZero.pos K⟩)) γ a := by
  simp only [exp3TrajProb, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  congr 1
  · exact Finset.prod_congr rfl fun t _ ↦ by
      rw [exp3Weights_congr (t := t.1) ℓ η γ fun _ hr ↦ extendFinTraj_snoc_lt σ a (hr.trans t.2)]
  · rw [exp3Weights_congr (t := T) ℓ η γ fun _ hr ↦ extendFinTraj_snoc_lt σ a hr]; rfl

/-- Every EXP3 trajectory probability is nonnegative when `γ ∈ [0, 1]`. -/
theorem exp3TrajProb_nonneg {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η : ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : ℕ) (τ : Fin T → Fin K) :
    0 ≤ exp3TrajProb ℓ η γ T τ :=
  Finset.prod_nonneg fun t _ ↦
    exp3Prob_nonneg hγ0 hγ1 (fun j ↦ (exp3Weights_pos ℓ η γ t.1 _ j).le) (τ t)

private theorem sum_exp3TrajProb_snoc {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (T : ℕ) (F : (Fin T → Fin K) → Fin K → ℝ) :
    (∑ τ : Fin (T + 1) → Fin K,
      exp3TrajProb ℓ η γ (T + 1) τ * F (Fin.init τ) (τ (Fin.last T))) =
    ∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ *
      ∑ a : Fin K, exp3Prob (exp3Weights ℓ η γ T (extendFinTraj T σ)) γ a * F σ a := by
  let e := Fin.snocEquiv (fun _ : Fin (T + 1) ↦ Fin K)
  rw [← Fintype.sum_equiv e _
    (fun τ ↦ exp3TrajProb ℓ η γ (T + 1) τ * F (Fin.init τ) (τ (Fin.last T))) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have he : e (a, σ) = Fin.snoc σ a := rfl
  simp only [he, exp3TrajProb_snoc, Fin.init_snoc, Fin.snoc_last]; rw [mul_assoc]; rfl

/-- The EXP3 trajectory probabilities over all `T`-round trajectories sum to `1`. -/
@[simp] theorem sum_exp3TrajProb_eq_one {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (T : ℕ) : ∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ = 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 := sum_exp3TrajProb_snoc ℓ η γ T (fun _ _ ↦ (1 : ℝ))
    simp only [mul_one] at h1; rw [h1]
    simp_rw [fun σ ↦ sum_exp3Prob_eq_one
      (Finset.sum_pos (fun j _ ↦ exp3Weights_pos ℓ η γ T (extendFinTraj T σ) j)
        Finset.univ_nonempty).ne' γ, mul_one]; exact ih

private theorem sum_exp3TrajProb_init {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (T : ℕ) (f : (Fin T → Fin K) → ℝ) :
    (∑ τ : Fin (T + 1) → Fin K, exp3TrajProb ℓ η γ (T + 1) τ * f (Fin.init τ)) =
      ∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ * f σ := by
  rw [sum_exp3TrajProb_snoc ℓ η γ T (fun σ _ ↦ f σ)]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [← Finset.sum_mul, sum_exp3Prob_eq_one
      (Finset.sum_pos (fun j _ ↦ exp3Weights_pos ℓ η γ T (extendFinTraj T σ) j)
        Finset.univ_nonempty).ne' γ, one_mul]

/-- Expected cumulative regret of EXP3 after `T` rounds against the best fixed arm in hindsight. -/
noncomputable def exp3ExpectedRegret {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ)
    (T : ℕ) : ℝ :=
  (∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ * ∑ t : Fin T, ℓ t.1 (τ t)) -
    Finset.univ.inf' Finset.univ_nonempty fun i : Fin K ↦ ∑ t ∈ Finset.range T, ℓ t i

/-- Definitional unfolding of `exp3ExpectedRegret`. -/
theorem exp3ExpectedRegret_def {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ) (η γ : ℝ) (T : ℕ) :
    exp3ExpectedRegret ℓ η γ T =
      (∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ * ∑ t : Fin T, ℓ t.1 (τ t)) -
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin K ↦ ∑ t ∈ Finset.range T, ℓ t i := by rfl

private theorem exp3_one_step_potential_bound {K : ℕ} [NeZero K] (w ℓ_t : Fin K → ℝ)
    {η γ : ℝ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i : Fin K, 0 < w i) (hℓ : ∀ i : Fin K, ℓ_t i ∈ Set.Icc (0 : ℝ) 1) :
    (1 - γ) * ∑ a : Fin K, exp3Prob w γ a *
        Real.log ((∑ i : Fin K, exp3WeightUpdate η w
          (exp3ImportanceWeightedLoss (exp3Prob w γ) ℓ_t a) i) / ∑ j : Fin K, w j) ≤
      -η * ((∑ a : Fin K, exp3Prob w γ a * ℓ_t a) - γ) + (η ^ 2 / 2) * (K : ℝ) := by
  let p := exp3Prob w γ; let Φ := ∑ j : Fin K, w j; let IW := exp3ImportanceWeightedLoss p ℓ_t
  let Φ' : Fin K → ℝ := fun a ↦ ∑ i : Fin K, exp3WeightUpdate η w (IW a) i
  have hp_pos : ∀ i : Fin K, 0 < p i := fun i ↦ exp3Prob_pos_of_pos hγ0 hγ1 hw i
  have hΦ_pos : 0 < Φ := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have h1_eq : (1 : ℝ) = ∑ i : Fin K, w i / Φ := by rw [← Finset.sum_div, div_self hΦ_pos.ne']
  have hstep_a : ∀ a : Fin K, (1 - γ) * Real.log (Φ' a / Φ) ≤
      -η * (ℓ_t a - (γ / (K : ℝ)) * ∑ i : Fin K, IW a i) +
        (η ^ 2 / 2) * ∑ i : Fin K, p i * (IW a i) ^ 2 := fun a ↦ by
    have hℓHat_nn : ∀ i : Fin K, 0 ≤ IW a i := fun _ ↦ by
      dsimp only [IW, exp3ImportanceWeightedLoss]; split_ifs
      exacts [div_nonneg (hℓ a).1 (hp_pos a).le, le_rfl]
    have hΦ'_pos : 0 < Φ' a :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hΦ'_pos hΦ_pos)
    have hterm : ∀ i : Fin K, exp3WeightUpdate η w (IW a) i ≤
        w i - η * (w i * IW a i) + (η ^ 2 / 2) * (w i * (IW a i) ^ 2) := fun i ↦ by
      dsimp only [exp3WeightUpdate]; rw [neg_mul]
      calc w i * Real.exp (-(η * IW a i))
          ≤ w i * (1 - η * IW a i + (η * IW a i) ^ 2 / 2) := mul_le_mul_of_nonneg_left
            (exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hη.le (hℓHat_nn i))) (hw i).le
        _ = w i - η * (w i * IW a i) + (η ^ 2 / 2) * (w i * (IW a i) ^ 2) := by ring
    have hquad_sum : Φ' a / Φ - 1 ≤ -η * ∑ i : Fin K, (w i / Φ) * IW a i +
        (η ^ 2 / 2) * ∑ i : Fin K, (w i / Φ) * (IW a i) ^ 2 :=
      calc Φ' a / Φ - 1 = ∑ i : Fin K, (exp3WeightUpdate η w (IW a) i / Φ - w i / Φ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← h1_eq]
        _ ≤ ∑ i : Fin K, (-η * ((w i / Φ) * IW a i) + (η ^ 2 / 2) * ((w i / Φ) * (IW a i) ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ by
              have := div_le_div_of_nonneg_right (hterm i) hΦ_pos.le
              linarith [show (w i - η * (w i * IW a i) + (η ^ 2 / 2) * (w i * (IW a i) ^ 2)) / Φ -
                w i / Φ = -η * ((w i / Φ) * IW a i) + (η ^ 2 / 2) * ((w i / Φ) * (IW a i) ^ 2)
                by ring]
        _ = -η * ∑ i : Fin K, (w i / Φ) * IW a i +
              (η ^ 2 / 2) * ∑ i : Fin K, (w i / Φ) * (IW a i) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrel : ∀ i : Fin K, (1 - γ) * (w i / Φ) = p i - γ / (K : ℝ) := fun i ↦ by
      dsimp only [p, exp3Prob, Φ]; ring
    have hlin_rel : (1 - γ) * ∑ i : Fin K, (w i / Φ) * IW a i =
        ℓ_t a - (γ / (K : ℝ)) * ∑ i : Fin K, IW a i :=
      calc (1 - γ) * ∑ i : Fin K, (w i / Φ) * IW a i
          = ∑ i : Fin K, (p i - γ / (K : ℝ)) * IW a i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hrel i]
        _ = (∑ i : Fin K, p i * IW a i) - (γ / (K : ℝ)) * ∑ i : Fin K, IW a i := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ℓ_t a - (γ / (K : ℝ)) * ∑ i : Fin K, IW a i := by
            congr 1; simp only [IW, exp3ImportanceWeightedLoss, mul_ite, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            exact mul_div_cancel₀ (ℓ_t a) (hp_pos a).ne'
    have hsq_rel : (1 - γ) * ∑ i : Fin K, (w i / Φ) * (IW a i) ^ 2 ≤
        ∑ i : Fin K, p i * (IW a i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (by rw [hrel i]; linarith [div_nonneg hγ0 hK_pos.le]) (sq_nonneg _)
    calc (1 - γ) * Real.log (Φ' a / Φ)
        ≤ (1 - γ) * (-η * ∑ i : Fin K, (w i / Φ) * IW a i +
            (η ^ 2 / 2) * ∑ i : Fin K, (w i / Φ) * (IW a i) ^ 2) :=
          mul_le_mul_of_nonneg_left (hlog_le.trans hquad_sum) h1γ_pos.le
      _ = -η * ((1 - γ) * ∑ i : Fin K, (w i / Φ) * IW a i) +
            (η ^ 2 / 2) * ((1 - γ) * ∑ i : Fin K, (w i / Φ) * (IW a i) ^ 2) := by ring
      _ ≤ -η * (ℓ_t a - (γ / (K : ℝ)) * ∑ i : Fin K, IW a i) +
            (η ^ 2 / 2) * ∑ i : Fin K, p i * (IW a i) ^ 2 := by rw [hlin_rel]; gcongr
  have hexp_sum :
      ∑ a : Fin K, p a * (-η * (ℓ_t a - (γ / (K : ℝ)) * ∑ i : Fin K, IW a i) +
        (η ^ 2 / 2) * ∑ i : Fin K, p i * (IW a i) ^ 2) =
      -η * ((∑ a : Fin K, p a * ℓ_t a) - (γ / (K : ℝ)) * ∑ i : Fin K, ∑ a : Fin K, p a * IW a i) +
        (η ^ 2 / 2) * ∑ a : Fin K, p a * ∑ i : Fin K, p i * (IW a i) ^ 2 := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (1 - γ) * ∑ a : Fin K, p a * Real.log (Φ' a / Φ)
      = ∑ a : Fin K, p a * ((1 - γ) * Real.log (Φ' a / Φ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ a : Fin K, p a * (-η * (ℓ_t a - (γ / (K : ℝ)) * ∑ i : Fin K, IW a i) +
          (η ^ 2 / 2) * ∑ i : Fin K, p i * (IW a i) ^ 2) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hstep_a a) (hp_pos a).le
    _ = -η * ((∑ a : Fin K, p a * ℓ_t a) -
          (γ / (K : ℝ)) * ∑ i : Fin K, ∑ a : Fin K, p a * IW a i) +
          (η ^ 2 / 2) * ∑ a : Fin K, p a * ∑ i : Fin K, p i * (IW a i) ^ 2 := hexp_sum
    _ ≤ -η * ((∑ a : Fin K, p a * ℓ_t a) - γ) + (η ^ 2 / 2) * (K : ℝ) := by
        have hunb : ∑ i : Fin K, ∑ a : Fin K, p a * IW a i ≤ (K : ℝ) :=
          calc ∑ i : Fin K, ∑ a : Fin K, p a * IW a i = ∑ i : Fin K, ℓ_t i :=
                Finset.sum_congr rfl fun i _ ↦ exp3_iw_unbiased p ℓ_t (hp_pos i).ne'
            _ ≤ ∑ _ : Fin K, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hℓ i).2
            _ = (K : ℝ) := by simp
        have hγ_bound : (γ / (K : ℝ)) * ∑ i : Fin K, ∑ a : Fin K, p a * IW a i ≤ γ :=
          (mul_le_mul_of_nonneg_left hunb (div_nonneg hγ0 hK_pos.le)).trans_eq
            (div_mul_cancel₀ γ hK_pos.ne')
        nlinarith [sum_exp3_iw_weighted_secondMoment_le p ℓ_t hp_pos hℓ]

private theorem exp3_potential_induction {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ)
    {η γ : ℝ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (T : ℕ)
    (hℓ : ∀ t < T, ∀ i : Fin K, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    (1 - γ) * ((∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ *
        Real.log (∑ i : Fin K, exp3Weights ℓ η γ T (extendFinTraj T τ) i)) - Real.log (K : ℝ)) ≤
      -η * ((∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ * ∑ t : Fin T, ℓ t.1 (τ t)) -
        γ * (T : ℝ)) + (η ^ 2 / 2) * (T : ℝ) * (K : ℝ) := by
  induction T with
  | zero => simp [exp3TrajProb, exp3Weights]
  | succ T ih =>
    have ih' := ih fun t ht i ↦ hℓ t (Nat.lt_succ_of_lt ht) i
    let wT : (Fin T → Fin K) → Fin K → ℝ := fun σ ↦ exp3Weights ℓ η γ T (extendFinTraj T σ)
    let pT : (Fin T → Fin K) → Fin K → ℝ := fun σ ↦ exp3Prob (wT σ) γ
    let Φ : (Fin T → Fin K) → ℝ := fun σ ↦ ∑ i : Fin K, wT σ i
    let Φ' : (Fin T → Fin K) → Fin K → ℝ :=
      fun σ a ↦ ∑ i : Fin K, exp3WeightUpdate η (wT σ) (exp3ImportanceWeightedLoss (pT σ) (ℓ T) a) i
    have hΦ_pos : ∀ σ, 0 < Φ σ := fun _ ↦
      Finset.sum_pos (fun i _ ↦ exp3Weights_pos ℓ η γ T _ i) Finset.univ_nonempty
    have hlog_split :
        (∑ τ : Fin (T + 1) → Fin K, exp3TrajProb ℓ η γ (T + 1) τ *
          Real.log (∑ i : Fin K, exp3Weights ℓ η γ (T + 1) (extendFinTraj (T + 1) τ) i)) =
        (∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ * Real.log (Φ σ)) +
          ∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ *
            ∑ a : Fin K, pT σ a * Real.log (Φ' σ a / Φ σ) := by
      have harg_eq :
          (∑ τ : Fin (T + 1) → Fin K, exp3TrajProb ℓ η γ (T + 1) τ *
            Real.log (∑ i : Fin K, exp3Weights ℓ η γ (T + 1) (extendFinTraj (T + 1) τ) i)) =
          ∑ τ : Fin (T + 1) → Fin K, exp3TrajProb ℓ η γ (T + 1) τ *
            Real.log (Φ' (Fin.init τ) (τ (Fin.last T))) := Finset.sum_congr rfl fun τ _ ↦ by
        congr 2; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        have ha : extendFinTraj (T + 1) τ T = τ (Fin.last T) := by
          simp only [extendFinTraj, Nat.lt_succ_self, ↓reduceDIte]; rfl
        simp only [exp3Weights, exp3Weights_extendFinTraj_succ ℓ η γ le_rfl τ, ha, wT, pT]
      rw [harg_eq, sum_exp3TrajProb_snoc ℓ η γ T (fun σ a ↦ Real.log (Φ' σ a)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← mul_add]; congr 1
      have hp_sum : ∑ a : Fin K, pT σ a = 1 := sum_exp3Prob_eq_one (hΦ_pos σ).ne' γ
      have hsplit_a : ∀ a : Fin K, pT σ a * Real.log (Φ' σ a) =
          pT σ a * Real.log (Φ σ) + pT σ a * Real.log (Φ' σ a / Φ σ) := fun a ↦ by
        have hnum_pos : 0 < Φ' σ a := Finset.sum_pos
          (fun i _ ↦ mul_pos (exp3Weights_pos ℓ η γ T _ i) (Real.exp_pos _)) Finset.univ_nonempty
        rw [Real.log_div hnum_pos.ne' (hΦ_pos σ).ne']; ring
      dsimp only [pT, wT] at hsplit_a hp_sum ⊢
      simp_rw [hsplit_a, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    have hloss_split :
        (∑ τ : Fin (T + 1) → Fin K, exp3TrajProb ℓ η γ (T + 1) τ * ∑ t : Fin (T + 1), ℓ t.1 (τ t)) =
        (∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ * ∑ t : Fin T, ℓ t.1 (σ t)) +
          ∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ * ∑ a : Fin K, pT σ a * ℓ T a := by
      have h1 :
          (∑ τ : Fin (T + 1) → Fin K,
            exp3TrajProb ℓ η γ (T + 1) τ * ∑ t : Fin (T + 1), ℓ t.1 (τ t)) =
          (∑ τ : Fin (T + 1) → Fin K,
            exp3TrajProb ℓ η γ (T + 1) τ * ∑ t : Fin T, ℓ t.1 (Fin.init τ t)) +
          ∑ τ : Fin (T + 1) → Fin K, exp3TrajProb ℓ η γ (T + 1) τ * ℓ T (τ (Fin.last T)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.init_def, Fin.val_last]; ring
      rw [h1, sum_exp3TrajProb_init ℓ η γ T (fun σ ↦ ∑ t : Fin T, ℓ t.1 (σ t)),
        sum_exp3TrajProb_snoc ℓ η γ T (fun _ a ↦ ℓ T a)]
    have hstep_sum :
        (1 - γ) * ∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ *
          ∑ a : Fin K, pT σ a * Real.log (Φ' σ a / Φ σ) ≤
        -η * ((∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ * ∑ a : Fin K, pT σ a * ℓ T a) - γ) +
          (η ^ 2 / 2) * (K : ℝ) :=
      calc (1 - γ) * ∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ *
              ∑ a : Fin K, pT σ a * Real.log (Φ' σ a / Φ σ)
          = ∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ *
              ((1 - γ) * ∑ a : Fin K, pT σ a * Real.log (Φ' σ a / Φ σ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ *
              (-η * ((∑ a : Fin K, pT σ a * ℓ T a) - γ) + (η ^ 2 / 2) * (K : ℝ)) :=
            Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
              (exp3_one_step_potential_bound (wT σ) (ℓ T) hη hγ0 hγ1
                (exp3Weights_pos ℓ η γ T _) (hℓ T (Nat.lt_succ_self T)))
              (exp3TrajProb_nonneg ℓ η hγ0 hγ1.le T σ)
        _ = -η * ((∑ σ : Fin T → Fin K, exp3TrajProb ℓ η γ T σ *
              ∑ a : Fin K, pT σ a * ℓ T a) - γ) + (η ^ 2 / 2) * (K : ℝ) := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, sum_exp3TrajProb_eq_one ℓ η γ T, one_mul]
            congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlog_split, hloss_split]; push_cast; linarith

private theorem exp3_expected_iw_sum_eq {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (η : ℝ) (T : ℕ) (iStar : Fin K) :
    (∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ * ∑ t ∈ Finset.range T,
      exp3ImportanceWeightedLoss (exp3Prob (exp3Weights ℓ η γ t (extendFinTraj T τ)) γ)
        (ℓ t) (extendFinTraj T τ t) iStar) = ∑ t ∈ Finset.range T, ℓ t iStar := by
  induction T with
  | zero => simp
  | succ T ih =>
    let iw : ∀ n : ℕ, (Fin n → Fin K) → ℕ → ℝ := fun n τ t ↦ exp3ImportanceWeightedLoss
      (exp3Prob (exp3Weights ℓ η γ t (extendFinTraj n τ)) γ) (ℓ t) (extendFinTraj n τ t) iStar
    have hsplit :
        (∑ τ : Fin (T + 1) → Fin K,
          exp3TrajProb ℓ η γ (T + 1) τ * ∑ t ∈ Finset.range (T + 1), iw (T + 1) τ t) =
        (∑ τ : Fin (T + 1) → Fin K,
          exp3TrajProb ℓ η γ (T + 1) τ * ∑ t ∈ Finset.range T, iw T (Fin.init τ) t) +
        ∑ τ : Fin (T + 1) → Fin K, exp3TrajProb ℓ η γ (T + 1) τ * exp3ImportanceWeightedLoss
          (exp3Prob (exp3Weights ℓ η γ T (extendFinTraj T (Fin.init τ))) γ)
          (ℓ T) (τ (Fin.last T)) iStar := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_range_succ, mul_add]
      have haT : extendFinTraj (T + 1) τ T = τ (Fin.last T) := by
        simp only [extendFinTraj, Nat.lt_succ_self, ↓reduceDIte]; rfl
      have hprefix : ∑ t ∈ Finset.range T, iw (T + 1) τ t =
          ∑ t ∈ Finset.range T, iw T (Fin.init τ) t := Finset.sum_congr rfl fun t ht ↦ by
        have ht_lt : t < T := Finset.mem_range.mp ht; dsimp only [iw]
        rw [exp3Weights_extendFinTraj_succ ℓ η γ ht_lt.le τ, extendFinTraj_succ_lt τ ht_lt]
      dsimp only [iw] at hprefix ⊢
      rw [hprefix, exp3Weights_extendFinTraj_succ ℓ η γ le_rfl τ, haT]
    change (∑ τ : Fin (T + 1) → Fin K, exp3TrajProb ℓ η γ (T + 1) τ *
      ∑ t ∈ Finset.range (T + 1), iw (T + 1) τ t) = _
    rw [hsplit, sum_exp3TrajProb_init ℓ η γ T (fun σ ↦ ∑ t ∈ Finset.range T, iw T σ t),
      ih, Finset.sum_range_succ]; congr 1
    rw [sum_exp3TrajProb_snoc ℓ η γ T fun σ a ↦
      exp3ImportanceWeightedLoss (exp3Prob (exp3Weights ℓ η γ T (extendFinTraj T σ)) γ)
        (ℓ T) a iStar]
    simp_rw [fun σ ↦ exp3_iw_unbiased _ (ℓ T)
      (exp3Prob_pos_of_pos hγ0 hγ1 (exp3Weights_pos ℓ η γ T (extendFinTraj T σ)) iStar).ne',
      ← Finset.sum_mul, sum_exp3TrajProb_eq_one, one_mul]

/-- **Exploratory EXP3 Regret Bound**: for `[0, 1]`-valued losses, learning rate `η > 0`, and
exploration parameter `γ ∈ [0, 1)`, the expected regret of EXP3 after `T` rounds satisfies
`exp3ExpectedRegret ℓ η γ T ≤ log K / η + (η / 2) * T * K + γ * T`. -/
theorem exp3_exploratory_regret_le {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ)
    {η γ : ℝ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (T : ℕ)
    (hℓ : ∀ t < T, ∀ i : Fin K, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    exp3ExpectedRegret ℓ η γ T ≤
      Real.log (K : ℝ) / η + (η / 2) * (T : ℝ) * (K : ℝ) + γ * (T : ℝ) := by
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_iff.mpr (NeZero.pos K)))
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin K ↦ ∑ t ∈ Finset.range T, ℓ t i) Finset.univ_nonempty
  let L_star := ∑ t ∈ Finset.range T, ℓ t iStar
  let E_loss := ∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ * ∑ t : Fin T, ℓ t.1 (τ t)
  have hinf_eq : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin K ↦ ∑ t ∈ Finset.range T,
      ℓ t i) = L_star := le_antisymm (Finset.inf'_le _ (Finset.mem_univ iStar))
    (Finset.le_inf' _ _ fun j _ ↦ hiStar j (Finset.mem_univ j))
  have hlower : -η * L_star ≤ ∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ *
      Real.log (∑ i : Fin K, exp3Weights ℓ η γ T (extendFinTraj T τ) i) :=
    calc -η * L_star
        = ∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ * (-η * ∑ t ∈ Finset.range T,
            exp3ImportanceWeightedLoss (exp3Prob (exp3Weights ℓ η γ t (extendFinTraj T τ)) γ)
              (ℓ t) (extendFinTraj T τ t) iStar) := by
          dsimp only [L_star]; rw [← exp3_expected_iw_sum_eq ℓ hγ0 hγ1 η T iStar, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ *
            Real.log (exp3Weights ℓ η γ T (extendFinTraj T τ) iStar) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [exp3Weights_eq_exp_neg_sum, Real.log_exp]
      _ ≤ ∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ *
            Real.log (∑ i : Fin K, exp3Weights ℓ η γ T (extendFinTraj T τ) i) :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
            (Real.log_le_log (exp3Weights_pos ℓ η γ T _ iStar)
              (Finset.single_le_sum (fun j _ ↦ (exp3Weights_pos ℓ η γ T _ j).le)
                (Finset.mem_univ iStar))) (exp3TrajProb_nonneg ℓ η hγ0 hγ1.le T τ)
  have hcomp_nn : 0 ≤ L_star := Finset.sum_nonneg fun t ht ↦ (hℓ t (Finset.mem_range.mp ht) iStar).1
  have h1 : (1 - γ) * (-η * L_star - Real.log (K : ℝ)) ≤
      -η * (E_loss - γ * (T : ℝ)) + (η ^ 2 / 2) * (T : ℝ) * (K : ℝ) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hlower _) (sub_pos.mpr hγ1).le).trans
      (exp3_potential_induction ℓ hη hγ0 hγ1 T hℓ)
  have h2 : η * (E_loss - L_star) ≤
      Real.log (K : ℝ) + (η ^ 2 / 2) * (T : ℝ) * (K : ℝ) + η * (γ * (T : ℝ)) := by
    linarith [mul_nonneg hγ0 hlogK_nn, mul_nonneg hη.le (mul_nonneg hγ0 hcomp_nn)]
  rw [exp3ExpectedRegret_def, hinf_eq]; have hη_ne : η ≠ 0 := hη.ne'
  calc E_loss - L_star = (η * (E_loss - L_star)) / η := by field_simp
    _ ≤ (Real.log (K : ℝ) + (η ^ 2 / 2) * (T : ℝ) * (K : ℝ) + η * (γ * (T : ℝ))) / η :=
        div_le_div_of_nonneg_right h2 hη.le
    _ = Real.log (K : ℝ) / η + (η / 2) * (T : ℝ) * (K : ℝ) + γ * (T : ℝ) := by field_simp

/-- **Auer–Cesa-Bianchi–Freund–Schapire Adversarial Bandit Regret Bound**: for `2 ≤ K` arms,
horizon `1 ≤ T`, `[0, 1]`-valued adversarial losses, and tuned learning rate
`η = √(2 * log K / (T * K))` (with `γ = 0`), EXP3 achieves expected regret at most
`√(2 * T * K * log K)`. -/
theorem exp3_adversarialBandit_regret_sqrtKTLogK {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {T : ℕ} (hT : 1 ≤ T) (ℓ : ℕ → Fin K → ℝ)
    (hℓ : ∀ t < T, ∀ i : Fin K, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    exp3ExpectedRegret ℓ (Real.sqrt (2 * Real.log (K : ℝ) / ((T : ℝ) * (K : ℝ)))) 0 T ≤
      Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) := by
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hK)
  have : (0 : ℝ) < (K : ℝ) := by linarith
  have : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  set η : ℝ := Real.sqrt (2 * Real.log (K : ℝ) / ((T : ℝ) * (K : ℝ)))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hbound := exp3_exploratory_regret_le ℓ hη_pos le_rfl zero_lt_one T hℓ
  have hη_sq : η ^ 2 = 2 * Real.log (K : ℝ) / ((T : ℝ) * (K : ℝ)) := Real.sq_sqrt (by positivity)
  set R := Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ))
  have hterm1 : Real.log (K : ℝ) / η = R / 2 := by
    rw [div_eq_div_iff hη_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    have hsq_eq : (Real.log (K : ℝ) * 2) ^ 2 = (R * η) ^ 2 := by
      dsimp only [R]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hη_sq]; field_simp
    nlinarith [show 0 ≤ Real.log (K : ℝ) * 2 by positivity, show 0 ≤ R * η by positivity]
  have hterm2 : (η / 2) * (T : ℝ) * (K : ℝ) = R / 2 :=
    calc (η / 2) * (T : ℝ) * (K : ℝ) = (η * ((T : ℝ) * (K : ℝ))) / 2 := by ring
      _ = (Real.sqrt (2 * Real.log (K : ℝ) / ((T : ℝ) * (K : ℝ))) *
            Real.sqrt (((T : ℝ) * (K : ℝ)) ^ 2)) / 2 := by
          dsimp only [η]; rw [Real.sqrt_sq (by positivity)]
      _ = R / 2 := by dsimp only [R]; rw [← Real.sqrt_mul (by positivity)]; congr 2; field_simp
  linarith

end EXP3

/-! ### 5. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Concrete two-arm witness (`K = 2`) verifying non-vacuity of `suboptimalityGap` and the
exact regret decomposition `stochasticPseudoRegret_eq_sum_gap_mul_pullCount`. -/
private theorem witness_suboptimalityGap_fin2 :
    let μ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let arm : ℕ → Fin 2 := fun t ↦ if Even t then 0 else 1
    suboptimalityGap μ 0 = 0 ∧ suboptimalityGap μ 1 = 1 / 2 ∧
      stochasticPseudoRegret μ arm 4 = 1 := by
  intro μ arm
  have hsup : Finset.univ.sup' Finset.univ_nonempty μ = 3 / 4 := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num [μ])
    (Finset.le_sup' μ (Finset.mem_univ (0 : Fin 2)))
  have hg0 : suboptimalityGap μ 0 = 0 := by rw [suboptimalityGap_def, hsup]; norm_num [μ]
  have hg1 : suboptimalityGap μ 1 = 1 / 2 := by rw [suboptimalityGap_def, hsup]; norm_num [μ]
  refine ⟨hg0, hg1, ?_⟩
  rw [stochasticPseudoRegret_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  dsimp only [arm]
  simp only [show Even (0 : ℕ) by decide, show ¬ Even (1 : ℕ) by decide,
    show Even (2 : ℕ) by decide, show ¬ Even (3 : ℕ) by decide, ↓reduceIte, hg0, hg1]; norm_num

/-- Concrete two-arm witness (`K = 2`, `σ = 1 / 2`, `T = 10`) inhabiting all hypotheses of
`ucb1_expected_pullCount_le` and `ucb1_gapDependent_and_gapFree_regret` on an infinite product of
Bernoulli(`3/4`) and Bernoulli(`1/4`) reward distributions over `(Fin 2 × ℕ) → Bool`. -/
private theorem witness_ucb1_fin2 :
    ∃ (P : Measure ((Fin 2 × ℕ) → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → ℕ → ((Fin 2 × ℕ) → Bool) → ℝ) (μ : Fin 2 → ℝ),
      (∀ i r, Measurable (X i r)) ∧ (∀ i, iIndepFun (X i) P) ∧
      (∀ i r, HasSubgaussianMGF (fun ω ↦ X i r ω - μ i) ⟨(1 / 2) ^ 2, by norm_num⟩ P) ∧
      (∃ ω₁ ω₂, X 0 0 ω₁ ≠ X 0 0 ω₂) ∧ 0 < suboptimalityGap μ 1 ∧
      ∫ ω, (armPullCount (fun t ↦ ucb1Arm X (1 / 2) t ω) 10 1 : ℝ) ∂P ≤
        8 * Real.log 10 / (suboptimalityGap μ 1) ^ 2 + 4 := by
  let p : Fin 2 → Set.Icc (0 : ℝ) 1 :=
    fun i ↦ if i = 0 then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩
  let P : Measure ((Fin 2 × ℕ) → Bool) :=
    Measure.infinitePi fun q : Fin 2 × ℕ ↦ bernoulliMeasure true false (p q.1)
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : Fin 2 → ℕ → ((Fin 2 × ℕ) → Bool) → ℝ := fun i r ω ↦ f (ω (i, r))
  let μ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hf : Measurable f := measurable_of_countable f
  have hX : ∀ i r, Measurable (X i r) := fun i r ↦ hf.comp (measurable_pi_apply (i, r))
  have h_indep : ∀ i, iIndepFun (X i) P := fun i ↦
    (iIndepFun_infinitePi (fun _ ↦ hf)).precomp (Prod.mk_right_injective i)
  have h_subG : ∀ i r, HasSubgaussianMGF (fun ω ↦ X i r ω - μ i) ⟨(1 / 2) ^ 2, by norm_num⟩ P :=
    fun i r ↦ by
      have h_int : ∫ ω, X i r ω ∂P = μ i := by
        calc ∫ ω, f (ω (i, r)) ∂P = ∫ b, f b ∂(P.map fun ω ↦ ω (i, r)) :=
              (integral_map (measurable_pi_apply (i, r)).aemeasurable hf.aestronglyMeasurable).symm
          _ = ∫ b, f b ∂(bernoulliMeasure true false (p i)) := by rw [Measure.infinitePi_map_eval]
          _ = μ i := by rw [integral_bernoulliMeasure]; fin_cases i <;> norm_num [f, p, μ]
      have h_c : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = ⟨(1 / 2) ^ 2, by norm_num⟩ := by
        apply NNReal.coe_inj.mp; simp; rfl
      have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := 0) (b := 1) (hX i r).aemeasurable
        (ae_of_all _ fun ω ↦ by dsimp only [X, f]; split_ifs <;> norm_num)
      rwa [h_int, h_c] at h
  have hsup : Finset.univ.sup' Finset.univ_nonempty μ = 3 / 4 := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num [μ])
    (Finset.le_sup' μ (Finset.mem_univ (0 : Fin 2)))
  have hgap : 0 < suboptimalityGap μ 1 := by rw [suboptimalityGap_def, hsup]; norm_num [μ]
  exact ⟨P, inferInstance, X, μ, hX, h_indep, h_subG,
    ⟨fun _ ↦ true, fun _ ↦ false, by simp [X, f]⟩, hgap, by
      simpa only [Nat.cast_ofNat] using
        ucb1_expected_pullCount_le_half X hX μ h_indep h_subG hgap (T := 10) (by decide)⟩

/-- Concrete two-arm witness (`K = 2`, `T = 4`) verifying non-vacuity of EXP3 importance-weighted
unbiasedness and the `√(2 T K log K)` adversarial regret guarantee on `Fin 2`. -/
private theorem witness_exp3_fin2 :
    let w : Fin 2 → ℝ := ![1, 1]; let p : Fin 2 → ℝ := exp3Prob w (1 / 4)
    let ℓ : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
    (∑ a : Fin 2, p a * exp3ImportanceWeightedLoss p (ℓ 0) a 1 = 1) ∧
      exp3ExpectedRegret ℓ (Real.sqrt (2 * Real.log 2 / (4 * 2))) 0 4 ≤
        Real.sqrt (2 * 4 * 2 * Real.log 2) := by
  intro w p ℓ
  have hp1 : p 1 ≠ 0 := (exp3Prob_pos_of_pos (by norm_num) (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num [w]) 1).ne'
  exact ⟨by simpa [ℓ] using exp3_iw_unbiased p (ℓ 0) hp1, by
    simpa using exp3_adversarialBandit_regret_sqrtKTLogK (K := 2) le_rfl (T := 4) (by norm_num) ℓ
      (fun _ _ i ↦ by fin_cases i <;> simp [ℓ])⟩

end Witnesses

end PaperLib.Optimization.Online.Regret
