module

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Policy-Induced Markov Chains, Uniform Geometric Mixing, and Ergodic Average-Reward MDPs

Foundations for average-reward Markov decision processes (MDPs) on finite state and action spaces
over canonical `PMF` transition kernels `P : S → A → PMF S` and stationary randomized policies
`π : S → PMF A`:

1. **`PMF`-native policy-induced Markov chains**: state-action kernel `saPolicyKernel` on `S × A`,
   marginal state kernel `statePolicyKernel` on `S`, stochastic matrices `saPolicyMatrix` and
   `statePolicyMatrix`, identification with `mdpPolicyTransitionMatrix`, and agreement of
   `saPolicyMatrix *ᵥ ·` with `saTransitionOp`.
2. **Stationary distribution coupling**: product lift `saStationaryOfState`, action marginal
   `stateMarginalOfSA`, lifting of state stationarity, and converse marginalization showing every
   stationary measure of `saPolicyMatrix P π` factors uniquely through `stateMarginalOfSA`.
3. **Uniform geometric mixing and Doeblin minorization**: total-variation geometric mixing
   `IsGeometricallyMixingChain`, entrywise convergence, uniqueness of stationary distributions,
   implication of `Matrix.IsUnichain`, uniform policy mixing `IsUniformlyMixingPolicy`, and Doeblin
   minorization sufficiency.
4. **Cesàro average-reward convergence**: finite-horizon Cesàro averages
   `finiteHorizonAvgStateVal` / `finiteHorizonAvgActionVal`, asymptotic `avgPolicyValue` and
   `avgPolicyQValue`, convergence, equality, and initial state-action independence under geometric
   mixing.
5. **Non-degenerate `Fin 2` witnesses**: positive non-rank-one `Fin 2 × Fin 2` and Doeblin
   uniform-mixing witnesses together with periodic `swapMatrixFinTwo` negative witnesses.

## Main declarations

* `ProbabilityTheory.saPolicyKernel`, `ProbabilityTheory.statePolicyKernel`,
  `ProbabilityTheory.saPolicyMatrix`, `ProbabilityTheory.statePolicyMatrix`,
  `ProbabilityTheory.statePolicyMatrix_eq_mdpPolicyTransitionMatrix`,
  `ProbabilityTheory.saPolicyMatrix_mulVec_eq_saTransitionOp`.
* `ProbabilityTheory.saStationaryOfState`, `ProbabilityTheory.stateMarginalOfSA`,
  `ProbabilityTheory.isStationaryMeasure_saStationaryOfState`,
  `ProbabilityTheory.eq_saStationaryOfState_stateMarginalOfSA`,
  `ProbabilityTheory.isStationaryMeasure_stateMarginalOfSA`,
  `ProbabilityTheory.isUnichain_saPolicyMatrix_iff_isUnichain_statePolicyMatrix`.
* `ProbabilityTheory.IsGeometricallyMixingChain`, `ProbabilityTheory.IsUniformlyMixingPolicy`,
  `ProbabilityTheory.isUnichain_of_isGeometricallyMixingChain`,
  `ProbabilityTheory.isGeometricallyMixingChain_statePolicyMatrix`,
  `ProbabilityTheory.exists_isGeometricallyMixingChain_of_doeblin`,
  `ProbabilityTheory.isUniformlyMixingPolicy_of_doeblin`.
* `ProbabilityTheory.statePolicyReward`, `ProbabilityTheory.finiteHorizonAvgStateVal`,
  `ProbabilityTheory.finiteHorizonAvgActionVal`, `ProbabilityTheory.avgPolicyValue`,
  `ProbabilityTheory.avgPolicyQValue`,
  `ProbabilityTheory.tendsto_finiteHorizonAvgStateVal_of_isGeometricallyMixingChain`,
  `ProbabilityTheory.tendsto_finiteHorizonAvgActionVal_of_isGeometricallyMixingChain`,
  `ProbabilityTheory.avgPolicyValue_eq_avgPolicyQValue_of_isUniformlyMixingPolicy`.
-/

public section
noncomputable section

open Filter Finset Matrix Topology
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Policy-Induced Markov Kernels and Stochastic Transition Matrices -/

section PolicyMarkovChains

variable {S A : Type*}

/-- One-step policy-induced Markov kernel $P^\pi$ on $S \times A$, sampling
$s' \sim P(\cdot \mid s, a)$ followed by $a' \sim \pi(\cdot \mid s')$. -/
def saPolicyKernel (P : S → A → PMF S) (π : S → PMF A) (sa : S × A) : PMF (S × A) :=
  (P sa.1 sa.2).bind fun s' ↦ (π s').map fun a' ↦ (s', a')

/-- Definitional unfolding of `ProbabilityTheory.saPolicyKernel`. -/
lemma saPolicyKernel_def (P : S → A → PMF S) (π : S → PMF A) :
    saPolicyKernel P π = fun sa ↦ (P sa.1 sa.2).bind fun s' ↦ (π s').map fun a' ↦ (s', a') :=
  (rfl)

/-- Pointwise mass evaluation of `ProbabilityTheory.saPolicyKernel`. -/
@[simp, grind =]
lemma saPolicyKernel_apply (P : S → A → PMF S) (π : S → PMF A) (sa sa' : S × A) :
    saPolicyKernel P π sa sa' = P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 := by
  classical
  rw [saPolicyKernel_def]
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single sa'.1]
  · rw [tsum_eq_single sa'.2]
    · simp
    · intro a' ha'
      simp [show sa' ≠ (sa'.1, a') from fun h ↦ ha' (congrArg Prod.snd h).symm]
  · intro s' hs'
    simp [show ∀ a', sa' ≠ (s', a') from fun a' h ↦ hs' (congrArg Prod.fst h).symm]

/-- Real-valued pointwise transition probability of `ProbabilityTheory.saPolicyKernel`. -/
lemma toReal_saPolicyKernel_apply (P : S → A → PMF S) (π : S → PMF A) (sa sa' : S × A) :
    (saPolicyKernel P π sa sa').toReal =
      (P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal := by
  rw [saPolicyKernel_apply, ENNReal.toReal_mul]

/-- One-step policy-induced state Markov kernel $P_\pi$ on $S$, sampling
$a \sim \pi(\cdot \mid s)$ followed by $s' \sim P(\cdot \mid s, a)$. -/
def statePolicyKernel (P : S → A → PMF S) (π : S → PMF A) (s : S) : PMF S :=
  (π s).bind fun a ↦ P s a

/-- Definitional unfolding of `ProbabilityTheory.statePolicyKernel`. -/
lemma statePolicyKernel_def (P : S → A → PMF S) (π : S → PMF A) :
    statePolicyKernel P π = fun s ↦ (π s).bind fun a ↦ P s a :=
  (rfl)

/-- Pointwise mass evaluation of `ProbabilityTheory.statePolicyKernel`. -/
@[simp, grind =]
lemma statePolicyKernel_apply (P : S → A → PMF S) (π : S → PMF A) (s s' : S) :
    statePolicyKernel P π s s' = ∑' a : A, π s a * P s a s' := by
  rw [statePolicyKernel_def, PMF.bind_apply]

/-- Finite-action sum evaluation of `ProbabilityTheory.statePolicyKernel`. -/
lemma statePolicyKernel_apply_fintype [Fintype A] (P : S → A → PMF S) (π : S → PMF A)
    (s s' : S) :
    statePolicyKernel P π s s' = ∑ a : A, π s a * P s a s' := by
  rw [statePolicyKernel_apply, tsum_fintype]

/-- Real-valued pointwise transition probability of `ProbabilityTheory.statePolicyKernel`. -/
lemma toReal_statePolicyKernel_apply [Fintype A] (P : S → A → PMF S) (π : S → PMF A)
    (s s' : S) :
    (statePolicyKernel P π s s').toReal = ∑ a : A, (π s a).toReal * (P s a s').toReal := by
  rw [statePolicyKernel_apply_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Real transition matrix $P^\pi \in \mathbb{R}^{(S \times A) \times (S \times A)}$ with entries
$P(s' \mid s, a)\,\pi(a' \mid s')$. -/
def saPolicyMatrix (P : S → A → PMF S) (π : S → PMF A) : Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦ (P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal

/-- Definitional unfolding of `ProbabilityTheory.saPolicyMatrix`. -/
lemma saPolicyMatrix_def (P : S → A → PMF S) (π : S → PMF A) :
    saPolicyMatrix P π =
      Matrix.of fun sa sa' ↦ (P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal :=
  (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.saPolicyMatrix`. -/
@[simp, grind =]
lemma saPolicyMatrix_apply (P : S → A → PMF S) (π : S → PMF A) (sa sa' : S × A) :
    saPolicyMatrix P π sa sa' = (P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal :=
  (rfl)

/-- Identification of `saPolicyMatrix` entries with `(saPolicyKernel P π sa sa').toReal`. -/
lemma saPolicyMatrix_eq_toReal_saPolicyKernel (P : S → A → PMF S) (π : S → PMF A)
    (sa sa' : S × A) :
    saPolicyMatrix P π sa sa' = (saPolicyKernel P π sa sa').toReal := by
  rw [saPolicyMatrix_apply, toReal_saPolicyKernel_apply]

/-- Real state-transition matrix $P_\pi \in \mathbb{R}^{S \times S}$ with entries
$\sum_{a \in A} \pi(a \mid s)\,P(s' \mid s, a)$. -/
def statePolicyMatrix [Fintype A] (P : S → A → PMF S) (π : S → PMF A) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, (π s a).toReal * (P s a s').toReal

/-- Definitional unfolding of `ProbabilityTheory.statePolicyMatrix`. -/
lemma statePolicyMatrix_def [Fintype A] (P : S → A → PMF S) (π : S → PMF A) :
    statePolicyMatrix P π = Matrix.of fun s s' ↦ ∑ a : A, (π s a).toReal * (P s a s').toReal :=
  (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.statePolicyMatrix`. -/
@[simp, grind =]
lemma statePolicyMatrix_apply [Fintype A] (P : S → A → PMF S) (π : S → PMF A) (s s' : S) :
    statePolicyMatrix P π s s' = ∑ a : A, (π s a).toReal * (P s a s').toReal :=
  (rfl)

/-- Identification of `statePolicyMatrix` entries with `(statePolicyKernel P π s s').toReal`. -/
lemma statePolicyMatrix_eq_toReal_statePolicyKernel [Fintype A] (P : S → A → PMF S)
    (π : S → PMF A) (s s' : S) :
    statePolicyMatrix P π s s' = (statePolicyKernel P π s s').toReal := by
  rw [statePolicyMatrix_apply, toReal_statePolicyKernel_apply]

/-- The real transition matrix `saPolicyMatrix P π` is row-stochastic on finite spaces. -/
theorem isStochasticMatrix_saPolicyMatrix [Fintype S] [Fintype A] (P : S → A → PMF S)
    (π : S → PMF A) :
    IsStochasticMatrix (saPolicyMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun sa ↦ ?_⟩
  simp_rw [saPolicyMatrix_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one]
  exact PMF.sum_toReal_eq_one _

/-- The real state transition matrix `statePolicyMatrix P π` is row-stochastic on finite spaces. -/
theorem isStochasticMatrix_statePolicyMatrix [Fintype S] [Fintype A] (P : S → A → PMF S)
    (π : S → PMF A) :
    IsStochasticMatrix (statePolicyMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun s ↦ ?_⟩
  simp_rw [statePolicyMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact PMF.sum_toReal_eq_one _

/-- Any `PMF`-valued transition kernel induces an `IsMDPTransitionKernel` via `.toReal`. -/
theorem isMDPTransitionKernel_pmf_toReal [Fintype S] (P : S → A → PMF S) :
    IsMDPTransitionKernel (fun s a s' ↦ (P s a s').toReal) :=
  isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ PMF.sum_toReal_eq_one (P s a)⟩

/-- Any `PMF`-valued randomized policy induces a row-stochastic policy matrix via `.toReal`. -/
theorem isStochasticMatrix_of_pmf_toReal [Fintype A] (π : S → PMF A) :
    IsStochasticMatrix (Matrix.of fun s a ↦ (π s a).toReal) :=
  (isStochasticMatrix_iff _).mpr
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun _ ↦ PMF.sum_toReal_eq_one _⟩

/-- Exact identification of `statePolicyMatrix P π` with `mdpPolicyTransitionMatrix`. -/
theorem statePolicyMatrix_eq_mdpPolicyTransitionMatrix [Fintype A] (P : S → A → PMF S)
    (π : S → PMF A) :
    statePolicyMatrix P π =
      mdpPolicyTransitionMatrix (fun s a s' ↦ (P s a s').toReal)
        (Matrix.of fun s a ↦ (π s a).toReal) := by
  ext s s'
  simp [statePolicyMatrix_apply, mdpPolicyTransitionMatrix_apply, mul_comm]

/-- Left multiplication by `saPolicyMatrix P π` coincides with `saTransitionOp P π`. -/
theorem saPolicyMatrix_mulVec_eq_saTransitionOp [Fintype S] [Fintype A] (P : S → A → PMF S)
    (π : S → PMF A) (Q : S × A → ℝ) :
    saPolicyMatrix P π *ᵥ Q = saTransitionOp P π Q := by
  ext sa
  simp only [Matrix.mulVec, dotProduct, saPolicyMatrix_apply, saTransitionOp_apply,
    Fintype.sum_prod_type]

/-- Multi-step matrix powers `(saPolicyMatrix P π) ^ t *ᵥ Q` coincide with iterates of
`saTransitionOp P π`. -/
theorem pow_saPolicyMatrix_mulVec_eq_iterate_saTransitionOp [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → PMF S) (π : S → PMF A) (t : ℕ) (Q : S × A → ℝ) :
    ((saPolicyMatrix P π) ^ t) *ᵥ Q = (saTransitionOp P π)^[t] Q := by
  induction t generalizing Q with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, saPolicyMatrix_mulVec_eq_saTransitionOp, ih,
      Function.iterate_succ_apply']

end PolicyMarkovChains

/-! ### 2. Stationary Distribution Coupling Between $S$ and $S \times A$ -/

section StationaryCoupling

variable {S A : Type*}

/-- State-action distribution $\mu^\pi(s, a) = \nu(s)\,\pi(a \mid s)$ lifting a state weight vector
$\nu : S \to \mathbb{R}$ by a policy $\pi : S \to \mathrm{PMF}(A)$. -/
def saStationaryOfState (ν : S → ℝ) (π : S → PMF A) (sa : S × A) : ℝ :=
  ν sa.1 * (π sa.1 sa.2).toReal

/-- Definitional unfolding of `ProbabilityTheory.saStationaryOfState`. -/
lemma saStationaryOfState_def (ν : S → ℝ) (π : S → PMF A) :
    saStationaryOfState ν π = fun sa ↦ ν sa.1 * (π sa.1 sa.2).toReal :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.saStationaryOfState`. -/
@[simp, grind =]
lemma saStationaryOfState_apply (ν : S → ℝ) (π : S → PMF A) (sa : S × A) :
    saStationaryOfState ν π sa = ν sa.1 * (π sa.1 sa.2).toReal :=
  (rfl)

/-- State marginal $\nu_\mu(s) = \sum_{a \in A} \mu(s, a)$ of a state-action weight vector
$\mu : S \times A \to \mathbb{R}$. -/
def stateMarginalOfSA [Fintype A] (μ : S × A → ℝ) (s : S) : ℝ :=
  ∑ a : A, μ (s, a)

/-- Definitional unfolding of `ProbabilityTheory.stateMarginalOfSA`. -/
lemma stateMarginalOfSA_def [Fintype A] (μ : S × A → ℝ) :
    stateMarginalOfSA μ = fun s ↦ ∑ a : A, μ (s, a) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.stateMarginalOfSA`. -/
@[simp, grind =]
lemma stateMarginalOfSA_apply [Fintype A] (μ : S × A → ℝ) (s : S) :
    stateMarginalOfSA μ s = ∑ a : A, μ (s, a) :=
  (rfl)

/-- Lifting a probability distribution $\nu$ on $S$ by $\pi$ produces a probability distribution
on $S \times A$. -/
theorem isProbDist_saStationaryOfState [Fintype S] [Fintype A] {ν : S → ℝ} (hν : IsProbDist ν)
    (π : S → PMF A) :
    IsProbDist (saStationaryOfState ν π) := by
  rw [isProbDist_iff]
  refine ⟨fun sa ↦ mul_nonneg (hν.nonneg sa.1) ENNReal.toReal_nonneg, ?_⟩
  simp_rw [saStationaryOfState_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one]
  exact hν.sum_eq_one

/-- Marginalizing a probability distribution $\mu$ on $S \times A$ yields a probability
distribution on $S$. -/
theorem isProbDist_stateMarginalOfSA [Fintype S] [Fintype A] {μ : S × A → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (stateMarginalOfSA μ) := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ Finset.sum_nonneg fun a _ ↦ hμ.nonneg (s, a), ?_⟩
  simp_rw [stateMarginalOfSA_apply, ← Fintype.sum_prod_type]
  exact hμ.sum_eq_one

/-- Taking the state marginal of `saStationaryOfState ν π` recovers `ν`. -/
@[simp]
theorem stateMarginalOfSA_saStationaryOfState [Fintype A] (ν : S → ℝ) (π : S → PMF A) :
    stateMarginalOfSA (saStationaryOfState ν π) = ν := by
  ext s
  simp [stateMarginalOfSA_apply, saStationaryOfState_apply, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one]

/-- Any stationary measure $\nu$ for `statePolicyMatrix P π` lifts to a stationary measure
`saStationaryOfState ν π` for `saPolicyMatrix P π`. -/
theorem isStationaryMeasure_saStationaryOfState [Fintype S] [Fintype A] {P : S → A → PMF S}
    {π : S → PMF A} {ν : S → ℝ} (hν : IsStationaryMeasure (statePolicyMatrix P π) ν) :
    IsStationaryMeasure (saPolicyMatrix P π) (saStationaryOfState ν π) := by
  rw [isStationaryMeasure_iff] at hν ⊢
  ext ⟨s', a'⟩
  have hν_s' := congrFun hν s'
  simp only [Matrix.vecMul, dotProduct, statePolicyMatrix_apply] at hν_s'
  simp only [Matrix.vecMul, dotProduct, saPolicyMatrix_apply, saStationaryOfState_apply,
    Fintype.sum_prod_type]
  calc
    ∑ s : S, ∑ a : A, (ν s * (π s a).toReal) * ((P s a s').toReal * (π s' a').toReal)
      = (∑ s : S, ν s * ∑ a : A, (π s a).toReal * (P s a s').toReal) * (π s' a').toReal := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ν s' * (π s' a').toReal := by rw [hν_s']

private lemma stateMarginalOfSA_eq_sum_of_isStationary [Fintype S] [Fintype A]
    {P : S → A → PMF S} {π : S → PMF A} {μ : S × A → ℝ}
    (hμ : IsStationaryMeasure (saPolicyMatrix P π) μ) (s' : S) :
    stateMarginalOfSA μ s' = ∑ sa : S × A, μ sa * (P sa.1 sa.2 s').toReal := by
  rw [isStationaryMeasure_iff] at hμ
  rw [stateMarginalOfSA_apply]
  calc
    ∑ a' : A, μ (s', a') = ∑ a' : A, (μ ᵥ* saPolicyMatrix P π) (s', a') :=
      Finset.sum_congr rfl fun a' _ ↦ congrFun hμ.symm (s', a')
    _ = ∑ a' : A, (∑ sa : S × A, μ sa * (P sa.1 sa.2 s').toReal) * (π s' a').toReal := by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      simp only [Matrix.vecMul, dotProduct, saPolicyMatrix_apply, ← mul_assoc, ← Finset.sum_mul]
    _ = ∑ sa : S × A, μ sa * (P sa.1 sa.2 s').toReal := by
      rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Every stationary measure $\mu$ for `saPolicyMatrix P π` factors as
`saStationaryOfState (stateMarginalOfSA μ) π`. -/
theorem eq_saStationaryOfState_stateMarginalOfSA [Fintype S] [Fintype A] {P : S → A → PMF S}
    {π : S → PMF A} {μ : S × A → ℝ} (hμ : IsStationaryMeasure (saPolicyMatrix P π) μ) :
    μ = saStationaryOfState (stateMarginalOfSA μ) π := by
  have hmarg := stateMarginalOfSA_eq_sum_of_isStationary hμ
  rw [isStationaryMeasure_iff] at hμ
  ext ⟨s', a'⟩
  have hpt := congrFun hμ (s', a')
  simp only [Matrix.vecMul, dotProduct, saPolicyMatrix_apply, ← mul_assoc, ← Finset.sum_mul] at hpt
  rw [saStationaryOfState_apply, hmarg s', hpt]

/-- The state marginal `stateMarginalOfSA μ` of any stationary measure `μ` for `saPolicyMatrix P π`
is stationary for `statePolicyMatrix P π`. -/
theorem isStationaryMeasure_stateMarginalOfSA [Fintype S] [Fintype A] {P : S → A → PMF S}
    {π : S → PMF A} {μ : S × A → ℝ} (hμ : IsStationaryMeasure (saPolicyMatrix P π) μ) :
    IsStationaryMeasure (statePolicyMatrix P π) (stateMarginalOfSA μ) := by
  have hfac := eq_saStationaryOfState_stateMarginalOfSA hμ
  have hmarg := stateMarginalOfSA_eq_sum_of_isStationary hμ
  rw [isStationaryMeasure_iff]
  ext s'
  simp only [Matrix.vecMul, dotProduct, statePolicyMatrix_apply, Finset.mul_sum]
  have hterm (s : S) (a : A) :
      stateMarginalOfSA μ s * ((π s a).toReal * (P s a s').toReal) =
        μ (s, a) * (P s a s').toReal := by
    have hpt : stateMarginalOfSA μ s * (π s a).toReal = μ (s, a) := by
      simpa [saStationaryOfState_apply] using (congrFun hfac (s, a)).symm
    rw [← mul_assoc, hpt]
  calc
    ∑ s : S, ∑ a : A, stateMarginalOfSA μ s * ((π s a).toReal * (P s a s').toReal)
      = ∑ s : S, ∑ a : A, μ (s, a) * (P s a s').toReal :=
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ hterm s a
    _ = ∑ sa : S × A, μ sa * (P sa.1 sa.2 s').toReal :=
        (Fintype.sum_prod_type (fun sa : S × A ↦ μ sa * (P sa.1 sa.2 s').toReal)).symm
    _ = stateMarginalOfSA μ s' := (hmarg s').symm

/-- Characterization of stationary measures for `saPolicyMatrix P π` via factorization and state
stationarity. -/
theorem isStationaryMeasure_saPolicyMatrix_iff [Fintype S] [Fintype A] (P : S → A → PMF S)
    (π : S → PMF A) (μ : S × A → ℝ) :
    IsStationaryMeasure (saPolicyMatrix P π) μ ↔
      μ = saStationaryOfState (stateMarginalOfSA μ) π ∧
        IsStationaryMeasure (statePolicyMatrix P π) (stateMarginalOfSA μ) :=
  ⟨fun hμ ↦ ⟨eq_saStationaryOfState_stateMarginalOfSA hμ,
      isStationaryMeasure_stateMarginalOfSA hμ⟩,
    fun ⟨hfac, hstat⟩ ↦ hfac ▸ isStationaryMeasure_saStationaryOfState hstat⟩

/-- The state-action Markov chain `saPolicyMatrix P π` is unichain if and only if the marginal
state Markov chain `statePolicyMatrix P π` is unichain. -/
theorem isUnichain_saPolicyMatrix_iff_isUnichain_statePolicyMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → PMF S) (π : S → PMF A) :
    (saPolicyMatrix P π).IsUnichain ↔ (statePolicyMatrix P π).IsUnichain := by
  rw [Matrix.isUnichain_iff_existsUnique_stationary (isStochasticMatrix_saPolicyMatrix P π),
    Matrix.isUnichain_iff_existsUnique_stationary (isStochasticMatrix_statePolicyMatrix P π)]
  refine ⟨fun ⟨μ, ⟨hμ_p, hμ_s⟩, hμ_u⟩ ↦ ?_, fun ⟨ν, ⟨hν_p, hν_s⟩, hν_u⟩ ↦ ?_⟩
  · refine ⟨stateMarginalOfSA μ,
      ⟨isProbDist_stateMarginalOfSA hμ_p, isStationaryMeasure_stateMarginalOfSA hμ_s⟩, ?_⟩
    rintro ν ⟨hν_p, hν_s⟩
    have heq := hμ_u (saStationaryOfState ν π)
      ⟨isProbDist_saStationaryOfState hν_p π, isStationaryMeasure_saStationaryOfState hν_s⟩
    rw [← stateMarginalOfSA_saStationaryOfState ν π, heq]
  · refine ⟨saStationaryOfState ν π,
      ⟨isProbDist_saStationaryOfState hν_p π, isStationaryMeasure_saStationaryOfState hν_s⟩, ?_⟩
    rintro μ ⟨hμ_p, hμ_s⟩
    have hmarg := hν_u (stateMarginalOfSA μ)
      ⟨isProbDist_stateMarginalOfSA hμ_p, isStationaryMeasure_stateMarginalOfSA hμ_s⟩
    rw [eq_saStationaryOfState_stateMarginalOfSA hμ_s, hmarg]

end StationaryCoupling

/-! ### 3. Uniform Geometric Mixing and Doeblin Minorization -/

section GeometricMixing

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A finite stochastic matrix $M$ is geometrically mixing with stationary distribution $\mu$ and
mixing time parameter $t_{\mathrm{mix}} > 0$ if every row $(M^t)(s, \cdot)$ satisfies
$\sum_{s'} |(M^t)(s, s') - \mu(s')| \le 2 (1/4)^{\lfloor t / t_{\mathrm{mix}} \rfloor}$
(equivalently $d_{\mathrm{TV}}((M^t)(s, \cdot), \mu) \le (1/4)^{\lfloor t / t_{\mathrm{mix}}
\rfloor}$) for all $t \in \mathbb{N}$. -/
def IsGeometricallyMixingChain (M : Matrix S S ℝ) (μ : S → ℝ) (tMix : ℝ) : Prop :=
  0 < tMix ∧ IsStochasticMatrix M ∧ IsProbDist μ ∧ IsStationaryMeasure M μ ∧
    ∀ (t : ℕ) (s : S),
      ∑ s' : S, |(M ^ t) s s' - μ s'| ≤ 2 * (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix)

/-- Definitional unfolding of `ProbabilityTheory.IsGeometricallyMixingChain`. -/
lemma isGeometricallyMixingChain_def (M : Matrix S S ℝ) (μ : S → ℝ) (tMix : ℝ) :
    IsGeometricallyMixingChain M μ tMix =
      (0 < tMix ∧ IsStochasticMatrix M ∧ IsProbDist μ ∧ IsStationaryMeasure M μ ∧
        ∀ (t : ℕ) (s : S),
          ∑ s' : S, |(M ^ t) s s' - μ s'| ≤ 2 * (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix)) :=
  (rfl)

/-- Characterization of `ProbabilityTheory.IsGeometricallyMixingChain`. -/
@[simp, grind =]
lemma isGeometricallyMixingChain_iff (M : Matrix S S ℝ) (μ : S → ℝ) (tMix : ℝ) :
    IsGeometricallyMixingChain M μ tMix ↔
      0 < tMix ∧ IsStochasticMatrix M ∧ IsProbDist μ ∧ IsStationaryMeasure M μ ∧
        ∀ (t : ℕ) (s : S),
          ∑ s' : S, |(M ^ t) s s' - μ s'| ≤ 2 * (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) :=
  Iff.rfl

/-- Strict positivity of the mixing time parameter $t_{\mathrm{mix}} > 0$. -/
lemma IsGeometricallyMixingChain.pos_tMix {M : Matrix S S ℝ} {μ : S → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain M μ tMix) : 0 < tMix := h.1

/-- Row-stochasticity of a geometrically mixing transition matrix. -/
lemma IsGeometricallyMixingChain.isStochasticMatrix {M : Matrix S S ℝ} {μ : S → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain M μ tMix) : IsStochasticMatrix M := h.2.1

/-- The invariant limit $\mu$ of a geometrically mixing chain is a probability distribution. -/
lemma IsGeometricallyMixingChain.isProbDist {M : Matrix S S ℝ} {μ : S → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain M μ tMix) : IsProbDist μ := h.2.2.1

/-- Stationarity of $\mu$ for a geometrically mixing transition matrix. -/
lemma IsGeometricallyMixingChain.isStationaryMeasure {M : Matrix S S ℝ} {μ : S → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain M μ tMix) : IsStationaryMeasure M μ := h.2.2.2.1

/-- Total-variation bound $d_{\mathrm{TV}}((M^t)(s, \cdot), \mu) \le
(1/4)^{\lfloor t / t_{\mathrm{mix}} \rfloor}$ for geometrically mixing chains. -/
theorem tvDistVec_row_le_of_isGeometricallyMixingChain {M : Matrix S S ℝ} {μ : S → ℝ}
    {tMix : ℝ} (h : IsGeometricallyMixingChain M μ tMix) (t : ℕ) (s : S) :
    tvDistVec ((M ^ t) s) μ ≤ (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) := by
  rw [tvDistVec_apply]
  linarith [h.2.2.2.2 t s]

/-- Characterization of `ProbabilityTheory.IsGeometricallyMixingChain` using `tvDistVec`. -/
theorem isGeometricallyMixingChain_iff_tvDistVec (M : Matrix S S ℝ) (μ : S → ℝ) (tMix : ℝ) :
    IsGeometricallyMixingChain M μ tMix ↔
      0 < tMix ∧ IsStochasticMatrix M ∧ IsProbDist μ ∧ IsStationaryMeasure M μ ∧
        ∀ (t : ℕ) (s : S),
          tvDistVec ((M ^ t) s) μ ≤ (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) := by
  rw [isGeometricallyMixingChain_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t s ↦ ?_
  rw [tvDistVec_apply]
  constructor <;> intro h <;> linarith

/-- Total-variation mixing bound from an arbitrary initial probability distribution $\nu$ on $S$. -/
theorem tvDistVec_vecMul_pow_le_of_isGeometricallyMixingChain {M : Matrix S S ℝ} {μ : S → ℝ}
    {tMix : ℝ} (h : IsGeometricallyMixingChain M μ tMix) {ν : S → ℝ} (hν : IsProbDist ν)
    (t : ℕ) :
    tvDistVec (ν ᵥ* M ^ t) μ ≤ (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) := by
  calc
    tvDistVec (ν ᵥ* M ^ t) μ
      ≤ ∑ s : S, ν s * tvDistVec ((M ^ t) s) μ := Matrix.tvDistVec_vecMul_le_sum (M ^ t) μ hν
    _ ≤ ∑ s : S, ν s * (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (tvDistVec_row_le_of_isGeometricallyMixingChain h t s) (hν.nonneg s)
    _ = (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) := by
        rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

private lemma tendsto_quarter_zpow_floor_div {tMix : ℝ} (htMix : 0 < tMix) :
    Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨T, hT⟩ := exists_nat_ge ((N : ℝ) * tMix)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hfloor : (N : ℤ) ≤ Int.floor ((t : ℝ) / tMix) :=
    Int.le_floor.mpr ((le_div_iff₀ htMix).mpr (hT.trans (Nat.cast_le.mpr ht)))
  have hzpow : (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) ≤ (1 / 4 : ℝ) ^ (N : ℤ) :=
    zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hfloor
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (zpow_nonneg (by norm_num) _)]
  rw [zpow_natCast] at hzpow
  exact hzpow.trans_lt hN

/-- Entrywise convergence $(M^t)(s, s') \to \mu(s')$ as $t \to \infty$ for a geometrically mixing
chain. -/
theorem tendsto_pow_entry_of_isGeometricallyMixingChain {M : Matrix S S ℝ} {μ : S → ℝ}
    {tMix : ℝ} (h : IsGeometricallyMixingChain M μ tMix) (s s' : S) :
    Tendsto (fun t : ℕ ↦ (M ^ t) s s') atTop (𝓝 (μ s')) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (g := fun t : ℕ ↦ 2 * (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix))
    (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_)
  · rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (fun x _ ↦ abs_nonneg ((M ^ t) s x - μ x))
      (Finset.mem_univ s')).trans (h.2.2.2.2 t s)
  · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_quarter_zpow_floor_div h.pos_tMix)

/-- Uniqueness of the stationary probability distribution of a geometrically mixing chain. -/
theorem eq_stationary_of_isGeometricallyMixingChain {M : Matrix S S ℝ} {μ : S → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain M μ tMix) {ν : S → ℝ} (hν_prob : IsProbDist ν)
    (hν_stat : IsStationaryMeasure M ν) :
    ν = μ := by
  have htv_le (t : ℕ) : tvDistVec ν μ ≤ (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) := by
    have hpow := (isStationaryMeasure_iff ..).mp (hν_stat.pow t)
    calc
      tvDistVec ν μ = tvDistVec (ν ᵥ* M ^ t) μ := by rw [hpow]
      _ ≤ (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) :=
          tvDistVec_vecMul_pow_le_of_isGeometricallyMixingChain h hν_prob t
  have hle0 : tvDistVec ν μ ≤ 0 :=
    ge_of_tendsto (tendsto_quarter_zpow_floor_div h.pos_tMix) (Eventually.of_forall htv_le)
  exact tvDistVec_eq_zero_iff.mp (le_antisymm hle0 (tvDistVec_nonneg ν μ))

/-- Every geometrically mixing stochastic matrix is unichain. -/
theorem isUnichain_of_isGeometricallyMixingChain {M : Matrix S S ℝ} {μ : S → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain M μ tMix) :
    M.IsUnichain := by
  rw [Matrix.isUnichain_iff_existsUnique_stationary h.isStochasticMatrix]
  exact ⟨μ, ⟨h.isProbDist, h.isStationaryMeasure⟩,
    fun ν ⟨hν_prob, hν_stat⟩ ↦ eq_stationary_of_isGeometricallyMixingChain h hν_prob hν_stat⟩

/-- Under geometric mixing, `Matrix.IsUnichain.stationary` coincides with $\mu$. -/
theorem stationary_eq_of_isGeometricallyMixingChain {M : Matrix S S ℝ} {μ : S → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain M μ tMix) :
    (isUnichain_of_isGeometricallyMixingChain h).stationary = μ :=
  ((isUnichain_of_isGeometricallyMixingChain h).eq_stationary
    h.isProbDist h.isStationaryMeasure).symm

private lemma l1_sub_le_two_of_nonneg_sum_one {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hq0 : ∀ z, 0 ≤ q z) (hp1 : ∑ z : X, p z = 1)
    (hq1 : ∑ z : X, q z = 1) :
    ∑ z : X, |p z - q z| ≤ 2 := by
  calc
    ∑ z : X, |p z - q z| ≤ ∑ z : X, (p z + q z) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      simpa [abs_of_nonneg (hp0 z), abs_of_nonneg (hq0 z)] using abs_sub (p z) (q z)
    _ = 2 := by rw [Finset.sum_add_distrib, hp1, hq1]; norm_num

omit [DecidableEq S] in
private lemma doeblin_l1_contraction {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {η : S → ℝ}
    (hη_sum : (3 / 4 : ℝ) ≤ ∑ x : S, η x) (hη_le : ∀ s x, η x ≤ M s x) {p q : S → ℝ}
    (hpq : ∑ x : S, p x = ∑ x : S, q x) :
    ∑ y : S, |(p ᵥ* M) y - (q ᵥ* M) y| ≤ (1 / 4 : ℝ) * ∑ x : S, |p x - q x| := by
  have hsub (y : S) : (p ᵥ* M) y - (q ᵥ* M) y = ∑ x : S, (p x - q x) * (M x y - η y) := by
    have h0 : ∑ x : S, (p x - q x) * η y = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hpq, sub_self, zero_mul]
    calc
      (p ᵥ* M) y - (q ᵥ* M) y = ∑ x : S, (p x - q x) * M x y := by
        simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
      _ = ∑ x : S, (p x - q x) * M x y - ∑ x : S, (p x - q x) * η y := by rw [h0, sub_zero]
      _ = ∑ x : S, (p x - q x) * (M x y - η y) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub ..).symm
  calc
    ∑ y : S, |(p ᵥ* M) y - (q ᵥ* M) y|
      = ∑ y : S, |∑ x : S, (p x - q x) * (M x y - η y)| :=
        Finset.sum_congr rfl fun y _ ↦ congrArg abs (hsub y)
    _ ≤ ∑ y : S, ∑ x : S, |(p x - q x) * (M x y - η y)| :=
        Finset.sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
    _ = ∑ x : S, |p x - q x| * ∑ y : S, (M x y - η y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hη_le x y))]
    _ ≤ ∑ x : S, |p x - q x| * (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (by rw [Finset.sum_sub_distrib, hM.row_sum x]; linarith) (abs_nonneg _)
    _ = (1 / 4 : ℝ) * ∑ x : S, |p x - q x| := by rw [← Finset.sum_mul, mul_comm]

private lemma cauchySeq_pow_of_dobrushin {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (hcontr : ∀ p q : S → ℝ, ∑ x : S, p x = ∑ x : S, q x →
      ∑ y : S, |(p ᵥ* M) y - (q ᵥ* M) y| ≤ (1 / 4 : ℝ) * ∑ x : S, |p x - q x|)
    (x₀ y : S) :
    CauchySeq (fun t : ℕ ↦ (M ^ t) x₀ y) := by
  have hstep : ∀ t : ℕ, ∑ z : S, |(M ^ (t + 1)) x₀ z - (M ^ t) x₀ z| ≤ 2 * (1 / 4 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      simpa using l1_sub_le_two_of_nonneg_sum_one
        ((hM.pow 1).nonneg x₀) ((hM.pow 0).nonneg x₀)
        ((hM.pow 1).row_sum x₀) ((hM.pow 0).row_sum x₀)
    | succ t ih =>
      have hmul (k : ℕ) (z : S) : (M ^ (k + 1)) x₀ z = (((M ^ k) x₀) ᵥ* M) z := by
        rw [pow_succ, Matrix.mul_apply]; rfl
      calc
        ∑ z : S, |(M ^ (t + 2)) x₀ z - (M ^ (t + 1)) x₀ z|
          = ∑ z : S, |(((M ^ (t + 1)) x₀) ᵥ* M) z - (((M ^ t) x₀) ᵥ* M) z| :=
            Finset.sum_congr rfl fun z _ ↦ by rw [hmul (t + 1) z, hmul t z]
        _ ≤ (1 / 4 : ℝ) * ∑ z : S, |(M ^ (t + 1)) x₀ z - (M ^ t) x₀ z| :=
            hcontr _ _ (by rw [(hM.pow (t + 1)).row_sum x₀, (hM.pow t).row_sum x₀])
        _ ≤ (1 / 4 : ℝ) * (2 * (1 / 4 : ℝ) ^ t) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 2 * (1 / 4 : ℝ) ^ (t + 1) := by rw [pow_succ']; ring
  refine cauchySeq_of_le_geometric (1 / 4 : ℝ) 2 (by norm_num) fun t ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)).trans (hstep t)

/-- Doeblin minorization implies geometric mixing with parameter $t_{\mathrm{mix}} = 1$: if a
row-stochastic matrix $M$ admits a nonnegative minorizing vector $\eta$ with
$\sum_x \eta(x) \ge 3/4$ and $\eta(x) \le M(s, x)$ for all $s, x$, then $M$ is geometrically mixing
with $t_{\mathrm{mix}} = 1$. -/
theorem exists_isGeometricallyMixingChain_of_doeblin [Nonempty S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {η : S → ℝ} (_ : ∀ x, 0 ≤ η x)
    (hη_sum : (3 / 4 : ℝ) ≤ ∑ x : S, η x) (hη_le : ∀ s x, η x ≤ M s x) :
    ∃ μ : S → ℝ, IsGeometricallyMixingChain M μ 1 := by
  have hcontr : ∀ p q : S → ℝ, ∑ x : S, p x = ∑ x : S, q x →
      ∑ y : S, |(p ᵥ* M) y - (q ᵥ* M) y| ≤ (1 / 4 : ℝ) * ∑ x : S, |p x - q x| := fun _ _ ↦
    doeblin_l1_contraction hM hη_sum hη_le
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let μ : S → ℝ := fun y ↦ limUnder atTop (fun t : ℕ ↦ (M ^ t) s₀ y)
  have hlim (y : S) : Tendsto (fun t : ℕ ↦ (M ^ t) s₀ y) atTop (𝓝 (μ y)) :=
    (cauchySeq_pow_of_dobrushin hM hcontr s₀ y).tendsto_limUnder
  have hμ_prob : IsProbDist μ := by
    refine isProbDist_iff.mpr ⟨fun y ↦ ge_of_tendsto (hlim y)
      (Eventually.of_forall fun t ↦ (hM.pow t).nonneg s₀ y), ?_⟩
    have hsum_lim : Tendsto (fun t : ℕ ↦ ∑ y : S, (M ^ t) s₀ y) atTop (𝓝 (∑ y : S, μ y)) :=
      tendsto_finsetSum Finset.univ fun y _ ↦ hlim y
    have hconst : (fun t : ℕ ↦ ∑ y : S, (M ^ t) s₀ y) = fun _ ↦ (1 : ℝ) :=
      funext fun t ↦ (hM.pow t).row_sum s₀
    exact tendsto_nhds_unique (hconst ▸ hsum_lim) tendsto_const_nhds
  have hμ_stat : IsStationaryMeasure M μ := by
    rw [isStationaryMeasure_iff]; ext y
    have hmul := tendsto_finsetSum Finset.univ fun x _ ↦
      (hlim x).mul (tendsto_const_nhds (x := M x y))
    have hshift : (fun t : ℕ ↦ ∑ x : S, (M ^ t) s₀ x * M x y) = fun t ↦ (M ^ (t + 1)) s₀ y :=
      funext fun t ↦ by rw [pow_succ, Matrix.mul_apply]
    have hmul' : Tendsto (fun t : ℕ ↦ (M ^ (t + 1)) s₀ y) atTop (𝓝 (∑ x : S, μ x * M x y)) :=
      hshift ▸ hmul
    exact tendsto_nhds_unique hmul' ((hlim y).comp (tendsto_add_atTop_nat 1))
  have hdecay : ∀ (t : ℕ) (s : S), ∑ s' : S, |(M ^ t) s s' - μ s'| ≤ 2 * (1 / 4 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro s
      simpa using l1_sub_le_two_of_nonneg_sum_one
        ((hM.pow 0).nonneg s) hμ_prob.nonneg ((hM.pow 0).row_sum s) hμ_prob.sum_eq_one
    | succ t ih =>
      intro s
      have hpow_row (s' : S) : (M ^ (t + 1)) s s' = (((M ^ t) s) ᵥ* M) s' := by
        rw [pow_succ, Matrix.mul_apply]; rfl
      have hstat_y (s' : S) : μ s' = (μ ᵥ* M) s' :=
        congrFun ((isStationaryMeasure_iff M μ).mp hμ_stat).symm s'
      calc
        ∑ s' : S, |(M ^ (t + 1)) s s' - μ s'|
          = ∑ s' : S, |(((M ^ t) s) ᵥ* M) s' - (μ ᵥ* M) s'| :=
            Finset.sum_congr rfl fun s' _ ↦ by rw [hpow_row s', hstat_y s']
        _ ≤ (1 / 4 : ℝ) * ∑ s' : S, |(M ^ t) s s' - μ s'| :=
            hcontr _ _ (by rw [(hM.pow t).row_sum s, hμ_prob.sum_eq_one])
        _ ≤ (1 / 4 : ℝ) * (2 * (1 / 4 : ℝ) ^ t) := mul_le_mul_of_nonneg_left (ih s) (by norm_num)
        _ = 2 * (1 / 4 : ℝ) ^ (t + 1) := by rw [pow_succ']; ring
  refine ⟨μ, by norm_num, hM, hμ_prob, hμ_stat, fun t s ↦ ?_⟩
  simpa using hdecay t s

section StateActionProjection

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- State-action to state power projection identity: averaging `(saPolicyMatrix P π ^ t)` over
initial action `a ~ π(s)` and summing over target action `a'` yields `(statePolicyMatrix P π ^ t)`.
-/
theorem pow_statePolicyMatrix_eq_sum_pow_saPolicyMatrix (P : S → A → PMF S) (π : S → PMF A)
    (t : ℕ) (s s' : S) :
    (statePolicyMatrix P π ^ t) s s' =
      ∑ a : A, (π s a).toReal * ∑ a' : A, (saPolicyMatrix P π ^ t) (s, a) (s', a') := by
  induction t generalizing s s' with
  | zero =>
    by_cases hs : s = s'
    · simp [hs, Matrix.one_apply, PMF.sum_toReal_eq_one]
    · simp [hs]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [statePolicyMatrix_apply, ih]
    have hstep (a : A) :
        (∑ a' : A, (saPolicyMatrix P π ^ (t + 1)) (s, a) (s', a')) =
          ∑ u : S, (P s a u).toReal *
            ∑ b : A, (π u b).toReal * ∑ a' : A, (saPolicyMatrix P π ^ t) (u, b) (s', a') := by
      calc
        ∑ a' : A, (saPolicyMatrix P π ^ (t + 1)) (s, a) (s', a')
          = ∑ a' : A, ∑ u : S, ∑ b : A,
              (P s a u).toReal * ((π u b).toReal * (saPolicyMatrix P π ^ t) (u, b) (s', a')) := by
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              rw [saPolicyMatrix_apply, mul_assoc]
        _ = ∑ u : S, (P s a u).toReal *
              ∑ b : A, (π u b).toReal * ∑ a' : A, (saPolicyMatrix P π ^ t) (u, b) (s', a') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hstep, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ mul_assoc _ _ _

/-- Geometric mixing of `saPolicyMatrix P π` with $\mu$ projects directly to geometric mixing of
`statePolicyMatrix P π` with `stateMarginalOfSA μ` at the same mixing time parameter. -/
theorem isGeometricallyMixingChain_statePolicyMatrix {P : S → A → PMF S} {π : S → PMF A}
    {μ : S × A → ℝ} {tMix : ℝ} (h : IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) :
    IsGeometricallyMixingChain (statePolicyMatrix P π) (stateMarginalOfSA μ) tMix := by
  refine ⟨h.pos_tMix, isStochasticMatrix_statePolicyMatrix P π,
    isProbDist_stateMarginalOfSA h.isProbDist,
    isStationaryMeasure_stateMarginalOfSA h.isStationaryMeasure, fun t s ↦ ?_⟩
  have hterm (s' : S) :
      |(statePolicyMatrix P π ^ t) s s' - stateMarginalOfSA μ s'| ≤
        ∑ a : A, (π s a).toReal *
          ∑ a' : A, |(saPolicyMatrix P π ^ t) (s, a) (s', a') - μ (s', a')| := by
    rw [pow_statePolicyMatrix_eq_sum_pow_saPolicyMatrix, stateMarginalOfSA_apply]
    have hdiff : ∑ a : A, (π s a).toReal * ∑ a' : A, (saPolicyMatrix P π ^ t) (s, a) (s', a') -
          ∑ a' : A, μ (s', a') =
        ∑ a : A, (π s a).toReal *
          ∑ a' : A, ((saPolicyMatrix P π ^ t) (s, a) (s', a') - μ (s', a')) := by
      have h1 : ∑ a' : A, μ (s', a') = ∑ a : A, (π s a).toReal * ∑ a' : A, μ (s', a') := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ENNReal.toReal_nonneg
  calc
    ∑ s' : S, |(statePolicyMatrix P π ^ t) s s' - stateMarginalOfSA μ s'|
      ≤ ∑ s' : S, ∑ a : A, (π s a).toReal *
          ∑ a' : A, |(saPolicyMatrix P π ^ t) (s, a) (s', a') - μ (s', a')| :=
        Finset.sum_le_sum fun s' _ ↦ hterm s'
    _ = ∑ a : A, (π s a).toReal *
          ∑ sa' : S × A, |(saPolicyMatrix P π ^ t) (s, a) sa' - μ sa'| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ ∑ a : A, (π s a).toReal * (2 * (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix)) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (h.2.2.2.2 t (s, a)) ENNReal.toReal_nonneg
    _ = 2 * (1 / 4 : ℝ) ^ Int.floor ((t : ℝ) / tMix) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- An MDP kernel $P$ satisfies uniform geometric mixing with mixing time $t_{\mathrm{mix}} > 0$
if every stationary randomized policy $\pi$ induces a geometrically mixing state-action chain
`saPolicyMatrix P π` with parameter $t_{\mathrm{mix}}$. -/
def IsUniformlyMixingPolicy (P : S → A → PMF S) (tMix : ℝ) : Prop :=
  0 < tMix ∧
    ∀ π : S → PMF A, ∃ μ : S × A → ℝ, IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix

/-- Definitional unfolding of `ProbabilityTheory.IsUniformlyMixingPolicy`. -/
lemma isUniformlyMixingPolicy_def (P : S → A → PMF S) (tMix : ℝ) :
    IsUniformlyMixingPolicy P tMix =
      (0 < tMix ∧
        ∀ π : S → PMF A, ∃ μ : S × A → ℝ,
          IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) :=
  (rfl)

/-- Characterization of `ProbabilityTheory.IsUniformlyMixingPolicy`. -/
@[simp, grind =]
lemma isUniformlyMixingPolicy_iff (P : S → A → PMF S) (tMix : ℝ) :
    IsUniformlyMixingPolicy P tMix ↔
      0 < tMix ∧
        ∀ π : S → PMF A, ∃ μ : S × A → ℝ,
          IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix :=
  Iff.rfl

/-- Doeblin minorization for MDPs: if there exists a nonnegative vector $\eta : S \to \mathbb{R}$
with $\sum_{s'} \eta(s') \ge 3/4$ and $\eta(s') \le P(s' \mid s, a)$ uniformly across all
$(s, a, s')$, then $P$ is uniformly mixing with $t_{\mathrm{mix}} = 1$. -/
theorem isUniformlyMixingPolicy_of_doeblin [Nonempty S] [Nonempty A] {P : S → A → PMF S}
    {η : S → ℝ} (hη₀ : ∀ s', 0 ≤ η s') (hη_sum : (3 / 4 : ℝ) ≤ ∑ s' : S, η s')
    (hη_le : ∀ s a s', η s' ≤ (P s a s').toReal) :
    IsUniformlyMixingPolicy P 1 := by
  refine ⟨by norm_num, fun π ↦ ?_⟩
  refine exists_isGeometricallyMixingChain_of_doeblin (isStochasticMatrix_saPolicyMatrix P π)
    (η := fun sa' ↦ η sa'.1 * (π sa'.1 sa'.2).toReal)
    (fun sa' ↦ mul_nonneg (hη₀ sa'.1) ENNReal.toReal_nonneg) ?_ ?_
  · rw [Fintype.sum_prod_type]
    simpa [← Finset.mul_sum, PMF.sum_toReal_eq_one] using hη_sum
  · exact fun sa sa' ↦ mul_le_mul_of_nonneg_right (hη_le sa.1 sa.2 sa'.1) ENNReal.toReal_nonneg

end StateActionProjection

end GeometricMixing

/-! ### 4. Finite-Horizon Cesàro Averages and Asymptotic Average Policy Values -/

section StatePolicyRewardDefs

variable {S A : Type*} [Fintype A]

/-- Expected one-step reward $r_\pi(s) = \sum_{a \in A} \pi(a \mid s)\,r(s, a)$ under a policy
$\pi$. -/
def statePolicyReward (π : S → PMF A) (r : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, (π s a).toReal * r s a

/-- Definitional unfolding of `ProbabilityTheory.statePolicyReward`. -/
lemma statePolicyReward_def (π : S → PMF A) (r : S → A → ℝ) :
    statePolicyReward π r = fun s ↦ ∑ a : A, (π s a).toReal * r s a :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.statePolicyReward`. -/
@[simp, grind =]
lemma statePolicyReward_apply (π : S → PMF A) (r : S → A → ℝ) (s : S) :
    statePolicyReward π r s = ∑ a : A, (π s a).toReal * r s a :=
  (rfl)

end StatePolicyRewardDefs

section CesaroAverageValue

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Finite-horizon $H$-step Cesàro average expected reward from initial state $s$ under policy
$\pi$. -/
def finiteHorizonAvgStateVal (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (H : ℕ)
    (s : S) : ℝ :=
  (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, ((statePolicyMatrix P π ^ t) *ᵥ statePolicyReward π r) s

/-- Definitional unfolding of `ProbabilityTheory.finiteHorizonAvgStateVal`. -/
lemma finiteHorizonAvgStateVal_def (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A)
    (H : ℕ) :
    finiteHorizonAvgStateVal P r π H = fun s ↦
      (1 / (H : ℝ)) *
        ∑ t ∈ Finset.range H, ((statePolicyMatrix P π ^ t) *ᵥ statePolicyReward π r) s :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.finiteHorizonAvgStateVal`. -/
@[simp, grind =]
lemma finiteHorizonAvgStateVal_apply (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A)
    (H : ℕ) (s : S) :
    finiteHorizonAvgStateVal P r π H s =
      (1 / (H : ℝ)) *
        ∑ t ∈ Finset.range H, ((statePolicyMatrix P π ^ t) *ᵥ statePolicyReward π r) s :=
  (rfl)

/-- Finite-horizon $H$-step Cesàro average expected reward from initial state-action pair $(s, a)$
under policy $\pi$. -/
def finiteHorizonAvgActionVal [DecidableEq A] (P : S → A → PMF S) (r : S → A → ℝ)
    (π : S → PMF A) (H : ℕ) (sa : S × A) : ℝ :=
  (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, ((saPolicyMatrix P π ^ t) *ᵥ Function.uncurry r) sa

/-- Definitional unfolding of `ProbabilityTheory.finiteHorizonAvgActionVal`. -/
lemma finiteHorizonAvgActionVal_def [DecidableEq A] (P : S → A → PMF S) (r : S → A → ℝ)
    (π : S → PMF A) (H : ℕ) :
    finiteHorizonAvgActionVal P r π H = fun sa ↦
      (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, ((saPolicyMatrix P π ^ t) *ᵥ Function.uncurry r) sa :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.finiteHorizonAvgActionVal`. -/
@[simp, grind =]
lemma finiteHorizonAvgActionVal_apply [DecidableEq A] (P : S → A → PMF S) (r : S → A → ℝ)
    (π : S → PMF A) (H : ℕ) (sa : S × A) :
    finiteHorizonAvgActionVal P r π H sa =
      (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, ((saPolicyMatrix P π ^ t) *ᵥ Function.uncurry r) sa :=
  (rfl)

/-- Asymptotic average-reward state value $v^\pi(s) = \lim_{H \to \infty} V_H^\pi(s)$ of policy
$\pi$ starting from state $s$. -/
def avgPolicyValue (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S) : ℝ :=
  Filter.limUnder Filter.atTop (fun H ↦ finiteHorizonAvgStateVal P r π H s)

/-- Definitional unfolding of `ProbabilityTheory.avgPolicyValue`. -/
lemma avgPolicyValue_def (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) :
    avgPolicyValue P r π =
      fun s ↦ Filter.limUnder Filter.atTop (fun H ↦ finiteHorizonAvgStateVal P r π H s) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.avgPolicyValue`. -/
@[simp, grind =]
lemma avgPolicyValue_apply (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (s : S) :
    avgPolicyValue P r π s =
      Filter.limUnder Filter.atTop (fun H ↦ finiteHorizonAvgStateVal P r π H s) :=
  (rfl)

/-- Asymptotic average-reward action value $Q^\pi(s, a) = \lim_{H \to \infty} Q_H^\pi(s, a)$ of
policy $\pi$ starting from state-action pair $(s, a)$. -/
def avgPolicyQValue [DecidableEq A] (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A)
    (sa : S × A) : ℝ :=
  Filter.limUnder Filter.atTop (fun H ↦ finiteHorizonAvgActionVal P r π H sa)

/-- Definitional unfolding of `ProbabilityTheory.avgPolicyQValue`. -/
lemma avgPolicyQValue_def [DecidableEq A] (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) :
    avgPolicyQValue P r π =
      fun sa ↦ Filter.limUnder Filter.atTop (fun H ↦ finiteHorizonAvgActionVal P r π H sa) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.avgPolicyQValue`. -/
@[simp, grind =]
lemma avgPolicyQValue_apply [DecidableEq A] (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A)
    (sa : S × A) :
    avgPolicyQValue P r π sa =
      Filter.limUnder Filter.atTop (fun H ↦ finiteHorizonAvgActionVal P r π H sa) :=
  (rfl)

omit [DecidableEq S] in
private lemma avgAction_saPolicyMatrix_mulVec (P : S → A → PMF S) (π : S → PMF A)
    (Q : S × A → ℝ) (s : S) :
    (∑ a : A, (π s a).toReal * (saPolicyMatrix P π *ᵥ Q) (s, a)) =
      (statePolicyMatrix P π *ᵥ (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q (s', a'))) s := by
  simp only [Matrix.mulVec, dotProduct, saPolicyMatrix_apply, statePolicyMatrix_apply,
    Fintype.sum_prod_type]
  calc
    ∑ a : A, (π s a).toReal * ∑ s' : S, ∑ a' : A, (P s a s').toReal * (π s' a').toReal * Q (s', a')
      = ∑ a : A, ∑ s' : S, (π s a).toReal * (P s a s').toReal *
          ∑ a' : A, (π s' a').toReal * Q (s', a') := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ ↦ by ring
    _ = ∑ s' : S, (∑ a : A, (π s a).toReal * (P s a s').toReal) *
          ∑ a' : A, (π s' a').toReal * Q (s', a') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ ↦ (Finset.sum_mul ..).symm

private lemma avgAction_pow_saPolicyMatrix_mulVec [DecidableEq A] (P : S → A → PMF S)
    (π : S → PMF A) (t : ℕ) (Q : S × A → ℝ) (s : S) :
    (∑ a : A, (π s a).toReal * ((saPolicyMatrix P π ^ t) *ᵥ Q) (s, a)) =
      ((statePolicyMatrix P π ^ t) *ᵥ (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q (s', a'))) s := by
  induction t generalizing Q s with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, pow_succ, ← Matrix.mulVec_mulVec, ih]
    congr 2
    ext s'
    exact avgAction_saPolicyMatrix_mulVec P π Q s'

/-- Averaging the finite-horizon state-action value over $a \sim \pi(\cdot \mid s)$ recovers the
finite-horizon state value. -/
theorem sum_finiteHorizonAvgActionVal_eq_finiteHorizonAvgStateVal [DecidableEq A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (H : ℕ) (s : S) :
    ∑ a : A, (π s a).toReal * finiteHorizonAvgActionVal P r π H (s, a) =
      finiteHorizonAvgStateVal P r π H s := by
  simp only [finiteHorizonAvgActionVal_apply, finiteHorizonAvgStateVal_apply]
  calc
    ∑ a : A, (π s a).toReal *
        ((1 / (H : ℝ)) *
          ∑ t ∈ Finset.range H, ((saPolicyMatrix P π ^ t) *ᵥ Function.uncurry r) (s, a))
      = (1 / (H : ℝ)) * ∑ t ∈ Finset.range H,
          ∑ a : A, (π s a).toReal * ((saPolicyMatrix P π ^ t) *ᵥ Function.uncurry r) (s, a) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (1 / (H : ℝ)) * ∑ t ∈ Finset.range H,
          ((statePolicyMatrix P π ^ t) *ᵥ statePolicyReward π r) s := by
        refine congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_)
        rw [statePolicyReward_def]
        exact avgAction_pow_saPolicyMatrix_mulVec P π t (Function.uncurry r) s

omit [DecidableEq S] in
private lemma cesaro_pow_mulVec_eq {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (v : X → ℝ) (H : ℕ) (x : X) :
    (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, ((M ^ t) *ᵥ v) x =
      ∑ y : X, ((1 / (H : ℝ)) * ∑ t ∈ Finset.range H, (M ^ t) x y) * v y := by
  calc
    (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, ((M ^ t) *ᵥ v) x
      = (1 / (H : ℝ)) * ∑ y : X, (∑ t ∈ Finset.range H, (M ^ t) x y) * v y := by
        simp_rw [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm)
    _ = ∑ y : X, ((1 / (H : ℝ)) * ∑ t ∈ Finset.range H, (M ^ t) x y) * v y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Under geometric mixing of `saPolicyMatrix P π` with stationary distribution $\mu$, the
finite-horizon Cesàro state value `finiteHorizonAvgStateVal P r π H s` converges as $H \to \infty$
to $\sum_{(s', a')} \mu(s', a')\,r(s', a')$, independently of the initial state $s$. -/
theorem tendsto_finiteHorizonAvgStateVal_of_isGeometricallyMixingChain [DecidableEq A]
    {P : S → A → PMF S} (r : S → A → ℝ) {π : S → PMF A} {μ : S × A → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) (s : S) :
    Tendsto (fun H : ℕ ↦ finiteHorizonAvgStateVal P r π H s) atTop
      (𝓝 (∑ sa : S × A, μ sa * r sa.1 sa.2)) := by
  have hm := isGeometricallyMixingChain_statePolicyMatrix h
  have hU := isUnichain_of_isGeometricallyMixingChain hm
  have hstat : hU.stationary = stateMarginalOfSA μ :=
    stationary_eq_of_isGeometricallyMixingChain hm
  have hfac := eq_saStationaryOfState_stateMarginalOfSA h.isStationaryMeasure
  have hsum_eq :
      ∑ s' : S, stateMarginalOfSA μ s' * statePolicyReward π r s' =
        ∑ sa : S × A, μ sa * r sa.1 sa.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [statePolicyReward_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    have hs' : μ (s', a') = stateMarginalOfSA μ s' * (π s' a').toReal := by
      simpa [saStationaryOfState_apply] using congrFun hfac (s', a')
    rw [hs', mul_assoc]
  rw [← hsum_eq]
  simp_rw [finiteHorizonAvgStateVal_apply, cesaro_pow_mulVec_eq]
  exact tendsto_finsetSum Finset.univ fun s' _ ↦
    (hstat ▸ hU.tendsto_cesaro_pow s s').mul tendsto_const_nhds

/-- Under geometric mixing of `saPolicyMatrix P π` with stationary distribution $\mu$, the
finite-horizon Cesàro action value `finiteHorizonAvgActionVal P r π H sa` converges as
$H \to \infty$ to $\sum_{(s', a')} \mu(s', a')\,r(s', a')$, independently of the initial pair
`sa`. -/
theorem tendsto_finiteHorizonAvgActionVal_of_isGeometricallyMixingChain [DecidableEq A]
    {P : S → A → PMF S} (r : S → A → ℝ) {π : S → PMF A} {μ : S × A → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) (sa : S × A) :
    Tendsto (fun H : ℕ ↦ finiteHorizonAvgActionVal P r π H sa) atTop
      (𝓝 (∑ sa' : S × A, μ sa' * r sa'.1 sa'.2)) := by
  have hU := isUnichain_of_isGeometricallyMixingChain h
  have hstat : hU.stationary = μ := stationary_eq_of_isGeometricallyMixingChain h
  simp_rw [finiteHorizonAvgActionVal_apply, cesaro_pow_mulVec_eq, Function.uncurry_def]
  exact tendsto_finsetSum Finset.univ fun sa' _ ↦
    (hstat ▸ hU.tendsto_cesaro_pow sa sa').mul tendsto_const_nhds

/-- Under geometric mixing, `avgPolicyValue P r π s` equals the stationary expected reward
$\sum_{sa} \mu(sa)\,r(sa.1, sa.2)$. -/
theorem avgPolicyValue_eq_sum_of_isGeometricallyMixingChain [DecidableEq A]
    {P : S → A → PMF S} (r : S → A → ℝ) {π : S → PMF A} {μ : S × A → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) (s : S) :
    avgPolicyValue P r π s = ∑ sa : S × A, μ sa * r sa.1 sa.2 := by
  rw [avgPolicyValue_apply]
  exact (tendsto_finiteHorizonAvgStateVal_of_isGeometricallyMixingChain r h s).limUnder_eq

/-- Under geometric mixing, `avgPolicyQValue P r π sa` equals the stationary expected reward
$\sum_{sa'} \mu(sa')\,r(sa'.1, sa'.2)$. -/
theorem avgPolicyQValue_eq_sum_of_isGeometricallyMixingChain [DecidableEq A]
    {P : S → A → PMF S} (r : S → A → ℝ) {π : S → PMF A} {μ : S × A → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) (sa : S × A) :
    avgPolicyQValue P r π sa = ∑ sa' : S × A, μ sa' * r sa'.1 sa'.2 := by
  rw [avgPolicyQValue_apply]
  exact (tendsto_finiteHorizonAvgActionVal_of_isGeometricallyMixingChain r h sa).limUnder_eq

/-- Under geometric mixing, the asymptotic state value and state-action value coincide at all
initial states and actions. -/
theorem avgPolicyValue_eq_avgPolicyQValue_of_isGeometricallyMixingChain [DecidableEq A]
    {P : S → A → PMF S} (r : S → A → ℝ) {π : S → PMF A} {μ : S × A → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) (s : S) (sa : S × A) :
    avgPolicyValue P r π s = avgPolicyQValue P r π sa := by
  rw [avgPolicyValue_eq_sum_of_isGeometricallyMixingChain r h s,
    avgPolicyQValue_eq_sum_of_isGeometricallyMixingChain r h sa]

/-- Initial state independence of `avgPolicyValue` under geometric mixing. -/
theorem avgPolicyValue_indep_of_isGeometricallyMixingChain [DecidableEq A]
    {P : S → A → PMF S} (r : S → A → ℝ) {π : S → PMF A} {μ : S × A → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) (s₁ s₂ : S) :
    avgPolicyValue P r π s₁ = avgPolicyValue P r π s₂ := by
  rw [avgPolicyValue_eq_sum_of_isGeometricallyMixingChain r h s₁,
    avgPolicyValue_eq_sum_of_isGeometricallyMixingChain r h s₂]

/-- Initial state-action independence of `avgPolicyQValue` under geometric mixing. -/
theorem avgPolicyQValue_indep_of_isGeometricallyMixingChain [DecidableEq A]
    {P : S → A → PMF S} (r : S → A → ℝ) {π : S → PMF A} {μ : S × A → ℝ} {tMix : ℝ}
    (h : IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix) (sa₁ sa₂ : S × A) :
    avgPolicyQValue P r π sa₁ = avgPolicyQValue P r π sa₂ := by
  rw [avgPolicyQValue_eq_sum_of_isGeometricallyMixingChain r h sa₁,
    avgPolicyQValue_eq_sum_of_isGeometricallyMixingChain r h sa₂]

/-- Under uniform geometric mixing of an MDP kernel $P$, every stationary policy $\pi$ has a
state-independent and action-independent asymptotic average reward equal to its unique stationary
expected reward. -/
theorem avgPolicyValue_eq_avgPolicyQValue_of_isUniformlyMixingPolicy [DecidableEq A]
    {P : S → A → PMF S} {tMix : ℝ} (hP : IsUniformlyMixingPolicy P tMix) (r : S → A → ℝ)
    (π : S → PMF A) :
    ∃ μ : S × A → ℝ, IsGeometricallyMixingChain (saPolicyMatrix P π) μ tMix ∧
      ∀ (s : S) (sa : S × A),
        avgPolicyValue P r π s = avgPolicyQValue P r π sa ∧
          avgPolicyQValue P r π sa = ∑ sa' : S × A, μ sa' * r sa'.1 sa'.2 := by
  obtain ⟨μ, hμ⟩ := hP.2 π
  exact ⟨μ, hμ, fun s sa ↦
    ⟨avgPolicyValue_eq_avgPolicyQValue_of_isGeometricallyMixingChain r hμ s sa,
      avgPolicyQValue_eq_sum_of_isGeometricallyMixingChain r hμ sa⟩⟩

end CesaroAverageValue

/-! ### 5. Non-Degenerate `Fin 2` Witnesses -/

section Witnesses

private lemma isProbDist_fin_two_of_add {p : Fin 2 → ℝ} (h0 : 0 ≤ p 0) (h1 : 0 ≤ p 1)
    (hsum : p 0 + p 1 = 1) :
    IsProbDist p :=
  isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> assumption,
    by rw [Fin.sum_univ_two]; exact hsum⟩

private def pmfFinTwo (p0 p1 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (hsum : p0 + p1 = 1) :
    PMF (Fin 2) :=
  (isProbDist_fin_two_of_add (p := fun i : Fin 2 ↦ if i = 0 then p0 else p1)
    (by simpa using h0) (by simpa using h1) (by simpa using hsum)).toPMF

private lemma toReal_pmfFinTwo (p0 p1 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (hsum : p0 + p1 = 1)
    (i : Fin 2) :
    (pmfFinTwo p0 p1 h0 h1 hsum i).toReal = if i = 0 then p0 else p1 := by
  rw [pmfFinTwo, IsProbDist.toReal_toPMF_apply]

/-- Positive non-degenerate `Fin 2 × Fin 2` witness: an action- and state-dependent kernel $P$ and
uniform policy $\pi$ whose non-rank-one state-action matrix `saPolicyMatrix P π` mixes in two
steps (`tMix = 1`), attaining equality in the $t = 1$ mixing bound. -/
theorem exists_isGeometricallyMixingChain_saPolicyMatrix_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (π : Fin 2 → PMF (Fin 2)) (μ : Fin 2 × Fin 2 → ℝ),
      IsGeometricallyMixingChain (saPolicyMatrix P π) μ 1 ∧
        P 0 0 ≠ P 0 1 ∧
        (saPolicyMatrix P π) (0, 0) (0, 0) ≠ (saPolicyMatrix P π) (1, 0) (0, 0) := by
  let p34 := pmfFinTwo (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  let p14 := pmfFinTwo (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  let punif := pmfFinTwo (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun s a ↦ if s = a then p34 else p14
  let π : Fin 2 → PMF (Fin 2) := fun _ ↦ punif
  let μ : Fin 2 × Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hp34 : ∀ i, (p34 i).toReal = if i = 0 then 3 / 4 else 1 / 4 :=
    fun i ↦ toReal_pmfFinTwo _ _ _ _ _ i
  have hp14 : ∀ i, (p14 i).toReal = if i = 0 then 1 / 4 else 3 / 4 :=
    fun i ↦ toReal_pmfFinTwo _ _ _ _ _ i
  have hpunif : ∀ i, (punif i).toReal = 1 / 2 := fun i ↦ by
    rw [toReal_pmfFinTwo]; split_ifs <;> rfl
  have hM2 (sa sa'' : Fin 2 × Fin 2) : (saPolicyMatrix P π ^ 2) sa sa'' = 1 / 4 := by
    rcases sa with ⟨s, a⟩; rcases sa'' with ⟨s'', a''⟩
    rw [pow_two, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [saPolicyMatrix_apply, P, π, hpunif]
    fin_cases s <;> fin_cases a <;> fin_cases s'' <;>
      norm_num [Fin.sum_univ_two, hp34, hp14]
  have hMt : ∀ (t : ℕ) (sa sa' : Fin 2 × Fin 2), 2 ≤ t →
      (saPolicyMatrix P π ^ t) sa sa' = 1 / 4 := by
    intro t
    induction t with
    | zero => intro _ _ ht; omega
    | succ t ih =>
      intro sa sa' ht
      rcases eq_or_lt_of_le ht with h2 | hgt
      · cases h2; exact hM2 sa sa'
      · rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [ih _ _ (by omega : 2 ≤ t), ← Finset.sum_mul]
        have hrow := (isStochasticMatrix_saPolicyMatrix P π).row_sum sa
        rw [Fintype.sum_prod_type] at hrow
        simpa using congrArg (· * (1 / 4 : ℝ)) hrow
  have hμ_prob : IsProbDist μ := isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num, by rw [Fintype.sum_prod_type]; norm_num [μ, Fin.sum_univ_two]⟩
  have hμ_stat : IsStationaryMeasure (saPolicyMatrix P π) μ := by
    rw [isStationaryMeasure_iff]; ext ⟨s', a'⟩
    simp only [Matrix.vecMul, dotProduct, saPolicyMatrix_apply, Fintype.sum_prod_type, P, π, μ,
      hpunif]
    fin_cases s' <;> norm_num [Fin.sum_univ_two, hp34, hp14]
  refine ⟨P, π, μ, ⟨by norm_num, isStochasticMatrix_saPolicyMatrix P π, hμ_prob, hμ_stat, ?_⟩,
    fun h ↦ by
      have := congrArg (fun q : PMF (Fin 2) ↦ (q 0).toReal) h
      norm_num [P, hp34, hp14] at this,
    by simp only [saPolicyMatrix_apply, P, π, hpunif]; norm_num [hp34, hp14]⟩
  intro t sa
  have hfloor : Int.floor ((t : ℝ) / 1) = (t : ℤ) := by simp
  rw [hfloor, zpow_natCast]
  rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
  · have ht : t = 0 := by omega
    subst ht; rcases sa with ⟨s, a⟩
    fin_cases s <;> fin_cases a <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, μ]
  · rcases sa with ⟨s, a⟩
    fin_cases s <;> fin_cases a <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, saPolicyMatrix_apply, P, π, μ,
        hpunif, hp34, hp14]
  · have hsum0 : ∑ sa' : Fin 2 × Fin 2, |(saPolicyMatrix P π ^ t) sa sa' - μ sa'| = 0 :=
      Finset.sum_eq_zero fun sa' _ ↦ by rw [hMt t sa sa' ht2]; norm_num [μ]
    rw [hsum0]; positivity

/-- Positive non-degenerate `Fin 2` uniform mixing witness via Doeblin minorization (`tMix = 1`),
with action- and state-dependent transition probabilities. -/
theorem exists_isUniformlyMixingPolicy_fin_two :
    ∃ P : Fin 2 → Fin 2 → PMF (Fin 2),
      IsUniformlyMixingPolicy P 1 ∧ P 0 0 ≠ P 0 1 ∧ P 0 0 ≠ P 1 0 := by
  let p58 := pmfFinTwo (5 / 8) (3 / 8) (by norm_num) (by norm_num) (by norm_num)
  let p38 := pmfFinTwo (3 / 8) (5 / 8) (by norm_num) (by norm_num) (by norm_num)
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun s a ↦ if s = a then p58 else p38
  have hp58 : ∀ i, (p58 i).toReal = if i = 0 then 5 / 8 else 3 / 8 :=
    fun i ↦ toReal_pmfFinTwo _ _ _ _ _ i
  have hp38 : ∀ i, (p38 i).toReal = if i = 0 then 3 / 8 else 5 / 8 :=
    fun i ↦ toReal_pmfFinTwo _ _ _ _ _ i
  refine ⟨P, isUniformlyMixingPolicy_of_doeblin (η := fun _ : Fin 2 ↦ (3 / 8 : ℝ))
    (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_two]) (fun s a s' ↦ ?_),
    fun h ↦ by
      have := congrArg (fun q : PMF (Fin 2) ↦ (q 0).toReal) h
      norm_num [P, hp58, hp38] at this,
    fun h ↦ by
      have := congrArg (fun q : PMF (Fin 2) ↦ (q 0).toReal) h
      norm_num [P, hp58, hp38] at this⟩
  fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [P, hp58, hp38]

/-- Negative witness: the periodic 2-cycle `swapMatrixFinTwo` fails `IsGeometricallyMixingChain`
for every distribution $\mu$ and mixing time $t_{\mathrm{mix}}$. -/
theorem not_isGeometricallyMixingChain_swapMatrixFinTwo (μ : Fin 2 → ℝ) (tMix : ℝ) :
    ¬ IsGeometricallyMixingChain swapMatrixFinTwo μ tMix := by
  intro h
  have hsq : swapMatrixFinTwo ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, swapMatrixFinTwo_apply]
  have hlim := tendsto_pow_entry_of_isGeometricallyMixingChain h 0 0
  have heven : Tendsto (fun k : ℕ ↦ (swapMatrixFinTwo ^ (2 * k)) 0 0) atTop (𝓝 (μ 0)) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hk ↦ by omega⟩)
  have hodd : Tendsto (fun k : ℕ ↦ (swapMatrixFinTwo ^ (2 * k + 1)) 0 0) atTop (𝓝 (μ 0)) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hk ↦ by omega⟩)
  have heven_eq : (fun k : ℕ ↦ (swapMatrixFinTwo ^ (2 * k)) 0 0) = fun _ ↦ (1 : ℝ) := by
    ext k; rw [pow_mul, hsq, one_pow]; simp
  have hodd_eq : (fun k : ℕ ↦ (swapMatrixFinTwo ^ (2 * k + 1)) 0 0) = fun _ ↦ (0 : ℝ) := by
    ext k
    rw [pow_add, pow_mul, hsq, one_pow, Matrix.one_mul, pow_one]
    simp [swapMatrixFinTwo_apply]
  have h1 : (1 : ℝ) = μ 0 := tendsto_nhds_unique tendsto_const_nhds (heven_eq ▸ heven)
  have h0 : (0 : ℝ) = μ 0 := tendsto_nhds_unique tendsto_const_nhds (hodd_eq ▸ hodd)
  linarith

/-- Negative MDP witness: a non-degenerate `Fin 2` MDP whose deterministic action $0$ induces
`swapMatrixFinTwo`, so it fails `IsUniformlyMixingPolicy P tMix` for every $t_{\mathrm{mix}}$. -/
theorem exists_not_isUniformlyMixingPolicy_fin_two :
    ∃ P : Fin 2 → Fin 2 → PMF (Fin 2),
      P 0 0 ≠ P 0 1 ∧ ∀ tMix : ℝ, ¬ IsUniformlyMixingPolicy P tMix := by
  let p0 := pmfFinTwo 1 0 (by norm_num) (by norm_num) (by norm_num)
  let p1 := pmfFinTwo 0 1 (by norm_num) (by norm_num) (by norm_num)
  let punif := pmfFinTwo (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let P : Fin 2 → Fin 2 → PMF (Fin 2) :=
    fun s a ↦ if a = 0 then (if s = 0 then p1 else p0) else punif
  have hp0 : ∀ i, (p0 i).toReal = if i = 0 then 1 else 0 :=
    fun i ↦ toReal_pmfFinTwo _ _ _ _ _ i
  have hp1 : ∀ i, (p1 i).toReal = if i = 0 then 0 else 1 :=
    fun i ↦ toReal_pmfFinTwo _ _ _ _ _ i
  have hpunif : ∀ i, (punif i).toReal = 1 / 2 := fun i ↦ by
    rw [toReal_pmfFinTwo]; split_ifs <;> rfl
  refine ⟨P, fun h ↦ by
      have := congrArg (fun q : PMF (Fin 2) ↦ (q 0).toReal) h
      norm_num [P, hp1, hpunif] at this,
    fun tMix hUnif ↦ ?_⟩
  let π0 : Fin 2 → PMF (Fin 2) := fun _ ↦ p0
  obtain ⟨μ, hμ⟩ := hUnif.2 π0
  have hstate := isGeometricallyMixingChain_statePolicyMatrix hμ
  have heq : statePolicyMatrix P π0 = swapMatrixFinTwo := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [statePolicyMatrix_apply, swapMatrixFinTwo_apply, Fin.sum_univ_two, P, π0, hp0, hp1]
  exact not_isGeometricallyMixingChain_swapMatrixFinTwo (stateMarginalOfSA μ) tMix (heq ▸ hstate)

end Witnesses

end ProbabilityTheory
