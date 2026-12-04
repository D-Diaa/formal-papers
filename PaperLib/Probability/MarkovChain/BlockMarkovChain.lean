module

public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Combinatorics.Enumerative.TransitionCount
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import TauCeti.Probability.Kernel.Composition.Power
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Nat

/-!
# Finite-State Block Markov Chains

This module develops the general theory of finite-state Block Markov Chains (BMCs) in
`namespace ProbabilityTheory`, built over canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

Given a finite state space `S`, a finite cluster index set `C`, a cluster assignment `σ : S → C`,
and a cluster-level transition matrix `p : Matrix C C ℝ`, the block transition matrix is
$$P(x, y) = \frac{p(\sigma(x), \sigma(y))}{|\sigma^{-1}(\sigma(y))|}.$$

## Main definitions

* `ProbabilityTheory.blockTransitionMatrix`: the state-level block transition matrix $P$.
* `ProbabilityTheory.blockStationaryDist`: the lifted state-level stationary distribution
  $\Pi(x) = \pi(\sigma(x)) / |\sigma^{-1}(\sigma(x))|$.
* `ProbabilityTheory.transitionCountMatrix`: empirical transition count matrix along a trajectory.
* `ProbabilityTheory.expectedTransitionCountMatrix`: expected transition count matrix
  $M(x, y) = \ell \, \Pi(x) \, P(x, y)$.
* `ProbabilityTheory.clusterIndicatorMatrix` and `ProbabilityTheory.normalizedClusterMatrix`:
  cluster membership and fiber-normalized membership matrices.
* `ProbabilityTheory.bregmanKL`: extended-real generalized Kullback–Leibler (Bregman) divergence
  $u \log(u / v) + v - u$.
* `ProbabilityTheory.bmcClusterDivergence` and `ProbabilityTheory.bmcInfoQuantity`: pairwise
  cluster divergence and information quantity $I(\alpha, p)$ governing cluster recovery in BMCs.
* `ProbabilityTheory.balancedClusterSizes` and `ProbabilityTheory.balancedClusterAssignment`:
  canonical finite-$n$ cluster size rounding and assignment achieving asymptotic proportions
  $\alpha$.
* `ProbabilityTheory.symTwoClusterMatrix`: two-cluster symmetric transition matrix witness.

## Main results

* `ProbabilityTheory.isStochasticMatrix_blockTransitionMatrix`,
  `ProbabilityTheory.blockTransitionMatrix_pow_apply`,
  `ProbabilityTheory.isIrreducible_blockTransitionMatrix`,
  `ProbabilityTheory.isUnichain_blockTransitionMatrix`,
  `ProbabilityTheory.stationary_blockTransitionMatrix_eq`.
* `ProbabilityTheory.integral_transitionCountMatrix_eq_expected` and
  `ProbabilityTheory.expectedTransitionCountMatrix_block_eq_factorization`.
* `ProbabilityTheory.bmcClusterDivergence_eq_ofReal_of_pos` and
  `ProbabilityTheory.bmcInfoQuantity_pos_iff`.
* `ProbabilityTheory.card_clusterFiber_balancedClusterAssignment`,
  `ProbabilityTheory.surjective_balancedClusterAssignment`, and
  `ProbabilityTheory.tendsto_card_clusterFiber_balancedClusterAssignment_div`.
* Concrete non-vacuity theorems on the symmetric two-cluster BMC.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix Topology
open MeasureTheory Filter

namespace ProbabilityTheory

/-! ### 1. Block Transition Matrix and Lifted Stationary Distribution -/

section BlockMatrix

variable {S C : Type*}

/-- The state-level transition matrix of a Block Markov Chain with cluster assignment `σ : S → C`
and cluster transition matrix `p : Matrix C C ℝ`, defined by
$P(x, y) = p(\sigma(x), \sigma(y)) / |\sigma^{-1}(\sigma(y))|$. -/
def blockTransitionMatrix [Fintype S] [DecidableEq C] (σ : S → C) (p : Matrix C C ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun x y ↦ p (σ x) (σ y) / ((clusterFiber σ (σ y)).card : ℝ)

/-- Unfolding formula for `ProbabilityTheory.blockTransitionMatrix`. -/
theorem blockTransitionMatrix_def [Fintype S] [DecidableEq C] (σ : S → C) (p : Matrix C C ℝ) :
    blockTransitionMatrix σ p =
      Matrix.of fun x y ↦ p (σ x) (σ y) / ((clusterFiber σ (σ y)).card : ℝ) := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.blockTransitionMatrix`. -/
@[simp]
theorem blockTransitionMatrix_apply [Fintype S] [DecidableEq C] (σ : S → C) (p : Matrix C C ℝ)
    (x y : S) :
    blockTransitionMatrix σ p x y = p (σ x) (σ y) / ((clusterFiber σ (σ y)).card : ℝ) := by
  rfl

/-- Every cluster fiber of a surjective assignment `σ : S → C` has strictly positive cardinality. -/
theorem card_clusterFiber_pos_of_surjective [Fintype S] [DecidableEq C] {σ : S → C}
    (hσ : Function.Surjective σ) (k : C) : 0 < (clusterFiber σ k).card := by
  obtain ⟨x, hx⟩ := hσ k
  exact Finset.card_pos.mpr ⟨x, (mem_clusterFiber_iff σ k x).mpr hx⟩

/-- Every state lies in its own cluster fiber, so its fiber cardinality is positive. -/
private theorem card_clusterFiber_self_pos [Fintype S] [DecidableEq C] (σ : S → C) (x : S) :
    0 < (clusterFiber σ (σ x)).card :=
  Finset.card_pos.mpr ⟨x, (mem_clusterFiber_iff σ (σ x) x).mpr rfl⟩

/-- Entries of `blockTransitionMatrix σ p` are nonnegative whenever `p` is entrywise nonnegative. -/
theorem blockTransitionMatrix_nonneg [Fintype S] [DecidableEq C] {σ : S → C} {p : Matrix C C ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (x y : S) : 0 ≤ blockTransitionMatrix σ p x y := by
  rw [blockTransitionMatrix_apply]
  exact div_nonneg (hp (σ x) (σ y)) (Nat.cast_nonneg _)

/-- Every row of `blockTransitionMatrix σ p` sums to `1` when `σ` is surjective and every row of
`p` sums to `1`. -/
theorem blockTransitionMatrix_row_sum [Fintype S] [Fintype C] [DecidableEq C] {σ : S → C}
    {p : Matrix C C ℝ} (hσ : Function.Surjective σ) (hrow : ∀ i, ∑ j, p i j = 1) (x : S) :
    ∑ y : S, blockTransitionMatrix σ p x y = 1 := by
  rw [← sum_clusterFiber σ]
  have hterm : ∀ k : C, ∑ y ∈ clusterFiber σ k, blockTransitionMatrix σ p x y = p (σ x) k := by
    intro k
    have hcard : ((clusterFiber σ k).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_clusterFiber_pos_of_surjective hσ k))
    rw [Finset.sum_congr rfl fun y hy ↦ by
        rw [blockTransitionMatrix_apply, (mem_clusterFiber_iff σ k y).mp hy],
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
  simp_rw [hterm]
  exact hrow (σ x)

/-- `blockTransitionMatrix σ p` is row-stochastic whenever `σ` is surjective and `p` is
row-stochastic. -/
theorem isStochasticMatrix_blockTransitionMatrix [Fintype S] [Fintype C] [DecidableEq C]
    {σ : S → C} {p : Matrix C C ℝ} (hσ : Function.Surjective σ) (hp : IsStochasticMatrix p) :
    IsStochasticMatrix (blockTransitionMatrix σ p) :=
  (isStochasticMatrix_iff _).mpr
    ⟨blockTransitionMatrix_nonneg hp.nonneg, blockTransitionMatrix_row_sum hσ hp.row_sum⟩

/-- For every integer power $m \ge 1$, the $m$-step block transition matrix satisfies
$(P^m)(x, y) = (p^m)(\sigma(x), \sigma(y)) / |\sigma^{-1}(\sigma(y))|$. -/
theorem blockTransitionMatrix_pow_apply [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    {σ : S → C} (hσ : Function.Surjective σ) (p : Matrix C C ℝ) {m : ℕ} (hm : 1 ≤ m) (x y : S) :
    ((blockTransitionMatrix σ p) ^ m) x y =
      ((p ^ m) (σ x) (σ y)) / ((clusterFiber σ (σ y)).card : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k generalizing x y with
  | zero => simp [blockTransitionMatrix_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply,
      Finset.sum_congr rfl fun z _ ↦ by rw [ih x z, blockTransitionMatrix_apply],
      ← sum_clusterFiber σ]
    have hfiber : ∀ c : C,
        ∑ z ∈ clusterFiber σ c,
          (((p ^ (k + 1)) (σ x) (σ z)) / ((clusterFiber σ (σ z)).card : ℝ)) *
            (p (σ z) (σ y) / ((clusterFiber σ (σ y)).card : ℝ)) =
        (p ^ (k + 1)) (σ x) c * p c (σ y) / ((clusterFiber σ (σ y)).card : ℝ) := by
      intro c
      have hcard : ((clusterFiber σ c).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_clusterFiber_pos_of_surjective hσ c))
      rw [Finset.sum_congr rfl fun z hz ↦ by rw [(mem_clusterFiber_iff σ c z).mp hz],
        Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard]
    simp_rw [hfiber, ← Finset.sum_div, ← Matrix.mul_apply, ← pow_succ]

/-- If `σ` is surjective and `p` is irreducible, then `blockTransitionMatrix σ p` is
irreducible. -/
theorem isIrreducible_blockTransitionMatrix [Fintype S] [DecidableEq C]
    {σ : S → C} {p : Matrix C C ℝ} (hσ : Function.Surjective σ) (hIrr : p.IsIrreducible) :
    (blockTransitionMatrix σ p).IsIrreducible := by
  classical
  have : Finite C := Finite.of_surjective σ hσ
  have : Fintype C := Fintype.ofFinite C
  rw [Matrix.isIrreducible_iff_exists_pow_pos (blockTransitionMatrix_nonneg hIrr.nonneg)]
  intro x y
  obtain ⟨m, hm, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr (σ x) (σ y)
  refine ⟨m, hm, ?_⟩
  rw [blockTransitionMatrix_pow_apply hσ p hm x y]
  exact div_pos hpos (Nat.cast_pos.mpr (card_clusterFiber_self_pos σ y))

/-- If `C` is nonempty, `σ` is surjective, and `p` is irreducible and row-stochastic, then
`blockTransitionMatrix σ p` is unichain. -/
theorem isUnichain_blockTransitionMatrix [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    [Nonempty C] {σ : S → C} {p : Matrix C C ℝ} (hσ : Function.Surjective σ)
    (hStoch : IsStochasticMatrix p) (hIrr : p.IsIrreducible) :
    (blockTransitionMatrix σ p).IsUnichain := by
  have : Nonempty S := let ⟨c⟩ := ‹Nonempty C›; let ⟨s, _⟩ := hσ c; ⟨s⟩
  exact (isIrreducible_blockTransitionMatrix hσ hIrr).isUnichain
    (isStochasticMatrix_blockTransitionMatrix hσ hStoch)

/-- The state-level stationary distribution lifted from a cluster-level distribution `π : C → ℝ`,
defined by $\Pi(x) = \pi(\sigma(x)) / |\sigma^{-1}(\sigma(x))|$. -/
def blockStationaryDist [Fintype S] [DecidableEq C] (σ : S → C) (π : C → ℝ) : S → ℝ :=
  fun x ↦ π (σ x) / ((clusterFiber σ (σ x)).card : ℝ)

/-- Unfolding formula for `ProbabilityTheory.blockStationaryDist`. -/
theorem blockStationaryDist_def [Fintype S] [DecidableEq C] (σ : S → C) (π : C → ℝ) :
    blockStationaryDist σ π = fun x ↦ π (σ x) / ((clusterFiber σ (σ x)).card : ℝ) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.blockStationaryDist`. -/
@[simp]
theorem blockStationaryDist_apply [Fintype S] [DecidableEq C] (σ : S → C) (π : C → ℝ) (x : S) :
    blockStationaryDist σ π x = π (σ x) / ((clusterFiber σ (σ x)).card : ℝ) := by
  rfl

/-- `blockStationaryDist σ π` is a probability distribution whenever `σ` is surjective and `π` is a
probability distribution. -/
theorem isProbDist_blockStationaryDist [Fintype S] [Fintype C] [DecidableEq C] {σ : S → C}
    {π : C → ℝ} (hσ : Function.Surjective σ) (hπ : IsProbDist π) :
    IsProbDist (blockStationaryDist σ π) := by
  refine (isProbDist_iff).mpr ⟨fun x ↦ div_nonneg (hπ.nonneg (σ x)) (Nat.cast_nonneg _), ?_⟩
  rw [← sum_clusterFiber σ]
  have hfiber : ∀ k : C, ∑ x ∈ clusterFiber σ k, blockStationaryDist σ π x = π k := by
    intro k
    have hcard : ((clusterFiber σ k).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_clusterFiber_pos_of_surjective hσ k))
    rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [blockStationaryDist_apply, (mem_clusterFiber_iff σ k x).mp hx],
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
  simp_rw [hfiber]
  exact hπ.sum_eq_one

/-- `blockStationaryDist σ π` is a stationary measure for `blockTransitionMatrix σ p` whenever `σ`
is surjective and `π` is stationary for `p`. -/
theorem isStationaryMeasure_blockStationaryDist [Fintype S] [Fintype C] [DecidableEq C]
    {σ : S → C} {p : Matrix C C ℝ} {π : C → ℝ} (hσ : Function.Surjective σ)
    (hStat : IsStationaryMeasure p π) :
    IsStationaryMeasure (blockTransitionMatrix σ p) (blockStationaryDist σ π) := by
  rw [isStationaryMeasure_iff]
  ext y
  rw [Matrix.vecMul, dotProduct, ← sum_clusterFiber σ]
  have hfiber : ∀ k : C,
      ∑ x ∈ clusterFiber σ k, blockStationaryDist σ π x * blockTransitionMatrix σ p x y =
        π k * p k (σ y) / ((clusterFiber σ (σ y)).card : ℝ) := by
    intro k
    have hcard : ((clusterFiber σ k).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_clusterFiber_pos_of_surjective hσ k))
    rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [blockStationaryDist_apply, blockTransitionMatrix_apply,
          (mem_clusterFiber_iff σ k x).mp hx],
      Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard]
  simp_rw [hfiber, ← Finset.sum_div]
  have hπy : ∑ k : C, π k * p k (σ y) = π (σ y) := by
    simpa [Matrix.vecMul, dotProduct] using congr_fun ((isStationaryMeasure_iff p π).mp hStat) (σ y)
  rw [hπy, blockStationaryDist_apply]

/-- Every entry of `blockStationaryDist σ π` is strictly positive whenever `π` is strictly
positive. -/
theorem blockStationaryDist_pos [Fintype S] [DecidableEq C] {σ : S → C} {π : C → ℝ}
    (hπ : ∀ k, 0 < π k) (x : S) : 0 < blockStationaryDist σ π x :=
  div_pos (hπ (σ x)) (Nat.cast_pos.mpr (card_clusterFiber_self_pos σ x))

/-- Every entry of the unique stationary distribution of an irreducible finite-state stochastic
matrix is strictly positive. -/
theorem stationary_pos_of_isIrreducible [Fintype C] [DecidableEq C] [Nonempty C]
    {p : Matrix C C ℝ} (hStoch : IsStochasticMatrix p) (hIrr : p.IsIrreducible) (k : C) :
    0 < (hIrr.isUnichain hStoch).stationary k := by
  rw [(hIrr.isUnichain hStoch).stationary_pos_iff_mem_uniqueClosedClass k,
    hIrr.uniqueClosedClass_eq_univ (hIrr.isUnichain hStoch)]
  exact Set.mem_univ k

/-- The unique stationary distribution of an irreducible Block Markov Chain equals the lifted
stationary distribution of its cluster transition matrix. -/
theorem stationary_blockTransitionMatrix_eq [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    [Nonempty C] {σ : S → C} {p : Matrix C C ℝ} (hσ : Function.Surjective σ)
    (hStoch : IsStochasticMatrix p) (hIrr : p.IsIrreducible) :
    (isUnichain_blockTransitionMatrix hσ hStoch hIrr).stationary =
      blockStationaryDist σ (hIrr.isUnichain hStoch).stationary := by
  symm
  exact (isUnichain_blockTransitionMatrix hσ hStoch hIrr).eq_stationary
    (isProbDist_blockStationaryDist hσ (hIrr.isUnichain hStoch).isProbDist_stationary)
    (isStationaryMeasure_blockStationaryDist hσ
      (hIrr.isUnichain hStoch).isStationaryMeasure_stationary)

end BlockMatrix

/-! ### 2. Trajectory Transition Counts, Expectation, and Cluster Factorization -/

section TransitionCounts

variable {S C : Type*}

/-- The empirical transition count matrix of a trajectory `X : ℕ → S` over `ℓ` transitions,
defined via `TauCeti.transitionCount`. -/
def transitionCountMatrix (ℓ : ℕ) (X : ℕ → S) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ ((TauCeti.transitionCount (fun t : Fin (ℓ + 1) ↦ X t.1) x y : ℕ) : ℝ)

/-- Unfolding formula for `ProbabilityTheory.transitionCountMatrix`. -/
theorem transitionCountMatrix_def (ℓ : ℕ) (X : ℕ → S) :
    transitionCountMatrix ℓ X =
      Matrix.of fun x y ↦
        ((TauCeti.transitionCount (fun t : Fin (ℓ + 1) ↦ X t.1) x y : ℕ) : ℝ) := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.transitionCountMatrix`. -/
@[simp]
theorem transitionCountMatrix_apply (ℓ : ℕ) (X : ℕ → S) (x y : S) :
    transitionCountMatrix ℓ X x y =
      ((TauCeti.transitionCount (fun t : Fin (ℓ + 1) ↦ X t.1) x y : ℕ) : ℝ) := by
  rfl

/-- Expressing the `(x, y)` entry of `transitionCountMatrix` as a sum of transition indicators over
`Finset.range ℓ`. -/
theorem transitionCountMatrix_apply_eq_sum_indicator [DecidableEq S] (ℓ : ℕ) (X : ℕ → S)
    (x y : S) :
    transitionCountMatrix ℓ X x y =
      ∑ t ∈ Finset.range ℓ, if X t = x ∧ X (t + 1) = y then (1 : ℝ) else 0 := by
  rw [transitionCountMatrix_apply, TauCeti.transitionCount_eq_card_filter,
    Finset.card_filter, Nat.cast_sum]
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fin.val_castSucc, Fin.val_succ] using
    (Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ if X t = x ∧ X (t + 1) = y then (1 : ℝ) else 0) ℓ)

/-- Every entry of `transitionCountMatrix` is nonnegative. -/
theorem transitionCountMatrix_nonneg (ℓ : ℕ) (X : ℕ → S) (x y : S) :
    0 ≤ transitionCountMatrix ℓ X x y := by
  rw [transitionCountMatrix_apply]
  exact Nat.cast_nonneg _

/-- The sum of all entries of `transitionCountMatrix ℓ X` equals `ℓ`. -/
theorem sum_transitionCountMatrix_eq [Fintype S] (ℓ : ℕ) (X : ℕ → S) :
    ∑ x : S, ∑ y : S, transitionCountMatrix ℓ X x y = (ℓ : ℝ) := by
  classical
  simp_rw [transitionCountMatrix_apply_eq_sum_indicator]
  trans ∑ x : S, ∑ t ∈ Finset.range ℓ, ∑ y : S,
      if X t = x ∧ X (t + 1) = y then (1 : ℝ) else 0
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]
  have hinner : ∀ t : ℕ,
      (∑ x : S, ∑ y : S, if X t = x ∧ X (t + 1) = y then (1 : ℝ) else 0) = 1 := fun t ↦ by
    have hsplit : ∀ x : S,
        (∑ y : S, if X t = x ∧ X (t + 1) = y then (1 : ℝ) else 0) =
          if X t = x then 1 else 0 := fun x ↦ by by_cases hx : X t = x <;> simp [hx]
    simp [hsplit]
  simp_rw [hinner]
  simp

/-- The expected transition count matrix $M(x, y) = \ell \, \pi(x) \, P(x, y)$ of a stationary
Markov chain with stationary distribution `π` and transition matrix `P` over `ℓ` transitions. -/
def expectedTransitionCountMatrix (ℓ : ℕ) (π : S → ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ (ℓ : ℝ) * π x * P x y

/-- Unfolding formula for `ProbabilityTheory.expectedTransitionCountMatrix`. -/
theorem expectedTransitionCountMatrix_def (ℓ : ℕ) (π : S → ℝ) (P : Matrix S S ℝ) :
    expectedTransitionCountMatrix ℓ π P = Matrix.of fun x y ↦ (ℓ : ℝ) * π x * P x y := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.expectedTransitionCountMatrix`. -/
@[simp]
theorem expectedTransitionCountMatrix_apply (ℓ : ℕ) (π : S → ℝ) (P : Matrix S S ℝ) (x y : S) :
    expectedTransitionCountMatrix ℓ π P x y = (ℓ : ℝ) * π x * P x y := by
  rfl

/-- Stationary probability vectors induce invariant measures for `stochasticMatrixKernel`. -/
private theorem invariant_stochasticMatrixKernel_probVecMeasure
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π)
    (hStat : IsStationaryMeasure P π) :
    (stochasticMatrixKernel P hP.nonneg hP.row_sum).Invariant
      (probVecMeasure π hπ.nonneg hπ.sum_eq_one) := by
  rw [Kernel.invariant_iff_isStationaryMeasure_toMatrix, isStationaryMeasure_iff]
  ext y
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, Kernel.toMatrix_apply,
    probVecMeasure_apply_singleton, stochasticMatrixKernel_apply_singleton,
    ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (hπ.nonneg _),
    ENNReal.toReal_ofReal (hP.nonneg _ _)]
  simpa [Matrix.vecMul, dotProduct] using congr_fun ((isStationaryMeasure_iff P π).mp hStat) y

/-- Under the stationary Markov chain law `TauCeti.Probability.markovChainLaw`, the expected value
of the `(x, y)` empirical transition count over `ℓ` steps equals
`expectedTransitionCountMatrix ℓ π P x y = ℓ * π x * P x y`. -/
theorem integral_transitionCountMatrix_eq_expected
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π)
    (hStat : IsStationaryMeasure P π) (ℓ : ℕ) (x y : S) :
    ∫ ω, transitionCountMatrix ℓ ω x y
      ∂(TauCeti.Probability.markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum)) =
      expectedTransitionCountMatrix ℓ π P x y := by
  set ν := probVecMeasure π hπ.nonneg hπ.sum_eq_one
  set κ := stochasticMatrixKernel P hP.nonneg hP.row_sum
  set μ := TauCeti.Probability.markovChainLaw ν κ
  have hinv : κ.Invariant ν := invariant_stochasticMatrixKernel_probVecMeasure hP hπ hStat
  have hpair_meas : ∀ t : ℕ, Measurable (fun ω : ℕ → S ↦ (ω t, ω (t + 1))) := fun t ↦
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have hset : ∀ t : ℕ, {ω : ℕ → S | ω t = x ∧ ω (t + 1) = y} =
      (fun ω : ℕ → S ↦ (ω t, ω (t + 1))) ⁻¹' ({x} ×ˢ {y}) := fun t ↦ by ext ω; simp
  have hms : ∀ t : ℕ, MeasurableSet {ω : ℕ → S | ω t = x ∧ ω (t + 1) = y} := fun t ↦ by
    rw [hset t]; exact hpair_meas t MeasurableSet.of_discrete
  have hfun : ∀ t : ℕ, (fun ω : ℕ → S ↦ if ω t = x ∧ ω (t + 1) = y then (1 : ℝ) else 0) =
      Set.indicator {ω : ℕ → S | ω t = x ∧ ω (t + 1) = y} (fun _ ↦ (1 : ℝ)) := fun t ↦ by
    ext ω; simp [Set.indicator]
  have hstep : ∀ t : ℕ,
      ∫ ω, (if ω t = x ∧ ω (t + 1) = y then (1 : ℝ) else 0) ∂μ = π x * P x y := fun t ↦ by
    rw [hfun t, integral_indicator_const _ (hms t), smul_eq_mul, mul_one, Measure.real, hset t,
      ← Measure.map_apply (hpair_meas t) MeasurableSet.of_discrete,
      TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.markovChainLaw_map_eval,
      hinv.pow_comp t,
      Measure.compProd_apply_prod MeasurableSet.of_discrete MeasurableSet.of_discrete,
      lintegral_singleton, probVecMeasure_apply_singleton, stochasticMatrixKernel_apply_singleton,
      ← ENNReal.ofReal_mul (hP.nonneg x y),
      ENNReal.toReal_ofReal (mul_nonneg (hP.nonneg x y) (hπ.nonneg x)), mul_comm]
  have hint : ∀ t ∈ Finset.range ℓ,
      Integrable (fun ω : ℕ → S ↦ if ω t = x ∧ ω (t + 1) = y then (1 : ℝ) else 0) μ :=
    fun t _ ↦ by rw [hfun t]; exact (integrable_const (1 : ℝ)).indicator (hms t)
  have hrewrite : (fun ω : ℕ → S ↦ transitionCountMatrix ℓ ω x y) =
      fun ω ↦ ∑ t ∈ Finset.range ℓ, if ω t = x ∧ ω (t + 1) = y then (1 : ℝ) else 0 := by
    ext ω; exact transitionCountMatrix_apply_eq_sum_indicator ℓ ω x y
  rw [hrewrite, integral_finsetSum _ hint]
  simp_rw [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    expectedTransitionCountMatrix_apply]
  ring

/-- The cluster indicator matrix $Z \in \mathbb{R}^{S \times C}$ with
$Z(x, k) = \mathbf{1}_{\sigma(x) = k}$. -/
def clusterIndicatorMatrix [DecidableEq C] (σ : S → C) : Matrix S C ℝ :=
  Matrix.of fun x k ↦ if σ x = k then 1 else 0

/-- Unfolding formula for `ProbabilityTheory.clusterIndicatorMatrix`. -/
theorem clusterIndicatorMatrix_def [DecidableEq C] (σ : S → C) :
    clusterIndicatorMatrix σ = Matrix.of fun x k ↦ if σ x = k then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.clusterIndicatorMatrix`. -/
@[simp]
theorem clusterIndicatorMatrix_apply [DecidableEq C] (σ : S → C) (x : S) (k : C) :
    clusterIndicatorMatrix σ x k = if σ x = k then 1 else 0 := by
  rfl

/-- The fiber-normalized cluster indicator matrix $U \in \mathbb{R}^{S \times C}$ with
$U(x, k) = |\sigma^{-1}(k)|^{-1} \mathbf{1}_{\sigma(x) = k}$. -/
def normalizedClusterMatrix [Fintype S] [DecidableEq C] (σ : S → C) : Matrix S C ℝ :=
  Matrix.of fun x k ↦ if σ x = k then ((clusterFiber σ k).card : ℝ)⁻¹ else 0

/-- Unfolding formula for `ProbabilityTheory.normalizedClusterMatrix`. -/
theorem normalizedClusterMatrix_def [Fintype S] [DecidableEq C] (σ : S → C) :
    normalizedClusterMatrix σ =
      Matrix.of fun x k ↦ if σ x = k then ((clusterFiber σ k).card : ℝ)⁻¹ else 0 := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.normalizedClusterMatrix`. -/
@[simp]
theorem normalizedClusterMatrix_apply [Fintype S] [DecidableEq C] (σ : S → C) (x : S) (k : C) :
    normalizedClusterMatrix σ x k = if σ x = k then ((clusterFiber σ k).card : ℝ)⁻¹ else 0 := by
  rfl

/-- Rank-$|C|$ cluster factorization of the expected transition count matrix of a Block Markov
Chain: $M = \ell \, U \mathrm{diag}(\pi) p U^{\mathsf{T}}$. -/
theorem expectedTransitionCountMatrix_block_eq_factorization
    [Fintype S] [Fintype C] [DecidableEq C] (ℓ : ℕ) (σ : S → C) (π : C → ℝ) (p : Matrix C C ℝ) :
    expectedTransitionCountMatrix ℓ (blockStationaryDist σ π) (blockTransitionMatrix σ p) =
      (ℓ : ℝ) •
        (normalizedClusterMatrix σ * Matrix.diagonal π * p * (normalizedClusterMatrix σ)ᵀ) := by
  ext x y
  simp only [expectedTransitionCountMatrix_apply, blockStationaryDist_apply,
    blockTransitionMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, normalizedClusterMatrix_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
  ring

end TransitionCounts

/-! ### 3. Bregman KL Divergence and BMC Information Quantity -/

section InfoQuantity

variable {C : Type*}

/-- Extended-real generalized Kullback–Leibler (Bregman) divergence
$d_{\mathrm{KL}}(u, v) = u \log(u / v) + v - u = v \, \mathrm{klFun}(u / v)$ for $u, v \ge 0$,
with conventions $d_{\mathrm{KL}}(0, v) = v$ and $d_{\mathrm{KL}}(u, 0) = \infty$ for $u \ne 0$. -/
def bregmanKL (u v : ℝ) : ℝ≥0∞ :=
  if u = 0 then ENNReal.ofReal v
  else if v = 0 then ⊤
  else ENNReal.ofReal (v * InformationTheory.klFun (u / v))

/-- Unfolding formula for `ProbabilityTheory.bregmanKL`. -/
theorem bregmanKL_def :
    bregmanKL = fun u v : ℝ ↦
      if u = 0 then ENNReal.ofReal v
      else if v = 0 then ⊤
      else ENNReal.ofReal (v * InformationTheory.klFun (u / v)) := by
  rfl

/-- Evaluation of `bregmanKL` when the first argument vanishes. -/
@[simp]
theorem bregmanKL_zero_left (v : ℝ) : bregmanKL 0 v = ENNReal.ofReal v := by
  simp [bregmanKL_def]

/-- Evaluation of `bregmanKL` when the second argument vanishes and the first is nonzero. -/
theorem bregmanKL_zero_right {u : ℝ} (hu : u ≠ 0) : bregmanKL u 0 = ⊤ := by
  simp [bregmanKL_def, hu]

/-- Explicit logarithmic formula for `bregmanKL u v` on strictly positive arguments. -/
theorem bregmanKL_of_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    bregmanKL u v = ENNReal.ofReal (u * Real.log (u / v) + v - u) := by
  have hv0 : v ≠ 0 := ne_of_gt hv
  rw [bregmanKL_def]
  simp only [ne_of_gt hu, hv0, ↓reduceIte, InformationTheory.klFun_apply]
  congr 1
  field_simp [hv0]

/-- `bregmanKL u v` vanishes on nonnegative reals if and only if `u = v`. -/
theorem bregmanKL_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    bregmanKL u v = 0 ↔ u = v := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [bregmanKL_zero_left, ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ (le_antisymm h hv).symm, fun h ↦ by simp [← h]⟩
  · by_cases hv0 : v = 0
    · subst hv0; simp [bregmanKL_zero_right hu0, hu0]
    · rw [bregmanKL_def]
      simp only [hu0, hv0, ↓reduceIte, ENNReal.ofReal_eq_zero]
      have hkl_nn := InformationTheory.klFun_nonneg (div_nonneg hu hv)
      constructor
      · intro hle
        have hkl0 := (mul_eq_zero.mp (le_antisymm hle (mul_nonneg hv hkl_nn))).resolve_left hv0
        exact (div_eq_one_iff_eq hv0).mp
          ((InformationTheory.klFun_eq_zero_iff (div_nonneg hu hv)).mp hkl0)
      · intro huv; subst huv; rw [div_self hv0, InformationTheory.klFun_one, mul_zero]

/-- `bregmanKL u u = 0` for every nonnegative real `u`. -/
theorem bregmanKL_self {u : ℝ} (hu : 0 ≤ u) : bregmanKL u u = 0 :=
  (bregmanKL_eq_zero_iff hu hu).mpr rfl

/-- Pairwise cluster divergence between clusters `i` and `j` of a Block Markov Chain with cluster
proportions `α`, cluster transition matrix `p`, and cluster stationary distribution `π`. -/
def bmcClusterDivergence [Fintype C] (α : C → ℝ) (p : Matrix C C ℝ) (π : C → ℝ) (i j : C) :
    ℝ≥0∞ :=
  (∑ k : C, ENNReal.ofReal (π i / α i) * bregmanKL (p i k) (p j k)) +
    ∑ k : C, bregmanKL (π k * p k i / α i) (π k * p k j / α j)

/-- Unfolding formula for `ProbabilityTheory.bmcClusterDivergence`. -/
theorem bmcClusterDivergence_def [Fintype C] (α : C → ℝ) (p : Matrix C C ℝ) (π : C → ℝ) :
    bmcClusterDivergence α p π = fun i j ↦
      (∑ k : C, ENNReal.ofReal (π i / α i) * bregmanKL (p i k) (p j k)) +
        ∑ k : C, bregmanKL (π k * p k i / α i) (π k * p k j / α j) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.bmcClusterDivergence`. -/
theorem bmcClusterDivergence_apply [Fintype C] (α : C → ℝ) (p : Matrix C C ℝ) (π : C → ℝ)
    (i j : C) :
    bmcClusterDivergence α p π i j =
      (∑ k : C, ENNReal.ofReal (π i / α i) * bregmanKL (p i k) (p j k)) +
        ∑ k : C, bregmanKL (π k * p k i / α i) (π k * p k j / α j) := by
  rfl

/-- The pairwise cluster divergence of a cluster with itself vanishes under nonnegativity. -/
theorem bmcClusterDivergence_self [Fintype C] {α : C → ℝ} {p : Matrix C C ℝ} {π : C → ℝ}
    {i : C} (hα : 0 ≤ α i) (hπ : ∀ k, 0 ≤ π k) (hp : ∀ a b, 0 ≤ p a b) :
    bmcClusterDivergence α p π i i = 0 := by
  rw [bmcClusterDivergence_apply]
  have h1 : ∀ k : C, ENNReal.ofReal (π i / α i) * bregmanKL (p i k) (p i k) = 0 := fun k ↦ by
    rw [bregmanKL_self (hp i k), mul_zero]
  have h2 : ∀ k : C, bregmanKL (π k * p k i / α i) (π k * p k i / α i) = 0 := fun k ↦
    bregmanKL_self (div_nonneg (mul_nonneg (hπ k) (hp k i)) hα)
  simp [h1, h2]

/-- The Block Markov Chain information quantity $I(\alpha, p)$ governing exact cluster recovery,
defined as the minimum pairwise cluster divergence over distinct clusters $i \ne j$. -/
def bmcInfoQuantity [Fintype C] (α : C → ℝ) (p : Matrix C C ℝ) (π : C → ℝ) : ℝ≥0∞ :=
  ⨅ (i : C) (j : C) (_ : i ≠ j), bmcClusterDivergence α p π i j

/-- Unfolding formula for `ProbabilityTheory.bmcInfoQuantity`. -/
theorem bmcInfoQuantity_def [Fintype C] (α : C → ℝ) (p : Matrix C C ℝ) (π : C → ℝ) :
    bmcInfoQuantity α p π =
      ⨅ (i : C) (j : C) (_ : i ≠ j), bmcClusterDivergence α p π i j := by
  rfl

/-- Explicit real-valued logarithmic representation of `bmcClusterDivergence` when all cluster
proportions, stationary weights, and cluster transition probabilities are strictly positive. -/
theorem bmcClusterDivergence_eq_ofReal_of_pos [Fintype C] {α : C → ℝ} {p : Matrix C C ℝ}
    {π : C → ℝ} (hα : ∀ k, 0 < α k) (hπ : ∀ k, 0 < π k) (hStoch : IsStochasticMatrix p)
    (hStat : IsStationaryMeasure p π) (hp_pos : ∀ a b, 0 < p a b) (i j : C) :
    bmcClusterDivergence α p π i j =
      ENNReal.ofReal
        ((∑ k : C, (1 / α i) *
            (π i * p i k * Real.log (p i k / p j k) +
              π k * p k i * Real.log (p k i * α j / (p k j * α i)))) +
          (π j / α j - π i / α i)) := by
  rw [bmcClusterDivergence_apply]
  have hterm1 : ∀ k : C,
      ENNReal.ofReal (π i / α i) * bregmanKL (p i k) (p j k) =
        ENNReal.ofReal ((π i / α i) * (p j k * InformationTheory.klFun (p i k / p j k))) := by
    intro k
    rw [bregmanKL_def]
    simp only [ne_of_gt (hp_pos i k), ne_of_gt (hp_pos j k), ↓reduceIte]
    rw [ENNReal.ofReal_mul (le_of_lt (div_pos (hπ i) (hα i)))]
  have hnn1 : ∀ k ∈ (Finset.univ : Finset C),
      0 ≤ (π i / α i) * (p j k * InformationTheory.klFun (p i k / p j k)) := fun k _ ↦
    mul_nonneg (le_of_lt (div_pos (hπ i) (hα i)))
      (mul_nonneg (le_of_lt (hp_pos j k))
        (InformationTheory.klFun_nonneg (le_of_lt (div_pos (hp_pos i k) (hp_pos j k)))))
  have hterm2 : ∀ k : C,
      bregmanKL (π k * p k i / α i) (π k * p k j / α j) =
        ENNReal.ofReal ((π k * p k j / α j) *
          InformationTheory.klFun ((π k * p k i / α i) / (π k * p k j / α j))) := by
    intro k
    have hu : 0 < π k * p k i / α i := div_pos (mul_pos (hπ k) (hp_pos k i)) (hα i)
    have hv : 0 < π k * p k j / α j := div_pos (mul_pos (hπ k) (hp_pos k j)) (hα j)
    rw [bregmanKL_def]
    simp [ne_of_gt hu, ne_of_gt hv]
  have hnn2 : ∀ k ∈ (Finset.univ : Finset C),
      0 ≤ (π k * p k j / α j) *
        InformationTheory.klFun ((π k * p k i / α i) / (π k * p k j / α j)) := fun k _ ↦ by
    have hu : 0 < π k * p k i / α i := div_pos (mul_pos (hπ k) (hp_pos k i)) (hα i)
    have hv : 0 < π k * p k j / α j := div_pos (mul_pos (hπ k) (hp_pos k j)) (hα j)
    exact mul_nonneg (le_of_lt hv) (InformationTheory.klFun_nonneg (le_of_lt (div_pos hu hv)))
  simp_rw [hterm1, hterm2]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn1, ← ENNReal.ofReal_sum_of_nonneg hnn2,
    ← ENNReal.ofReal_add (Finset.sum_nonneg hnn1) (Finset.sum_nonneg hnn2)]
  congr 1
  have halg1 : ∀ k : C,
      (π i / α i) * (p j k * InformationTheory.klFun (p i k / p j k)) =
        (1 / α i) * (π i * p i k * Real.log (p i k / p j k)) +
          (π i / α i) * (p j k - p i k) := fun k ↦ by
    have hpjk := ne_of_gt (hp_pos j k)
    have hαi := ne_of_gt (hα i)
    rw [InformationTheory.klFun_apply]; field_simp [hpjk, hαi]; ring
  have halg2 : ∀ k : C,
      (π k * p k j / α j) *
          InformationTheory.klFun ((π k * p k i / α i) / (π k * p k j / α j)) =
        (1 / α i) * (π k * p k i * Real.log (p k i * α j / (p k j * α i))) +
          (π k * p k j / α j - π k * p k i / α i) := fun k ↦ by
    have hπk := ne_of_gt (hπ k)
    have hpkj := ne_of_gt (hp_pos k j)
    have hαi := ne_of_gt (hα i)
    have hαj := ne_of_gt (hα j)
    have hratio : (π k * p k i / α i) / (π k * p k j / α j) = p k i * α j / (p k j * α i) := by
      field_simp [hπk, hpkj, hαi, hαj]
    rw [hratio, InformationTheory.klFun_apply]; field_simp [hpkj, hαi, hαj]; ring
  simp_rw [halg1, halg2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div]
  have hstat_i : ∑ k : C, π k * p k i = π i := by
    simpa [Matrix.vecMul, dotProduct] using congr_fun ((isStationaryMeasure_iff p π).mp hStat) i
  have hstat_j : ∑ k : C, π k * p k j = π j := by
    simpa [Matrix.vecMul, dotProduct] using congr_fun ((isStationaryMeasure_iff p π).mp hStat) j
  rw [hStoch.row_sum j, hStoch.row_sum i, hstat_j, hstat_i]
  simp only [sub_self, mul_zero, add_zero]
  rw [← add_assoc, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]

/-- Positivity characterization of the Block Markov Chain information quantity:
$I(\alpha, p) > 0$ if and only if no two distinct clusters $i \ne j$ have both identical outgoing
rows $p(i, \cdot) = p(j, \cdot)$ and identical normalized incoming columns
$p(\cdot, i) / \alpha_i = p(\cdot, j) / \alpha_j$. -/
theorem bmcInfoQuantity_pos_iff [Fintype C] {α : C → ℝ} {p : Matrix C C ℝ} {π : C → ℝ}
    (hα : ∀ k, 0 < α k) (hπ : ∀ k, 0 < π k) (hStoch : IsStochasticMatrix p) :
    0 < bmcInfoQuantity α p π ↔
      ∀ i j : C, i ≠ j →
        (∃ k : C, p i k ≠ p j k) ∨ (∃ k : C, p k i / α i ≠ p k j / α j) := by
  have hdiv_pos : ∀ i j : C,
      0 < bmcClusterDivergence α p π i j ↔
        (∃ k : C, p i k ≠ p j k) ∨ (∃ k : C, p k i / α i ≠ p k j / α j) := by
    intro i j
    rw [pos_iff_ne_zero, ne_eq, bmcClusterDivergence_apply]
    have hzero :
        ((∑ k : C, ENNReal.ofReal (π i / α i) * bregmanKL (p i k) (p j k)) +
            ∑ k : C, bregmanKL (π k * p k i / α i) (π k * p k j / α j) = 0) ↔
          (∀ k : C, p i k = p j k) ∧ (∀ k : C, p k i / α i = p k j / α j) := by
      rw [add_eq_zero, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
      have hcoef : ENNReal.ofReal (π i / α i) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos (hπ i) (hα i)))
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
        · exact (bregmanKL_eq_zero_iff (hStoch.nonneg i k) (hStoch.nonneg j k)).mp
            ((mul_eq_zero.mp (h1 k (Finset.mem_univ k))).resolve_left hcoef)
        · have hnn1 : 0 ≤ π k * p k i / α i :=
            div_nonneg (mul_nonneg (le_of_lt (hπ k)) (hStoch.nonneg k i)) (le_of_lt (hα i))
          have hnn2 : 0 ≤ π k * p k j / α j :=
            div_nonneg (mul_nonneg (le_of_lt (hπ k)) (hStoch.nonneg k j)) (le_of_lt (hα j))
          have heq := (bregmanKL_eq_zero_iff hnn1 hnn2).mp (h2 k (Finset.mem_univ k))
          exact mul_left_cancel₀ (ne_of_gt (hπ k)) (by simpa only [mul_div_assoc] using heq)
      · rintro ⟨h1, h2⟩
        refine ⟨fun k _ ↦ by rw [h1 k, bregmanKL_self (hStoch.nonneg j k), mul_zero],
          fun k _ ↦ ?_⟩
        have hnn2 : 0 ≤ π k * p k j / α j :=
          div_nonneg (mul_nonneg (le_of_lt (hπ k)) (hStoch.nonneg k j)) (le_of_lt (hα j))
        have heq : π k * p k i / α i = π k * p k j / α j := by
          rw [mul_div_assoc, h2 k, ← mul_div_assoc]
        rw [heq, bregmanKL_self hnn2]
    rw [hzero, not_and_or]; push Not; rfl
  rw [bmcInfoQuantity_def]
  constructor
  · intro hpos i j hij
    have hle : bmcInfoQuantity α p π ≤ bmcClusterDivergence α p π i j := by
      rw [bmcInfoQuantity_def]
      exact iInf_le_of_le i (iInf_le_of_le j (iInf_le_of_le hij le_rfl))
    exact (hdiv_pos i j).mp (lt_of_lt_of_le hpos hle)
  · intro hall
    rw [← Finset.inf_univ_eq_iInf, Finset.lt_inf_iff ENNReal.zero_lt_top]
    intro i _
    rw [← Finset.inf_univ_eq_iInf, Finset.lt_inf_iff ENNReal.zero_lt_top]
    intro j _
    by_cases hij : i = j
    · subst hij; simp
    · rw [iInf_pos hij]; exact (hdiv_pos i j).mpr (hall i j hij)

end InfoQuantity

/-! ### 4. Finite-n Balanced Cluster Assignment Construction -/

section BalancedAssignment

/-- Canonical finite-$n$ cluster size vector approximating proportions `α : Fin K → ℝ`, assigning
`⌊n * α k⌋₊` states to each cluster `k ≠ 0` and the remainder to cluster `0`. -/
def balancedClusterSizes {K : ℕ} (hK : 0 < K) (α : Fin K → ℝ) (n : ℕ) : Fin K → ℕ :=
  fun k ↦
    if k.val = 0 then
      n - ∑ j ∈ Finset.univ.erase ⟨0, hK⟩, Nat.floor ((n : ℝ) * α j)
    else
      Nat.floor ((n : ℝ) * α k)

/-- Unfolding formula for `ProbabilityTheory.balancedClusterSizes`. -/
theorem balancedClusterSizes_def {K : ℕ} (hK : 0 < K) (α : Fin K → ℝ) (n : ℕ) :
    balancedClusterSizes hK α n = fun k ↦
      if k.val = 0 then
        n - ∑ j ∈ Finset.univ.erase ⟨0, hK⟩, Nat.floor ((n : ℝ) * α j)
      else
        Nat.floor ((n : ℝ) * α k) := by
  rfl

/-- Size assigned to cluster `0` by `balancedClusterSizes`. -/
@[simp]
theorem balancedClusterSizes_zero {K : ℕ} (hK : 0 < K) (α : Fin K → ℝ) (n : ℕ) :
    balancedClusterSizes hK α n ⟨0, hK⟩ =
      n - ∑ j ∈ Finset.univ.erase ⟨0, hK⟩, Nat.floor ((n : ℝ) * α j) := by
  simp [balancedClusterSizes_def]

/-- Size assigned to any nonzero cluster `k` by `balancedClusterSizes`. -/
theorem balancedClusterSizes_of_ne_zero {K : ℕ} (hK : 0 < K) (α : Fin K → ℝ) (n : ℕ)
    {k : Fin K} (hk : k.val ≠ 0) :
    balancedClusterSizes hK α n k = Nat.floor ((n : ℝ) * α k) := by
  simp [balancedClusterSizes_def, hk]

/-- The sum of all floored cluster sizes is at most `n`. -/
private theorem sum_floor_mul_le {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hsum : ∑ k : Fin K, α k = 1) (n : ℕ) :
    ∑ j : Fin K, Nat.floor ((n : ℝ) * α j) ≤ n := by
  have hreal : ((∑ j : Fin K, Nat.floor ((n : ℝ) * α j) : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_sum]
    calc
      ∑ j : Fin K, (Nat.floor ((n : ℝ) * α j) : ℝ) ≤ ∑ j : Fin K, (n : ℝ) * α j :=
        Finset.sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hα j))
      _ = (n : ℝ) * ∑ j : Fin K, α j := (Finset.mul_sum _ _ _).symm
      _ = (n : ℝ) := by rw [hsum, mul_one]
  exact_mod_cast hreal

/-- The sum of floored cluster sizes over nonzero clusters is at most `n`. -/
private theorem sum_erase_zero_floor_le {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin K, α k = 1) (n : ℕ) :
    ∑ j ∈ Finset.univ.erase ⟨0, hK⟩, Nat.floor ((n : ℝ) * α j) ≤ n :=
  le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) (sum_floor_mul_le hα hsum n)

/-- Cluster `0` receives at least `⌊n * α 0⌋₊` states. -/
private theorem floor_le_balancedClusterSizes_zero {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin K, α k = 1) (n : ℕ) :
    Nat.floor ((n : ℝ) * α ⟨0, hK⟩) ≤ balancedClusterSizes hK α n ⟨0, hK⟩ := by
  rw [balancedClusterSizes_zero]
  have htot := sum_floor_mul_le hα hsum n
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))] at htot
  omega

/-- The cluster sizes defined by `balancedClusterSizes` sum exactly to `n`. -/
theorem sum_balancedClusterSizes {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hsum : ∑ k : Fin K, α k = 1) (n : ℕ) :
    ∑ k : Fin K, balancedClusterSizes hK α n k = n := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K)), balancedClusterSizes_zero,
    Finset.sum_congr rfl fun j hj ↦ balancedClusterSizes_of_ne_zero hK α n
      (fun hval ↦ (Finset.ne_of_mem_erase hj) (Fin.ext hval))]
  exact Nat.sub_add_cancel (sum_erase_zero_floor_le hK hα hsum n)

/-- Every cluster size is strictly positive whenever `1 ≤ n * α k` for all `k`. -/
theorem balancedClusterSizes_pos {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hsum : ∑ k : Fin K, α k = 1) {n : ℕ} (hn : ∀ k, 1 ≤ (n : ℝ) * α k) (k : Fin K) :
    0 < balancedClusterSizes hK α n k := by
  by_cases hk : k.val = 0
  · have hk' : k = ⟨0, hK⟩ := Fin.ext hk
    rw [hk']
    have hfl : 1 ≤ Nat.floor ((n : ℝ) * α ⟨0, hK⟩) := Nat.le_floor (by simpa using hn ⟨0, hK⟩)
    exact lt_of_lt_of_le Nat.one_pos
      (le_trans hfl (floor_le_balancedClusterSizes_zero hK hα hsum n))
  · rw [balancedClusterSizes_of_ne_zero hK α n hk]
    exact lt_of_lt_of_le Nat.one_pos (Nat.le_floor (by simpa using hn k))

/-- Cluster `0` exceeds its floor `⌊n * α 0⌋₊` by at most `K - 1`. -/
theorem balancedClusterSizes_zero_sub_floor_le {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin K, α k = 1) (n : ℕ) :
    balancedClusterSizes hK α n ⟨0, hK⟩ - Nat.floor ((n : ℝ) * α ⟨0, hK⟩) ≤ K - 1 := by
  have hlt_real : (n : ℝ) < ((∑ j : Fin K, Nat.floor ((n : ℝ) * α j) + K : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sum]
    calc
      (n : ℝ) = (n : ℝ) * ∑ j : Fin K, α j := by rw [hsum, mul_one]
      _ = ∑ j : Fin K, (n : ℝ) * α j := Finset.mul_sum _ _ _
      _ < ∑ j : Fin K, ((Nat.floor ((n : ℝ) * α j) : ℝ) + 1) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩
          fun j _ ↦ Nat.lt_floor_add_one _
      _ = (∑ j : Fin K, (Nat.floor ((n : ℝ) * α j) : ℝ)) + (K : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
  have hlt : n < ∑ j : Fin K, Nat.floor ((n : ℝ) * α j) + K := by exact_mod_cast hlt_real
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))] at hlt
  have hle := sum_erase_zero_floor_le hK hα hsum n
  rw [balancedClusterSizes_zero]
  omega

/-- Prefix sum of cluster sizes strictly preceding cluster `k`. -/
private def clusterPrefixSum {K : ℕ} (s : Fin K → ℕ) (k : Fin K) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val), s j

/-- Cumulative sum of cluster sizes up to and including cluster `k`. -/
private def clusterCumulSum {K : ℕ} (s : Fin K → ℕ) (k : Fin K) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val ≤ k.val), s j

/-- `clusterCumulSum s k = clusterPrefixSum s k + s k`. -/
private theorem clusterCumulSum_eq_prefixSum_add {K : ℕ} (s : Fin K → ℕ) (k : Fin K) :
    clusterCumulSum s k = clusterPrefixSum s k + s k := by
  unfold clusterCumulSum clusterPrefixSum
  have hset : Finset.univ.filter (fun j : Fin K ↦ j.val ≤ k.val) =
      insert k (Finset.univ.filter (fun j : Fin K ↦ j.val < k.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Canonical finite-$n$ cluster assignment `Fin n → Fin K` partitioning `Fin n` into contiguous
blocks of lengths `balancedClusterSizes hK α n`. -/
def balancedClusterAssignment {K : ℕ} (hK : 0 < K) (α : Fin K → ℝ) (n : ℕ) : Fin n → Fin K :=
  fun x ↦
    let S := Finset.univ.filter fun k : Fin K ↦
      x.val < ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val ≤ k.val),
        balancedClusterSizes hK α n j
    if h : S.Nonempty then S.min' h else ⟨0, hK⟩

/-- Unfolding formula for `ProbabilityTheory.balancedClusterAssignment`. -/
theorem balancedClusterAssignment_def {K : ℕ} (hK : 0 < K) (α : Fin K → ℝ) (n : ℕ) :
    balancedClusterAssignment hK α n = fun x ↦
      let S := Finset.univ.filter fun k : Fin K ↦
        x.val < ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val ≤ k.val),
          balancedClusterSizes hK α n j
      if h : S.Nonempty then S.min' h else ⟨0, hK⟩ := by
  rfl

/-- Characterization of when `balancedClusterAssignment` maps `x` to cluster `k`. -/
private theorem balancedClusterAssignment_eq_iff {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin K, α k = 1) (n : ℕ) (x : Fin n) (k : Fin K) :
    balancedClusterAssignment hK α n x = k ↔
      clusterPrefixSum (balancedClusterSizes hK α n) k ≤ x.val ∧
        x.val < clusterPrefixSum (balancedClusterSizes hK α n) k +
          balancedClusterSizes hK α n k := by
  set s := balancedClusterSizes hK α n
  set S := Finset.univ.filter fun j : Fin K ↦ x.val < clusterCumulSum s j
  have hlast : clusterCumulSum s ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = ∑ j : Fin K, s j := by
    unfold clusterCumulSum
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hS : S.Nonempty := by
    refine ⟨⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlast, sum_balancedClusterSizes hK hα hsum n]
    exact x.isLt
  have hdef : balancedClusterAssignment hK α n x = S.min' hS := by
    rw [balancedClusterAssignment_def]
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd hS h
  rw [hdef, ← clusterCumulSum_eq_prefixSum_add s k]
  constructor
  · intro heq
    have hmem : k ∈ S := heq ▸ Finset.min'_mem S hS
    have hlt : x.val < clusterCumulSum s k := (Finset.mem_filter.mp hmem).2
    refine ⟨?_, hlt⟩
    by_cases hk0 : k.val = 0
    · unfold clusterPrefixSum
      have hempty : Finset.univ.filter (fun j : Fin K ↦ j.val < k.val) = ∅ := by
        ext j; simp [hk0]
      rw [hempty, Finset.sum_empty]; exact Nat.zero_le _
    · set k' : Fin K := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      have hpred : clusterPrefixSum s k = clusterCumulSum s k' := by
        unfold clusterPrefixSum clusterCumulSum
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k']; omega
      rw [hpred]
      by_contra hnotle
      have hle_min : S.min' hS ≤ k' := Finset.min'_le S k' (by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      rw [heq] at hle_min
      exact not_lt_of_ge hle_min (show k' < k by change k.val - 1 < k.val; omega)
  · rintro ⟨hpre, hlt⟩
    apply le_antisymm
    · exact Finset.min'_le S k (by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt)
    · apply Finset.le_min'
      intro j hj
      have hjlt : x.val < clusterCumulSum s j := (Finset.mem_filter.mp hj).2
      by_contra hnotle
      have hjk : j < k := lt_of_not_ge hnotle
      have hle : clusterCumulSum s j ≤ clusterPrefixSum s k :=
        Finset.sum_le_sum_of_subset fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_of_le_of_lt hi hjk
      omega

/-- The cluster fiber cardinality of `balancedClusterAssignment` equals `balancedClusterSizes`. -/
theorem card_clusterFiber_balancedClusterAssignment {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin K, α k = 1) (n : ℕ) (k : Fin K) :
    (clusterFiber (balancedClusterAssignment hK α n) k).card = balancedClusterSizes hK α n k := by
  set s := balancedClusterSizes hK α n
  have hbound : clusterPrefixSum s k + s k ≤ n := by
    rw [← clusterCumulSum_eq_prefixSum_add, ← sum_balancedClusterSizes hK hα hsum n]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  symm
  rw [← Fintype.card_fin (s k), ← Finset.card_univ]
  refine Finset.card_bij (fun (j : Fin (s k)) _ ↦ ⟨clusterPrefixSum s k + j.val, by omega⟩)
    (fun j _ ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_clusterFiber_iff, balancedClusterAssignment_eq_iff hK hα hsum n]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  · ext; have hval := congr_arg Fin.val heq; dsimp only at hval; omega
  · rw [mem_clusterFiber_iff, balancedClusterAssignment_eq_iff hK hα hsum n] at hx
    change clusterPrefixSum s k ≤ x.val ∧ x.val < clusterPrefixSum s k + s k at hx
    refine ⟨⟨x.val - clusterPrefixSum s k, by omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp only; omega

/-- `balancedClusterAssignment` is surjective whenever `1 ≤ n * α k` for all clusters `k`. -/
theorem surjective_balancedClusterAssignment {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin K, α k = 1) {n : ℕ} (hn : ∀ k, 1 ≤ (n : ℝ) * α k) :
    Function.Surjective (balancedClusterAssignment hK α n) := by
  intro k
  have hpos : 0 < (clusterFiber (balancedClusterAssignment hK α n) k).card := by
    rw [card_clusterFiber_balancedClusterAssignment hK hα hsum n k]
    exact balancedClusterSizes_pos hK hα hsum hn k
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (mem_clusterFiber_iff _ _ _).mp hx⟩

/-- As $n \to \infty$, the empirical cluster proportions of `balancedClusterAssignment` converge to
`α k` for every cluster `k`. -/
theorem tendsto_card_clusterFiber_balancedClusterAssignment_div {K : ℕ} (hK : 0 < K)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin K, α k = 1) (k : Fin K) :
    Tendsto
      (fun n : ℕ ↦ ((clusterFiber (balancedClusterAssignment hK α n) k).card : ℝ) / (n : ℝ))
      atTop (𝓝 (α k)) := by
  have hlower : Tendsto (fun n : ℕ ↦ α k - 1 / (n : ℝ)) atTop (𝓝 (α k)) := by
    simpa using (tendsto_const_nhds (x := α k)).sub tendsto_one_div_atTop_nhds_zero_nat
  have hupper : Tendsto (fun n : ℕ ↦ α k + ((K - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (α k)) := by
    have hmul : Tendsto (fun n : ℕ ↦ ((K - 1 : ℕ) : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ((K - 1 : ℕ) : ℝ))).mul
        tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := α k)).add hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.one_pos hn)
    rw [card_clusterFiber_balancedClusterAssignment hK hα hsum n k, le_div_iff₀ hn_pos]
    have hfl_le : (Nat.floor ((n : ℝ) * α k) : ℝ) ≤ (balancedClusterSizes hK α n k : ℝ) := by
      by_cases hk : k.val = 0
      · have hk' : k = ⟨0, hK⟩ := Fin.ext hk
        rw [hk']; exact_mod_cast floor_le_balancedClusterSizes_zero hK hα hsum n
      · rw [balancedClusterSizes_of_ne_zero hK α n hk]
    calc
      (α k - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * α k - 1 := by field_simp [ne_of_gt hn_pos]
      _ ≤ (Nat.floor ((n : ℝ) * α k) : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
      _ ≤ (balancedClusterSizes hK α n k : ℝ) := hfl_le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.one_pos hn)
    rw [card_clusterFiber_balancedClusterAssignment hK hα hsum n k, div_le_iff₀ hn_pos]
    have hle_nat : balancedClusterSizes hK α n k ≤ Nat.floor ((n : ℝ) * α k) + (K - 1) := by
      by_cases hk : k.val = 0
      · have hk' : k = ⟨0, hK⟩ := Fin.ext hk
        rw [hk']; have := balancedClusterSizes_zero_sub_floor_le hK hα hsum n; omega
      · rw [balancedClusterSizes_of_ne_zero hK α n hk]; exact Nat.le_add_right _ _
    have hcast : (balancedClusterSizes hK α n k : ℝ) ≤
        (Nat.floor ((n : ℝ) * α k) : ℝ) + ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    calc
      (balancedClusterSizes hK α n k : ℝ) ≤ (n : ℝ) * α k + ((K - 1 : ℕ) : ℝ) :=
        le_trans hcast (add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hα k))) le_rfl)
      _ = (α k + ((K - 1 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) := by field_simp [ne_of_gt hn_pos]

end BalancedAssignment

/-! ### 5. Non-Vacuity Witnesses: Symmetric Two-Cluster Block Markov Chain -/

section SymmetricTwoClusterWitness

/-- The symmetric two-cluster transition matrix with diagonal entry `p₀` and off-diagonal entry
`1 - p₀`. -/
def symTwoClusterMatrix (p₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then p₀ else 1 - p₀

/-- Unfolding formula for `ProbabilityTheory.symTwoClusterMatrix`. -/
theorem symTwoClusterMatrix_def (p₀ : ℝ) :
    symTwoClusterMatrix p₀ = Matrix.of fun i j ↦ if i = j then p₀ else 1 - p₀ := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.symTwoClusterMatrix`. -/
@[simp]
theorem symTwoClusterMatrix_apply (p₀ : ℝ) (i j : Fin 2) :
    symTwoClusterMatrix p₀ i j = if i = j then p₀ else 1 - p₀ := by
  rfl

/-- `symTwoClusterMatrix p₀` is row-stochastic for every $p_0 \in [0, 1]$. -/
theorem isStochasticMatrix_symTwoClusterMatrix {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ ≤ 1) :
    IsStochasticMatrix (symTwoClusterMatrix p₀) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [symTwoClusterMatrix_apply] <;> linarith
  · fin_cases i <;> simp [symTwoClusterMatrix_apply, Fin.sum_univ_two]

/-- `symTwoClusterMatrix p₀` is irreducible for every $p_0 \in (0, 1)$. -/
theorem isIrreducible_symTwoClusterMatrix {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1) :
    (symTwoClusterMatrix p₀).IsIrreducible := by
  have hpos : ∀ i j : Fin 2, 0 < symTwoClusterMatrix p₀ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [symTwoClusterMatrix_apply] <;> linarith
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ le_of_lt (hpos i j))]
  exact fun i j ↦ ⟨1, Nat.one_pos, by simpa using hpos i j⟩

/-- The uniform distribution `(1/2, 1/2)` is stationary for `symTwoClusterMatrix p₀`. -/
theorem isStationaryMeasure_symTwoClusterMatrix (p₀ : ℝ) :
    IsStationaryMeasure (symTwoClusterMatrix p₀) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [isStationaryMeasure_iff]
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Exact closed form of the BMC information quantity for the balanced symmetric two-cluster model:
$I((1/2, 1/2), p) = 4 (p_0 - 1/2) \log(p_0 / (1 - p_0))$ for all $p_0 \in (0, 1)$. -/
theorem bmcInfoQuantity_symTwoClusterMatrix {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1) :
    bmcInfoQuantity (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (symTwoClusterMatrix p₀)
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      ENNReal.ofReal (4 * (p₀ - 1 / 2) * Real.log (p₀ / (1 - p₀))) := by
  have hpos : ∀ a b : Fin 2, 0 < symTwoClusterMatrix p₀ a b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [symTwoClusterMatrix_apply] <;> linarith
  have hα : ∀ k : Fin 2, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hStoch := isStochasticMatrix_symTwoClusterMatrix (le_of_lt h0) (le_of_lt h1)
  have hStat := isStationaryMeasure_symTwoClusterMatrix p₀
  have hpair : ∀ i j : Fin 2, i ≠ j →
      bmcClusterDivergence (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (symTwoClusterMatrix p₀)
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i j =
        ENNReal.ofReal (4 * (p₀ - 1 / 2) * Real.log (p₀ / (1 - p₀))) := by
    intro i j hij
    rw [bmcClusterDivergence_eq_ofReal_of_pos hα hα hStoch hStat hpos i j]
    congr 1
    have h1mp : 1 - p₀ ≠ 0 := by linarith
    have hp0 : p₀ ≠ 0 := ne_of_gt h0
    have hlog_inv : Real.log ((1 - p₀) / p₀) = -Real.log (p₀ / (1 - p₀)) := by
      rw [← Real.log_inv, inv_div]
    have hsimp1 : (1 - p₀) * (1 / 2) / (p₀ * (1 / 2)) = (1 - p₀) / p₀ := by field_simp [hp0]
    have hsimp2 : p₀ * (1 / 2) / ((1 - p₀) * (1 / 2)) = p₀ / (1 - p₀) := by field_simp [h1mp]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, symTwoClusterMatrix_apply,
        ↓reduceIte, Fin.isValue, show ((0 : Fin 2) ≠ 1) by decide,
        show ((1 : Fin 2) ≠ 0) by decide, hsimp1, hsimp2, hlog_inv]
      ring
    · simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, symTwoClusterMatrix_apply,
        ↓reduceIte, Fin.isValue, show ((0 : Fin 2) ≠ 1) by decide,
        show ((1 : Fin 2) ≠ 0) by decide, hsimp1, hsimp2, hlog_inv]
      ring
    · exact (hij rfl).elim
  rw [bmcInfoQuantity_def]
  apply le_antisymm
  · refine iInf_le_of_le (0 : Fin 2) (iInf_le_of_le (1 : Fin 2)
      (iInf_le_of_le (by decide : (0 : Fin 2) ≠ 1) ?_))
    rw [hpair 0 1 (by decide)]
  · exact le_iInf fun i ↦ le_iInf fun j ↦ le_iInf fun hij ↦ by rw [hpair i j hij]

/-- Non-vacuity witness: for $p_0 \in (1/2, 1)$, the balanced symmetric two-cluster Block Markov
Chain has strictly positive information quantity $I(\alpha, p) > 0$. -/
theorem bmcInfoQuantity_symTwoClusterMatrix_pos {p₀ : ℝ} (h0 : 1 / 2 < p₀) (h1 : p₀ < 1) :
    0 < bmcInfoQuantity (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (symTwoClusterMatrix p₀)
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [bmcInfoQuantity_symTwoClusterMatrix (by linarith) h1, ENNReal.ofReal_pos]
  have hratio : 1 < p₀ / (1 - p₀) := by rw [one_lt_div (by linarith)]; linarith
  exact mul_pos (by linarith) (Real.log_pos hratio)

/-- Joint non-vacuity witness on a 4-state, 2-cluster Block Markov Chain: the balanced assignment
on `Fin 4` paired with `symTwoClusterMatrix (3 / 4)` yields a surjective assignment, an
irreducible unichain block transition matrix, and strictly positive information quantity. -/
theorem exists_nontrivial_blockMarkovChain :
    let σ := balancedClusterAssignment (by decide : 0 < 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 4
    let p := symTwoClusterMatrix (3 / 4 : ℝ)
    Function.Surjective σ ∧
      IsStochasticMatrix (blockTransitionMatrix σ p) ∧
      (blockTransitionMatrix σ p).IsIrreducible ∧
      (blockTransitionMatrix σ p).IsUnichain ∧
      0 < bmcInfoQuantity (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) p (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have hα : ∀ k : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ ↦ by norm_num
  have hsum : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
  have hn : ∀ k : Fin 2, (1 : ℝ) ≤ (4 : ℝ) * (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hσ := surjective_balancedClusterAssignment (by decide : 0 < 2) hα hsum hn
  have hStoch := isStochasticMatrix_symTwoClusterMatrix (p₀ := 3 / 4) (by norm_num) (by norm_num)
  have hIrr := isIrreducible_symTwoClusterMatrix (p₀ := 3 / 4) (by norm_num) (by norm_num)
  exact ⟨hσ, isStochasticMatrix_blockTransitionMatrix hσ hStoch,
    isIrreducible_blockTransitionMatrix hσ hIrr,
    isUnichain_blockTransitionMatrix hσ hStoch hIrr,
    bmcInfoQuantity_symTwoClusterMatrix_pos (p₀ := 3 / 4) (by norm_num) (by norm_num)⟩

end SymmetricTwoClusterWitness

end ProbabilityTheory

end
