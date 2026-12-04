module

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import TauCeti.Probability.LargeDeviations.Contraction
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Data.EReal.Operations

/-!
# Empirical Distributions and Rate Functionals of Finite-State Markov Chains

Following Dembo and Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed. (Springer,
1998), Section 3.1 (foundations for Theorems 3.1.2, 3.1.6, and 3.1.13), this module develops
finite-state Markov transition kernels, empirical distributions, canonical rate functionals, and
their analytic and variational properties under standard Lean axioms (with Whittle's bound and
Theorem 3.1.13 developed in `PaperLib.Probability.LargeDeviations.MarkovEmpiricalPair`, and
Perron–Frobenius contraction duality, Theorems 3.1.6 and 3.1.2, and the golden-mean benchmark
developed in `PaperLib.Probability.LargeDeviations.MarkovEmpiricalDuality`):

1. **Finite-State Transition Kernels, Cylinder Laws, and Empirical Linear Chain**:
   `ProbabilityTheory.markovTransitionKernel`, `ProbabilityTheory.markovInitMeasure`, and the
   exact linear projection chain from `ProbabilityTheory.markovPairEmpirical` (`L_n^{(2)}`) to
   `ProbabilityTheory.markovLetterEmpirical` (`L_n^{(1)}`) to
   `ProbabilityTheory.markovEmpiricalMean` (`Z_n^f`).
2. **Pair, Conditional KL, Donsker–Varadhan, and Perron–Legendre Rate Functionals**:
   `ProbabilityTheory.markovPairRate` (`I_2^P`), `ProbabilityTheory.markovPairCondDiv`
   (`D_{\mathrm{cond}}(\cdot \Vert P)`), `ProbabilityTheory.markovDonskerVaradhanRate` (`I_1^P`),
   `ProbabilityTheory.markovTiltedMatrix` (`Π_{P, f}(y)`), and
   `ProbabilityTheory.markovLegendreRate` (`I_{P, f}`).
3. **Regularity, Convexity, Zero Locus, and Unrestricted Variational Form**:
   `ProbabilityTheory.continuousOn_markovPairRate_feasible`,
   `ProbabilityTheory.isGoodRateFunction_markovPairCondDiv`,
   `ProbabilityTheory.isGoodRateFunction_markovPairRate`,
   `ProbabilityTheory.markovPairRate_combo_le`, `ProbabilityTheory.markovPairRate_eq_zero_iff`,
   and `ProbabilityTheory.ereal_markovDonskerVaradhanRate_eq_iSup`.

## Main declarations

- `ProbabilityTheory.markovTransitionKernel`,
  `ProbabilityTheory.instIsMarkovKernelMarkovTransitionKernel`,
  `ProbabilityTheory.markovChainLaw_markovTransitionKernel_prefix_succ_singleton`,
  `ProbabilityTheory.markovInitMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_markovInitMeasure`
- `ProbabilityTheory.markovPairEmpirical`, `ProbabilityTheory.markovLetterEmpirical`,
  `ProbabilityTheory.markovEmpiricalMean`,
  `ProbabilityTheory.markovLetterEmpirical_eq_sum_markovPairEmpirical`,
  `ProbabilityTheory.markovEmpiricalMean_eq_sum_markovLetterEmpirical`,
  `ProbabilityTheory.markovEmpiricalMean_single_eq_markovLetterEmpirical`,
  `ProbabilityTheory.abs_sum_markovPairEmpirical_sub_le`
- `ProbabilityTheory.IsShiftBalancedPairProb`, `ProbabilityTheory.markovPairRate`,
  `ProbabilityTheory.markovPairCondDiv`, `ProbabilityTheory.markovDonskerVaradhanRate`,
  `ProbabilityTheory.ereal_markovDonskerVaradhanRate_eq_iSup`,
  `ProbabilityTheory.markovTiltedMatrix`, `ProbabilityTheory.isIrreducible_markovTiltedMatrix_iff`,
  `ProbabilityTheory.markovLegendreRate`
- `ProbabilityTheory.continuousOn_markovPairRate_feasible`,
  `ProbabilityTheory.isGoodRateFunction_markovPairCondDiv`,
  `ProbabilityTheory.isGoodRateFunction_markovPairRate`,
  `ProbabilityTheory.markovPairRate_combo_le`, `ProbabilityTheory.markovPairRate_eq_zero_iff`
-/

public section

namespace ProbabilityTheory

open Filter Matrix MeasureTheory TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Finite-state Markov transition kernel and initial measure -/

section KernelAndInit

variable {α : Type*}

/-- Discrete Markov transition kernel on a finite discrete measurable space `α` associated with a
row-stochastic matrix `P`, sending `a` to `∑ b : α, ENNReal.ofReal (P a b) • Measure.dirac b`. -/
noncomputable def markovTransitionKernel [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) : Kernel α α where
  toFun a := have _ := hP; ∑ b : α, ENNReal.ofReal (P a b) • Measure.dirac b
  measurable' := .of_discrete

/-- Definitional expansion of `markovTransitionKernel`. -/
theorem markovTransitionKernel_def [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α) (a : α) :
    markovTransitionKernel hP a = ∑ b : α, ENNReal.ofReal (P a b) • Measure.dirac b := by
  rfl

@[simp]
theorem markovTransitionKernel_singleton [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Matrix α α ℝ} (hP : P ∈ Matrix.rowStochastic ℝ α)
    (a b : α) : markovTransitionKernel hP a {b} = ENNReal.ofReal (P a b) := by
  rw [markovTransitionKernel_def, sum_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [Set.mem_singleton_iff, hcb]
  · simp

/-- The discrete kernel `markovTransitionKernel hP` of a row-stochastic matrix is a Markov
kernel. -/
noncomputable instance instIsMarkovKernelMarkovTransitionKernel [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) : IsMarkovKernel (markovTransitionKernel hP) where
  isProbabilityMeasure a :=
    { measure_univ := by
        rw [markovTransitionKernel_def, sum_apply]
        simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ nonneg_of_mem_rowStochastic hP,
          sum_row_of_mem_rowStochastic hP a, ENNReal.ofReal_one] }

/-- Cylinder probability of a length-`(n + 1)` prefix `w : Fin (n + 1) → α` under
`markovChainLaw ν₀ (markovTransitionKernel hP)`. -/
theorem markovChainLaw_markovTransitionKernel_prefix_singleton [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (ν₀ : Measure α) (n : ℕ) (w : Fin (n + 1) → α) :
    ((markovChainLaw ν₀ (markovTransitionKernel hP)).map fun ω (k : Fin (n + 1)) ↦ ω k.1) {w} =
      ν₀ {w 0} * ∏ k : Fin n, ENNReal.ofReal (P (w k.castSucc) (w k.succ)) := by
  rw [markovChainLaw_map_prefix_apply_singleton]
  simp only [markovTransitionKernel_singleton]

/-- Cylinder probability of a length-`(n + 2)` prefix `w : Fin (n + 2) → α` (recording `n + 1`
transitions) under `markovChainLaw ν₀ (markovTransitionKernel hP)`. -/
theorem markovChainLaw_markovTransitionKernel_prefix_succ_singleton [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (ν₀ : Measure α) (n : ℕ) (w : Fin (n + 2) → α) :
    ((markovChainLaw ν₀ (markovTransitionKernel hP)).map fun ω (k : Fin (n + 2)) ↦ ω k.1) {w} =
      ν₀ {w 0} * ∏ k : Fin (n + 1), ENNReal.ofReal (P (w k.castSucc) (w k.succ)) :=
  markovChainLaw_markovTransitionKernel_prefix_singleton hP ν₀ (n + 1) w

/-- Discrete measure `∑ a : α, ENNReal.ofReal (p a) • Measure.dirac a` on a finite state space `α`
determined by a real weight vector `p : α → ℝ`. -/
noncomputable def markovInitMeasure [Fintype α] [MeasurableSpace α] (p : α → ℝ) : Measure α :=
  ∑ a : α, ENNReal.ofReal (p a) • Measure.dirac a

/-- Definitional expansion of `markovInitMeasure`. -/
theorem markovInitMeasure_def [Fintype α] [MeasurableSpace α] (p : α → ℝ) :
    markovInitMeasure p = ∑ a : α, ENNReal.ofReal (p a) • Measure.dirac a := by
  rfl

@[simp]
theorem markovInitMeasure_singleton [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : α → ℝ) (a : α) : markovInitMeasure p {a} = ENNReal.ofReal (p a) := by
  classical
  rw [markovInitMeasure_def, sum_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    rw [smul_apply, Measure.dirac_apply' b (measurableSet_singleton a)]
    simp [Set.mem_singleton_iff, hba]
  · simp

/-- When `p : α → ℝ` is nonnegative and sums to `1`, `markovInitMeasure p` is a probability
measure. -/
theorem isProbabilityMeasure_markovInitMeasure [Fintype α] [MeasurableSpace α] {p : α → ℝ}
    (hp₀ : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1) :
    IsProbabilityMeasure (markovInitMeasure p) where
  measure_univ := by
    rw [markovInitMeasure_def, sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp₀ a, hp₁, ENNReal.ofReal_one]

end KernelAndInit

/-! ### 2. Empirical pair, letter, and observable means -/

section EmpiricalMeans

variable {α ι : Type*}

/-- Empirical pair (transition) distribution of a trajectory `ω : ℕ → α` across the first `n + 1`
transitions `(ω 0, ω 1), …, (ω n, ω (n + 1))`. -/
noncomputable def markovPairEmpirical [DecidableEq α] (n : ℕ) (ω : ℕ → α) : α × α → ℝ :=
  fun q ↦ ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), if (ω k.1, ω (k.1 + 1)) = q then 1 else 0

/-- Definitional expansion of `markovPairEmpirical`. -/
theorem markovPairEmpirical_def [DecidableEq α] (n : ℕ) (ω : ℕ → α) :
    markovPairEmpirical n ω =
      fun q ↦ ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), if (ω k.1, ω (k.1 + 1)) = q then 1 else 0 := by
  rfl

@[simp]
theorem markovPairEmpirical_apply [DecidableEq α] (n : ℕ) (ω : ℕ → α) (q : α × α) :
    markovPairEmpirical n ω q =
      ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), if (ω k.1, ω (k.1 + 1)) = q then 1 else 0 := by
  rfl

/-- Empirical occupation (letter) distribution of a trajectory `ω : ℕ → α` over times
`0, …, n`. -/
noncomputable def markovLetterEmpirical [DecidableEq α] (n : ℕ) (ω : ℕ → α) : α → ℝ :=
  fun a ↦ ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), if ω k.1 = a then 1 else 0

/-- Definitional expansion of `markovLetterEmpirical`. -/
theorem markovLetterEmpirical_def [DecidableEq α] (n : ℕ) (ω : ℕ → α) :
    markovLetterEmpirical n ω =
      fun a ↦ ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), if ω k.1 = a then 1 else 0 := by
  rfl

@[simp]
theorem markovLetterEmpirical_apply [DecidableEq α] (n : ℕ) (ω : ℕ → α) (a : α) :
    markovLetterEmpirical n ω a =
      ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), if ω k.1 = a then 1 else 0 := by
  rfl

/-- Empirical vector-observable mean of `f : α → (ι → ℝ)` along `ω : ℕ → α` over times
`0, …, n`. -/
noncomputable def markovEmpiricalMean (f : α → (ι → ℝ)) (n : ℕ) (ω : ℕ → α) : ι → ℝ :=
  fun j ↦ ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), f (ω k.1) j

/-- Definitional expansion of `markovEmpiricalMean`. -/
theorem markovEmpiricalMean_def (f : α → (ι → ℝ)) (n : ℕ) (ω : ℕ → α) :
    markovEmpiricalMean f n ω = fun j ↦ ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), f (ω k.1) j := by
  rfl

@[simp]
theorem markovEmpiricalMean_apply (f : α → (ι → ℝ)) (n : ℕ) (ω : ℕ → α) (j : ι) :
    markovEmpiricalMean f n ω j = ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), f (ω k.1) j := by
  rfl

/-- The empirical occupation distribution `markovLetterEmpirical n ω` is identically the row
marginal of `markovPairEmpirical n ω`. -/
theorem markovLetterEmpirical_eq_sum_markovPairEmpirical [Fintype α] [DecidableEq α] (n : ℕ)
    (ω : ℕ → α) :
    markovLetterEmpirical n ω = fun a ↦ ∑ b : α, markovPairEmpirical n ω (a, b) := by
  ext a
  simp only [markovLetterEmpirical_apply, markovPairEmpirical_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases ha : ω k.1 = a
  · rw [ite_eq_left ha, Finset.sum_eq_single (ω (k.1 + 1))]
    · simp [ha]
    · intro b _ hb
      simp [ha, hb.symm]
    · simp
  · rw [ite_eq_right ha, Finset.sum_eq_zero]
    intro b _
    simp [ha]

/-- The empirical observable mean `markovEmpiricalMean f n ω` is identically the linear image of
`markovLetterEmpirical n ω` under `f`. -/
theorem markovEmpiricalMean_eq_sum_markovLetterEmpirical [Fintype α] [DecidableEq α]
    (f : α → (ι → ℝ)) (n : ℕ) (ω : ℕ → α) :
    markovEmpiricalMean f n ω = fun j ↦ ∑ a : α, markovLetterEmpirical n ω a * f a j := by
  ext j
  simp only [markovEmpiricalMean_apply, markovLetterEmpirical_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (ω k.1)]
  · simp
  · intro a _ ha
    simp [ha.symm]
  · simp

/-- Specializing `markovEmpiricalMean` to the coordinate basis observable
`fun a ↦ Pi.single a (1 : ℝ)` recovers `markovLetterEmpirical` identically. -/
theorem markovEmpiricalMean_single_eq_markovLetterEmpirical [DecidableEq α] (n : ℕ) (ω : ℕ → α) :
    markovEmpiricalMean (fun a ↦ Pi.single a (1 : ℝ)) n ω = markovLetterEmpirical n ω := by
  ext a
  simp only [markovEmpiricalMean_apply, markovLetterEmpirical_apply, Pi.single_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : a = ω k.1 <;> simp [h, eq_comm]

/-- Every entry of `markovPairEmpirical n ω` is nonnegative. -/
theorem markovPairEmpirical_nonneg [DecidableEq α] (n : ℕ) (ω : ℕ → α) (q : α × α) :
    0 ≤ markovPairEmpirical n ω q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- The entries of `markovPairEmpirical n ω` sum to `1`. -/
theorem sum_markovPairEmpirical [Fintype α] [DecidableEq α] (n : ℕ) (ω : ℕ → α) :
    ∑ q : α × α, markovPairEmpirical n ω q = 1 := by
  simp only [markovPairEmpirical_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (∑ k : Fin (n + 1), ∑ q : α × α,
      (if (ω k.1, ω (k.1 + 1)) = q then (1 : ℝ) else 0)) = (n + 1 : ℝ) := by
    have hinner : ∀ k : Fin (n + 1),
        (∑ q : α × α, if (ω k.1, ω (k.1 + 1)) = q then (1 : ℝ) else 0) = 1 := fun k ↦ by
      rw [Finset.sum_eq_single (ω k.1, ω (k.1 + 1))]
      · simp
      · intro q _ hq
        simp [hq.symm]
      · simp
    simp [hinner]
  rw [h1, inv_mul_cancel₀ (by positivity)]

/-- Shift-balance defect bound: the row and column marginals of `markovPairEmpirical n ω`
differ by at most `(n + 1)⁻¹` at every state `a : α`. -/
theorem abs_sum_markovPairEmpirical_sub_le [Fintype α] [DecidableEq α] (n : ℕ) (ω : ℕ → α)
    (a : α) :
    |(∑ b : α, markovPairEmpirical n ω (a, b)) - ∑ b : α, markovPairEmpirical n ω (b, a)| ≤
      ((n + 1 : ℝ))⁻¹ := by
  have hrow : ∑ b : α, markovPairEmpirical n ω (a, b) =
      ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), if ω k = a then (1 : ℝ) else 0 := by
    have := congrFun (markovLetterEmpirical_eq_sum_markovPairEmpirical n ω) a
    rw [← this, markovLetterEmpirical_apply,
      Fin.sum_univ_eq_sum_range (fun k ↦ if ω k = a then (1 : ℝ) else 0) (n + 1)]
  have hcol : ∑ b : α, markovPairEmpirical n ω (b, a) =
      ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), if ω (k + 1) = a then (1 : ℝ) else 0 := by
    simp only [markovPairEmpirical_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if ω (k + 1) = a then (1 : ℝ) else 0) (n + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases ha : ω (k.1 + 1) = a
    · rw [ite_eq_left ha, Finset.sum_eq_single (ω k.1)]
      · simp [ha]
      · intro b _ hb
        simp [ha, hb.symm]
      · simp
    · rw [ite_eq_right ha, Finset.sum_eq_zero]
      intro b _
      simp [ha]
  rw [hrow, hcol, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ))⁻¹)]
  have htele := Finset.sum_range_sub (fun k ↦ if ω k = a then (1 : ℝ) else 0) (n + 1)
  have hdiff : |(∑ k ∈ Finset.range (n + 1), if ω k = a then (1 : ℝ) else 0) -
      ∑ k ∈ Finset.range (n + 1), if ω (k + 1) = a then (1 : ℝ) else 0| ≤ 1 := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib, htele]
    split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (mul_one _)

/-- Measurability of `markovPairEmpirical n` on discrete state spaces. -/
theorem measurable_markovPairEmpirical [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (n : ℕ) :
    Measurable (markovPairEmpirical (α := α) n) := by
  rw [measurable_pi_iff]
  intro q
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ ?_) _
  have hset : MeasurableSet {ω : ℕ → α | (ω k.1, ω (k.1 + 1)) = q} :=
    (measurableSet_singleton q).preimage
      ((measurable_pi_apply k.1).prodMk (measurable_pi_apply (k.1 + 1)))
  exact Measurable.ite hset measurable_const measurable_const

/-- Measurability of `markovLetterEmpirical n` on discrete state spaces. -/
theorem measurable_markovLetterEmpirical [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (n : ℕ) :
    Measurable (markovLetterEmpirical (α := α) n) := by
  rw [measurable_pi_iff]
  intro a
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ ?_) _
  have hset : MeasurableSet {ω : ℕ → α | ω k.1 = a} :=
    (measurableSet_singleton a).preimage (measurable_pi_apply k.1)
  exact Measurable.ite hset measurable_const measurable_const

/-- Measurability of `markovEmpiricalMean f n` on discrete state spaces. -/
theorem measurable_markovEmpiricalMean [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (f : α → (ι → ℝ)) (n : ℕ) :
    Measurable (markovEmpiricalMean f n) := by
  rw [measurable_pi_iff]
  intro j
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ ?_) _
  exact (Measurable.of_discrete (f := fun a : α ↦ f a j)).comp (measurable_pi_apply k.1)

end EmpiricalMeans

/-! ### 3. Canonical Markov rate functionals and algebraic properties -/

section RateFunctionals

variable {α ι : Type*}

/-- Predicate characterizing shift-balanced probability distributions `Q : α × α → ℝ` on pairs:
nonnegative entries, unit total mass, and matching row and column marginals at every state. -/
def IsShiftBalancedPairProb [Fintype α] (Q : α × α → ℝ) : Prop :=
  (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧ ∀ a : α, (∑ b : α, Q (a, b)) = ∑ b : α, Q (b, a)

/-- Definitional expansion of `IsShiftBalancedPairProb`. -/
theorem isShiftBalancedPairProb_def [Fintype α] (Q : α × α → ℝ) :
    IsShiftBalancedPairProb Q ↔
      (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
        ∀ a : α, (∑ b : α, Q (a, b)) = ∑ b : α, Q (b, a) := by
  rfl

@[simp]
theorem isShiftBalancedPairProb_iff [Fintype α] {Q : α × α → ℝ} :
    IsShiftBalancedPairProb Q ↔
      (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
        ∀ a : α, (∑ b : α, Q (a, b)) = ∑ b : α, Q (b, a) := by
  rfl

/-- Conditional relative entropy rate functional `markovPairRate P` governing empirical pair
distributions of a Markov chain with transition matrix `P`. -/
noncomputable def markovPairRate [Fintype α] (P : Matrix α α ℝ) (Q : α × α → ℝ) : ℝ≥0∞ :=
  by
    classical
    exact if IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 then
      ENNReal.ofReal (∑ q : α × α,
        if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0)
    else ∞

/-- Definitional expansion of `markovPairRate`. -/
theorem markovPairRate_def [Fintype α] (P : Matrix α α ℝ) (Q : α × α → ℝ) :
    markovPairRate P Q = by
      classical
      exact if IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 then
        ENNReal.ofReal (∑ q : α × α,
          if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0)
      else ∞ := by
  rfl

/-- Evaluation of `markovPairRate P Q` when `Q` is shift-balanced and supported on `{P > 0}`. -/
theorem markovPairRate_of_isShiftBalancedPairProb [Fintype α] {P : Matrix α α ℝ}
    {Q : α × α → ℝ} (hQ : IsShiftBalancedPairProb Q)
    (hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) :
    markovPairRate P Q = ENNReal.ofReal (∑ q : α × α,
      if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) := by
  rw [markovPairRate_def]
  exact ite_eq_left ⟨hQ, hsupp⟩

/-- When `Q` fails shift-balance or assigns positive mass to a nonpositive entry of `P`,
`markovPairRate P Q = ∞`. -/
theorem markovPairRate_eq_top_of_not [Fintype α] {P : Matrix α α ℝ} {Q : α × α → ℝ}
    (h : ¬ (IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0)) :
    markovPairRate P Q = ∞ := by
  rw [markovPairRate_def]
  exact ite_eq_right h

/-- Donsker–Varadhan variational rate functional `markovDonskerVaradhanRate P` governing empirical
occupation distributions of a Markov chain with transition matrix `P`. -/
noncomputable def markovDonskerVaradhanRate [Fintype α] (P : Matrix α α ℝ) (r : α → ℝ) : ℝ≥0∞ :=
  if (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 then
    ⨆ u : {u : α → ℝ // ∀ j, 0 < u j},
      ENNReal.ofReal (∑ j : α, r j * Real.log (u.1 j / (u.1 ᵥ* P) j))
  else ∞

/-- Definitional expansion of `markovDonskerVaradhanRate`. -/
theorem markovDonskerVaradhanRate_def [Fintype α] (P : Matrix α α ℝ) (r : α → ℝ) :
    markovDonskerVaradhanRate P r =
      if (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 then
        ⨆ u : {u : α → ℝ // ∀ j, 0 < u j},
          ENNReal.ofReal (∑ j : α, r j * Real.log (u.1 j / (u.1 ᵥ* P) j))
      else ∞ := by
  rfl

/-- Exponentially tilted nonnegative matrix `Π_{P, f}(y)` with entries
`P i j * Real.exp (∑ k : ι, y k * f j k)`. -/
noncomputable def markovTiltedMatrix [Fintype ι] (P : Matrix α α ℝ) (f : α → (ι → ℝ))
    (y : ι → ℝ) : Matrix α α ℝ :=
  Matrix.of fun i j ↦ P i j * Real.exp (∑ k : ι, y k * f j k)

/-- Definitional expansion of `markovTiltedMatrix`. -/
theorem markovTiltedMatrix_def [Fintype ι] (P : Matrix α α ℝ) (f : α → (ι → ℝ)) (y : ι → ℝ) :
    markovTiltedMatrix P f y = Matrix.of fun i j ↦ P i j * Real.exp (∑ k : ι, y k * f j k) := by
  rfl

@[simp]
theorem markovTiltedMatrix_apply [Fintype ι] (P : Matrix α α ℝ) (f : α → (ι → ℝ)) (y : ι → ℝ)
    (i j : α) :
    markovTiltedMatrix P f y i j = P i j * Real.exp (∑ k : ι, y k * f j k) := by
  rfl

/-- Exponential column tilting preserves matrix irreducibility. -/
@[simp]
theorem isIrreducible_markovTiltedMatrix_iff [Fintype ι] {P : Matrix α α ℝ}
    {f : α → (ι → ℝ)} {y : ι → ℝ} :
    (markovTiltedMatrix P f y).IsIrreducible ↔ P.IsIrreducible := by
  by_cases hP0 : ∀ i j, 0 ≤ P i j
  · have hM0 : ∀ i j, 0 ≤ markovTiltedMatrix P f y i j := fun i j ↦
      mul_nonneg (hP0 i j) (Real.exp_pos _).le
    have hdig : (markovTiltedMatrix P f y).supportDigraph = P.supportDigraph := by
      refine Digraph.ext (funext fun u ↦ funext fun v ↦ propext ?_)
      simp [Matrix.supportDigraph_adj, mul_pos_iff_of_pos_right (Real.exp_pos _)]
    rw [isIrreducible_iff_forall_transGen hM0, isIrreducible_iff_forall_transGen hP0, hdig]
  · refine ⟨fun h ↦ absurd (fun i j ↦ ?_) hP0, fun h ↦ absurd h.1 hP0⟩
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp (h.1 i j)

/-- Perron–Frobenius Legendre–Fenchel rate functional `markovLegendreRate P f` governing empirical
means of a vector observable `f : α → (ι → ℝ)` along a Markov chain. -/
noncomputable def markovLegendreRate [Fintype α] [Fintype ι] (P : Matrix α α ℝ)
    (f : α → (ι → ℝ)) (z : ι → ℝ) : ℝ≥0∞ :=
  ⨆ y : ι → ℝ,
    ENNReal.ofReal
      ((∑ k : ι, y k * z k) - Real.log (Matrix.perronRoot (markovTiltedMatrix P f y)))

/-- Definitional expansion of `markovLegendreRate`. -/
theorem markovLegendreRate_def [Fintype α] [Fintype ι] (P : Matrix α α ℝ)
    (f : α → (ι → ℝ)) (z : ι → ℝ) :
    markovLegendreRate P f z =
      ⨆ y : ι → ℝ, ENNReal.ofReal
        ((∑ k : ι, y k * z k) - Real.log (Matrix.perronRoot (markovTiltedMatrix P f y))) := by
  rfl

/-- Evaluation of `markovDonskerVaradhanRate P r` when `r` belongs to the probability simplex. -/
theorem markovDonskerVaradhanRate_of_mem_simplex [Fintype α] (P : Matrix α α ℝ) {r : α → ℝ}
    (hr₀ : ∀ j, 0 ≤ r j) (hr₁ : ∑ j, r j = 1) :
    markovDonskerVaradhanRate P r =
      ⨆ u : {u : α → ℝ // ∀ j, 0 < u j},
        ENNReal.ofReal (∑ j : α, r j * Real.log (u.1 j / (u.1 ᵥ* P) j)) := by
  rw [markovDonskerVaradhanRate_def]
  exact ite_eq_left ⟨hr₀, hr₁⟩

/-- Outside the probability simplex, `markovDonskerVaradhanRate P r = ∞`. -/
theorem markovDonskerVaradhanRate_eq_top_of_not_mem_simplex [Fintype α] (P : Matrix α α ℝ)
    {r : α → ℝ} (hr : ¬ ((∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1)) :
    markovDonskerVaradhanRate P r = ∞ := by
  rw [markovDonskerVaradhanRate_def]
  exact ite_eq_right hr

/-- Unshifted conditional relative entropy `D_cond(Q ‖ P)` on pair probability tables
`Q : α × α → ℝ` supported on `{P > 0}`, and `∞` otherwise. -/
noncomputable def markovPairCondDiv [Fintype α] (P : Matrix α α ℝ) (Q : α × α → ℝ) : ℝ≥0∞ :=
  by
    classical
    exact if (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
        ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 then
      ENNReal.ofReal (∑ q : α × α,
        if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0)
    else ∞

/-- Definitional expansion of `markovPairCondDiv`. -/
theorem markovPairCondDiv_def [Fintype α] (P : Matrix α α ℝ) (Q : α × α → ℝ) :
    markovPairCondDiv P Q = by
      classical
      exact if (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
          ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 then
        ENNReal.ofReal (∑ q : α × α,
          if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0)
      else ∞ := by
  rfl

/-- Evaluation of `markovPairCondDiv P Q` on feasible pair probability tables supported on
`{P > 0}`. -/
theorem markovPairCondDiv_of_mem [Fintype α] {P : Matrix α α ℝ} {Q : α × α → ℝ}
    (hQ₀ : ∀ q, 0 ≤ Q q) (hQ₁ : ∑ q : α × α, Q q = 1)
    (hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) :
    markovPairCondDiv P Q = ENNReal.ofReal (∑ q : α × α,
      if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) := by
  rw [markovPairCondDiv_def]
  exact ite_eq_left ⟨hQ₀, hQ₁, hsupp⟩

/-- Outside feasible pair probability tables supported on `{P > 0}`, `markovPairCondDiv P Q = ∞`.
-/
theorem markovPairCondDiv_eq_top_of_not [Fintype α] {P : Matrix α α ℝ} {Q : α × α → ℝ}
    (h : ¬ ((∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
      ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0)) :
    markovPairCondDiv P Q = ∞ := by
  rw [markovPairCondDiv_def]
  exact ite_eq_right h

/-- On shift-balanced pair probability tables, `markovPairCondDiv P Q` agrees with
`markovPairRate P Q`. -/
theorem markovPairCondDiv_eq_markovPairRate_of_isShiftBalancedPairProb [Fintype α]
    {P : Matrix α α ℝ} {Q : α × α → ℝ} (hQ : IsShiftBalancedPairProb Q) :
    markovPairCondDiv P Q = markovPairRate P Q := by
  by_cases hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0
  · rw [markovPairCondDiv_of_mem hQ.1 hQ.2.1 hsupp,
      markovPairRate_of_isShiftBalancedPairProb hQ hsupp]
  · rw [markovPairCondDiv_eq_top_of_not fun h ↦ hsupp h.2.2,
      markovPairRate_eq_top_of_not fun h ↦ hsupp h.2]

/-- The unshifted conditional relative entropy never exceeds `markovPairRate P Q`. -/
theorem markovPairCondDiv_le_markovPairRate [Fintype α] (P : Matrix α α ℝ) (Q : α × α → ℝ) :
    markovPairCondDiv P Q ≤ markovPairRate P Q := by
  by_cases h : IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0
  · rw [markovPairCondDiv_eq_markovPairRate_of_isShiftBalancedPairProb h.1]
  · rw [markovPairRate_eq_top_of_not h]; exact le_top

end RateFunctionals

/-! ### 4. Regularity, convexity, zero locus, and variational identity -/

section RateProperties

variable {α : Type*} [Fintype α]

private noncomputable def pairCondKLReal (P : Matrix α α ℝ) (Q : α × α → ℝ) : ℝ :=
  ∑ q : α × α,
    if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0

private lemma markovPairRate_eq_ofReal_pairCondKLReal {P : Matrix α α ℝ} {Q : α × α → ℝ}
    (hQ : IsShiftBalancedPairProb Q) (hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) :
    markovPairRate P Q = ENNReal.ofReal (pairCondKLReal P Q) := by
  rw [markovPairRate_of_isShiftBalancedPairProb hQ hsupp]
  rfl

private lemma markovPairCondDiv_eq_ofReal_pairCondKLReal {P : Matrix α α ℝ} {Q : α × α → ℝ}
    (hQ₀ : ∀ q, 0 ≤ Q q) (hQ₁ : ∑ q : α × α, Q q = 1)
    (hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) :
    markovPairCondDiv P Q = ENNReal.ofReal (pairCondKLReal P Q) := by
  rw [markovPairCondDiv_of_mem hQ₀ hQ₁ hsupp]
  rfl

private lemma pairCondKLReal_term_sub_ge [DecidableEq α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) {Q : α × α → ℝ} (hQ₀ : ∀ q, 0 ≤ Q q)
    (hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) (q : α × α) :
    Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2 ≤
      if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0 := by
  have hr_nonneg : 0 ≤ ∑ c : α, Q (q.1, c) := Finset.sum_nonneg fun c _ ↦ hQ₀ (q.1, c)
  have hP_nonneg : 0 ≤ P q.1 q.2 := nonneg_of_mem_rowStochastic hP
  rcases (hQ₀ q).eq_or_lt with hq0 | hq_pos
  · rw [← hq0, ite_eq_right (lt_irrefl (0 : ℝ)), zero_sub, neg_nonpos]
    exact mul_nonneg hr_nonneg hP_nonneg
  · rw [ite_eq_left hq_pos]
    have hP_pos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hq_pos.ne' (hsupp q.1 q.2 hle)
    have hr_pos : 0 < ∑ c : α, Q (q.1, c) :=
      hq_pos.trans_le (Finset.single_le_sum (fun c _ ↦ hQ₀ (q.1, c)) (Finset.mem_univ q.2))
    set d : ℝ := (∑ c : α, Q (q.1, c)) * P q.1 q.2
    have hd_pos : 0 < d := mul_pos hr_pos hP_pos
    have hlog := Real.self_sub_one_le_mul_log (div_nonneg hq_pos.le hd_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hlog hd_pos.le
    have h1 : d * (Q q / d - 1) = Q q - d := by field_simp [hd_pos.ne']
    have h2 : d * (Q q / d * Real.log (Q q / d)) = Q q * Real.log (Q q / d) := by
      field_simp [hd_pos.ne']
    linarith

private lemma sum_rowMarginal_mul_stochastic [DecidableEq α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (Q : α × α → ℝ) (hQ₁ : ∑ q : α × α, Q q = 1) :
    ∑ q : α × α, (Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2) = 0 := by
  rw [Finset.sum_sub_distrib, hQ₁, Fintype.sum_prod_type]
  have hrow : ∑ a : α, ∑ b : α, (∑ c : α, Q (a, c)) * P a b = 1 := by
    calc
      ∑ a : α, ∑ b : α, (∑ c : α, Q (a, c)) * P a b
          = ∑ a : α, (∑ c : α, Q (a, c)) * ∑ b : α, P a b := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ a : α, ∑ c : α, Q (a, c) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [sum_row_of_mem_rowStochastic hP a, mul_one]
      _ = 1 := by simpa [Fintype.sum_prod_type] using hQ₁
  rw [hrow, sub_self]

private lemma pairCondKLReal_nonneg [DecidableEq α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) {Q : α × α → ℝ} (hQ₀ : ∀ q, 0 ≤ Q q)
    (hQ₁ : ∑ q : α × α, Q q = 1) (hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) :
    0 ≤ pairCondKLReal P Q := by
  have hle : ∑ q : α × α, (Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2) ≤ pairCondKLReal P Q :=
    Finset.sum_le_sum fun q _ ↦ pairCondKLReal_term_sub_ge hP hQ₀ hsupp q
  rwa [sum_rowMarginal_mul_stochastic hP Q hQ₁] at hle

private lemma pairCondKLReal_eq_zero_iff [DecidableEq α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) {Q : α × α → ℝ} (hQ₀ : ∀ q, 0 ≤ Q q)
    (hQ₁ : ∑ q : α × α, Q q = 1) (hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) :
    pairCondKLReal P Q = 0 ↔ ∀ a b : α, Q (a, b) = (∑ c : α, Q (a, c)) * P a b := by
  have hsum_diff :
      pairCondKLReal P Q =
        ∑ q : α × α, ((if 0 < Q q then
            Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) -
          (Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2)) := by
    rw [Finset.sum_sub_distrib, sum_rowMarginal_mul_stochastic hP Q hQ₁, sub_zero]; rfl
  have hdiff_nonneg : ∀ q : α × α, 0 ≤
      (if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) -
        (Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2) :=
    fun q ↦ sub_nonneg.mpr (pairCondKLReal_term_sub_ge hP hQ₀ hsupp q)
  constructor
  · intro h0 a b
    have hall : ∀ q : α × α,
        (if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) =
          Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2 := fun q ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ hdiff_nonneg q').mp
        (hsum_diff ▸ h0) q (Finset.mem_univ q)
      linarith
    have hq := hall (a, b)
    rcases (hQ₀ (a, b)).eq_or_lt with hq0 | hq_pos
    · rw [← hq0, ite_eq_right (lt_irrefl (0 : ℝ))] at hq; linarith
    · rw [ite_eq_left hq_pos] at hq
      have hP_pos : 0 < P a b := lt_of_not_ge fun hle ↦ hq_pos.ne' (hsupp a b hle)
      have hr_pos : 0 < ∑ c : α, Q (a, c) :=
        hq_pos.trans_le (Finset.single_le_sum (fun c _ ↦ hQ₀ (a, c)) (Finset.mem_univ b))
      set d : ℝ := (∑ c : α, Q (a, c)) * P a b
      have hd_pos : 0 < d := mul_pos hr_pos hP_pos
      by_contra hne
      have ht_ne : Q (a, b) / d ≠ 1 := fun ht1 ↦ hne ((div_eq_one_iff_eq hd_pos.ne').mp ht1)
      have hlt := Real.self_sub_one_lt_mul_log (div_nonneg hq_pos.le hd_pos.le) ht_ne
      have hmul := mul_lt_mul_of_pos_left hlt hd_pos
      have h1 : d * (Q (a, b) / d - 1) = Q (a, b) - d := by field_simp [hd_pos.ne']
      have h2 : d * (Q (a, b) / d * Real.log (Q (a, b) / d)) =
          Q (a, b) * Real.log (Q (a, b) / d) := by
        field_simp [hd_pos.ne']
      linarith
  · intro heq
    rw [hsum_diff]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hq := heq q.1 q.2
    have hsub0 : Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2 = 0 := sub_eq_zero.mpr hq
    rcases (hQ₀ q).eq_or_lt with hq0 | hq_pos
    · rw [hsub0, ← hq0]; simp
    · rw [ite_eq_left hq_pos, hq, div_self]
      · simp
      · have hP_pos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hq_pos.ne' (hsupp q.1 q.2 hle)
        have hr_pos : 0 < ∑ c : α, Q (q.1, c) :=
          hq_pos.trans_le (Finset.single_le_sum (fun c _ ↦ hQ₀ (q.1, c)) (Finset.mem_univ q.2))
        exact (mul_pos hr_pos hP_pos).ne'

private noncomputable def coneLogFun (p : ℝ × ℝ) : ℝ :=
  p.1 * Real.log p.1 - p.1 * Real.log p.2

private lemma continuousOn_coneLogFun :
    ContinuousOn coneLogFun {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} := by
  intro p₀ hp₀
  rcases lt_or_ge 0 p₀.2 with hs_pos | hs_nonpos
  · have hcont : ContinuousAt coneLogFun p₀ := by
      refine (Real.continuous_mul_log.comp continuous_fst).continuousAt.sub ?_
      exact continuous_fst.continuousAt.mul
        ((Real.continuousAt_log hs_pos.ne').comp continuous_snd.continuousAt)
    exact hcont.continuousWithinAt
  · have hp₀0 : p₀.1 = 0 ∧ p₀.2 = 0 := ⟨le_antisymm (hp₀.2.trans hs_nonpos) hp₀.1,
      le_antisymm hs_nonpos (hp₀.1.trans hp₀.2)⟩
    have hp₀_eq : p₀ = (0, 0) := Prod.ext hp₀0.1 hp₀0.2
    rw [hp₀_eq, ContinuousWithinAt]
    dsimp only [coneLogFun]
    rw [zero_mul, sub_zero]
    have hmul_tendsto :
        Tendsto (fun p : ℝ × ℝ ↦ |p.1 * Real.log p.1| + |p.2 * Real.log p.2|)
          (𝓝[{p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2}] (0, 0)) (𝓝 (0 + 0)) := by
      refine Tendsto.add ?_ ?_
      · have hc : Continuous fun p : ℝ × ℝ ↦ |p.1 * Real.log p.1| :=
          continuous_abs.comp (Real.continuous_mul_log.comp continuous_fst)
        have h1 : Tendsto (fun p : ℝ × ℝ ↦ |p.1 * Real.log p.1|) (𝓝 (0, 0)) (𝓝 0) := by
          simpa using hc.tendsto (0, 0)
        exact h1.mono_left nhdsWithin_le_nhds
      · have hc : Continuous fun p : ℝ × ℝ ↦ |p.2 * Real.log p.2| :=
          continuous_abs.comp (Real.continuous_mul_log.comp continuous_snd)
        have h2 : Tendsto (fun p : ℝ × ℝ ↦ |p.2 * Real.log p.2|) (𝓝 (0, 0)) (𝓝 0) := by
          simpa using hc.tendsto (0, 0)
        exact h2.mono_left nhdsWithin_le_nhds
    rw [add_zero] at hmul_tendsto
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hmul_tendsto
    have hnhds1 : {p : ℝ × ℝ | p.2 < 1} ∈ 𝓝[{p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2}] (0, 0) :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hnhds1] with p hp hp1
    have hle2 : |p.1 * Real.log p.2| ≤ |p.2 * Real.log p.2| := by
      rcases hp.1.eq_or_lt with hx0 | hx_pos
      · rw [← hx0, zero_mul, abs_zero]
        exact abs_nonneg _
      · have hs_pos : 0 < p.2 := hx_pos.trans_le hp.2
        have hlog_neg : Real.log p.2 ≤ 0 := (Real.log_neg hs_pos hp1).le
        rw [abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_pos hs_pos,
          abs_of_nonpos hlog_neg]
        exact mul_le_mul_of_nonneg_right hp.2 (neg_nonneg.mpr hlog_neg)
    exact (abs_sub _ _).trans (add_le_add (le_refl _) hle2)

private lemma pairCondKLReal_eq_sum_coneLogFun {P : Matrix α α ℝ}
    {Q : α × α → ℝ} (hQ₀ : ∀ q, 0 ≤ Q q) (hsupp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0) :
    pairCondKLReal P Q =
      ∑ q : α × α, if 0 < P q.1 q.2 then
        coneLogFun (Q q, ∑ c : α, Q (q.1, c)) - Q q * Real.log (P q.1 q.2) else 0 := by
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hP : 0 < P q.1 q.2
  · rw [ite_eq_left hP]
    rcases (hQ₀ q).eq_or_lt with hq0 | hq_pos
    · simp [← hq0, coneLogFun]
    · rw [ite_eq_left hq_pos]
      have hr_pos : 0 < ∑ c : α, Q (q.1, c) :=
        hq_pos.trans_le (Finset.single_le_sum (fun c _ ↦ hQ₀ (q.1, c)) (Finset.mem_univ q.2))
      rw [Real.log_div hq_pos.ne' (mul_pos hr_pos hP).ne', Real.log_mul hr_pos.ne' hP.ne']
      dsimp only [coneLogFun]; ring
  · have hq0 : Q q = 0 := hsupp q.1 q.2 (not_lt.mp hP)
    simp [hP, hq0]

private lemma continuousOn_pairCondKLReal (P : Matrix α α ℝ) :
    ContinuousOn (pairCondKLReal P)
      {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
        ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} := by
  classical
  let F : Set (α × α → ℝ) := {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
    ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0}
  have hsum_cont : ContinuousOn (fun Q : α × α → ℝ ↦
      ∑ q : α × α, if 0 < P q.1 q.2 then
        coneLogFun (Q q, ∑ c : α, Q (q.1, c)) - Q q * Real.log (P q.1 q.2) else 0) F := by
    refine continuousOn_finsetSum Finset.univ fun q _ ↦ ?_
    by_cases hP : 0 < P q.1 q.2
    · simp only [ite_eq_left hP]
      have hmap_cont : Continuous (fun Q : α × α → ℝ ↦ (Q q, ∑ c : α, Q (q.1, c))) :=
        (continuous_apply q).prodMk (continuous_finsetSum _ fun c _ ↦ continuous_apply (q.1, c))
      have hmaps : Set.MapsTo (fun Q : α × α → ℝ ↦ (Q q, ∑ c : α, Q (q.1, c))) F
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} := fun Q hQ ↦
        ⟨hQ.1 q, Finset.single_le_sum (fun c _ ↦ hQ.1 (q.1, c)) (Finset.mem_univ q.2)⟩
      refine (continuousOn_coneLogFun.comp hmap_cont.continuousOn hmaps).sub ?_
      exact ((continuous_apply q).mul continuous_const).continuousOn
    · simp only [ite_eq_right hP]; exact continuousOn_const
  refine hsum_cont.congr fun Q hQ ↦ pairCondKLReal_eq_sum_coneLogFun hQ.1 hQ.2.2

/-- `markovPairRate P` is continuous on the compact convex polytope of shift-balanced pair
probability distributions supported on `{P > 0}`. -/
theorem continuousOn_markovPairRate_feasible (P : Matrix α α ℝ) :
    ContinuousOn (markovPairRate P)
      {Q : α × α → ℝ | IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} := by
  have hsub : {Q : α × α → ℝ | IsShiftBalancedPairProb Q ∧
      ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} ⊆
      {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
        ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} :=
    fun _ hQ ↦ ⟨hQ.1.1, hQ.1.2.1, hQ.2⟩
  have hcont : ContinuousOn (fun Q ↦ ENNReal.ofReal (pairCondKLReal P Q))
      {Q : α × α → ℝ | IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} :=
    ENNReal.continuous_ofReal.comp_continuousOn ((continuousOn_pairCondKLReal P).mono hsub)
  refine hcont.congr fun Q hQ ↦ ?_
  exact markovPairRate_eq_ofReal_pairCondKLReal hQ.1 hQ.2

private lemma isCompact_pairFeasible (P : Matrix α α ℝ) :
    IsCompact {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
      ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : α × α ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
      ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} ⊆
      Set.pi Set.univ fun _ : α × α ↦ Set.Icc (0 : ℝ) 1 := by
    intro Q hQ q _
    refine ⟨hQ.1 q, ?_⟩
    exact (Finset.single_le_sum (fun q' _ ↦ hQ.1 q') (Finset.mem_univ q)).trans_eq hQ.2.1
  have hclosed : IsClosed {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
      ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} := by
    have heq : {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
        ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} =
        (⋂ q, {Q : α × α → ℝ | 0 ≤ Q q}) ∩ {Q : α × α → ℝ | ∑ q, Q q = 1} ∩
          ⋂ a, ⋂ b, {Q : α × α → ℝ | P a b ≤ 0 → Q (a, b) = 0} := by
      ext Q; simp [and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun q ↦ isClosed_le continuous_const (continuous_apply q)).inter
      (isClosed_eq (by fun_prop : Continuous fun Q : α × α → ℝ ↦ ∑ q, Q q)
        continuous_const)).inter
      (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_)
    by_cases hP : P a b ≤ 0
    · simpa [hP] using isClosed_eq (continuous_apply (a, b)) continuous_const
    · simp [hP]
  exact hbox.of_isClosed_subset hclosed hsub

private lemma isGoodRateFunction_of_compact_continuousOn {X : Type*} [TopologicalSpace X]
    [T2Space X] {K : Set X} (hK : IsCompact K) {I : X → ℝ≥0∞}
    (hcont : ContinuousOn I K) (htop : ∀ x ∉ K, I x = ∞) :
    IsGoodRateFunction I := by
  have hcomp : ∀ α : ℝ≥0∞, α ≠ ∞ → IsCompact {x : X | I x ≤ α} := by
    intro α hα
    have heq : {x : X | I x ≤ α} = K ∩ I ⁻¹' Set.Iic α := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.2⟩
      by_cases hxK : x ∈ K
      · exact ⟨hxK, hx⟩
      · exact absurd (htop x hxK ▸ hx) (not_le.mpr (lt_top_iff_ne_top.mpr hα))
    rw [heq]
    have hpre := hcont.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Iic (a := α))
    exact hK.of_isClosed_subset hpre Set.inter_subset_left
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_, hcomp⟩
  by_cases hα : α = ∞
  · simp [hα]
  · exact (hcomp α hα).isClosed

/-- For any matrix `P`, `markovPairCondDiv P` is a good rate function. -/
theorem isGoodRateFunction_markovPairCondDiv (P : Matrix α α ℝ) :
    IsGoodRateFunction (markovPairCondDiv P) := by
  refine isGoodRateFunction_of_compact_continuousOn (isCompact_pairFeasible P) ?_ fun Q hQ ↦
    markovPairCondDiv_eq_top_of_not hQ
  have hcont : ContinuousOn (fun Q ↦ ENNReal.ofReal (pairCondKLReal P Q))
      {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
        ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} :=
    ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_pairCondKLReal P)
  exact hcont.congr fun Q hQ ↦ markovPairCondDiv_eq_ofReal_pairCondKLReal hQ.1 hQ.2.1 hQ.2.2

/-- `markovPairRate P` is a good rate function on `α × α → ℝ`. -/
theorem isGoodRateFunction_markovPairRate (P : Matrix α α ℝ) :
    IsGoodRateFunction (markovPairRate P) := by
  let K : Set (α × α → ℝ) :=
    {Q : α × α → ℝ | IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0}
  have hsub : K ⊆ {Q : α × α → ℝ | (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
      ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0} := fun _ hQ ↦ ⟨hQ.1.1, hQ.1.2.1, hQ.2⟩
  have hclosed : IsClosed K := by
    have heq : K = (⋂ q, {Q : α × α → ℝ | 0 ≤ Q q}) ∩
        ({Q : α × α → ℝ | ∑ q, Q q = 1} ∩
          ⋂ a, {Q : α × α → ℝ | (∑ b, Q (a, b)) = ∑ b, Q (b, a)}) ∩
        ⋂ a, ⋂ b, {Q : α × α → ℝ | P a b ≤ 0 → Q (a, b) = 0} := by
      ext Q; simp [K, and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun q ↦ isClosed_le continuous_const (continuous_apply q)).inter
      ((isClosed_eq (by fun_prop : Continuous fun Q : α × α → ℝ ↦ ∑ q, Q q)
        continuous_const).inter
      (isClosed_iInter fun a ↦ isClosed_eq
        (by fun_prop : Continuous fun Q : α × α → ℝ ↦ ∑ b, Q (a, b))
        (by fun_prop : Continuous fun Q : α × α → ℝ ↦ ∑ b, Q (b, a))))).inter
      (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_)
    by_cases hP : P a b ≤ 0
    · simpa [hP] using isClosed_eq (continuous_apply (a, b)) continuous_const
    · simp [hP]
  have hK : IsCompact K := (isCompact_pairFeasible P).of_isClosed_subset hclosed hsub
  exact isGoodRateFunction_of_compact_continuousOn hK (continuousOn_markovPairRate_feasible P)
    fun Q hQ ↦ markovPairRate_eq_top_of_not hQ

/-- Convexity of `markovPairRate P` for any row-stochastic matrix `P`. -/
theorem markovPairRate_combo_le [DecidableEq α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) {t₁ t₂ : ℝ≥0} (ht : t₁ + t₂ = 1) (Q₁ Q₂ : α × α → ℝ) :
    markovPairRate P ((t₁ : ℝ) • Q₁ + (t₂ : ℝ) • Q₂) ≤
      (t₁ : ℝ≥0∞) * markovPairRate P Q₁ + (t₂ : ℝ≥0∞) * markovPairRate P Q₂ := by
  classical
  rcases eq_or_lt_of_le t₁.2 with ht1 | ht1
  · have ht1' : t₁ = 0 := NNReal.coe_eq_zero.mp ht1.symm
    have ht2' : t₂ = 1 := by simpa [ht1'] using ht
    simp [ht1', ht2']
  rcases eq_or_lt_of_le t₂.2 with ht2 | ht2
  · have ht2' : t₂ = 0 := NNReal.coe_eq_zero.mp ht2.symm
    have ht1' : t₁ = 1 := by simpa [ht2'] using ht
    simp [ht1', ht2']
  by_cases h1 : IsShiftBalancedPairProb Q₁ ∧ ∀ a b : α, P a b ≤ 0 → Q₁ (a, b) = 0
  swap
  · rw [markovPairRate_eq_top_of_not h1,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp ht1.ne')), top_add]
    exact le_top
  by_cases h2 : IsShiftBalancedPairProb Q₂ ∧ ∀ a b : α, P a b ≤ 0 → Q₂ (a, b) = 0
  swap
  · rw [markovPairRate_eq_top_of_not h2,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp ht2.ne')), add_top]
    exact le_top
  let Q : α × α → ℝ := (t₁ : ℝ) • Q₁ + (t₂ : ℝ) • Q₂
  have ht_real : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
  have hQ_nonneg : ∀ q, 0 ≤ Q q := fun q ↦
    add_nonneg (mul_nonneg t₁.2 (h1.1.1 q)) (mul_nonneg t₂.2 (h2.1.1 q))
  have hQ_sum : ∑ q : α × α, Q q = 1 := by
    simp only [Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1.1.2.1, h2.1.2.1, mul_one, ht_real]
  have hQ_bal : ∀ a : α, (∑ b : α, Q (a, b)) = ∑ b : α, Q (b, a) := fun a ↦ by
    simp only [Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1.1.2.2 a, h2.1.2.2 a]
  have hQ_supp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 := fun a b hPab ↦ by
    simp [Q, h1.2 a b hPab, h2.2 a b hPab]
  rw [markovPairRate_eq_ofReal_pairCondKLReal ⟨hQ_nonneg, hQ_sum, hQ_bal⟩ hQ_supp,
    markovPairRate_eq_ofReal_pairCondKLReal h1.1 h1.2,
    markovPairRate_eq_ofReal_pairCondKLReal h2.1 h2.2]
  have hn1 : 0 ≤ pairCondKLReal P Q₁ := pairCondKLReal_nonneg hP h1.1.1 h1.1.2.1 h1.2
  have hn2 : 0 ≤ pairCondKLReal P Q₂ := pairCondKLReal_nonneg hP h2.1.1 h2.1.2.1 h2.2
  rw [← ENNReal.ofReal_coe_nnreal (p := t₁), ← ENNReal.ofReal_coe_nnreal (p := t₂),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg t₁), ← ENNReal.ofReal_mul (NNReal.coe_nonneg t₂),
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg t₁) hn1)
      (mul_nonneg (NNReal.coe_nonneg t₂) hn2)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∀ q : α × α,
      (if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0) ≤
        (t₁ : ℝ) * (if 0 < Q₁ q then
            Q₁ q * Real.log (Q₁ q / ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2)) else 0) +
          (t₂ : ℝ) * (if 0 < Q₂ q then
            Q₂ q * Real.log (Q₂ q / ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2)) else 0) := by
    intro q
    rcases (hQ_nonneg q).eq_or_lt with hq0 | hq_pos
    · have hq10 : Q₁ q = 0 := by
        have hsum0 : (t₁ : ℝ) * Q₁ q + (t₂ : ℝ) * Q₂ q = 0 := by simpa [Q] using hq0.symm
        have h10 : (t₁ : ℝ) * Q₁ q = 0 := le_antisymm
          (by linarith [mul_nonneg (NNReal.coe_nonneg t₂) (h2.1.1 q)])
          (mul_nonneg (NNReal.coe_nonneg t₁) (h1.1.1 q))
        exact (mul_eq_zero.mp h10).resolve_left ht1.ne'
      have hq20 : Q₂ q = 0 := by
        have hsum0 : (t₁ : ℝ) * Q₁ q + (t₂ : ℝ) * Q₂ q = 0 := by simpa [Q] using hq0.symm
        have h20 : (t₂ : ℝ) * Q₂ q = 0 := le_antisymm
          (by linarith [mul_nonneg (NNReal.coe_nonneg t₁) (h1.1.1 q)])
          (mul_nonneg (NNReal.coe_nonneg t₂) (h2.1.1 q))
        exact (mul_eq_zero.mp h20).resolve_left ht2.ne'
      simp [← hq0, hq10, hq20]
    · have hP_pos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hq_pos.ne' (hQ_supp q.1 q.2 hle)
      have hr_eq : (∑ c : α, Q (q.1, c)) =
          (t₁ : ℝ) * (∑ c : α, Q₁ (q.1, c)) + (t₂ : ℝ) * (∑ c : α, Q₂ (q.1, c)) := by
        simp only [Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      rw [ite_eq_left hq_pos]
      rcases (h1.1.1 q).eq_or_lt with hq10 | hq1_pos
      · symm at hq10
        have hq2_pos : 0 < Q₂ q := by
          have : 0 < (t₁ : ℝ) * Q₁ q + (t₂ : ℝ) * Q₂ q := hq_pos
          rw [hq10, mul_zero, zero_add] at this
          exact (mul_pos_iff_of_pos_left ht2).mp this
        have hQ_eq : Q q = (t₂ : ℝ) * Q₂ q := by simp [Q, hq10]
        have hr2_pos : 0 < ∑ c : α, Q₂ (q.1, c) :=
          hq2_pos.trans_le
            (Finset.single_le_sum (fun c _ ↦ h2.1.1 (q.1, c)) (Finset.mem_univ q.2))
        have hr_ge : (t₂ : ℝ) * (∑ c : α, Q₂ (q.1, c)) ≤ ∑ c : α, Q (q.1, c) := by
          rw [hr_eq]
          exact le_add_of_nonneg_left
            (mul_nonneg (NNReal.coe_nonneg t₁) (Finset.sum_nonneg fun c _ ↦ h1.1.1 (q.1, c)))
        rw [hq10, ite_eq_right (lt_irrefl (0 : ℝ)), mul_zero, zero_add, ite_eq_left hq2_pos,
          hQ_eq]
        have hdiv_le : ((t₂ : ℝ) * Q₂ q) / ((∑ c : α, Q (q.1, c)) * P q.1 q.2) ≤
            Q₂ q / ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2) := by
          rw [← mul_div_mul_left (Q₂ q) ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2) ht2.ne']
          refine div_le_div_of_nonneg_left (mul_nonneg (NNReal.coe_nonneg t₂) hq2_pos.le)
            (mul_pos ht2 (mul_pos hr2_pos hP_pos)) ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hr_ge hP_pos.le
        have hlog_le : Real.log (((t₂ : ℝ) * Q₂ q) / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) ≤
            Real.log (Q₂ q / ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2)) :=
          Real.log_le_log (div_pos (mul_pos ht2 hq2_pos)
            (mul_pos ((mul_pos ht2 hr2_pos).trans_le hr_ge) hP_pos)) hdiv_le
        calc ((t₂ : ℝ) * Q₂ q) *
              Real.log (((t₂ : ℝ) * Q₂ q) / ((∑ c : α, Q (q.1, c)) * P q.1 q.2))
            ≤ ((t₂ : ℝ) * Q₂ q) * Real.log (Q₂ q / ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2)) :=
              mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (NNReal.coe_nonneg t₂) hq2_pos.le)
          _ = (t₂ : ℝ) * (Q₂ q * Real.log (Q₂ q / ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2))) := by
              ring
      · rcases (h2.1.1 q).eq_or_lt with hq20 | hq2_pos
        · symm at hq20
          have hQ_eq : Q q = (t₁ : ℝ) * Q₁ q := by simp [Q, hq20]
          have hr1_pos : 0 < ∑ c : α, Q₁ (q.1, c) :=
            hq1_pos.trans_le
              (Finset.single_le_sum (fun c _ ↦ h1.1.1 (q.1, c)) (Finset.mem_univ q.2))
          have hr_ge : (t₁ : ℝ) * (∑ c : α, Q₁ (q.1, c)) ≤ ∑ c : α, Q (q.1, c) := by
            rw [hr_eq]
            exact le_add_of_nonneg_right
              (mul_nonneg (NNReal.coe_nonneg t₂) (Finset.sum_nonneg fun c _ ↦ h2.1.1 (q.1, c)))
          rw [hq20, ite_eq_right (lt_irrefl (0 : ℝ)), mul_zero, add_zero, ite_eq_left hq1_pos,
            hQ_eq]
          have hdiv_le : ((t₁ : ℝ) * Q₁ q) / ((∑ c : α, Q (q.1, c)) * P q.1 q.2) ≤
              Q₁ q / ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2) := by
            rw [← mul_div_mul_left (Q₁ q) ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2) ht1.ne']
            refine div_le_div_of_nonneg_left (mul_nonneg (NNReal.coe_nonneg t₁) hq1_pos.le)
              (mul_pos ht1 (mul_pos hr1_pos hP_pos)) ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hr_ge hP_pos.le
          have hlog_le : Real.log (((t₁ : ℝ) * Q₁ q) / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) ≤
              Real.log (Q₁ q / ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2)) :=
            Real.log_le_log (div_pos (mul_pos ht1 hq1_pos)
              (mul_pos ((mul_pos ht1 hr1_pos).trans_le hr_ge) hP_pos)) hdiv_le
          calc ((t₁ : ℝ) * Q₁ q) *
                Real.log (((t₁ : ℝ) * Q₁ q) / ((∑ c : α, Q (q.1, c)) * P q.1 q.2))
              ≤ ((t₁ : ℝ) * Q₁ q) * Real.log (Q₁ q / ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2)) :=
                mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (NNReal.coe_nonneg t₁) hq1_pos.le)
            _ = (t₁ : ℝ) * (Q₁ q * Real.log (Q₁ q / ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2))) := by
                ring
        · rw [ite_eq_left hq1_pos, ite_eq_left hq2_pos]
          have hr1_pos : 0 < ∑ c : α, Q₁ (q.1, c) :=
            hq1_pos.trans_le
              (Finset.single_le_sum (fun c _ ↦ h1.1.1 (q.1, c)) (Finset.mem_univ q.2))
          have hr2_pos : 0 < ∑ c : α, Q₂ (q.1, c) :=
            hq2_pos.trans_le
              (Finset.single_le_sum (fun c _ ↦ h2.1.1 (q.1, c)) (Finset.mem_univ q.2))
          let a : Fin 2 → ℝ := ![ (t₁ : ℝ) * Q₁ q, (t₂ : ℝ) * Q₂ q ]
          let b : Fin 2 → ℝ := ![ (t₁ : ℝ) * (∑ c : α, Q₁ (q.1, c)) * P q.1 q.2,
            (t₂ : ℝ) * (∑ c : α, Q₂ (q.1, c)) * P q.1 q.2 ]
          have ha : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ a i := fun i _ ↦ by
            fin_cases i <;>
              [exact mul_nonneg (NNReal.coe_nonneg t₁) hq1_pos.le;
                exact mul_nonneg (NNReal.coe_nonneg t₂) hq2_pos.le]
          have hb : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < b i := fun i _ ↦ by
            fin_cases i <;> [exact mul_pos (mul_pos ht1 hr1_pos) hP_pos;
              exact mul_pos (mul_pos ht2 hr2_pos) hP_pos]
          have hls := InformationTheory.sum_mul_log_div_le (s := (Finset.univ : Finset (Fin 2)))
            Finset.univ_nonempty ha hb
          have hsum_a : ∑ i : Fin 2, a i = Q q := by simp [a, Q, Fin.sum_univ_two]
          have hsum_b : ∑ i : Fin 2, b i = (∑ c : α, Q (q.1, c)) * P q.1 q.2 := by
            simp only [b, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hr_eq]
            ring
          have hrhs : ∑ i : Fin 2, a i * Real.log (a i / b i) =
              (t₁ : ℝ) * (Q₁ q * Real.log (Q₁ q / ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2))) +
                (t₂ : ℝ) * (Q₂ q * Real.log (Q₂ q / ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2))) := by
            simp only [a, b, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [show ((t₁ : ℝ) * Q₁ q) / ((t₁ : ℝ) * (∑ c : α, Q₁ (q.1, c)) * P q.1 q.2) =
                Q₁ q / ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2) by
              rw [mul_assoc]; exact mul_div_mul_left _ _ ht1.ne']
            rw [show ((t₂ : ℝ) * Q₂ q) / ((t₂ : ℝ) * (∑ c : α, Q₂ (q.1, c)) * P q.1 q.2) =
                Q₂ q / ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2) by
              rw [mul_assoc]; exact mul_div_mul_left _ _ ht2.ne']
            ring
          simpa [hsum_a, hsum_b, hrhs] using hls
  calc pairCondKLReal P Q
      ≤ ∑ q : α × α, ((t₁ : ℝ) * (if 0 < Q₁ q then
            Q₁ q * Real.log (Q₁ q / ((∑ c : α, Q₁ (q.1, c)) * P q.1 q.2)) else 0) +
          (t₂ : ℝ) * (if 0 < Q₂ q then
            Q₂ q * Real.log (Q₂ q / ((∑ c : α, Q₂ (q.1, c)) * P q.1 q.2)) else 0)) :=
        Finset.sum_le_sum fun q _ ↦ hterm q
    _ = (t₁ : ℝ) * pairCondKLReal P Q₁ + (t₂ : ℝ) * pairCondKLReal P Q₂ := by
        simp only [pairCondKLReal, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Zero-locus characterization of `markovPairRate P`: for an irreducible row-stochastic matrix
`P` with stationary probability row vector `π`, `markovPairRate P Q = 0` if and only if
`Q (a, b) = π a * P a b` for all `a, b : α`. -/
theorem markovPairRate_eq_zero_iff [DecidableEq α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible) {π : α → ℝ}
    (hπ_pos : ∀ a, 0 < π a) (hπ_sum : ∑ a, π a = 1) (hπP : π ᵥ* P = π) (Q : α × α → ℝ) :
    markovPairRate P Q = 0 ↔ ∀ a b : α, Q (a, b) = π a * P a b := by
  classical
  constructor
  · intro h0
    have hmem : IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 := by
      by_contra hnot
      rw [markovPairRate_eq_top_of_not hnot] at h0
      exact ENNReal.top_ne_zero h0
    rw [markovPairRate_eq_ofReal_pairCondKLReal hmem.1 hmem.2] at h0
    have hkl_le : pairCondKLReal P Q ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
    have hkl0 : pairCondKLReal P Q = 0 :=
      le_antisymm hkl_le (pairCondKLReal_nonneg hP hmem.1.1 hmem.1.2.1 hmem.2)
    have hq_eq := (pairCondKLReal_eq_zero_iff hP hmem.1.1 hmem.1.2.1 hmem.2).mp hkl0
    let r : α → ℝ := fun a ↦ ∑ c : α, Q (a, c)
    have hr_sum : ∑ a : α, r a = 1 := by
      simpa [r, Fintype.sum_prod_type] using hmem.1.2.1
    have hr_stat : r ᵥ* P = r := by
      ext b
      rw [Matrix.vecMul_apply]
      calc ∑ a : α, r a * P a b = ∑ a : α, Q (a, b) :=
            Finset.sum_congr rfl fun a _ ↦ (hq_eq a b).symm
        _ = ∑ a : α, Q (b, a) := (hmem.1.2.2 b).symm
        _ = r b := rfl
    have hr_ne : r ≠ 0 := fun h ↦ by
      have : (∑ a : α, r a) = 0 := by simp [h]
      linarith
    have hr_eq : r = π := by
      simpa [hr_sum] using
        (Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq hirr hπ_pos hπ_sum hπP hr_ne hr_stat).2
    intro a b
    have hsum_eq : (∑ c : α, Q (a, c)) = π a := congrFun hr_eq a
    simpa [hsum_eq] using hq_eq a b
  · intro hQ
    have hQ_nonneg : ∀ q : α × α, 0 ≤ Q q := fun q ↦ by
      rw [hQ q.1 q.2]
      exact mul_nonneg (hπ_pos q.1).le (nonneg_of_mem_rowStochastic hP)
    have hQ_row : ∀ a : α, ∑ b : α, Q (a, b) = π a := fun a ↦ by
      simp only [hQ, ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP a, mul_one]
    have hQ_sum : ∑ q : α × α, Q q = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [hQ_row, hπ_sum]
    have hQ_col : ∀ b : α, ∑ a : α, Q (a, b) = π b := fun b ↦ by
      simpa only [hQ, Matrix.vecMul_apply_eq_sum] using congrFun hπP b
    have hQ_bal : IsShiftBalancedPairProb Q := ⟨hQ_nonneg, hQ_sum, fun a ↦ by rw [hQ_row, hQ_col]⟩
    have hQ_supp : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 := fun a b hle ↦ by
      rw [hQ a b, le_antisymm hle (nonneg_of_mem_rowStochastic hP), mul_zero]
    rw [markovPairRate_eq_ofReal_pairCondKLReal hQ_bal hQ_supp]
    rw [(pairCondKLReal_eq_zero_iff hP hQ_nonneg hQ_sum hQ_supp).mpr fun a b ↦ by
      rw [hQ a b, hQ_row a], ENNReal.ofReal_zero]

private lemma coe_ennreal_iSup_ofReal_eq {ι : Type*} {φ : ι → ℝ} (h0 : ∃ u₀, 0 ≤ φ u₀) :
    ((⨆ u, ENNReal.ofReal (φ u) : ℝ≥0∞) : EReal) = ⨆ u, ((φ u : ℝ) : EReal) := by
  obtain ⟨u₀, hu₀⟩ := h0
  refine le_antisymm ?_ (iSup_le fun u ↦ ?_)
  · by_cases htop : (⨆ u, ((φ u : ℝ) : EReal)) = ⊤
    · rw [htop]; exact le_top
    have hnonneg : (0 : EReal) ≤ ⨆ u, ((φ u : ℝ) : EReal) :=
      (EReal.coe_nonneg.mpr hu₀).trans (le_iSup (fun v ↦ ((φ v : ℝ) : EReal)) u₀)
    have hbot : (⨆ u, ((φ u : ℝ) : EReal)) ≠ ⊥ := fun h ↦ by
      rw [h] at hnonneg; exact absurd hnonneg (by decide)
    set s : EReal := ⨆ u, ((φ u : ℝ) : EReal)
    have hs_nonneg : 0 ≤ s.toReal := EReal.toReal_nonneg hnonneg
    have hle_enn : (⨆ u, ENNReal.ofReal (φ u)) ≤ ENNReal.ofReal s.toReal :=
      iSup_le fun u ↦ ENNReal.ofReal_le_ofReal <| EReal.coe_le_coe_iff.mp <| by
        rw [EReal.coe_toReal htop hbot]; exact le_iSup (fun v ↦ ((φ v : ℝ) : EReal)) u
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_enn).trans_eq ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left hs_nonneg, EReal.coe_toReal htop hbot]
  · refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_iSup (fun v ↦ ENNReal.ofReal (φ v)) u))
    rw [EReal.coe_ennreal_ofReal]; exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)

/-- For an irreducible row-stochastic matrix `P` and any `r` in the probability simplex, the
Donsker–Varadhan rate functional equals the unrestricted `EReal` supremum without `max 0`
truncation. -/
theorem ereal_markovDonskerVaradhanRate_eq_iSup [DecidableEq α] [Nonempty α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible) {r : α → ℝ}
    (hr₀ : ∀ j, 0 ≤ r j) (hr₁ : ∑ j, r j = 1) :
    (markovDonskerVaradhanRate P r : EReal) =
      ⨆ u : {u : α → ℝ // ∀ j, 0 < u j},
        ((∑ j : α, r j * Real.log (u.1 j / (u.1 ᵥ* P) j) : ℝ) : EReal) := by
  rw [markovDonskerVaradhanRate_of_mem_simplex P hr₀ hr₁]
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπP⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hP hirr
  refine coe_ennreal_iSup_ofReal_eq ⟨⟨π, hπ_pos⟩, ?_⟩
  simp [hπP]

end RateProperties

end ProbabilityTheory
