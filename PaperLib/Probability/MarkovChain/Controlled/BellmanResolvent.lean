module

public import PaperLib.Probability.Control.CostLinearProgramming
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Controlled Markov Chain Bellman Resolvents, Kronecker Sensitivities, and Policy Separation

This module develops substochastic matrix resolvent inversion, stationary stochastic policy
block operators, Kronecker-product linearization identities for value, $Q$-value, and advantage
functions, asymptotic covariance formulas, uniform value error bounds, and compact policy
separation for finite-state discounted controlled Markov chains:

1. **Substochastic matrices and Bellman resolvent inversion**: `IsSubStochasticMatrix` with
   `isSubStochasticMatrix_def`, `@[simp, grind =] isSubStochasticMatrix_iff`,
   `IsStochasticMatrix.isSubStochasticMatrix`, closure under matrix multiplication
   `IsSubStochasticMatrix.mul`, invertibility `isUnit_one_sub_smul_of_isSubStochastic` for
   $0 \le \alpha < 1$, $\ell_1$ and $\ell_\infty$ resolvent bounds
   `abs_inv_one_sub_smul_mulVec_le` and `abs_inv_one_sub_smul_mulVec_le_sup'`, and continuity
   `continuousAt_inv_one_sub_smul`.
2. **Stationary stochastic policies, block matrices, and Bellman functions**: `IsStochasticPolicy`,
   block policy selector `policyBlockMatrix`, state broadcast matrix `stateBroadcastMatrix`,
   stacked action-transition matrix `stackedTransitionMatrix`, expected policy and transition
   rewards `expectedPolicyReward` and `expectedTransitionReward`, discounted policy value
   `cmcPolicyValue`, state-action $Q$-value `cmcPolicyQValue`, and advantage `cmcPolicyAdvantage`.
3. **Exact resolvent difference, Kronecker sensitivities, and asymptotic covariances**:
   vectorized transition perturbation `cmcVecTransposeDiff`, Kronecker-product sensitivity matrices
   `cmcValueSensMatrix`, `cmcQValueSensMatrix`, `cmcAdvantageSensMatrix`, and
   `cmcQValueProperSensMatrix`, exact difference identities `cmcPolicyValue_sub_eq_sensMatrix`,
   `cmcPolicyQValue_sub_eq_sensMatrix`, `cmcPolicyAdvantage_sub_eq_sensMatrix`, and
   `cmcPolicyQValue_expectedTransitionReward_sub_eq`, joint continuity at $(M, \pi_0)$, and
   asymptotic covariance matrices `cmcValueAsympCov`, `cmcQValueAsympCov`,
   `cmcAdvantageAsympCov`, and `cmcQValueProperCov`.
4. **Uniform value error bound, compact policy separation, and non-vacuity witness**:
   `abs_cmcPolicyValue_sub_le_uniform`, compact policy separation `exists_delta_of_policy_gap`
   (together with `exists_delta_of_strict_value_gap` and `exists_delta_of_policy_gap_sup`), and
   concrete non-vacuity witness `exists_nontrivial_bellmanResolvent_witness` on
   $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$.

## Main declarations

* `ProbabilityTheory.IsSubStochasticMatrix`, `ProbabilityTheory.isSubStochasticMatrix_def`,
  `ProbabilityTheory.isSubStochasticMatrix_iff`,
  `ProbabilityTheory.IsStochasticMatrix.isSubStochasticMatrix`,
  `ProbabilityTheory.IsSubStochasticMatrix.mul`,
  `ProbabilityTheory.isUnit_one_sub_smul_of_isSubStochastic`,
  `ProbabilityTheory.abs_inv_one_sub_smul_mulVec_le`,
  `ProbabilityTheory.abs_inv_one_sub_smul_mulVec_le_sup'`,
  `ProbabilityTheory.continuousAt_inv_one_sub_smul`.
* `ProbabilityTheory.IsStochasticPolicy`, `ProbabilityTheory.isStochasticPolicy_def`,
  `ProbabilityTheory.isStochasticPolicy_iff`, `ProbabilityTheory.policyBlockMatrix`,
  `ProbabilityTheory.isStochasticMatrix_policyBlockMatrix`,
  `ProbabilityTheory.isSubStochasticMatrix_policyBlockMatrix`,
  `ProbabilityTheory.stateBroadcastMatrix`, `ProbabilityTheory.stackedTransitionMatrix`,
  `ProbabilityTheory.isSubStochasticMatrix_stackedTransitionMatrix`,
  `ProbabilityTheory.expectedPolicyReward`, `ProbabilityTheory.expectedTransitionReward`,
  `ProbabilityTheory.cmcPolicyValue`, `ProbabilityTheory.cmcPolicyQValue`,
  `ProbabilityTheory.cmcPolicyAdvantage`.
* `ProbabilityTheory.cmcVecTransposeDiff`, `ProbabilityTheory.cmcValueSensMatrix`,
  `ProbabilityTheory.cmcQValueSensMatrix`, `ProbabilityTheory.cmcAdvantageSensMatrix`,
  `ProbabilityTheory.cmcQValueProperSensMatrix`,
  `ProbabilityTheory.cmcPolicyValue_sub_eq_sensMatrix`,
  `ProbabilityTheory.cmcPolicyQValue_sub_eq_sensMatrix`,
  `ProbabilityTheory.cmcPolicyAdvantage_sub_eq_sensMatrix`,
  `ProbabilityTheory.cmcPolicyQValue_expectedTransitionReward_sub_eq`,
  `ProbabilityTheory.continuousAt_cmcValueSensMatrix`,
  `ProbabilityTheory.continuousAt_cmcQValueSensMatrix`,
  `ProbabilityTheory.continuousAt_cmcAdvantageSensMatrix`,
  `ProbabilityTheory.continuousAt_cmcQValueProperSensMatrix`,
  `ProbabilityTheory.cmcValueAsympCov`, `ProbabilityTheory.cmcQValueAsympCov`,
  `ProbabilityTheory.cmcAdvantageAsympCov`, `ProbabilityTheory.cmcQValueProperCov`.
* `ProbabilityTheory.abs_cmcPolicyValue_sub_le_uniform`,
  `ProbabilityTheory.exists_delta_of_strict_value_gap`,
  `ProbabilityTheory.exists_delta_of_policy_gap`,
  `ProbabilityTheory.exists_delta_of_policy_gap_sup`,
  `ProbabilityTheory.exists_nontrivial_bellmanResolvent_witness`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Kronecker

namespace ProbabilityTheory

/-! ### 1. Substochastic Matrices and Bellman Resolvent Inversion -/

section SubstochasticResolvent

/-- A rectangular matrix $P \in \mathbb{R}^{I \times J}$ with finite column index type $J$ is
row-substochastic if all entries are nonnegative and every row sum is at most $1$. -/
def IsSubStochasticMatrix {I J : Type*} [Fintype J] (P : Matrix I J ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j ≤ 1)

/-- Definitional unfolding for `ProbabilityTheory.IsSubStochasticMatrix`. -/
lemma isSubStochasticMatrix_def {I J : Type*} [Fintype J] (P : Matrix I J ℝ) :
    IsSubStochasticMatrix P ↔ (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j ≤ 1) :=
  Iff.rfl

/-- Entrywise characterization of `ProbabilityTheory.IsSubStochasticMatrix`. -/
@[simp, grind =]
lemma isSubStochasticMatrix_iff {I J : Type*} [Fintype J] (P : Matrix I J ℝ) :
    IsSubStochasticMatrix P ↔ (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j ≤ 1) :=
  Iff.rfl

/-- Entrywise nonnegativity of a row-substochastic matrix. -/
lemma IsSubStochasticMatrix.nonneg {I J : Type*} [Fintype J] {P : Matrix I J ℝ}
    (hP : IsSubStochasticMatrix P) (i : I) (j : J) : 0 ≤ P i j :=
  hP.1 i j

/-- Every row of a row-substochastic matrix sums to at most $1$. -/
lemma IsSubStochasticMatrix.row_sum_le {I J : Type*} [Fintype J] {P : Matrix I J ℝ}
    (hP : IsSubStochasticMatrix P) (i : I) : ∑ j, P i j ≤ 1 :=
  hP.2 i

/-- Every entry of a row-substochastic matrix is at most $1$. -/
lemma IsSubStochasticMatrix.le_one {I J : Type*} [Fintype J] {P : Matrix I J ℝ}
    (hP : IsSubStochasticMatrix P) (i : I) (j : J) : P i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ j)).trans (hP.row_sum_le i)

/-- Every row-stochastic matrix is row-substochastic. -/
theorem IsStochasticMatrix.isSubStochasticMatrix {I J : Type*} [Fintype J]
    {P : Matrix I J ℝ} (hP : IsStochasticMatrix P) : IsSubStochasticMatrix P :=
  ⟨hP.nonneg, fun i ↦ (hP.row_sum i).le⟩

/-- The product of two composable row-substochastic matrices is row-substochastic. -/
theorem IsSubStochasticMatrix.mul {I J K : Type*} [Fintype J] [Fintype K]
    {P : Matrix I J ℝ} {Q : Matrix J K ℝ}
    (hP : IsSubStochasticMatrix P) (hQ : IsSubStochasticMatrix Q) :
    IsSubStochasticMatrix (P * Q) := by
  refine ⟨fun i k ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP.nonneg i j) (hQ.nonneg j k),
    fun i ↦ ?_⟩
  calc
    ∑ k, (P * Q) i k = ∑ j, P i j * ∑ k, Q j k := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j, P i j * 1 := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hQ.row_sum_le j) (hP.nonneg i j)
    _ = ∑ j, P i j := by simp
    _ ≤ 1 := hP.row_sum_le i

/-- For a finite row-substochastic matrix $P$ and $0 \le \alpha < 1$, the resolvent operator
$I - \alpha P$ is a unit. -/
theorem isUnit_one_sub_smul_of_isSubStochastic {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℝ} (hP : IsSubStochasticMatrix P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsUnit (1 - α • P) := by
  have hker : LinearMap.ker (Matrix.mulVecLin (1 - α • P)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [Matrix.mulVecLin_apply] at hv
    by_cases hI : IsEmpty I
    · ext i
      exact isEmptyElim i
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hI
      set Mv : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ fun j ↦ |v j|
      have hMv_nonneg : 0 ≤ Mv :=
        (abs_nonneg (v i₀)).trans (Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i₀))
      have hMv_le : Mv ≤ α * Mv := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have hvi : v i = α * ∑ j, P i j * v j := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hv
          have hrow := congrFun hv i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
            dotProduct, sub_eq_zero] at hrow
          exact hrow
        calc
          |v i| = α * |∑ j, P i j * v j| := by
            rw [hvi, abs_mul, abs_of_nonneg hα0]
          _ ≤ α * ∑ j, |P i j * v j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hα0
          _ = α * ∑ j, P i j * |v j| := by
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (hP.nonneg i j)]
          _ ≤ α * ∑ j, P i j * Mv := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hα0
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j)) (hP.nonneg i j)
          _ = α * ((∑ j, P i j) * Mv) := by rw [← Finset.sum_mul]
          _ ≤ α * (1 * Mv) := by
            gcongr
            exact hP.row_sum_le i
          _ = α * Mv := by rw [one_mul]
      have hMv_zero : Mv ≤ 0 := by
        have hprod : (1 - α) * Mv ≤ 0 := by linarith
        nlinarith
      ext i
      have habs : |v i| ≤ 0 :=
        (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ i)).trans hMv_zero
      exact abs_nonpos_iff.mp habs
  have hrange : LinearMap.range (Matrix.mulVecLin (1 - α • P)) = ⊤ :=
    LinearMap.ker_eq_bot_iff_range_eq_top.mp hker
  have hex : ∀ j : I, ∃ col : I → ℝ, (1 - α • P) *ᵥ col = Pi.single j 1 := fun j ↦ by
    have hj : Pi.single j (1 : ℝ) ∈ LinearMap.range (Matrix.mulVecLin (1 - α • P)) :=
      hrange ▸ Submodule.mem_top
    obtain ⟨col, hcol⟩ := hj
    exact ⟨col, by simpa only [Matrix.mulVecLin_apply] using hcol⟩
  choose B hB using hex
  have hmul : (1 - α • P) * Matrix.of (fun i j ↦ B j i) = 1 := by
    ext i j
    have hij := congrFun (hB j) i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    change ((1 - α • P) *ᵥ B j) i = if i = j then 1 else 0
    rw [hij, Pi.single_apply, eq_comm]
  exact ⟨⟨1 - α • P, Matrix.of (fun i j ↦ B j i), hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

private lemma isUnit_det_of_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) : IsUnit A.det := by
  obtain ⟨u, rfl⟩ := hA
  exact ⟨⟨(u : Matrix I I ℝ).det, (↑u⁻¹ : Matrix I I ℝ).det,
    by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one],
    by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]⟩, rfl⟩

/-- Sup-norm entrywise bound $|((I - \alpha P)^{-1} v)_i| \le (\max_j |v_j|) / (1 - \alpha)$ for a
row-substochastic matrix $P$ and $0 \le \alpha < 1$. -/
theorem abs_inv_one_sub_smul_mulVec_le_sup' {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℝ} (hP : IsSubStochasticMatrix P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (v : I → ℝ) (i : I) :
    |((1 - α • P)⁻¹ *ᵥ v) i| ≤
      (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ |v j|) / (1 - α) := by
  set w : I → ℝ := (1 - α • P)⁻¹ *ᵥ v
  set Mw : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ |w j|
  set Mv : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ |v j|
  have hDet : IsUnit (1 - α • P).det :=
    isUnit_det_of_isUnit (isUnit_one_sub_smul_of_isSubStochastic hP hα0 hα1)
  have hmul : (1 - α • P) *ᵥ w = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
  have hMw_nonneg : 0 ≤ Mw :=
    (abs_nonneg (w i)).trans (Finset.le_sup' (fun j ↦ |w j|) (Finset.mem_univ i))
  have hMw_le : Mw ≤ Mv + α * Mw := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hwk : w k = v k + α * ∑ j, P k j * w j := by
      have hmul' := hmul
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul'
      have hrow := congrFun hmul' k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow
      linarith
    calc
      |w k| = |v k + α * ∑ j, P k j * w j| := by rw [hwk]
      _ ≤ |v k| + |α * ∑ j, P k j * w j| := abs_add_le _ _
      _ ≤ Mv + α * ∑ j, P k j * |w j| := by
        refine add_le_add (Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ k)) ?_
        rw [abs_mul, abs_of_nonneg hα0]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) hα0
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hP.nonneg k j)]
      _ ≤ Mv + α * ∑ j, P k j * Mw := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hα0) Mv
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun u ↦ |w u|) (Finset.mem_univ j)) (hP.nonneg k j)
      _ = Mv + α * ((∑ j, P k j) * Mw) := by rw [← Finset.sum_mul]
      _ ≤ Mv + α * (1 * Mw) := by
        gcongr
        exact hP.row_sum_le k
      _ = Mv + α * Mw := by rw [one_mul]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hMw_bound : Mw ≤ Mv / (1 - α) := by
    rw [le_div_iff₀ h1α]
    linarith
  exact (Finset.le_sup' (fun j ↦ |w j|) (Finset.mem_univ i)).trans hMw_bound

/-- $\ell_1$ entrywise bound $|((I - \alpha P)^{-1} v)_i| \le (\sum_j |v_j|) / (1 - \alpha)$ for a
row-substochastic matrix $P$ and $0 \le \alpha < 1$. -/
theorem abs_inv_one_sub_smul_mulVec_le {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℝ} (hP : IsSubStochasticMatrix P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (v : I → ℝ) (i : I) :
    |((1 - α • P)⁻¹ *ᵥ v) i| ≤ (∑ j, |v j|) / (1 - α) := by
  refine (abs_inv_one_sub_smul_mulVec_le_sup' hP hα0 hα1 v i).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hα1.le)
  exact Finset.sup'_le _ _ fun j _ ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)

/-- Continuity of the matrix resolvent $P \mapsto (I - \alpha P)^{-1}$ at any row-substochastic
matrix $P_0$ for $0 \le \alpha < 1$. -/
theorem continuousAt_inv_one_sub_smul {I : Type*} [Fintype I] [DecidableEq I]
    {P₀ : Matrix I I ℝ} (hP₀ : IsSubStochasticMatrix P₀) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ContinuousAt (fun P : Matrix I I ℝ ↦ (1 - α • P)⁻¹) P₀ := by
  have hDet : IsUnit (1 - α • P₀).det :=
    isUnit_det_of_isUnit (isUnit_one_sub_smul_of_isSubStochastic hP₀ hα0 hα1)
  have hInv : ContinuousAt Ring.inverse (1 - α • P₀).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hDet.ne_zero
  exact (continuousAt_matrix_inv (1 - α • P₀) hInv).comp
    (f := fun P : Matrix I I ℝ ↦ 1 - α • P) (by fun_prop)

end SubstochasticResolvent

/-! ### 2. Stationary Stochastic Policies, Block Matrices, and Bellman Functions -/

section PoliciesAndBellmanFunctions

variable {S A : Type*}

/-- A stationary stochastic policy $\pi : S \to A \to \mathbb{R}$ assigns a probability
distribution over actions to each state. -/
def IsStochasticPolicy [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s l, 0 ≤ π s l) ∧ (∀ s, ∑ l, π s l = 1)

/-- Definitional unfolding for `ProbabilityTheory.IsStochasticPolicy`. -/
lemma isStochasticPolicy_def [Fintype A] (π : S → A → ℝ) :
    IsStochasticPolicy π ↔ (∀ s l, 0 ≤ π s l) ∧ (∀ s, ∑ l, π s l = 1) :=
  Iff.rfl

/-- Entrywise characterization of `ProbabilityTheory.IsStochasticPolicy`. -/
@[simp, grind =]
lemma isStochasticPolicy_iff [Fintype A] (π : S → A → ℝ) :
    IsStochasticPolicy π ↔ (∀ s l, 0 ≤ π s l) ∧ (∀ s, ∑ l, π s l = 1) :=
  Iff.rfl

/-- Entrywise nonnegativity of a stationary stochastic policy. -/
lemma IsStochasticPolicy.nonneg [Fintype A] {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    (s : S) (l : A) : 0 ≤ π s l :=
  hπ.1 s l

/-- Unit row-sum property of a stationary stochastic policy. -/
lemma IsStochasticPolicy.row_sum [Fintype A] {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    (s : S) : ∑ l, π s l = 1 :=
  hπ.2 s

/-- Entrywise upper bound $\pi(s, l) \le 1$ for a stationary stochastic policy. -/
lemma IsStochasticPolicy.le_one [Fintype A] {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    (s : S) (l : A) : π s l ≤ 1 :=
  hπ.row_sum s ▸ Finset.single_le_sum (fun l' _ ↦ hπ.nonneg s l') (Finset.mem_univ l)

/-- Block-diagonal policy selector matrix $\Pi \in \mathbb{R}^{S \times (S \times A)}$ with
$\Pi_{s, (s', l)} = \mathbf{1}_{s = s'} \pi(s, l)$. -/
def policyBlockMatrix [DecidableEq S] (π : S → A → ℝ) : Matrix S (S × A) ℝ :=
  Matrix.of fun s p ↦ if s = p.1 then π s p.2 else 0

/-- Definitional unfolding for `ProbabilityTheory.policyBlockMatrix`. -/
lemma policyBlockMatrix_def [DecidableEq S] (π : S → A → ℝ) :
    policyBlockMatrix π = Matrix.of fun s p ↦ if s = p.1 then π s p.2 else 0 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.policyBlockMatrix`. -/
@[simp, grind =]
lemma policyBlockMatrix_apply [DecidableEq S] (π : S → A → ℝ) (s : S) (p : S × A) :
    policyBlockMatrix π s p = if s = p.1 then π s p.2 else 0 :=
  rfl

/-- Continuity of `ProbabilityTheory.policyBlockMatrix` in the policy $\pi$. -/
lemma continuous_policyBlockMatrix [DecidableEq S] :
    Continuous (policyBlockMatrix : (S → A → ℝ) → Matrix S (S × A) ℝ) := by
  refine continuous_matrix fun s p ↦ ?_
  by_cases h : s = p.1
  · simp only [policyBlockMatrix_apply, h, ↓reduceIte]; fun_prop
  · simp only [policyBlockMatrix_apply, h, ↓reduceIte]; exact continuous_const

/-- For a stationary stochastic policy $\pi$, `policyBlockMatrix π` is row-stochastic. -/
theorem isStochasticMatrix_policyBlockMatrix [Fintype S] [DecidableEq S] [Fintype A]
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π) :
    IsStochasticMatrix (policyBlockMatrix π) := by
  refine ⟨fun s p ↦ ?_, fun s ↦ ?_⟩
  · rw [policyBlockMatrix_apply]
    split_ifs
    · exact hπ.nonneg s p.2
    · exact le_rfl
  · simp only [policyBlockMatrix_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hπ.row_sum s

/-- For a stationary stochastic policy $\pi$, `policyBlockMatrix π` is row-substochastic. -/
theorem isSubStochasticMatrix_policyBlockMatrix [Fintype S] [DecidableEq S] [Fintype A]
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π) :
    IsSubStochasticMatrix (policyBlockMatrix π) :=
  (isStochasticMatrix_policyBlockMatrix hπ).isSubStochasticMatrix

/-- State broadcast matrix $K \in \mathbb{R}^{(S \times A) \times S}$ with
$K_{(s, l), s'} = \mathbf{1}_{s = s'}$, corresponding to $\mathrm{diag}(\mathbf{1}_k, \dots,
\mathbf{1}_k)$ in $A_\Pi = Q_\Pi - K V_\Pi$. -/
def stateBroadcastMatrix (S A : Type*) [DecidableEq S] : Matrix (S × A) S ℝ :=
  Matrix.of fun p s ↦ if p.1 = s then 1 else 0

/-- Definitional unfolding for `ProbabilityTheory.stateBroadcastMatrix`. -/
lemma stateBroadcastMatrix_def (S A : Type*) [DecidableEq S] :
    stateBroadcastMatrix S A = Matrix.of fun p s ↦ if p.1 = s then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.stateBroadcastMatrix`. -/
@[simp, grind =]
lemma stateBroadcastMatrix_apply (S A : Type*) [DecidableEq S] (p : S × A) (s : S) :
    stateBroadcastMatrix S A p s = if p.1 = s then 1 else 0 :=
  rfl

/-- Action of `stateBroadcastMatrix S A` on a state vector $v : S \to \mathbb{R}$. -/
@[simp]
lemma stateBroadcastMatrix_mulVec [Fintype S] [DecidableEq S] (v : S → ℝ) (p : S × A) :
    (stateBroadcastMatrix S A *ᵥ v) p = v p.1 := by
  simp [Matrix.mulVec, dotProduct]

/-- Stacked action-transition matrix $M_{\mathrm{stack}} \in \mathbb{R}^{(S \times A) \times S}$
with entry $M_l(s, t)$ at row $(s, l)$ and column $t$. -/
def stackedTransitionMatrix (M : A → S → S → ℝ) : Matrix (S × A) S ℝ :=
  Matrix.of fun p t ↦ M p.2 p.1 t

/-- Definitional unfolding for `ProbabilityTheory.stackedTransitionMatrix`. -/
lemma stackedTransitionMatrix_def (M : A → S → S → ℝ) :
    stackedTransitionMatrix M = Matrix.of fun p t ↦ M p.2 p.1 t :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.stackedTransitionMatrix`. -/
@[simp, grind =]
lemma stackedTransitionMatrix_apply (M : A → S → S → ℝ) (p : S × A) (t : S) :
    stackedTransitionMatrix M p t = M p.2 p.1 t :=
  rfl

/-- Continuity of `ProbabilityTheory.stackedTransitionMatrix` in $M$. -/
lemma continuous_stackedTransitionMatrix :
    Continuous (stackedTransitionMatrix : (A → S → S → ℝ) → Matrix (S × A) S ℝ) := by
  refine continuous_matrix fun p t ↦ ?_
  dsimp only [stackedTransitionMatrix_apply]
  fun_prop

/-- If every action transition matrix $M_l$ is row-substochastic, then `stackedTransitionMatrix M`
is row-substochastic. -/
theorem isSubStochasticMatrix_stackedTransitionMatrix [Fintype S] {M : A → S → S → ℝ}
    (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l))) :
    IsSubStochasticMatrix (stackedTransitionMatrix M) :=
  ⟨fun p t ↦ (hM p.2).nonneg p.1 t, fun p ↦ (hM p.2).row_sum_le p.1⟩

/-- If every action transition matrix $M_l$ is row-stochastic, then `stackedTransitionMatrix M`
is row-stochastic. -/
theorem isStochasticMatrix_stackedTransitionMatrix [Fintype S] {M : A → S → S → ℝ}
    (hM : ∀ l, IsStochasticMatrix (Matrix.of (M l))) :
    IsStochasticMatrix (stackedTransitionMatrix M) :=
  ⟨fun p t ↦ (hM p.2).nonneg p.1 t, fun p ↦ (hM p.2).row_sum p.1⟩

/-- Expected one-step reward $g(s) = \sum_{l \in A} \pi(s, l) \tilde{g}(s, l)$ under policy
$\pi$. -/
def expectedPolicyReward [Fintype A] (π : S → A → ℝ) (gTilde : S → A → ℝ) (s : S) : ℝ :=
  ∑ l : A, π s l * gTilde s l

/-- Definitional unfolding for `ProbabilityTheory.expectedPolicyReward`. -/
lemma expectedPolicyReward_def [Fintype A] (π : S → A → ℝ) (gTilde : S → A → ℝ) (s : S) :
    expectedPolicyReward π gTilde s = ∑ l : A, π s l * gTilde s l :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.expectedPolicyReward`. -/
@[simp, grind =]
lemma expectedPolicyReward_apply [Fintype A] (π : S → A → ℝ) (gTilde : S → A → ℝ) (s : S) :
    expectedPolicyReward π gTilde s = ∑ l : A, π s l * gTilde s l :=
  rfl

/-- Expected one-step reward $r(s, l) = \sum_{t \in S} M_l(s, t) \tilde{r}(s, l, t)$ under
transition kernel $M$. -/
def expectedTransitionReward [Fintype S] (M : A → S → S → ℝ) (rTilde : S → A → S → ℝ)
    (p : S × A) : ℝ :=
  ∑ t : S, M p.2 p.1 t * rTilde p.1 p.2 t

/-- Definitional unfolding for `ProbabilityTheory.expectedTransitionReward`. -/
lemma expectedTransitionReward_def [Fintype S] (M : A → S → S → ℝ) (rTilde : S → A → S → ℝ)
    (p : S × A) :
    expectedTransitionReward M rTilde p = ∑ t : S, M p.2 p.1 t * rTilde p.1 p.2 t :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.expectedTransitionReward`. -/
@[simp, grind =]
lemma expectedTransitionReward_apply [Fintype S] (M : A → S → S → ℝ) (rTilde : S → A → S → ℝ)
    (p : S × A) :
    expectedTransitionReward M rTilde p = ∑ t : S, M p.2 p.1 t * rTilde p.1 p.2 t :=
  rfl

/-- Discounted policy value vector $V_\Pi = (I - \alpha \Pi M)^{-1} g$. -/
noncomputable def cmcPolicyValue [Fintype S] [DecidableEq S] [Fintype A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) : S → ℝ :=
  (1 - α • (policyBlockMatrix π * stackedTransitionMatrix M))⁻¹ *ᵥ g

/-- Definitional unfolding for `ProbabilityTheory.cmcPolicyValue`. -/
lemma cmcPolicyValue_def [Fintype S] [DecidableEq S] [Fintype A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) :
    cmcPolicyValue α M π g =
      (1 - α • (policyBlockMatrix π * stackedTransitionMatrix M))⁻¹ *ᵥ g :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cmcPolicyValue`. -/
@[simp, grind =]
lemma cmcPolicyValue_apply [Fintype S] [DecidableEq S] [Fintype A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (s : S) :
    cmcPolicyValue α M π g s =
      ((1 - α • (policyBlockMatrix π * stackedTransitionMatrix M))⁻¹ *ᵥ g) s :=
  rfl

/-- Discounted state-action $Q$-value vector $Q_\Pi = (I - \alpha M \Pi)^{-1} r$. -/
noncomputable def cmcPolicyQValue [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ) : S × A → ℝ :=
  (1 - α • (stackedTransitionMatrix M * policyBlockMatrix π))⁻¹ *ᵥ r

/-- Definitional unfolding for `ProbabilityTheory.cmcPolicyQValue`. -/
lemma cmcPolicyQValue_def [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ) :
    cmcPolicyQValue α M π r =
      (1 - α • (stackedTransitionMatrix M * policyBlockMatrix π))⁻¹ *ᵥ r :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cmcPolicyQValue`. -/
@[simp, grind =]
lemma cmcPolicyQValue_apply [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ) (p : S × A) :
    cmcPolicyQValue α M π r p =
      ((1 - α • (stackedTransitionMatrix M * policyBlockMatrix π))⁻¹ *ᵥ r) p :=
  rfl

/-- Discounted policy advantage vector $A_\Pi = Q_\Pi - K V_\Pi$. -/
noncomputable def cmcPolicyAdvantage [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (r : S × A → ℝ) : S × A → ℝ :=
  cmcPolicyQValue α M π r - stateBroadcastMatrix S A *ᵥ cmcPolicyValue α M π g

/-- Definitional unfolding for `ProbabilityTheory.cmcPolicyAdvantage`. -/
lemma cmcPolicyAdvantage_def [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (r : S × A → ℝ) :
    cmcPolicyAdvantage α M π g r =
      cmcPolicyQValue α M π r - stateBroadcastMatrix S A *ᵥ cmcPolicyValue α M π g :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cmcPolicyAdvantage`. -/
@[simp, grind =]
lemma cmcPolicyAdvantage_apply [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (r : S × A → ℝ) (p : S × A) :
    cmcPolicyAdvantage α M π g r p =
      cmcPolicyQValue α M π r p - cmcPolicyValue α M π g p.1 := by
  simp [cmcPolicyAdvantage_def]

end PoliciesAndBellmanFunctions

/-! ### 3. Exact Resolvent Difference, Kronecker Sensitivities, and Asymptotic Covariances -/

section KroneckerSensitivityAndCovariance

variable {S A : Type*}

private lemma matrix_inv_sub_inv {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  have hADet : IsUnit A.det := isUnit_det_of_isUnit hA
  have hBDet : IsUnit B.det := isUnit_det_of_isUnit hB
  calc
    A⁻¹ - B⁻¹ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ hBDet, Matrix.nonsing_inv_mul _ hADet, Matrix.mul_one,
        Matrix.one_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Vectorized transpose transition difference $\mathrm{vec}(\widehat{M}^{\mathsf{T}} -
M^{\mathsf{T}}) \in \ell_2((S \times A) \times S)$ with coordinate
$\widehat{M}_l(s, t) - M_l(s, t)$ at $((s, l), t)$. -/
def cmcVecTransposeDiff (Mhat M : A → S → S → ℝ) : EuclideanSpace ℝ ((S × A) × S) :=
  WithLp.toLp 2 fun q ↦ Mhat q.1.2 q.1.1 q.2 - M q.1.2 q.1.1 q.2

/-- Definitional unfolding for `ProbabilityTheory.cmcVecTransposeDiff`. -/
lemma cmcVecTransposeDiff_def (Mhat M : A → S → S → ℝ) :
    cmcVecTransposeDiff Mhat M = WithLp.toLp 2 fun q ↦ Mhat q.1.2 q.1.1 q.2 - M q.1.2 q.1.1 q.2 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cmcVecTransposeDiff`. -/
@[simp, grind =]
lemma cmcVecTransposeDiff_apply (Mhat M : A → S → S → ℝ) (q : (S × A) × S) :
    cmcVecTransposeDiff Mhat M q = Mhat q.1.2 q.1.1 q.2 - M q.1.2 q.1.1 q.2 :=
  rfl

/-- Kronecker sensitivity matrix
$\alpha \bigl((I - \alpha \Pi \widehat{M})^{-1} \Pi \otimes V_\Pi^{\mathsf{T}}\bigr)$ for the
policy value difference $V_{\widehat{M}, \Pi} - V_{M, \Pi}$. -/
noncomputable def cmcValueSensMatrix [Fintype S] [DecidableEq S] [Fintype A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) :
    Matrix S ((S × A) × S) ℝ :=
  α • Matrix.reindex (Equiv.prodPUnit.{0, _} S) (Equiv.refl ((S × A) × S))
    (((1 - α • (policyBlockMatrix π * stackedTransitionMatrix Mhat))⁻¹ *
        policyBlockMatrix π) ⊗ₖ
      Matrix.of fun (_ : Unit) (t : S) ↦ cmcPolicyValue α M π g t)

/-- Definitional unfolding for `ProbabilityTheory.cmcValueSensMatrix`. -/
lemma cmcValueSensMatrix_def [Fintype S] [DecidableEq S] [Fintype A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) :
    cmcValueSensMatrix α Mhat M π g =
      α • Matrix.reindex (Equiv.prodPUnit.{0, _} S) (Equiv.refl ((S × A) × S))
        (((1 - α • (policyBlockMatrix π * stackedTransitionMatrix Mhat))⁻¹ *
            policyBlockMatrix π) ⊗ₖ
          Matrix.of fun (_ : Unit) (t : S) ↦ cmcPolicyValue α M π g t) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cmcValueSensMatrix`. -/
@[simp, grind =]
lemma cmcValueSensMatrix_apply [Fintype S] [DecidableEq S] [Fintype A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ)
    (s : S) (q : (S × A) × S) :
    cmcValueSensMatrix α Mhat M π g s q =
      α * (((1 - α • (policyBlockMatrix π * stackedTransitionMatrix Mhat))⁻¹ *
        policyBlockMatrix π : Matrix S (S × A) ℝ) s q.1) *
        cmcPolicyValue α M π g q.2 := by
  simp only [cmcValueSensMatrix, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, smul_eq_mul, Equiv.refl_symm, Equiv.coe_refl,
    id_eq, Equiv.prodPUnit_symm_apply]
  ring

/-- Kronecker sensitivity matrix
$\alpha \bigl((I - \alpha \widehat{M} \Pi)^{-1} \otimes (\Pi Q_\Pi)^{\mathsf{T}}\bigr)$ for the
policy $Q$-value difference $Q_{\widehat{M}, \Pi} - Q_{M, \Pi}$. -/
noncomputable def cmcQValueSensMatrix [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ) :
    Matrix (S × A) ((S × A) × S) ℝ :=
  α • Matrix.reindex (Equiv.prodPUnit.{0, _} (S × A)) (Equiv.refl ((S × A) × S))
    ((1 - α • (stackedTransitionMatrix Mhat * policyBlockMatrix π))⁻¹ ⊗ₖ
      Matrix.of fun (_ : Unit) (t : S) ↦
        (policyBlockMatrix π *ᵥ cmcPolicyQValue α M π r) t)

/-- Definitional unfolding for `ProbabilityTheory.cmcQValueSensMatrix`. -/
lemma cmcQValueSensMatrix_def [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ) :
    cmcQValueSensMatrix α Mhat M π r =
      α • Matrix.reindex (Equiv.prodPUnit.{0, _} (S × A)) (Equiv.refl ((S × A) × S))
        ((1 - α • (stackedTransitionMatrix Mhat * policyBlockMatrix π))⁻¹ ⊗ₖ
          Matrix.of fun (_ : Unit) (t : S) ↦
            (policyBlockMatrix π *ᵥ cmcPolicyQValue α M π r) t) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cmcQValueSensMatrix`. -/
@[simp, grind =]
lemma cmcQValueSensMatrix_apply [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ)
    (p : S × A) (q : (S × A) × S) :
    cmcQValueSensMatrix α Mhat M π r p q =
      α * ((1 - α • (stackedTransitionMatrix Mhat * policyBlockMatrix π))⁻¹ :
          Matrix (S × A) (S × A) ℝ) p q.1 *
        (policyBlockMatrix π *ᵥ cmcPolicyQValue α M π r) q.2 := by
  simp only [cmcQValueSensMatrix, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, smul_eq_mul, Equiv.refl_symm, Equiv.coe_refl,
    id_eq, Equiv.prodPUnit_symm_apply]
  ring

/-- Sensitivity matrix $J_A = J_Q - K J_V$ for the advantage difference
$A_{\widehat{M}, \Pi} - A_{M, \Pi}$. -/
noncomputable def cmcAdvantageSensMatrix [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (r : S × A → ℝ) :
    Matrix (S × A) ((S × A) × S) ℝ :=
  cmcQValueSensMatrix α Mhat M π r -
    stateBroadcastMatrix S A * cmcValueSensMatrix α Mhat M π g

/-- Definitional unfolding for `ProbabilityTheory.cmcAdvantageSensMatrix`. -/
lemma cmcAdvantageSensMatrix_def [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (r : S × A → ℝ) :
    cmcAdvantageSensMatrix α Mhat M π g r =
      cmcQValueSensMatrix α Mhat M π r -
        stateBroadcastMatrix S A * cmcValueSensMatrix α Mhat M π g :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cmcAdvantageSensMatrix`. -/
@[simp, grind =]
lemma cmcAdvantageSensMatrix_apply [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (r : S × A → ℝ)
    (p : S × A) (q : (S × A) × S) :
    cmcAdvantageSensMatrix α Mhat M π g r p q =
      cmcQValueSensMatrix α Mhat M π r p q - cmcValueSensMatrix α Mhat M π g p.1 q := by
  simp only [cmcAdvantageSensMatrix, Matrix.sub_apply, Matrix.mul_apply, stateBroadcastMatrix_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Total sensitivity matrix for $Q_{\widehat{M}, \Pi}$ when the state-action reward
$r(s, l) = \sum_t M_l(s, t) \tilde{r}(s, l, t)$ is also estimated via $\widehat{M}$. -/
noncomputable def cmcQValueProperSensMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (rTilde : S → A → S → ℝ) :
    Matrix (S × A) ((S × A) × S) ℝ :=
  let Bhat : Matrix (S × A) (S × A) ℝ :=
    (1 - α • (stackedTransitionMatrix Mhat * policyBlockMatrix π))⁻¹
  Matrix.of fun p₁ q ↦
    Bhat p₁ q.1 *
      (rTilde q.1.1 q.1.2 q.2 +
        α * (policyBlockMatrix π *ᵥ
          cmcPolicyQValue α M π (expectedTransitionReward M rTilde)) q.2)

/-- Definitional unfolding for `ProbabilityTheory.cmcQValueProperSensMatrix`. -/
lemma cmcQValueProperSensMatrix_def [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (rTilde : S → A → S → ℝ) :
    cmcQValueProperSensMatrix α Mhat M π rTilde =
      let Bhat : Matrix (S × A) (S × A) ℝ :=
        (1 - α • (stackedTransitionMatrix Mhat * policyBlockMatrix π))⁻¹
      Matrix.of fun p₁ q ↦
        Bhat p₁ q.1 *
          (rTilde q.1.1 q.1.2 q.2 +
            α * (policyBlockMatrix π *ᵥ
              cmcPolicyQValue α M π (expectedTransitionReward M rTilde)) q.2) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cmcQValueProperSensMatrix`. -/
@[simp, grind =]
lemma cmcQValueProperSensMatrix_apply [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (Mhat M : A → S → S → ℝ) (π : S → A → ℝ) (rTilde : S → A → S → ℝ)
    (p₁ : S × A) (q : (S × A) × S) :
    cmcQValueProperSensMatrix α Mhat M π rTilde p₁ q =
      ((1 - α • (stackedTransitionMatrix Mhat * policyBlockMatrix π))⁻¹ :
          Matrix (S × A) (S × A) ℝ) p₁ q.1 *
        (rTilde q.1.1 q.1.2 q.2 +
          α * (policyBlockMatrix π *ᵥ
            cmcPolicyQValue α M π (expectedTransitionReward M rTilde)) q.2) :=
  rfl

/-- Exact Kronecker linearization identity for the policy value difference
$V_{\widehat{M}, \Pi} - V_{M, \Pi} = J_V(\widehat{M}, M, \Pi) \mathrm{vec}(\widehat{M}^{\mathsf{T}}
- M^{\mathsf{T}})$. -/
theorem cmcPolicyValue_sub_eq_sensMatrix [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {Mhat M : A → S → S → ℝ}
    (hMhat : ∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l)))
    (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ) :
    WithLp.toLp 2 (cmcPolicyValue α Mhat π g - cmcPolicyValue α M π g) =
      (cmcValueSensMatrix α Mhat M π g).toEuclideanLin (cmcVecTransposeDiff Mhat M) := by
  set PiM := policyBlockMatrix π
  set MhatS := stackedTransitionMatrix Mhat
  set MS := stackedTransitionMatrix M
  set AhatInv : Matrix S S ℝ := (1 - α • (PiM * MhatS))⁻¹
  set AInv : Matrix S S ℝ := (1 - α • (PiM * MS))⁻¹
  have hAhat : IsUnit (1 - α • (PiM * MhatS)) :=
    isUnit_one_sub_smul_of_isSubStochastic
      ((isSubStochasticMatrix_policyBlockMatrix hπ).mul
        (isSubStochasticMatrix_stackedTransitionMatrix hMhat)) hα0 hα1
  have hA : IsUnit (1 - α • (PiM * MS)) :=
    isUnit_one_sub_smul_of_isSubStochastic
      ((isSubStochasticMatrix_policyBlockMatrix hπ).mul
        (isSubStochasticMatrix_stackedTransitionMatrix hM)) hα0 hα1
  have hDiff : (1 - α • (PiM * MS)) - (1 - α • (PiM * MhatS)) = α • (PiM * (MhatS - MS)) := by
    simp only [Matrix.mul_sub, smul_sub, sub_sub_sub_cancel_left]
  have hInvSub : (AhatInv - AInv) *ᵥ g =
      α • ((AhatInv * PiM) *ᵥ ((MhatS - MS) *ᵥ (AInv *ᵥ g))) := by
    change ((1 - α • (PiM * MhatS))⁻¹ - (1 - α • (PiM * MS))⁻¹) *ᵥ g = _
    rw [matrix_inv_sub_inv hAhat hA, hDiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]
    congr 1
    simp only [AhatInv, AInv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext s
  change (cmcPolicyValue α Mhat π g - cmcPolicyValue α M π g) s =
    ((cmcValueSensMatrix α Mhat M π g) *ᵥ (cmcVecTransposeDiff Mhat M).ofLp) s
  rw [Pi.sub_apply, cmcPolicyValue_apply, cmcPolicyValue_apply]
  change (AhatInv *ᵥ g - AInv *ᵥ g) s = _
  rw [← Matrix.sub_mulVec, hInvSub, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, MhatS, MS, stackedTransitionMatrix_apply,
    cmcValueSensMatrix_apply, WithLp.ofLp_toLp, cmcVecTransposeDiff, AhatInv, AInv,
    cmcPolicyValue_apply]
  nth_rw 2 [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Exact Kronecker linearization identity for the policy $Q$-value difference
$Q_{\widehat{M}, \Pi} - Q_{M, \Pi} = J_Q(\widehat{M}, M, \Pi) \mathrm{vec}(\widehat{M}^{\mathsf{T}}
- M^{\mathsf{T}})$. -/
theorem cmcPolicyQValue_sub_eq_sensMatrix [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {Mhat M : A → S → S → ℝ}
    (hMhat : ∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l)))
    (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (r : S × A → ℝ) :
    WithLp.toLp 2 (cmcPolicyQValue α Mhat π r - cmcPolicyQValue α M π r) =
      (cmcQValueSensMatrix α Mhat M π r).toEuclideanLin (cmcVecTransposeDiff Mhat M) := by
  set PiM := policyBlockMatrix π
  set MhatS := stackedTransitionMatrix Mhat
  set MS := stackedTransitionMatrix M
  set BhatInv : Matrix (S × A) (S × A) ℝ := (1 - α • (MhatS * PiM))⁻¹
  set BInv : Matrix (S × A) (S × A) ℝ := (1 - α • (MS * PiM))⁻¹
  have hBhat : IsUnit (1 - α • (MhatS * PiM)) :=
    isUnit_one_sub_smul_of_isSubStochastic
      ((isSubStochasticMatrix_stackedTransitionMatrix hMhat).mul
        (isSubStochasticMatrix_policyBlockMatrix hπ)) hα0 hα1
  have hB : IsUnit (1 - α • (MS * PiM)) :=
    isUnit_one_sub_smul_of_isSubStochastic
      ((isSubStochasticMatrix_stackedTransitionMatrix hM).mul
        (isSubStochasticMatrix_policyBlockMatrix hπ)) hα0 hα1
  have hDiff : (1 - α • (MS * PiM)) - (1 - α • (MhatS * PiM)) = α • ((MhatS - MS) * PiM) := by
    simp only [Matrix.sub_mul, smul_sub, sub_sub_sub_cancel_left]
  have hInvSub : (BhatInv - BInv) *ᵥ r =
      α • (BhatInv *ᵥ ((MhatS - MS) *ᵥ (PiM *ᵥ (BInv *ᵥ r)))) := by
    change ((1 - α • (MhatS * PiM))⁻¹ - (1 - α • (MS * PiM))⁻¹) *ᵥ r = _
    rw [matrix_inv_sub_inv hBhat hB, hDiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]
    congr 1
    simp only [BhatInv, BInv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext p₁
  change (cmcPolicyQValue α Mhat π r - cmcPolicyQValue α M π r) p₁ =
    ((cmcQValueSensMatrix α Mhat M π r) *ᵥ (cmcVecTransposeDiff Mhat M).ofLp) p₁
  rw [Pi.sub_apply, cmcPolicyQValue_apply, cmcPolicyQValue_apply]
  change (BhatInv *ᵥ r - BInv *ᵥ r) p₁ = _
  rw [← Matrix.sub_mulVec, hInvSub, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, MhatS, MS, stackedTransitionMatrix_apply,
    cmcQValueSensMatrix_apply, WithLp.ofLp_toLp, cmcVecTransposeDiff, BhatInv, BInv,
    cmcPolicyQValue_apply]
  nth_rw 2 [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Exact Kronecker linearization identity for the policy advantage difference
$A_{\widehat{M}, \Pi} - A_{M, \Pi} = J_A(\widehat{M}, M, \Pi) \mathrm{vec}(\widehat{M}^{\mathsf{T}}
- M^{\mathsf{T}})$. -/
theorem cmcPolicyAdvantage_sub_eq_sensMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    {Mhat M : A → S → S → ℝ}
    (hMhat : ∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l)))
    (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ) (r : S × A → ℝ) :
    WithLp.toLp 2 (cmcPolicyAdvantage α Mhat π g r - cmcPolicyAdvantage α M π g r) =
      (cmcAdvantageSensMatrix α Mhat M π g r).toEuclideanLin (cmcVecTransposeDiff Mhat M) := by
  have hQ := cmcPolicyQValue_sub_eq_sensMatrix hMhat hM hπ hα0 hα1 r
  have hV := cmcPolicyValue_sub_eq_sensMatrix hMhat hM hπ hα0 hα1 g
  ext p
  have hpQ := congrArg (fun v : EuclideanSpace ℝ (S × A) ↦ v p) hQ
  have hpV := congrArg (fun v : EuclideanSpace ℝ S ↦ v p.1) hV
  change cmcPolicyQValue α Mhat π r p - cmcPolicyQValue α M π r p =
    ((cmcQValueSensMatrix α Mhat M π r) *ᵥ (cmcVecTransposeDiff Mhat M).ofLp) p at hpQ
  change cmcPolicyValue α Mhat π g p.1 - cmcPolicyValue α M π g p.1 =
    ((cmcValueSensMatrix α Mhat M π g) *ᵥ (cmcVecTransposeDiff Mhat M).ofLp) p.1 at hpV
  change cmcPolicyAdvantage α Mhat π g r p - cmcPolicyAdvantage α M π g r p =
    ((cmcAdvantageSensMatrix α Mhat M π g r) *ᵥ (cmcVecTransposeDiff Mhat M).ofLp) p
  rw [cmcAdvantageSensMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec,
    stateBroadcastMatrix_mulVec, ← hpQ, ← hpV]
  simp only [cmcPolicyAdvantage_apply]
  ring

/-- Exact total sensitivity identity for $Q_{\widehat{M}, \Pi}$ when the state-action reward
$r(s, l) = \sum_t M_l(s, t) \tilde{r}(s, l, t)$ is estimated via $\widehat{M}$. -/
theorem cmcPolicyQValue_expectedTransitionReward_sub_eq [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    {Mhat M : A → S → S → ℝ}
    (hMhat : ∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l)))
    (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (rTilde : S → A → S → ℝ) :
    WithLp.toLp 2 (cmcPolicyQValue α Mhat π (expectedTransitionReward Mhat rTilde) -
        cmcPolicyQValue α M π (expectedTransitionReward M rTilde)) =
      (cmcQValueProperSensMatrix α Mhat M π rTilde).toEuclideanLin
        (cmcVecTransposeDiff Mhat M) := by
  set rhat := expectedTransitionReward Mhat rTilde
  set r := expectedTransitionReward M rTilde
  set Bhat : Matrix (S × A) (S × A) ℝ :=
    (1 - α • (stackedTransitionMatrix Mhat * policyBlockMatrix π))⁻¹
  have hQ := cmcPolicyQValue_sub_eq_sensMatrix hMhat hM hπ hα0 hα1 r
  ext p₁
  have hp₁ := congrArg (fun v : EuclideanSpace ℝ (S × A) ↦ v p₁) hQ
  change cmcPolicyQValue α Mhat π r p₁ - cmcPolicyQValue α M π r p₁ =
    ((cmcQValueSensMatrix α Mhat M π r) *ᵥ (cmcVecTransposeDiff Mhat M).ofLp) p₁ at hp₁
  change cmcPolicyQValue α Mhat π rhat p₁ - cmcPolicyQValue α M π r p₁ =
    ((cmcQValueProperSensMatrix α Mhat M π rTilde) *ᵥ (cmcVecTransposeDiff Mhat M).ofLp) p₁
  have hSplit : cmcPolicyQValue α Mhat π rhat p₁ - cmcPolicyQValue α M π r p₁ =
      (Bhat *ᵥ (rhat - r)) p₁ + (cmcPolicyQValue α Mhat π r p₁ - cmcPolicyQValue α M π r p₁) := by
    nth_rw 1 [cmcPolicyQValue_apply]
    change (Bhat *ᵥ rhat) p₁ - cmcPolicyQValue α M π r p₁ =
      (Bhat *ᵥ (rhat - r)) p₁ + ((Bhat *ᵥ r) p₁ - cmcPolicyQValue α M π r p₁)
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    ring
  rw [hSplit, hp₁]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cmcQValueSensMatrix_apply,
    cmcQValueProperSensMatrix_apply, WithLp.ofLp_toLp, cmcVecTransposeDiff, Pi.sub_apply,
    expectedTransitionReward_apply, rhat, r, Bhat]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i, f i x) := by
  classical
  refine Finset.induction_on Finset.univ
    (by simp only [Finset.sum_empty]; exact continuous_const) fun i s hi ih ↦ ?_
  have hEq : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x := by
    ext x
    exact Finset.sum_insert hi
  rw [hEq]
  exact (hf i).add ih

private lemma continuousAt_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (x₀ : X) (hf : ∀ i, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i, f i x) x₀ := by
  classical
  refine Finset.induction_on Finset.univ
    (by simp only [Finset.sum_empty]; exact continuousAt_const) fun i s hi ih ↦ ?_
  have hEq : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x := by
    ext x
    exact Finset.sum_insert hi
  rw [hEq]
  exact (hf i).add ih

private lemma continuous_matrix_mul {X : Type*} [TopologicalSpace X]
    {l m n : Type*} [Fintype m]
    {f : X → Matrix l m ℝ} {g : X → Matrix m n ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x * g x) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  refine continuous_sum_univ _ fun k ↦ ?_
  exact (((continuous_apply k).comp (continuous_apply i)).comp hf).mul
    (((continuous_apply j).comp (continuous_apply k)).comp hg)

private lemma continuousAt_inv_one_sub_smul_comp {X : Type*} [TopologicalSpace X]
    {I : Type*} [Fintype I] [DecidableEq I] (f : X → Matrix I I ℝ) (x₀ : X)
    (hf : ContinuousAt f x₀) (hP₀ : IsSubStochasticMatrix (f x₀))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ContinuousAt (fun x ↦ (1 - α • f x)⁻¹) x₀ :=
  ContinuousAt.comp (g := fun P : Matrix I I ℝ ↦ (1 - α • P)⁻¹)
    (continuousAt_inv_one_sub_smul hP₀ hα0 hα1) hf

private lemma continuousAt_matrix_entry {I J K : Type*} [TopologicalSpace K]
    {f : K → Matrix I J ℝ} {x₀ : K} (hf : ContinuousAt f x₀) (i : I) (j : J) :
    ContinuousAt (fun x ↦ f x i j) x₀ :=
  continuousAt_pi.mp (continuousAt_pi.mp hf i) j

private lemma continuousAt_cmcValue_resolvent_pair [Fintype S] [DecidableEq S] [Fintype A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π₀ : S → A → ℝ} (hπ₀ : IsStochasticPolicy π₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ContinuousAt (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      (1 - α • (policyBlockMatrix p.2 * stackedTransitionMatrix p.1))⁻¹) (M, π₀) ∧
    ContinuousAt (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      (1 - α • (policyBlockMatrix p.2 * stackedTransitionMatrix M))⁻¹) (M, π₀) := by
  have hSub : IsSubStochasticMatrix (policyBlockMatrix π₀ * stackedTransitionMatrix M) :=
    (isSubStochasticMatrix_policyBlockMatrix hπ₀).mul
      (isSubStochasticMatrix_stackedTransitionMatrix hM)
  have hPi : Continuous (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦ policyBlockMatrix p.2) :=
    continuous_policyBlockMatrix.comp continuous_snd
  have hMhat : Continuous (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      stackedTransitionMatrix p.1) :=
    continuous_stackedTransitionMatrix.comp continuous_fst
  exact ⟨continuousAt_inv_one_sub_smul_comp _ (M, π₀)
      (continuous_matrix_mul hPi hMhat).continuousAt hSub hα0 hα1,
    continuousAt_inv_one_sub_smul_comp _ (M, π₀)
      (continuous_matrix_mul hPi continuous_const).continuousAt hSub hα0 hα1⟩

private lemma continuousAt_cmcQValue_resolvent_pair [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π₀ : S → A → ℝ} (hπ₀ : IsStochasticPolicy π₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ContinuousAt (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      (1 - α • (stackedTransitionMatrix p.1 * policyBlockMatrix p.2))⁻¹) (M, π₀) ∧
    ContinuousAt (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      (1 - α • (stackedTransitionMatrix M * policyBlockMatrix p.2))⁻¹) (M, π₀) := by
  have hSub : IsSubStochasticMatrix (stackedTransitionMatrix M * policyBlockMatrix π₀) :=
    (isSubStochasticMatrix_stackedTransitionMatrix hM).mul
      (isSubStochasticMatrix_policyBlockMatrix hπ₀)
  have hPi : Continuous (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦ policyBlockMatrix p.2) :=
    continuous_policyBlockMatrix.comp continuous_snd
  have hMhat : Continuous (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      stackedTransitionMatrix p.1) :=
    continuous_stackedTransitionMatrix.comp continuous_fst
  exact ⟨continuousAt_inv_one_sub_smul_comp _ (M, π₀)
      (continuous_matrix_mul hMhat hPi).continuousAt hSub hα0 hα1,
    continuousAt_inv_one_sub_smul_comp _ (M, π₀)
      (continuous_matrix_mul continuous_const hPi).continuousAt hSub hα0 hα1⟩

/-- Joint continuity of `ProbabilityTheory.cmcValueSensMatrix` in $(\widehat{M}, \pi)$ at
$(M, \pi_0)$. -/
theorem continuousAt_cmcValueSensMatrix [Fintype S] [DecidableEq S] [Fintype A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π₀ : S → A → ℝ} (hπ₀ : IsStochasticPolicy π₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ) :
    ContinuousAt (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      cmcValueSensMatrix α p.1 M p.2 g) (M, π₀) := by
  obtain ⟨hRes1, hRes2⟩ := continuousAt_cmcValue_resolvent_pair hM hπ₀ hα0 hα1
  have hPi : Continuous (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦ policyBlockMatrix p.2) :=
    continuous_policyBlockMatrix.comp continuous_snd
  refine continuousAt_pi.mpr fun s ↦ continuousAt_pi.mpr fun q ↦ ?_
  simp only [cmcValueSensMatrix_apply, Matrix.mul_apply, cmcPolicyValue_apply, Matrix.mulVec,
    dotProduct]
  refine (continuousAt_const.mul (continuousAt_sum_univ _ (M, π₀) fun p ↦ ?_)).mul
    (continuousAt_sum_univ _ (M, π₀) fun t ↦ ?_)
  · exact (continuousAt_matrix_entry hRes1 s p).mul
      (continuousAt_matrix_entry hPi.continuousAt p q.1)
  · exact (continuousAt_matrix_entry hRes2 q.2 t).mul continuousAt_const

/-- Joint continuity of `ProbabilityTheory.cmcQValueSensMatrix` in $(\widehat{M}, \pi)$ at
$(M, \pi_0)$. -/
theorem continuousAt_cmcQValueSensMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π₀ : S → A → ℝ} (hπ₀ : IsStochasticPolicy π₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (r : S × A → ℝ) :
    ContinuousAt (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      cmcQValueSensMatrix α p.1 M p.2 r) (M, π₀) := by
  obtain ⟨hRes1, hRes2⟩ := continuousAt_cmcQValue_resolvent_pair hM hπ₀ hα0 hα1
  have hPi : Continuous (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦ policyBlockMatrix p.2) :=
    continuous_policyBlockMatrix.comp continuous_snd
  refine continuousAt_pi.mpr fun p₁ ↦ continuousAt_pi.mpr fun q ↦ ?_
  simp only [cmcQValueSensMatrix_apply, Matrix.mulVec, dotProduct, cmcPolicyQValue_apply]
  refine (continuousAt_const.mul (continuousAt_matrix_entry hRes1 p₁ q.1)).mul
    (continuousAt_sum_univ _ (M, π₀) fun p₂ ↦ ?_)
  refine (continuousAt_matrix_entry hPi.continuousAt q.2 p₂).mul
    (continuousAt_sum_univ _ (M, π₀) fun p₃ ↦ ?_)
  exact (continuousAt_matrix_entry hRes2 p₂ p₃).mul continuousAt_const

/-- Joint continuity of `ProbabilityTheory.cmcAdvantageSensMatrix` in $(\widehat{M}, \pi)$ at
$(M, \pi_0)$. -/
theorem continuousAt_cmcAdvantageSensMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π₀ : S → A → ℝ} (hπ₀ : IsStochasticPolicy π₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ) (r : S × A → ℝ) :
    ContinuousAt (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      cmcAdvantageSensMatrix α p.1 M p.2 g r) (M, π₀) := by
  have hQ := continuousAt_cmcQValueSensMatrix hM hπ₀ hα0 hα1 r
  have hV := continuousAt_cmcValueSensMatrix hM hπ₀ hα0 hα1 g
  refine continuousAt_pi.mpr fun p₁ ↦ continuousAt_pi.mpr fun q ↦ ?_
  simp only [cmcAdvantageSensMatrix_apply]
  exact (continuousAt_matrix_entry hQ p₁ q).sub (continuousAt_matrix_entry hV p₁.1 q)

/-- Joint continuity of `ProbabilityTheory.cmcQValueProperSensMatrix` in $(\widehat{M}, \pi)$
at $(M, \pi_0)$. -/
theorem continuousAt_cmcQValueProperSensMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π₀ : S → A → ℝ} (hπ₀ : IsStochasticPolicy π₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (rTilde : S → A → S → ℝ) :
    ContinuousAt (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦
      cmcQValueProperSensMatrix α p.1 M p.2 rTilde) (M, π₀) := by
  obtain ⟨hRes1, hRes2⟩ := continuousAt_cmcQValue_resolvent_pair hM hπ₀ hα0 hα1
  have hPi : Continuous (fun p : (A → S → S → ℝ) × (S → A → ℝ) ↦ policyBlockMatrix p.2) :=
    continuous_policyBlockMatrix.comp continuous_snd
  refine continuousAt_pi.mpr fun p₁ ↦ continuousAt_pi.mpr fun q ↦ ?_
  simp only [cmcQValueProperSensMatrix_apply, Matrix.mulVec, dotProduct, cmcPolicyQValue_apply]
  refine (continuousAt_matrix_entry hRes1 p₁ q.1).mul (continuousAt_const.add ?_)
  refine continuousAt_const.mul (continuousAt_sum_univ _ (M, π₀) fun p₂ ↦ ?_)
  refine (continuousAt_matrix_entry hPi.continuousAt q.2 p₂).mul
    (continuousAt_sum_univ _ (M, π₀) fun p₃ ↦ ?_)
  exact (continuousAt_matrix_entry hRes2 p₂ p₃).mul continuousAt_const

/-- Asymptotic covariance matrix $\Sigma_V = J_V \bar{\Lambda} J_V^{\mathsf{T}}$ of the policy
value estimator. -/
noncomputable def cmcValueAsympCov [Fintype S] [DecidableEq S] [Fintype A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ)
    (LambdaBar : Matrix ((S × A) × S) ((S × A) × S) ℝ) : Matrix S S ℝ :=
  cmcValueSensMatrix α M M π g * LambdaBar * (cmcValueSensMatrix α M M π g)ᵀ

/-- Definitional unfolding for `ProbabilityTheory.cmcValueAsympCov`. -/
lemma cmcValueAsympCov_def [Fintype S] [DecidableEq S] [Fintype A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ)
    (LambdaBar : Matrix ((S × A) × S) ((S × A) × S) ℝ) :
    cmcValueAsympCov α M π g LambdaBar =
      cmcValueSensMatrix α M M π g * LambdaBar * (cmcValueSensMatrix α M M π g)ᵀ :=
  rfl

/-- Asymptotic covariance matrix $\Sigma_Q = J_Q \bar{\Lambda} J_Q^{\mathsf{T}}$ of the policy
$Q$-value estimator. -/
noncomputable def cmcQValueAsympCov [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ)
    (LambdaBar : Matrix ((S × A) × S) ((S × A) × S) ℝ) : Matrix (S × A) (S × A) ℝ :=
  cmcQValueSensMatrix α M M π r * LambdaBar * (cmcQValueSensMatrix α M M π r)ᵀ

/-- Definitional unfolding for `ProbabilityTheory.cmcQValueAsympCov`. -/
lemma cmcQValueAsympCov_def [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ)
    (LambdaBar : Matrix ((S × A) × S) ((S × A) × S) ℝ) :
    cmcQValueAsympCov α M π r LambdaBar =
      cmcQValueSensMatrix α M M π r * LambdaBar * (cmcQValueSensMatrix α M M π r)ᵀ :=
  rfl

/-- Asymptotic covariance matrix $\Sigma_A = J_A \bar{\Lambda} J_A^{\mathsf{T}}$ of the policy
advantage estimator. -/
noncomputable def cmcAdvantageAsympCov [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (r : S × A → ℝ)
    (LambdaBar : Matrix ((S × A) × S) ((S × A) × S) ℝ) : Matrix (S × A) (S × A) ℝ :=
  cmcAdvantageSensMatrix α M M π g r * LambdaBar * (cmcAdvantageSensMatrix α M M π g r)ᵀ

/-- Definitional unfolding for `ProbabilityTheory.cmcAdvantageAsympCov`. -/
lemma cmcAdvantageAsympCov_def [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (g : S → ℝ) (r : S × A → ℝ)
    (LambdaBar : Matrix ((S × A) × S) ((S × A) × S) ℝ) :
    cmcAdvantageAsympCov α M π g r LambdaBar =
      cmcAdvantageSensMatrix α M M π g r * LambdaBar * (cmcAdvantageSensMatrix α M M π g r)ᵀ :=
  rfl

/-- Proper asymptotic covariance matrix of the policy $Q$-value estimator when transition rewards
$\tilde{r}(s, l, t)$ are aggregated via the estimated transition kernel $\widehat{M}$. -/
noncomputable def cmcQValueProperCov [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (rTilde : S → A → S → ℝ)
    (LambdaBar : Matrix ((S × A) × S) ((S × A) × S) ℝ) : Matrix (S × A) (S × A) ℝ :=
  cmcQValueProperSensMatrix α M M π rTilde * LambdaBar *
    (cmcQValueProperSensMatrix α M M π rTilde)ᵀ

/-- Definitional unfolding for `ProbabilityTheory.cmcQValueProperCov`. -/
lemma cmcQValueProperCov_def [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (α : ℝ) (M : A → S → S → ℝ) (π : S → A → ℝ) (rTilde : S → A → S → ℝ)
    (LambdaBar : Matrix ((S × A) × S) ((S × A) × S) ℝ) :
    cmcQValueProperCov α M π rTilde LambdaBar =
      cmcQValueProperSensMatrix α M M π rTilde * LambdaBar *
        (cmcQValueProperSensMatrix α M M π rTilde)ᵀ :=
  rfl

end KroneckerSensitivityAndCovariance

/-! ### 4. Uniform Value Error Bound, Compact Policy Separation, and Non-Vacuity Witness -/

section UniformBoundAndPolicySeparation

variable {S A : Type*}

/-- Uniform policy-value perturbation bound (simulation lemma): if $\widehat{M}$ and $M$ are
row-substochastic with $\lvert \widehat{M}_l(s, t) - M_l(s, t) \rvert \le \varepsilon$ and
$\lvert g(s) \rvert \le G$, then for every stationary stochastic policy $\pi$ and every state $s$,
$$
  \lvert V_{\widehat{M}, \Pi}(s) - V_{M, \Pi}(s) \rvert \le
  \frac{\alpha \, \lvert S \rvert \, \varepsilon \, G}{(1 - \alpha)^2}.
$$ -/
theorem abs_cmcPolicyValue_sub_le_uniform [Fintype S] [DecidableEq S] [Fintype A]
    {Mhat M : A → S → S → ℝ}
    (hMhat : ∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l)))
    (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ)
    {ε G : ℝ} (hMdiff : ∀ l s t, |Mhat l s t - M l s t| ≤ ε) (hg : ∀ s, |g s| ≤ G) (s : S) :
    |cmcPolicyValue α Mhat π g s - cmcPolicyValue α M π g s| ≤
      α * (Fintype.card S : ℝ) * ε * G / (1 - α) ^ 2 := by
  have hNonemptyA : Nonempty A := by
    by_contra hA
    rw [not_nonempty_iff] at hA
    have hsum := hπ.row_sum s
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨a₀⟩ := hNonemptyA
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hMdiff a₀ s s)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hg s)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set PiM := policyBlockMatrix π
  set MhatS := stackedTransitionMatrix Mhat
  set MS := stackedTransitionMatrix M
  set Phat : Matrix S S ℝ := PiM * MhatS
  set P : Matrix S S ℝ := PiM * MS
  have hPhat : IsSubStochasticMatrix Phat :=
    (isSubStochasticMatrix_policyBlockMatrix hπ).mul
      (isSubStochasticMatrix_stackedTransitionMatrix hMhat)
  have hP : IsSubStochasticMatrix P :=
    (isSubStochasticMatrix_policyBlockMatrix hπ).mul
      (isSubStochasticMatrix_stackedTransitionMatrix hM)
  have hDetHat : IsUnit (1 - α • Phat).det :=
    isUnit_det_of_isUnit (isUnit_one_sub_smul_of_isSubStochastic hPhat hα0 hα1)
  have hDet : IsUnit (1 - α • P).det :=
    isUnit_det_of_isUnit (isUnit_one_sub_smul_of_isSubStochastic hP hα0 hα1)
  set vhat := cmcPolicyValue α Mhat π g
  set v := cmcPolicyValue α M π g
  have hv_le : ∀ t : S, |v t| ≤ G / (1 - α) := fun t ↦ by
    refine (abs_inv_one_sub_smul_mulVec_le_sup' hP hα0 hα1 g t).trans ?_
    exact div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun u _ ↦ hg u) h1α.le
  set w : S → ℝ := α • (PiM *ᵥ ((MhatS - MS) *ᵥ v))
  have hv_diff : vhat - v = (1 - α • Phat)⁻¹ *ᵥ w := by
    have hmulHat : (1 - α • Phat) *ᵥ vhat = g := by
      change (1 - α • Phat) *ᵥ cmcPolicyValue α Mhat π g = g
      rw [cmcPolicyValue_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDetHat,
        Matrix.one_mulVec]
    have hmul : (1 - α • P) *ᵥ v = g := by
      change (1 - α • P) *ᵥ cmcPolicyValue α M π g = g
      rw [cmcPolicyValue_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet,
        Matrix.one_mulVec]
    have hEq : (1 - α • Phat) *ᵥ (vhat - v) = w := by
      rw [Matrix.mulVec_sub, hmulHat, ← hmul]
      ext s'
      simp only [Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, w, P, Phat, ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [← hEq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDetHat, Matrix.one_mulVec]
  have hw_le : ∀ s' : S, |w s'| ≤ α * (Fintype.card S : ℝ) * ε * G / (1 - α) := fun s' ↦ by
    have hw_eq : w s' = α * ∑ l : A, π s' l * ∑ t : S, (Mhat l s' t - M l s' t) * v t := by
      simp only [w, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        PiM, policyBlockMatrix_apply, Matrix.sub_apply, MhatS, MS, stackedTransitionMatrix_apply]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hw_eq, abs_mul, abs_of_nonneg hα0]
    calc
      α * |∑ l : A, π s' l * ∑ t : S, (Mhat l s' t - M l s' t) * v t|
        ≤ α * ∑ l : A, |π s' l * ∑ t : S, (Mhat l s' t - M l s' t) * v t| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hα0
      _ = α * ∑ l : A, π s' l * |∑ t : S, (Mhat l s' t - M l s' t) * v t| := by
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hπ.nonneg s' l)]
      _ ≤ α * ∑ l : A, π s' l * ((Fintype.card S : ℝ) * ε * (G / (1 - α))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) hα0
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (hπ.nonneg s' l)
          calc
            ∑ t : S, |(Mhat l s' t - M l s' t) * v t|
              = ∑ t : S, |Mhat l s' t - M l s' t| * |v t| :=
                Finset.sum_congr rfl fun t _ ↦ abs_mul _ _
            _ ≤ ∑ _t : S, ε * (G / (1 - α)) :=
                Finset.sum_le_sum fun t _ ↦
                  mul_le_mul (hMdiff l s' t) (hv_le t) (abs_nonneg _) hε0
            _ = (Fintype.card S : ℝ) * ε * (G / (1 - α)) := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ = α * ((∑ l : A, π s' l) * ((Fintype.card S : ℝ) * ε * (G / (1 - α)))) := by
          rw [← Finset.sum_mul]
      _ = α * (Fintype.card S : ℝ) * ε * G / (1 - α) := by
          rw [hπ.row_sum s', one_mul]
          ring
  change |(vhat - v) s| ≤ _
  rw [hv_diff]
  refine (abs_inv_one_sub_smul_mulVec_le_sup' hPhat hα0 hα1 w s).trans ?_
  rw [sq, ← div_div]
  refine div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun s' _ ↦ ?_) h1α.le
  exact (hw_le s').trans_eq (by ring)

private lemma continuousOn_cmcPolicyValue [Fintype S] [DecidableEq S] [Fintype A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ)
    {Pi0 : Set (S → A → ℝ)} (hPi : ∀ π ∈ Pi0, IsStochasticPolicy π) (s : S) :
    ContinuousOn (fun π : S → A → ℝ ↦ cmcPolicyValue α M π g s) Pi0 := by
  intro π₀ hπ₀
  have hSub : IsSubStochasticMatrix (policyBlockMatrix π₀ * stackedTransitionMatrix M) :=
    (isSubStochasticMatrix_policyBlockMatrix (hPi π₀ hπ₀)).mul
      (isSubStochasticMatrix_stackedTransitionMatrix hM)
  have hRes := continuousAt_inv_one_sub_smul_comp
    (fun π : S → A → ℝ ↦ policyBlockMatrix π * stackedTransitionMatrix M) π₀
    (continuous_matrix_mul continuous_policyBlockMatrix continuous_const).continuousAt
    hSub hα0 hα1
  refine ContinuousAt.continuousWithinAt ?_
  simp only [cmcPolicyValue_apply, Matrix.mulVec, dotProduct]
  refine continuousAt_sum_univ _ π₀ fun t ↦ ?_
  exact (continuousAt_matrix_entry hRes s t).mul continuousAt_const

private lemma continuousOn_sup'_finset {X ι : Type*} [TopologicalSpace X]
    (u : Finset ι) (hu : u.Nonempty) (s : Set X)
    (f : ι → X → ℝ) (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ u.sup' hu fun i ↦ f i x) s := by
  classical
  induction hu using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i
  | cons i t hi ht ih =>
    have hEq : (fun x ↦ (Finset.cons i t hi).sup' (Finset.cons_nonempty hi) fun j ↦ f j x) =
        fun x ↦ (f i x) ⊔ (t.sup' ht fun j ↦ f j x) := by
      ext x
      exact Finset.sup'_cons ht (fun j ↦ f j x)
    rw [hEq]
    exact (hf i).sup ih

private noncomputable def gapDelta (S : Type*) [Fintype S] (α c : ℝ) (g : S → ℝ) (s₀ : S) : ℝ :=
  c * (1 - α) ^ 2 / (3 * ((Fintype.card S : ℝ) + 1) *
    (Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ fun s ↦ |g s| + 1))

private lemma gapDelta_pos {S : Type*} [Fintype S] {α c : ℝ} (hα1 : α < 1) (hc : 0 < c)
    (g : S → ℝ) (s₀ : S) : 0 < gapDelta S α c g s₀ := by
  have hG : 0 < Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ fun s ↦ |g s| + 1 :=
    (by positivity : (0 : ℝ) < |g s₀| + 1).trans_le
      (Finset.le_sup' (fun s ↦ |g s| + 1) (Finset.mem_univ s₀))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  unfold gapDelta
  positivity

private lemma abs_cmcPolicyValue_sub_le_third_of_gap [Fintype S] [DecidableEq S] [Fintype A]
    {Mhat M : A → S → S → ℝ}
    (hMhat : ∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l)))
    (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ) (s₀ : S)
    {c : ℝ} (hc : 0 < c)
    (hMdiff : ∀ l s t, |Mhat l s t - M l s t| < gapDelta S α c g s₀) (s : S) :
    |cmcPolicyValue α Mhat π g s - cmcPolicyValue α M π g s| ≤ c / 3 := by
  have hUniv : (Finset.univ : Finset S).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
  set G : ℝ := Finset.univ.sup' hUniv fun s' ↦ |g s'| + 1
  have hG_ne : (Finset.univ.sup' hUniv fun s' ↦ |g s'| + 1) ≠ 0 :=
    ((by positivity : (0 : ℝ) < |g s₀| + 1).trans_le
      (Finset.le_sup' (fun s' ↦ |g s'| + 1) (Finset.mem_univ s₀))).ne'
  have hg_le : ∀ s' : S, |g s'| ≤ G := fun s' ↦
    (lt_add_one |g s'|).le.trans (Finset.le_sup' (fun t ↦ |g t| + 1) (Finset.mem_univ s'))
  have hG0 : 0 ≤ G := (abs_nonneg (g s₀)).trans (hg_le s₀)
  set N : ℝ := (Fintype.card S : ℝ) + 1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set δ : ℝ := gapDelta S α c g s₀
  refine (abs_cmcPolicyValue_sub_le_uniform hMhat hM hπ hα0 hα1 g
    (fun l s' t ↦ (hMdiff l s' t).le) hg_le s).trans ?_
  have hnum : α * (Fintype.card S : ℝ) * δ * G ≤ 1 * N * δ * G := by
    have hδ0 : 0 ≤ δ := (gapDelta_pos hα1 hc g s₀).le
    have hN_le : (Fintype.card S : ℝ) ≤ N := (lt_add_one _).le
    calc
      α * (Fintype.card S : ℝ) * δ * G
        ≤ 1 * (Fintype.card S : ℝ) * δ * G := by gcongr
      _ ≤ 1 * N * δ * G := by gcongr
  refine (div_le_div_of_nonneg_right hnum (sq_nonneg (1 - α))).trans_eq ?_
  simp only [δ, gapDelta, G, N]
  field_simp [hG_ne]

/-- Compact policy separation: if $\Pi_0$ is a compact set of stationary stochastic policies and
every $\pi \in \Pi_0$ is strictly dominated by $\pi_1$ at some state under $M$, then there exists
$\delta > 0$ such that for all substochastic $\widehat{M}$ within $\delta$ of $M$, every
$\pi \in \Pi_0$ remains strictly dominated by $\pi_1$ at some state. -/
theorem exists_delta_of_policy_gap [Fintype S] [DecidableEq S] [Fintype A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ)
    {Pi0 : Set (S → A → ℝ)} (hComp : IsCompact Pi0)
    (hPi : ∀ π ∈ Pi0, IsStochasticPolicy π)
    {π₁ : S → A → ℝ} (hπ₁ : IsStochasticPolicy π₁)
    (hGap : ∀ π ∈ Pi0, ∃ s : S, cmcPolicyValue α M π g s < cmcPolicyValue α M π₁ g s) :
    ∃ δ > 0, ∀ Mhat : A → S → S → ℝ,
      (∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l))) →
      (∀ l s t, |Mhat l s t - M l s t| < δ) →
      ∀ π ∈ Pi0, ∃ s : S, cmcPolicyValue α Mhat π g s < cmcPolicyValue α Mhat π₁ g s := by
  by_cases hNe : Pi0.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hNe
    obtain ⟨s₀, _⟩ := hGap π₀ hπ₀
    have hUniv : (Finset.univ : Finset S).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
    let gap : (S → A → ℝ) → ℝ := fun π ↦
      Finset.univ.sup' hUniv fun s ↦ cmcPolicyValue α M π₁ g s - cmcPolicyValue α M π g s
    have hContGap : ContinuousOn gap Pi0 := continuousOn_sup'_finset Finset.univ hUniv Pi0 _
      fun s ↦ continuousOn_const.sub (continuousOn_cmcPolicyValue hM hα0 hα1 g hPi s)
    obtain ⟨π_min, hπ_min, hMin⟩ := hComp.exists_isMinOn ⟨π₀, hπ₀⟩ hContGap
    obtain ⟨s_min, hs_min⟩ := hGap π_min hπ_min
    set c : ℝ := gap π_min
    have hc : 0 < c := (sub_pos.mpr hs_min).trans_le
      (Finset.le_sup' (fun s ↦ cmcPolicyValue α M π₁ g s - cmcPolicyValue α M π_min g s)
        (Finset.mem_univ s_min))
    refine ⟨gapDelta S α c g s₀, gapDelta_pos hα1 hc g s₀, fun Mhat hMhat hMdiff π hπ_mem ↦ ?_⟩
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' hUniv
      (fun s ↦ cmcPolicyValue α M π₁ g s - cmcPolicyValue α M π g s)
    have hs_diff : c ≤ cmcPolicyValue α M π₁ g s - cmcPolicyValue α M π g s :=
      (hMin hπ_mem).trans_eq hs
    have hB1 := (abs_le.mp
      (abs_cmcPolicyValue_sub_le_third_of_gap hMhat hM hπ₁ hα0 hα1 g s₀ hc hMdiff s)).1
    have hB0 := (abs_le.mp
      (abs_cmcPolicyValue_sub_le_third_of_gap hMhat hM (hPi π hπ_mem) hα0 hα1 g s₀ hc hMdiff s)).2
    exact ⟨s, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hNe
    subst hNe
    exact ⟨1, zero_lt_one, fun _ _ _ _ hmem ↦ False.elim hmem⟩

/-- Quantitative compact policy separation at a state $s_0$: if $\Pi_0$ is a compact set of
stationary stochastic policies with $V_{M, \Pi}(s_0) < V_{M, \Pi_1}(s_0)$ for all
$\pi \in \Pi_0$, then there exist $\delta > 0$ and $\eta > 0$ such that
$V_{\widehat{M}, \Pi}(s_0) + \eta \le V_{\widehat{M}, \Pi_1}(s_0)$ for all substochastic
$\widehat{M}$ within $\delta$ of $M$ and all $\pi \in \Pi_0$. -/
theorem exists_delta_of_policy_gap_sup [Fintype S] [DecidableEq S] [Fintype A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ) (s₀ : S)
    {Pi0 : Set (S → A → ℝ)} (hComp : IsCompact Pi0)
    (hPi : ∀ π ∈ Pi0, IsStochasticPolicy π)
    {π₁ : S → A → ℝ} (hπ₁ : IsStochasticPolicy π₁)
    (hGap : ∀ π ∈ Pi0, cmcPolicyValue α M π g s₀ < cmcPolicyValue α M π₁ g s₀) :
    ∃ δ > 0, ∃ η > 0, ∀ Mhat : A → S → S → ℝ,
      (∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l))) →
      (∀ l s t, |Mhat l s t - M l s t| < δ) →
      ∀ π ∈ Pi0, cmcPolicyValue α Mhat π g s₀ + η ≤ cmcPolicyValue α Mhat π₁ g s₀ := by
  by_cases hNe : Pi0.Nonempty
  · let gap : (S → A → ℝ) → ℝ := fun π ↦
      cmcPolicyValue α M π₁ g s₀ - cmcPolicyValue α M π g s₀
    have hContGap : ContinuousOn gap Pi0 :=
      continuousOn_const.sub (continuousOn_cmcPolicyValue hM hα0 hα1 g hPi s₀)
    obtain ⟨π_min, hπ_min, hMin⟩ := hComp.exists_isMinOn hNe hContGap
    set c : ℝ := gap π_min
    have hc : 0 < c := sub_pos.mpr (hGap π_min hπ_min)
    refine ⟨gapDelta S α c g s₀, gapDelta_pos hα1 hc g s₀, c / 3, by positivity,
      fun Mhat hMhat hMdiff π hπ_mem ↦ ?_⟩
    have hc_le : c ≤ cmcPolicyValue α M π₁ g s₀ - cmcPolicyValue α M π g s₀ := hMin hπ_mem
    have hB1 := (abs_le.mp
      (abs_cmcPolicyValue_sub_le_third_of_gap hMhat hM hπ₁ hα0 hα1 g s₀ hc hMdiff s₀)).1
    have hB0 := (abs_le.mp
      (abs_cmcPolicyValue_sub_le_third_of_gap hMhat hM (hPi π hπ_mem) hα0 hα1 g s₀ hc hMdiff s₀)).2
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hNe
    subst hNe
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ hmem ↦ False.elim hmem⟩

/-- Strict policy value separation under transition perturbation: if
$V_{M, \Pi_0}(s_0) < V_{M, \Pi_1}(s_0)$, then there exists $\delta > 0$ such that
$V_{\widehat{M}, \Pi_0}(s_0) < V_{\widehat{M}, \Pi_1}(s_0)$ for all substochastic $\widehat{M}$
within $\delta$ of $M$. -/
theorem exists_delta_of_strict_value_gap [Fintype S] [DecidableEq S] [Fintype A]
    {M : A → S → S → ℝ} (hM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ) (s₀ : S)
    {π₀ π₁ : S → A → ℝ} (hπ₀ : IsStochasticPolicy π₀) (hπ₁ : IsStochasticPolicy π₁)
    (hGap : cmcPolicyValue α M π₀ g s₀ < cmcPolicyValue α M π₁ g s₀) :
    ∃ δ > 0, ∀ Mhat : A → S → S → ℝ,
      (∀ l, IsSubStochasticMatrix (Matrix.of (Mhat l))) →
      (∀ l s t, |Mhat l s t - M l s t| < δ) →
      cmcPolicyValue α Mhat π₀ g s₀ < cmcPolicyValue α Mhat π₁ g s₀ := by
  obtain ⟨δ, hδ, η, hη, hSep⟩ := exists_delta_of_policy_gap_sup hM hα0 hα1 g s₀
    (isCompact_singleton : IsCompact ({π₀} : Set (S → A → ℝ)))
    (fun π hπ ↦ by rw [Set.mem_singleton_iff] at hπ; subst hπ; exact hπ₀)
    hπ₁ (fun π hπ ↦ by rw [Set.mem_singleton_iff] at hπ; subst hπ; exact hGap)
  refine ⟨δ, hδ, fun Mhat hMhat hMdiff ↦ ?_⟩
  have hle := hSep Mhat hMhat hMdiff π₀ (Set.mem_singleton π₀)
  linarith

/-- Non-vacuity and non-degeneracy witness on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$: constructs
a concrete two-action stochastic controlled Markov chain $M$ with $M_0 \ne M_1$, two distinct
stationary stochastic policies $\pi_0, \pi_1$, discount factor $\alpha = 1/2$, and reward $g$
exhibiting a strict value gap $V_{M, \Pi_0}(0) < V_{M, \Pi_1}(0)$ and a nonzero Kronecker
sensitivity matrix $J_V(M, M, \Pi_0) \ne 0$. -/
theorem exists_nontrivial_bellmanResolvent_witness :
    ∃ (M : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (π₀ π₁ : Fin 2 → Fin 2 → ℝ) (α : ℝ) (g : Fin 2 → ℝ),
      (∀ l, IsStochasticMatrix (Matrix.of (M l))) ∧
      M 0 ≠ M 1 ∧
      IsStochasticPolicy π₀ ∧
      IsStochasticPolicy π₁ ∧
      0 ≤ α ∧ α < 1 ∧
      cmcPolicyValue α M π₀ g 0 < cmcPolicyValue α M π₁ g 0 ∧
      cmcValueSensMatrix α M M π₀ g ≠ 0 := by
  let M : Fin 2 → Fin 2 → Fin 2 → ℝ := fun l ↦
    if l = 0 then ![![3 / 4, 1 / 4], ![1 / 2, 1 / 2]] else ![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]]
  let π₀ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![3 / 4, 1 / 4]
  let π₁ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 4, 3 / 4]
  let α : ℝ := 1 / 2
  let g : Fin 2 → ℝ := ![0, 1]
  have hM : ∀ l, IsStochasticMatrix (Matrix.of (M l)) := fun l ↦ by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num
    · fin_cases l <;> fin_cases i <;> simp [M, Fin.sum_univ_two] <;> norm_num
  have hM01 : M 0 ≠ M 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [M] at h00
    norm_num at h00
  have hPol : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      IsStochasticPolicy (fun (_ : Fin 2) ↦ ![a, b]) := fun a b ha hb hab ↦ by
    refine ⟨fun s l ↦ ?_, fun s ↦ ?_⟩
    · fin_cases s <;> fin_cases l <;> simp [ha, hb]
    · fin_cases s <;> simp [Fin.sum_univ_two, hab]
  have hπ₀ : IsStochasticPolicy π₀ := hPol (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hπ₁ : IsStochasticPolicy π₁ := hPol (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hSubM : ∀ l, IsSubStochasticMatrix (Matrix.of (M l)) :=
    fun l ↦ (hM l).isSubStochasticMatrix
  have hDet : ∀ π, IsStochasticPolicy π →
      IsUnit (1 - α • (policyBlockMatrix π * stackedTransitionMatrix M) :
        Matrix (Fin 2) (Fin 2) ℝ).det := fun π hπ ↦
    isUnit_det_of_isUnit (isUnit_one_sub_smul_of_isSubStochastic
      ((isSubStochasticMatrix_policyBlockMatrix hπ).mul
        (isSubStochasticMatrix_stackedTransitionMatrix hSubM)) (by norm_num) (by norm_num))
  let v₀ : Fin 2 → ℝ := ![2 / 5, 22 / 15]
  let v₁ : Fin 2 → ℝ := ![10 / 17, 26 / 17]
  have hv₀ : cmcPolicyValue α M π₀ g = v₀ := by
    have hmul : (1 - α • (policyBlockMatrix π₀ * stackedTransitionMatrix M)) *ᵥ v₀ = g := by
      ext s
      fin_cases s <;> simp [M, π₀, α, g, v₀, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
    rw [cmcPolicyValue_def, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hDet π₀ hπ₀),
      Matrix.one_mulVec]
  have hv₁ : cmcPolicyValue α M π₁ g = v₁ := by
    have hmul : (1 - α • (policyBlockMatrix π₁ * stackedTransitionMatrix M)) *ᵥ v₁ = g := by
      ext s
      fin_cases s <;> simp [M, π₁, α, g, v₁, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
    rw [cmcPolicyValue_def, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hDet π₁ hπ₁),
      Matrix.one_mulVec]
  have hGap : cmcPolicyValue α M π₀ g 0 < cmcPolicyValue α M π₁ g 0 := by
    rw [hv₀, hv₁]
    norm_num [v₀, v₁]
  have hSens : cmcValueSensMatrix α M M π₀ g ≠ 0 := by
    intro hZero
    set A₀Inv : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 - α • (policyBlockMatrix π₀ * stackedTransitionMatrix M))⁻¹
    have hInvZero : A₀Inv = 0 := by
      ext s j
      have hEntry := congrFun (congrFun hZero s) ((j, 0), 1)
      simp only [cmcValueSensMatrix_apply, Matrix.zero_apply, hv₀] at hEntry
      have hmul : (A₀Inv * policyBlockMatrix π₀) s (j, 0) = A₀Inv s j * (3 / 4) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, policyBlockMatrix_apply]
        fin_cases j <;> simp [π₀]
      change α * (A₀Inv * policyBlockMatrix π₀) s (j, 0) * v₀ 1 = 0 at hEntry
      rw [hmul] at hEntry
      have hv01 : v₀ 1 = 22 / 15 := rfl
      have hαv : α = 1 / 2 := rfl
      rw [hv01, hαv] at hEntry
      ring_nf at hEntry
      change A₀Inv s j = 0
      linarith
    have hOne := Matrix.nonsing_inv_mul
      (1 - α • (policyBlockMatrix π₀ * stackedTransitionMatrix M)) (hDet π₀ hπ₀)
    change A₀Inv * (1 - α • (policyBlockMatrix π₀ * stackedTransitionMatrix M)) = 1 at hOne
    rw [hInvZero, Matrix.zero_mul] at hOne
    have h00 := congrFun (congrFun hOne 0) 0
    simp at h00
  exact ⟨M, π₀, π₁, α, g, hM, hM01, hπ₀, hπ₁, by norm_num, by norm_num, hGap, hSens⟩

end UniformBoundAndPolicySeparation

end ProbabilityTheory
