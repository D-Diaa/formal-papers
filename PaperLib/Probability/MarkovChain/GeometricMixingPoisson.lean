/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing

import PaperLib.Probability.MarkovChain.GeometricMixing
import PaperLib.Probability.MarkovChain.RelaxationTime
import PaperLib.Probability.MarkovChain.Unichain

/-!
# Geometric Mixing and Discrete Poisson Equations for Finite Markov Chains

Banach-space Markov transition operators, Neumann-series solutions and Lipschitz stability for
discrete Poisson equations under uniform geometric total-variation decay
`tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k` (`0 ≤ ρ < 1`), stationary existence/uniqueness and
uniform geometric mixing for finite irreducible (and aperiodic) stochastic matrices and their
directed transition-pair (edge) chains.

## Main declarations

* `PaperLib.Matrix.markovOp`, `PaperLib.Matrix.markovOp_def`, `PaperLib.Matrix.markovOp_apply`,
  `PaperLib.Matrix.markovOp_zero`, `PaperLib.Matrix.markovOp_add`, `PaperLib.Matrix.markovOp_sub`,
  `PaperLib.Matrix.markovOp_smul`, `PaperLib.Matrix.markovOp_const`,
  `PaperLib.Matrix.markovOp_mul`, `PaperLib.Matrix.norm_markovOp_apply_le`,
  `PaperLib.Matrix.norm_markovOp_le`, `PaperLib.Matrix.markovOp_one`,
  `PaperLib.Matrix.markovOp_pow_succ`, `PaperLib.Matrix.markovOp_pow`,
  `PaperLib.Matrix.norm_markovOp_pow_le_of_tvDistVec_le`: Banach-space Markov transition operator
  and exponential decay under geometric total-variation mixing.
* `PaperLib.Matrix.poissonSol`, `PaperLib.Matrix.poissonSol_def`,
  `PaperLib.Matrix.poissonSol_apply`, `PaperLib.Matrix.poissonSol_smul`,
  `PaperLib.Matrix.norm_poissonSol_apply_le`, `PaperLib.Matrix.norm_poissonSol_le`,
  `PaperLib.Matrix.summable_markovOp_pow`, `PaperLib.Matrix.poissonSol_sub_markovOp`,
  `PaperLib.Matrix.poissonSol_add`, `PaperLib.Matrix.poissonSol_sub`,
  `PaperLib.Matrix.norm_poissonSol_sub_apply_le`, `PaperLib.Matrix.norm_poissonSol_sub_le`,
  `PaperLib.Matrix.sum_smul_poissonSol_eq_zero`: Neumann-series solution, uniform sup-norm bound
  `(2 * C / (1 - ρ)) * ‖h‖`, and Lipschitz stability for the Banach-space discrete Poisson
  equation.
* `PaperLib.ProbabilityTheory.existsUnique_stationary_of_isIrreducible`,
  `PaperLib.ProbabilityTheory.existsUnique_pos_stationary_of_isIrreducible`,
  `PaperLib.ProbabilityTheory.exists_geom_mixing_of_isIrreducible_of_isAperiodic`,
  `PaperLib.ProbabilityTheory.EdgeState`, `PaperLib.ProbabilityTheory.nonempty_edgeState`,
  `PaperLib.ProbabilityTheory.edgeMatrix`, `PaperLib.ProbabilityTheory.edgeMatrix_def`,
  `PaperLib.ProbabilityTheory.edgeMatrix_apply`, `PaperLib.ProbabilityTheory.edgeDist`,
  `PaperLib.ProbabilityTheory.edgeDist_def`, `PaperLib.ProbabilityTheory.edgeDist_apply`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_edgeMatrix`,
  `PaperLib.ProbabilityTheory.isProbDist_edgeDist`,
  `PaperLib.ProbabilityTheory.isStationaryMeasure_edgeMatrix`,
  `PaperLib.ProbabilityTheory.tvDistVec_edgeMatrix_pow_succ_eq`,
  `PaperLib.ProbabilityTheory.tvDistVec_edgeMatrix_pow_le_of_tvDistVec_le`,
  `PaperLib.ProbabilityTheory.exists_geom_mixing_edgeMatrix`: stationary existence/uniqueness and
  geometric total-variation mixing for irreducible aperiodic stochastic matrices and transition-pair
  chains.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017,
  doi:10.1090/mbk/107.
* S. Meyn, R. L. Tweedie, and P. W. Glynn, *Markov Chains and Stochastic Stability*, 2nd ed.,
  Cambridge University Press, 2009, doi:10.1017/cbo9780511626630.
* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 1981,
  doi:10.1007/0-387-32792-4.
* P. W. Glynn and D. Ormoneit, *Hoeffding's inequality for uniformly ergodic Markov chains*,
  Statist. Probab. Lett. 56 (2002), 143–146, doi:10.1016/s0167-7152(01)00158-4.
* C. D. Meyer, *The role of the group generalized inverse in the theory of finite Markov chains*,
  SIAM Rev. 17 (1975), 443–464, doi:10.1137/1017044.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal Topology

/-! ### 1. Finite-state Markov transition operator and discrete Poisson equation -/

namespace PaperLib.Matrix

section MarkovOperator

variable {Z : Type*} [Fintype Z] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Markov transition operator `(P.markovOp u) z = ∑ z', P z z' • u z'` on `Z → E`. -/
@[expose] def markovOp (P : Matrix Z Z ℝ) (u : Z → E) (z : Z) : E :=
  ∑ z' : Z, P z z' • u z'

/-- Definitional unfolding for `PaperLib.Matrix.markovOp`. -/
theorem markovOp_def (P : Matrix Z Z ℝ) (u : Z → E) :
    markovOp P u = fun z ↦ ∑ z' : Z, P z z' • u z' := rfl

/-- Pointwise evaluation of `PaperLib.Matrix.markovOp`. -/
@[simp, grind =]
theorem markovOp_apply (P : Matrix Z Z ℝ) (u : Z → E) (z : Z) :
    markovOp P u z = ∑ z' : Z, P z z' • u z' := rfl

/-- `markovOp P` maps the zero function to zero. -/
@[simp]
theorem markovOp_zero (P : Matrix Z Z ℝ) : markovOp P (0 : Z → E) = 0 := by
  ext z
  simp [markovOp_apply]

/-- Additivity of `PaperLib.Matrix.markovOp` in the function argument. -/
theorem markovOp_add (P : Matrix Z Z ℝ) (u v : Z → E) :
    markovOp P (u + v) = markovOp P u + markovOp P v := by
  ext z
  simp only [markovOp_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Subtraction compatibility of `PaperLib.Matrix.markovOp` in the function argument. -/
theorem markovOp_sub (P : Matrix Z Z ℝ) (u v : Z → E) :
    markovOp P (u - v) = markovOp P u - markovOp P v := by
  ext z
  simp only [markovOp_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `PaperLib.Matrix.markovOp`. -/
theorem markovOp_smul (P : Matrix Z Z ℝ) (c : ℝ) (u : Z → E) :
    markovOp P (c • u) = c • markovOp P u := by
  ext z
  simp only [markovOp_apply, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]

/-- A row-stochastic matrix fixes constant functions under `PaperLib.Matrix.markovOp`. -/
theorem markovOp_const {P : Matrix Z Z ℝ} (hP : IsStochasticMatrix P) (x : E) :
    markovOp P (fun _ ↦ x) = fun _ ↦ x := by
  ext z
  rw [markovOp_apply, ← Finset.sum_smul, hP.row_sum z, one_smul]

/-- Composition law `markovOp (P * Q) u = markovOp P (markovOp Q u)`. -/
theorem markovOp_mul (P Q : Matrix Z Z ℝ) (u : Z → E) :
    markovOp (P * Q) u = markovOp P (markovOp Q u) := by
  ext z
  simp only [markovOp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z' _ ↦ Finset.sum_congr rfl fun z'' _ ↦ mul_smul _ _ _

/-- Pointwise `Pi` sup-norm contraction `‖markovOp P u z‖ ≤ ‖u‖` for stochastic `P`. -/
theorem norm_markovOp_apply_le {P : Matrix Z Z ℝ} (hP : IsStochasticMatrix P) (u : Z → E)
    (z : Z) : ‖markovOp P u z‖ ≤ ‖u‖ := by
  calc ‖markovOp P u z‖
      = ‖∑ z' : Z, P z z' • u z'‖ := by rw [markovOp_apply]
    _ ≤ ∑ z' : Z, ‖P z z' • u z'‖ := norm_sum_le _ _
    _ = ∑ z' : Z, P z z' * ‖u z'‖ := Finset.sum_congr rfl fun z' _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hP.nonneg z z')]
    _ ≤ ∑ z' : Z, P z z' * ‖u‖ := Finset.sum_le_sum fun z' _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm u z') (hP.nonneg z z')
    _ = ‖u‖ := by rw [← Finset.sum_mul, hP.row_sum z, one_mul]

/-- Global `Pi` sup-norm contraction `‖markovOp P u‖ ≤ ‖u‖` for stochastic `P`. -/
theorem norm_markovOp_le {P : Matrix Z Z ℝ} (hP : IsStochasticMatrix P) (u : Z → E) :
    ‖markovOp P u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun z ↦ norm_markovOp_apply_le hP u z

section Powers

variable [DecidableEq Z]

/-- Identity matrix acts as the identity operator under `PaperLib.Matrix.markovOp`. -/
@[simp]
theorem markovOp_one (u : Z → E) : markovOp (1 : Matrix Z Z ℝ) u = u := by
  ext z
  simp [markovOp_apply, Matrix.one_apply]

/-- One-step power recursion `markovOp (P ^ (k + 1)) u = markovOp P (markovOp (P ^ k) u)`. -/
theorem markovOp_pow_succ (P : Matrix Z Z ℝ) (k : ℕ) (u : Z → E) :
    markovOp (P ^ (k + 1)) u = markovOp P (markovOp (P ^ k) u) := by
  rw [pow_succ', markovOp_mul]

/-- Matrix power iterates coincide with operator iterates `(markovOp P)^[k] u`. -/
theorem markovOp_pow (P : Matrix Z Z ℝ) (k : ℕ) (u : Z → E) :
    markovOp (P ^ k) u = (markovOp P)^[k] u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => rw [pow_succ, markovOp_mul, ih, Function.iterate_succ_apply]

/-- Geometric decay of `markovOp (P ^ k) h` for stationary-centered observables `h` under
geometric total-variation mixing `tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k`. -/
theorem norm_markovOp_pow_le_of_tvDistVec_le {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ}
    {h : Z → E} (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean : ∑ w : Z, π w • h w = 0) (k : ℕ) (z : Z) :
    ‖markovOp (P ^ k) h z‖ ≤ 2 * C * ρ ^ k * ‖h‖ := by
  have hsub : markovOp (P ^ k) h z =
      ∑ w : Z, (P ^ k) z w • h w - ∑ w : Z, π w • h w := by
    rw [markovOp_apply, hmean, sub_zero]
  rw [hsub]
  calc ‖∑ w : Z, (P ^ k) z w • h w - ∑ w : Z, π w • h w‖
      ≤ 2 * tvDistVec ((P ^ k) z) π * ‖h‖ :=
        ProbabilityTheory.norm_sum_smul_sub_le_two_mul_tvDistVec ((P ^ k) z) π h
          (norm_le_pi_norm h)
    _ ≤ 2 * (C * ρ ^ k) * ‖h‖ := by
        gcongr
        exact hmix k z
    _ = 2 * C * ρ ^ k * ‖h‖ := by ring

end Powers

end MarkovOperator

section PoissonEquation

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Neumann-series solution `poissonSol P h z = ∑' k : ℕ, markovOp (P ^ k) h z` of the discrete
Poisson equation `(I - P) g = h` in a Banach space `E`. -/
@[expose] def poissonSol (P : Matrix Z Z ℝ) (h : Z → E) (z : Z) : E :=
  ∑' k : ℕ, markovOp (P ^ k) h z

/-- Definitional unfolding for `PaperLib.Matrix.poissonSol`. -/
theorem poissonSol_def (P : Matrix Z Z ℝ) (h : Z → E) :
    poissonSol P h = fun z ↦ ∑' k : ℕ, markovOp (P ^ k) h z := rfl

/-- Pointwise evaluation of `PaperLib.Matrix.poissonSol`. -/
@[simp, grind =]
theorem poissonSol_apply (P : Matrix Z Z ℝ) (h : Z → E) (z : Z) :
    poissonSol P h z = ∑' k : ℕ, markovOp (P ^ k) h z := rfl

/-- Scalar homogeneity of `PaperLib.Matrix.poissonSol`. -/
theorem poissonSol_smul (P : Matrix Z Z ℝ) (c : ℝ) (h : Z → E) :
    poissonSol P (c • h) = c • poissonSol P h := by
  ext z
  simp only [poissonSol_apply, Pi.smul_apply, markovOp_smul]
  exact tsum_const_smul'' c

/-- Pointwise norm bound `‖poissonSol P h z‖ ≤ (2 * C / (1 - ρ)) * ‖h‖` under geometric
total-variation decay `tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k` (`0 ≤ ρ < 1`). -/
theorem norm_poissonSol_apply_le {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h : Z → E}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean : ∑ w : Z, π w • h w = 0) (z : Z) :
    ‖poissonSol P h z‖ ≤ (2 * C / (1 - ρ)) * ‖h‖ := by
  have hbound : ∀ k : ℕ, ‖markovOp (P ^ k) h z‖ ≤ (2 * C * ‖h‖) * ρ ^ k := fun k ↦ by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      norm_markovOp_pow_le_of_tvDistVec_le hmix hmean k z
  have hgeom : Summable fun k : ℕ ↦ (2 * C * ‖h‖) * ρ ^ k :=
    (summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (2 * C * ‖h‖)
  have hgnorm : Summable fun k : ℕ ↦ ‖markovOp (P ^ k) h z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom
  calc ‖poissonSol P h z‖
      = ‖∑' k : ℕ, markovOp (P ^ k) h z‖ := by rw [poissonSol_apply]
    _ ≤ ∑' k : ℕ, ‖markovOp (P ^ k) h z‖ := norm_tsum_le_tsum_norm hgnorm
    _ ≤ ∑' k : ℕ, (2 * C * ‖h‖) * ρ ^ k := hgnorm.tsum_le_tsum hbound hgeom
    _ = (2 * C / (1 - ρ)) * ‖h‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ₀ hρ₁]
        ring

/-- Global `Pi` sup-norm bound `‖poissonSol P h‖ ≤ (2 * C / (1 - ρ)) * ‖h‖` under geometric
total-variation decay `tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k` (`0 ≤ ρ < 1`). -/
theorem norm_poissonSol_le {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h : Z → E}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean : ∑ w : Z, π w • h w = 0) :
    ‖poissonSol P h‖ ≤ (2 * C / (1 - ρ)) * ‖h‖ := by
  by_cases hZ : Nonempty Z
  · obtain ⟨z₀⟩ := hZ
    have hC0 : 0 ≤ C := by
      have h0 := hmix 0 z₀
      simpa using (tvDistVec_nonneg ((P ^ 0) z₀) π).trans h0
    have hnonneg : 0 ≤ (2 * C / (1 - ρ)) * ‖h‖ := by
      have h1 : 0 < 1 - ρ := sub_pos.mpr hρ₁
      exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC0) h1.le) (norm_nonneg h)
    exact (pi_norm_le_iff_of_nonneg hnonneg).mpr fun z ↦
      norm_poissonSol_apply_le hρ₀ hρ₁ hmix hmean z
  · have : IsEmpty Z := not_nonempty_iff.mp hZ
    rw [Subsingleton.elim (poissonSol P h) 0, Subsingleton.elim h 0]
    simp

variable [CompleteSpace E]

/-- Summability of the Neumann series defining `poissonSol P h z` under geometric
total-variation mixing (`0 ≤ ρ < 1`) and zero stationary mean. -/
theorem summable_markovOp_pow {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h : Z → E}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean : ∑ w : Z, π w • h w = 0) (z : Z) :
    Summable fun k : ℕ ↦ markovOp (P ^ k) h z :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (2 * C * ‖h‖))
    fun k ↦ by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        norm_markovOp_pow_le_of_tvDistVec_le hmix hmean k z

/-- **Discrete Poisson equation**: `poissonSol P h z - markovOp P (poissonSol P h) z = h z` for
every `z : Z` under geometric total-variation mixing (`0 ≤ ρ < 1`) and zero stationary mean. -/
theorem poissonSol_sub_markovOp {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h : Z → E}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean : ∑ w : Z, π w • h w = 0) (z : Z) :
    poissonSol P h z - markovOp P (poissonSol P h) z = h z := by
  have hs : ∀ z' : Z, Summable fun k : ℕ ↦ markovOp (P ^ k) h z' :=
    summable_markovOp_pow hρ₀ hρ₁ hmix hmean
  have hPg : markovOp P (poissonSol P h) z = ∑' k : ℕ, markovOp (P ^ (k + 1)) h z := by
    rw [markovOp_apply]
    simp_rw [poissonSol_apply, ← (hs _).tsum_const_smul]
    rw [← Summable.tsum_finsetSum fun z' _ ↦ (hs z').const_smul (P z z')]
    refine tsum_congr fun k ↦ ?_
    rw [← markovOp_apply, markovOp_pow_succ]
  rw [poissonSol_apply, (hs z).tsum_eq_zero_add, pow_zero, markovOp_one, hPg, add_sub_cancel_right]

/-- Additivity of `PaperLib.Matrix.poissonSol` on stationary-centered observables. -/
theorem poissonSol_add {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h₁ h₂ : Z → E}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean₁ : ∑ w : Z, π w • h₁ w = 0) (hmean₂ : ∑ w : Z, π w • h₂ w = 0) :
    poissonSol P (h₁ + h₂) = poissonSol P h₁ + poissonSol P h₂ := by
  ext z
  simp only [poissonSol_apply, Pi.add_apply, markovOp_add]
  exact (summable_markovOp_pow hρ₀ hρ₁ hmix hmean₁ z).tsum_add
    (summable_markovOp_pow hρ₀ hρ₁ hmix hmean₂ z)

/-- Linearity under subtraction: `poissonSol P (h₁ - h₂) = poissonSol P h₁ - poissonSol P h₂`. -/
theorem poissonSol_sub {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h₁ h₂ : Z → E}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean₁ : ∑ w : Z, π w • h₁ w = 0) (hmean₂ : ∑ w : Z, π w • h₂ w = 0) :
    poissonSol P (h₁ - h₂) = poissonSol P h₁ - poissonSol P h₂ := by
  ext z
  simp only [poissonSol_apply, Pi.sub_apply, markovOp_sub]
  exact (summable_markovOp_pow hρ₀ hρ₁ hmix hmean₁ z).tsum_sub
    (summable_markovOp_pow hρ₀ hρ₁ hmix hmean₂ z)

/-- Pointwise quantitative Lipschitz stability
`‖poissonSol P h₁ z - poissonSol P h₂ z‖ ≤ (2 * C / (1 - ρ)) * ‖h₁ - h₂‖`. -/
theorem norm_poissonSol_sub_apply_le {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h₁ h₂ : Z → E}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean₁ : ∑ w : Z, π w • h₁ w = 0) (hmean₂ : ∑ w : Z, π w • h₂ w = 0) (z : Z) :
    ‖poissonSol P h₁ z - poissonSol P h₂ z‖ ≤ (2 * C / (1 - ρ)) * ‖h₁ - h₂‖ := by
  have hmean_sub : ∑ w : Z, π w • (h₁ - h₂) w = 0 := by
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, hmean₁, hmean₂, sub_zero]
  rw [← Pi.sub_apply, ← poissonSol_sub hρ₀ hρ₁ hmix hmean₁ hmean₂]
  exact norm_poissonSol_apply_le hρ₀ hρ₁ hmix hmean_sub z

/-- Global quantitative Lipschitz stability
`‖poissonSol P h₁ - poissonSol P h₂‖ ≤ (2 * C / (1 - ρ)) * ‖h₁ - h₂‖`. -/
theorem norm_poissonSol_sub_le {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h₁ h₂ : Z → E}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean₁ : ∑ w : Z, π w • h₁ w = 0) (hmean₂ : ∑ w : Z, π w • h₂ w = 0) :
    ‖poissonSol P h₁ - poissonSol P h₂‖ ≤ (2 * C / (1 - ρ)) * ‖h₁ - h₂‖ := by
  have hmean_sub : ∑ w : Z, π w • (h₁ - h₂) w = 0 := by
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, hmean₁, hmean₂, sub_zero]
  rw [← poissonSol_sub hρ₀ hρ₁ hmix hmean₁ hmean₂]
  exact norm_poissonSol_le hρ₀ hρ₁ hmix hmean_sub

/-- The Poisson solution `poissonSol P h` has stationary mean zero. -/
theorem sum_smul_poissonSol_eq_zero {P : Matrix Z Z ℝ} {π : Z → ℝ} {C ρ : ℝ} {h : Z → E}
    (hstat : IsStationaryMeasure P π) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hmix : ∀ (k : ℕ) (z : Z), tvDistVec ((P ^ k) z) π ≤ C * ρ ^ k)
    (hmean : ∑ w : Z, π w • h w = 0) :
    ∑ z : Z, π z • poissonSol P h z = 0 := by
  have hs := summable_markovOp_pow hρ₀ hρ₁ hmix hmean
  simp_rw [poissonSol_apply, ← (hs _).tsum_const_smul]
  rw [← Summable.tsum_finsetSum fun z _ ↦ (hs z).const_smul (π z)]
  have hterm (k : ℕ) : ∑ z : Z, π z • markovOp (P ^ k) h z = 0 := by
    simp_rw [markovOp_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc ∑ z' : Z, ∑ z : Z, (π z * (P ^ k) z z') • h z'
        = ∑ z' : Z, (∑ z : Z, π z * (P ^ k) z z') • h z' :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul ..).symm
      _ = ∑ z' : Z, π z' • h z' :=
          Finset.sum_congr rfl fun z' _ ↦ by
            rw [show ∑ z : Z, π z * (P ^ k) z z' = (π ᵥ* P ^ k) z' from rfl,
              (isStationaryMeasure_iff _ _).mp (hstat.pow k)]
      _ = 0 := hmean
  simp_rw [hterm, tsum_zero]

end PoissonEquation

end PaperLib.Matrix

/-! ### 2. Stationary existence/uniqueness, geometric mixing, and transition-pair chains -/

namespace PaperLib.ProbabilityTheory

section IrreducibleAperiodicMixing

variable {S : Type*} [Fintype S]

/-- Existence and uniqueness of the stationary probability distribution for a finite irreducible
stochastic matrix on a nonempty state space. -/
theorem existsUnique_stationary_of_isIrreducible [Nonempty S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P π := by
  classical
  exact (Matrix.isUnichain_iff_existsUnique_stationary hP).mp (hIrr.isUnichain hP)

/-- Bundled existence, uniqueness, and strict positivity of the stationary probability
distribution for a finite irreducible stochastic matrix on a nonempty state space. -/
theorem existsUnique_pos_stationary_of_isIrreducible [Nonempty S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P π ∧ ∀ s : S, 0 < π s := by
  obtain ⟨π, ⟨hπ_prob, hπ_stat⟩, hπ_uniq⟩ := existsUnique_stationary_of_isIrreducible hP hIrr
  refine ⟨π, ⟨hπ_prob, hπ_stat, hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hπ_stat⟩,
    fun π' ⟨h1, h2, _⟩ ↦ hπ_uniq π' ⟨h1, h2⟩⟩

/-- Uniform geometric total-variation mixing for a finite irreducible aperiodic stochastic matrix:
there exist `C > 0` and `ρ ∈ Set.Ioo 0 1` such that `tvDistVec ((P ^ k) x) π ≤ C * ρ ^ k` for
all `k : ℕ` and `x : S`. -/
theorem exists_geom_mixing_of_isIrreducible_of_isAperiodic [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (x : S), tvDistVec ((P ^ k) x) π ≤ C * ρ ^ k := by
  have : Nonempty S := hπ_prob.nonempty
  obtain ⟨C, hC, ρ, hρ, hmix⟩ :=
    Matrix.IsIrreducible.exists_geometric_tvDistVec_bound hIrr hAp hP hπ_stat hπ_prob
  exact ⟨C, by linarith, ρ, hρ, fun k x ↦ hmix k x⟩

end IrreducibleAperiodicMixing

/-! ### 3. Transition-pair (edge) Markov chain and geometric mixing -/

section EdgeChain

/-- Directed positive-probability transition-pair state `(src, dst)` with `0 < P src dst`. -/
@[ext]
structure EdgeState {S : Type*} (P : Matrix S S ℝ) where
  /-- Source state of the directed edge. -/
  src : S
  /-- Destination state of the directed edge. -/
  dst : S
  /-- Positivity of the one-step transition probability `P src dst`. -/
  pos : 0 < P src dst

noncomputable instance instFintypeEdgeState {S : Type*} [Fintype S] (P : Matrix S S ℝ) :
    Fintype (EdgeState P) := by
  classical
  exact Fintype.ofEquiv {z : S × S // 0 < P z.1 z.2}
    ⟨fun z ↦ ⟨z.1.1, z.1.2, z.2⟩, fun e ↦ ⟨(e.src, e.dst), e.pos⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

instance instDecidableEqEdgeState {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) :
    DecidableEq (EdgeState P) := fun a b ↦
  decidable_of_iff (a.src = b.src ∧ a.dst = b.dst)
    ⟨fun ⟨h1, h2⟩ ↦ EdgeState.ext h1 h2,
      fun h ↦ ⟨congrArg EdgeState.src h, congrArg EdgeState.dst h⟩⟩

/-- Subtype-induced measurable space on `EdgeState P`. -/
instance instMeasurableSpaceEdgeState {S : Type*} [MeasurableSpace S] (P : Matrix S S ℝ) :
    MeasurableSpace (EdgeState P) :=
  MeasurableSpace.comap (fun e : EdgeState P ↦ (e.src, e.dst)) inferInstance

/-- Discrete measurable space on `EdgeState P` induced by a finite discrete state space `S`. -/
instance instDiscreteMeasurableSpaceEdgeState {S : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (P : Matrix S S ℝ) :
    DiscreteMeasurableSpace (EdgeState P) := by
  refine ⟨fun s ↦ ?_⟩
  have hsingle : ∀ z : EdgeState P, MeasurableSet ({z} : Set (EdgeState P)) := fun z ↦ by
    refine ⟨{(z.src, z.dst)}, ?_, by ext w; simp [EdgeState.ext_iff, Prod.ext_iff]⟩
    have hprod : ({(z.src, z.dst)} : Set (S × S)) = ({z.src} : Set S) ×ˢ ({z.dst} : Set S) := by
      ext p; simp [Prod.ext_iff]
    rw [hprod]
    exact MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have : Finite (EdgeState P) :=
    Finite.of_injective (fun z : EdgeState P ↦ (z.src, z.dst))
      fun _ _ h ↦ EdgeState.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← Set.biUnion_of_singleton s]
  exact s.toFinite.measurableSet_biUnion fun z _ ↦ hsingle z

/-- On a nonempty finite state space, a row-stochastic matrix `P` admits at least one positive
transition edge, so `EdgeState P` is nonempty. -/
theorem nonempty_edgeState {S : Type*} [Fintype S] [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : Nonempty (EdgeState P) := by
  obtain ⟨x⟩ := ‹Nonempty S›
  have hex : ∃ y : S, 0 < P x y := by
    by_contra! hle
    have hzero : ∀ y : S, P x y = 0 := fun y ↦ le_antisymm (hle y) (hP.nonneg x y)
    have hsum : ∑ y : S, P x y = 0 := Finset.sum_eq_zero fun y _ ↦ hzero y
    linarith [hP.row_sum x]
  obtain ⟨y, hy⟩ := hex
  exact ⟨⟨x, y, hy⟩⟩

/-- Transition matrix of the directed edge chain on `EdgeState P`: from `(x, y)` to `(x', y')`
with probability `P y y'` when `x' = y`, and `0` otherwise. -/
@[expose] def edgeMatrix {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) :
    Matrix (EdgeState P) (EdgeState P) ℝ :=
  fun z z' ↦ if z'.src = z.dst then P z.dst z'.dst else 0

/-- Definitional unfolding for `PaperLib.ProbabilityTheory.edgeMatrix`. -/
theorem edgeMatrix_def {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) :
    edgeMatrix P = fun z z' : EdgeState P ↦ if z'.src = z.dst then P z.dst z'.dst else 0 := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.edgeMatrix`. -/
@[simp, grind =]
theorem edgeMatrix_apply {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) (z z' : EdgeState P) :
    edgeMatrix P z z' = if z'.src = z.dst then P z.dst z'.dst else 0 := rfl

/-- Stationary edge distribution `(x, y) ↦ π x * P x y` on `EdgeState P`. -/
@[expose] def edgeDist {S : Type*} (P : Matrix S S ℝ) (π : S → ℝ) (z : EdgeState P) : ℝ :=
  π z.src * P z.src z.dst

/-- Definitional unfolding for `PaperLib.ProbabilityTheory.edgeDist`. -/
theorem edgeDist_def {S : Type*} (P : Matrix S S ℝ) (π : S → ℝ) :
    edgeDist P π = fun z : EdgeState P ↦ π z.src * P z.src z.dst := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.edgeDist`. -/
@[simp, grind =]
theorem edgeDist_apply {S : Type*} (P : Matrix S S ℝ) (π : S → ℝ) (z : EdgeState P) :
    edgeDist P π z = π z.src * P z.src z.dst := rfl

private lemma sum_edgeState_eq {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (f : S × S → ℝ)
    (hf : ∀ x y : S, P x y = 0 → f (x, y) = 0) :
    ∑ z : EdgeState P, f (z.src, z.dst) = ∑ x : S, ∑ y : S, f (x, y) := by
  classical
  have hsub : ∑ z : EdgeState P, f (z.src, z.dst) =
      ∑ p : S × S, if 0 < P p.1 p.2 then f p else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun z _ ↦ (z.src, z.dst))
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.pos⟩)
      (fun _ _ _ _ h ↦ EdgeState.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun p hp ↦ ⟨⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hpos
  · rfl
  · exact (hf x y (le_antisymm (not_lt.mp hpos) (hP.nonneg x y))).symm

/-- If `P` is row-stochastic, then `edgeMatrix P` is row-stochastic on `EdgeState P`. -/
theorem isStochasticMatrix_edgeMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) : IsStochasticMatrix (edgeMatrix P) := by
  refine ⟨fun z z' ↦ ?_, fun z ↦ ?_⟩
  · rw [edgeMatrix_apply]
    split_ifs
    · exact hP.nonneg z.dst z'.dst
    · exact le_rfl
  · simp_rw [edgeMatrix_apply]
    rw [sum_edgeState_eq hP (fun p : S × S ↦ if p.1 = z.dst then P z.dst p.2 else 0)
      (fun x y h0 ↦ by
        rcases eq_or_ne x z.dst with h | h
        · simp [← h, h0]
        · simp [h])]
    simp [Finset.sum_ite_eq', hP.row_sum z.dst]

/-- If `P` is row-stochastic and `π` is a probability distribution on `S`, then `edgeDist P π`
is a probability distribution on `EdgeState P`. -/
theorem isProbDist_edgeDist {S : Type*} [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) : IsProbDist (edgeDist P π) := by
  refine ⟨fun z ↦ mul_nonneg (hπ.nonneg z.src) (hP.nonneg z.src z.dst), ?_⟩
  simp_rw [edgeDist_apply]
  rw [sum_edgeState_eq hP (fun p : S × S ↦ π p.1 * P p.1 p.2) (fun x y h0 ↦ by rw [h0, mul_zero])]
  simp_rw [← Finset.mul_sum, hP.row_sum, mul_one, hπ.sum_eq_one]

/-- If `P` is row-stochastic and `π` is stationary for `P`, then `edgeDist P π` is stationary
for `edgeMatrix P`. -/
theorem isStationaryMeasure_edgeMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) : IsStationaryMeasure (edgeMatrix P) (edgeDist P π) := by
  ext z'
  simp only [Matrix.vecMul, dotProduct, edgeDist_apply, edgeMatrix_apply]
  rw [sum_edgeState_eq hP
    (fun p : S × S ↦ (π p.1 * P p.1 p.2) * (if z'.src = p.2 then P p.2 z'.dst else 0))
    (fun x y h0 ↦ by rw [h0, mul_zero, zero_mul])]
  have hcol : ∑ x : S, (π x * P x z'.src) * P z'.src z'.dst = π z'.src * P z'.src z'.dst := by
    rw [← Finset.sum_mul]
    congr 1
    exact congrFun hstat z'.src
  simpa [Finset.sum_ite_eq] using hcol

private lemma edgeMatrix_pow_succ_apply {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (m : ℕ) (z z' : EdgeState P) :
    (edgeMatrix P ^ (m + 1)) z z' = (P ^ m) z.dst z'.src * P z'.src z'.dst := by
  induction m generalizing z z' with
  | zero =>
    rw [zero_add, pow_one, pow_zero, edgeMatrix_apply, Matrix.one_apply]
    by_cases h : z'.src = z.dst <;> simp [h, eq_comm]
  | succ m ih =>
    rw [pow_succ (edgeMatrix P) (m + 1), Matrix.mul_apply]
    simp_rw [ih, edgeMatrix_apply]
    rw [sum_edgeState_eq hP
      (fun p : S × S ↦ ((P ^ m) z.dst p.1 * P p.1 p.2) *
        (if z'.src = p.2 then P p.2 z'.dst else 0))
      (fun x y h0 ↦ by rw [h0, mul_zero, zero_mul])]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul, pow_succ (P : Matrix S S ℝ) m, Matrix.mul_apply]

/-- Exact total-variation reduction for the edge chain: for every `m : ℕ` and `z : EdgeState P`,
`tvDistVec ((edgeMatrix P ^ (m + 1)) z) (edgeDist P π) = tvDistVec ((P ^ m) z.dst) π`. -/
theorem tvDistVec_edgeMatrix_pow_succ_eq {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (π : S → ℝ) (m : ℕ) (z : EdgeState P) :
    tvDistVec ((edgeMatrix P ^ (m + 1)) z) (edgeDist P π) = tvDistVec ((P ^ m) z.dst) π := by
  rw [tvDistVec_apply, tvDistVec_apply]
  congr 1
  have hterm (z' : EdgeState P) :
      |(edgeMatrix P ^ (m + 1)) z z' - edgeDist P π z'| =
        |(P ^ m) z.dst z'.src - π z'.src| * P z'.src z'.dst := by
    rw [edgeMatrix_pow_succ_apply hP, edgeDist_apply, ← sub_mul, abs_mul, abs_of_pos z'.pos]
  simp_rw [hterm]
  rw [sum_edgeState_eq hP (fun p : S × S ↦ |(P ^ m) z.dst p.1 - π p.1| * P p.1 p.2)
    (fun x y h0 ↦ by rw [h0, mul_zero])]
  simp_rw [← Finset.mul_sum, hP.row_sum, mul_one]

/-- Quantitative transfer of geometric total-variation mixing from `P` to `edgeMatrix P`. -/
theorem tvDistVec_edgeMatrix_pow_le_of_tvDistVec_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} {C ρ : ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (hρ₀ : 0 < ρ)
    (hmix : ∀ (m : ℕ) (x : S), tvDistVec ((P ^ m) x) π ≤ C * ρ ^ m)
    (k : ℕ) (z : EdgeState P) :
    tvDistVec ((edgeMatrix P ^ k) z) (edgeDist P π) ≤ max 1 (C / ρ) * ρ ^ k := by
  cases k with
  | zero =>
    have hrow : IsProbDist ((edgeMatrix P ^ 0) z) :=
      ⟨fun z' ↦ ((isStochasticMatrix_edgeMatrix hP).pow 0).nonneg z z',
        ((isStochasticMatrix_edgeMatrix hP).pow 0).row_sum z⟩
    have htv1 : tvDistVec ((edgeMatrix P ^ 0) z) (edgeDist P π) ≤ 1 :=
      tvDistVec_le_one hrow (isProbDist_edgeDist hP hπ_prob)
    simpa using htv1.trans (le_max_left 1 (C / ρ))
  | succ m =>
    rw [tvDistVec_edgeMatrix_pow_succ_eq hP π m z]
    calc tvDistVec ((P ^ m) z.dst) π
        ≤ C * ρ ^ m := hmix m z.dst
      _ = (C / ρ) * ρ ^ (m + 1) := by
          rw [pow_succ']
          field_simp [hρ₀.ne']
      _ ≤ max 1 (C / ρ) * ρ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 (C / ρ)) (pow_nonneg hρ₀.le _)

/-- Uniform geometric total-variation mixing for the transition-pair edge chain `edgeMatrix P`
toward `edgeDist P π`. -/
theorem exists_geom_mixing_edgeMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (z : EdgeState P),
      tvDistVec ((edgeMatrix P ^ k) z) (edgeDist P π) ≤ C * ρ ^ k := by
  obtain ⟨C₀, -, ρ, hρ, hmix₀⟩ :=
    exists_geom_mixing_of_isIrreducible_of_isAperiodic hP hIrr hAp hπ_prob hπ_stat
  refine ⟨max 1 (C₀ / ρ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ρ, hρ, fun k z ↦ ?_⟩
  exact tvDistVec_edgeMatrix_pow_le_of_tvDistVec_le hP hπ_prob hρ.1 hmix₀ k z

end EdgeChain

/-! ### 4. Positive and sharpness checks on `Fin 2` -/

section Examples

private lemma isProbDist_uniformFinTwo : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

private lemma flipChainFinTwo_pow_apply (k : ℕ) (i j : Fin 2) :
    (Matrix.flipChainFinTwo ^ k) i j =
      if i = j then (1 + (1 / 2 : ℝ) ^ k) / 2 else (1 - (1 / 2 : ℝ) ^ k) / 2 := by
  induction k generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> norm_num [pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [ih, Matrix.flipChainFinTwo_apply, pow_succ] <;> ring

private lemma swapMatrixFinTwo_pow_apply (k : ℕ) (i j : Fin 2) :
    (swapMatrixFinTwo ^ k) i j =
      if Even k then (if i = j then 1 else 0) else (if i = j then 0 else 1) := by
  induction k generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> norm_num [pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    by_cases hk : Even k
    · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      fin_cases i <;> fin_cases j <;> simp [ih, hk, hodd, swapMatrixFinTwo_apply]
    · have heven : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      fin_cases i <;> fin_cases j <;> simp [ih, hk, heven, swapMatrixFinTwo_apply]

example :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (π : Fin 2 → ℝ) (h : Fin 2 → ℝ),
      IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic ∧
      IsProbDist π ∧ IsStationaryMeasure P π ∧ (∀ i : Fin 2, 0 < π i) ∧
      (∀ (k : ℕ) (x : Fin 2), tvDistVec ((P ^ k) x) π ≤ 1 * (1 / 2 : ℝ) ^ k) ∧
      h ≠ 0 ∧ (∑ w : Fin 2, π w • h w = 0) ∧
      (∀ z : Fin 2, PaperLib.Matrix.poissonSol P h z -
        PaperLib.Matrix.markovOp P (PaperLib.Matrix.poissonSol P h) z = h z) ∧
      ‖PaperLib.Matrix.poissonSol P h‖ ≤ (2 * 1 / (1 - (1 / 2 : ℝ))) * ‖h‖ ∧
      (∑ z : Fin 2, π z • PaperLib.Matrix.poissonSol P h z = 0) ∧
      (∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (z : EdgeState P),
        tvDistVec ((edgeMatrix P ^ k) z) (edgeDist P π) ≤ C * ρ ^ k) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.flipChainFinTwo
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hP : IsStochasticMatrix P := Matrix.isStochasticMatrix_flipChainFinTwo
  have hPrim : P.IsPrimitive := Matrix.isPrimitive_flipChainFinTwo
  have hIrr : P.IsIrreducible := hPrim.isIrreducible
  have hAp : P.IsAperiodic :=
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mp hPrim).2
  have hπ_prob : IsProbDist π := isProbDist_uniformFinTwo
  have hπ_stat : IsStationaryMeasure P π :=
    Matrix.isReversibleMeasure_flipChainFinTwo.isStationaryMeasure hP
  have hπ_pos : ∀ i : Fin 2, 0 < π i := fun _ ↦ by norm_num
  have hmix : ∀ (k : ℕ) (x : Fin 2),
      tvDistVec ((P ^ k) x) π ≤ 1 * (1 / 2 : ℝ) ^ k := by
    intro k x
    have htv_eq : tvDistVec ((P ^ k) x) π = (1 / 2 : ℝ) ^ (k + 1) := by
      have hpos0 : 0 ≤ (1 / 2 : ℝ) ^ k / 2 := by positivity
      fin_cases x <;>
        simp only [P, π, tvDistVec_apply, Fin.sum_univ_two, flipChainFinTwo_pow_apply,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          show (1 + (1 / 2 : ℝ) ^ k) / 2 - 1 / 2 = (1 / 2 : ℝ) ^ k / 2 by ring,
          show (1 - (1 / 2 : ℝ) ^ k) / 2 - 1 / 2 = -((1 / 2 : ℝ) ^ k / 2) by ring,
          abs_neg, abs_of_nonneg hpos0, pow_succ] <;> ring
    rw [htv_eq, pow_succ']
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    simp [h] at h00
  have hmean : ∑ w : Fin 2, π w • h w = 0 := by
    norm_num [Fin.sum_univ_two, π, h]
  have hpois := PaperLib.Matrix.poissonSol_sub_markovOp (P := P) (π := π) (C := 1) (ρ := 1 / 2)
    (by norm_num) (by norm_num) hmix hmean
  have hsup := PaperLib.Matrix.norm_poissonSol_le (P := P) (π := π) (C := 1) (ρ := 1 / 2)
    (by norm_num) (by norm_num) hmix hmean
  have hzero := PaperLib.Matrix.sum_smul_poissonSol_eq_zero (P := P) (π := π) (C := 1) (ρ := 1 / 2)
    hπ_stat (by norm_num) (by norm_num) hmix hmean
  have hedge := exists_geom_mixing_edgeMatrix hP hIrr hAp hπ_prob hπ_stat
  exact ⟨P, π, h, hP, hIrr, hAp, hπ_prob, hπ_stat, hπ_pos, hmix, hh_ne, hmean,
    hpois, hsup, hzero, hedge⟩

example :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (π : Fin 2 → ℝ) (h : Fin 2 → ℝ),
      IsStochasticMatrix P ∧ P.IsIrreducible ∧ ¬ P.IsAperiodic ∧
      IsProbDist π ∧ IsStationaryMeasure P π ∧
      (∀ (k : ℕ) (x : Fin 2), tvDistVec ((P ^ k) x) π = 1 / 2) ∧
      (¬ ∃ C : ℝ, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
        ∀ (k : ℕ) (x : Fin 2), tvDistVec ((P ^ k) x) π ≤ C * ρ ^ k) ∧
      (∑ w : Fin 2, π w • h w = 0) ∧
      ¬ Summable fun k : ℕ ↦ PaperLib.Matrix.markovOp (P ^ k) h 0 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := swapMatrixFinTwo
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hP : IsStochasticMatrix P := isStochasticMatrix_swapMatrixFinTwo
  have hIrr : P.IsIrreducible := Matrix.isIrreducible_swapMatrixFinTwo
  have hnAp : ¬ P.IsAperiodic := Matrix.not_isAperiodic_swapMatrixFinTwo
  have hπ_prob : IsProbDist π := isProbDist_uniformFinTwo
  have hπ_stat : IsStationaryMeasure P π :=
    isReversibleMeasure_swapMatrixFinTwo.isStationaryMeasure hP
  have htv : ∀ (k : ℕ) (x : Fin 2), tvDistVec ((P ^ k) x) π = 1 / 2 := by
    intro k x
    by_cases hk : Even k <;> fin_cases x <;>
      norm_num [P, π, tvDistVec_apply, Fin.sum_univ_two, swapMatrixFinTwo_pow_apply, hk]
  have hn_mix : ¬ ∃ C : ℝ, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ (k : ℕ) (x : Fin 2), tvDistVec ((P ^ k) x) π ≤ C * ρ ^ k := by
    rintro ⟨C, ρ, ⟨hρ₀, hρ₁⟩, hm⟩
    have htend : Filter.Tendsto (fun k : ℕ ↦ C * ρ ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul C
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hbound := hm k 0
    rw [htv k 0] at hbound
    linarith
  have hmean : ∑ w : Fin 2, π w • h w = 0 := by
    norm_num [Fin.sum_univ_two, π, h]
  have hnsum : ¬ Summable fun k : ℕ ↦ PaperLib.Matrix.markovOp (P ^ k) h 0 := by
    intro hs
    have htend := hs.tendsto_atTop_zero.norm
    have hnorm_eq : ∀ k : ℕ, ‖PaperLib.Matrix.markovOp (P ^ k) h 0‖ = 1 := fun k ↦ by
      by_cases hk : Even k <;>
        simp [P, h, PaperLib.Matrix.markovOp_apply, Fin.sum_univ_two,
          swapMatrixFinTwo_pow_apply, hk]
    simp_rw [hnorm_eq] at htend
    have h01 := tendsto_nhds_unique htend tendsto_const_nhds
    norm_num at h01
  exact ⟨P, π, h, hP, hIrr, hnAp, hπ_prob, hπ_stat, htv, hn_mix, hmean, hnsum⟩

end Examples

end PaperLib.ProbabilityTheory
