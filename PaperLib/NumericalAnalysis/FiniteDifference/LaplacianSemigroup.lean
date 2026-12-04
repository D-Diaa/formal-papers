/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import TauCeti.Analysis.Semigroups.Generator.Basic

import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

/-!
# Finite-Difference Contraction Semigroups, Discrete Maximum Principles, and Multi-Dimensional Lifts

This module connects finite-state continuous-time Markov generators (`Matrix.IsMarkovGenerator`) to
strongly continuous contraction semigroups (`TauCeti.Semigroups.ContractionSemigroup`) and
multi-dimensional finite-difference Laplacian operators on Cartesian product grids. All definitions
and theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.IsMarkovGenerator.contractionSemigroup`: bundled `C₀` contraction semigroup
  `t ↦ NormedSpace.exp ((t : ℝ) • Q) *ᵥ ·` on `(S → ℝ)` for a Markov generator `Q`.
* `Matrix.axisLift`: coordinate lift `I ⊗ ⋯ ⊗ B ⊗ ⋯ ⊗ I` of a 1D matrix along axis `k : Fin d`
  to the product grid `∀ k : Fin d, S k`.
* `Matrix.axisLiftSum`: `d`-dimensional Kronecker sum `∑ k : Fin d, axisLift k (A k)`.
* `Matrix.periodicLaplacianFD`: `d`-dimensional scaled periodic finite-difference heat generator on
  `Fin d → ZMod N` with grid spacing `h`.
* `Matrix.neumannLaplacianFD`: `d`-dimensional scaled homogeneous Neumann finite-difference heat
  generator on `Fin d → Fin N` with grid spacing `h`.

## Main results

* `Matrix.IsMarkovGenerator.mulVec_apply_eq_sum_sub`,
  `Matrix.IsMarkovGenerator.mulVec_apply_nonpos_of_isMax`,
  `Matrix.IsMarkovGenerator.mulVec_apply_nonneg_of_isMin`: difference-sum identity and discrete
  positive maximum / minimum principles.
* `Matrix.exp_smul_mulVec_const`, `Matrix.IsMarkovGenerator.exp_smul_diag_pos`,
  `Matrix.IsMarkovGenerator.exp_smul_mulVec_pos_of_nonneg`,
  `Matrix.IsMarkovGenerator.exp_smul_mulVec_nonneg`,
  `Matrix.IsMarkovGenerator.exp_smul_mulVec_mono`,
  `Matrix.IsMarkovGenerator.exp_smul_mulVec_le_const`,
  `Matrix.IsMarkovGenerator.const_le_exp_smul_mulVec`,
  `Matrix.exp_smul_sub_smul_one`,
  `Matrix.IsMarkovGenerator.norm_exp_smul_sub_one_mulVec_le`: strict diagonal positivity,
  positivity propagation, comparison bounds, and shifted `L∞` exponential decay.
* `Matrix.sum_exp_smul_mulVec_eq`,
  `Matrix.IsMarkovGenerator.IsSymm.sum_exp_smul_mulVec_eq`,
  `Matrix.matrixIntervalIntegral_exp_smul_mulVec`,
  `Matrix.sum_matrixIntervalIntegral_exp_smul_row`,
  `Matrix.sum_matrixIntervalIntegral_exp_smul_mulVec_eq`,
  `Matrix.sum_intervalIntegral_exp_smul_mulVec_eq`,
  `Matrix.IsMarkovGenerator.IsSymm.sum_matrixIntervalIntegral_exp_smul_mulVec_eq`: pointwise and
  interval-integrated mass conservation.
* `Matrix.IsMarkovGenerator.contractionSemigroup_apply`,
  `Matrix.IsMarkovGenerator.contractionSemigroup_realOperator`,
  `Matrix.IsMarkovGenerator.contractionSemigroup_domain_eq_top`,
  `Matrix.IsMarkovGenerator.contractionSemigroup_generator`,
  `Matrix.IsMarkovGenerator.contractionSemigroup_generator_domain_eq_top`: semigroup action,
  full generator domain `⊤`, and generator identification `Q.mulVecLin.toPMap ⊤`.
* `Matrix.isMarkovGenerator_finsetSum`, `Matrix.isMarkovGenerator_neg_periodicLaplacian`,
  `Matrix.isSymm_neg_periodicLaplacian`, `Matrix.IsMarkovGenerator.kroneckerSum`,
  `Matrix.IsMarkovGenerator.kroneckerSum3`, `Matrix.isMarkovGenerator_neg_periodicLaplacian2D`,
  `Matrix.isSymm_neg_periodicLaplacian2D`, `Matrix.isMarkovGenerator_neg_neumannLaplacian1D`,
  `Matrix.isSymm_neg_neumannLaplacian1D`, `Matrix.axisLift_mulVec`, `Matrix.commute_axisLift`,
  `Matrix.axisLiftSum_mulVec`, `Matrix.IsSymm.axisLift`, `Matrix.IsSymm.axisLiftSum`,
  `Matrix.IsMarkovGenerator.axisLift`, `Matrix.IsMarkovGenerator.axisLiftSum`,
  `Matrix.periodicLaplacianFD_mulVec`, `Matrix.isMarkovGenerator_periodicLaplacianFD`,
  `Matrix.isSymm_periodicLaplacianFD`, `Matrix.periodicLaplacianFD_ne_zero`,
  `Matrix.neumannLaplacianFD_mulVec`, `Matrix.isMarkovGenerator_neumannLaplacianFD`,
  `Matrix.isSymm_neumannLaplacianFD`, `Matrix.neumannLaplacianFD_ne_zero`: closure of Markov
  generators under sums, Kronecker sums, and `d`-dimensional finite-difference lifts.
* `Matrix.not_isMarkovGenerator_periodicLaplacian_two`,
  `Matrix.not_isMarkovGenerator_neg_periodicLaplacian_two_add_one`,
  `Matrix.not_isMarkovGenerator_neg_poissonTridiag_two`: sharpness counterexamples illustrating
  necessity of the sign, zero row-sum, and non-killing hypotheses.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer-Verlag, New York, 2000, `doi:10.1007/b97696`.

## Tags

Markov generator, contraction semigroup, finite-difference Laplacian, discrete maximum principle,
Kronecker sum
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators Kronecker Matrix NNReal Topology

namespace Matrix

/-! ### 1. Discrete Positive Maximum and Minimum Principles -/

section DiscreteMaximumPrinciple

variable {S : Type*} [Fintype S]

/-- Difference-sum representation of `Q *ᵥ u` for a Markov generator `Q`:
`(Q *ᵥ u) i = ∑ j, Q i j * (u j - u i)`. -/
theorem IsMarkovGenerator.mulVec_apply_eq_sum_sub {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (u : S → ℝ) (i : S) : (Q *ᵥ u) i = ∑ j, Q i j * (u j - u i) := by
  calc (Q *ᵥ u) i = ∑ j, Q i j * u j - (∑ j, Q i j) * u i := by
        rw [hQ.row_sum i, zero_mul, sub_zero]; rfl
    _ = ∑ j, Q i j * (u j - u i) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (mul_sub (Q i j) (u j) (u i)).symm

/-- **Discrete positive maximum principle** for `Matrix.IsMarkovGenerator`: at any global maximizer
`i₀` of `u : S → ℝ`, one has `(Q *ᵥ u) i₀ ≤ 0`. -/
theorem IsMarkovGenerator.mulVec_apply_nonpos_of_isMax {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {u : S → ℝ} {i₀ : S} (hmax : ∀ j, u j ≤ u i₀) :
    (Q *ᵥ u) i₀ ≤ 0 := by
  rw [hQ.mulVec_apply_eq_sum_sub]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  by_cases hij : i₀ = j
  · subst hij; simp
  · exact mul_nonpos_of_nonneg_of_nonpos (hQ.offDiag hij) (sub_nonpos.mpr (hmax j))

/-- **Discrete minimum principle** for `Matrix.IsMarkovGenerator`: at any global minimizer `i₀` of
`u : S → ℝ`, one has `0 ≤ (Q *ᵥ u) i₀`. -/
theorem IsMarkovGenerator.mulVec_apply_nonneg_of_isMin {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {u : S → ℝ} {i₀ : S} (hmin : ∀ j, u i₀ ≤ u j) :
    0 ≤ (Q *ᵥ u) i₀ := by
  have h := hQ.mulVec_apply_nonpos_of_isMax (u := -u) (i₀ := i₀) fun j ↦ neg_le_neg (hmin j)
  rw [mulVec_neg, Pi.neg_apply] at h; linarith

end DiscreteMaximumPrinciple

/-! ### 2. Exponential Semigroup Positivity, Shifted Decay, Mass Conservation, and `C₀` Bundling -/

section ExponentialSemigroupAndConservation

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- If every row of `Q` sums to `0`, then `NormedSpace.exp (t • Q)` fixes every constant vector for
all `t : ℝ`. -/
theorem exp_smul_mulVec_const {Q : Matrix S S ℝ} (hrow : ∀ i, ∑ j, Q i j = 0) (t c : ℝ) :
    NormedSpace.exp (t • Q) *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext i; simp [mulVec, dotProduct, ← Finset.sum_mul, sum_exp_smul_row_eq_one hrow t i]

/-- For a Markov generator `Q`, `NormedSpace.exp (t • Q)` fixes every constant vector for all
`t : ℝ`. -/
theorem IsMarkovGenerator.exp_smul_mulVec_const {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (t c : ℝ) : NormedSpace.exp (t • Q) *ᵥ (fun _ ↦ c) = fun _ ↦ c :=
  Matrix.exp_smul_mulVec_const hQ.row_sum t c

/-- **Strict diagonal positivity** of the Markov exponential semigroup: for any Markov generator `Q`
and any `t ≥ 0`, every diagonal entry satisfies `0 < NormedSpace.exp (t • Q) i i` (lower-bounded by
the `n = 0` Poisson uniformization weight `e^{-Λ t}`). -/
theorem IsMarkovGenerator.exp_smul_diag_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t : ℝ} (ht : 0 ≤ t) (i : S) : 0 < NormedSpace.exp (t • Q) i i := by
  let Λ : ℝ := 1 + ∑ k : S, departureRate Q k
  have hdep_nn : ∀ k : S, 0 ≤ departureRate Q k := departureRate_nonneg hQ.isMetzler
  have hsum_nn : 0 ≤ ∑ k : S, departureRate Q k := Finset.sum_nonneg fun k _ ↦ hdep_nn k
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; linarith
  have hbound : ∀ k : S, departureRate Q k ≤ Λ := fun k ↦
    (Finset.single_le_sum (fun m _ ↦ hdep_nn m) (Finset.mem_univ k)).trans (by dsimp [Λ]; linarith)
  have hhas := hasSum_exp_smul_uniformizedChain_apply Q hΛ_pos.ne' t i i
  have hf_nn : ∀ n : ℕ,
      0 ≤ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (uniformizedChain Q Λ ^ n) i i := fun n ↦ by
    have hpow := (isStochasticMatrix_uniformizedChain_pow hQ hΛ_pos hbound n).nonneg i i
    positivity
  have hf0 : Real.exp (-(Λ * t)) ≤
      Real.exp (-(Λ * t)) * ((Λ * t) ^ 0 / ((0 : ℕ).factorial : ℝ)) *
        (uniformizedChain Q Λ ^ 0) i i := by simp
  exact (Real.exp_pos (-(Λ * t))).trans_le
    (hf0.trans ((hhas.summable.le_tsum 0 fun n _ ↦ hf_nn n).trans hhas.tsum_eq.le))

/-- Strict positivity propagation at a positive node: if `0 ≤ t`, `u` is nonnegative everywhere,
and `0 < u i`, then `0 < (NormedSpace.exp (t • Q) *ᵥ u) i`. -/
theorem IsMarkovGenerator.exp_smul_mulVec_pos_of_nonneg {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {u : S → ℝ} (hu : ∀ j, 0 ≤ u j)
    {i : S} (hui : 0 < u i) : 0 < (NormedSpace.exp (t • Q) *ᵥ u) i := by
  rw [mulVec, dotProduct]
  have hstoch := isStochasticMatrix_exp_smul hQ ht
  have hpos : 0 < NormedSpace.exp (t • Q) i i * u i := mul_pos (hQ.exp_smul_diag_pos ht i) hui
  exact hpos.trans_le
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hstoch.nonneg i j) (hu j)) (Finset.mem_univ i))

/-- Nonnegativity preservation of the Markov exponential semigroup for `t ≥ 0`. -/
theorem IsMarkovGenerator.exp_smul_mulVec_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t : ℝ} (ht : 0 ≤ t) {u : S → ℝ} (hu : ∀ j, 0 ≤ u j) (i : S) :
    0 ≤ (NormedSpace.exp (t • Q) *ᵥ u) i :=
  ((isMetzler_iff_forall_exp_mulVec_nonneg Q).mp hQ.isMetzler) t ht u hu i

/-- Pointwise order monotonicity of `NormedSpace.exp (t • Q) *ᵥ ·` for `t ≥ 0`. -/
theorem IsMarkovGenerator.exp_smul_mulVec_mono {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t : ℝ} (ht : 0 ≤ t) {u v : S → ℝ} (huv : ∀ j, u j ≤ v j) (i : S) :
    (NormedSpace.exp (t • Q) *ᵥ u) i ≤ (NormedSpace.exp (t • Q) *ᵥ v) i := by
  have h := hQ.exp_smul_mulVec_nonneg ht (u := v - u) (fun j ↦ sub_nonneg.mpr (huv j)) i
  rwa [mulVec_sub, Pi.sub_apply, sub_nonneg] at h

/-- Upper constant-comparison principle: if `u j ≤ M` for all `j` and `0 ≤ t`, then
`(NormedSpace.exp (t • Q) *ᵥ u) i ≤ M`. -/
theorem IsMarkovGenerator.exp_smul_mulVec_le_const {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t : ℝ} (ht : 0 ≤ t) {u : S → ℝ} {M : ℝ} (hu : ∀ j, u j ≤ M) (i : S) :
    (NormedSpace.exp (t • Q) *ᵥ u) i ≤ M := by
  simpa only [hQ.exp_smul_mulVec_const t M] using
    hQ.exp_smul_mulVec_mono ht (v := fun _ ↦ M) hu i

/-- Lower constant-comparison principle: if `m ≤ u j` for all `j` and `0 ≤ t`, then
`m ≤ (NormedSpace.exp (t • Q) *ᵥ u) i`. -/
theorem IsMarkovGenerator.const_le_exp_smul_mulVec {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t : ℝ} (ht : 0 ≤ t) {u : S → ℝ} {m : ℝ} (hu : ∀ j, m ≤ u j) (i : S) :
    m ≤ (NormedSpace.exp (t • Q) *ᵥ u) i := by
  simpa only [hQ.exp_smul_mulVec_const t m] using
    hQ.exp_smul_mulVec_mono ht (u := fun _ ↦ m) hu i

/-- Scalar-shift factorization of the matrix exponential:
`exp (t • (Q - α • 1)) = exp (-(α * t)) • exp (t • Q)`. -/
theorem exp_smul_sub_smul_one (Q : Matrix S S ℝ) (t α : ℝ) :
    NormedSpace.exp (t • (Q - α • (1 : Matrix S S ℝ))) =
      Real.exp (-(α * t)) • NormedSpace.exp (t • Q) := by
  have hsplit : t • (Q - α • (1 : Matrix S S ℝ)) =
      (-(α * t)) • (1 : Matrix S S ℝ) + t • Q := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsplit,
    Matrix.exp_add_of_commute _ _ ((Commute.one_left (t • Q)).smul_left (-(α * t))),
    Matrix.exp_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- **Shifted `L∞` exponential decay bound** for a Markov generator `Q`: for every `t ≥ 0`,
`α : ℝ`, and `f : S → ℝ`,
`‖NormedSpace.exp (t • (Q - α • 1)) *ᵥ f‖ ≤ Real.exp (-(α * t)) * ‖f‖`. -/
theorem IsMarkovGenerator.norm_exp_smul_sub_one_mulVec_le {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (α : ℝ) (f : S → ℝ) :
    ‖NormedSpace.exp (t • (Q - α • (1 : Matrix S S ℝ))) *ᵥ f‖ ≤
      Real.exp (-(α * t)) * ‖f‖ := by
  rw [exp_smul_sub_smul_one, smul_mulVec, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_exp_smul_mulVec_le hQ ht f) (Real.exp_pos _).le

omit [DecidableEq S] in
private lemma IsMarkovGenerator.IsSymm.col_sum {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hsymm : Q.IsSymm) (j : S) : ∑ i, Q i j = 0 := by
  calc ∑ i, Q i j = ∑ i, Q j i := Finset.sum_congr rfl fun i _ ↦ hsymm.apply j i
    _ = 0 := hQ.row_sum j

/-- **Exact discrete mass conservation** under zero column sums: if `∀ j, ∑ i, Q i j = 0`, then
`∑ i, (NormedSpace.exp (t • Q) *ᵥ u) i = ∑ i, u i` for all `t : ℝ` and `u : S → ℝ`. -/
theorem sum_exp_smul_mulVec_eq {Q : Matrix S S ℝ} (hcol : ∀ j, ∑ i, Q i j = 0)
    (t : ℝ) (u : S → ℝ) : ∑ i, (NormedSpace.exp (t • Q) *ᵥ u) i = ∑ i, u i := by
  have hones : (fun _ : S ↦ (1 : ℝ)) ᵥ* Q = 0 := by
    ext j; simp [Matrix.vecMul, dotProduct, hcol j]
  calc ∑ i, (NormedSpace.exp (t • Q) *ᵥ u) i
      = dotProduct (fun _ : S ↦ (1 : ℝ)) (NormedSpace.exp (t • Q) *ᵥ u) := by simp [dotProduct]
    _ = dotProduct ((fun _ : S ↦ (1 : ℝ)) ᵥ* NormedSpace.exp (t • Q)) u := dotProduct_mulVec _ _ _
    _ = ∑ i, u i := by rw [vecMul_exp_smul_eq_self_of_vecMul_eq_zero hones t]; simp [dotProduct]

/-- Every symmetric Markov generator conserves total mass `∑ i, u i` at all times `t : ℝ`. -/
theorem IsMarkovGenerator.IsSymm.sum_exp_smul_mulVec_eq {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hsymm : Q.IsSymm) (t : ℝ) (u : S → ℝ) :
    ∑ i, (NormedSpace.exp (t • Q) *ᵥ u) i = ∑ i, u i :=
  Matrix.sum_exp_smul_mulVec_eq (IsMarkovGenerator.IsSymm.col_sum hQ hsymm) t u

private lemma continuous_exp_smul_mulVec_const (Q : Matrix S S ℝ) (u : S → ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • Q) *ᵥ u :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply_apply i j).comp (continuous_exp_smul Q)).mul continuous_const

private lemma intervalIntegral_exp_smul_mulVec_apply (Q : Matrix S S ℝ) (a b : ℝ) (u : S → ℝ)
    (i : S) :
    (∫ s in a..b, NormedSpace.exp (s • Q) *ᵥ u) i =
      ∫ s in a..b, (NormedSpace.exp (s • Q) *ᵥ u) i := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • Q) *ᵥ u) volume a b :=
    (continuous_exp_smul_mulVec_const Q u).intervalIntegrable a b
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i).intervalIntegral_comp_comm
    hint).symm

/-- Commutation of `Matrix.matrixIntervalIntegral` with `mulVec` along the matrix exponential curve
`s ↦ NormedSpace.exp (s • Q)`. -/
theorem matrixIntervalIntegral_exp_smul_mulVec (Q : Matrix S S ℝ) (a b : ℝ) (u : S → ℝ) :
    matrixIntervalIntegral (fun s ↦ NormedSpace.exp (s • Q)) a b *ᵥ u =
      ∫ s in a..b, NormedSpace.exp (s • Q) *ᵥ u := by
  have hint_mat : ∀ i j : S,
      IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • Q) i j) volume a b :=
    intervalIntegrable_apply_of_continuous (continuous_exp_smul Q) a b
  ext i
  rw [intervalIntegral_exp_smul_mulVec_apply]
  simp only [mulVec, dotProduct, matrixIntervalIntegral_apply]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint_mat i j).mul_const (u j)]
  exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_mul_const (u j) _).symm

/-- Row-sum conservation of the integrated exponential `matrixIntervalIntegral (exp (s • Q)) a b`
under zero row sums of `Q`. -/
theorem sum_matrixIntervalIntegral_exp_smul_row {Q : Matrix S S ℝ}
    (hrow : ∀ i, ∑ j, Q i j = 0) (a b : ℝ) (i : S) :
    ∑ j, matrixIntervalIntegral (fun s ↦ NormedSpace.exp (s • Q)) a b i j = b - a := by
  rw [sum_matrixIntervalIntegral_row i
    (fun j ↦ intervalIntegrable_apply_of_continuous (continuous_exp_smul Q) a b i j)]
  simp [sum_exp_smul_row_eq_one hrow]

/-- Integrated mass conservation for the Bochner interval integral
`∫ s in a..b, NormedSpace.exp (s • Q) *ᵥ u` under zero column sums of `Q`. -/
theorem sum_intervalIntegral_exp_smul_mulVec_eq {Q : Matrix S S ℝ}
    (hcol : ∀ j, ∑ i, Q i j = 0) (a b : ℝ) (u : S → ℝ) :
    ∑ i, (∫ s in a..b, NormedSpace.exp (s • Q) *ᵥ u) i = (b - a) * ∑ i, u i := by
  have hcont := continuous_exp_smul_mulVec_const Q u
  simp_rw [intervalIntegral_exp_smul_mulVec_apply]
  have hsum := intervalIntegral.integral_finsetSum (μ := volume) (s := Finset.univ)
    (f := fun (i : S) (s : ℝ) ↦ (NormedSpace.exp (s • Q) *ᵥ u) i) fun i _ ↦
      ((continuous_apply i).comp hcont).intervalIntegrable a b
  rw [← hsum]
  simp [sum_exp_smul_mulVec_eq hcol, smul_eq_mul]

/-- Integrated mass conservation for `matrixIntervalIntegral (fun s ↦ exp (s • Q)) a b *ᵥ u`
under zero column sums of `Q`. -/
theorem sum_matrixIntervalIntegral_exp_smul_mulVec_eq {Q : Matrix S S ℝ}
    (hcol : ∀ j, ∑ i, Q i j = 0) (a b : ℝ) (u : S → ℝ) :
    ∑ i, (matrixIntervalIntegral (fun s ↦ NormedSpace.exp (s • Q)) a b *ᵥ u) i =
      (b - a) * ∑ i, u i := by
  rw [matrixIntervalIntegral_exp_smul_mulVec, sum_intervalIntegral_exp_smul_mulVec_eq hcol]

/-- Integrated mass conservation for a symmetric Markov generator `Q`. -/
theorem IsMarkovGenerator.IsSymm.sum_matrixIntervalIntegral_exp_smul_mulVec_eq
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hsymm : Q.IsSymm) (a b : ℝ) (u : S → ℝ) :
    ∑ i, (matrixIntervalIntegral (fun s ↦ NormedSpace.exp (s • Q)) a b *ᵥ u) i =
      (b - a) * ∑ i, u i :=
  Matrix.sum_matrixIntervalIntegral_exp_smul_mulVec_eq
    (IsMarkovGenerator.IsSymm.col_sum hQ hsymm) a b u

/-- Bundled `C₀` contraction semigroup `t ↦ exp ((t : ℝ) • Q) *ᵥ ·` on `(S → ℝ)` (equipped with the
`L∞` supremum norm) generated by a finite-state Markov generator `Q : Matrix S S ℝ`. -/
@[expose] noncomputable def IsMarkovGenerator.contractionSemigroup {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    TauCeti.Semigroups.ContractionSemigroup (S → ℝ) where
  toFun t :=
    { toLinearMap := (NormedSpace.exp ((t : ℝ) • Q)).mulVecLin
      cont := continuous_pi fun _ ↦
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j) }
  map_zero' := by ext u i; simp
  map_add' s t := by ext u i; simp [NNReal.coe_add, exp_add_smul, mulVec_mulVec]
  continuousAt_zero' u :=
    (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      (((continuous_apply_apply i j).comp (continuous_exp_smul Q)).comp
        NNReal.continuous_coe).mul continuous_const).continuousAt
  contracting t := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa [one_mul] using norm_exp_smul_mulVec_le hQ t.coe_nonneg u

/-- Definitional expansion of `Matrix.IsMarkovGenerator.contractionSemigroup` at `t : ℝ≥0`. -/
theorem IsMarkovGenerator.contractionSemigroup_def {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (t : ℝ≥0) :
    hQ.contractionSemigroup t =
      { toLinearMap := (NormedSpace.exp ((t : ℝ) • Q)).mulVecLin
        cont := continuous_pi fun _ ↦
          continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j) } :=
  rfl

/-- Action of `IsMarkovGenerator.contractionSemigroup` at nonnegative time `t : ℝ≥0`. -/
@[simp, grind =]
theorem IsMarkovGenerator.contractionSemigroup_apply {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (t : ℝ≥0) (u : S → ℝ) :
    hQ.contractionSemigroup t u = NormedSpace.exp ((t : ℝ) • Q) *ᵥ u :=
  rfl

/-- Action of `(hQ.contractionSemigroup).realOperator t` for `t ≥ 0`. -/
theorem IsMarkovGenerator.contractionSemigroup_realOperator {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (u : S → ℝ) :
    hQ.contractionSemigroup.realOperator t u = NormedSpace.exp (t • Q) *ᵥ u := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    IsMarkovGenerator.contractionSemigroup_apply, Real.coe_toNNReal t ht]

private def mulVecCLM (A : Matrix S S ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) where
  toLinearMap := A.mulVecLin
  cont := continuous_pi fun _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma mulVecCLM_pow_apply (A : Matrix S S ℝ) (n : ℕ) (u : S → ℝ) :
    (mulVecCLM A ^ n) u = (A ^ n) *ᵥ u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
    exact mulVec_mulVec u A (A ^ n)

private lemma exp_mulVecCLM_apply (A : Matrix S S ℝ) (u : S → ℝ) :
    NormedSpace.exp (mulVecCLM A) u = NormedSpace.exp A *ᵥ u := by
  let mulU : Matrix S S ℝ →+ (S → ℝ) :=
    ⟨⟨fun M ↦ M *ᵥ u, Matrix.zero_mulVec u⟩, fun M N ↦ Matrix.add_mulVec M N u⟩
  have hcont : Continuous mulU := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const
  have hmat_exp : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hrhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • ((A ^ n) *ᵥ u))
      (NormedSpace.exp A *ᵥ u) :=
    (hmat_exp.map mulU hcont).congr_fun fun n ↦ by
      change _ = (((n.factorial : ℝ)⁻¹) • (A ^ n)) *ᵥ u; rw [smul_mulVec]
  have hlhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • ((A ^ n) *ᵥ u))
      (NormedSpace.exp (mulVecCLM A) u) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (mulVecCLM A)).mapL
      (ContinuousLinearMap.apply ℝ (S → ℝ) u)).congr_fun fun n ↦ by
      change _ = (((n.factorial : ℝ)⁻¹) • (mulVecCLM A ^ n)) u
      rw [smul_apply, mulVecCLM_pow_apply]
  exact hlhs.unique hrhs

private lemma toStronglyContinuousSemigroup_contractionSemigroup {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    hQ.contractionSemigroup.toStronglyContinuousSemigroup =
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (mulVecCLM Q) := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun u ↦
    ?_
  rw [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    IsMarkovGenerator.contractionSemigroup_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply_apply]
  have hsmul : (t : ℝ) • mulVecCLM Q = mulVecCLM ((t : ℝ) • Q) := by ext v i; simp [mulVecCLM]
  rw [hsmul, exp_mulVecCLM_apply]

/-- The generator domain of `IsMarkovGenerator.contractionSemigroup` is the whole space `⊤`. -/
@[simp] theorem IsMarkovGenerator.contractionSemigroup_domain_eq_top {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : hQ.contractionSemigroup.domain = ⊤ := by
  rw [toStronglyContinuousSemigroup_contractionSemigroup,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_domain_eq_top]

/-- The infinitesimal generator of `IsMarkovGenerator.contractionSemigroup` is `Q.mulVecLin` on the
full domain `⊤`. -/
@[simp] theorem IsMarkovGenerator.contractionSemigroup_generator {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : hQ.contractionSemigroup.generator = Q.mulVecLin.toPMap ⊤ := by
  rw [toStronglyContinuousSemigroup_contractionSemigroup,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator]
  rfl

/-- The domain of `(hQ.contractionSemigroup).generator` is the full space `⊤`. -/
theorem IsMarkovGenerator.contractionSemigroup_generator_domain_eq_top {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : hQ.contractionSemigroup.generator.domain = ⊤ := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
    hQ.contractionSemigroup_domain_eq_top]

end ExponentialSemigroupAndConservation

/-! ### 3. Canonical Finite-Difference Laplacians, Kronecker Sums, and `d`-Dimensional Lifts -/

section CanonicalLaplaciansAndKronecker

/-- Finite sums of Markov generators are Markov generators. -/
theorem isMarkovGenerator_finsetSum {S ι : Type*} [Fintype S] (s : Finset ι)
    (Q : ι → Matrix S S ℝ) (hQ : ∀ k ∈ s, (Q k).IsMarkovGenerator) :
    (∑ k ∈ s, Q k).IsMarkovGenerator := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isMarkovGenerator_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hQ a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hQ k (Finset.mem_insert_of_mem hk))

/-- The negated 1D periodic Laplacian `-(periodicLaplacian N)` is a Markov generator on `ZMod N`
for every `[NeZero N]`. -/
theorem isMarkovGenerator_neg_periodicLaplacian (N : ℕ) [NeZero N] :
    (-(periodicLaplacian N)).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.neg_apply, periodicLaplacian_apply, ite_eq_right hij.symm]
    split_ifs <;> norm_num
  · have h := congrFun (periodicLaplacian_mulVec_const N (1 : ℝ)) i
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at h
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, h, neg_zero]

/-- `-(periodicLaplacian N)` is symmetric for every `[NeZero N]`. -/
theorem isSymm_neg_periodicLaplacian (N : ℕ) [NeZero N] :
    (-(periodicLaplacian N)).IsSymm :=
  (isSymm_periodicLaplacian N).neg

/-- The Kronecker sum `kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B` of two Markov generators is a Markov
generator. -/
theorem IsMarkovGenerator.kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsMarkovGenerator) (hB : B.IsMarkovGenerator) :
    (Matrix.kroneckerSum A B).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [kroneckerSum_apply]
    refine add_nonneg ?_ ?_
    · by_cases h2 : i.2 = j.2
      · rw [ite_eq_left h2]; exact hA.offDiag fun h1 ↦ hij (Prod.ext h1 h2)
      · rw [ite_eq_right h2]
    · by_cases h1 : i.1 = j.1
      · rw [ite_eq_left h1]; exact hB.offDiag fun h2 ↦ hij (Prod.ext h1 h2)
      · rw [ite_eq_right h1]
  · have hconst : (Matrix.kroneckerSum A B *ᵥ fun _ : m × n ↦ (1 : ℝ)) i = 0 := by
      have hmul := kroneckerSum_mulVec_mul A B (fun _ : m ↦ (1 : ℝ)) (fun _ : n ↦ (1 : ℝ))
      rw [hA.mulVec_const 1, hB.mulVec_const 1] at hmul
      simpa only [one_mul, mul_one, Pi.zero_apply, zero_mul, add_zero] using congrFun hmul i
    simpa only [mulVec, dotProduct, mul_one] using hconst

/-- The 3-factor Kronecker sum `kroneckerSum3 A B C` of Markov generators is a Markov generator. -/
theorem IsMarkovGenerator.kroneckerSum3 {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {C : Matrix p p ℝ}
    (hA : A.IsMarkovGenerator) (hB : B.IsMarkovGenerator) (hC : C.IsMarkovGenerator) :
    (Matrix.kroneckerSum3 A B C).IsMarkovGenerator :=
  (hA.kroneckerSum hB).kroneckerSum hC

/-- The negated 2D periodic Laplacian `-(periodicLaplacian2D N)` is a Markov generator on
`ZMod N × ZMod N` for every `[NeZero N]`. -/
theorem isMarkovGenerator_neg_periodicLaplacian2D (N : ℕ) [NeZero N] :
    (-(periodicLaplacian2D N)).IsMarkovGenerator := by
  have heq : -(periodicLaplacian2D N) =
      Matrix.kroneckerSum (-(periodicLaplacian N)) (-(periodicLaplacian N)) := by
    ext p q
    rw [periodicLaplacian2D_eq_kroneckerSum, kroneckerSum_def]
    simp only [Matrix.neg_apply, Matrix.add_apply, kroneckerMap_apply]
    ring
  rw [heq]
  exact (isMarkovGenerator_neg_periodicLaplacian N).kroneckerSum
    (isMarkovGenerator_neg_periodicLaplacian N)

/-- `-(periodicLaplacian2D N)` is symmetric for every `[NeZero N]`. -/
theorem isSymm_neg_periodicLaplacian2D (N : ℕ) [NeZero N] :
    (-(periodicLaplacian2D N)).IsSymm :=
  (isSymm_periodicLaplacian2D N).neg

/-- The negated 1D discrete Neumann Laplacian `-(neumannLaplacian1D N)` is a Markov generator on
`Fin N` for every `N : ℕ`. -/
theorem isMarkovGenerator_neg_neumannLaplacian1D (N : ℕ) :
    (-(neumannLaplacian1D N)).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [Matrix.neg_apply, neumannLaplacian1D_apply, ite_eq_right hval]
    split_ifs <;> norm_num
  · have h := congrFun (neumannLaplacian1D_mulVec_const_eq_zero N (1 : ℝ)) i
    simp only [mulVec, dotProduct, Function.const_apply, mul_one, Pi.zero_apply] at h
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, h, neg_zero]

/-- `-(neumannLaplacian1D N)` is symmetric for every `N : ℕ`. -/
theorem isSymm_neg_neumannLaplacian1D (N : ℕ) :
    (-(neumannLaplacian1D N)).IsSymm :=
  (isSymm_neumannLaplacian1D N).neg

end CanonicalLaplaciansAndKronecker

section AxisLift

/-- Coordinate lift `I ⊗ ⋯ ⊗ B ⊗ ⋯ ⊗ I` of a 1D matrix `B : Matrix (S k) (S k) ℝ` along axis
`k : Fin d` to the `d`-dimensional Cartesian product space `∀ k : Fin d, S k`. -/
@[expose] def axisLift {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (k : Fin d) (B : Matrix (S k) (S k) ℝ) : Matrix (∀ k, S k) (∀ k, S k) ℝ :=
  Matrix.of fun x y ↦ if ∀ l, l ≠ k → x l = y l then B (x k) (y k) else 0

/-- Definitional expansion of `Matrix.axisLift`. -/
theorem axisLift_def {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (k : Fin d) (B : Matrix (S k) (S k) ℝ) :
    axisLift k B = Matrix.of fun x y ↦ if ∀ l, l ≠ k → x l = y l then B (x k) (y k) else 0 := rfl

/-- Entrywise evaluation of `Matrix.axisLift`. -/
@[simp, grind =] theorem axisLift_apply {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (k : Fin d) (B : Matrix (S k) (S k) ℝ) (x y : ∀ k, S k) :
    axisLift k B x y = if ∀ l, l ≠ k → x l = y l then B (x k) (y k) else 0 := rfl

/-- Lifting the zero matrix along axis `k` yields the zero matrix. -/
@[simp] theorem axisLift_zero {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)] (k : Fin d) :
    axisLift k (0 : Matrix (S k) (S k) ℝ) = 0 := by ext x y; simp [axisLift_apply]

/-- Additivity of `Matrix.axisLift` in the 1D matrix argument. -/
theorem axisLift_add {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)] (k : Fin d)
    (B₁ B₂ : Matrix (S k) (S k) ℝ) :
    axisLift k (B₁ + B₂) = axisLift k B₁ + axisLift k B₂ := by
  ext x y; simp only [axisLift_apply, Matrix.add_apply]; split_ifs <;> ring

/-- Negation equivariance of `Matrix.axisLift`. -/
theorem axisLift_neg {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)] (k : Fin d)
    (B : Matrix (S k) (S k) ℝ) : axisLift k (-B) = -axisLift k B := by
  ext x y; simp only [axisLift_apply, Matrix.neg_apply]; split_ifs <;> ring

/-- Scalar homogeneity of `Matrix.axisLift`. -/
theorem axisLift_smul {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)] (k : Fin d)
    (c : ℝ) (B : Matrix (S k) (S k) ℝ) : axisLift k (c • B) = c • axisLift k B := by
  ext x y; simp only [axisLift_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Transposition commutes with `Matrix.axisLift`. -/
@[simp, grind =] theorem transpose_axisLift {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (k : Fin d) (B : Matrix (S k) (S k) ℝ) : (axisLift k B)ᵀ = axisLift k Bᵀ := by
  ext x y; simp only [transpose_apply, axisLift_apply]
  by_cases h1 : ∀ l, l ≠ k → y l = x l
  · rw [ite_eq_left h1, ite_eq_left fun l hl ↦ (h1 l hl).symm]
  · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 fun l hl ↦ (h l hl).symm]

/-- Lifting a symmetric 1D matrix along axis `k` yields a symmetric matrix. -/
theorem IsSymm.axisLift {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)] {k : Fin d}
    {B : Matrix (S k) (S k) ℝ} (hB : B.IsSymm) : (axisLift k B).IsSymm := by
  rw [IsSymm, transpose_axisLift, hB.eq]

/-- Matrix-vector action of `Matrix.axisLift k B`: applies `B` along the `k`-th coordinate fiber
`z ↦ u (Function.update x k z)`. -/
theorem axisLift_mulVec {d : ℕ} {S : Fin d → Type*} [∀ k, Fintype (S k)]
    [∀ k, DecidableEq (S k)] (k : Fin d) (B : Matrix (S k) (S k) ℝ)
    (u : (∀ k, S k) → ℝ) (x : ∀ k, S k) :
    (axisLift k B *ᵥ u) x = (B *ᵥ fun z ↦ u (Function.update x k z)) (x k) := by
  simp only [mulVec, dotProduct, axisLift_apply, ite_mul, zero_mul, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun z _ ↦ Function.update x k z) (fun y _ ↦ y k) ?_ ?_ ?_ ?_ ?_
  · intro z _; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun l hlk ↦ (Function.update_of_ne hlk z x).symm⟩
  · intro _ _; exact Finset.mem_univ _
  · intro z _; exact Function.update_self k z x
  · intro y hy; ext l
    by_cases hlk : l = k
    · subst hlk; exact Function.update_self l (y l) x
    · rw [Function.update_of_ne hlk]; exact (Finset.mem_filter.mp hy).2 l hlk
  · intro z _; rw [Function.update_self]

/-- Coordinate lifts along distinct axes `k₁ ≠ k₂` commute. -/
theorem commute_axisLift {d : ℕ} {S : Fin d → Type*} [∀ k, Fintype (S k)]
    [∀ k, DecidableEq (S k)] {k₁ k₂ : Fin d} (hk : k₁ ≠ k₂)
    (B₁ : Matrix (S k₁) (S k₁) ℝ) (B₂ : Matrix (S k₂) (S k₂) ℝ) :
    Commute (axisLift k₁ B₁) (axisLift k₂ B₂) := by
  rw [Commute, SemiconjBy]
  refine Matrix.ext fun x y ↦ ?_
  have h := congrFun (show (axisLift k₁ B₁ * axisLift k₂ B₂) *ᵥ Pi.single y (1 : ℝ) =
      (axisLift k₂ B₂ * axisLift k₁ B₁) *ᵥ Pi.single y (1 : ℝ) by
    ext w
    rw [← mulVec_mulVec, ← mulVec_mulVec, axisLift_mulVec, axisLift_mulVec]
    simp_rw [axisLift_mulVec]
    simp only [mulVec, dotProduct]
    simp_rw [Function.update_of_ne hk.symm, Function.update_of_ne hk, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦ ?_
    rw [Function.update_comm hk z₁ z₂ w]; ring) x
  simpa only [mulVec_single_one, col_apply] using h

/-- Lifting a 1D Markov generator `B` along axis `k` yields a Markov generator on `∀ k, S k`. -/
theorem IsMarkovGenerator.axisLift {d : ℕ} {S : Fin d → Type*} [∀ k, Fintype (S k)]
    [∀ k, DecidableEq (S k)] (k : Fin d) {B : Matrix (S k) (S k) ℝ}
    (hB : B.IsMarkovGenerator) : (Matrix.axisLift k B).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rw [axisLift_apply]
    split_ifs with hfiber
    · refine hB.offDiag fun hxk ↦ hxy (funext fun l ↦ ?_)
      by_cases hlk : l = k
      · exact hlk ▸ hxk
      · exact hfiber l hlk
    · exact le_rfl
  · have h := axisLift_mulVec k B (fun _ ↦ (1 : ℝ)) x
    rw [hB.mulVec_const 1, Pi.zero_apply] at h
    simpa only [mulVec, dotProduct, mul_one] using h

/-- `d`-dimensional Kronecker sum `∑ k : Fin d, axisLift k (A k)` of 1D operators
`A k : Matrix (S k) (S k) ℝ` acting on the product grid `∀ k : Fin d, S k`. -/
@[expose] def axisLiftSum {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (A : ∀ k, Matrix (S k) (S k) ℝ) : Matrix (∀ k, S k) (∀ k, S k) ℝ :=
  ∑ k : Fin d, axisLift k (A k)

/-- Definitional expansion of `Matrix.axisLiftSum`. -/
theorem axisLiftSum_def {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (A : ∀ k, Matrix (S k) (S k) ℝ) : axisLiftSum A = ∑ k : Fin d, axisLift k (A k) := rfl

/-- Entrywise evaluation of `Matrix.axisLiftSum`. -/
@[simp, grind =] theorem axisLiftSum_apply {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (A : ∀ k, Matrix (S k) (S k) ℝ) (x y : ∀ k, S k) :
    axisLiftSum A x y =
      ∑ k : Fin d, if ∀ l, l ≠ k → x l = y l then A k (x k) (y k) else 0 := by
  simp [axisLiftSum_def, Matrix.sum_apply]

/-- `Matrix.axisLiftSum` of the zero family vanishes. -/
@[simp] theorem axisLiftSum_zero {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)] :
    axisLiftSum (fun k : Fin d ↦ (0 : Matrix (S k) (S k) ℝ)) = 0 := by simp [axisLiftSum_def]

/-- Additivity of `Matrix.axisLiftSum`. -/
theorem axisLiftSum_add {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (A B : ∀ k, Matrix (S k) (S k) ℝ) :
    axisLiftSum (A + B) = axisLiftSum A + axisLiftSum B := by
  simp only [axisLiftSum_def, Pi.add_apply, axisLift_add, Finset.sum_add_distrib]

/-- Negation equivariance of `Matrix.axisLiftSum`. -/
theorem axisLiftSum_neg {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (A : ∀ k, Matrix (S k) (S k) ℝ) : axisLiftSum (-A) = -axisLiftSum A := by
  simp only [axisLiftSum_def, Pi.neg_apply, axisLift_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `Matrix.axisLiftSum`: `axisLiftSum (c • A) = c • axisLiftSum A`. -/
theorem axisLiftSum_smul {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (c : ℝ) (A : ∀ k, Matrix (S k) (S k) ℝ) : axisLiftSum (c • A) = c • axisLiftSum A := by
  simp only [axisLiftSum_def, Pi.smul_apply, axisLift_smul, Finset.smul_sum]

/-- Transposition commutes with `Matrix.axisLiftSum`. -/
@[simp, grind =] theorem transpose_axisLiftSum {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    (A : ∀ k, Matrix (S k) (S k) ℝ) : (axisLiftSum A)ᵀ = axisLiftSum fun k ↦ (A k)ᵀ := by
  simp [axisLiftSum_def, transpose_sum]

/-- If every coordinate matrix `A k` is symmetric, then `axisLiftSum A` is symmetric. -/
theorem IsSymm.axisLiftSum {d : ℕ} {S : Fin d → Type*} [∀ k, DecidableEq (S k)]
    {A : ∀ k, Matrix (S k) (S k) ℝ} (hA : ∀ k, (A k).IsSymm) : (Matrix.axisLiftSum A).IsSymm := by
  refine IsSymm.ext fun x y ↦ ?_
  change (Matrix.axisLiftSum A)ᵀ x y = Matrix.axisLiftSum A x y
  rw [transpose_axisLiftSum, axisLiftSum_apply, axisLiftSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hA k).eq]

/-- Matrix-vector action of `Matrix.axisLiftSum`: sums the 1D coordinate actions across all `d`
axes. -/
theorem axisLiftSum_mulVec {d : ℕ} {S : Fin d → Type*} [∀ k, Fintype (S k)]
    [∀ k, DecidableEq (S k)] (A : ∀ k, Matrix (S k) (S k) ℝ)
    (u : (∀ k, S k) → ℝ) (x : ∀ k, S k) :
    (axisLiftSum A *ᵥ u) x =
      ∑ k : Fin d, (A k *ᵥ fun z ↦ u (Function.update x k z)) (x k) := by
  rw [axisLiftSum_def]
  have hsum : ((∑ k : Fin d, axisLift k (A k)) *ᵥ u) x =
      ∑ k : Fin d, (axisLift k (A k) *ᵥ u) x := by
    simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
  rw [hsum]; exact Finset.sum_congr rfl fun k _ ↦ axisLift_mulVec k (A k) u x

/-- If every 1D coordinate matrix `A k` is a Markov generator, then `axisLiftSum A` is a Markov
generator on `∀ k : Fin d, S k`. -/
theorem IsMarkovGenerator.axisLiftSum {d : ℕ} {S : Fin d → Type*} [∀ k, Fintype (S k)]
    [∀ k, DecidableEq (S k)] {A : ∀ k, Matrix (S k) (S k) ℝ}
    (hA : ∀ k, (A k).IsMarkovGenerator) : (Matrix.axisLiftSum A).IsMarkovGenerator :=
  isMarkovGenerator_finsetSum Finset.univ (fun k ↦ Matrix.axisLift k (A k)) fun k _ ↦
    (hA k).axisLift k

private lemma isMarkovGenerator_neg_sq_inv_smul_axisLiftSum {d : ℕ} {T : Type*}
    [Fintype T] [DecidableEq T] {L : Matrix T T ℝ} (hL : (-L).IsMarkovGenerator) (h : ℝ) :
    (-((h⁻¹ ^ 2) • axisLiftSum (fun _ : Fin d ↦ L))).IsMarkovGenerator := by
  have heq : -((h⁻¹ ^ 2) • axisLiftSum (fun _ : Fin d ↦ L)) =
      (h⁻¹ ^ 2) • axisLiftSum (fun _ : Fin d ↦ -L) := by
    rw [← smul_neg, ← axisLiftSum_neg]; rfl
  rw [heq]
  exact (IsMarkovGenerator.axisLiftSum fun _ ↦ hL).smul (sq_nonneg h⁻¹)

/-- `d`-dimensional scaled periodic finite-difference heat generator on `Fin d → ZMod N` with grid
spacing `h`: `periodicLaplacianFD d N h = -((h⁻¹ ^ 2) • axisLiftSum (fun _ ↦ periodicLaplacian N))`.
At `h = 0`, Lean's `0⁻¹ = 0` yields the zero matrix `0`, which is also a Markov generator. -/
@[expose] noncomputable def periodicLaplacianFD (d N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  -((h⁻¹ ^ 2) • axisLiftSum (fun _ : Fin d ↦ periodicLaplacian N))

/-- Definitional expansion of `Matrix.periodicLaplacianFD`. -/
theorem periodicLaplacianFD_def (d N : ℕ) [NeZero N] (h : ℝ) :
    periodicLaplacianFD d N h =
      -((h⁻¹ ^ 2) • axisLiftSum (fun _ : Fin d ↦ periodicLaplacian N)) := rfl

/-- Entrywise evaluation of `Matrix.periodicLaplacianFD`. -/
@[simp, grind =] theorem periodicLaplacianFD_apply (d N : ℕ) [NeZero N] (h : ℝ)
    (x y : Fin d → ZMod N) :
    periodicLaplacianFD d N h x y =
      -((h⁻¹ ^ 2) * ∑ k : Fin d,
        if ∀ l, l ≠ k → x l = y l then periodicLaplacian N (x k) (y k) else 0) := by
  simp [periodicLaplacianFD_def]

/-- At `h = 0`, `periodicLaplacianFD d N 0` reduces to the zero matrix. -/
@[simp] theorem periodicLaplacianFD_zero_right (d N : ℕ) [NeZero N] :
    periodicLaplacianFD d N 0 = 0 := by simp [periodicLaplacianFD_def]

/-- Centered `(2 d + 1)`-point finite-difference stencil of `Matrix.periodicLaplacianFD`:
`(Δ_h u) x = h⁻² ∑_k (u(x + e_k) + u(x - e_k) - 2 u(x))`. -/
theorem periodicLaplacianFD_mulVec (d N : ℕ) [NeZero N] (h : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) :
    (periodicLaplacianFD d N h *ᵥ u) x =
      (h⁻¹ ^ 2) * ∑ k : Fin d,
        (u (Function.update x k (x k + 1)) + u (Function.update x k (x k - 1)) - 2 * u x) := by
  rw [periodicLaplacianFD_def, neg_mulVec, smul_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    axisLiftSum_mulVec, neg_mul_eq_mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [periodicLaplacian_mulVec, Function.update_eq_self]; ring

/-- `Matrix.periodicLaplacianFD d N h` is a Markov generator for all `d, N` (`[NeZero N]`) and
`h : ℝ`. -/
theorem isMarkovGenerator_periodicLaplacianFD (d N : ℕ) [NeZero N] (h : ℝ) :
    (periodicLaplacianFD d N h).IsMarkovGenerator :=
  isMarkovGenerator_neg_sq_inv_smul_axisLiftSum (isMarkovGenerator_neg_periodicLaplacian N) h

/-- `Matrix.periodicLaplacianFD d N h` is symmetric for all `d, N` (`[NeZero N]`) and `h : ℝ`. -/
theorem isSymm_periodicLaplacianFD (d N : ℕ) [NeZero N] (h : ℝ) :
    (periodicLaplacianFD d N h).IsSymm :=
  (((IsSymm.axisLiftSum fun _ ↦ isSymm_periodicLaplacian N).smul (h⁻¹ ^ 2)).neg)

/-- `Matrix.periodicLaplacianFD d N h` is nonzero whenever `0 < d`, `2 ≤ N`, and `h ≠ 0`. -/
theorem periodicLaplacianFD_ne_zero {d N : ℕ} [NeZero N] (hd : 0 < d) (hN : 2 ≤ N)
    {h : ℝ} (hh : h ≠ 0) : periodicLaplacianFD d N h ≠ 0 := by
  intro hzero
  have hentry := congrFun (congrFun hzero 0) 0
  have h10 : (1 : ZMod N) ≠ 0 := by let _ : Fact (1 < N) := ⟨by omega⟩; exact one_ne_zero
  have hdiag : periodicLaplacian N 0 0 = 2 := by
    have h01 : (0 : ZMod N) ≠ 0 + 1 := by simpa using h10.symm
    have h0m1 : (0 : ZMod N) ≠ 0 - 1 := fun hm ↦
      h10 (by simpa using (sub_eq_iff_eq_add.mp hm.symm).symm)
    rw [periodicLaplacian_apply, ite_eq_left rfl, ite_eq_right h01, ite_eq_right h0m1]; ring
  simp only [periodicLaplacianFD_apply, Pi.zero_apply, imp_true_iff, ite_true, hdiag,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.zero_apply,
    neg_eq_zero] at hentry
  exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hh))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') two_ne_zero) hentry

/-- `d`-dimensional scaled Neumann finite-difference heat generator on `Fin d → Fin N` with grid
spacing `h`: `neumannLaplacianFD d N h = -((h⁻¹ ^ 2) • axisLiftSum (fun _ ↦ neumannLaplacian1D N))`.
At `h = 0`, this reduces to `0`, which is also a Markov generator. -/
@[expose] noncomputable def neumannLaplacianFD (d N : ℕ) (h : ℝ) :
    Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ :=
  -((h⁻¹ ^ 2) • axisLiftSum (fun _ : Fin d ↦ neumannLaplacian1D N))

/-- Definitional expansion of `Matrix.neumannLaplacianFD`. -/
theorem neumannLaplacianFD_def (d N : ℕ) (h : ℝ) :
    neumannLaplacianFD d N h =
      -((h⁻¹ ^ 2) • axisLiftSum (fun _ : Fin d ↦ neumannLaplacian1D N)) := rfl

/-- Entrywise evaluation of `Matrix.neumannLaplacianFD`. -/
@[simp, grind =] theorem neumannLaplacianFD_apply (d N : ℕ) (h : ℝ) (x y : Fin d → Fin N) :
    neumannLaplacianFD d N h x y =
      -((h⁻¹ ^ 2) * ∑ k : Fin d,
        if ∀ l, l ≠ k → x l = y l then neumannLaplacian1D N (x k) (y k) else 0) := by
  simp [neumannLaplacianFD_def]

/-- At `h = 0`, `neumannLaplacianFD d N 0` reduces to the zero matrix. -/
@[simp] theorem neumannLaplacianFD_zero_right (d N : ℕ) : neumannLaplacianFD d N 0 = 0 := by
  simp [neumannLaplacianFD_def]

/-- Matrix-vector action of `Matrix.neumannLaplacianFD` via 1D Neumann fiber stencils. -/
theorem neumannLaplacianFD_mulVec (d N : ℕ) (h : ℝ) (u : (Fin d → Fin N) → ℝ)
    (x : Fin d → Fin N) :
    (neumannLaplacianFD d N h *ᵥ u) x =
      -((h⁻¹ ^ 2) * ∑ k : Fin d,
        (neumannLaplacian1D N *ᵥ fun z ↦ u (Function.update x k z)) (x k)) := by
  rw [neumannLaplacianFD_def, neg_mulVec, smul_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    axisLiftSum_mulVec]

/-- `Matrix.neumannLaplacianFD d N h` is a Markov generator for all `d, N : ℕ` and `h : ℝ`. -/
theorem isMarkovGenerator_neumannLaplacianFD (d N : ℕ) (h : ℝ) :
    (neumannLaplacianFD d N h).IsMarkovGenerator :=
  isMarkovGenerator_neg_sq_inv_smul_axisLiftSum (isMarkovGenerator_neg_neumannLaplacian1D N) h

/-- `Matrix.neumannLaplacianFD d N h` is symmetric for all `d, N : ℕ` and `h : ℝ`. -/
theorem isSymm_neumannLaplacianFD (d N : ℕ) (h : ℝ) :
    (neumannLaplacianFD d N h).IsSymm :=
  (((IsSymm.axisLiftSum fun _ ↦ isSymm_neumannLaplacian1D N).smul (h⁻¹ ^ 2)).neg)

/-- `Matrix.neumannLaplacianFD d N h` is nonzero whenever `0 < d`, `2 ≤ N`, and `h ≠ 0`. -/
theorem neumannLaplacianFD_ne_zero {d N : ℕ} (hd : 0 < d) (hN : 2 ≤ N) {h : ℝ} (hh : h ≠ 0) :
    neumannLaplacianFD d N h ≠ 0 := by
  intro hzero
  let c : Fin d → Fin N := fun _ ↦ ⟨0, by omega⟩
  have hentry := congrFun (congrFun hzero c) c
  have hdiag : neumannLaplacian1D N ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    have hnot1 : ¬ N ≤ 1 := by omega
    rw [neumannLaplacian1D_apply]
    simp [hnot1]
  simp only [neumannLaplacianFD_apply, c, imp_true_iff, ite_true, hdiag, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Matrix.zero_apply, neg_eq_zero,
    mul_eq_zero] at hentry
  exact (hentry.resolve_left (pow_ne_zero 2 (inv_ne_zero hh)) |> Nat.cast_ne_zero.mpr hd.ne')

end AxisLift

/-! ### 4. Sharpness Counterexamples -/

section Counterexamples

/-- Sign-sharpness counterexample on `ZMod 2`: the un-negated operator `periodicLaplacian 2` fails
`Matrix.IsMarkovGenerator` (off-diagonal entry `-2 < 0`) and violates the discrete positive maximum
principle at the global maximizer `0` of `u = ![1, 0]`. -/
theorem not_isMarkovGenerator_periodicLaplacian_two :
    ¬ (periodicLaplacian 2).IsMarkovGenerator ∧
      ∃ (u : ZMod 2 → ℝ) (i₀ : ZMod 2),
        (∀ j, u j ≤ u i₀) ∧ 0 < (periodicLaplacian 2 *ᵥ u) i₀ := by
  refine ⟨fun hQ ↦ ?_, ⟨fun j ↦ if j = 0 then 1 else 0, 0, fun j ↦ ?_, ?_⟩⟩
  · have hoff := hQ.offDiag (show (0 : ZMod 2) ≠ 1 by decide)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) = 0 + 1 := by decide
    have h1m : (1 : ZMod 2) = 0 - 1 := by decide
    rw [periodicLaplacian_apply, ite_eq_right h10, ite_eq_left h11, ite_eq_left h1m] at hoff
    norm_num at hoff
  · by_cases hj : j = 0 <;> simp [hj]
  · rw [periodicLaplacian_mulVec]
    have h01 : (0 : ZMod 2) + 1 ≠ 0 := by decide
    have h0m : (0 : ZMod 2) - 1 ≠ 0 := by decide
    simp only [ite_true, h01, h0m, ite_false]; norm_num

/-- Row-sum sharpness witness on `ZMod 2`: adding a positive reaction term `+ 1` to
`-(periodicLaplacian 2)` preserves the Metzler property yet fails `Matrix.IsMarkovGenerator` and
violates `L∞` non-expansion at `t = 1` on `u ≡ 1`. -/
theorem not_isMarkovGenerator_neg_periodicLaplacian_two_add_one :
    let M : Matrix (ZMod 2) (ZMod 2) ℝ := -(periodicLaplacian 2) + 1
    M.IsMetzler ∧ ¬ M.IsMarkovGenerator ∧
      1 < (NormedSpace.exp ((1 : ℝ) • M) *ᵥ fun _ : ZMod 2 ↦ (1 : ℝ)) 0 := by
  intro M
  have hQ : (-(periodicLaplacian 2)).IsMarkovGenerator := isMarkovGenerator_neg_periodicLaplacian 2
  refine ⟨?_, fun hM ↦ ?_, ?_⟩
  · simpa [M, one_smul] using
      (isMetzler_add_smul_one_iff (-(periodicLaplacian 2)) (1 : ℝ)).mpr hQ.isMetzler
  · have hrow : ∑ j : ZMod 2, M 0 j = 1 := by
      simp only [M, Matrix.add_apply, Finset.sum_add_distrib, hQ.row_sum 0, zero_add]
      rw [Finset.sum_eq_single 0 (fun j _ hj ↦ Matrix.one_apply_ne hj.symm) (by simp)]
      exact Matrix.one_apply_eq 0
    linarith [hM.row_sum 0]
  · have hM_eq : M = -(periodicLaplacian 2) - (-1 : ℝ) • (1 : Matrix (ZMod 2) (ZMod 2) ℝ) := by
      ext i j; simp [M]
    rw [hM_eq, exp_smul_sub_smul_one, smul_mulVec, hQ.exp_smul_mulVec_const 1 1, Pi.smul_apply,
      smul_eq_mul, mul_one, neg_mul, one_mul, neg_neg]
    exact Real.one_lt_exp_iff.mpr one_pos

/-- Boundary-killing contrast on `Fin 2`: the negated 1D homogeneous Dirichlet stencil
`-(poissonTridiag 2)` is Metzler (sub-Markovian) with strictly negative boundary row sums `-1`, and
therefore is NOT a conservative `Matrix.IsMarkovGenerator`. -/
theorem not_isMarkovGenerator_neg_poissonTridiag_two :
    (-(poissonTridiag 2)).IsMetzler ∧
      (∑ j : Fin 2, (-(poissonTridiag 2)) 0 j = -1) ∧
      ¬ (-(poissonTridiag 2)).IsMarkovGenerator := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isMetzler_iff]
    intro i j hij
    have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [Matrix.neg_apply, poissonTridiag_apply, ite_eq_right hval]; split_ifs <;> norm_num
  · norm_num [Fin.sum_univ_two, poissonTridiag_apply]
  · intro hQ; have hrow := hQ.row_sum 0; norm_num [Fin.sum_univ_two, poissonTridiag_apply] at hrow

end Counterexamples

end Matrix

end
