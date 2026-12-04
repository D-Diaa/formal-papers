/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

/-!
# Weight-Balanced Network Laplacians and Consensus Contraction

This module develops spectral and contraction infrastructure for continuous-time and discrete-time
consensus over weight-balanced directed networks and symmetric simple graphs, proved under standard
Lean axioms on top of `PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh`:

1. **Weight-balanced adjacency matrices and nonlinear consensus cancellation**:
   `PaperLib.Optimization.DistributedGradientTracking.IsWeightBalanced`, `_def`/`_iff`
   characterizations, and exact zero-sum cancellation `sum_weighted_diff_eq_zero` and
   `sum_weighted_diff_real_eq_zero` for arbitrary nonlinear maps `Φ : V → E` (such as quantized
   states or gradients).
2. **Continuous-time balanced Laplacian and negative-semidefinite Rayleigh form**:
   `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian` ($L = W - D_{\mathrm{in}}$,
   whose diagonal entries reduce to $-\sum_k W_{kj}$ when $W_{jj} = 0$ and to $W_{jj} - 1$ when $W$
   is column-stochastic), column-sum conservation (`sum_balancedLaplacian_mulVec_eq_zero`),
   annihilation of constants (`balancedLaplacian_mulVec_const`), quadratic Rayleigh identity
   (`dotProduct_balancedLaplacian_mulVec_eq`), negative semidefiniteness
   (`dotProduct_balancedLaplacian_mulVec_nonpos`), nonpositivity of symmetric eigenvalues
   (`eigenvalue_balancedLaplacian_nonpos_of_isSymm`), and one-dimensional consensus nullspace on
   connected graphs (`eq_const_of_balancedLaplacian_mulVec_eq_zero_of_graph`).
3. **Weight-balanced and symmetric simple-graph discrete-time consensus contraction**:
   directed weight-balanced contraction factor
   `PaperLib.Optimization.DistributedGradientTracking.wbConsensusRate`, nonnegativity and strict
   contraction `< 1` (`wbConsensusRate_nonneg`, `wbConsensusRate_lt_one`), mean-square contraction
   `sum_sq_wbConsensusStep_sub_mean_le`, symmetric uniform bridge
   `PaperLib.Optimization.DistributedGradientTracking.graphWeightMatrix`
   (`isWeightBalanced_graphWeightMatrix`, `balancedLaplacian_graphWeightMatrix`), and sharp
   symmetric spectral contraction `sum_sq_consensusStep_sub_mean_le` governed by
   $\max((1 - w a(G))^2, (1 - w \lambda_{\max}(G))^2)$.

## Main declarations

All public declarations below live in `PaperLib.Optimization.DistributedGradientTracking`:

- `PaperLib.Optimization.DistributedGradientTracking.IsWeightBalanced`,
  `PaperLib.Optimization.DistributedGradientTracking.isWeightBalanced_def`,
  `PaperLib.Optimization.DistributedGradientTracking.isWeightBalanced_iff`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_weighted_diff_eq_zero`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_weighted_diff_real_eq_zero`.
- `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian`,
  `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian_def`,
  `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian_apply_same`,
  `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian_apply_ne`,
  `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian_apply_same_of_diag_eq_zero`,
  `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian_mulVec_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian_mulVec_apply_of_balanced`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_balancedLaplacian_mulVec_eq_zero`,
  `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian_mulVec_const`,
  `PaperLib.Optimization.DistributedGradientTracking.dotProduct_balancedLaplacian_mulVec_eq`,
  `PaperLib.Optimization.DistributedGradientTracking.dotProduct_balancedLaplacian_mulVec_nonpos`,
  `PaperLib.Optimization.DistributedGradientTracking.isSymm_balancedLaplacian`,
  `PaperLib.Optimization.DistributedGradientTracking.eigenvalue_balancedLaplacian_nonpos_of_isSymm`,
  `eq_const_of_balancedLaplacian_mulVec_eq_zero_of_graph`.
- `PaperLib.Optimization.DistributedGradientTracking.wbConsensusRate`,
  `PaperLib.Optimization.DistributedGradientTracking.wbConsensusRate_def`,
  `PaperLib.Optimization.DistributedGradientTracking.wbConsensusRate_nonneg`,
  `PaperLib.Optimization.DistributedGradientTracking.wbConsensusRate_lt_one`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_sq_wbConsensusStep_sub_mean_le`,
  `PaperLib.Optimization.DistributedGradientTracking.graphWeightMatrix`,
  `PaperLib.Optimization.DistributedGradientTracking.graphWeightMatrix_def`,
  `PaperLib.Optimization.DistributedGradientTracking.graphWeightMatrix_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.isWeightBalanced_graphWeightMatrix`,
  `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian_graphWeightMatrix`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_sq_consensusStep_sub_mean_le`,
  `PaperLib.Optimization.DistributedGradientTracking.exists_asymmetric_isWeightBalanced`,
  `PaperLib.Optimization.DistributedGradientTracking.consensusStep_top_fin_two_eq_mean`.
-/

public section

open scoped Matrix InnerProductSpace

namespace PaperLib.Optimization.DistributedGradientTracking

/-! ### 1. Weight-Balanced Adjacency Matrices and Nonlinear Consensus Cancellation -/

section WeightBalanced

/-- A nonnegative weight matrix `W : V → V → ℝ` on a finite vertex set `V` is *weight-balanced*
if every vertex has equal total outgoing weight `∑ j, W i j` and total incoming weight
`∑ j, W j i`. -/
@[expose]
def IsWeightBalanced {V : Type*} [Fintype V] (W : V → V → ℝ) : Prop :=
  (∀ i j : V, 0 ≤ W i j) ∧ ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.IsWeightBalanced`. -/
lemma isWeightBalanced_def {V : Type*} [Fintype V] (W : V → V → ℝ) :
    IsWeightBalanced W =
      ((∀ i j : V, 0 ≤ W i j) ∧ ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) :=
  rfl

/-- Characterization of `PaperLib.Optimization.DistributedGradientTracking.IsWeightBalanced`. -/
@[grind =]
lemma isWeightBalanced_iff {V : Type*} [Fintype V] (W : V → V → ℝ) :
    IsWeightBalanced W ↔
      (∀ i j : V, 0 ≤ W i j) ∧ ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i :=
  Iff.rfl

/-- Nonlinear consensus sum-conservation identity: for any balanced weight matrix `W` (with equal
row and column sums) and any vertex-indexed family `Φ : V → E` in a real vector space `E`, the
total weighted pairwise difference `∑ i, ∑ j, W i j • (Φ j - Φ i)` vanishes identically. -/
theorem sum_weighted_diff_eq_zero {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (Φ : V → E) :
    ∑ i : V, ∑ j : V, W i j • (Φ j - Φ i) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, hW i]

/-- Scalar specialization of `sum_weighted_diff_eq_zero`: for any balanced weight matrix `W` and
any function `Φ : V → ℝ`, `∑ i, ∑ j, W i j * (Φ j - Φ i) = 0`. -/
theorem sum_weighted_diff_real_eq_zero {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (Φ : V → ℝ) :
    ∑ i : V, ∑ j : V, W i j * (Φ j - Φ i) = 0 := by
  simpa only [smul_eq_mul] using sum_weighted_diff_eq_zero hW Φ

end WeightBalanced

/-! ### 2. Continuous-Time Balanced Laplacian and Negative-Semidefinite Rayleigh Form -/

section BalancedLaplacian

/-- The continuous-time balanced Laplacian `L = W - D_{\mathrm{in}}` associated with a weight
matrix `W : V → V → ℝ`, given by `L i j = W i j - ∑ k, W k j` on the diagonal and `L i j = W i j`
off the diagonal. -/
@[expose]
def balancedLaplacian {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) :
    Matrix V V ℝ :=
  fun i j ↦ if i = j then W i j - ∑ k : V, W k j else W i j

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian`. -/
lemma balancedLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) :
    balancedLaplacian W = fun i j ↦ if i = j then W i j - ∑ k : V, W k j else W i j :=
  rfl

/-- Diagonal entry of `PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian`. -/
@[simp, grind =]
lemma balancedLaplacian_apply_same {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (i : V) :
    balancedLaplacian W i i = W i i - ∑ k : V, W k i := by
  simp [balancedLaplacian]

/-- Off-diagonal entry of
`PaperLib.Optimization.DistributedGradientTracking.balancedLaplacian`. -/
@[simp, grind =]
lemma balancedLaplacian_apply_ne {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    balancedLaplacian W i j = W i j := by
  simp [balancedLaplacian, hij]

/-- Diagonal entry of `balancedLaplacian W` when `W` has zero diagonal (`∀ i, W i i = 0`). -/
lemma balancedLaplacian_apply_same_of_diag_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hdiag : ∀ i : V, W i i = 0) (i : V) :
    balancedLaplacian W i i = -∑ k : V, W k i := by
  simp [hdiag i]

/-- Coordinatewise action of `balancedLaplacian W` on a vector `y : V → ℝ`. -/
lemma balancedLaplacian_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (y : V → ℝ) (i : V) :
    (balancedLaplacian W *ᵥ y) i = ∑ j : V, W i j * y j - (∑ k : V, W k i) * y i := by
  simp only [Matrix.mulVec, dotProduct, balancedLaplacian_def]
  have hsplit : ∀ j : V,
      (if i = j then W i j - ∑ k : V, W k j else W i j) * y j =
        W i j * y j - if i = j then (∑ k : V, W k j) * y j else 0 := fun j ↦ by
    split_ifs <;> ring
  simp [hsplit]

/-- Coordinatewise action of `balancedLaplacian W` when `W` has equal row and column sums:
`(balancedLaplacian W *ᵥ y) i = ∑ j, W i j * (y j - y i)`. -/
theorem balancedLaplacian_mulVec_apply_of_balanced {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (y : V → ℝ) (i : V) :
    (balancedLaplacian W *ᵥ y) i = ∑ j : V, W i j * (y j - y i) := by
  rw [balancedLaplacian_mulVec_apply, ← hW i, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Unconditional column-sum conservation: for every weight matrix `W : V → V → ℝ` and every
vector `y : V → ℝ`, the entries of `balancedLaplacian W *ᵥ y` sum to `0`. -/
theorem sum_balancedLaplacian_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (y : V → ℝ) :
    ∑ i : V, (balancedLaplacian W *ᵥ y) i = 0 := by
  simp_rw [balancedLaplacian_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [sub_eq_zero, Finset.sum_comm]

/-- When `W` has equal row and column sums, `balancedLaplacian W` annihilates every constant
vector `fun _ ↦ c`. -/
theorem balancedLaplacian_mulVec_const {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (c : ℝ) :
    balancedLaplacian W *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [Pi.zero_apply, balancedLaplacian_mulVec_apply, ← Finset.sum_mul, hW i, sub_self]

/-- Quadratic Rayleigh form of `balancedLaplacian W`: when `W` has equal row and column sums,
`y ⬝ᵥ (balancedLaplacian W *ᵥ y) = -(1 / 2) * ∑ i, ∑ j, W i j * (y i - y j) ^ 2`. -/
theorem dotProduct_balancedLaplacian_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (y : V → ℝ) :
    y ⬝ᵥ (balancedLaplacian W *ᵥ y) =
      -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W i j * (y i - y j) ^ 2 := by
  have hlhs :
      y ⬝ᵥ (balancedLaplacian W *ᵥ y) =
        (∑ i : V, ∑ j : V, W i j * y i * y j) - ∑ i : V, (∑ k : V, W k i) * y i ^ 2 := by
    simp only [dotProduct, balancedLaplacian_mulVec_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 :
      ∑ i : V, ∑ j : V, W i j * y i ^ 2 = ∑ i : V, (∑ k : V, W k i) * y i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hW i]
  have h2 :
      ∑ i : V, ∑ j : V, W i j * y j ^ 2 = ∑ i : V, (∑ k : V, W k i) * y i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
  have hexp :
      ∑ i : V, ∑ j : V, W i j * (y i - y j) ^ 2 =
        (∑ i : V, ∑ j : V, W i j * y i ^ 2) + (∑ i : V, ∑ j : V, W i j * y j ^ 2) -
          2 * ∑ i : V, ∑ j : V, W i j * y i * y j := by
    have hterm : ∀ i j : V,
        W i j * (y i - y j) ^ 2 =
          W i j * y i ^ 2 + W i j * y j ^ 2 - 2 * (W i j * y i * y j) :=
      fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlhs, hexp, h1, h2]
  ring

/-- Negative semidefiniteness of `balancedLaplacian W` for every weight-balanced matrix `W`:
`y ⬝ᵥ (balancedLaplacian W *ᵥ y) ≤ 0` for all `y : V → ℝ`. -/
theorem dotProduct_balancedLaplacian_mulVec_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : IsWeightBalanced W) (y : V → ℝ) :
    y ⬝ᵥ (balancedLaplacian W *ᵥ y) ≤ 0 := by
  rw [dotProduct_balancedLaplacian_mulVec_eq hW.2 y]
  have hsum : 0 ≤ ∑ i : V, ∑ j : V, W i j * (y i - y j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.1 i j) (sq_nonneg _)
  linarith

/-- Symmetry of `balancedLaplacian W` when `W` is symmetric (`∀ i j, W i j = W j i`). -/
lemma isSymm_balancedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hsym : ∀ i j : V, W i j = W j i) :
    (balancedLaplacian W).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.transpose_apply, balancedLaplacian_apply_ne W hij,
      balancedLaplacian_apply_ne W (Ne.symm hij), hsym j i]

/-- Every real eigenvalue `μ` of `balancedLaplacian W` with a nonzero eigenvector `u` on a
symmetric weight-balanced network satisfies `μ ≤ 0`. -/
theorem eigenvalue_balancedLaplacian_nonpos_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : IsWeightBalanced W) (hsym : ∀ i j, W i j = W j i)
    {u : V → ℝ} (hu : u ≠ 0) {μ : ℝ} (heig : balancedLaplacian W *ᵥ u = μ • u) :
    μ ≤ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  have hu_pos : 0 < u ⬝ᵥ u :=
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hbal : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i :=
    fun i ↦ Finset.sum_congr rfl fun j _ ↦ hsym i j
  have hle : u ⬝ᵥ (balancedLaplacian W *ᵥ u) ≤ 0 := by
    rw [dotProduct_balancedLaplacian_mulVec_eq hbal u]
    have hsum : 0 ≤ ∑ i : V, ∑ j : V, W i j * (u i - u j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.1 i j) (sq_nonneg _)
    linarith
  rw [heig, dotProduct_smul, smul_eq_mul] at hle
  exact nonpos_of_mul_nonpos_left hle hu_pos

/-- One-dimensional nullspace on connected networks: if `G` is connected, `W` is weight-balanced,
and `0 < W i j` on every edge `G.Adj i j`, then every vector `y` in the kernel of
`balancedLaplacian W` is constant across all vertices. -/
theorem eq_const_of_balancedLaplacian_mulVec_eq_zero_of_graph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) {W : V → V → ℝ}
    (hW : IsWeightBalanced W) (hpos : ∀ {i j}, G.Adj i j → 0 < W i j)
    {y : V → ℝ} (hy : balancedLaplacian W *ᵥ y = 0) :
    ∀ i j : V, y i = y j := by
  have hdot : y ⬝ᵥ (balancedLaplacian W *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
  rw [dotProduct_balancedLaplacian_mulVec_eq hW.2 y] at hdot
  have hsum : ∑ i : V, ∑ j : V, W i j * (y i - y j) ^ 2 = 0 := by linarith
  have hrow : ∀ i ∈ (Finset.univ : Finset V), ∑ j : V, W i j * (y i - y j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.1 i j) (sq_nonneg _)).mp hsum
  have hterm : ∀ i j : V, W i j * (y i - y j) ^ 2 = 0 := fun i j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hW.1 i k) (sq_nonneg _)).mp (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hadj_eq : ∀ {u v : V}, G.Adj u v → y u = y v := fun {u v} hadj ↦ by
    have hmul : W u v * (y u - y v) ^ 2 = 0 := hterm u v
    rcases mul_eq_zero.mp hmul with hw0 | hsq0
    · exact absurd hw0 (hpos hadj).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  intro i j
  obtain ⟨w⟩ := hG i j
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq hadj).trans ih

end BalancedLaplacian

/-! ### 3. Weight-Balanced and Symmetric Simple-Graph Consensus Contraction -/

section SimpleGraphConsensus

/-- Directed weight-balanced consensus contraction factor
`Real.sqrt (max 0 (1 - 2 * (1 - d_max) * w_min * G.algebraicConnectivity))` on a finite simple
graph `G` with symmetrized edge-weight lower bound `w_min` and row-sum upper bound `d_max`. -/
@[expose]
noncomputable def wbConsensusRate {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w_min d_max : ℝ) : ℝ :=
  Real.sqrt (max 0 (1 - 2 * (1 - d_max) * w_min * G.algebraicConnectivity))

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.wbConsensusRate`. -/
lemma wbConsensusRate_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w_min d_max : ℝ) :
    wbConsensusRate G w_min d_max =
      Real.sqrt (max 0 (1 - 2 * (1 - d_max) * w_min * G.algebraicConnectivity)) :=
  rfl

/-- Nonnegativity of `PaperLib.Optimization.DistributedGradientTracking.wbConsensusRate`. -/
lemma wbConsensusRate_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w_min d_max : ℝ) :
    0 ≤ wbConsensusRate G w_min d_max :=
  Real.sqrt_nonneg _

/-- Strict contraction `wbConsensusRate G w_min d_max < 1` on a nontrivial connected graph when
`0 < w_min` and `d_max < 1`. -/
lemma wbConsensusRate_lt_one {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {w_min d_max : ℝ} (hw : 0 < w_min) (hd : d_max < 1) :
    wbConsensusRate G w_min d_max < 1 := by
  have ha_pos : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hG
  have _h1d : 0 < 1 - d_max := sub_pos.mpr hd
  have hprod : 0 < 2 * (1 - d_max) * w_min * G.algebraicConnectivity := by positivity
  rw [wbConsensusRate_def]
  calc Real.sqrt (max 0 (1 - 2 * (1 - d_max) * w_min * G.algebraicConnectivity))
      < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_max_left _ _) (max_lt zero_lt_one (by linarith))
    _ = 1 := Real.sqrt_one

/-- Discrete-time mean-square consensus contraction for general weight-balanced matrices `W`: if
`W` is weight-balanced with row sums bounded by `d_max ≤ 1` and symmetrized weights bounded below
by `w_min ≥ 0` along the edges of `G`, then one synchronous consensus step contracts the squared
deviation from the vertex mean by at most `wbConsensusRate G w_min d_max ^ 2`. -/
theorem sum_sq_wbConsensusStep_sub_mean_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {W : V → V → ℝ} (hW : IsWeightBalanced W)
    {w_min d_max : ℝ} (hw : 0 ≤ w_min) (hd_le : d_max ≤ 1)
    (hd : ∀ i : V, ∑ j : V, W i j ≤ d_max)
    (hsupp : ∀ i j : V, G.Adj i j → w_min ≤ (W i j + W j i) / 2) (y : V → ℝ) :
    ∑ i : V, (y i + ∑ j : V, W i j * (y j - y i) - (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
      wbConsensusRate G w_min d_max ^ 2 *
        ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2 := by
  classical
  let μ : ℝ := (∑ k : V, y k) / Fintype.card V
  let z : V → ℝ := fun v ↦ y v - μ
  have hz : ∑ v : V, z v = 0 := by
    by_cases hne : Nonempty V
    · have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp_rw [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
      rw [mul_div_cancel₀ _ hc, sub_self]
    · have : IsEmpty V := not_nonempty_iff.mp hne
      simp
  have hstep : ∀ i : V,
      y i + ∑ j : V, W i j * (y j - y i) - μ = z i + ∑ j : V, W i j * (z j - z i) := fun i ↦ by
    have hdiff : ∀ j : V, y j - y i = z j - z i := fun j ↦ by dsimp [z]; ring
    simp_rw [hdiff]
    dsimp [z]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hstep i)]
  have hcross :
      2 * ∑ i : V, z i * ∑ j : V, W i j * (z j - z i) =
        -∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2 := by
    have hpt : ∀ i j : V,
        2 * (z i * (W i j * (z j - z i))) =
          W i j * (z j ^ 2 - z i ^ 2) - W i j * (z j - z i) ^ 2 := fun i j ↦ by ring
    calc 2 * ∑ i : V, z i * ∑ j : V, W i j * (z j - z i)
          = ∑ i : V, ∑ j : V, 2 * (z i * (W i j * (z j - z i))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = (∑ i : V, ∑ j : V, W i j * (z j ^ 2 - z i ^ 2)) -
              ∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2 := by
              simp_rw [hpt, Finset.sum_sub_distrib]
        _ = -∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2 := by
              rw [sum_weighted_diff_real_eq_zero hW.2 (fun i ↦ z i ^ 2), zero_sub]
  have hcs_row : ∀ i : V,
      (∑ j : V, W i j * (z j - z i)) ^ 2 ≤ d_max * ∑ j : V, W i j * (z j - z i) ^ 2 := fun i ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun j ↦ Real.sqrt (W i j)) (fun j ↦ Real.sqrt (W i j) * (z j - z i))
    have hlhs :
        (∑ j : V, Real.sqrt (W i j) * (Real.sqrt (W i j) * (z j - z i))) =
          ∑ j : V, W i j * (z j - z i) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hW.1 i j)]
    have hrhs1 : ∑ j : V, Real.sqrt (W i j) ^ 2 = ∑ j : V, W i j :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hW.1 i j)
    have hrhs2 :
        ∑ j : V, (Real.sqrt (W i j) * (z j - z i)) ^ 2 = ∑ j : V, W i j * (z j - z i) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hW.1 i j)]
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hd i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.1 i j) (sq_nonneg _)))
  have hquad_le :
      ∑ i : V, (z i + ∑ j : V, W i j * (z j - z i)) ^ 2 ≤
        ∑ i : V, z i ^ 2 - (1 - d_max) * ∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2 := by
    have hexp :
        ∑ i : V, (z i + ∑ j : V, W i j * (z j - z i)) ^ 2 =
          ∑ i : V, z i ^ 2 + 2 * (∑ i : V, z i * ∑ j : V, W i j * (z j - z i)) +
            ∑ i : V, (∑ j : V, W i j * (z j - z i)) ^ 2 := by
      have h1 : ∀ i : V,
          (z i + ∑ j : V, W i j * (z j - z i)) ^ 2 =
            z i ^ 2 + 2 * (z i * ∑ j : V, W i j * (z j - z i)) +
              (∑ j : V, W i j * (z j - z i)) ^ 2 := fun i ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_cs :
        ∑ i : V, (∑ j : V, W i j * (z j - z i)) ^ 2 ≤
          d_max * ∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hcs_row i
    rw [hexp, hcross]
    linarith
  have hsym_dirichlet :
      2 * w_min * (G.algebraicConnectivity * ∑ i : V, z i ^ 2) ≤
        ∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2 := by
    have hswap :
        ∑ i : V, ∑ j : V, W j i * (z j - z i) ^ 2 =
          ∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        congr 1; ring
    have havg :
        ∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2 =
          ∑ i : V, ∑ j : V, ((W i j + W j i) / 2) * (z i - z j) ^ 2 := by
      have h2 :
          2 * ∑ i : V, ∑ j : V, ((W i j + W j i) / 2) * (z i - z j) ^ 2 =
            (∑ i : V, ∑ j : V, W i j * (z j - z i) ^ 2) +
              ∑ i : V, ∑ j : V, W j i * (z j - z i) ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hge :
        w_min * ∑ i : V, ∑ j : V, (if G.Adj i j then (z i - z j) ^ 2 else 0) ≤
          ∑ i : V, ∑ j : V, ((W i j + W j i) / 2) * (z i - z j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hadj
      · exact mul_le_mul_of_nonneg_right (hsupp i j hadj) (sq_nonneg _)
      · rw [mul_zero]
        exact mul_nonneg (div_nonneg (add_nonneg (hW.1 i j) (hW.1 j i)) zero_le_two) (sq_nonneg _)
    have hray := G.algebraicConnectivity_mul_sum_sq_le hz
    rw [havg]
    nlinarith
  have h1d_nn : 0 ≤ 1 - d_max := sub_nonneg.mpr hd_le
  have hmul_dir := mul_le_mul_of_nonneg_left hsym_dirichlet h1d_nn
  have hrate_sq :
      wbConsensusRate G w_min d_max ^ 2 =
        max 0 (1 - 2 * (1 - d_max) * w_min * G.algebraicConnectivity) :=
    Real.sq_sqrt (le_max_left _ _)
  have hcoef :
      1 - 2 * (1 - d_max) * w_min * G.algebraicConnectivity ≤
        wbConsensusRate G w_min d_max ^ 2 := by
    rw [hrate_sq]; exact le_max_right _ _
  have hsum_nn : 0 ≤ ∑ i : V, z i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoef_mul := mul_le_mul_of_nonneg_right hcoef hsum_nn
  change ∑ i : V, (z i + ∑ j : V, W i j * (z j - z i)) ^ 2 ≤
    wbConsensusRate G w_min d_max ^ 2 * ∑ i : V, z i ^ 2
  nlinarith

/-- Symmetric uniform-weight adjacency matrix associated with a simple graph `G` and scalar edge
weight `w : ℝ`. -/
@[expose]
def graphWeightMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℝ) :
    V → V → ℝ :=
  fun i j ↦ if G.Adj i j then w else 0

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.graphWeightMatrix`. -/
lemma graphWeightMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℝ) :
    graphWeightMatrix G w = fun i j ↦ if G.Adj i j then w else 0 :=
  rfl

/-- Pointwise evaluation of
`PaperLib.Optimization.DistributedGradientTracking.graphWeightMatrix`. -/
@[simp, grind =]
lemma graphWeightMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ℝ) (i j : V) :
    graphWeightMatrix G w i j = if G.Adj i j then w else 0 :=
  rfl

/-- For any nonnegative scalar edge weight `w ≥ 0`, `graphWeightMatrix G w` is weight-balanced. -/
theorem isWeightBalanced_graphWeightMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : ℝ} (hw : 0 ≤ w) :
    IsWeightBalanced (graphWeightMatrix G w) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ Finset.sum_congr rfl fun j _ ↦ ?_⟩
  · simp only [graphWeightMatrix_apply]
    split_ifs <;> [exact hw; exact le_rfl]
  · simp only [graphWeightMatrix_apply, G.adj_comm i j]

/-- Identification of the continuous-time balanced Laplacian of `graphWeightMatrix G w` with
`-w • G.lapMatrix ℝ`. -/
theorem balancedLaplacian_graphWeightMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℝ) :
    balancedLaplacian (graphWeightMatrix G w) = -w • G.lapMatrix ℝ := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [balancedLaplacian_apply_same, graphWeightMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (G.loopless.irrefl i), zero_sub]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (G.loopless.irrefl i), sub_zero,
      G.degree_eq_sum_if_adj (R := ℝ) i, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [graphWeightMatrix_apply, G.adj_comm k i]
    split_ifs <;> ring
  · rw [balancedLaplacian_apply_ne _ hij, graphWeightMatrix_apply]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply, zero_sub]
    split_ifs <;> ring

private lemma sq_le_max_sq_of_le {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases le_total 0 x with hx | hx
  · exact le_trans (pow_le_pow_left₀ hx hxb 2) (le_max_right _ _)
  · have h2 : (-x) ^ 2 ≤ (-a) ^ 2 := pow_le_pow_left₀ (neg_nonneg.mpr hx) (neg_le_neg hax) 2
    rw [neg_sq, neg_sq] at h2
    exact le_trans h2 (le_max_left _ _)

private lemma sum_sq_sub_mul_lapMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : ℝ} (hw : 0 ≤ w)
    {z : V → ℝ} (hz : ∑ v : V, z v = 0) :
    ∑ v : V, (z v - w * (G.lapMatrix ℝ *ᵥ z) v) ^ 2 ≤
      max ((1 - w * G.algebraicConnectivity) ^ 2) ((1 - w * G.maxLapEigenvalue) ^ 2) *
        ∑ v : V, z v ^ 2 := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ x : V, WithLp.ofLp v x = 0 := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
    simp [ones]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  set m : ℕ := Module.finrank ℝ W
  let bW : OrthonormalBasis (Fin m) ℝ W := hLW_symm.eigenvectorBasis rfl
  let lamW : Fin m → ℝ := hLW_symm.eigenvalues rfl
  have hlamW_bounds : ∀ i : Fin m,
      G.algebraicConnectivity ≤ lamW i ∧ lamW i ≤ G.maxLapEigenvalue := fun i ↦ by
    let u : V → ℝ := ⇑(bW i : EuclideanSpace ℝ V)
    have hu_sq : ∑ x : V, u x ^ 2 = 1 := by
      have hnorm : ‖(bW i : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW i : W)‖ ^ 2 = 1
        rw [bW.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [u, Real.norm_eq_abs, sq_abs] using hnorm
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_sq
    have hu_sum : ∑ x : V, u x = 0 := (hmem_W (bW i : EuclideanSpace ℝ V)).mp (bW i).2
    have hu_eig : G.lapMatrix ℝ *ᵥ u = lamW i • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis rfl i))
    exact ⟨G.algebraicConnectivity_le_of_eigenvector hu_ne hu_sum hu_eig,
      G.le_maxLapEigenvalue_of_eigenvector hu_ne hu_eig⟩
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 z
  let wx : W := ⟨x, (hmem_W x).mpr hz⟩
  let wy : W := wx - w • LW wx
  have hwy_coord : ∀ v : V,
      WithLp.ofLp (wy : EuclideanSpace ℝ V) v = z v - w * (G.lapMatrix ℝ *ᵥ z) v := fun v ↦ by
    change WithLp.ofLp (x - w • L x) v = z v - w * (G.lapMatrix ℝ *ᵥ z) v
    simp [x, L, Matrix.toLpLin_apply]
  have hLHS :
      ∑ v : V, (z v - w * (G.lapMatrix ℝ *ᵥ z) v) ^ 2 = ∑ i : Fin m, ⟪bW i, wy⟫_ℝ ^ 2 := by
    calc ∑ v : V, (z v - w * (G.lapMatrix ℝ *ᵥ z) v) ^ 2
          = ∑ v : V, ‖WithLp.ofLp (wy : EuclideanSpace ℝ V) v‖ ^ 2 := by
            simp [hwy_coord, Real.norm_eq_abs, sq_abs]
      _ = ‖(wy : EuclideanSpace ℝ V)‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
      _ = ‖wy‖ ^ 2 := rfl
      _ = ∑ i : Fin m, ‖⟪bW i, wy⟫_ℝ‖ ^ 2 := (bW.sum_sq_norm_inner_right wy).symm
      _ = ∑ i : Fin m, ⟪bW i, wy⟫_ℝ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  have hRHS : ∑ v : V, z v ^ 2 = ∑ i : Fin m, ⟪bW i, wx⟫_ℝ ^ 2 := by
    calc ∑ v : V, z v ^ 2
          = ∑ v : V, ‖WithLp.ofLp (wx : EuclideanSpace ℝ V) v‖ ^ 2 := by
            simp [wx, x, Real.norm_eq_abs, sq_abs]
      _ = ‖(wx : EuclideanSpace ℝ V)‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
      _ = ‖wx‖ ^ 2 := rfl
      _ = ∑ i : Fin m, ‖⟪bW i, wx⟫_ℝ‖ ^ 2 := (bW.sum_sq_norm_inner_right wx).symm
      _ = ∑ i : Fin m, ⟪bW i, wx⟫_ℝ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  have hinner : ∀ i : Fin m, ⟪bW i, wy⟫_ℝ = (1 - w * lamW i) * ⟪bW i, wx⟫_ℝ := fun i ↦ by
    have hLW : ⟪bW i, LW wx⟫_ℝ = lamW i * ⟪bW i, wx⟫_ℝ := by
      rw [← hLW_symm (bW i) wx, hLW_symm.apply_eigenvectorBasis rfl i, real_inner_smul_left]
      rfl
    simp only [wy, inner_sub_right, inner_smul_right, hLW]
    ring
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hinner i, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have ⟨hlo, hhi⟩ := hlamW_bounds i
  have h1 : 1 - w * G.maxLapEigenvalue ≤ 1 - w * lamW i := by
    linarith [mul_le_mul_of_nonneg_left hhi hw]
  have h2 : 1 - w * lamW i ≤ 1 - w * G.algebraicConnectivity := by
    linarith [mul_le_mul_of_nonneg_left hlo hw]
  rw [max_comm]
  exact sq_le_max_sq_of_le h1 h2

/-- Discrete-time mean-square consensus contraction on a finite simple graph `G`: for any
nonnegative step size `w ≥ 0` and any state vector `y : V → ℝ`, one synchronous Laplacian consensus
step `y ↦ y - w * L(G) y` contracts the squared deviation from the vertex mean by at most
`max ((1 - w * G.algebraicConnectivity) ^ 2) ((1 - w * G.maxLapEigenvalue) ^ 2)`. -/
theorem sum_sq_consensusStep_sub_mean_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : ℝ) (hw : 0 ≤ w) (y : V → ℝ) :
    ∑ i : V, (y i - w * (Finset.univ.filter (G.Adj i)).sum (fun j ↦ y i - y j) -
      (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
    max ((1 - w * G.algebraicConnectivity) ^ 2) ((1 - w * G.maxLapEigenvalue) ^ 2) *
      ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2 := by
  let _ := Classical.decEq V
  let μ : ℝ := (∑ k : V, y k) / Fintype.card V
  let z : V → ℝ := fun v ↦ y v - μ
  have hz : ∑ v : V, z v = 0 := by
    by_cases hne : Nonempty V
    · have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp_rw [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
      rw [mul_div_cancel₀ _ hc, sub_self]
    · have : IsEmpty V := not_nonempty_iff.mp hne
      simp
  have hstep : ∀ i : V,
      y i - w * (Finset.univ.filter (G.Adj i)).sum (fun j ↦ y i - y j) - μ =
        z i - w * (G.lapMatrix ℝ *ᵥ z) i := fun i ↦ by
    have hnb : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    have hdiff :
        (Finset.univ.filter (G.Adj i)).sum (fun j ↦ y i - y j) = (G.lapMatrix ℝ *ᵥ z) i := by
      rw [hnb, G.lapMatrix_mulVec_apply' i z]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [z]; ring
    rw [hdiff]
    dsimp [z]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hstep i)]
  exact sum_sq_sub_mul_lapMatrix_le G hw hz

/-- Nontrivial asymmetric witness: the directed $3$-cycle on `Fin 3` admits a weight-balanced
adjacency matrix `W` with `W 0 1 ≠ W 1 0`. -/
theorem exists_asymmetric_isWeightBalanced :
    ∃ W : Fin 3 → Fin 3 → ℝ, IsWeightBalanced W ∧ ∃ i j : Fin 3, W i j ≠ W j i := by
  refine ⟨fun i j : Fin 3 ↦ if j = i + 1 then 1 else 0, ⟨fun i j ↦ ?_, fun i ↦ ?_⟩,
    0, 1, by simp⟩
  · dsimp only
    split_ifs <;> norm_num
  · fin_cases i <;> simp only [Fin.sum_univ_three] <;> norm_num

/-- Nontrivial exact-contraction witness on `K₂`: with step size `w = 1 / 2`, one synchronous
Laplacian consensus step maps every state `y : Fin 2 → ℝ` to the exact vertex average. -/
theorem consensusStep_top_fin_two_eq_mean (y : Fin 2 → ℝ) (i : Fin 2) :
    y i - (1 / 2 : ℝ) * (Finset.univ.filter ((⊤ : SimpleGraph (Fin 2)).Adj i)).sum
      (fun j ↦ y i - y j) = (∑ k : Fin 2, y k) / Fintype.card (Fin 2) := by
  have h := sum_sq_consensusStep_sub_mean_le (⊤ : SimpleGraph (Fin 2)) (1 / 2) (by norm_num) y
  have hmax :
      max ((1 - (1 / 2 : ℝ) * (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity) ^ 2)
        ((1 - (1 / 2 : ℝ) * (⊤ : SimpleGraph (Fin 2)).maxLapEigenvalue) ^ 2) = 0 := by
    rw [SimpleGraph.algebraicConnectivity_top_fin_two,
      SimpleGraph.maxLapEigenvalue_top_fin_two]
    norm_num
  rw [hmax, zero_mul] at h
  have h0 :
      ∑ j : Fin 2, (y j - (1 / 2 : ℝ) *
        (Finset.univ.filter ((⊤ : SimpleGraph (Fin 2)).Adj j)).sum (fun k ↦ y j - y k) -
        (∑ k : Fin 2, y k) / Fintype.card (Fin 2)) ^ 2 = 0 :=
    le_antisymm h (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i
    (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

end SimpleGraphConsensus

end PaperLib.Optimization.DistributedGradientTracking
