/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.Defs
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.GreenBounds

import Mathlib.Algebra.Order.Chebyshev

/-!
# Scaling Base Cases and Non-Lazy Sharpness Counterexamples for $\mathrm{HK}(\beta)$

Scaling invariance and sharpness results for discrete-time reversible random walks on weighted
graphs:

* **Constant-multiple scaling invariance**:
  rescaling edge conductances by any constant scalar $c > 0$ ($\nu_{xy} = c \mu_{xy}$) leaves
  adjacency, combinatorial distance, closed balls, Markov transition probabilities $P_\mu^n$, and
  regularity predicates invariant while scaling ball volumes by $c$ and heat kernels by $c^{-1}$;
  consequently `SatisfiesHK`, `HasVolumeGrowth`, and `SatisfiesHKAlphaBeta` are identically
  invariant under global positive weight scaling.
* **Uniform laziness sharpness counterexample**:
  the non-lazy bipartite nearest-neighbor kernel
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.bipWeight` on $\mathbb{Z}$
  ($\mu_{\mathrm{bip}}(x, y) = \mathbf{1}_{\{|x - y| = 1\}}$) is an infinite connected weighted
  graph with controlled weights ($p_0 = 1/2$), linear polynomial volume growth $V(1)$, metric
  volume doubling, and the scale-invariant discrete $L^2$ Poincaré inequality
  $\mathrm{PI}(2)$—satisfying every hypothesis of Delmotte's Gaussian theorem except uniform
  laziness—yet $p_{\mu_{\mathrm{bip}}}(0, 0, 1) = 0$ forces `¬ SatisfiesHK bipWeight β` for every
  $\beta \in \mathbb{R}$.

## Main definitions

* `PaperLib.ProbabilityTheory.WeightedGraphWalk.bipWeight`: non-lazy nearest-neighbor edge
  conductance on $\mathbb{Z}$ assigning weight `1` when $|x - y| = 1$ and `0` otherwise.

## Main results

* **Constant-multiple scaling invariance**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight_smul`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isWeightedGraph_smul_iff`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphAdj_smul`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphDist_smul`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.closedBall_smul`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.volumeBall_smul`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernel_smul`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isStandardWeightedGraph_smul_iff`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow_smul`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heatKernel_smul`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.satisfiesHK_smul_iff`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeGrowth_smul_iff`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.satisfiesHKAlphaBeta_smul_iff`.
* **Non-lazy bipartite sharpness counterexample on $\mathbb{Z}$**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.bipWeight_def`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.bipWeight_self`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.bipWeight_symm`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isWeightedGraph_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphAdj_bipWeight_iff`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.connected_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphDist_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasControlledWeights_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isUniformlyLazy_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isStandardWeightedGraph_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeGrowth_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeDoubling_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasPoincareInequality_bipWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heatKernel_bipWeight_self_one`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_satisfiesHK_bipWeight`.

## References

* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math.
  Soc. **356** (2004), no. 4, 1501–1533, Theorem 1.1.
* T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*, Rev. Mat.
  Iberoam. **15** (1999), no. 1, 181–232, Theorem 1.7.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 8 & Ch. 10,
  ISBN 978-3-030-61870-4, doi:10.1007/978-3-030-61871-1.

## Tags

weighted graph, random walk, heat kernel, scaling invariance, uniform laziness, Poincaré inequality
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Positive Constant-Multiple Scaling Invariance -/

section ScalingInvariance

variable {V : Type*}

/-- Rescaling every edge weight by `c` multiplies the vertex weight by `c`. -/
theorem vertexWeight_smul (μ : V → V → ℝ) (c : ℝ) (x : V) :
    vertexWeight (fun u v ↦ c * μ u v) x = c * vertexWeight μ x := by
  rw [vertexWeight_def, vertexWeight_def, tsum_mul_left]

/-- Rescaling edge weights by `c > 0` preserves `IsWeightedGraph`. -/
theorem isWeightedGraph_smul_iff (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) :
    IsWeightedGraph (fun u v ↦ c * μ u v) ↔ IsWeightedGraph μ := by
  simp only [isWeightedGraph_iff, mul_nonneg_iff_of_pos_left hc,
    mul_right_inj' hc.ne', summable_mul_left_iff hc.ne', vertexWeight_smul,
    mul_pos_iff_of_pos_left hc]

/-- Rescaling edge weights by `c > 0` leaves the simple adjacency graph unchanged. -/
theorem graphAdj_smul (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) :
    graphAdj (fun u v ↦ c * μ u v) = graphAdj μ := by
  ext x y
  simp [graphAdj_adj_iff, mul_pos_iff_of_pos_left hc]

/-- Rescaling edge weights by `c > 0` leaves the combinatorial graph distance unchanged. -/
theorem graphDist_smul (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) (x y : V) :
    graphDist (fun u v ↦ c * μ u v) x y = graphDist μ x y := by
  rw [graphDist_def, graphDist_def, graphAdj_smul μ hc]

/-- Rescaling edge weights by `c > 0` leaves closed metric balls unchanged. -/
theorem closedBall_smul (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) (x : V) (r : ℝ) :
    closedBall (fun u v ↦ c * μ u v) x r = closedBall μ x r := by
  ext y
  simp [mem_closedBall_iff, graphDist_smul μ hc]

/-- Rescaling edge weights by `c > 0` multiplies closed ball volumes by `c`. -/
theorem volumeBall_smul (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) (x : V) (r : ℝ) :
    volumeBall (fun u v ↦ c * μ u v) x r = c * volumeBall μ x r := by
  rw [volumeBall_def, volumeBall_def, ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y ∈ closedBall μ x r
  · rw [Set.indicator_of_mem (by rwa [closedBall_smul μ hc]), Set.indicator_of_mem hy,
      vertexWeight_smul]
  · rw [Set.indicator_of_notMem (by rwa [closedBall_smul μ hc]), Set.indicator_of_notMem hy,
      mul_zero]

/-- Rescaling edge weights by a nonzero constant `c` leaves the one-step Markov kernel unchanged. -/
theorem markovKernel_smul (μ : V → V → ℝ) {c : ℝ} (hc : c ≠ 0) (x y : V) :
    markovKernel (fun u v ↦ c * μ u v) x y = markovKernel μ x y := by
  rw [markovKernel_def, markovKernel_def, vertexWeight_smul, mul_div_mul_left _ _ hc]

/-- Rescaling edge weights by `c > 0` preserves `IsStandardWeightedGraph`. -/
theorem isStandardWeightedGraph_smul_iff (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) :
    IsStandardWeightedGraph (fun u v ↦ c * μ u v) ↔ IsStandardWeightedGraph μ := by
  simp only [isStandardWeightedGraph_iff, isWeightedGraph_smul_iff μ hc, graphAdj_smul μ hc,
    hasControlledWeights_iff, isUniformlyLazy_iff, markovKernel_smul μ hc.ne']

/-- Rescaling edge weights by a nonzero constant `c` leaves all `n`-step Markov transition
probabilities unchanged. -/
theorem markovKernelPow_smul (μ : V → V → ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) (x y : V) :
    markovKernelPow (fun u v ↦ c * μ u v) n x y = markovKernelPow μ n x y := by
  induction n generalizing x y with
  | zero => simp [markovKernelPow_zero]
  | succ n ih =>
    rw [markovKernelPow_succ, markovKernelPow_succ]
    refine tsum_congr fun z ↦ ?_
    rw [ih x z, markovKernel_smul μ hc]

/-- Rescaling edge weights by a nonzero constant `c` scales the reversible heat kernel by `c⁻¹`. -/
theorem heatKernel_smul (μ : V → V → ℝ) {c : ℝ} (hc : c ≠ 0) (x y : V) (n : ℕ) :
    heatKernel (fun u v ↦ c * μ u v) x y n = c⁻¹ * heatKernel μ x y n := by
  rw [heatKernel_def, heatKernel_def, markovKernelPow_smul μ hc, vertexWeight_smul]
  by_cases hvw : vertexWeight μ y = 0
  · simp [hvw]
  · field_simp [hc, hvw]

private lemma div_mul_eq_inv_mul_div {a b c : ℝ} (hc : c ≠ 0) :
    a / (c * b) = c⁻¹ * (a / b) := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hc, hb]

/-- Rescaling edge weights by `c > 0` preserves the two-sided sub-Gaussian heat kernel estimate
`SatisfiesHK`. -/
theorem satisfiesHK_smul_iff (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) (β : ℝ) :
    SatisfiesHK (fun u v ↦ c * μ u v) β ↔ SatisfiesHK μ β := by
  have hfac : ∀ c₀ x y n, subGaussianFactor (fun u v ↦ c * μ u v) β c₀ x y n =
      subGaussianFactor μ β c₀ x y n := fun c₀ x y n ↦ by
    simp [subGaussianFactor_def, graphDist_smul μ hc]
  simp only [satisfiesHK_iff, graphDist_smul μ hc, volumeBall_smul μ hc, heatKernel_smul μ hc.ne',
    hfac, div_mul_eq_inv_mul_div hc.ne', mul_assoc,
    mul_le_mul_iff_right₀ (inv_pos.mpr hc)]

private theorem hasVolumeGrowth_smul_of (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) {α : ℝ}
    (hvg : HasVolumeGrowth μ α) : HasVolumeGrowth (fun u v ↦ c * μ u v) α := by
  rcases hvg with ⟨hα, C₁, C₂, hC₁, hC₂, hvol⟩
  refine (hasVolumeGrowth_iff _ _).mpr ⟨hα, c * C₁, c * C₂, mul_pos hc hC₁, mul_pos hc hC₂,
    fun x r hr ↦ ?_⟩
  rw [volumeBall_smul μ hc, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hvol x r hr).1 hc.le,
    mul_le_mul_of_nonneg_left (hvol x r hr).2 hc.le⟩

/-- Rescaling edge weights by `c > 0` preserves polynomial volume growth `HasVolumeGrowth`. -/
theorem hasVolumeGrowth_smul_iff (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    HasVolumeGrowth (fun u v ↦ c * μ u v) α ↔ HasVolumeGrowth μ α := by
  refine ⟨fun h ↦ ?_, hasVolumeGrowth_smul_of μ hc⟩
  have hrev := hasVolumeGrowth_smul_of (fun u v ↦ c * μ u v) (inv_pos.mpr hc) h
  have heq : (fun u v ↦ c⁻¹ * (c * μ u v)) = μ := funext fun u ↦ funext fun v ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rwa [heq] at hrev

/-- Rescaling edge weights by `c > 0` preserves `SatisfiesHKAlphaBeta`. -/
theorem satisfiesHKAlphaBeta_smul_iff (μ : V → V → ℝ) {c : ℝ} (hc : 0 < c) (α β : ℝ) :
    SatisfiesHKAlphaBeta (fun u v ↦ c * μ u v) α β ↔ SatisfiesHKAlphaBeta μ α β := by
  simp only [satisfiesHKAlphaBeta_iff, satisfiesHK_smul_iff μ hc,
    hasVolumeGrowth_smul_iff μ hc]

end ScalingInvariance

/-! ### Section 2: Sharpness Counterexample Failing Uniform Laziness (`bipWeight` on `ℤ`) -/

section BipartiteSharpness

/-- Non-lazy nearest-neighbor edge conductance on `ℤ`: `1` when `|x - y| = 1`, and `0` otherwise. -/
noncomputable def bipWeight (x y : ℤ) : ℝ := if |x - y| = 1 then 1 else 0

/-- Unfolding equation for `bipWeight`. -/
lemma bipWeight_def (x y : ℤ) : bipWeight x y = if |x - y| = 1 then 1 else 0 := by rfl

/-- Self-loop weights vanish on `(ℤ, bipWeight)`. -/
@[simp, grind =]
lemma bipWeight_self (x : ℤ) : bipWeight x x = 0 := by simp [bipWeight_def]

/-- `bipWeight` is symmetric in its two vertex arguments. -/
lemma bipWeight_symm (x y : ℤ) : bipWeight x y = bipWeight y x := by
  simp [bipWeight_def, abs_sub_comm]

private lemma bipWeight_support (x : ℤ) :
    ∀ y : ℤ, y ∉ ({x - 1, x + 1} : Finset ℤ) → bipWeight x y = 0 := by
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  rw [bipWeight_def, ite_eq_right_iff]
  intro habs
  exfalso
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp habs with h1 | h1
  · exact hy.1 (by omega)
  · exact hy.2 (by omega)

/-- Every vertex of `(ℤ, bipWeight)` has constant vertex weight `2`. -/
theorem vertexWeight_bipWeight (x : ℤ) : vertexWeight bipWeight x = 2 := by
  rw [vertexWeight_def, tsum_eq_sum (s := ({x - 1, x + 1} : Finset ℤ)) (bipWeight_support x)]
  have hne : x - 1 ∉ ({x + 1} : Finset ℤ) := by rw [Finset.mem_singleton]; omega
  rw [Finset.sum_insert hne, Finset.sum_singleton]
  have h1' : |x - (x - 1)| = 1 := by
    rw [show x - (x - 1) = (1 : ℤ) by omega, abs_one]
  have h2' : |x - (x + 1)| = 1 := by
    rw [show x - (x + 1) = (-1 : ℤ) by omega, abs_neg, abs_one]
  simp only [bipWeight_def, h1', h2', ↓reduceIte]
  norm_num

/-- `(ℤ, bipWeight)` is a weighted graph. -/
theorem isWeightedGraph_bipWeight : IsWeightedGraph bipWeight := by
  rw [isWeightedGraph_iff]
  refine ⟨fun _ _ ↦ by rw [bipWeight_def]; split_ifs <;> norm_num,
    bipWeight_symm,
    fun x ↦ summable_of_ne_finset_zero (s := {x - 1, x + 1}) (bipWeight_support x),
    fun x ↦ by rw [vertexWeight_bipWeight]; norm_num⟩

/-- Adjacency in `(ℤ, bipWeight)` characterizes unit integer steps `|x - y| = 1`. -/
lemma graphAdj_bipWeight_iff (x y : ℤ) :
    (graphAdj bipWeight).Adj x y ↔ |x - y| = 1 := by
  rw [graphAdj_adj_iff_of_symm bipWeight_symm, bipWeight_def]
  constructor
  · rintro ⟨_, hpos⟩
    split_ifs at hpos with h <;> [exact h; linarith]
  · intro habs
    refine ⟨fun heq ↦ by subst heq; simp at habs, ?_⟩
    simp only [habs, ↓reduceIte, zero_lt_one]

/-- `(ℤ, bipWeight)` is connected. -/
theorem connected_bipWeight : (graphAdj bipWeight).Connected := by
  have hstep : ∀ x : ℤ, (graphAdj bipWeight).Adj x (x + 1) := fun x ↦
    (graphAdj_bipWeight_iff x (x + 1)).mpr (by
      rw [show x - (x + 1) = (-1 : ℤ) by omega, abs_neg, abs_one])
  have hreach_nat : ∀ n : ℕ, (graphAdj bipWeight).Reachable 0 (n : ℤ) := fun n ↦ by
    induction n with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (by simpa [Nat.cast_succ] using hstep (k : ℤ)))
  have hreach_neg : ∀ n : ℕ, (graphAdj bipWeight).Reachable 0 (-(n : ℤ)) := fun n ↦ by
    induction n with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      have hadj : (graphAdj bipWeight).Adj (-(k : ℤ)) (-((k + 1 : ℕ) : ℤ)) := by
        simpa [Nat.cast_succ, neg_add, add_assoc] using (hstep (-((k + 1 : ℕ) : ℤ))).symm
      exact ih.trans hadj.reachable
  have hreach0 : ∀ x : ℤ, (graphAdj bipWeight).Reachable 0 x := fun x ↦ by
    cases Int.natAbs_eq x with
    | inl h => rw [h]; exact hreach_nat x.natAbs
    | inr h => rw [h]; exact hreach_neg x.natAbs
  exact SimpleGraph.Connected.mk fun x y ↦ (hreach0 x).symm.trans (hreach0 y)

private lemma exists_walk_bipWeight_eq :
    ∀ (n : ℕ) (x y : ℤ), (x - y).natAbs = n →
      ∃ p : (graphAdj bipWeight).Walk x y, p.length = n
  | 0, x, y, hn => by
    have hxy : x = y := by omega
    subst hxy
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | n + 1, x, y, hn => by
    let x' : ℤ := if x < y then x + 1 else x - 1
    have hadj : (graphAdj bipWeight).Adj x x' := by
      refine (graphAdj_bipWeight_iff x x').mpr ?_
      dsimp only [x']
      split_ifs
      · rw [show x - (x + 1) = (-1 : ℤ) by omega, abs_neg, abs_one]
      · rw [show x - (x - 1) = (1 : ℤ) by omega, abs_one]
    have hdist' : (x' - y).natAbs = n := by dsimp only [x']; split_ifs <;> omega
    obtain ⟨q, hq⟩ := exists_walk_bipWeight_eq n x' y hdist'
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

private lemma natAbs_le_walk_length_bipWeight {x y : ℤ}
    (p : (graphAdj bipWeight).Walk x y) : (x - y).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have hstep := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp ((graphAdj_bipWeight_iff u v).mp hadj)
    rw [SimpleGraph.Walk.length_cons]
    rcases hstep with h1 | h1 <;> omega

/-- Combinatorial graph distance on `(ℤ, bipWeight)` equals `|x - y|`. -/
theorem graphDist_bipWeight (x y : ℤ) : graphDist bipWeight x y = (x - y).natAbs := by
  obtain ⟨p, hp⟩ := exists_walk_bipWeight_eq _ x y rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm (by rw [graphDist_def, ← hp]; exact SimpleGraph.dist_le p)
    (by rw [graphDist_def, ← hq]; exact natAbs_le_walk_length_bipWeight q)

/-- `(ℤ, bipWeight)` has controlled weights with constant `2` ($p_0 = 1/2$). -/
theorem hasControlledWeights_bipWeight : HasControlledWeights bipWeight := by
  rw [hasControlledWeights_iff]
  refine ⟨2, by norm_num, fun x y hadj ↦ ?_⟩
  have habs := (graphAdj_bipWeight_iff x y).mp hadj
  simp only [markovKernel_def, bipWeight_def, habs, ↓reduceIte, vertexWeight_bipWeight]
  norm_num

/-- `(ℤ, bipWeight)` is not uniformly lazy because all self-loops vanish. -/
theorem not_isUniformlyLazy_bipWeight : ¬ IsUniformlyLazy bipWeight := fun h ↦ by
  rcases (isUniformlyLazy_iff _).mp h with ⟨c, hc, hbound⟩
  have h0 := hbound 0
  rw [markovKernel_def, bipWeight_self, zero_div] at h0
  linarith

/-- `(ℤ, bipWeight)` fails `IsStandardWeightedGraph` solely due to failure of uniform laziness. -/
theorem not_isStandardWeightedGraph_bipWeight : ¬ IsStandardWeightedGraph bipWeight :=
  fun h ↦ not_isUniformlyLazy_bipWeight h.isUniformlyLazy

private lemma finite_closedBall_bipWeight (x : ℤ) (r : ℝ) :
    (closedBall bipWeight x r).Finite :=
  finite_closedBall isWeightedGraph_bipWeight hasControlledWeights_bipWeight connected_bipWeight x r

private lemma closedBall_bipWeight_eq_Icc (x : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    (finite_closedBall_bipWeight x r).toFinset =
      Finset.Icc (x - (Nat.floor r : ℤ)) (x + (Nat.floor r : ℤ)) := by
  ext y
  rw [Set.Finite.mem_toFinset, mem_closedBall_iff, graphDist_bipWeight, Finset.mem_Icc]
  have hfloor : (x - y).natAbs ≤ Nat.floor r ↔ ((x - y).natAbs : ℝ) ≤ r :=
    Nat.le_floor_iff hr
  rw [← hfloor]
  omega

private lemma card_Icc_bipWeight (x : ℤ) (R : ℕ) :
    ((Finset.Icc (x - (R : ℤ)) (x + (R : ℤ))).card : ℝ) = 2 * (R : ℝ) + 1 := by
  rw [Int.card_Icc, ← Int.cast_natCast]
  have hnn : 0 ≤ x + (R : ℤ) + 1 - (x - (R : ℤ)) := by omega
  rw [Int.toNat_of_nonneg hnn]
  push_cast
  ring

private lemma volumeBall_bipWeight_of_nonneg (x : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    volumeBall bipWeight x r = 2 * (2 * (Nat.floor r : ℝ) + 1) := by
  rw [volumeBall_eq_sum_finset (finite_closedBall_bipWeight x r),
    closedBall_bipWeight_eq_Icc x hr]
  simp only [vertexWeight_bipWeight, Finset.sum_const, nsmul_eq_mul]
  rw [card_Icc_bipWeight x (Nat.floor r)]
  ring

/-- `(ℤ, bipWeight)` satisfies linear polynomial volume growth `HasVolumeGrowth bipWeight 1`. -/
theorem hasVolumeGrowth_bipWeight : HasVolumeGrowth bipWeight 1 := by
  rw [hasVolumeGrowth_iff]
  refine ⟨zero_lt_one, 2, 6, by norm_num, by norm_num, fun x r hr ↦ ?_⟩
  rw [volumeBall_bipWeight_of_nonneg x (le_trans zero_le_one hr), Real.rpow_one]
  have hlo : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
  have hhi : (Nat.floor r : ℝ) ≤ r := Nat.floor_le (le_trans zero_le_one hr)
  exact ⟨by linarith, by linarith⟩

/-- `(ℤ, bipWeight)` satisfies metric volume doubling `HasVolumeDoubling`. -/
theorem hasVolumeDoubling_bipWeight : HasVolumeDoubling bipWeight := by
  rw [hasVolumeDoubling_iff]
  refine ⟨6, by norm_num, fun x r hr ↦ ?_⟩
  by_cases hr1 : 1 ≤ r
  · rw [volumeBall_bipWeight_of_nonneg x (by positivity),
      volumeBall_bipWeight_of_nonneg x hr.le]
    have hlo : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
    have hhi2 : (Nat.floor (2 * r) : ℝ) ≤ 2 * r := Nat.floor_le (by positivity)
    linarith
  · push Not at hr1
    rw [volumeBall_bipWeight_of_nonneg x (by positivity),
      volumeBall_bipWeight_of_nonneg x hr.le, Nat.floor_eq_zero.mpr hr1]
    have hhi2 : (Nat.floor (2 * r) : ℝ) ≤ 2 * r := Nat.floor_le (by positivity)
    linarith

private lemma sq_sub_le_natAbs_mul_sum_Ico_bip (g : ℤ → ℝ) (a b : ℤ) :
    (g a - g b) ^ 2 ≤ ((a - b).natAbs : ℝ) *
      ∑ z ∈ Finset.Ico (min a b) (max a b), (g z - g (z + 1)) ^ 2 := by
  let lo := min a b
  let hi := max a b
  let n := (hi - lo).toNat
  have hlo_add : lo + (n : ℤ) = hi := by dsimp [lo, hi, n]; omega
  have hn_abs : n = (a - b).natAbs := by dsimp [lo, hi, n]; omega
  have hsq_eq : (g a - g b) ^ 2 = (g lo - g (lo + (n : ℤ))) ^ 2 := by
    rw [hlo_add]
    rcases le_total a b with hab | hba
    · simp [lo, hi, min_eq_left hab, max_eq_right hab]
    · simp only [lo, hi, min_eq_right hba, max_eq_left hba]; ring
  have htel : g lo - g (lo + (n : ℤ)) =
      ∑ j ∈ Finset.range n, (g (lo + (j : ℤ)) - g (lo + (j : ℤ) + 1)) := by
    simpa [Nat.cast_add, add_assoc] using
      (Finset.sum_range_sub' (fun j : ℕ ↦ g (lo + (j : ℤ))) n).symm
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
    (f := fun j : ℕ ↦ g (lo + (j : ℤ)) - g (lo + (j : ℤ) + 1))
  rw [Finset.card_range, ← htel, ← hsq_eq] at hcs
  let emb : ℕ → ℤ := fun j ↦ lo + (j : ℤ)
  have hemb_inj : Set.InjOn emb (Finset.range n) := fun _ _ _ _ h ↦ by dsimp [emb] at h; omega
  have hsub : (Finset.range n).image emb ⊆ Finset.Ico lo hi := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico]; have hj' := Finset.mem_range.mp hj; dsimp [emb, lo, hi, n] at *; omega
  have hsum_le : ∑ j ∈ Finset.range n, (g (lo + (j : ℤ)) - g (lo + (j : ℤ) + 1)) ^ 2 ≤
      ∑ z ∈ Finset.Ico lo hi, (g z - g (z + 1)) ^ 2 := by
    rw [← Finset.sum_image hemb_inj (f := fun z ↦ (g z - g (z + 1)) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  rw [← hn_abs]
  exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n))

private lemma sum_Ico_sq_le_bip_energy (f : ℤ → ℝ) (x₀ : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    let B := (finite_closedBall_bipWeight x₀ r).toFinset
    let R := Nat.floor r
    ∑ z ∈ Finset.Ico (x₀ - (R : ℤ)) (x₀ + (R : ℤ)), (f z - f (z + 1)) ^ 2 ≤
      ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2 * bipWeight u v := by
  intro B R
  have hμ := isWeightedGraph_bipWeight
  have hB_eq : B = Finset.Icc (x₀ - (R : ℤ)) (x₀ + (R : ℤ)) := closedBall_bipWeight_eq_Icc x₀ hr
  have hE_eq : ∀ z ∈ Finset.Ico (x₀ - (R : ℤ)) (x₀ + (R : ℤ)),
      z ∈ B ∧ z + 1 ∈ B ∧ bipWeight z (z + 1) = 1 := fun z hz ↦ by
    rw [Finset.mem_Ico] at hz
    refine ⟨by rw [hB_eq, Finset.mem_Icc]; omega, by rw [hB_eq, Finset.mem_Icc]; omega, ?_⟩
    have h1 : |z - (z + 1)| = 1 := by
      rw [show z - (z + 1) = (-1 : ℤ) by omega, abs_neg, abs_one]
    simp only [bipWeight_def, h1, ↓reduceIte]
  have hsub : Finset.Ico (x₀ - (R : ℤ)) (x₀ + (R : ℤ)) ⊆ B := fun z hz ↦ (hE_eq z hz).1
  have h1 : ∑ z ∈ Finset.Ico (x₀ - (R : ℤ)) (x₀ + (R : ℤ)), (f z - f (z + 1)) ^ 2 ≤
      ∑ z ∈ B, (if z + 1 ∈ B then (f z - f (z + 1)) ^ 2 * bipWeight z (z + 1) else 0) := by
    calc ∑ z ∈ Finset.Ico (x₀ - (R : ℤ)) (x₀ + (R : ℤ)), (f z - f (z + 1)) ^ 2
        = ∑ z ∈ Finset.Ico (x₀ - (R : ℤ)) (x₀ + (R : ℤ)),
            (if z + 1 ∈ B then (f z - f (z + 1)) ^ 2 * bipWeight z (z + 1) else 0) :=
          Finset.sum_congr rfl fun z hz ↦ by
            obtain ⟨_, hz1, hbw⟩ := hE_eq z hz
            simp only [hz1, ↓reduceIte, hbw, mul_one]
      _ ≤ ∑ z ∈ B, (if z + 1 ∈ B then (f z - f (z + 1)) ^ 2 * bipWeight z (z + 1) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ by
            split_ifs <;> [exact mul_nonneg (sq_nonneg _) (hμ.nonneg z (z + 1)); exact le_rfl]
  have h2 : ∑ z ∈ B, (if z + 1 ∈ B then (f z - f (z + 1)) ^ 2 * bipWeight z (z + 1) else 0) ≤
      ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2 * bipWeight u v :=
    Finset.sum_le_sum fun z _ ↦ by
      by_cases hz1 : z + 1 ∈ B
      · simp only [hz1, ↓reduceIte]
        exact Finset.single_le_sum (f := fun v ↦ (f z - f v) ^ 2 * bipWeight z v)
          (fun v _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg z v)) hz1
      · simp only [hz1, ↓reduceIte]
        exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg z v)
  exact le_trans h1 h2

private lemma pairwise_sq_le_bip_energy (f : ℤ → ℝ) (x₀ : ℤ) {r : ℝ} (hr : 0 ≤ r)
    {x y : ℤ} (hx : x ∈ (finite_closedBall_bipWeight x₀ r).toFinset)
    (hy : y ∈ (finite_closedBall_bipWeight x₀ r).toFinset) :
    (f x - f y) ^ 2 ≤
      (2 * r) * ∑ u ∈ (finite_closedBall_bipWeight x₀ r).toFinset,
        ∑ v ∈ (finite_closedBall_bipWeight x₀ r).toFinset, (f u - f v) ^ 2 * bipWeight u v := by
  let R := Nat.floor r
  have hB_eq : (finite_closedBall_bipWeight x₀ r).toFinset =
      Finset.Icc (x₀ - (R : ℤ)) (x₀ + (R : ℤ)) := closedBall_bipWeight_eq_Icc x₀ hr
  rw [hB_eq, Finset.mem_Icc] at hx hy
  have h1d := sq_sub_le_natAbs_mul_sum_Ico_bip f x y
  have hsub : Finset.Ico (min x y) (max x y) ⊆ Finset.Ico (x₀ - (R : ℤ)) (x₀ + (R : ℤ)) :=
    fun z hz ↦ by rw [Finset.mem_Ico] at hz ⊢; omega
  have hsum_le : ∑ z ∈ Finset.Ico (min x y) (max x y), (f z - f (z + 1)) ^ 2 ≤
      ∑ u ∈ (finite_closedBall_bipWeight x₀ r).toFinset,
        ∑ v ∈ (finite_closedBall_bipWeight x₀ r).toFinset, (f u - f v) ^ 2 * bipWeight u v :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
      (sum_Ico_sq_le_bip_energy f x₀ hr)
  have hdist_xy : ((x - y).natAbs : ℝ) ≤ 2 * r := by
    have hnat : (x - y).natAbs ≤ 2 * R := by omega
    have hR : (R : ℝ) ≤ r := Nat.floor_le hr
    calc ((x - y).natAbs : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 2 * (R : ℝ) := by push_cast; rfl
      _ ≤ 2 * r := by linarith
  exact le_trans h1d (mul_le_mul hdist_xy hsum_le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))

/-- `(ℤ, bipWeight)` satisfies the scale-invariant discrete $L^2$ Poincaré inequality `PI(2)`
despite lacking uniform laziness. -/
theorem hasPoincareInequality_bipWeight : HasPoincareInequality bipWeight 2 := by
  have hμ := isWeightedGraph_bipWeight
  have hcw := hasControlledWeights_bipWeight
  have hconn := connected_bipWeight
  rw [hasPoincareInequality_iff_finset hμ hcw hconn 2]
  refine ⟨18, 1, by norm_num, le_rfl, fun f x₀ r hr ↦ ?_⟩
  rw [one_mul, Real.rpow_two, sum_sq_sub_ballAvg_eq_pairwise hμ f hr.le
    (finite_closedBall hμ hcw hconn x₀ r)]
  let B := (finite_closedBall hμ hcw hconn x₀ r).toFinset
  -- Step 1: degenerate ball `0 < r < 1` reduces to `{x₀}`, so the variance vanishes.
  by_cases hr1 : r < 1
  · have hmem : ∀ z ∈ B, z = x₀ := fun z hz ↦ by
      have hd : (graphDist bipWeight x₀ z : ℝ) ≤ r :=
        (mem_closedBall_iff bipWeight x₀ z r).mp
          ((finite_closedBall hμ hcw hconn x₀ r).mem_toFinset.mp hz)
      have hd0 : graphDist bipWeight x₀ z = 0 :=
        Nat.lt_one_iff.mp (by exact_mod_cast lt_of_le_of_lt hd hr1)
      exact ((graphDist_eq_zero_iff hconn).mp hd0).symm
    have hzero : ∑ x ∈ B, ∑ y ∈ B,
        (f x - f y) ^ 2 * (vertexWeight bipWeight x * vertexWeight bipWeight y) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
        rw [hmem x hx, hmem y hy, sub_self]; ring
    rw [hzero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg u v))
  -- Step 2: for `r ≥ 1`, combine the pairwise energy bound with `|B| ≤ 3r` and `V(x₀, r) ≥ 2r`.
  · push Not at hr1
    let R := Nat.floor r
    let E : ℝ := ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2 * bipWeight u v
    have hcard : (B.card : ℝ) ≤ 3 * r := by
      change ((finite_closedBall_bipWeight x₀ r).toFinset.card : ℝ) ≤ 3 * r
      rw [closedBall_bipWeight_eq_Icc x₀ hr.le, card_Icc_bipWeight x₀ R]
      linarith [Nat.floor_le hr.le]
    have hsum_pair :
        ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 * (vertexWeight bipWeight x * vertexWeight bipWeight y) ≤
          4 * ((3 * r) ^ 2 * ((2 * r) * E)) := by
      have hvw_f : ∑ x ∈ B, ∑ y ∈ B,
            (f x - f y) ^ 2 * (vertexWeight bipWeight x * vertexWeight bipWeight y) =
          4 * ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 := by
        simp_rw [vertexWeight_bipWeight]
        have h4 : (2 : ℝ) * 2 = 4 := by norm_num
        simp_rw [h4, mul_comm _ (4 : ℝ), ← Finset.mul_sum]
      rw [hvw_f]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hinner : ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 ≤
          ∑ _x ∈ B, (B.card : ℝ) * ((2 * r) * E) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        calc ∑ y ∈ B, (f x - f y) ^ 2
            ≤ ∑ _y ∈ B, (2 * r) * E :=
              Finset.sum_le_sum fun y hy ↦ pairwise_sq_le_bip_energy f x₀ hr.le hx hy
          _ = (B.card : ℝ) * ((2 * r) * E) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← sq] at hinner
      have hE_nn : 0 ≤ E := Finset.sum_nonneg fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg u v)
      exact le_trans hinner
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity))
    have hV_lo : 2 * r ≤ volumeBall bipWeight x₀ r := by
      rw [volumeBall_bipWeight_of_nonneg x₀ hr.le]
      linarith [Nat.lt_floor_add_one r, Nat.cast_nonneg (α := ℝ) (Nat.floor r)]
    have hV_inv : (2 * volumeBall bipWeight x₀ r)⁻¹ ≤ (4 * r)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    calc (2 * volumeBall bipWeight x₀ r)⁻¹ *
          ∑ x ∈ B, ∑ y ∈ B,
            (f x - f y) ^ 2 * (vertexWeight bipWeight x * vertexWeight bipWeight y)
        ≤ (4 * r)⁻¹ * (4 * ((3 * r) ^ 2 * ((2 * r) * E))) :=
          mul_le_mul hV_inv hsum_pair (Finset.sum_nonneg fun x _ ↦
            Finset.sum_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _)
              (mul_nonneg (vertexWeight_nonneg hμ.nonneg x) (vertexWeight_nonneg hμ.nonneg y)))
            (by positivity)
      _ = 18 * r ^ 2 * E := by
          have hr_ne : r ≠ 0 := hr.ne'
          field_simp [hr_ne]
          ring

/-- One-step diagonal heat kernel vanishes on `(ℤ, bipWeight)`: `p(0, 0, 1) = 0`. -/
theorem heatKernel_bipWeight_self_one : heatKernel bipWeight 0 0 1 = 0 := by
  rw [heatKernel_def, markovKernelPow_one, markovKernel_def, bipWeight_self, zero_div, zero_div]

/-- Because `(ℤ, bipWeight)` lacks uniform laziness, it fails `SatisfiesHK bipWeight β` for every
real exponent `β`. -/
theorem not_satisfiesHK_bipWeight (β : ℝ) : ¬ SatisfiesHK bipWeight β := by
  intro hhk
  rcases hhk with ⟨hβ, c₁, c₂, _, _, hc₁, _, _, _, hbound⟩
  have hlo := (hbound 0 0 1 (by simp)).1
  rw [heatKernel_bipWeight_self_one, subGaussianFactor_self (by linarith) bipWeight c₂ 0 1,
    mul_one] at hlo
  have hVpos : 0 < volumeBall bipWeight 0 ((1 : ℝ) ^ (1 / β)) :=
    volumeBall_pos isWeightedGraph_bipWeight hasControlledWeights_bipWeight connected_bipWeight
      0 (by positivity)
  have hpos : 0 < c₁ / volumeBall bipWeight 0 ((1 : ℝ) ^ (1 / β)) := div_pos hc₁ hVpos
  linarith

end BipartiteSharpness

end PaperLib.ProbabilityTheory.WeightedGraphWalk
