module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Continuous-Time Hegselmann–Krause Bounded-Confidence Opinion Dynamics

This module develops the algebraic, graph-theoretic, and analytical foundations of the
continuous-time Hegselmann–Krause bounded-confidence opinion dynamics model
$$
  \frac{\mathrm{d}}{\mathrm{d}t} x_i(t)
  = \sum_{j : |x_i(t) - x_j(t)| < r} \bigl(x_j(t) - x_i(t)\bigr),
  \qquad i \in \{0, \dots, n - 1\},
$$
for finite populations of $n$ agents holding real opinions $x \in \mathbb{R}^n$ with confidence
threshold $r \in \mathbb{R}$:

1. **Bounded-confidence graph, neighborhood, vector field, and equilibrium set**:
   `PaperLib.Dynamics.boundedConfidenceGraph`, `PaperLib.Dynamics.boundedConfidenceNeighbors`,
   `PaperLib.Dynamics.hegselmannKrauseField`, and `PaperLib.Dynamics.hegselmannKrauseEquilibria`.
2. **Bilinear antisymmetrization, conservation, dissipation, and equilibrium characterization**:
   the subset bilinear antisymmetrization identity
   `PaperLib.Dynamics.sum_mul_sub_boundedConfidence_eq_neg_half_sum`, total-sum conservation
   `PaperLib.Dynamics.sum_hegselmannKrauseField_eq_zero`, quadratic dissipation
   `PaperLib.Dynamics.sum_self_mul_hegselmannKrauseField`, and the equivalences
   `PaperLib.Dynamics.mem_hegselmannKrauseEquilibria_iff_hegselmannKrauseField_eq_zero` and
   `PaperLib.Dynamics.mem_hegselmannKrauseEquilibria_iff_sum_sq_eq_zero`.
3. **Connected-component clusters and one-dimensional convex-hull separation**:
   walk-reachability clusters `PaperLib.Dynamics.boundedConfidenceCluster`, partition equivalence,
   intra-cluster conservation
   `PaperLib.Dynamics.sum_boundedConfidenceCluster_hegselmannKrauseField_eq_zero`,
   and one-dimensional cluster separation
   `PaperLib.Dynamics.le_sub_or_add_le_of_notMem_boundedConfidenceCluster` and
   `PaperLib.Dynamics.cluster_le_sub_or_add_le_of_notMem_boundedConfidenceCluster`.
4. **Regular Carathéodory solutions, finite-switching structure, forward cluster non-merging,
   elementary global solutions, and sharpness witnesses**:
   `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol` (regular Carathéodory solutions bundling
   forward cluster convex-hull invariance and finite switching),
   `PaperLib.Dynamics.HasFiniteHKSwitching` (piecewise-classical finite switching with forward
   cluster non-merging), conservation of total opinion, global interval trapping, persistence of
   inter-cluster separation and forward cluster non-merging
   (`PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol.boundedConfidenceCluster_subset_of_le`),
   stationary equilibrium trajectories, sub-threshold exponential consensus trajectories, two-agent
   non-boundary solutions, and hypothesis-sharpness witnesses.

## Main definitions

- `PaperLib.Dynamics.boundedConfidenceGraph`, `PaperLib.Dynamics.boundedConfidenceNeighbors`,
  `PaperLib.Dynamics.hegselmannKrauseField`, `PaperLib.Dynamics.hegselmannKrauseEquilibria`,
  `PaperLib.Dynamics.boundedConfidenceCluster`.
- `PaperLib.Dynamics.HasFiniteHKSwitching`, `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol`.
- `PaperLib.Dynamics.subThresholdConsensusTrajectory`, `PaperLib.Dynamics.boundaryEscapeTrajectory`.

## Main results

- `PaperLib.Dynamics.sum_mul_sub_boundedConfidence_eq_neg_half_sum`,
  `PaperLib.Dynamics.sum_mul_hegselmannKrauseField`,
  `PaperLib.Dynamics.sum_hegselmannKrauseField_eq_zero`,
  `PaperLib.Dynamics.sum_self_mul_hegselmannKrauseField`,
  `PaperLib.Dynamics.sum_self_mul_hegselmannKrauseField_nonpos`,
  `PaperLib.Dynamics.mem_hegselmannKrauseEquilibria_iff_hegselmannKrauseField_eq_zero`,
  `PaperLib.Dynamics.mem_hegselmannKrauseEquilibria_iff_sum_sq_eq_zero`.
- `PaperLib.Dynamics.boundedConfidenceCluster_eq_of_mem`,
  `PaperLib.Dynamics.disjoint_boundedConfidenceCluster_of_notMem`,
  `PaperLib.Dynamics.hegselmannKrauseField_eq_sum_boundedConfidenceCluster`,
  `PaperLib.Dynamics.sum_boundedConfidenceCluster_hegselmannKrauseField_eq_zero`,
  `PaperLib.Dynamics.le_sub_or_add_le_of_notMem_boundedConfidenceCluster`,
  `PaperLib.Dynamics.cluster_le_sub_or_add_le_of_notMem_boundedConfidenceCluster`.
- `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol.sum_eq_sum_initial`,
  `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol.mem_Icc_of_initial_mem_Icc`,
  `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol`
  `.le_abs_sub_of_notMem_boundedConfidenceCluster`,
  `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol.boundedConfidenceCluster_subset_of_le`.
- `PaperLib.Dynamics.isHegselmannKrauseCaratheodorySol_const_of_mem_equilibria`,
  `PaperLib.Dynamics.hasFiniteHKSwitching_const_of_mem_equilibria`,
  `PaperLib.Dynamics.isHegselmannKrauseCaratheodorySol_subThresholdConsensus`,
  `PaperLib.Dynamics.hasFiniteHKSwitching_subThresholdConsensus`,
  `PaperLib.Dynamics.exists_caratheodorySol_fin_two_of_abs_sub_ne`,
  `PaperLib.Dynamics.hegselmannKrauseField_eq_zero_of_nonpos`,
  `PaperLib.Dynamics.boundaryEscapeTrajectory_integral_and_cluster_merge`.

## References

- V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, *Continuous-Time Average-Preserving
  Opinion Dynamics with Opinion-Dependent Communications*, SIAM J. Control Optim. 48 (2010),
  5214–5240. DOI: `10.1137/090766188`.
- S. R. Etesami and T. Başar, *Game-Theoretic Analysis of the Hegselmann–Krause Model for Opinion
  Dynamics in Finite Dimensions*, IEEE Trans. Automat. Control 60 (2015), 1886–1897.
  DOI: `10.1109/TAC.2015.2394954`.
-/

public section

namespace PaperLib.Dynamics

/-! ### 1. Bounded-confidence interaction graph, neighborhood, vector field, and equilibria -/

/-- The threshold-`r` bounded-confidence interaction graph on `Fin n` associated with an opinion
profile `x : Fin n → ℝ`: two distinct agents `i ≠ j` are adjacent if and only if
`|x i - x j| < r`. -/
@[expose] def boundedConfidenceGraph {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ |x i - x j| < r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `PaperLib.Dynamics.boundedConfidenceGraph`. -/
theorem boundedConfidenceGraph_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    boundedConfidenceGraph r x =
      { Adj := fun i j ↦ i ≠ j ∧ |x i - x j| < r
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Two agents `i` and `j` are adjacent in `boundedConfidenceGraph r x` if and only if `i ≠ j`
and `|x i - x j| < r`. -/
@[simp, grind =]
theorem boundedConfidenceGraph_adj {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    (boundedConfidenceGraph r x).Adj i j ↔ i ≠ j ∧ |x i - x j| < r :=
  Iff.rfl

/-- Classical decidability of adjacency in `boundedConfidenceGraph r x`. -/
noncomputable instance instDecidableRelBoundedConfidenceGraphAdj {n : ℕ} (r : ℝ)
    (x : Fin n → ℝ) : DecidableRel (boundedConfidenceGraph r x).Adj :=
  Classical.decRel _

/-- The threshold-`r` bounded-confidence interaction neighborhood of agent `i` in profile `x`:
the finite set of all agents `j : Fin n` satisfying `|x i - x j| < r`. -/
@[expose] noncomputable def boundedConfidenceNeighbors {n : ℕ} (r : ℝ) (x : Fin n → ℝ)
    (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ |x i - x j| < r)

/-- Definitional unfolding of `PaperLib.Dynamics.boundedConfidenceNeighbors`. -/
theorem boundedConfidenceNeighbors_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    boundedConfidenceNeighbors r x i =
      Finset.univ.filter (fun j : Fin n ↦ |x i - x j| < r) :=
  rfl

/-- Agent `j` belongs to `boundedConfidenceNeighbors r x i` if and only if `|x i - x j| < r`. -/
@[simp, grind =]
theorem mem_boundedConfidenceNeighbors_iff {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    j ∈ boundedConfidenceNeighbors r x i ↔ |x i - x j| < r := by
  simp [boundedConfidenceNeighbors]

/-- Symmetry of bounded-confidence neighborhood membership. -/
theorem mem_boundedConfidenceNeighbors_comm {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    j ∈ boundedConfidenceNeighbors r x i ↔ i ∈ boundedConfidenceNeighbors r x j := by
  simp [abs_sub_comm]

/-- An agent `i` belongs to its own bounded-confidence neighborhood if and only if `0 < r`. -/
theorem self_mem_boundedConfidenceNeighbors_iff {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    i ∈ boundedConfidenceNeighbors r x i ↔ 0 < r := by
  simp

/-- The continuous-time Hegselmann–Krause bounded-confidence vector field at profile `x` and
agent `i`: `∑ j ∈ boundedConfidenceNeighbors r x i, (x j - x i)`. -/
@[expose] noncomputable def hegselmannKrauseField {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    ℝ :=
  ∑ j ∈ boundedConfidenceNeighbors r x i, (x j - x i)

/-- Definitional unfolding of `PaperLib.Dynamics.hegselmannKrauseField`. -/
theorem hegselmannKrauseField_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    hegselmannKrauseField r x =
      fun i ↦ ∑ j ∈ boundedConfidenceNeighbors r x i, (x j - x i) :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.hegselmannKrauseField` at agent `i`. -/
@[simp, grind =]
theorem hegselmannKrauseField_apply {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    hegselmannKrauseField r x i = ∑ j ∈ boundedConfidenceNeighbors r x i, (x j - x i) :=
  rfl

/-- Because the diagonal term `x i - x i` vanishes, summing over `boundedConfidenceNeighbors r x i`
coincides with summing over the graph neighborhood
`(boundedConfidenceGraph r x).neighborFinset i`. -/
theorem hegselmannKrauseField_eq_sum_neighborFinset {n : ℕ} (r : ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    hegselmannKrauseField r x i =
      ∑ j ∈ (boundedConfidenceGraph r x).neighborFinset i, (x j - x i) := by
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset, boundedConfidenceGraph_adj] at hj
    exact (mem_boundedConfidenceNeighbors_iff r x i j).mpr hj.2
  · rw [mem_boundedConfidenceNeighbors_iff] at hj
    rw [SimpleGraph.mem_neighborFinset, boundedConfidenceGraph_adj, not_and] at hnot
    have hji : j = i := Classical.not_not.mp fun hij ↦ hnot (Ne.symm hij) hj
    rw [hji, sub_self]

/-- The threshold-`r` Hegselmann–Krause equilibrium set `F_r(n)`: profiles `x : Fin n → ℝ` in
which every pair of agents either agrees (`x i = x j`) or is separated by at least `r`
(`r ≤ |x i - x j|`). -/
@[expose] def hegselmannKrauseEquilibria (r : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i j : Fin n, x i = x j ∨ r ≤ |x i - x j|}

/-- Definitional unfolding of `PaperLib.Dynamics.hegselmannKrauseEquilibria`. -/
theorem hegselmannKrauseEquilibria_def (r : ℝ) (n : ℕ) :
    hegselmannKrauseEquilibria r n =
      {x : Fin n → ℝ | ∀ i j : Fin n, x i = x j ∨ r ≤ |x i - x j|} :=
  rfl

/-- Membership in `hegselmannKrauseEquilibria r n`. -/
@[grind =]
theorem mem_hegselmannKrauseEquilibria_iff {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    x ∈ hegselmannKrauseEquilibria r n ↔ ∀ i j : Fin n, x i = x j ∨ r ≤ |x i - x j| :=
  Iff.rfl

/-! ### 2. Bilinear antisymmetrization, conservation, dissipation, and equilibria -/

/-- Bilinear antisymmetrization identity for bounded-confidence interactions restricted to an
arbitrary finite subset `S ⊆ Fin n`. -/
theorem sum_mul_sub_boundedConfidence_eq_neg_half_sum {n : ℕ} (r : ℝ) (x y : Fin n → ℝ)
    (S : Finset (Fin n)) :
    ∑ i ∈ S, y i * (∑ j ∈ S.filter (fun j ↦ |x i - x j| < r), (x j - x i)) =
      -(1 / 2 : ℝ) *
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ |x i - x j| < r), (y i - y j) * (x i - x j) := by
  classical
  have hL :
      ∑ i ∈ S, y i * (∑ j ∈ S.filter (fun j ↦ |x i - x j| < r), (x j - x i)) =
        ∑ i ∈ S, ∑ j ∈ S, if |x i - x j| < r then y i * (x j - x i) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  have hR :
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ |x i - x j| < r), (y i - y j) * (x i - x j)) =
        ∑ i ∈ S, ∑ j ∈ S, if |x i - x j| < r then (y i - y j) * (x i - x j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hL, hR]
  have hswap :
      (∑ i ∈ S, ∑ j ∈ S, if |x i - x j| < r then y i * (x j - x i) else 0) =
        ∑ i ∈ S, ∑ j ∈ S, if |x i - x j| < r then y j * (x i - x j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_sub_comm]
  have hadd :
      (∑ i ∈ S, ∑ j ∈ S, if |x i - x j| < r then y i * (x j - x i) else 0) +
        (∑ i ∈ S, ∑ j ∈ S, if |x i - x j| < r then y j * (x i - x j) else 0) =
        -(∑ i ∈ S, ∑ j ∈ S, if |x i - x j| < r then (y i - y j) * (x i - x j) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Global bilinear antisymmetrization identity for the Hegselmann–Krause vector field. -/
theorem sum_mul_hegselmannKrauseField {n : ℕ} (r : ℝ) (x y : Fin n → ℝ) :
    ∑ i : Fin n, y i * hegselmannKrauseField r x i =
      -(1 / 2 : ℝ) *
        ∑ i : Fin n, ∑ j ∈ boundedConfidenceNeighbors r x i, (y i - y j) * (x i - x j) :=
  sum_mul_sub_boundedConfidence_eq_neg_half_sum r x y Finset.univ

/-- Conservation of total sum: the sum of the Hegselmann–Krause vector field over all agents is
identically zero. -/
theorem sum_hegselmannKrauseField_eq_zero {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, hegselmannKrauseField r x i = 0 := by
  have h := sum_mul_hegselmannKrauseField r x (fun _ ↦ (1 : ℝ))
  simpa using h

/-- Quadratic dissipation identity for the Hegselmann–Krause vector field. -/
theorem sum_self_mul_hegselmannKrauseField {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, x i * hegselmannKrauseField r x i =
      -(1 / 2 : ℝ) *
        ∑ i : Fin n, ∑ j ∈ boundedConfidenceNeighbors r x i, (x i - x j) ^ 2 := by
  rw [sum_mul_hegselmannKrauseField]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Euclidean inner product of `x` with `hegselmannKrauseField r x` is nonpositive. -/
theorem sum_self_mul_hegselmannKrauseField_nonpos {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, x i * hegselmannKrauseField r x i ≤ 0 := by
  rw [sum_self_mul_hegselmannKrauseField]
  have hsum : 0 ≤ ∑ i : Fin n, ∑ j ∈ boundedConfidenceNeighbors r x i, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

/-- Characterization of Hegselmann–Krause equilibria by the vanishing of the pairwise quadratic
interaction sum. -/
theorem mem_hegselmannKrauseEquilibria_iff_sum_sq_eq_zero {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    x ∈ hegselmannKrauseEquilibria r n ↔
      (∑ i : Fin n, ∑ j ∈ boundedConfidenceNeighbors r x i, (x i - x j) ^ 2) = 0 := by
  rw [mem_hegselmannKrauseEquilibria_iff]
  constructor
  · intro hx
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [mem_boundedConfidenceNeighbors_iff] at hj
    rcases hx i j with hij | hij
    · rw [hij, sub_self, sq, mul_zero]
    · linarith
  · intro hsum i j
    rcases lt_or_ge |x i - x j| r with hij | hij
    · left
      have h0 : ∑ b ∈ boundedConfidenceNeighbors r x i, (x i - x b) ^ 2 = 0 := by
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ sq_nonneg (x a - x b))] at hsum
        exact hsum i (Finset.mem_univ i)
      have h2 : (x i - x j) ^ 2 = 0 := by
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg (x i - x b))] at h0
        exact h0 j ((mem_boundedConfidenceNeighbors_iff r x i j).mpr hij)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    · exact Or.inr hij

/-- Characterization of Hegselmann–Krause equilibria by the vanishing of the vector field:
`x ∈ hegselmannKrauseEquilibria r n ↔ hegselmannKrauseField r x = 0`. -/
theorem mem_hegselmannKrauseEquilibria_iff_hegselmannKrauseField_eq_zero {n : ℕ} (r : ℝ)
    (x : Fin n → ℝ) :
    x ∈ hegselmannKrauseEquilibria r n ↔ hegselmannKrauseField r x = 0 := by
  constructor
  · intro hx
    ext i
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [mem_boundedConfidenceNeighbors_iff] at hj
    rcases hx i j with hij | hij
    · rw [hij, sub_self]
    · linarith
  · intro hfield
    rw [mem_hegselmannKrauseEquilibria_iff_sum_sq_eq_zero]
    have hmul : ∑ i : Fin n, x i * hegselmannKrauseField r x i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : hegselmannKrauseField r x i = 0 := congrFun hfield i
      rw [hi, mul_zero]
    rw [sum_self_mul_hegselmannKrauseField] at hmul
    linarith

/-! ### 3. Connected-component clusters and one-dimensional convex-hull separation -/

/-- The connected-component cluster `C_r(x, i)` of agent `i` in profile `x`: the finite set of
agents reachable from `i` by a walk in `boundedConfidenceGraph r x`. -/
@[expose] noncomputable def boundedConfidenceCluster {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ (boundedConfidenceGraph r x).Reachable i j)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `PaperLib.Dynamics.boundedConfidenceCluster`.
For membership reasoning, prefer `PaperLib.Dynamics.mem_boundedConfidenceCluster_iff`. -/
theorem boundedConfidenceCluster_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    boundedConfidenceCluster r x i =
      @Finset.filter (Fin n) (fun j ↦ (boundedConfidenceGraph r x).Reachable i j)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Agent `j` belongs to `boundedConfidenceCluster r x i` if and only if `j` is reachable from `i`
in `boundedConfidenceGraph r x`. -/
@[simp, grind =]
theorem mem_boundedConfidenceCluster_iff {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    j ∈ boundedConfidenceCluster r x i ↔ (boundedConfidenceGraph r x).Reachable i j := by
  simp [boundedConfidenceCluster]

/-- Every agent belongs to its own cluster. -/
theorem self_mem_boundedConfidenceCluster {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    i ∈ boundedConfidenceCluster r x i := by
  simp

/-- Every cluster `boundedConfidenceCluster r x i` is nonempty. -/
theorem boundedConfidenceCluster_nonempty {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (boundedConfidenceCluster r x i).Nonempty :=
  ⟨i, self_mem_boundedConfidenceCluster r x i⟩

/-- Every cluster `boundedConfidenceCluster r x i` has positive cardinality. -/
theorem card_boundedConfidenceCluster_pos {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    0 < (boundedConfidenceCluster r x i).card :=
  Finset.card_pos.mpr (boundedConfidenceCluster_nonempty r x i)

/-- Symmetry of cluster membership. -/
theorem mem_boundedConfidenceCluster_comm {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    j ∈ boundedConfidenceCluster r x i ↔ i ∈ boundedConfidenceCluster r x j := by
  simp only [mem_boundedConfidenceCluster_iff]
  exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩

/-- Two agents in the same cluster have identical clusters. -/
theorem boundedConfidenceCluster_eq_of_mem {n : ℕ} (r : ℝ) (x : Fin n → ℝ) {i j : Fin n}
    (hj : j ∈ boundedConfidenceCluster r x i) :
    boundedConfidenceCluster r x i = boundedConfidenceCluster r x j := by
  rw [mem_boundedConfidenceCluster_iff] at hj
  ext k
  simp only [mem_boundedConfidenceCluster_iff]
  exact ⟨fun hik ↦ hj.symm.trans hik, fun hjk ↦ hj.trans hjk⟩

/-- Two agents that do not belong to the same cluster have disjoint clusters. -/
theorem disjoint_boundedConfidenceCluster_of_notMem {n : ℕ} (r : ℝ) (x : Fin n → ℝ) {i j : Fin n}
    (hj : j ∉ boundedConfidenceCluster r x i) :
    Disjoint (boundedConfidenceCluster r x i) (boundedConfidenceCluster r x j) := by
  rw [Finset.disjoint_left]
  intro k hki hkj
  apply hj
  rw [mem_boundedConfidenceCluster_iff] at hki hkj ⊢
  exact hki.trans hkj.symm

/-- Every bounded-confidence neighbor of a member of `boundedConfidenceCluster r x i` also belongs
to `boundedConfidenceCluster r x i`. -/
theorem mem_boundedConfidenceCluster_of_mem_boundedConfidenceNeighbors {n : ℕ} (r : ℝ)
    (x : Fin n → ℝ) {i j k : Fin n} (hj : j ∈ boundedConfidenceCluster r x i)
    (hk : k ∈ boundedConfidenceNeighbors r x j) :
    k ∈ boundedConfidenceCluster r x i := by
  rcases eq_or_ne j k with rfl | hjk
  · exact hj
  · rw [mem_boundedConfidenceCluster_iff] at hj ⊢
    rw [mem_boundedConfidenceNeighbors_iff] at hk
    exact hj.trans (SimpleGraph.Adj.reachable ⟨hjk, hk⟩)

/-- Any agent `j` inside `boundedConfidenceCluster r x i` and any agent `k` outside
`boundedConfidenceCluster r x i` are separated by at least `r`: `r ≤ |x j - x k|`. -/
theorem le_abs_sub_of_mem_of_notMem_boundedConfidenceCluster {n : ℕ} (r : ℝ) (x : Fin n → ℝ)
    {i j k : Fin n} (hj : j ∈ boundedConfidenceCluster r x i)
    (hk : k ∉ boundedConfidenceCluster r x i) :
    r ≤ |x j - x k| := by
  by_contra! hlt
  exact hk (mem_boundedConfidenceCluster_of_mem_boundedConfidenceNeighbors r x hj
    ((mem_boundedConfidenceNeighbors_iff r x j k).mpr hlt))

/-- For any member `j ∈ boundedConfidenceCluster r x i`, the Hegselmann–Krause vector field at `j`
depends only on agents within `boundedConfidenceCluster r x i`. -/
theorem hegselmannKrauseField_eq_sum_boundedConfidenceCluster {n : ℕ} (r : ℝ) (x : Fin n → ℝ)
    {i j : Fin n} (hj : j ∈ boundedConfidenceCluster r x i) :
    hegselmannKrauseField r x j =
      ∑ k ∈ (boundedConfidenceCluster r x i).filter (fun k ↦ |x j - x k| < r), (x k - x j) := by
  have hEq :
      boundedConfidenceNeighbors r x j =
        (boundedConfidenceCluster r x i).filter (fun k ↦ |x j - x k| < r) := by
    ext k
    simp only [mem_boundedConfidenceNeighbors_iff, Finset.mem_filter]
    exact ⟨fun hk ↦ ⟨mem_boundedConfidenceCluster_of_mem_boundedConfidenceNeighbors r x hj
      ((mem_boundedConfidenceNeighbors_iff r x j k).mpr hk), hk⟩, fun hk ↦ hk.2⟩
  rw [hegselmannKrauseField_apply, hEq]

/-- Intra-cluster bilinear antisymmetrization identity on `boundedConfidenceCluster r x i`. -/
theorem sum_boundedConfidenceCluster_mul_hegselmannKrauseField {n : ℕ} (r : ℝ)
    (x y : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ boundedConfidenceCluster r x i, y j * hegselmannKrauseField r x j =
      -(1 / 2 : ℝ) *
        ∑ j ∈ boundedConfidenceCluster r x i,
          ∑ k ∈ boundedConfidenceNeighbors r x j, (y j - y k) * (x j - x k) := by
  have hL :
      ∑ j ∈ boundedConfidenceCluster r x i, y j * hegselmannKrauseField r x j =
        ∑ j ∈ boundedConfidenceCluster r x i,
          y j * (∑ k ∈ (boundedConfidenceCluster r x i).filter (fun k ↦ |x j - x k| < r),
            (x k - x j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hegselmannKrauseField_eq_sum_boundedConfidenceCluster r x hj]
  have hR :
      (∑ j ∈ boundedConfidenceCluster r x i,
        ∑ k ∈ boundedConfidenceNeighbors r x j, (y j - y k) * (x j - x k)) =
        ∑ j ∈ boundedConfidenceCluster r x i,
          ∑ k ∈ (boundedConfidenceCluster r x i).filter (fun k ↦ |x j - x k| < r),
            (y j - y k) * (x j - x k) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hEq :
        boundedConfidenceNeighbors r x j =
          (boundedConfidenceCluster r x i).filter (fun k ↦ |x j - x k| < r) := by
      ext k
      simp only [mem_boundedConfidenceNeighbors_iff, Finset.mem_filter]
      exact ⟨fun hk ↦ ⟨mem_boundedConfidenceCluster_of_mem_boundedConfidenceNeighbors r x hj
        ((mem_boundedConfidenceNeighbors_iff r x j k).mpr hk), hk⟩, fun hk ↦ hk.2⟩
    rw [hEq]
  rw [hL, hR, sum_mul_sub_boundedConfidence_eq_neg_half_sum]

/-- Intra-cluster sum conservation: the sum of the Hegselmann–Krause vector field over any single
connected-component cluster vanishes. -/
theorem sum_boundedConfidenceCluster_hegselmannKrauseField_eq_zero {n : ℕ} (r : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ boundedConfidenceCluster r x i, hegselmannKrauseField r x j = 0 := by
  have h := sum_boundedConfidenceCluster_mul_hegselmannKrauseField r x (fun _ ↦ (1 : ℝ)) i
  simpa using h

private theorem walk_le_sub_of_notMem_boundedConfidenceCluster {n : ℕ} {r : ℝ}
    {x : Fin n → ℝ} {i j : Fin n} (hr : 0 < r)
    (hj : j ∉ boundedConfidenceCluster r x i) {u v : Fin n}
    (w : (boundedConfidenceGraph r x).Walk u v)
    (hu : u ∈ boundedConfidenceCluster r x i) (hju : x j ≤ x u - r) :
    x j ≤ x v - r := by
  induction w with
  | nil => exact hju
  | @cons u w_mid v hadj _ ih =>
    have hw_mid : w_mid ∈ boundedConfidenceCluster r x i := by
      rw [mem_boundedConfidenceCluster_iff] at hu ⊢
      exact hu.trans hadj.reachable
    have hsep : r ≤ |x w_mid - x j| :=
      le_abs_sub_of_mem_of_notMem_boundedConfidenceCluster r x hw_mid hj
    have hadj_lt : |x u - x w_mid| < r := ((boundedConfidenceGraph_adj r x u w_mid).mp hadj).2
    have h1 : x u - x w_mid < r := lt_of_le_of_lt (le_abs_self _) hadj_lt
    have hpos : 0 < x w_mid - x j := by linarith [hju, h1]
    have h3 : x j ≤ x w_mid - r := by
      rcases le_abs.mp hsep with hle | hle
      · linarith [hle]
      · exact absurd hpos (not_lt.mpr (by linarith [hle, hr]))
    exact ih hw_mid h3

private theorem walk_add_le_of_notMem_boundedConfidenceCluster {n : ℕ} {r : ℝ}
    {x : Fin n → ℝ} {i j : Fin n} (hr : 0 < r)
    (hj : j ∉ boundedConfidenceCluster r x i) {u v : Fin n}
    (w : (boundedConfidenceGraph r x).Walk u v)
    (hu : u ∈ boundedConfidenceCluster r x i) (hju : x u + r ≤ x j) :
    x v + r ≤ x j := by
  induction w with
  | nil => exact hju
  | @cons u w_mid v hadj _ ih =>
    have hw_mid : w_mid ∈ boundedConfidenceCluster r x i := by
      rw [mem_boundedConfidenceCluster_iff] at hu ⊢
      exact hu.trans hadj.reachable
    have hsep : r ≤ |x w_mid - x j| :=
      le_abs_sub_of_mem_of_notMem_boundedConfidenceCluster r x hw_mid hj
    have hadj_lt : |x u - x w_mid| < r := ((boundedConfidenceGraph_adj r x u w_mid).mp hadj).2
    have h1 : x w_mid - x u < r := by
      have hle : x w_mid - x u ≤ |x w_mid - x u| := le_abs_self _
      rw [abs_sub_comm] at hle
      exact lt_of_le_of_lt hle hadj_lt
    have hneg : x w_mid - x j < 0 := by linarith [hju, h1]
    have h3 : x w_mid + r ≤ x j := by
      rcases le_abs.mp hsep with hle | hle
      · exact absurd hneg (not_lt.mpr (by linarith [hle, hr]))
      · linarith [hle]
    exact ih hw_mid h3

/-- One-dimensional convex-hull separation of an external agent from a cluster: if `0 < r` and
`j ∉ boundedConfidenceCluster r x i`, then either `x j ≤ x k - r` for all
`k ∈ boundedConfidenceCluster r x i` or `x k + r ≤ x j` for all
`k ∈ boundedConfidenceCluster r x i`. -/
theorem le_sub_or_add_le_of_notMem_boundedConfidenceCluster {n : ℕ} {r : ℝ} (hr : 0 < r)
    (x : Fin n → ℝ) {i j : Fin n} (hj : j ∉ boundedConfidenceCluster r x i) :
    (∀ k ∈ boundedConfidenceCluster r x i, x j ≤ x k - r) ∨
      (∀ k ∈ boundedConfidenceCluster r x i, x k + r ≤ x j) := by
  have hsep : r ≤ |x i - x j| :=
    le_abs_sub_of_mem_of_notMem_boundedConfidenceCluster r x
      (self_mem_boundedConfidenceCluster r x i) hj
  rcases le_or_gt 0 (x i - x j) with hpos | hneg
  · left
    have habs : |x i - x j| = x i - x j := abs_of_nonneg hpos
    have hji : x j ≤ x i - r := by linarith
    intro k hk
    rw [mem_boundedConfidenceCluster_iff] at hk
    rcases hk with ⟨w⟩
    exact walk_le_sub_of_notMem_boundedConfidenceCluster hr hj w
      (self_mem_boundedConfidenceCluster r x i) hji
  · right
    have habs : |x i - x j| = -(x i - x j) := abs_of_neg hneg
    have hij : x i + r ≤ x j := by linarith
    intro k hk
    rw [mem_boundedConfidenceCluster_iff] at hk
    rcases hk with ⟨w⟩
    exact walk_add_le_of_notMem_boundedConfidenceCluster hr hj w
      (self_mem_boundedConfidenceCluster r x i) hij

/-- One-dimensional convex-hull separation of distinct clusters: if `0 < r` and
`j ∉ boundedConfidenceCluster r x i`, then the entire cluster `boundedConfidenceCluster r x j`
lies either strictly to the left of `boundedConfidenceCluster r x i` by at least `r` or strictly
to the right of `boundedConfidenceCluster r x i` by at least `r`. -/
theorem cluster_le_sub_or_add_le_of_notMem_boundedConfidenceCluster {n : ℕ} {r : ℝ}
    (hr : 0 < r) (x : Fin n → ℝ) {i j : Fin n}
    (hj : j ∉ boundedConfidenceCluster r x i) :
    (∀ l ∈ boundedConfidenceCluster r x j,
        ∀ k ∈ boundedConfidenceCluster r x i, x l ≤ x k - r) ∨
      (∀ l ∈ boundedConfidenceCluster r x j,
        ∀ k ∈ boundedConfidenceCluster r x i, x k + r ≤ x l) := by
  rcases le_sub_or_add_le_of_notMem_boundedConfidenceCluster hr x hj with hleft | hright
  · left
    intro l hl k hk
    have hkj : k ∉ boundedConfidenceCluster r x j :=
      Finset.disjoint_left.mp (disjoint_boundedConfidenceCluster_of_notMem r x hj) hk
    have hjk : x j + r ≤ x k := by linarith [hleft k hk]
    rw [mem_boundedConfidenceCluster_iff] at hl
    rcases hl with ⟨w⟩
    have hlk : x l + r ≤ x k :=
      walk_add_le_of_notMem_boundedConfidenceCluster hr hkj w
        (self_mem_boundedConfidenceCluster r x j) hjk
    linarith
  · right
    intro l hl k hk
    have hkj : k ∉ boundedConfidenceCluster r x j :=
      Finset.disjoint_left.mp (disjoint_boundedConfidenceCluster_of_notMem r x hj) hk
    have hjk : x k ≤ x j - r := by linarith [hright k hk]
    rw [mem_boundedConfidenceCluster_iff] at hl
    rcases hl with ⟨w⟩
    have hlk : x k ≤ x l - r :=
      walk_le_sub_of_notMem_boundedConfidenceCluster hr hkj w
        (self_mem_boundedConfidenceCluster r x j) hjk
    linarith

/-! ### 4. Regular Carathéodory solutions, finite switching, cluster non-merging, and witnesses -/

/-- A trajectory `x : ℝ → Fin n → ℝ` has finite Hegselmann–Krause switching on `[t₀, ∞)` if `x`
is continuous on `[t₀, ∞)`, its cluster partition is non-merging in forward time, and there exist
`m : ℕ` and a strictly increasing sequence of switching times `t₀ = τ 0 < τ 1 < ⋯ < τ m` such
that the interaction graph is constant and `x` is a classical solution on each open interval
`(τ k, τ (k + 1))` and `(τ m, ∞)`, while the cluster partition is constant on each half-open
interval `[τ k, τ (k + 1))` and `[τ m, ∞)`. -/
@[expose] def HasFiniteHKSwitching {n : ℕ} (r : ℝ) (x : ℝ → Fin n → ℝ) (t₀ : ℝ) : Prop :=
  ContinuousOn x (Set.Ici t₀) ∧
    (∀ ⦃t₁ t₂ : ℝ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ i : Fin n,
      boundedConfidenceCluster r (x t₂) i ⊆ boundedConfidenceCluster r (x t₁) i) ∧
    ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ),
      τ 0 = t₀ ∧ StrictMono τ ∧
        (∀ k : Fin m,
          (∀ t ∈ Set.Ioo (τ k.castSucc) (τ k.succ),
            boundedConfidenceGraph r (x t) =
              boundedConfidenceGraph r (x ((τ k.castSucc + τ k.succ) / 2)) ∧
              ∀ i : Fin n,
                HasDerivAt (fun s ↦ x s i) (hegselmannKrauseField r (x t) i) t) ∧
          (∀ t ∈ Set.Ico (τ k.castSucc) (τ k.succ), ∀ i : Fin n,
            boundedConfidenceCluster r (x t) i =
              boundedConfidenceCluster r (x (τ k.castSucc)) i)) ∧
        (∀ t > τ (Fin.last m),
          boundedConfidenceGraph r (x t) =
            boundedConfidenceGraph r (x (τ (Fin.last m) + 1)) ∧
            ∀ i : Fin n,
              HasDerivAt (fun s ↦ x s i) (hegselmannKrauseField r (x t) i) t) ∧
        (∀ t ≥ τ (Fin.last m), ∀ i : Fin n,
          boundedConfidenceCluster r (x t) i =
            boundedConfidenceCluster r (x (τ (Fin.last m))) i)

/-- Definitional unfolding of `PaperLib.Dynamics.HasFiniteHKSwitching`. -/
theorem hasFiniteHKSwitching_def {n : ℕ} (r : ℝ) (x : ℝ → Fin n → ℝ) (t₀ : ℝ) :
    HasFiniteHKSwitching r x t₀ ↔
      ContinuousOn x (Set.Ici t₀) ∧
        (∀ ⦃t₁ t₂ : ℝ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ i : Fin n,
          boundedConfidenceCluster r (x t₂) i ⊆ boundedConfidenceCluster r (x t₁) i) ∧
        ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ),
          τ 0 = t₀ ∧ StrictMono τ ∧
            (∀ k : Fin m,
              (∀ t ∈ Set.Ioo (τ k.castSucc) (τ k.succ),
                boundedConfidenceGraph r (x t) =
                  boundedConfidenceGraph r (x ((τ k.castSucc + τ k.succ) / 2)) ∧
                  ∀ i : Fin n,
                    HasDerivAt (fun s ↦ x s i) (hegselmannKrauseField r (x t) i) t) ∧
              (∀ t ∈ Set.Ico (τ k.castSucc) (τ k.succ), ∀ i : Fin n,
                boundedConfidenceCluster r (x t) i =
                  boundedConfidenceCluster r (x (τ k.castSucc)) i)) ∧
            (∀ t > τ (Fin.last m),
              boundedConfidenceGraph r (x t) =
                boundedConfidenceGraph r (x (τ (Fin.last m) + 1)) ∧
                ∀ i : Fin n,
                  HasDerivAt (fun s ↦ x s i) (hegselmannKrauseField r (x t) i) t) ∧
            (∀ t ≥ τ (Fin.last m), ∀ i : Fin n,
              boundedConfidenceCluster r (x t) i =
                boundedConfidenceCluster r (x (τ (Fin.last m))) i) :=
  Iff.rfl

/-- A trajectory `x : ℝ → Fin n → ℝ` is a regular Carathéodory solution of the threshold-`r`
Hegselmann–Krause dynamics on `[t₀, ∞)` if:
1. `x` is continuous on `Set.Ici t₀`;
2. for every `t ≥ t₀` and `i : Fin n`, `τ ↦ hegselmannKrauseField r (x τ) i` is interval
   integrable on `[t₀, t]` and `x t i = x t₀ i + ∫ τ in t₀..t, hegselmannKrauseField r (x τ) i`;
3. forward cluster convex-hull invariance holds: for all `t₀ ≤ t₁ ≤ t₂`, `i : Fin n`, and
   `j ∈ boundedConfidenceCluster r (x t₁) i`, `x t₂ j` lies between `x t₁ k₋` and `x t₁ k₊` for
   some `k₋, k₊ ∈ boundedConfidenceCluster r (x t₁) i`;
4. `x` has finite Hegselmann–Krause switching on `[t₀, ∞)`. -/
@[expose] def IsHegselmannKrauseCaratheodorySol {n : ℕ} (r : ℝ) (x : ℝ → Fin n → ℝ) (t₀ : ℝ) :
    Prop :=
  ContinuousOn x (Set.Ici t₀) ∧
    (∀ t ≥ t₀, ∀ i : Fin n,
      IntervalIntegrable (fun τ ↦ hegselmannKrauseField r (x τ) i) MeasureTheory.volume t₀ t ∧
        x t i = x t₀ i + ∫ τ in t₀..t, hegselmannKrauseField r (x τ) i) ∧
    (∀ ⦃t₁ t₂ : ℝ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ i : Fin n,
      ∀ j ∈ boundedConfidenceCluster r (x t₁) i,
        (∃ k ∈ boundedConfidenceCluster r (x t₁) i, x t₁ k ≤ x t₂ j) ∧
          (∃ k ∈ boundedConfidenceCluster r (x t₁) i, x t₂ j ≤ x t₁ k)) ∧
    HasFiniteHKSwitching r x t₀

/-- Definitional unfolding of `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol`. -/
theorem isHegselmannKrauseCaratheodorySol_def {n : ℕ} (r : ℝ) (x : ℝ → Fin n → ℝ) (t₀ : ℝ) :
    IsHegselmannKrauseCaratheodorySol r x t₀ ↔
      ContinuousOn x (Set.Ici t₀) ∧
        (∀ t ≥ t₀, ∀ i : Fin n,
          IntervalIntegrable (fun τ ↦ hegselmannKrauseField r (x τ) i)
              MeasureTheory.volume t₀ t ∧
            x t i = x t₀ i + ∫ τ in t₀..t, hegselmannKrauseField r (x τ) i) ∧
        (∀ ⦃t₁ t₂ : ℝ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ i : Fin n,
          ∀ j ∈ boundedConfidenceCluster r (x t₁) i,
            (∃ k ∈ boundedConfidenceCluster r (x t₁) i, x t₁ k ≤ x t₂ j) ∧
              (∃ k ∈ boundedConfidenceCluster r (x t₁) i, x t₂ j ≤ x t₁ k)) ∧
        HasFiniteHKSwitching r x t₀ :=
  Iff.rfl

private theorem sum_intervalIntegral_eq {α : Type*} (S : Finset α)
    (f : α → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun τ ↦ ∑ i ∈ S, f i τ) MeasureTheory.volume a b ∧
      (∑ i ∈ S, ∫ τ in a..b, f i τ) = ∫ τ in a..b, ∑ i ∈ S, f i τ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨intervalIntegrable_const, by simp⟩
  | @insert j s hj ih =>
    have hjs : IntervalIntegrable (f j) MeasureTheory.volume a b :=
      hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases ih hs with ⟨hsum_int, hsum_eq⟩
    simp only [Finset.sum_insert hj]
    exact ⟨hjs.add hsum_int, by rw [hsum_eq, ← intervalIntegral.integral_add hjs hsum_int]⟩

/-- Conservation of total opinion along any regular Hegselmann–Krause Carathéodory solution. -/
theorem IsHegselmannKrauseCaratheodorySol.sum_eq_sum_initial {n : ℕ} {r t₀ t : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsHegselmannKrauseCaratheodorySol r x t₀) (ht : t₀ ≤ t) :
    ∑ i : Fin n, x t i = ∑ i : Fin n, x t₀ i := by
  have h1 :
      ∑ i : Fin n, x t i =
        (∑ i : Fin n, x t₀ i) +
          ∑ i : Fin n, ∫ τ in t₀..t, hegselmannKrauseField r (x τ) i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (hx.2.1 t ht i).2
  have h2 :
      (∑ i : Fin n, ∫ τ in t₀..t, hegselmannKrauseField r (x τ) i) =
        ∫ τ in t₀..t, ∑ i : Fin n, hegselmannKrauseField r (x τ) i :=
    (sum_intervalIntegral_eq Finset.univ (fun i τ ↦ hegselmannKrauseField r (x τ) i)
      (fun i _ ↦ (hx.2.1 t ht i).1)).2
  rw [h1, h2]
  simp only [sum_hegselmannKrauseField_eq_zero, intervalIntegral.integral_zero, add_zero]

/-- Global interval trapping: if all initial opinions `x t₀ i` lie in `[a, b]`, then all opinions
`x t i` remain in `[a, b]` for all `t ≥ t₀`. -/
theorem IsHegselmannKrauseCaratheodorySol.mem_Icc_of_initial_mem_Icc {n : ℕ} {r t₀ t a b : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsHegselmannKrauseCaratheodorySol r x t₀)
    (hab : ∀ i : Fin n, x t₀ i ∈ Set.Icc a b) (ht : t₀ ≤ t) (i : Fin n) :
    x t i ∈ Set.Icc a b := by
  rcases hx.2.2.1 le_rfl ht i i (self_mem_boundedConfidenceCluster r (x t₀) i) with
    ⟨⟨k₁, _, hk₁⟩, ⟨k₂, _, hk₂⟩⟩
  exact ⟨le_trans (hab k₁).1 hk₁, le_trans hk₂ (hab k₂).2⟩

/-- Persistence of inter-cluster separation: if `0 < r`, `t₀ ≤ t₁ ≤ t₂`,
`j ∈ boundedConfidenceCluster r (x t₁) i`, and `k ∉ boundedConfidenceCluster r (x t₁) i`, then
`r ≤ |x t₂ j - x t₂ k|`. -/
theorem IsHegselmannKrauseCaratheodorySol.le_abs_sub_of_notMem_boundedConfidenceCluster
    {n : ℕ} {r t₀ t₁ t₂ : ℝ} {x : ℝ → Fin n → ℝ} (hr : 0 < r)
    (hx : IsHegselmannKrauseCaratheodorySol r x t₀) (ht₁ : t₀ ≤ t₁) (ht₂ : t₁ ≤ t₂)
    {i j k : Fin n} (hj : j ∈ boundedConfidenceCluster r (x t₁) i)
    (hk : k ∉ boundedConfidenceCluster r (x t₁) i) :
    r ≤ |x t₂ j - x t₂ k| := by
  rcases hx.2.2.1 ht₁ ht₂ i j hj with ⟨⟨k₁, hk₁_mem, hk₁⟩, ⟨k₂, hk₂_mem, hk₂⟩⟩
  rcases hx.2.2.1 ht₁ ht₂ k k (self_mem_boundedConfidenceCluster r (x t₁) k) with
    ⟨⟨l₁, hl₁_mem, hl₁⟩, ⟨l₂, hl₂_mem, hl₂⟩⟩
  rcases cluster_le_sub_or_add_le_of_notMem_boundedConfidenceCluster hr (x t₁) hk with
    hleft | hright
  · have hsep := hleft l₂ hl₂_mem k₁ hk₁_mem
    have hle : x t₂ j - x t₂ k ≤ |x t₂ j - x t₂ k| := le_abs_self _
    linarith
  · have hsep := hright l₁ hl₁_mem k₂ hk₂_mem
    have hle : x t₂ k - x t₂ j ≤ |x t₂ j - x t₂ k| := by
      have h := le_abs_self (x t₂ k - x t₂ j)
      rwa [abs_sub_comm] at h
    linarith

/-- Forward cluster non-merging: along any regular Carathéodory solution with `0 < r`,
`boundedConfidenceCluster r (x t₂) i ⊆ boundedConfidenceCluster r (x t₁) i` for all
`t₀ ≤ t₁ ≤ t₂` and `i : Fin n`. -/
theorem IsHegselmannKrauseCaratheodorySol.boundedConfidenceCluster_subset_of_le
    {n : ℕ} {r t₀ t₁ t₂ : ℝ} {x : ℝ → Fin n → ℝ} (hr : 0 < r)
    (hx : IsHegselmannKrauseCaratheodorySol r x t₀) (ht₁ : t₀ ≤ t₁) (ht₂ : t₁ ≤ t₂)
    (i : Fin n) :
    boundedConfidenceCluster r (x t₂) i ⊆ boundedConfidenceCluster r (x t₁) i := by
  intro j hj
  rw [mem_boundedConfidenceCluster_iff] at hj
  rcases hj with ⟨w⟩
  have hwalk :
      ∀ {u v : Fin n}, (boundedConfidenceGraph r (x t₂)).Walk u v →
        u ∈ boundedConfidenceCluster r (x t₁) i →
        v ∈ boundedConfidenceCluster r (x t₁) i := by
    intro u v w' hu
    induction w' with
    | nil => exact hu
    | @cons u w_mid v hadj _ ih =>
      have hw_mid : w_mid ∈ boundedConfidenceCluster r (x t₁) i := by
        by_contra hnot
        have hsep :=
          hx.le_abs_sub_of_notMem_boundedConfidenceCluster hr ht₁ ht₂ hu hnot
        have hadj_lt : |x t₂ u - x t₂ w_mid| < r :=
          ((boundedConfidenceGraph_adj r (x t₂) u w_mid).mp hadj).2
        linarith
      exact ih hw_mid
  exact hwalk w (self_mem_boundedConfidenceCluster r (x t₁) i)

/-- For any equilibrium `x_star ∈ hegselmannKrauseEquilibria r n`, the constant trajectory
`fun _ ↦ x_star` has finite Hegselmann–Krause switching on `[t₀, ∞)` (with `m = 0` switching
points). -/
theorem hasFiniteHKSwitching_const_of_mem_equilibria {n : ℕ} {r t₀ : ℝ}
    {x_star : Fin n → ℝ} (hx : x_star ∈ hegselmannKrauseEquilibria r n) :
    HasFiniteHKSwitching r (fun _ ↦ x_star) t₀ := by
  have hfield : hegselmannKrauseField r x_star = 0 :=
    (mem_hegselmannKrauseEquilibria_iff_hegselmannKrauseField_eq_zero r x_star).mp hx
  have hmono : StrictMono (fun _ : Fin (0 + 1) ↦ t₀) := fun a b hab ↦
    False.elim (lt_irrefl a (by omega))
  refine ⟨continuousOn_const, fun _ _ _ _ _ ↦ Finset.Subset.rfl, 0, fun _ ↦ t₀, rfl,
    hmono, fun k ↦ Fin.elim0 k, fun t _ ↦ ⟨rfl, fun i ↦ ?_⟩,
    fun _ _ _ ↦ rfl⟩
  have hi : hegselmannKrauseField r x_star i = 0 := congrFun hfield i
  rw [hi]
  exact hasDerivAt_const t (x_star i)

/-- For any equilibrium `x_star ∈ hegselmannKrauseEquilibria r n`, the constant trajectory
`fun _ ↦ x_star` is a regular Carathéodory solution of the threshold-`r` Hegselmann–Krause
dynamics on `[t₀, ∞)`. -/
theorem isHegselmannKrauseCaratheodorySol_const_of_mem_equilibria {n : ℕ} {r t₀ : ℝ}
    {x_star : Fin n → ℝ} (hx : x_star ∈ hegselmannKrauseEquilibria r n) :
    IsHegselmannKrauseCaratheodorySol r (fun _ ↦ x_star) t₀ := by
  have hfield : hegselmannKrauseField r x_star = 0 :=
    (mem_hegselmannKrauseEquilibria_iff_hegselmannKrauseField_eq_zero r x_star).mp hx
  refine ⟨continuousOn_const, fun t _ i ↦ ?_, fun _ _ _ _ i j hj ↦ ?_,
    hasFiniteHKSwitching_const_of_mem_equilibria hx⟩
  · have hzero : (fun _ : ℝ ↦ hegselmannKrauseField r x_star i) = fun _ ↦ 0 := by
      ext _
      exact congrFun hfield i
    rw [hzero]
    exact ⟨intervalIntegrable_const, by simp⟩
  · exact ⟨⟨j, hj, le_rfl⟩, ⟨j, hj, le_rfl⟩⟩

/-- Explicit sub-threshold exponential consensus trajectory
`x_i(t) = x̄ + exp(-n * (t - t₀)) * (x₀ i - x̄)`, where `x̄ = (∑ j, x₀ j) / n`. -/
noncomputable def subThresholdConsensusTrajectory {n : ℕ} (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (t : ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin n, x₀ j) / (n : ℝ) +
    Real.exp (-(n : ℝ) * (t - t₀)) * (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ))

/-- At `t = t₀`, `subThresholdConsensusTrajectory t₀ x₀ t₀` equals the initial condition `x₀`. -/
@[simp]
theorem subThresholdConsensusTrajectory_initial {n : ℕ} (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    subThresholdConsensusTrajectory t₀ x₀ t₀ = x₀ := by
  ext i
  simp [subThresholdConsensusTrajectory]

private theorem subThresholdConsensusTrajectory_abs_sub_lt {n : ℕ} {r t₀ t : ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : ∀ i j : Fin n, |x₀ i - x₀ j| < r) (ht : t₀ ≤ t) (i j : Fin n) :
    |subThresholdConsensusTrajectory t₀ x₀ t i -
      subThresholdConsensusTrajectory t₀ x₀ t j| < r := by
  have hdiff :
      subThresholdConsensusTrajectory t₀ x₀ t i - subThresholdConsensusTrajectory t₀ x₀ t j =
        Real.exp (-(n : ℝ) * (t - t₀)) * (x₀ i - x₀ j) := by
    simp only [subThresholdConsensusTrajectory]
    ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(n : ℝ) * (t - t₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hle : Real.exp (-(n : ℝ) * (t - t₀)) * |x₀ i - x₀ j| ≤ 1 * |x₀ i - x₀ j| :=
    mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
  linarith [hx₀ i j]

private theorem boundedConfidenceNeighbors_subThresholdConsensusTrajectory {n : ℕ} {r t₀ t : ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : ∀ i j : Fin n, |x₀ i - x₀ j| < r) (ht : t₀ ≤ t) (i : Fin n) :
    boundedConfidenceNeighbors r (subThresholdConsensusTrajectory t₀ x₀ t) i = Finset.univ := by
  ext j
  simp [subThresholdConsensusTrajectory_abs_sub_lt hx₀ ht i j]

private theorem boundedConfidenceGraph_subThresholdConsensusTrajectory {n : ℕ} {r t₀ t : ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : ∀ i j : Fin n, |x₀ i - x₀ j| < r) (ht : t₀ ≤ t) :
    boundedConfidenceGraph r (subThresholdConsensusTrajectory t₀ x₀ t) = ⊤ := by
  ext i j
  simp only [boundedConfidenceGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro _
  exact subThresholdConsensusTrajectory_abs_sub_lt hx₀ ht i j

private theorem boundedConfidenceCluster_subThresholdConsensusTrajectory {n : ℕ} {r t₀ t : ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : ∀ i j : Fin n, |x₀ i - x₀ j| < r) (ht : t₀ ≤ t) (i : Fin n) :
    boundedConfidenceCluster r (subThresholdConsensusTrajectory t₀ x₀ t) i = Finset.univ := by
  ext j
  simp only [mem_boundedConfidenceCluster_iff, Finset.mem_univ, iff_true]
  rcases eq_or_ne i j with rfl | hij
  · exact SimpleGraph.Reachable.refl i
  · exact SimpleGraph.Adj.reachable ⟨hij, subThresholdConsensusTrajectory_abs_sub_lt hx₀ ht i j⟩

private theorem hegselmannKrauseField_subThresholdConsensusTrajectory {n : ℕ} {r t₀ t : ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : ∀ i j : Fin n, |x₀ i - x₀ j| < r) (ht : t₀ ≤ t) (i : Fin n) :
    hegselmannKrauseField r (subThresholdConsensusTrajectory t₀ x₀ t) i =
      -(n : ℝ) * Real.exp (-(n : ℝ) * (t - t₀)) *
        (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [hegselmannKrauseField_apply,
    boundedConfidenceNeighbors_subThresholdConsensusTrajectory hx₀ ht i]
  have hterm :
      ∀ j : Fin n,
        subThresholdConsensusTrajectory t₀ x₀ t j - subThresholdConsensusTrajectory t₀ x₀ t i =
          Real.exp (-(n : ℝ) * (t - t₀)) * (x₀ j - x₀ i) := by
    intro j
    simp only [subThresholdConsensusTrajectory]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem hasDerivAt_subThresholdConsensusTrajectory {n : ℕ} (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ subThresholdConsensusTrajectory t₀ x₀ s i)
      (-(n : ℝ) * Real.exp (-(n : ℝ) * (t - t₀)) *
        (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(n : ℝ) * (s - t₀)) (-(n : ℝ)) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-(n : ℝ))
  have h2 :
      HasDerivAt (fun s ↦ subThresholdConsensusTrajectory t₀ x₀ s i)
        (Real.exp (-(n : ℝ) * (t - t₀)) * -(n : ℝ) *
          (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ))) t :=
    (h1.exp.mul_const (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ))).const_add
      ((∑ j : Fin n, x₀ j) / (n : ℝ))
  have hEq :
      -(n : ℝ) * Real.exp (-(n : ℝ) * (t - t₀)) *
          (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ)) =
        Real.exp (-(n : ℝ) * (t - t₀)) * -(n : ℝ) *
          (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ)) := by
    ring
  rw [hEq]
  exact h2

/-- When all initial opinions lie strictly within distance `r` of one another,
`subThresholdConsensusTrajectory t₀ x₀` has finite Hegselmann–Krause switching on `[t₀, ∞)` (with
`m = 0` switching points and constant complete interaction graph). -/
theorem hasFiniteHKSwitching_subThresholdConsensus {n : ℕ} {r t₀ : ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : ∀ i j : Fin n, |x₀ i - x₀ j| < r) :
    HasFiniteHKSwitching r (subThresholdConsensusTrajectory t₀ x₀) t₀ := by
  have hcont : ∀ i : Fin n, Continuous fun t ↦ subThresholdConsensusTrajectory t₀ x₀ t i :=
    fun _ ↦ continuous_const.add
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul continuous_const)
  have hmono : StrictMono (fun _ : Fin (0 + 1) ↦ t₀) := fun a _ _ ↦
    False.elim (lt_irrefl a (by omega))
  refine ⟨(continuous_pi hcont).continuousOn, fun t₁ t₂ ht₁ ht₂ i ↦ ?_, 0, fun _ ↦ t₀, rfl,
    hmono, fun k ↦ Fin.elim0 k, fun t ht ↦ ⟨?_, fun i ↦ ?_⟩,
    fun t ht i ↦ ?_⟩
  · rw [boundedConfidenceCluster_subThresholdConsensusTrajectory hx₀ ht₁ i,
      boundedConfidenceCluster_subThresholdConsensusTrajectory hx₀ (le_trans ht₁ ht₂) i]
  · change t > t₀ at ht
    rw [boundedConfidenceGraph_subThresholdConsensusTrajectory hx₀ ht.le,
      boundedConfidenceGraph_subThresholdConsensusTrajectory hx₀ (by linarith : t₀ ≤ t₀ + 1)]
  · change t > t₀ at ht
    rw [hegselmannKrauseField_subThresholdConsensusTrajectory hx₀ ht.le i]
    exact hasDerivAt_subThresholdConsensusTrajectory t₀ x₀ t i
  · change t ≥ t₀ at ht
    rw [boundedConfidenceCluster_subThresholdConsensusTrajectory hx₀ ht i,
      boundedConfidenceCluster_subThresholdConsensusTrajectory hx₀ le_rfl i]

/-- When all initial opinions lie strictly within distance `r` of one another
(`∀ i j, |x₀ i - x₀ j| < r`), `subThresholdConsensusTrajectory t₀ x₀` is a global regular
Carathéodory solution of the threshold-`r` Hegselmann–Krause dynamics on `[t₀, ∞)`. -/
theorem isHegselmannKrauseCaratheodorySol_subThresholdConsensus {n : ℕ} {r t₀ : ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : ∀ i j : Fin n, |x₀ i - x₀ j| < r) :
    IsHegselmannKrauseCaratheodorySol r (subThresholdConsensusTrajectory t₀ x₀) t₀ := by
  have hsw := hasFiniteHKSwitching_subThresholdConsensus (t₀ := t₀) hx₀
  refine ⟨hsw.1, fun t ht i ↦ ?_, fun t₁ t₂ ht₁ ht₂ i j _ ↦ ?_, hsw⟩
  · have hEqOn :
        Set.EqOn
          (fun τ ↦ hegselmannKrauseField r (subThresholdConsensusTrajectory t₀ x₀ τ) i)
          (fun τ ↦ -(n : ℝ) * Real.exp (-(n : ℝ) * (τ - t₀)) *
            (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ)))
          (Set.uIcc t₀ t) := by
      intro τ hτ
      rw [Set.uIcc_of_le ht] at hτ
      exact hegselmannKrauseField_subThresholdConsensusTrajectory hx₀ hτ.1 i
    have hcont_deriv :
        Continuous fun τ : ℝ ↦
          -(n : ℝ) * Real.exp (-(n : ℝ) * (τ - t₀)) *
            (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ)) :=
      ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).mul
        continuous_const)
    have hint_rhs :
        IntervalIntegrable
          (fun τ ↦ -(n : ℝ) * Real.exp (-(n : ℝ) * (τ - t₀)) *
            (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ)))
          MeasureTheory.volume t₀ t :=
      hcont_deriv.intervalIntegrable t₀ t
    have hint :
        IntervalIntegrable
          (fun τ ↦ hegselmannKrauseField r (subThresholdConsensusTrajectory t₀ x₀ τ) i)
          MeasureTheory.volume t₀ t :=
      hint_rhs.congr (hEqOn.mono Set.uIoc_subset_uIcc).symm
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr hEqOn,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hasDerivAt_subThresholdConsensusTrajectory t₀ x₀ τ i) hint_rhs]
    ring
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    have huniv :
        boundedConfidenceCluster r (subThresholdConsensusTrajectory t₀ x₀ t₁) i = Finset.univ :=
      boundedConfidenceCluster_subThresholdConsensusTrajectory hx₀ ht₁ i
    rw [huniv]
    rcases Finset.exists_min_image Finset.univ x₀ ⟨i, Finset.mem_univ i⟩ with ⟨k_min, _, hk_min⟩
    rcases Finset.exists_max_image Finset.univ x₀ ⟨i, Finset.mem_univ i⟩ with ⟨k_max, _, hk_max⟩
    have hsum_min : (n : ℝ) * x₀ k_min ≤ ∑ l : Fin n, x₀ l := by
      have h := Finset.sum_le_sum fun l (hl : l ∈ (Finset.univ : Finset (Fin n))) ↦ hk_min l hl
      simpa [nsmul_eq_mul] using h
    have hsum_max : (∑ l : Fin n, x₀ l) ≤ (n : ℝ) * x₀ k_max := by
      have h := Finset.sum_le_sum fun l (hl : l ∈ (Finset.univ : Finset (Fin n))) ↦ hk_max l hl
      simpa [nsmul_eq_mul] using h
    have hxbar_min : x₀ k_min ≤ (∑ l : Fin n, x₀ l) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      linarith
    have hxbar_max : (∑ l : Fin n, x₀ l) / (n : ℝ) ≤ x₀ k_max := by
      rw [div_le_iff₀ hn_pos]
      linarith
    have hexp_pos : 0 ≤ Real.exp (-(n : ℝ) * (t₂ - t₀)) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-(n : ℝ) * (t₂ - t₀)) ≤ Real.exp (-(n : ℝ) * (t₁ - t₀)) := by
      rw [Real.exp_le_exp]
      nlinarith
    refine ⟨⟨k_min, Finset.mem_univ k_min, ?_⟩, ⟨k_max, Finset.mem_univ k_max, ?_⟩⟩
    · dsimp [subThresholdConsensusTrajectory]
      have h1 :
          Real.exp (-(n : ℝ) * (t₂ - t₀)) * (x₀ k_min - (∑ l : Fin n, x₀ l) / (n : ℝ)) ≤
            Real.exp (-(n : ℝ) * (t₂ - t₀)) * (x₀ j - (∑ l : Fin n, x₀ l) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hk_min j (Finset.mem_univ j)]) hexp_pos
      have h2 :
          Real.exp (-(n : ℝ) * (t₁ - t₀)) * (x₀ k_min - (∑ l : Fin n, x₀ l) / (n : ℝ)) ≤
            Real.exp (-(n : ℝ) * (t₂ - t₀)) * (x₀ k_min - (∑ l : Fin n, x₀ l) / (n : ℝ)) :=
        mul_le_mul_of_nonpos_right hexp_le (by linarith)
      linarith
    · dsimp [subThresholdConsensusTrajectory]
      have h1 :
          Real.exp (-(n : ℝ) * (t₂ - t₀)) * (x₀ j - (∑ l : Fin n, x₀ l) / (n : ℝ)) ≤
            Real.exp (-(n : ℝ) * (t₂ - t₀)) * (x₀ k_max - (∑ l : Fin n, x₀ l) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hk_max j (Finset.mem_univ j)]) hexp_pos
      have h2 :
          Real.exp (-(n : ℝ) * (t₂ - t₀)) * (x₀ k_max - (∑ l : Fin n, x₀ l) / (n : ℝ)) ≤
            Real.exp (-(n : ℝ) * (t₁ - t₀)) * (x₀ k_max - (∑ l : Fin n, x₀ l) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_le (by linarith)
      linarith

/-- Exponential convergence of `subThresholdConsensusTrajectory t₀ x₀` as `t → ∞` to the
consensus equilibrium `fun _ ↦ (∑ j, x₀ j) / n` when `0 < n`. -/
theorem tendsto_subThresholdConsensusTrajectory {n : ℕ} (hn : 0 < n) (t₀ : ℝ)
    (x₀ : Fin n → ℝ) :
    Filter.Tendsto (subThresholdConsensusTrajectory t₀ x₀) Filter.atTop
      (nhds (fun _ : Fin n ↦ (∑ j : Fin n, x₀ j) / (n : ℝ))) := by
  rw [tendsto_pi_nhds]
  intro i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlin :
      Filter.Tendsto (fun t : ℝ ↦ -(n : ℝ) * (t - t₀)) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hn_pos)
      (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  have hexp :
      Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(n : ℝ) * (t - t₀))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hterm :=
    (hexp.mul_const (x₀ i - (∑ j : Fin n, x₀ j) / (n : ℝ))).const_add
      ((∑ j : Fin n, x₀ j) / (n : ℝ))
  simpa [subThresholdConsensusTrajectory] using hterm

/-- For a two-agent system (`n = 2`) with `0 < r` and any non-boundary initial state `x₀`
satisfying `|x₀ 0 - x₀ 1| ≠ r`, there exists an explicit global Carathéodory solution on
`[t₀, ∞)` starting at `x₀` with finite switching (`m = 0`) that converges as `t → ∞` to an
equilibrium in `hegselmannKrauseEquilibria r 2`. -/
theorem exists_caratheodorySol_fin_two_of_abs_sub_ne {r t₀ : ℝ} (hr : 0 < r)
    (x₀ : Fin 2 → ℝ) (hx₀ : |x₀ 0 - x₀ 1| ≠ r) :
    ∃ (x : ℝ → Fin 2 → ℝ) (x_star : Fin 2 → ℝ),
      x t₀ = x₀ ∧
        IsHegselmannKrauseCaratheodorySol r x t₀ ∧
        HasFiniteHKSwitching r x t₀ ∧
        x_star ∈ hegselmannKrauseEquilibria r 2 ∧
        Filter.Tendsto x Filter.atTop (nhds x_star) := by
  rcases lt_or_gt_of_ne hx₀ with hlt | hgt
  · have hall : ∀ i j : Fin 2, |x₀ i - x₀ j| < r := by
      intro i j
      fin_cases i <;> fin_cases j
      · simpa using hr
      · exact hlt
      · rwa [abs_sub_comm]
      · simpa using hr
    refine ⟨subThresholdConsensusTrajectory t₀ x₀,
      fun _ ↦ (∑ j : Fin 2, x₀ j) / (2 : ℝ),
      subThresholdConsensusTrajectory_initial t₀ x₀,
      isHegselmannKrauseCaratheodorySol_subThresholdConsensus hall,
      hasFiniteHKSwitching_subThresholdConsensus hall,
      fun _ _ ↦ Or.inl rfl, ?_⟩
    simpa using tendsto_subThresholdConsensusTrajectory (by decide : 0 < 2) t₀ x₀
  · have heq : x₀ ∈ hegselmannKrauseEquilibria r 2 := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact Or.inl rfl
      · exact Or.inr hgt.le
      · rw [abs_sub_comm]
        exact Or.inr hgt.le
      · exact Or.inl rfl
    exact ⟨fun _ ↦ x₀, x₀, rfl,
      isHegselmannKrauseCaratheodorySol_const_of_mem_equilibria heq,
      hasFiniteHKSwitching_const_of_mem_equilibria heq,
      heq, tendsto_const_nhds⟩

/-- When the confidence threshold is nonpositive (`r ≤ 0`), every bounded-confidence neighborhood
is empty and the Hegselmann–Krause vector field vanishes identically. -/
theorem hegselmannKrauseField_eq_zero_of_nonpos {n : ℕ} {r : ℝ} (hr : r ≤ 0)
    (x : Fin n → ℝ) :
    hegselmannKrauseField r x = 0 := by
  ext i
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [mem_boundedConfidenceNeighbors_iff] at hj
  exact absurd (lt_of_lt_of_le hj hr) (not_lt.mpr (abs_nonneg _))

/-- Explicit two-agent boundary-escape trajectory
`x(t) = (1/2 - (1/2) * exp(-2t), 1/2 + (1/2) * exp(-2t))` on `Fin 2 → ℝ` starting at the
threshold-`1` boundary equilibrium `(0, 1) ∈ F_1(2)` at `t = 0`. -/
noncomputable def boundaryEscapeTrajectory (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.exp (-2 * t)
  else (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-2 * t)

private theorem hegselmannKrauseField_boundaryEscapeTrajectory_of_pos {τ : ℝ} (hτ : 0 < τ)
    (i : Fin 2) :
    hegselmannKrauseField 1 (boundaryEscapeTrajectory τ) i =
      if i = 0 then Real.exp (-2 * τ) else -Real.exp (-2 * τ) := by
  have hexp_lt : Real.exp (-2 * τ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hexp_pos : 0 < Real.exp (-2 * τ) := Real.exp_pos _
  have hdiff :
      |boundaryEscapeTrajectory τ 0 - boundaryEscapeTrajectory τ 1| < 1 := by
    have hsub :
        boundaryEscapeTrajectory τ 0 - boundaryEscapeTrajectory τ 1 = -Real.exp (-2 * τ) := by
      dsimp [boundaryEscapeTrajectory]
      ring
    rw [hsub, abs_neg, abs_of_pos hexp_pos]
    exact hexp_lt
  have hall : ∀ a b : Fin 2, |boundaryEscapeTrajectory τ a - boundaryEscapeTrajectory τ b| < 1 := by
    intro a b
    fin_cases a <;> fin_cases b
    · norm_num
    · exact hdiff
    · rwa [abs_sub_comm]
    · norm_num
  have hneig : boundedConfidenceNeighbors 1 (boundaryEscapeTrajectory τ) i = Finset.univ := by
    ext j
    simp [hall i j]
  rw [hegselmannKrauseField_apply, hneig, Fin.sum_univ_two]
  fin_cases i <;>
    · dsimp [boundaryEscapeTrajectory]
      ring

/-- The two-agent trajectory `boundaryEscapeTrajectory` starts at the threshold-`1` equilibrium
`(0, 1) ∈ hegselmannKrauseEquilibria 1 2` and satisfies the Carathéodory integral equation on
`[0, ∞)`, yet violates forward cluster convex-hull invariance and merges the distinct initial
clusters `{0}` and `{1}` into `{0, 1}` at `t = 1`. -/
theorem boundaryEscapeTrajectory_integral_and_cluster_merge :
    boundaryEscapeTrajectory 0 ∈ hegselmannKrauseEquilibria 1 2 ∧
      (∀ t ≥ 0, ∀ i : Fin 2,
        IntervalIntegrable
            (fun τ ↦ hegselmannKrauseField 1 (boundaryEscapeTrajectory τ) i)
            MeasureTheory.volume 0 t ∧
          boundaryEscapeTrajectory t i =
            boundaryEscapeTrajectory 0 i +
              ∫ τ in (0 : ℝ)..t, hegselmannKrauseField 1 (boundaryEscapeTrajectory τ) i) ∧
      (1 : Fin 2) ∉ boundedConfidenceCluster 1 (boundaryEscapeTrajectory 0) 0 ∧
      (1 : Fin 2) ∈ boundedConfidenceCluster 1 (boundaryEscapeTrajectory 1) 0 ∧
      ¬IsHegselmannKrauseCaratheodorySol 1 boundaryEscapeTrajectory 0 := by
  have heq : boundaryEscapeTrajectory 0 ∈ hegselmannKrauseEquilibria 1 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      · dsimp [boundaryEscapeTrajectory]
        norm_num
  have hno_adj :
      ∀ u v : Fin 2, ¬(boundedConfidenceGraph 1 (boundaryEscapeTrajectory 0)).Adj u v := by
    intro u v
    rw [boundedConfidenceGraph_adj]
    fin_cases u <;> fin_cases v <;>
      · dsimp [boundaryEscapeTrajectory]
        norm_num
  have hwalk_eq :
      ∀ {u v : Fin 2},
        (boundedConfidenceGraph 1 (boundaryEscapeTrajectory 0)).Walk u v → u = v := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons u v _ hadj _ _ => exact False.elim (hno_adj u v hadj)
  have hnot_mem : (1 : Fin 2) ∉ boundedConfidenceCluster 1 (boundaryEscapeTrajectory 0) 0 := by
    rw [mem_boundedConfidenceCluster_iff]
    intro ⟨w⟩
    have h01 : (0 : Fin 2) = 1 := hwalk_eq w
    revert h01
    decide
  have hmem_one : (1 : Fin 2) ∈ boundedConfidenceCluster 1 (boundaryEscapeTrajectory 1) 0 := by
    rw [mem_boundedConfidenceCluster_iff]
    refine SimpleGraph.Adj.reachable ⟨by decide, ?_⟩
    have hsub :
        boundaryEscapeTrajectory 1 0 - boundaryEscapeTrajectory 1 1 = -Real.exp (-2 * 1) := by
      dsimp [boundaryEscapeTrajectory]
      ring
    rw [hsub, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  refine ⟨heq, fun t ht i ↦ ?_, hnot_mem, hmem_one, fun hsol ↦ ?_⟩
  · let g : ℝ → ℝ := fun τ ↦ if i = 0 then Real.exp (-2 * τ) else -Real.exp (-2 * τ)
    have hEqOn :
        Set.EqOn
          (fun τ ↦ hegselmannKrauseField 1 (boundaryEscapeTrajectory τ) i)
          g (Set.uIoc 0 t) := by
      intro τ hτ
      rw [Set.uIoc_of_le ht] at hτ
      exact hegselmannKrauseField_boundaryEscapeTrajectory_of_pos hτ.1 i
    have hg_cont : Continuous g := by
      by_cases hi : i = 0
      · have hEq : g = fun τ : ℝ ↦ Real.exp (-2 * τ) := by
          ext τ
          simp [g, hi]
        rw [hEq]
        exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
      · have hEq : g = fun τ : ℝ ↦ -Real.exp (-2 * τ) := by
          ext τ
          simp [g, hi]
        rw [hEq]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg
    have hint_g : IntervalIntegrable g MeasureTheory.volume 0 t :=
      hg_cont.intervalIntegrable 0 t
    have hint :
        IntervalIntegrable
          (fun τ ↦ hegselmannKrauseField 1 (boundaryEscapeTrajectory τ) i)
          MeasureTheory.volume 0 t :=
      hint_g.congr hEqOn.symm
    have hderiv : ∀ τ : ℝ, HasDerivAt (fun s ↦ boundaryEscapeTrajectory s i) (g τ) τ := by
      intro τ
      have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-2 : ℝ)
      fin_cases i
      · dsimp [boundaryEscapeTrajectory, g]
        convert ((h1.exp.const_mul (1 / 2 : ℝ)).const_sub (1 / 2 : ℝ)) using 1
        ring
      · dsimp [boundaryEscapeTrajectory, g]
        convert ((h1.exp.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)) using 1
        ring
    refine ⟨hint, ?_⟩
    have hint_eq :
        (∫ τ in (0 : ℝ)..t, hegselmannKrauseField 1 (boundaryEscapeTrajectory τ) i) =
          ∫ τ in (0 : ℝ)..t, g τ := by
      simp only [intervalIntegral.integral_of_le ht]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
        hegselmannKrauseField_boundaryEscapeTrajectory_of_pos hτ.1 i
    rw [hint_eq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ) hint_g]
    ring
  · have hsub :=
      hsol.boundedConfidenceCluster_subset_of_le zero_lt_one le_rfl (zero_le_one : (0 : ℝ) ≤ 1) 0
    exact hnot_mem (hsub hmem_one)

end PaperLib.Dynamics
