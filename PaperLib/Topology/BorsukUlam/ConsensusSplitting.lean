/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.BorsukUlam.CutPartition
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.MeasureTheory.Measure.Real

/-!
# Multi-Cut Interval Partitions and Compactness Reduction for Consensus Division

This module develops multi-cut interval partitions of $[0, 1]$ and the compactness reduction for
consensus $1/k$-division, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Coordinate bounds, convexity, closedness, compactness, and `Convexity.StdSimplex` weight-range
  characterization of the standard barycentric simplex `PaperLib.Convexity.barycentricSimplex`;
- Partial-sum cut points `PaperLib.Topology.BorsukUlam.cutPoint` and interior cut finsets
  `PaperLib.Topology.BorsukUlam.cutFinset`;
- Basic intervals `PaperLib.Topology.BorsukUlam.multiCutInterval` and canonical $N$-cut $k$-piece
  partitions `PaperLib.Topology.BorsukUlam.multiCutPartition` of $[0, 1]$, their cut-partition
  validity, and single-cut specialization to `singleCutTwoPiece`;
- Lipschitz measure stability in the $L^\infty$ width metric, uniform continuity and continuity of
  smooth utilities on $\Delta^N$ and `Convexity.StdSimplex`, and zero-width label invariance;
- The consensus discrepancy `PaperLib.Topology.BorsukUlam.multiCutDiscrepancy`, global
  minimization on $\Delta^N$, and the compactness reduction from $\varepsilon$-consensus
  partitions to exact consensus $1/k$-divisions.

## Main definitions

- `PaperLib.Convexity.barycentricSimplex`: standard barycentric simplex in `ι → 𝕜`, bridged to
  `Convexity.StdSimplex`.
- `PaperLib.Topology.BorsukUlam.cutPoint`, `PaperLib.Topology.BorsukUlam.cutFinset`,
  `PaperLib.Topology.BorsukUlam.multiCutInterval`,
  `PaperLib.Topology.BorsukUlam.multiCutPartition`: canonical parameterization of $N$-cut $k$-piece
  interval partitions of $[0, 1]$.
- `PaperLib.Topology.BorsukUlam.multiCutDiscrepancy`: total pairwise utility discrepancy across
  agents and partition pieces.

## Main results

- `PaperLib.Convexity.barycentricSimplex_eq_range_weights`,
  `PaperLib.Convexity.convex_barycentricSimplex`, `PaperLib.Convexity.isClosed_barycentricSimplex`,
  `PaperLib.Convexity.isCompact_barycentricSimplex`: simplex equivalence, convexity, closedness,
  and compactness of `PaperLib.Convexity.barycentricSimplex`.
- `PaperLib.Topology.BorsukUlam.isCutPartitionWith_multiCutPartition`,
  `PaperLib.Topology.BorsukUlam.isCutPartition_multiCutPartition`,
  `PaperLib.Topology.BorsukUlam.multiCutPartition_two_one_eq_singleCutTwoPiece`: cut-partition
  validity and $N = 1$ specialization.
- `PaperLib.Topology.BorsukUlam.volume_real_symmDiff_multiCutPartition_le`,
  `PaperLib.Topology.BorsukUlam.IsSmoothUtility.uniformContinuousOn_multiCutPartition`,
  `PaperLib.Topology.BorsukUlam.IsSmoothUtility.continuousOn_multiCutPartition`,
  `PaperLib.Topology.BorsukUlam.IsSmoothUtility.continuous_multiCutPartition_stdSimplex`,
  `PaperLib.Topology.BorsukUlam.volume_real_symmDiff_multiCutPartition_eq_zero_of_eq_of_ne_zero`,
  `PaperLib.Topology.BorsukUlam.IsSmoothUtility.multiCutPartition_congr`: Lipschitz measure
  stability, continuity on $\Delta^N$, and zero-width label invariance.
- `PaperLib.Topology.BorsukUlam.exists_min_multiCutDiscrepancy_on_barycentricSimplex`,
  `PaperLib.Topology.BorsukUlam.exists_isConsensusDivision_multiCutPartition_of_forall_pos`,
  `PaperLib.Topology.BorsukUlam.exists_isConsensusDivision_of_forall_pos`: compactness reduction to
  exact consensus division.

## References

* N. Alon, *Splitting necklaces*, Advances in Mathematics 63 (1987), no. 3, 247–253,
  `doi:10.1016/0001-8708(87)90055-7`.
* C. R. Hobby and J. R. Rice, *A moment problem in $L_1$ approximation*, Proceedings of the
  American Mathematical Society 16 (1965), no. 4, 665–670, `doi:10.2307/2033900`.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Universitext, Springer, Berlin, 2008,
  `doi:10.1007/978-3-540-76649-0`.
* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  ISBN 978-3-540-34513-8, `doi:10.1007/978-3-540-34514-5`.

## Tags

Borsuk-Ulam, consensus division, necklace splitting, barycentric simplex, Lebesgue-smooth utility
-/

public section

namespace PaperLib

namespace Convexity

section BarycentricSimplex

open _root_.Convexity (StdSimplex)

/-- The standard barycentric simplex in `ι → 𝕜`, consisting of weight vectors with nonnegative
coordinates summing to `1`. -/
def barycentricSimplex (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι] : Set (ι → 𝕜) :=
  { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }

/-- Explicit definitional formula for `PaperLib.Convexity.barycentricSimplex`. -/
theorem barycentricSimplex_def (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι] :
    barycentricSimplex 𝕜 ι = { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 } := (rfl)

/-- Membership in `PaperLib.Convexity.barycentricSimplex` holds iff all coordinates are nonnegative
and sum to `1`. -/
@[grind =]
theorem mem_barycentricSimplex_iff {𝕜 ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι]
    {w : ι → 𝕜} :
    w ∈ barycentricSimplex 𝕜 ι ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := (Iff.rfl)

/-- `PaperLib.Convexity.barycentricSimplex` coincides with the range of coordinate weight vectors
of `Convexity.StdSimplex`. -/
theorem barycentricSimplex_eq_range_weights (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
    [Fintype ι] :
    barycentricSimplex 𝕜 ι = Set.range fun t : StdSimplex 𝕜 ι ↦ ⇑t.weights :=
  Set.ext fun _ ↦ StdSimplex.mem_range_toFun_comp_weights_iff.symm

/-- The range of coordinate weight vectors of `Convexity.StdSimplex` simplifies to
`PaperLib.Convexity.barycentricSimplex`. -/
@[simp]
theorem range_weights_eq_barycentricSimplex (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
    [Fintype ι] :
    (Set.range fun t : StdSimplex 𝕜 ι ↦ ⇑t.weights) = barycentricSimplex 𝕜 ι :=
  (barycentricSimplex_eq_range_weights 𝕜 ι).symm

/-- Every coordinate of a weight vector in `PaperLib.Convexity.barycentricSimplex` is
nonnegative. -/
theorem nonneg_of_mem_barycentricSimplex {𝕜 ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι]
    {w : ι → 𝕜} (hw : w ∈ barycentricSimplex 𝕜 ι) (i : ι) : 0 ≤ w i := hw.1 i

/-- The coordinates of a weight vector in `PaperLib.Convexity.barycentricSimplex` sum to `1`. -/
theorem sum_eq_one_of_mem_barycentricSimplex {𝕜 ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [Fintype ι] {w : ι → 𝕜} (hw : w ∈ barycentricSimplex 𝕜 ι) : ∑ i, w i = 1 := hw.2

/-- Over an ordered additive monoid semiring, every coordinate in
`PaperLib.Convexity.barycentricSimplex` is at most `1`. -/
theorem le_one_of_mem_barycentricSimplex {𝕜 ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [IsOrderedAddMonoid 𝕜] [Fintype ι] {w : ι → 𝕜} (hw : w ∈ barycentricSimplex 𝕜 ι) (i : ι) :
    w i ≤ 1 :=
  hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)

/-- Over an ordered additive monoid semiring, every coordinate in
`PaperLib.Convexity.barycentricSimplex` belongs to `[0, 1]`. -/
theorem mem_Icc_of_mem_barycentricSimplex {𝕜 ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [IsOrderedAddMonoid 𝕜] [Fintype ι] {w : ι → 𝕜} (hw : w ∈ barycentricSimplex 𝕜 ι) (i : ι) :
    w i ∈ Set.Icc (0 : 𝕜) 1 :=
  ⟨hw.1 i, le_one_of_mem_barycentricSimplex hw i⟩

/-- Over an ordered additive monoid semiring, `PaperLib.Convexity.barycentricSimplex` is
contained in `Set.Icc 0 1`. -/
theorem barycentricSimplex_subset_Icc (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
    [IsOrderedAddMonoid 𝕜] [Fintype ι] :
    barycentricSimplex 𝕜 ι ⊆ Set.Icc 0 1 :=
  fun _ hw ↦ ⟨fun i ↦ hw.1 i, fun i ↦ le_one_of_mem_barycentricSimplex hw i⟩

/-- Over an ordered semiring, `PaperLib.Convexity.barycentricSimplex` is convex. -/
theorem convex_barycentricSimplex (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
    [Fintype ι] : Convex 𝕜 (barycentricSimplex 𝕜 ι) :=
  barycentricSimplex_eq_range_weights 𝕜 ι ▸ StdSimplex.convex_range_toFun_comp_weights 𝕜 ι

/-- `PaperLib.Convexity.barycentricSimplex` is closed when `𝕜` has an order-closed topology and
continuous addition. -/
theorem isClosed_barycentricSimplex (𝕜 ι : Type*) [TopologicalSpace 𝕜] [Semiring 𝕜]
    [PartialOrder 𝕜] [OrderClosedTopology 𝕜] [ContinuousAdd 𝕜] [Fintype ι] :
    IsClosed (barycentricSimplex 𝕜 ι) := by
  rw [barycentricSimplex_eq_range_weights, StdSimplex.range_toFun_comp_weights]
  exact IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

/-- `PaperLib.Convexity.barycentricSimplex` is compact when closed intervals in `𝕜` are
compact. -/
theorem isCompact_barycentricSimplex (𝕜 ι : Type*) [TopologicalSpace 𝕜] [Semiring 𝕜]
    [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜] [OrderClosedTopology 𝕜] [ContinuousAdd 𝕜]
    [CompactIccSpace 𝕜] [Fintype ι] :
    IsCompact (barycentricSimplex 𝕜 ι) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_barycentricSimplex 𝕜 ι)
    (barycentricSimplex_subset_Icc 𝕜 ι)

/-- Each standard basis vector `Pi.single i 1` belongs to
`PaperLib.Convexity.barycentricSimplex`. -/
theorem single_mem_barycentricSimplex {𝕜 ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [ZeroLEOneClass 𝕜] [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i (1 : 𝕜) ∈ barycentricSimplex 𝕜 ι :=
  ⟨fun j ↦ by rcases eq_or_ne j i with rfl | hji <;> simp [*], by simp⟩

/-- Over a nonempty finite index type `ι`, `PaperLib.Convexity.barycentricSimplex` is
nonempty. -/
theorem barycentricSimplex_nonempty (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [ZeroLEOneClass 𝕜]
    [Fintype ι] [Nonempty ι] : (barycentricSimplex 𝕜 ι).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i 1, single_mem_barycentricSimplex i⟩

/-- Over a nontrivial ordered semiring, the zero vector lies outside
`PaperLib.Convexity.barycentricSimplex`. -/
theorem zero_notMem_barycentricSimplex (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [Nontrivial 𝕜]
    [Fintype ι] : (0 : ι → 𝕜) ∉ barycentricSimplex 𝕜 ι := by
  simp [mem_barycentricSimplex_iff]

/-- Negative non-vacuity witness: over a nontrivial ordered semiring, there exists a vector outside
`PaperLib.Convexity.barycentricSimplex`. -/
theorem exists_notMem_barycentricSimplex (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
    [Nontrivial 𝕜] [Fintype ι] : ∃ w : ι → 𝕜, w ∉ barycentricSimplex 𝕜 ι :=
  ⟨0, zero_notMem_barycentricSimplex 𝕜 ι⟩

/-- Every element of `Convexity.StdSimplex` has its weight vector in
`PaperLib.Convexity.barycentricSimplex`. -/
theorem weights_mem_barycentricSimplex {𝕜 ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι]
    (w : StdSimplex 𝕜 ι) : ⇑w.weights ∈ barycentricSimplex 𝕜 ι :=
  StdSimplex.mem_range_toFun_comp_weights_iff.mp ⟨w, rfl⟩

end BarycentricSimplex

end Convexity

namespace Topology.BorsukUlam

section CutPoints

open PaperLib.Convexity

/-- The $r$-th partial-sum cut point $c_r(w) := \sum_{s < r} w_s$ associated to
$w : \mathrm{Fin}(N + 1) \to \mathbb{R}$ and $r \in \mathbb{N}$. -/
def cutPoint (N : ℕ) (w : Fin (N + 1) → ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ (s : ℕ) < r), w s

/-- Explicit definitional formula for `cutPoint`. -/
theorem cutPoint_def (N : ℕ) (w : Fin (N + 1) → ℝ) (r : ℕ) :
    cutPoint N w r = ∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ (s : ℕ) < r), w s := (rfl)

/-- The $0$-th cut point $c_0(w)$ is $0$. -/
@[simp, grind =]
theorem cutPoint_zero (N : ℕ) (w : Fin (N + 1) → ℝ) : cutPoint N w 0 = 0 := by simp [cutPoint]

/-- For every $r \in \mathrm{Fin}(N + 1)$, $c_{r+1}(w) = c_r(w) + w_r$. -/
theorem cutPoint_succ (N : ℕ) (w : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    cutPoint N w (↑r + 1) = cutPoint N w r + w r := by
  rw [cutPoint_def, cutPoint_def]
  have hfilter :
      Finset.univ.filter (fun s : Fin (N + 1) ↦ (s : ℕ) < (r : ℕ) + 1) =
        insert r (Finset.univ.filter (fun s : Fin (N + 1) ↦ (s : ℕ) < (r : ℕ))) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotMem : r ∉ Finset.univ.filter (fun s : Fin (N + 1) ↦ (s : ℕ) < (r : ℕ)) := by simp
  rw [hfilter, Finset.sum_insert hnotMem, add_comm]

/-- For every $r \in \mathrm{Fin}(N + 1)$, $c_{r+1}(w) - c_r(w) = w_r$. -/
theorem cutPoint_succ_sub (N : ℕ) (w : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    cutPoint N w (↑r + 1) - cutPoint N w r = w r := by
  rw [cutPoint_succ, add_sub_cancel_left]

/-- The $(N + 1)$-st cut point $c_{N+1}(w)$ equals $\sum_{s=0}^N w_s$. -/
theorem cutPoint_last (N : ℕ) (w : Fin (N + 1) → ℝ) :
    cutPoint N w (N + 1) = ∑ s : Fin (N + 1), w s := by
  rw [cutPoint_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact s.isLt

/-- For $w \in \Delta^N$, the $(N + 1)$-st cut point $c_{N+1}(w)$ equals $1$. -/
theorem cutPoint_last_of_mem_barycentricSimplex {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) : cutPoint N w (N + 1) = 1 := by
  rw [cutPoint_last, sum_eq_one_of_mem_barycentricSimplex hw]

/-- If $w$ has nonnegative coordinates, then $r \mapsto c_r(w)$ is monotone on $\mathbb{N}$. -/
@[gcongr]
theorem cutPoint_mono {N : ℕ} {w : Fin (N + 1) → ℝ} (hw0 : ∀ s : Fin (N + 1), 0 ≤ w s)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : cutPoint N w r₁ ≤ cutPoint N w r₂ := by
  rw [cutPoint_def, cutPoint_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦ hw0 s
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact hs.trans_le hr

/-- If $w$ has nonnegative coordinates, every cut point $c_r(w)$ is nonnegative. -/
theorem cutPoint_nonneg {N : ℕ} {w : Fin (N + 1) → ℝ} (hw0 : ∀ s : Fin (N + 1), 0 ≤ w s) (r : ℕ) :
    0 ≤ cutPoint N w r :=
  cutPoint_zero N w ▸ cutPoint_mono hw0 (Nat.zero_le r)

/-- If $w$ has nonnegative coordinates, every cut point $c_r(w)$ is at most $\sum_s w_s$. -/
theorem cutPoint_le_sum {N : ℕ} {w : Fin (N + 1) → ℝ} (hw0 : ∀ s : Fin (N + 1), 0 ≤ w s) (r : ℕ) :
    cutPoint N w r ≤ ∑ s : Fin (N + 1), w s :=
  cutPoint_def N w r ▸ Finset.sum_le_univ_sum_of_nonneg fun s ↦ hw0 s

/-- For $w \in \Delta^N$, every cut point $c_r(w)$ is at most $1$. -/
theorem cutPoint_le_one_of_mem_barycentricSimplex {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) (r : ℕ) : cutPoint N w r ≤ 1 :=
  (cutPoint_le_sum (nonneg_of_mem_barycentricSimplex hw) r).trans_eq
    (sum_eq_one_of_mem_barycentricSimplex hw)

/-- For $w \in \Delta^N$, every cut point $c_r(w)$ lies in $[0, 1]$. -/
theorem cutPoint_mem_Icc_of_mem_barycentricSimplex {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) (r : ℕ) : cutPoint N w r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cutPoint_nonneg (nonneg_of_mem_barycentricSimplex hw) r,
    cutPoint_le_one_of_mem_barycentricSimplex hw r⟩

/-- The finite set $K(w) := \{c_1(w), \dots, c_N(w)\}$ of interior cut points associated to
$w : \mathrm{Fin}(N + 1) \to \mathbb{R}$. -/
noncomputable def cutFinset (N : ℕ) (w : Fin (N + 1) → ℝ) : Finset ℝ :=
  (Set.finite_range fun r : Fin N ↦ cutPoint N w (↑r + 1)).toFinset

/-- Explicit definitional formula for `cutFinset`. -/
theorem cutFinset_def (N : ℕ) (w : Fin (N + 1) → ℝ) :
    cutFinset N w = (Set.finite_range fun r : Fin N ↦ cutPoint N w (↑r + 1)).toFinset := (rfl)

/-- Membership in `cutFinset` holds iff the point equals $c_{r+1}(w)$ for some $r < N$. -/
@[grind =]
theorem mem_cutFinset_iff {N : ℕ} {w : Fin (N + 1) → ℝ} {x : ℝ} :
    x ∈ cutFinset N w ↔ ∃ r : Fin N, cutPoint N w (↑r + 1) = x := by simp [cutFinset_def]

/-- The interior cut finset `cutFinset` has cardinality at most $N$. -/
theorem card_cutFinset_le (N : ℕ) (w : Fin (N + 1) → ℝ) : (cutFinset N w).card ≤ N := by
  classical
  rw [cutFinset_def, Set.Finite.toFinset_eq_toFinset, Set.toFinset_range]
  exact Finset.card_image_le.trans (by simp)

/-- For $w \in \Delta^N$, every interior cut point in `cutFinset` belongs to $[0, 1]$. -/
theorem cutFinset_subset_Icc_of_mem_barycentricSimplex {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) :
    (↑(cutFinset N w) : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  rw [Finset.mem_coe, mem_cutFinset_iff] at hx
  rcases hx with ⟨r, rfl⟩
  exact cutPoint_mem_Icc_of_mem_barycentricSimplex hw (↑r + 1)

end CutPoints

section MultiCutIntervalPartition

open PaperLib.Convexity MeasureTheory
open scoped Function

/-- The $r$-th basic interval $I_r(w)$ of the $N$-cut partition determined by $w$, equal to
$[c_0(w), c_1(w)]$ for $r = 0$ and $(c_r(w), c_{r+1}(w)]$ for $r > 0$. -/
def multiCutInterval (N : ℕ) (w : Fin (N + 1) → ℝ) (r : Fin (N + 1)) : Set ℝ :=
  if (r : ℕ) = 0 then Set.Icc (cutPoint N w 0) (cutPoint N w 1)
  else Set.Ioc (cutPoint N w r) (cutPoint N w (↑r + 1))

/-- Explicit definitional formula for `multiCutInterval`. -/
theorem multiCutInterval_def (N : ℕ) (w : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    multiCutInterval N w r =
      if (r : ℕ) = 0 then Set.Icc (cutPoint N w 0) (cutPoint N w 1)
      else Set.Ioc (cutPoint N w r) (cutPoint N w (↑r + 1)) := (rfl)

/-- At $r = 0$, `multiCutInterval` equals $[0, c_1(w)]$. -/
@[simp, grind =]
theorem multiCutInterval_zero (N : ℕ) (w : Fin (N + 1) → ℝ) :
    multiCutInterval N w 0 = Set.Icc (0 : ℝ) (cutPoint N w 1) := by simp [multiCutInterval]

/-- For $r \neq 0$, `multiCutInterval` at $r$ equals $(c_r(w), c_{r+1}(w)]$. -/
theorem multiCutInterval_of_ne_zero {N : ℕ} (w : Fin (N + 1) → ℝ) {r : Fin (N + 1)}
    (hr : (r : ℕ) ≠ 0) :
    multiCutInterval N w r = Set.Ioc (cutPoint N w r) (cutPoint N w (↑r + 1)) := by
  simp [multiCutInterval, hr]

/-- For every $r \in \mathrm{Fin}(N + 1)$, $(c_r(w), c_{r+1}(w)) \subseteq I_r(w)$. -/
theorem Ioo_subset_multiCutInterval (N : ℕ) (w : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    Set.Ioo (cutPoint N w r) (cutPoint N w (↑r + 1)) ⊆ multiCutInterval N w r := by
  rw [multiCutInterval_def]
  split_ifs with hr
  · rw [hr]; exact Set.Ioo_subset_Icc_self
  · exact Set.Ioo_subset_Ioc_self

/-- For every $r \in \mathrm{Fin}(N + 1)$, $(c_r(w), c_{r+1}(w)] \subseteq I_r(w)$. -/
theorem Ioc_subset_multiCutInterval (N : ℕ) (w : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    Set.Ioc (cutPoint N w r) (cutPoint N w (↑r + 1)) ⊆ multiCutInterval N w r := by
  rw [multiCutInterval_def]
  split_ifs with hr
  · rw [hr]; exact Set.Ioc_subset_Icc_self
  · exact Set.Subset.rfl

/-- For every $r \in \mathrm{Fin}(N + 1)$, $I_r(w) \subseteq [c_r(w), c_{r+1}(w)]$. -/
theorem multiCutInterval_subset_Icc_cutPoint (N : ℕ) (w : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    multiCutInterval N w r ⊆ Set.Icc (cutPoint N w r) (cutPoint N w (↑r + 1)) := by
  rw [multiCutInterval_def]
  split_ifs with hr
  · rw [hr]
  · exact Set.Ioc_subset_Icc_self

/-- Every basic interval `multiCutInterval` is Borel measurable. -/
@[measurability]
theorem measurableSet_multiCutInterval (N : ℕ) (w : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    MeasurableSet (multiCutInterval N w r) := by
  rw [multiCutInterval_def]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

/-- For $w \in \Delta^N$, every basic interval `multiCutInterval` is contained in $[0, 1]$. -/
theorem multiCutInterval_subset_Icc_of_mem_barycentricSimplex {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) (r : Fin (N + 1)) :
    multiCutInterval N w r ⊆ Set.Icc (0 : ℝ) 1 :=
  (multiCutInterval_subset_Icc_cutPoint N w r).trans
    (Set.Icc_subset_Icc (cutPoint_nonneg (nonneg_of_mem_barycentricSimplex hw) r)
      (cutPoint_le_one_of_mem_barycentricSimplex hw (↑r + 1)))

/-- If $w$ has nonnegative coordinates, the basic intervals `multiCutInterval` are pairwise
disjoint. -/
theorem pairwise_disjoint_multiCutInterval {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw0 : ∀ s : Fin (N + 1), 0 ≤ w s) : Pairwise (Disjoint on multiCutInterval N w) := by
  intro r₁ r₂ hne
  dsimp only [Function.onFun]
  wlog hlt : (r₁ : ℕ) < (r₂ : ℕ) generalizing r₁ r₂
  · have hlt' : (r₂ : ℕ) < (r₁ : ℕ) :=
      Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm)
    exact (this hne.symm hlt').symm
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hx₁_le : x ≤ cutPoint N w ((r₁ : ℕ) + 1) :=
    (multiCutInterval_subset_Icc_cutPoint N w r₁ hx₁).2
  have hr₂_ne : (r₂ : ℕ) ≠ 0 := Nat.ne_of_gt (Nat.zero_le (r₁ : ℕ) |>.trans_lt hlt)
  rw [multiCutInterval_of_ne_zero w hr₂_ne] at hx₂
  exact not_lt_of_ge (hx₁_le.trans (cutPoint_mono hw0 (Nat.succ_le_of_lt hlt))) hx₂.1

/-- If $w$ has nonnegative coordinates, then for $1 \le m \le N + 1$, the union of
`multiCutInterval` over $r < m$ equals $[0, c_m(w)]$. -/
theorem iUnion_multiCutInterval_lt_eq_Icc {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw0 : ∀ s : Fin (N + 1), 0 ≤ w s) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N + 1) :
    (⋃ (r : Fin (N + 1)) (_ : (r : ℕ) < m), multiCutInterval N w r) =
      Set.Icc (0 : ℝ) (cutPoint N w m) := by
  induction m, hm1 using Nat.le_induction with
  | base =>
    ext x
    simp only [Set.mem_iUnion, Nat.lt_one_iff]
    refine ⟨?_, fun hx ↦ ⟨0, rfl, by simpa using hx⟩⟩
    rintro ⟨r, hr0, hxr⟩
    obtain rfl : r = 0 := Fin.ext hr0
    simpa using hxr
  | succ q hq1 ih =>
    have hqN : q ≤ N + 1 := Nat.le_of_succ_le hmN
    have hsplit :
        (⋃ (r : Fin (N + 1)) (_ : (r : ℕ) < q + 1), multiCutInterval N w r) =
          (⋃ (r : Fin (N + 1)) (_ : (r : ℕ) < q), multiCutInterval N w r) ∪
            multiCutInterval N w ⟨q, hmN⟩ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, hr, hxr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact .inl ⟨r, hlt, hxr⟩
        · obtain rfl : r = ⟨q, hmN⟩ := Fin.ext heq
          exact .inr hxr
      · rintro (⟨r, hlt, hxr⟩ | hxq)
        · exact ⟨r, Nat.lt_succ_of_lt hlt, hxr⟩
        · exact ⟨⟨q, hmN⟩, Nat.lt_succ_self q, hxq⟩
    have hq_ne : ((⟨q, hmN⟩ : Fin (N + 1)) : ℕ) ≠ 0 := Nat.ne_of_gt hq1
    rw [hsplit, ih hqN, multiCutInterval_of_ne_zero w hq_ne]
    exact Set.Icc_union_Ioc_eq_Icc (cutPoint_nonneg hw0 q)
      (cutPoint_mono hw0 (Nat.le_succ q))

/-- For $w \in \Delta^N$, the basic intervals `multiCutInterval` union to $[0, 1]$. -/
theorem iUnion_multiCutInterval_eq_Icc {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) :
    (⋃ r : Fin (N + 1), multiCutInterval N w r) = Set.Icc (0 : ℝ) 1 := by
  have huniv :
      (⋃ r : Fin (N + 1), multiCutInterval N w r) =
        ⋃ (r : Fin (N + 1)) (_ : (r : ℕ) < N + 1), multiCutInterval N w r := by
    ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, r.isLt, hr⟩, fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
  rw [huniv, iUnion_multiCutInterval_lt_eq_Icc (nonneg_of_mem_barycentricSimplex hw)
    (Nat.le_add_left 1 N) le_rfl, cutPoint_last_of_mem_barycentricSimplex hw]

/-- If $c_0(w) \le a < c_{N+1}(w)$, there exists $r \in \mathrm{Fin}(N + 1)$ such that
$c_r(w) \le a < c_{r+1}(w)$. -/
theorem exists_cutPoint_le_and_lt_cutPoint_succ {N : ℕ} (w : Fin (N + 1) → ℝ) {a : ℝ}
    (h0 : cutPoint N w 0 ≤ a) (hlast : a < cutPoint N w (N + 1)) :
    ∃ r : Fin (N + 1), cutPoint N w r ≤ a ∧ a < cutPoint N w (↑r + 1) := by
  by_contra! hcontra
  have hall : ∀ m : ℕ, m ≤ N + 1 → cutPoint N w m ≤ a := by
    intro m hm
    induction m with
    | zero => exact h0
    | succ q ih => exact hcontra ⟨q, hm⟩ (ih (Nat.le_of_lt hm))
  exact not_le_of_gt hlast (hall (N + 1) le_rfl)

/-- For $w \in \Delta^N$, any open interval $(a, b) \subseteq [0, 1]$ disjoint from `cutFinset` is
contained in a single basic interval `multiCutInterval`. -/
theorem exists_Ioo_subset_multiCutInterval_of_disjoint {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hdisj : Disjoint (Set.Ioo a b) (↑(cutFinset N w) : Set ℝ)) :
    ∃ r : Fin (N + 1), Set.Ioo a b ⊆ multiCutInterval N w r := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, Set.Ioo_eq_empty_of_le hba ▸ Set.empty_subset _⟩
  · have h0 : cutPoint N w 0 ≤ a := by simpa using ha
    have hlast : a < cutPoint N w (N + 1) :=
      cutPoint_last_of_mem_barycentricSimplex hw ▸ hab.trans_le hb
    obtain ⟨r, hra, har⟩ := exists_cutPoint_le_and_lt_cutPoint_succ w h0 hlast
    refine ⟨r, (Set.Ioo_subset_Ioo hra ?_).trans (Ioo_subset_multiCutInterval N w r)⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r.isLt) with hrN | hrN
    · rw [hrN, cutPoint_last_of_mem_barycentricSimplex hw]; exact hb
    · by_contra! hlt
      exact Set.disjoint_left.mp hdisj ⟨har, hlt⟩
        (Finset.mem_coe.mpr (mem_cutFinset_iff.mpr ⟨⟨(r : ℕ), hrN⟩, rfl⟩))

/-- The $k$-piece multi-cut partition of $[0, 1]$ parameterized by width vector
$w : \mathrm{Fin}(N + 1) \to \mathbb{R}$ and owner assignment
$\sigma : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$. -/
def multiCutPartition (k N : ℕ) (w : Fin (N + 1) → ℝ) (σ : Fin (N + 1) → Fin k)
    (j : Fin k) : Set ℝ :=
  ⋃ (r : Fin (N + 1)) (_ : σ r = j), multiCutInterval N w r

/-- Explicit definitional formula for `multiCutPartition`. -/
theorem multiCutPartition_def (k N : ℕ) (w : Fin (N + 1) → ℝ) (σ : Fin (N + 1) → Fin k) :
    multiCutPartition k N w σ =
      fun j ↦ ⋃ (r : Fin (N + 1)) (_ : σ r = j), multiCutInterval N w r := (rfl)

/-- Pointwise evaluation formula for `multiCutPartition` at piece $j$. -/
theorem multiCutPartition_apply (k N : ℕ) (w : Fin (N + 1) → ℝ) (σ : Fin (N + 1) → Fin k)
    (j : Fin k) :
    multiCutPartition k N w σ j = ⋃ (r : Fin (N + 1)) (_ : σ r = j), multiCutInterval N w r := (rfl)

/-- Membership in `multiCutPartition` at piece $j$ holds iff the point lies in `multiCutInterval`
at some $r$ with $\sigma(r) = j$. -/
@[grind =]
theorem mem_multiCutPartition_iff {k N : ℕ} {w : Fin (N + 1) → ℝ} {σ : Fin (N + 1) → Fin k}
    {j : Fin k} {x : ℝ} :
    x ∈ multiCutPartition k N w σ j ↔
      ∃ r : Fin (N + 1), σ r = j ∧ x ∈ multiCutInterval N w r := by simp [multiCutPartition]

/-- Each basic interval `multiCutInterval` at $r$ is contained in `multiCutPartition` at
$\sigma(r)$. -/
theorem multiCutInterval_subset_multiCutPartition {k N : ℕ} (w : Fin (N + 1) → ℝ)
    (σ : Fin (N + 1) → Fin k) (r : Fin (N + 1)) :
    multiCutInterval N w r ⊆ multiCutPartition k N w σ (σ r) :=
  fun _ hx ↦ mem_multiCutPartition_iff.mpr ⟨r, rfl, hx⟩

/-- Every piece of `multiCutPartition` is Borel measurable. -/
@[measurability]
theorem measurableSet_multiCutPartition (k N : ℕ) (w : Fin (N + 1) → ℝ)
    (σ : Fin (N + 1) → Fin k) (j : Fin k) :
    MeasurableSet (multiCutPartition k N w σ j) := by
  rw [multiCutPartition_apply]
  exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_multiCutInterval N w r

/-- For $w \in \Delta^N$, every piece of `multiCutPartition` is contained in $[0, 1]$. -/
theorem multiCutPartition_subset_Icc_of_mem_barycentricSimplex {k N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) (σ : Fin (N + 1) → Fin k) (j : Fin k) :
    multiCutPartition k N w σ j ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [multiCutPartition_apply]
  exact Set.iUnion₂_subset fun r _ ↦ multiCutInterval_subset_Icc_of_mem_barycentricSimplex hw r

/-- If $w$ has nonnegative coordinates, the pieces of `multiCutPartition` are pairwise disjoint. -/
theorem pairwise_disjoint_multiCutPartition {k N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw0 : ∀ s : Fin (N + 1), 0 ≤ w s) (σ : Fin (N + 1) → Fin k) :
    Pairwise (Disjoint on multiCutPartition k N w σ) := by
  intro j₁ j₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_multiCutPartition_iff] at hx₁ hx₂
  rcases hx₁ with ⟨r₁, hr₁, hx₁⟩
  rcases hx₂ with ⟨r₂, hr₂, hx₂⟩
  have hrne : r₁ ≠ r₂ := fun h ↦ hne (hr₁.symm.trans (h ▸ hr₂))
  exact Set.disjoint_left.mp (pairwise_disjoint_multiCutInterval hw0 hrne) hx₁ hx₂

/-- For $w \in \Delta^N$, the pieces of `multiCutPartition` union to $[0, 1]$. -/
theorem iUnion_multiCutPartition_eq_Icc {k N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) (σ : Fin (N + 1) → Fin k) :
    (⋃ j : Fin k, multiCutPartition k N w σ j) = Set.Icc (0 : ℝ) 1 := by
  have heq : (⋃ j : Fin k, multiCutPartition k N w σ j) =
      ⋃ r : Fin (N + 1), multiCutInterval N w r := by
    ext x
    simp [mem_multiCutPartition_iff]
  rw [heq, iUnion_multiCutInterval_eq_Icc hw]

/-- For every $w \in \Delta^N$ and $\sigma : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$,
`multiCutPartition` is a cut partition of $[0, 1]$ into $k$ pieces with cut finset `cutFinset`. -/
theorem isCutPartitionWith_multiCutPartition {k N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) (σ : Fin (N + 1) → Fin k) :
    IsCutPartitionWith k (cutFinset N w) (multiCutPartition k N w σ) := by
  rw [isCutPartitionWith_iff]
  refine ⟨measurableSet_multiCutPartition k N w σ,
    multiCutPartition_subset_Icc_of_mem_barycentricSimplex hw σ,
    pairwise_disjoint_multiCutPartition (nonneg_of_mem_barycentricSimplex hw) σ,
    iUnion_multiCutPartition_eq_Icc hw σ,
    cutFinset_subset_Icc_of_mem_barycentricSimplex hw,
    fun a b ha hb hdisj ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_Ioo_subset_multiCutInterval_of_disjoint hw ha hb hdisj
  exact ⟨σ r, hr.trans (multiCutInterval_subset_multiCutPartition w σ r)⟩

/-- For every $w \in \Delta^N$ and $\sigma : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$,
`multiCutPartition` is a cut partition of $[0, 1]$ into $k$ pieces using at most $N$ cuts. -/
theorem isCutPartition_multiCutPartition {k N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1))) (σ : Fin (N + 1) → Fin k) :
    IsCutPartition k N (multiCutPartition k N w σ) :=
  isCutPartition_iff.mpr
    ⟨cutFinset N w, card_cutFinset_le N w, isCutPartitionWith_multiCutPartition hw σ⟩

/-- At $k = 2$ and $N = 1$, `multiCutPartition` with width vector $(t, 1 - t)$ and identity owner
assignment $(0, 1)$ coincides with `singleCutTwoPiece` at $t$. -/
theorem multiCutPartition_two_one_eq_singleCutTwoPiece (t : ℝ) :
    multiCutPartition 2 1 ![t, 1 - t] ![0, 1] = singleCutTwoPiece t := by
  have hc1 : cutPoint 1 ![t, 1 - t] 1 = t := by simpa using cutPoint_succ 1 ![t, 1 - t] 0
  have hc2 : cutPoint 1 ![t, 1 - t] 2 = 1 := by
    simpa [hc1] using cutPoint_succ 1 ![t, 1 - t] 1
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · ext x; simp [mem_multiCutPartition_iff, Fin.exists_fin_two, hc1]
  · ext x; simp [mem_multiCutPartition_iff, Fin.exists_fin_two, multiCutInterval_of_ne_zero,
      hc1, hc2]

end MultiCutIntervalPartition

section MultiCutContinuityAndZeroWidth

open PaperLib.Convexity MeasureTheory

/-- If $w_r \ge 0$, the real Lebesgue measure of `multiCutInterval` at $r$ is $w_r$. -/
@[simp, grind =]
theorem volume_real_multiCutInterval {N : ℕ} {w : Fin (N + 1) → ℝ}
    (r : Fin (N + 1)) (hwr : 0 ≤ w r) :
    volume.real (multiCutInterval N w r) = w r := by
  have hle : cutPoint N w r ≤ cutPoint N w (↑r + 1) := by rw [cutPoint_succ]; linarith
  rw [multiCutInterval_def]
  split_ifs with hr
  · have hle0 : cutPoint N w 0 ≤ cutPoint N w 1 := by simpa [hr] using hle
    rw [Real.volume_real_Icc_of_le hle0]
    simpa [hr] using cutPoint_succ_sub N w r
  · rw [Real.volume_real_Ioc_of_le hle, cutPoint_succ_sub]

/-- If $w_r = 0$, the real Lebesgue measure of `multiCutInterval` at $r$ is $0$. -/
theorem volume_real_multiCutInterval_of_eq_zero {N : ℕ} {w : Fin (N + 1) → ℝ}
    {r : Fin (N + 1)} (hwr : w r = 0) : volume.real (multiCutInterval N w r) = 0 := by
  rw [volume_real_multiCutInterval r (le_of_eq hwr.symm), hwr]

/-- For any width vectors $w, w'$ and index $r \in \mathrm{Fin}(N + 1)$, the symmetric difference
$I_r(w) \triangle I_r(w')$ of `multiCutInterval` has finite Lebesgue measure. -/
theorem volume_symmDiff_multiCutInterval_ne_top (N : ℕ) (w w' : Fin (N + 1) → ℝ)
    (r : Fin (N + 1)) :
    volume (symmDiff (multiCutInterval N w r) (multiCutInterval N w' r)) ≠ ⊤ := by
  rw [multiCutInterval_def, multiCutInterval_def]
  split_ifs with hr
  · exact measure_ne_top_of_subset
      (symmDiff_Icc_subset_union_Icc_min_max _ _ _ _)
      (volume_union_Icc_min_max_ne_top _ _ _ _)
  · exact measure_ne_top_of_subset
      (symmDiff_Ioc_subset_union_Icc_min_max _ _ _ _)
      (volume_union_Icc_min_max_ne_top _ _ _ _)

/-- For any width vectors $w, w'$ and index $r \in \mathrm{Fin}(N + 1)$, the real Lebesgue measure
of $I_r(w) \triangle I_r(w')$ is at most $|c_r(w) - c_r(w')| + |c_{r+1}(w) - c_{r+1}(w')|$. -/
theorem volume_real_symmDiff_multiCutInterval_le_abs_cutPoint (N : ℕ) (w w' : Fin (N + 1) → ℝ)
    (r : Fin (N + 1)) :
    volume.real (symmDiff (multiCutInterval N w r) (multiCutInterval N w' r)) ≤
      |cutPoint N w r - cutPoint N w' r| + |cutPoint N w (↑r + 1) - cutPoint N w' (↑r + 1)| := by
  rw [multiCutInterval_def, multiCutInterval_def]
  split_ifs with hr
  · rw [hr]; exact volume_real_symmDiff_Icc_le _ _ _ _
  · exact volume_real_symmDiff_Ioc_le _ _ _ _

/-- For any width vectors $w, w' : \mathrm{Fin}(N + 1) \to \mathbb{R}$ and $m \in \mathbb{N}$,
$|c_m(w) - c_m(w')| \le (N + 1) \cdot \mathrm{dist}(w, w')$ in the $L^\infty$ metric. -/
theorem abs_cutPoint_sub_le (N : ℕ) (w w' : Fin (N + 1) → ℝ) (m : ℕ) :
    |cutPoint N w m - cutPoint N w' m| ≤ ((N : ℝ) + 1) * dist w w' := by
  rw [cutPoint_def, cutPoint_def, ← Finset.sum_sub_distrib]
  calc
    |∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ (s : ℕ) < m), (w s - w' s)| ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ (s : ℕ) < m), |w s - w' s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin (N + 1), |w s - w' s| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    _ ≤ ∑ _s : Fin (N + 1), dist w w' :=
      Finset.sum_le_sum fun s _ ↦ Real.dist_eq (w s) (w' s) ▸ dist_le_pi_dist w w' s
    _ = ((N : ℝ) + 1) * dist w w' := by simp [Nat.cast_add, Nat.cast_one]

/-- For any width vectors $w, w' : \mathrm{Fin}(N + 1) \to \mathbb{R}$ and
$r \in \mathrm{Fin}(N + 1)$, $\lambda(I_r(w) \triangle I_r(w')) \le 2(N + 1)\,\mathrm{dist}(w, w')$.
-/
theorem volume_real_symmDiff_multiCutInterval_le (N : ℕ) (w w' : Fin (N + 1) → ℝ)
    (r : Fin (N + 1)) :
    volume.real (symmDiff (multiCutInterval N w r) (multiCutInterval N w' r)) ≤
      2 * ((N : ℝ) + 1) * dist w w' := by
  linarith [abs_cutPoint_sub_le N w w' r, abs_cutPoint_sub_le N w w' (↑r + 1),
    volume_real_symmDiff_multiCutInterval_le_abs_cutPoint N w w' r]

private theorem measureReal_le_sum_of_subset_biUnion_univ {ι : Type*} [Fintype ι]
    {S : Set ℝ} {F : ι → Set ℝ}
    (hsub : S ⊆ ⋃ r ∈ (Finset.univ : Finset ι), F r)
    (hfin : ∀ r : ι, volume (F r) ≠ ⊤) :
    volume.real S ≤ ∑ r ∈ (Finset.univ : Finset ι), volume.real (F r) :=
  (measureReal_mono hsub
    (measure_biUnion_ne_top Finset.univ.finite_toSet fun r _ ↦ hfin r)).trans
    (measureReal_biUnion_finset_le _ _)

/-- For any width vectors $w, w' : \mathrm{Fin}(N + 1) \to \mathbb{R}$, owner assignment
$\sigma : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$, and piece $j \in \mathrm{Fin}\,k$, the real
Lebesgue measure of $A_j(w, \sigma) \triangle A_j(w', \sigma)$ is bounded above by
$2(N + 1)^2 \cdot \mathrm{dist}(w, w')$. -/
theorem volume_real_symmDiff_multiCutPartition_le (k N : ℕ) (w w' : Fin (N + 1) → ℝ)
    (σ : Fin (N + 1) → Fin k) (j : Fin k) :
    volume.real (symmDiff (multiCutPartition k N w σ j) (multiCutPartition k N w' σ j)) ≤
      2 * ((N : ℝ) + 1) ^ 2 * dist w w' := by
  let D : Fin (N + 1) → Set ℝ := fun r ↦
    if σ r = j then symmDiff (multiCutInterval N w r) (multiCutInterval N w' r) else ∅
  have hsub :
      symmDiff (multiCutPartition k N w σ j) (multiCutPartition k N w' σ j) ⊆
        ⋃ r ∈ (Finset.univ : Finset (Fin (N + 1))), D r := by
    rw [multiCutPartition_apply, multiCutPartition_apply]
    refine (Set.iUnion_symmDiff_iUnion_subset.trans
      (Set.iUnion_mono fun _ ↦ Set.iUnion_symmDiff_iUnion_subset)).trans ?_
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, D] at hx ⊢
    rcases hx with ⟨r, hr, hxr⟩
    exact ⟨r, by simpa [hr] using hxr⟩
  have hfin : ∀ r : Fin (N + 1), volume (D r) ≠ ⊤ := fun r ↦ by
    dsimp only [D]
    split_ifs
    · exact volume_symmDiff_multiCutInterval_ne_top N w w' r
    · simp
  calc
    volume.real (symmDiff (multiCutPartition k N w σ j) (multiCutPartition k N w' σ j)) ≤
        ∑ r ∈ (Finset.univ : Finset (Fin (N + 1))), volume.real (D r) :=
      measureReal_le_sum_of_subset_biUnion_univ hsub hfin
    _ ≤ ∑ _r ∈ (Finset.univ : Finset (Fin (N + 1))), (2 * ((N : ℝ) + 1) * dist w w') := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      dsimp only [D]
      split_ifs
      · exact volume_real_symmDiff_multiCutInterval_le N w w' r
      · simp only [measureReal_empty]; positivity
    _ = 2 * ((N : ℝ) + 1) ^ 2 * dist w w' := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      ring

/-- For any smooth utility $u$ satisfying `IsSmoothUtility`, owner assignment
$\sigma : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$, and piece $j \in \mathrm{Fin}\,k$,
$w \mapsto u(A_j(w, \sigma))$ is uniformly continuous on
`PaperLib.Convexity.barycentricSimplex`. -/
theorem IsSmoothUtility.uniformContinuousOn_multiCutPartition {u : Set ℝ → ℝ}
    (hu : IsSmoothUtility u) (k N : ℕ) (σ : Fin (N + 1) → Fin k) (j : Fin k) :
    UniformContinuousOn (fun w : Fin (N + 1) → ℝ ↦ u (multiCutPartition k N w σ j))
      (barycentricSimplex ℝ (Fin (N + 1))) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := isSmoothUtility_iff.mp hu (ε / 2) (half_pos hε)
  have hden : (0 : ℝ) < 2 * ((N : ℝ) + 1) ^ 2 := by positivity
  refine ⟨δ / (2 * ((N : ℝ) + 1) ^ 2), div_pos hδ hden, fun w hw w' hw' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hvol :
      volume.real (symmDiff (multiCutPartition k N w σ j) (multiCutPartition k N w' σ j)) ≤ δ := by
    calc
      volume.real (symmDiff (multiCutPartition k N w σ j) (multiCutPartition k N w' σ j)) ≤
          2 * ((N : ℝ) + 1) ^ 2 * dist w w' :=
        volume_real_symmDiff_multiCutPartition_le k N w w' σ j
      _ ≤ 2 * ((N : ℝ) + 1) ^ 2 * (δ / (2 * ((N : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdist.le hden.le
      _ = δ := mul_div_cancel₀ δ hden.ne'
  have hle := hbound (multiCutPartition k N w σ j) (multiCutPartition k N w' σ j)
    (measurableSet_multiCutPartition k N w σ j)
    (measurableSet_multiCutPartition k N w' σ j)
    (multiCutPartition_subset_Icc_of_mem_barycentricSimplex hw σ j)
    (multiCutPartition_subset_Icc_of_mem_barycentricSimplex hw' σ j) hvol
  linarith

/-- For any smooth utility $u$ satisfying `IsSmoothUtility`, owner assignment
$\sigma : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$, and piece $j \in \mathrm{Fin}\,k$,
$w \mapsto u(A_j(w, \sigma))$ is continuous on `PaperLib.Convexity.barycentricSimplex`. -/
theorem IsSmoothUtility.continuousOn_multiCutPartition {u : Set ℝ → ℝ}
    (hu : IsSmoothUtility u) (k N : ℕ) (σ : Fin (N + 1) → Fin k) (j : Fin k) :
    ContinuousOn (fun w : Fin (N + 1) → ℝ ↦ u (multiCutPartition k N w σ j))
      (barycentricSimplex ℝ (Fin (N + 1))) :=
  (IsSmoothUtility.uniformContinuousOn_multiCutPartition hu k N σ j).continuousOn

/-- For any smooth utility $u$ satisfying `IsSmoothUtility`, owner assignment
$\sigma : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$, and piece $j \in \mathrm{Fin}\,k$,
$w \mapsto u(A_j(w.\mathrm{weights}, \sigma))$ is continuous on `Convexity.StdSimplex`. -/
theorem IsSmoothUtility.continuous_multiCutPartition_stdSimplex {u : Set ℝ → ℝ}
    (hu : IsSmoothUtility u) (k N : ℕ) (σ : Fin (N + 1) → Fin k) (j : Fin k) :
    Continuous (fun w : _root_.Convexity.StdSimplex ℝ (Fin (N + 1)) ↦
      u (multiCutPartition k N w.weights σ j)) :=
  (IsSmoothUtility.continuousOn_multiCutPartition hu k N σ j).comp_continuous
    (_root_.Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (N + 1))).continuous
    weights_mem_barycentricSimplex

/-- If $\sigma, \sigma' : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$ agree on all coordinates $r$
with $w_r \ne 0$, then $A_j(w, \sigma) \triangle A_j(w, \sigma')$ lies in the union of basic
intervals $I_r(w)$ with $w_r = 0$. -/
theorem symmDiff_multiCutPartition_label_subset {k N : ℕ} {w : Fin (N + 1) → ℝ}
    {σ σ' : Fin (N + 1) → Fin k} (hσσ' : ∀ r : Fin (N + 1), w r ≠ 0 → σ r = σ' r)
    (j : Fin k) :
    symmDiff (multiCutPartition k N w σ j) (multiCutPartition k N w σ' j) ⊆
      ⋃ r ∈ (Finset.univ : Finset (Fin (N + 1))),
        if w r = 0 then multiCutInterval N w r else ∅ := by
  intro x hx
  simp only [Set.mem_symmDiff, mem_multiCutPartition_iff, not_exists, not_and] at hx
  simp only [Set.mem_iUnion, Finset.mem_univ]
  rcases hx with ⟨⟨r, hr, hxr⟩, hnot⟩ | ⟨⟨r, hr, hxr⟩, hnot⟩
  · have hwr : w r = 0 := by_contra fun hne ↦ hnot r (hσσ' r hne ▸ hr) hxr
    exact ⟨r, by simpa [hwr] using hxr⟩
  · have hwr : w r = 0 := by_contra fun hne ↦ hnot r ((hσσ' r hne).trans hr) hxr
    exact ⟨r, by simpa [hwr] using hxr⟩

/-- If $\sigma, \sigma' : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$ agree on all coordinates $r$
with $w_r \ne 0$, then $A_j(w, \sigma) \triangle A_j(w, \sigma')$ has real Lebesgue measure $0$. -/
theorem volume_real_symmDiff_multiCutPartition_eq_zero_of_eq_of_ne_zero {k N : ℕ}
    {w : Fin (N + 1) → ℝ} {σ σ' : Fin (N + 1) → Fin k}
    (hσσ' : ∀ r : Fin (N + 1), w r ≠ 0 → σ r = σ' r) (j : Fin k) :
    volume.real (symmDiff (multiCutPartition k N w σ j) (multiCutPartition k N w σ' j)) = 0 := by
  let Z : Fin (N + 1) → Set ℝ := fun r ↦ if w r = 0 then multiCutInterval N w r else ∅
  have hfin : ∀ r : Fin (N + 1), volume (Z r) ≠ ⊤ := fun r ↦ by
    dsimp only [Z]
    split_ifs
    · exact measure_ne_top_of_subset (multiCutInterval_subset_Icc_cutPoint N w r)
        measure_Icc_lt_top.ne
    · simp
  refine le_antisymm ?_ measureReal_nonneg
  calc
    volume.real (symmDiff (multiCutPartition k N w σ j) (multiCutPartition k N w σ' j)) ≤
        ∑ r ∈ (Finset.univ : Finset (Fin (N + 1))), volume.real (Z r) :=
      measureReal_le_sum_of_subset_biUnion_univ
        (symmDiff_multiCutPartition_label_subset hσσ' j) hfin
    _ = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      dsimp only [Z]
      split_ifs with hwr
      · exact volume_real_multiCutInterval_of_eq_zero hwr
      · simp

/-- For any smooth utility $u$ satisfying `IsSmoothUtility` and $w \in \Delta^N$, if $\sigma$ and
$\sigma'$ agree on all coordinates $r$ with $w_r \ne 0$, then
$u(A_j(w, \sigma)) = u(A_j(w, \sigma'))$ for every piece $j \in \mathrm{Fin}\,k$. -/
theorem IsSmoothUtility.multiCutPartition_congr {u : Set ℝ → ℝ} (hu : IsSmoothUtility u)
    {k N : ℕ} {w : Fin (N + 1) → ℝ} (hw : w ∈ barycentricSimplex ℝ (Fin (N + 1)))
    {σ σ' : Fin (N + 1) → Fin k} (hσσ' : ∀ r : Fin (N + 1), w r ≠ 0 → σ r = σ' r)
    (j : Fin k) :
    u (multiCutPartition k N w σ j) = u (multiCutPartition k N w σ' j) :=
  hu.eq_of_measureReal_symmDiff_eq_zero
    (measurableSet_multiCutPartition k N w σ j)
    (measurableSet_multiCutPartition k N w σ' j)
    (multiCutPartition_subset_Icc_of_mem_barycentricSimplex hw σ j)
    (multiCutPartition_subset_Icc_of_mem_barycentricSimplex hw σ' j)
    (volume_real_symmDiff_multiCutPartition_eq_zero_of_eq_of_ne_zero hσσ' j)

end MultiCutContinuityAndZeroWidth

section CompactnessReduction

open PaperLib.Convexity

/-- The total consensus discrepancy of $A(w, \sigma)$ across $n$ utilities $u_0, \dots, u_{n-1}$
and all pairs of pieces $j, \ell \in \mathrm{Fin}\,k$. -/
def multiCutDiscrepancy (n k N : ℕ) (u : Fin n → Set ℝ → ℝ) (σ : Fin (N + 1) → Fin k)
    (w : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin k, ∑ ℓ : Fin k,
    |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ)|

/-- Explicit definitional formula for `multiCutDiscrepancy`. -/
theorem multiCutDiscrepancy_def (n k N : ℕ) (u : Fin n → Set ℝ → ℝ) (σ : Fin (N + 1) → Fin k) :
    multiCutDiscrepancy n k N u σ = fun w ↦
      ∑ i : Fin n, ∑ j : Fin k, ∑ ℓ : Fin k,
        |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ)| := (rfl)

/-- Pointwise evaluation formula for `multiCutDiscrepancy` at width vector $w$. -/
theorem multiCutDiscrepancy_apply (n k N : ℕ) (u : Fin n → Set ℝ → ℝ) (σ : Fin (N + 1) → Fin k)
    (w : Fin (N + 1) → ℝ) :
    multiCutDiscrepancy n k N u σ w =
      ∑ i : Fin n, ∑ j : Fin k, ∑ ℓ : Fin k,
        |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ)| := (rfl)

/-- The consensus discrepancy `multiCutDiscrepancy` is always nonnegative. -/
theorem multiCutDiscrepancy_nonneg (n k N : ℕ) (u : Fin n → Set ℝ → ℝ)
    (σ : Fin (N + 1) → Fin k) (w : Fin (N + 1) → ℝ) :
    0 ≤ multiCutDiscrepancy n k N u σ w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Each utility difference $\lvert u_i(A_j(w, \sigma)) - u_i(A_\ell(w, \sigma)) \rvert$ is bounded
above by `multiCutDiscrepancy`. -/
theorem abs_utility_sub_le_multiCutDiscrepancy {n k N : ℕ} (u : Fin n → Set ℝ → ℝ)
    (σ : Fin (N + 1) → Fin k) (w : Fin (N + 1) → ℝ) (i : Fin n) (j ℓ : Fin k) :
    |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ)| ≤
      multiCutDiscrepancy n k N u σ w := by
  rw [multiCutDiscrepancy_apply]
  refine (Finset.single_le_sum
    (f := fun ℓ' ↦ |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ')|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ℓ)).trans ?_
  refine (Finset.single_le_sum
    (f := fun j' ↦ ∑ ℓ' : Fin k,
      |u i (multiCutPartition k N w σ j') - u i (multiCutPartition k N w σ ℓ')|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum
    (f := fun i' ↦ ∑ j' : Fin k, ∑ ℓ' : Fin k,
      |u i' (multiCutPartition k N w σ j') - u i' (multiCutPartition k N w σ ℓ')|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)

/-- If every utility difference $\lvert u_i(A_j(w, \sigma)) - u_i(A_\ell(w, \sigma)) \rvert$ is at
most $\varepsilon$, then `multiCutDiscrepancy` is at most $n k^2 \varepsilon$. -/
theorem multiCutDiscrepancy_le_of_forall_abs_sub_le {n k N : ℕ} {u : Fin n → Set ℝ → ℝ}
    {σ : Fin (N + 1) → Fin k} {w : Fin (N + 1) → ℝ} {ε : ℝ}
    (h : ∀ (i : Fin n) (j ℓ : Fin k),
      |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ)| ≤ ε) :
    multiCutDiscrepancy n k N u σ w ≤ (n : ℝ) * (k : ℝ) ^ 2 * ε := by
  rw [multiCutDiscrepancy_apply]
  calc
    (∑ i : Fin n, ∑ j : Fin k, ∑ ℓ : Fin k,
        |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ)|) ≤
        ∑ _i : Fin n, ∑ _j : Fin k, ∑ _ℓ : Fin k, ε :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ℓ _ ↦ h i j ℓ
    _ = (n : ℝ) * (k : ℝ) ^ 2 * ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- If all utilities $u_i$ satisfy `IsSmoothUtility`, then `multiCutDiscrepancy` is continuous on
`PaperLib.Convexity.barycentricSimplex`. -/
theorem continuousOn_multiCutDiscrepancy {n k N : ℕ} {u : Fin n → Set ℝ → ℝ}
    (hu : ∀ i : Fin n, IsSmoothUtility (u i)) (σ : Fin (N + 1) → Fin k) :
    ContinuousOn (multiCutDiscrepancy n k N u σ) (barycentricSimplex ℝ (Fin (N + 1))) := by
  rw [multiCutDiscrepancy_def]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
    continuousOn_finsetSum _ fun ℓ _ ↦
      ((IsSmoothUtility.continuousOn_multiCutPartition (hu i) k N σ j).sub
        (IsSmoothUtility.continuousOn_multiCutPartition (hu i) k N σ ℓ)).abs

/-- For any family of smooth utilities $u_0, \dots, u_{n-1}$ and $k > 0$, there exist
$w^* \in \Delta^N$ and $\sigma^* : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$ minimizing
`multiCutDiscrepancy` globally over all $w \in \Delta^N$ and $\sigma$. -/
theorem exists_min_multiCutDiscrepancy_on_barycentricSimplex {n k N : ℕ} (hk : 0 < k)
    {u : Fin n → Set ℝ → ℝ} (hu : ∀ i : Fin n, IsSmoothUtility (u i)) :
    ∃ wStar ∈ barycentricSimplex ℝ (Fin (N + 1)), ∃ σStar : Fin (N + 1) → Fin k,
      ∀ w ∈ barycentricSimplex ℝ (Fin (N + 1)), ∀ σ : Fin (N + 1) → Fin k,
        multiCutDiscrepancy n k N u σStar wStar ≤ multiCutDiscrepancy n k N u σ w := by
  have hex : ∀ σ : Fin (N + 1) → Fin k,
      ∃ wσ ∈ barycentricSimplex ℝ (Fin (N + 1)),
        ∀ w ∈ barycentricSimplex ℝ (Fin (N + 1)),
          multiCutDiscrepancy n k N u σ wσ ≤ multiCutDiscrepancy n k N u σ w := by
    intro σ
    obtain ⟨wσ, hwσ, hmin⟩ := (isCompact_barycentricSimplex ℝ (Fin (N + 1))).exists_isMinOn
      (barycentricSimplex_nonempty ℝ (Fin (N + 1))) (continuousOn_multiCutDiscrepancy hu σ)
    exact ⟨wσ, hwσ, fun w hw ↦ isMinOn_iff.mp hmin w hw⟩
  choose wMin hwMin hleMin using hex
  have hne : (Finset.univ : Finset (Fin (N + 1) → Fin k)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨σStar, _, hσStar⟩ := Finset.exists_min_image Finset.univ
    (fun σ ↦ multiCutDiscrepancy n k N u σ (wMin σ)) hne
  exact ⟨wMin σStar, hwMin σStar, σStar,
    fun w hw σ ↦ (hσStar σ (Finset.mem_univ σ)).trans (hleMin σ w hw)⟩

/-- If $u_0, \dots, u_{n-1}$ satisfy `IsSmoothUtility` and for every $\varepsilon > 0$ there exist
$w \in \Delta^N$ and $\sigma : \mathrm{Fin}(N + 1) \to \mathrm{Fin}\,k$ with all pairwise utility
differences at most $\varepsilon$, then there exist $w^* \in \Delta^N$ and $\sigma^*$ whose
`multiCutPartition` satisfies `IsConsensusDivision`. -/
theorem exists_isConsensusDivision_multiCutPartition_of_forall_pos {n k N : ℕ}
    {u : Fin n → Set ℝ → ℝ} (hu : ∀ i : Fin n, IsSmoothUtility (u i))
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ w ∈ barycentricSimplex ℝ (Fin (N + 1)), ∃ σ : Fin (N + 1) → Fin k,
        ∀ (i : Fin n) (j ℓ : Fin k),
          |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ)| ≤ ε) :
    ∃ wStar ∈ barycentricSimplex ℝ (Fin (N + 1)), ∃ σStar : Fin (N + 1) → Fin k,
      IsConsensusDivision n k N u (multiCutPartition k N wStar σStar) := by
  obtain ⟨_, _, σ₀, _⟩ := happrox 1 one_pos
  have hk : 0 < k := (σ₀ 0).pos
  obtain ⟨wStar, hwStar, σStar, hmin⟩ := exists_min_multiCutDiscrepancy_on_barycentricSimplex hk hu
  refine ⟨wStar, hwStar, σStar, isConsensusDivision_iff.mpr
    ⟨isCutPartition_multiCutPartition hwStar σStar, fun i j ℓ ↦ ?_⟩⟩
  apply eq_of_abs_sub_nonpos
  refine (abs_utility_sub_le_multiCutDiscrepancy u σStar wStar i j ℓ).trans ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hden : (0 : ℝ) < (n : ℝ) * (k : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨w, hw, σ, hε_bound⟩ := happrox (ε / ((n : ℝ) * (k : ℝ) ^ 2 + 1)) (div_pos hε hden)
  have hle3 :
      (n : ℝ) * (k : ℝ) ^ 2 * (ε / ((n : ℝ) * (k : ℝ) ^ 2 + 1)) ≤
        ((n : ℝ) * (k : ℝ) ^ 2 + 1) * (ε / ((n : ℝ) * (k : ℝ) ^ 2 + 1)) := by
    gcongr; linarith
  rw [mul_div_cancel₀ ε hden.ne'] at hle3
  exact ((hmin w hw σ).trans (multiCutDiscrepancy_le_of_forall_abs_sub_le hε_bound)).trans hle3

/-- Let $u_0, \dots, u_{n-1}$ satisfy `IsSmoothUtility`. If $\varepsilon$-approximate multi-cut
consensus partitions exist on $\Delta^N$ for every $\varepsilon > 0$, then there exists an exact
consensus $1/k$-division of $[0, 1]$ using at most $N$ cuts. -/
theorem exists_isConsensusDivision_of_forall_pos {n k N : ℕ}
    {u : Fin n → Set ℝ → ℝ} (hu : ∀ i : Fin n, IsSmoothUtility (u i))
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ w ∈ barycentricSimplex ℝ (Fin (N + 1)), ∃ σ : Fin (N + 1) → Fin k,
        ∀ (i : Fin n) (j ℓ : Fin k),
          |u i (multiCutPartition k N w σ j) - u i (multiCutPartition k N w σ ℓ)| ≤ ε) :
    ∃ A : Fin k → Set ℝ, IsConsensusDivision n k N u A := by
  obtain ⟨wStar, _, σStar, hcd⟩ :=
    exists_isConsensusDivision_multiCutPartition_of_forall_pos hu happrox
  exact ⟨multiCutPartition k N wStar σStar, hcd⟩

end CompactnessReduction

end Topology.BorsukUlam

end PaperLib
