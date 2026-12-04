/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Local Constancy, Differentiation, and Average-Rate Aggregation for Finite Voronoi Filters

This module develops local constancy and differentiation of tie-free finite Voronoi (argmax and
argmin) filters, together with Voronoi cluster partitions away from pairwise ties and positive
cluster-partition sum and average-rate aggregation built on `ProbabilityTheory.IsClusterPartition`
from `PaperLib.Statistics.Clustering.KMeans`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.Statistics.Clustering.eventuallyEq_filter_argmax_of_ne`,
  `PaperLib.Statistics.Clustering.eventuallyEq_filter_argmin_of_ne`: local constancy of tie-free
  finite Voronoi argmax and argmin filter cells near a base point `x₀`.
- `PaperLib.Statistics.Clustering.eventuallyEq_sum_filter_argmax_of_ne`,
  `PaperLib.Statistics.Clustering.eventuallyEq_sum_filter_argmin_of_ne`: local coincidence of
  moving-cell Voronoi sums with fixed-cell sums evaluated at `x₀`.
- `PaperLib.Statistics.Clustering.hasFDerivAt_sum_filter_argmax_of_ne`,
  `PaperLib.Statistics.Clustering.hasFDerivAt_sum_filter_argmin_of_ne`: Fréchet derivatives of
  tie-free moving-cell Voronoi sums.
- `PaperLib.Statistics.Clustering.hasGradientAt_sum_filter_argmax_of_ne`,
  `PaperLib.Statistics.Clustering.hasGradientAt_sum_filter_argmin_of_ne`: Hilbert-space gradients
  of tie-free moving-cell Voronoi sums.
- `PaperLib.Statistics.Clustering.isClusterPartition_filter_argmax_of_pairwise_ne`,
  `PaperLib.Statistics.Clustering.isClusterPartition_filter_argmin_of_pairwise_ne`: Voronoi argmax
  and argmin filters form a `ProbabilityTheory.IsClusterPartition` away from pairwise ties.
- `PaperLib.Statistics.Clustering.card_mul_le_sum_of_isClusterPartition`,
  `PaperLib.Statistics.Clustering.le_sum_div_card_of_isClusterPartition`,
  `PaperLib.Statistics.Clustering.sum_le_card_mul_of_isClusterPartition`,
  `PaperLib.Statistics.Clustering.sum_div_card_le_of_isClusterPartition`: positive lower and upper
  cluster-partition sum and average-rate aggregation inequalities.

## References

- Qiang Du, Vance Faber, and Max Gunzburger, *Centroidal Voronoi Tessellations: Applications and
  Algorithms*, SIAM Review **41** (1999), no. 4, 637–676, `doi:10.1137/s0036144599352836`.
- Stuart P. Lloyd, *Least squares quantization in PCM*, IEEE Transactions on Information Theory
  **28** (1982), no. 2, 129–137, Zbl 0504.94015.
- James B. MacQueen, *Some methods for classification and analysis of multivariate observations*,
  Proceedings of the Fifth Berkeley Symposium on Mathematical Statistics and Probability, Vol. 1,
  University of California Press, Berkeley, 1967, pp. 281–297.

## Tags

Voronoi filter, argmax, argmin, local constancy, Fréchet derivative, gradient, cluster partition
-/

public section

namespace PaperLib.Statistics.Clustering

open scoped Topology

section VoronoiFilterLocalConstancy

private lemma eventually_le_iff_of_continuousAt_ne {E : Type*} [TopologicalSpace E]
    {f g : E → ℝ} {x₀ : E} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (hne : g x₀ ≠ f x₀) :
    ∀ᶠ x in 𝓝 x₀, (f x ≤ g x ↔ f x₀ ≤ g x₀) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hfa : ∀ᶠ x in 𝓝 x₀, g x < f x := hg.eventually_lt hf hlt
    exact hfa.mono fun x hx ↦ by
      constructor
      · intro hle; exact False.elim (not_le_of_gt hx hle)
      · intro hle0; exact False.elim (not_le_of_gt hlt hle0)
  · have hfa : ∀ᶠ x in 𝓝 x₀, f x < g x := hf.eventually_lt hg hlt
    exact hfa.mono fun x hx ↦ by
      constructor
      · intro _; exact le_of_lt hlt
      · intro _; exact le_of_lt hx

/-- Away from ties at `x₀`, the finite argmax Voronoi filter `j ↦ ∀ k, g k j x ≤ g i j x` is
locally constant on a neighborhood of `x₀`. -/
theorem eventuallyEq_filter_argmax_of_ne {E α β : Type*} [TopologicalSpace E] [Finite α]
    [Fintype β] (g : α → β → E → ℝ) (i : α) (x₀ : E)
    (hg : ∀ a b, ContinuousAt (g a b) x₀)
    (hne : ∀ j : β, ∀ k ≠ i, g i j x₀ ≠ g k j x₀)
    [dec : ∀ x, DecidablePred (fun j ↦ ∀ k, g k j x ≤ g i j x)] :
    ∀ᶠ x in 𝓝 x₀,
      (@Finset.filter _ (fun j ↦ ∀ k, g k j x ≤ g i j x) (dec x) Finset.univ) =
        @Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ := by
  have hall : ∀ᶠ x in 𝓝 x₀, ∀ j : β, ∀ k : α, (g k j x ≤ g i j x ↔ g k j x₀ ≤ g i j x₀) := by
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro k
    by_cases hki : k = i
    · subst hki
      exact Filter.Eventually.of_forall fun _ ↦ by simp only [le_refl]
    · exact eventually_le_iff_of_continuousAt_ne (hg k j) (hg i j) (hne j k hki)
  exact hall.mono fun x hx ↦ Finset.filter_congr fun j _ ↦ forall_congr' fun k ↦ hx j k

/-- Away from ties at `x₀`, the finite argmin Voronoi filter `j ↦ ∀ k, g i j x ≤ g k j x` is
locally constant on a neighborhood of `x₀`. -/
theorem eventuallyEq_filter_argmin_of_ne {E α β : Type*} [TopologicalSpace E] [Finite α]
    [Fintype β] (g : α → β → E → ℝ) (i : α) (x₀ : E)
    (hg : ∀ a b, ContinuousAt (g a b) x₀)
    (hne : ∀ j : β, ∀ k ≠ i, g i j x₀ ≠ g k j x₀)
    [dec : ∀ x, DecidablePred (fun j ↦ ∀ k, g i j x ≤ g k j x)] :
    ∀ᶠ x in 𝓝 x₀,
      (@Finset.filter _ (fun j ↦ ∀ k, g i j x ≤ g k j x) (dec x) Finset.univ) =
        @Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ := by
  classical
  have hneg := eventuallyEq_filter_argmax_of_ne (fun a b x ↦ -g a b x) i x₀
    (fun a b ↦ (hg a b).neg) (fun j k hki h ↦ hne j k hki (neg_inj.mp h))
  refine hneg.mono fun x hx ↦ ?_
  convert hx using 1 <;>
  · refine Finset.filter_congr fun j _ ↦ ?_
    simp only [neg_le_neg_iff]

/-- Near a tie-free point `x₀`, the moving-cell sum over the argmax Voronoi filter agrees locally
with the fixed-cell sum evaluated at `x₀`. -/
theorem eventuallyEq_sum_filter_argmax_of_ne {E α β : Type*} [TopologicalSpace E] [Finite α]
    [Fintype β] (g : α → β → E → ℝ) (i : α) (x₀ : E)
    (hg : ∀ a b, ContinuousAt (g a b) x₀)
    (hne : ∀ j : β, ∀ k ≠ i, g i j x₀ ≠ g k j x₀) (h : β → E → ℝ)
    [dec : ∀ x, DecidablePred (fun j ↦ ∀ k, g k j x ≤ g i j x)] :
    (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x ≤ g i j x) (dec x) Finset.univ),
        h j x) =ᶠ[𝓝 x₀]
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ),
        h j x) :=
  (eventuallyEq_filter_argmax_of_ne g i x₀ hg hne).mono fun x hx ↦ by
    dsimp only
    rw [hx]

/-- Near a tie-free point `x₀`, the moving-cell sum over the argmin Voronoi filter agrees locally
with the fixed-cell sum evaluated at `x₀`. -/
theorem eventuallyEq_sum_filter_argmin_of_ne {E α β : Type*} [TopologicalSpace E] [Finite α]
    [Fintype β] (g : α → β → E → ℝ) (i : α) (x₀ : E)
    (hg : ∀ a b, ContinuousAt (g a b) x₀)
    (hne : ∀ j : β, ∀ k ≠ i, g i j x₀ ≠ g k j x₀) (h : β → E → ℝ)
    [dec : ∀ x, DecidablePred (fun j ↦ ∀ k, g i j x ≤ g k j x)] :
    (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x ≤ g k j x) (dec x) Finset.univ),
        h j x) =ᶠ[𝓝 x₀]
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ),
        h j x) :=
  (eventuallyEq_filter_argmin_of_ne g i x₀ hg hne).mono fun x hx ↦ by
    dsimp only
    rw [hx]

end VoronoiFilterLocalConstancy

section VoronoiFilterDifferentiation

/-- At a tie-free point `x₀`, the moving-cell sum over an argmax Voronoi filter has Fréchet
derivative equal to the sum of the termwise Fréchet derivatives over the cell at `x₀`. -/
theorem hasFDerivAt_sum_filter_argmax_of_ne {E α β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite α] [Fintype β] (g : α → β → E → ℝ) (i : α) (x₀ : E)
    (hg : ∀ a b, ContinuousAt (g a b) x₀)
    (hne : ∀ j : β, ∀ k ≠ i, g i j x₀ ≠ g k j x₀)
    {h : β → E → ℝ} {h' : β → E →L[ℝ] ℝ}
    [dec : ∀ x, DecidablePred (fun j ↦ ∀ k, g k j x ≤ g i j x)]
    (hh : ∀ j ∈ @Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ,
      HasFDerivAt (h j) (h' j) x₀) :
    HasFDerivAt
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x ≤ g i j x) (dec x) Finset.univ),
        h j x)
      (∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ),
        h' j) x₀ := by
  have hsum : HasFDerivAt
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ),
        h j x)
      (∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ),
        h' j) x₀ :=
    HasFDerivAt.fun_sum hh
  exact hsum.congr_of_eventuallyEq (eventuallyEq_sum_filter_argmax_of_ne g i x₀ hg hne h)

/-- At a tie-free point `x₀`, the moving-cell sum over an argmin Voronoi filter has Fréchet
derivative equal to the sum of the termwise Fréchet derivatives over the cell at `x₀`. -/
theorem hasFDerivAt_sum_filter_argmin_of_ne {E α β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite α] [Fintype β] (g : α → β → E → ℝ) (i : α) (x₀ : E)
    (hg : ∀ a b, ContinuousAt (g a b) x₀)
    (hne : ∀ j : β, ∀ k ≠ i, g i j x₀ ≠ g k j x₀)
    {h : β → E → ℝ} {h' : β → E →L[ℝ] ℝ}
    [dec : ∀ x, DecidablePred (fun j ↦ ∀ k, g i j x ≤ g k j x)]
    (hh : ∀ j ∈ @Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ,
      HasFDerivAt (h j) (h' j) x₀) :
    HasFDerivAt
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x ≤ g k j x) (dec x) Finset.univ),
        h j x)
      (∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ),
        h' j) x₀ := by
  have hsum : HasFDerivAt
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ),
        h j x)
      (∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ),
        h' j) x₀ :=
    HasFDerivAt.fun_sum hh
  exact hsum.congr_of_eventuallyEq (eventuallyEq_sum_filter_argmin_of_ne g i x₀ hg hne h)

/-- At a tie-free point `x₀` in a real Hilbert space, the moving-cell sum over an argmax Voronoi
filter has gradient equal to the sum of the termwise gradients over the cell at `x₀`. -/
theorem hasGradientAt_sum_filter_argmax_of_ne {E α β : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Finite α] [Fintype β]
    (g : α → β → E → ℝ) (i : α) (x₀ : E)
    (hg : ∀ a b, ContinuousAt (g a b) x₀)
    (hne : ∀ j : β, ∀ k ≠ i, g i j x₀ ≠ g k j x₀)
    {h : β → E → ℝ} {h' : β → E}
    [dec : ∀ x, DecidablePred (fun j ↦ ∀ k, g k j x ≤ g i j x)]
    (hh : ∀ j ∈ @Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ,
      HasGradientAt (h j) (h' j) x₀) :
    HasGradientAt
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x ≤ g i j x) (dec x) Finset.univ),
        h j x)
      (∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ),
        h' j) x₀ := by
  have hfd : HasFDerivAt
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x ≤ g i j x) (dec x) Finset.univ),
        h j x)
      (∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec x₀) Finset.univ),
        InnerProductSpace.toDual ℝ E (h' j)) x₀ :=
    hasFDerivAt_sum_filter_argmax_of_ne g i x₀ hg hne fun j hj ↦ (hh j hj).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact hfd

/-- At a tie-free point `x₀` in a real Hilbert space, the moving-cell sum over an argmin Voronoi
filter has gradient equal to the sum of the termwise gradients over the cell at `x₀`. -/
theorem hasGradientAt_sum_filter_argmin_of_ne {E α β : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Finite α] [Fintype β]
    (g : α → β → E → ℝ) (i : α) (x₀ : E)
    (hg : ∀ a b, ContinuousAt (g a b) x₀)
    (hne : ∀ j : β, ∀ k ≠ i, g i j x₀ ≠ g k j x₀)
    {h : β → E → ℝ} {h' : β → E}
    [dec : ∀ x, DecidablePred (fun j ↦ ∀ k, g i j x ≤ g k j x)]
    (hh : ∀ j ∈ @Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ,
      HasGradientAt (h j) (h' j) x₀) :
    HasGradientAt
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x ≤ g k j x) (dec x) Finset.univ),
        h j x)
      (∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ),
        h' j) x₀ := by
  have hfd : HasFDerivAt
      (fun x ↦ ∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x ≤ g k j x) (dec x) Finset.univ),
        h j x)
      (∑ j ∈ (@Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec x₀) Finset.univ),
        InnerProductSpace.toDual ℝ E (h' j)) x₀ :=
    hasFDerivAt_sum_filter_argmin_of_ne g i x₀ hg hne fun j hj ↦ (hh j hj).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact hfd

end VoronoiFilterDifferentiation

section VoronoiClusterPartition

/-- Away from pairwise ties at `x₀`, the argmax Voronoi filter family forms a
`ProbabilityTheory.IsClusterPartition` of `Finset.univ : Finset β` indexed by
`Finset.univ : Finset α`. -/
theorem isClusterPartition_filter_argmax_of_pairwise_ne {E α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [DecidableEq β] (g : α → β → E → ℝ) (x₀ : E)
    (hne : ∀ j : β, ∀ i k : α, i ≠ k → g i j x₀ ≠ g k j x₀)
    [dec : ∀ i, DecidablePred (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀)] :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset β) (Finset.univ : Finset α)
      (fun i ↦ @Finset.filter _ (fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) (dec i) Finset.univ) := by
  refine ⟨?_, ?_⟩
  · ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image (Finset.univ : Finset α) (fun i ↦ g i j x₀) Finset.univ_nonempty
    exact ⟨i, fun k ↦ hi k (Finset.mem_univ k)⟩
  · intro i₁ _ i₂ _ hne_i
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne j i₁ i₂ hne_i (le_antisymm (hj₂ i₁) (hj₁ i₂))

/-- Away from pairwise ties at `x₀`, the argmin Voronoi filter family forms a
`ProbabilityTheory.IsClusterPartition` of `Finset.univ : Finset β` indexed by
`Finset.univ : Finset α`. -/
theorem isClusterPartition_filter_argmin_of_pairwise_ne {E α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [DecidableEq β] (g : α → β → E → ℝ) (x₀ : E)
    (hne : ∀ j : β, ∀ i k : α, i ≠ k → g i j x₀ ≠ g k j x₀)
    [dec : ∀ i, DecidablePred (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀)] :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset β) (Finset.univ : Finset α)
      (fun i ↦ @Finset.filter _ (fun j ↦ ∀ k, g i j x₀ ≤ g k j x₀) (dec i) Finset.univ) := by
  refine ⟨?_, ?_⟩
  · ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_min_image (Finset.univ : Finset α) (fun i ↦ g i j x₀) Finset.univ_nonempty
    exact ⟨i, fun k ↦ hi k (Finset.mem_univ k)⟩
  · intro i₁ _ i₂ _ hne_i
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne j i₁ i₂ hne_i (le_antisymm (hj₁ i₂) (hj₂ i₁))

end VoronoiClusterPartition

section ClusterPartitionAggregation

/-- Lower sum aggregation over a `ProbabilityTheory.IsClusterPartition`: if every cluster `V c`
(`c ∈ C`) satisfies `(V c).card * γ ≤ ∑ j ∈ V c, w j`, then `S.card * γ ≤ ∑ j ∈ S, w j`. -/
theorem card_mul_le_sum_of_isClusterPartition {α β : Type*} [DecidableEq β] {S : Finset β}
    {C : Finset α} {V : α → Finset β} (hV : ProbabilityTheory.IsClusterPartition S C V)
    {w : β → ℝ} {γ : ℝ} (h : ∀ c ∈ C, ((V c).card : ℝ) * γ ≤ ∑ j ∈ V c, w j) :
    (S.card : ℝ) * γ ≤ ∑ j ∈ S, w j := by
  rw [← hV.card_sum, Nat.cast_sum, Finset.sum_mul, hV.sum_biUnion]
  exact Finset.sum_le_sum h

/-- Lower average-rate aggregation over a `ProbabilityTheory.IsClusterPartition`: if `S` is
nonempty and every nonempty cluster `V c` (`c ∈ C`) has average weight at least `γ`, then the
global average over `S` is at least `γ`. -/
theorem le_sum_div_card_of_isClusterPartition {α β : Type*} [DecidableEq β] {S : Finset β}
    {C : Finset α} {V : α → Finset β} (hV : ProbabilityTheory.IsClusterPartition S C V)
    (hS : S.Nonempty) {w : β → ℝ} {γ : ℝ}
    (h : ∀ c ∈ C, (V c).Nonempty → γ ≤ (∑ j ∈ V c, w j) / ((V c).card : ℝ)) :
    γ ≤ (∑ j ∈ S, w j) / (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [le_div_iff₀ hSpos, mul_comm]
  refine card_mul_le_sum_of_isClusterPartition hV fun c hc ↦ ?_
  by_cases hVc : (V c).Nonempty
  · have hVcpos : (0 : ℝ) < ((V c).card : ℝ) := Nat.cast_pos.mpr hVc.card_pos
    rw [mul_comm]
    exact (le_div_iff₀ hVcpos).mp (h c hc hVc)
  · rw [Finset.not_nonempty_iff_eq_empty] at hVc
    simp [hVc]

/-- Upper sum aggregation over a `ProbabilityTheory.IsClusterPartition`: if every cluster `V c`
(`c ∈ C`) satisfies `∑ j ∈ V c, w j ≤ (V c).card * γ`, then `∑ j ∈ S, w j ≤ S.card * γ`. -/
theorem sum_le_card_mul_of_isClusterPartition {α β : Type*} [DecidableEq β] {S : Finset β}
    {C : Finset α} {V : α → Finset β} (hV : ProbabilityTheory.IsClusterPartition S C V)
    {w : β → ℝ} {γ : ℝ} (h : ∀ c ∈ C, ∑ j ∈ V c, w j ≤ ((V c).card : ℝ) * γ) :
    ∑ j ∈ S, w j ≤ (S.card : ℝ) * γ := by
  rw [← hV.card_sum, Nat.cast_sum, Finset.sum_mul, hV.sum_biUnion]
  exact Finset.sum_le_sum h

/-- Upper average-rate aggregation over a `ProbabilityTheory.IsClusterPartition`: if `S` is
nonempty and every nonempty cluster `V c` (`c ∈ C`) has average weight at most `γ`, then the
global average over `S` is at most `γ`. -/
theorem sum_div_card_le_of_isClusterPartition {α β : Type*} [DecidableEq β] {S : Finset β}
    {C : Finset α} {V : α → Finset β} (hV : ProbabilityTheory.IsClusterPartition S C V)
    (hS : S.Nonempty) {w : β → ℝ} {γ : ℝ}
    (h : ∀ c ∈ C, (V c).Nonempty → (∑ j ∈ V c, w j) / ((V c).card : ℝ) ≤ γ) :
    (∑ j ∈ S, w j) / (S.card : ℝ) ≤ γ := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [div_le_iff₀ hSpos, mul_comm]
  refine sum_le_card_mul_of_isClusterPartition hV fun c hc ↦ ?_
  by_cases hVc : (V c).Nonempty
  · have hVcpos : (0 : ℝ) < ((V c).card : ℝ) := Nat.cast_pos.mpr hVc.card_pos
    rw [mul_comm]
    exact (div_le_iff₀ hVcpos).mp (h c hc hVc)
  · rw [Finset.not_nonempty_iff_eq_empty] at hVc
    simp [hVc]

end ClusterPartitionAggregation

section NonVacuity

private def demoScore (a j : Fin 2) (x : ℝ) : ℝ :=
  if a = 0 then (j : ℝ) * x else (j : ℝ) + 1

private lemma continuousAt_demoScore (a j : Fin 2) (x₀ : ℝ) :
    ContinuousAt (demoScore a j) x₀ := by
  unfold demoScore
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    exact continuousAt_const.mul continuousAt_id
  · simp only [ha, ↓reduceIte]
    exact continuousAt_const

private lemma hasGradientAt_id_real (x₀ : ℝ) :
    HasGradientAt (fun x : ℝ ↦ x) (1 : ℝ) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : (InnerProductSpace.toDual ℝ ℝ) (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [InnerProductSpace.toDual_apply_apply]
  rw [h]
  exact hasFDerivAt_id x₀

example :
    ∃ (g : Fin 2 → Fin 2 → ℝ → ℝ) (x₀ : ℝ) (h : Fin 2 → ℝ → ℝ) (h' : Fin 2 → ℝ),
      ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 2))
        (Finset.univ : Finset (Fin 2))
        (fun i ↦ Finset.univ.filter fun j ↦ ∀ k, g k j x₀ ≤ g i j x₀) ∧
      HasGradientAt
        (fun x ↦ ∑ j ∈ Finset.univ.filter fun j ↦ ∀ k, g k j x ≤ g 0 j x, h j x)
        (∑ j ∈ Finset.univ.filter fun j ↦ ∀ k, g k j x₀ ≤ g 0 j x₀, h' j) x₀ ∧
      (1 : ℝ) ≤ (∑ j ∈ (Finset.univ : Finset (Fin 2)), h j x₀) /
        ((Finset.univ : Finset (Fin 2)).card : ℝ) := by
  let h : Fin 2 → ℝ → ℝ := fun _ x ↦ x
  let h' : Fin 2 → ℝ := fun _ ↦ 1
  have hne : ∀ j : Fin 2, ∀ i k : Fin 2, i ≠ k → demoScore i j 3 ≠ demoScore k j 3 := by
    intro j i k hik
    fin_cases j <;> fin_cases i <;> fin_cases k <;> simp_all [demoScore] <;> norm_num
  have hpart : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 2))
      (Finset.univ : Finset (Fin 2))
      (fun i ↦ Finset.univ.filter fun j ↦ ∀ k, demoScore k j 3 ≤ demoScore i j 3) :=
    isClusterPartition_filter_argmax_of_pairwise_ne demoScore 3 hne
  refine ⟨demoScore, 3, h, h', hpart, ?_, ?_⟩
  · exact hasGradientAt_sum_filter_argmax_of_ne demoScore 0 3
      (fun a j ↦ continuousAt_demoScore a j 3) (fun j k hk ↦ hne j 0 k hk.symm)
      fun _ _ ↦ hasGradientAt_id_real 3
  · refine le_sum_div_card_of_isClusterPartition hpart Finset.univ_nonempty ?_
    intro c _ hc
    have hge : ∀ j ∈ Finset.univ.filter fun j ↦ ∀ k, demoScore k j 3 ≤ demoScore c j 3,
        (1 : ℝ) ≤ h j 3 := fun _ _ ↦ by norm_num [h]
    have hsum := Finset.sum_le_sum hge
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact (le_div_iff₀ (Nat.cast_pos.mpr hc.card_pos)).mpr (by simpa only [one_mul] using hsum)

end NonVacuity

end PaperLib.Statistics.Clustering
