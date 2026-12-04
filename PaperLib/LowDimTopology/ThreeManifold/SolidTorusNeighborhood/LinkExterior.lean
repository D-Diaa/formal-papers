module

public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Link.Exterior

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Link Exterior Frontier Decomposition, Half-Radius Interior Placement, and Reindexing

This module develops general point-set and manifold-with-boundary properties of link exteriors
`TauCeti.linkExterior` associated with solid-torus link neighborhoods
`TauCeti.IsSolidTorusLinkNeighborhood` in topological spaces and topological 3-manifolds:

1. **Frontier decomposition and boundary tori**: compactness and pairwise disjointness of the
   component boundary tori `range (Φ i ∘ SolidTorus.boundaryInclusion)`, together with the
   identification of `interior (linkExterior Φ)` as `(⋃ i, range (Φ i))ᶜ`, the decomposition of
   `linkExterior Φ` into interior and frontier tori, and the inclusion of each boundary torus in
   `frontier (linkExterior Φ)` in Hausdorff spaces with finitely many components.
2. **Half-radius shrinking and interior placement**: monotonicity of `linkExterior` under
   `TauCeti.SolidTorus.halve`, strict separation of every full-radius boundary torus from the
   closed half-radius solid tori, and placement of every full-radius boundary torus in the
   topological interior and (for Hausdorff topological 3-manifolds) the manifold interior of the
   boundary-collared half-radius link exterior.
3. **Reindexing invariance and single-component specialization**: invariance of
   `IsSolidTorusLinkNeighborhood` and `linkExterior` under component reindexing along equivalences
   `e : ι' ≃ ι`, and reduction of a one-component link exterior and its frontier to
   `TauCeti.knotExterior` and the single boundary torus.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.LowDimTopology.linkExterior_interior_eq_compl_iUnion_range`,
  `PaperLib.LowDimTopology.linkExterior_eq_interior_union_frontier`,
  `PaperLib.LowDimTopology.linkExterior_isCompact_boundaryTorus`,
  `PaperLib.LowDimTopology.linkExterior_boundaryTorus_subset_frontier`,
  `PaperLib.LowDimTopology.linkExterior_pairwiseDisjoint_boundaryTori`: interior/frontier
  decomposition, compactness, and pairwise disjointness of component boundary tori.
* `PaperLib.LowDimTopology.linkExterior_subset_comp_halve`,
  `PaperLib.LowDimTopology.linkExterior_boundaryTorus_subset_compl_halve_range`,
  `PaperLib.LowDimTopology.linkExterior_boundaryTorus_subset_halve_interior`,
  `PaperLib.LowDimTopology.linkExterior_boundaryTorus_mem_manifoldInterior_halve`: half-radius
  exterior enlargement and placement of full-radius boundary tori inside the topological and
  manifold interior of the half-radius link exterior.
* `PaperLib.LowDimTopology.linkNeighborhood_reindex`,
  `PaperLib.LowDimTopology.linkExterior_reindex`,
  `PaperLib.LowDimTopology.linkExterior_singleComponent_eq_knotExterior`: component reindexing
  invariance and one-component reduction to `TauCeti.knotExterior`.

## References

- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, Berkeley,
  CA, 1976, ISBN `0-914098-16-0`.
- M. B. Brown, *Locally Flat Imbeddings of Topological Manifolds*, Ann. of Math. **75** (1962),
  no. 2, 331–341, `doi:10.2307/1970177`.

## Tags

solid torus, link exterior, boundary torus, half-radius collar, 3-manifold
-/

open Set Function Topology Metric TauCeti
open scoped Manifold

namespace PaperLib.LowDimTopology

section LinkExteriorFrontier

variable {X : Type*} [TopologicalSpace X] {ι ι' : Type*}
variable {f : ι → Circle → X} {Φ : ι → SolidTorus → X}

/-- For a finite solid-torus link neighborhood in a Hausdorff space, the topological interior of
the link exterior is the complement of the closed solid tori. -/
public theorem linkExterior_interior_eq_compl_iUnion_range [T2Space X] [Finite ι]
    (h : IsSolidTorusLinkNeighborhood f Φ) :
    interior (linkExterior Φ) = (⋃ i, range (Φ i))ᶜ := by
  have hfr : frontier (linkExterior Φ) = linkExterior Φ \ interior (linkExterior Φ) := by
    rw [frontier, h.isClosed_linkExterior.closure_eq]
  calc
    interior (linkExterior Φ)
        = linkExterior Φ \ (linkExterior Φ \ interior (linkExterior Φ)) :=
      (sdiff_sdiff_eq_self interior_subset).symm
    _ = linkExterior Φ \ frontier (linkExterior Φ) := by rw [hfr]
    _ = linkExterior Φ \ ⋃ i, range (Φ i ∘ SolidTorus.boundaryInclusion) := by
      rw [h.frontier_linkExterior]
    _ = (⋃ i, range (Φ i))ᶜ := linkExterior_sdiff_iUnion_range Φ

/-- For a finite solid-torus link neighborhood in a Hausdorff space, the link exterior decomposes
as the union of the complement of the closed solid tori and the union of the boundary tori. -/
public theorem linkExterior_eq_interior_union_frontier [T2Space X] [Finite ι]
    (h : IsSolidTorusLinkNeighborhood f Φ) :
    linkExterior Φ =
      (⋃ i, range (Φ i))ᶜ ∪ ⋃ i, range (Φ i ∘ SolidTorus.boundaryInclusion) := by
  have hdecomp : interior (linkExterior Φ) ∪ frontier (linkExterior Φ) = linkExterior Φ := by
    rw [frontier, h.isClosed_linkExterior.closure_eq]
    exact union_sdiff_cancel interior_subset
  rw [← hdecomp, linkExterior_interior_eq_compl_iUnion_range h, h.frontier_linkExterior]

/-- Each component boundary torus of a solid-torus link neighborhood is compact. -/
public theorem linkExterior_isCompact_boundaryTorus
    (h : IsSolidTorusLinkNeighborhood f Φ) (i : ι) :
    IsCompact (range (Φ i ∘ SolidTorus.boundaryInclusion)) :=
  isCompact_range (h.neighborhood i).isEmbedding_comp_boundaryInclusion.continuous

/-- Each component boundary torus lies in the frontier of the link exterior. -/
public theorem linkExterior_boundaryTorus_subset_frontier [T2Space X] [Finite ι]
    (h : IsSolidTorusLinkNeighborhood f Φ) (i : ι) :
    range (Φ i ∘ SolidTorus.boundaryInclusion) ⊆ frontier (linkExterior Φ) := by
  rw [h.frontier_linkExterior]
  exact subset_iUnion (fun j ↦ range (Φ j ∘ SolidTorus.boundaryInclusion)) i

/-- The component boundary tori of a solid-torus link neighborhood are pairwise disjoint. -/
public theorem linkExterior_pairwiseDisjoint_boundaryTori
    (h : IsSolidTorusLinkNeighborhood f Φ) :
    Pairwise (Disjoint on fun i ↦ range (Φ i ∘ SolidTorus.boundaryInclusion)) :=
  fun _ _ hij ↦ (h.pairwiseDisjoint_range hij).mono
    (range_comp_subset_range _ _) (range_comp_subset_range _ _)

omit [TopologicalSpace X] in
/-- Shrinking each solid torus to half its meridional radius enlarges the link exterior. -/
public theorem linkExterior_subset_comp_halve (Φ : ι → SolidTorus → X) :
    linkExterior Φ ⊆ linkExterior (fun i ↦ Φ i ∘ SolidTorus.halve) := by
  intro x hx
  rw [mem_linkExterior] at hx ⊢
  intro i hmem
  rcases hmem with ⟨p, hp, rfl⟩
  refine hx i ⟨SolidTorus.halve p, ?_, rfl⟩
  change ‖((SolidTorus.halve p).1 : ℂ)‖ < 1
  rw [SolidTorus.coe_halve_fst, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have hp_lt : ‖(p.1 : ℂ)‖ < 1 := hp
  linarith

/-- Every full-radius boundary torus lies strictly in the complement of the union of the closed
half-radius solid tori. -/
public theorem linkExterior_boundaryTorus_subset_compl_halve_range
    (h : IsSolidTorusLinkNeighborhood f Φ) (i : ι) :
    range (Φ i ∘ SolidTorus.boundaryInclusion) ⊆ (⋃ j, range (Φ j ∘ SolidTorus.halve))ᶜ := by
  rintro x ⟨q, rfl⟩ hx
  rw [mem_iUnion] at hx
  rcases hx with ⟨j, p, hp⟩
  by_cases hji : j = i
  · subst hji
    have heq : SolidTorus.halve p = SolidTorus.boundaryInclusion q :=
      (h.neighborhood j).isEmbedding.injective hp
    have hfst : ((SolidTorus.halve p).1 : ℂ) = ((SolidTorus.boundaryInclusion q).1 : ℂ) :=
      congrArg (fun r : SolidTorus ↦ (r.1 : ℂ)) heq
    rw [SolidTorus.coe_halve_fst, SolidTorus.coe_boundaryInclusion_fst] at hfst
    have hnorm := congrArg norm hfst
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      Circle.norm_coe] at hnorm
    have hp_le : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    linarith
  · exact (h.pairwiseDisjoint_range hji).ne_of_mem
      (mem_range_self (SolidTorus.halve p))
      (mem_range_self (SolidTorus.boundaryInclusion q)) hp

/-- Every full-radius boundary torus lies in the topological interior of the half-radius link
exterior. -/
public theorem linkExterior_boundaryTorus_subset_halve_interior [T2Space X] [Finite ι]
    (h : IsSolidTorusLinkNeighborhood f Φ) (i : ι) :
    range (Φ i ∘ SolidTorus.boundaryInclusion) ⊆
      interior (linkExterior (fun j ↦ Φ j ∘ SolidTorus.halve)) := by
  rw [linkExterior_interior_eq_compl_iUnion_range h.comp_halve]
  exact linkExterior_boundaryTorus_subset_compl_halve_range h i

/-- In a Hausdorff topological 3-manifold, every point on a full-radius boundary torus lies in the
manifold interior of the boundary-collared half-radius link exterior. -/
public theorem linkExterior_boundaryTorus_mem_manifoldInterior_halve
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [Finite ι]
    (h : IsSolidTorusLinkNeighborhood f Φ) (i : ι) (q : Circle × Circle) :
    let := h.exteriorChartedSpace
    (⟨Φ i (SolidTorus.boundaryInclusion q),
      (linkExterior_subset_comp_halve Φ)
        (h.apply_boundaryInclusion_mem_linkExterior i q)⟩ :
      linkExterior (fun j ↦ Φ j ∘ SolidTorus.halve)) ∈
      (𝓡∂ 3).interior (linkExterior (fun j ↦ Φ j ∘ SolidTorus.halve)) := by
  have hint := h.interior_exteriorChartedSpace
  dsimp only at hint ⊢
  rw [hint, mem_preimage]
  exact linkExterior_boundaryTorus_subset_compl_halve_range h i (mem_range_self q)

/-- Reindexing the component labels of a solid-torus link neighborhood along an equivalence
preserves `IsSolidTorusLinkNeighborhood`. -/
public theorem linkNeighborhood_reindex (h : IsSolidTorusLinkNeighborhood f Φ) (e : ι' ≃ ι) :
    IsSolidTorusLinkNeighborhood (f ∘ e) (Φ ∘ e) where
  neighborhood i := h.neighborhood (e i)
  pairwiseDisjoint_range _ _ hij := h.pairwiseDisjoint_range (e.injective.ne hij)

omit [TopologicalSpace X] in
/-- Reindexing the solid-torus family along an equivalence leaves the link exterior unchanged. -/
public theorem linkExterior_reindex (Φ : ι → SolidTorus → X) (e : ι' ≃ ι) :
    linkExterior (Φ ∘ e) = linkExterior Φ := by
  ext x
  simp only [mem_linkExterior, Function.comp_apply]
  exact ⟨fun hx i ↦ by simpa using hx (e.symm i), fun hx i ↦ hx (e i)⟩

/-- For a one-component link, the link exterior coincides with the knot exterior and its frontier
is the single component boundary torus. -/
public theorem linkExterior_singleComponent_eq_knotExterior [Unique ι] [T2Space X]
    (h : IsSolidTorusLinkNeighborhood f Φ) :
    linkExterior Φ = knotExterior (Φ := Φ default) ∧
      frontier (linkExterior Φ) = range (Φ default ∘ SolidTorus.boundaryInclusion) := by
  refine ⟨linkExterior_unique Φ, ?_⟩
  rw [h.frontier_linkExterior]
  ext x
  simp [Unique.exists_iff]

end LinkExteriorFrontier

end PaperLib.LowDimTopology
