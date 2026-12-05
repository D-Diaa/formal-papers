module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.StackedSphere.FacetHypergraph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure

/-!
# Stacked Balls, Stacked Spheres, Dual Graphs, and Linear Stackings

Stacking sequences of dimension $d$, stacked $d$-balls, stacked $d$-spheres, sequence and
intrinsic facet dual graphs $G_d(\sigma)$ and $G_d(K)$, and linear stackings on arbitrary
ambient vertex types without `[DecidableEq ι]` or finiteness assumptions in the definitions,
together with the general boundary-ridge stellar-subdivision transition and the full structure
theorem for stacked balls and stacked spheres across all dimensions $d \ge 0$.

## Main declarations

- **Definitions & APIs**: `IsStackingSeq`, `IsStackedBall`, `IsStackedSphere`, `seqDualGraph`,
  `facetDualGraph`, `IsLinearStackingSeq`, `IsLinearStackedBall`, `IsLinearStackedSphere` in
  `PreAbstractSimplicialComplex`, with `_def`, `@[simp, grind =]` `_iff` / `_adj`, `_iff_finset`,
  and helper-accessor lemmas.
- **Boundary-ridge stellar transition**: `facets_pseudomanifoldBoundary_sup_simplex_insert` and
  `pseudomanifoldBoundary_sup_simplex_insert` for all $d \in \mathbb{N}$ (including $d = 0$).
- **Stacked-ball structure**: `IsStackingSeq.eq_one_of_zero`,
  `IsStackingSeq.existsUnique_fresh_apex`, `IsStackingSeq.ncard_vertices_ofFacets`,
  `IsStackedBall.ncard_vertices`, `IsStackingSeq.isShellingOrder`, `IsStackingSeq.injective`,
  `IsStackingSeq.facets_ofFacets`, `IsStackingSeq.ncard_facets_ofFacets`,
  `IsStackingSeq.finite_faces_ofFacets`, `IsStackingSeq.isFinite_ofFacets`,
  `IsStackingSeq.isPure_ofFacets`, `IsStackingSeq.isShellable_ofFacets`,
  `IsStackingSeq.collapsesTo_point_ofFacets`, `IsStackingSeq.isPseudomanifold_ofFacets`, and
  `IsStackedBall.*` equivalents.
- **Stacked-sphere & combinatorial/topological structure**:
  `IsStackedBall.pseudomanifoldBoundary_sup_simplex_insert`,
  `IsStackedSphere.isCombinatorialSphere`, `IsStackedSphere.finite_faces`,
  `IsStackedSphere.isFinite`, `IsStackedSphere.isPure`,
  `IsStackedSphere.isClosedWeakPseudomanifold`, `IsStackedSphere.isPseudomanifold`,
  `IsStackedSphere.nonempty_homeomorph_sphere_realization`,
  `IsStackingSeq.ncard_facets_pseudomanifoldBoundary`,
  `IsStackingSeq.skeleton_pseudomanifoldBoundary_eq`,
  `IsStackingSeq.vertices_pseudomanifoldBoundary_eq`,
  `IsStackingSeq.ncard_vertices_pseudomanifoldBoundary`, `IsStackedSphere.ncard_vertices_zero`.
- **Relabeling invariance**: `ofFacets_image`, `isStackingSeq_image_iff`,
  `isLinearStackingSeq_image_iff`, `seqDualGraph_image`, `pseudomanifoldBoundary_map`,
  `facetDualGraphMapIso`, `isStackedBall_map_iff`, `isLinearStackedBall_map_iff`,
  `isStackedSphere_map_iff`, `isLinearStackedSphere_map_iff`.
-/

public section

open Finset
open PaperLib.PreAbstractSimplicialComplex (activeComplex map_val_activeComplex)

namespace PreAbstractSimplicialComplex

/-! ### 1. Stacking Sequences, Stacked Balls, Stacked Spheres, Dual Graphs, and Linear Stackings -/

section Definitions

variable {ι : Type*}

/-- An indexed tuple `σ : Fin m → Finset ι` is a *stacking sequence of dimension `d`* if
`0 < m`, every `σ i` has cardinality `d + 1`, and for every `0 < j.1` the attachment intersection
`ofFacetsPrefix σ j ⊓ simplex (σ j)` equals `simplex η` for a free face `η` of `ofFacetsPrefix σ j`
of cardinality `d`. -/
def IsStackingSeq (d : ℕ) {m : ℕ} (σ : Fin m → Finset ι) : Prop :=
  0 < m ∧ (∀ i : Fin m, (σ i).card = d + 1) ∧
    ∀ ⦃j : Fin m⦄, 0 < j.1 →
      ∃ η : Finset ι, (ofFacetsPrefix σ j).IsFreeFace η ∧ η.card = d ∧
        ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsStackingSeq`. -/
theorem isStackingSeq_def (d : ℕ) {m : ℕ} (σ : Fin m → Finset ι) :
    IsStackingSeq d σ ↔
      0 < m ∧ (∀ i : Fin m, (σ i).card = d + 1) ∧
        ∀ ⦃j : Fin m⦄, 0 < j.1 →
          ∃ η : Finset ι, (ofFacetsPrefix σ j).IsFreeFace η ∧ η.card = d ∧
            ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η := by rfl

/-- Characterization of `IsStackingSeq d σ` with explicit index quantification. -/
@[simp, grind =]
theorem isStackingSeq_iff {d m : ℕ} {σ : Fin m → Finset ι} :
    IsStackingSeq d σ ↔
      0 < m ∧ (∀ i : Fin m, (σ i).card = d + 1) ∧
        ∀ j : Fin m, 0 < j.1 →
          ∃ η : Finset ι, (ofFacetsPrefix σ j).IsFreeFace η ∧ η.card = d ∧
            ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η := by rw [isStackingSeq_def]

/-- Positive length accessor for a stacking sequence. -/
theorem IsStackingSeq.pos {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsStackingSeq d σ) :
    0 < m := hσ.1

/-- Facet cardinality accessor for a stacking sequence. -/
theorem IsStackingSeq.card_eq {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsStackingSeq d σ)
    (i : Fin m) : (σ i).card = d + 1 := hσ.2.1 i

/-- Attachment face accessor for step `j` (`0 < j.1`) of a stacking sequence. -/
theorem IsStackingSeq.exists_attachment {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {j : Fin m} (hj : 0 < j.1) :
    ∃ η : Finset ι, (ofFacetsPrefix σ j).IsFreeFace η ∧ η.card = d ∧
      ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η := hσ.2.2 hj

/-- A simplicial precomplex `B` is a *stacked `d`-ball* if `B = ofFacets σ` for some stacking
sequence `σ` of dimension `d`. -/
def IsStackedBall (B : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (σ : Fin m → Finset ι), IsStackingSeq d σ ∧ B = ofFacets σ

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsStackedBall`. -/
theorem isStackedBall_def (B : PreAbstractSimplicialComplex ι) (d : ℕ) :
    B.IsStackedBall d ↔
      ∃ (m : ℕ) (σ : Fin m → Finset ι), IsStackingSeq d σ ∧ B = ofFacets σ := by rfl

/-- Characterization of `B.IsStackedBall d`. -/
@[simp, grind =] theorem isStackedBall_iff {B : PreAbstractSimplicialComplex ι} {d : ℕ} :
    B.IsStackedBall d ↔
      ∃ (m : ℕ) (σ : Fin m → Finset ι), IsStackingSeq d σ ∧ B = ofFacets σ := by rfl

/-- A `d`-dimensional stacking sequence generates a stacked `d`-ball. -/
theorem IsStackingSeq.isStackedBall {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsStackingSeq d σ) :
    (ofFacets σ).IsStackedBall d := ⟨m, σ, hσ, rfl⟩

/-- A simplicial precomplex `S` is a *stacked `d`-sphere* if `S = B.pseudomanifoldBoundary (d + 1)`
for some stacked `(d + 1)`-ball `B`. -/
def IsStackedSphere (S : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ B : PreAbstractSimplicialComplex ι,
    B.IsStackedBall (d + 1) ∧ S = B.pseudomanifoldBoundary (d + 1)

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsStackedSphere`. -/
theorem isStackedSphere_def (S : PreAbstractSimplicialComplex ι) (d : ℕ) :
    S.IsStackedSphere d ↔
      ∃ B : PreAbstractSimplicialComplex ι,
        B.IsStackedBall (d + 1) ∧ S = B.pseudomanifoldBoundary (d + 1) := by rfl

/-- Characterization of `S.IsStackedSphere d`. -/
@[simp, grind =] theorem isStackedSphere_iff {S : PreAbstractSimplicialComplex ι} {d : ℕ} :
    S.IsStackedSphere d ↔
      ∃ B : PreAbstractSimplicialComplex ι,
        B.IsStackedBall (d + 1) ∧ S = B.pseudomanifoldBoundary (d + 1) := by rfl

/-- The `(d + 1)`-boundary of a stacked `(d + 1)`-ball is a stacked `d`-sphere. -/
theorem IsStackedBall.isStackedSphere {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall (d + 1)) :
    (B.pseudomanifoldBoundary (d + 1)).IsStackedSphere d := ⟨B, hB, rfl⟩

/-- The `(d + 1)`-boundary of `ofFacets σ` for a `(d + 1)`-stacking sequence is a stacked
`d`-sphere. -/
theorem IsStackingSeq.isStackedSphere {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) :
    ((ofFacets σ).pseudomanifoldBoundary (d + 1)).IsStackedSphere d :=
  hσ.isStackedBall.isStackedSphere

/-- The *sequence dual graph* `G_d(σ)` on `Fin m`, in which `i` and `j` are adjacent iff `i ≠ j`,
`(σ i : Set ι) ∩ (σ j : Set ι)` is nonempty, and its `Set.ncard` equals `d`. -/
def seqDualGraph (d : ℕ) {m : ℕ} (σ : Fin m → Finset ι) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ((σ i : Set ι) ∩ (σ j : Set ι)).Nonempty ∧
    ((σ i : Set ι) ∩ (σ j : Set ι)).ncard = d
  symm.symm _ _ h := ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2.1, Set.inter_comm _ _ ▸ h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional formula for `PreAbstractSimplicialComplex.seqDualGraph`. -/
theorem seqDualGraph_def (d : ℕ) {m : ℕ} (σ : Fin m → Finset ι) :
    seqDualGraph d σ =
      { Adj := fun i j ↦ i ≠ j ∧ ((σ i : Set ι) ∩ (σ j : Set ι)).Nonempty ∧
          ((σ i : Set ι) ∩ (σ j : Set ι)).ncard = d
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2.1, Set.inter_comm _ _ ▸ h.2.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `seqDualGraph d σ`. -/
@[simp, grind =] theorem seqDualGraph_adj {d m : ℕ} {σ : Fin m → Finset ι} {i j : Fin m} :
    (seqDualGraph d σ).Adj i j ↔
      i ≠ j ∧ ((σ i : Set ι) ∩ (σ j : Set ι)).Nonempty ∧
        ((σ i : Set ι) ∩ (σ j : Set ι)).ncard = d := by rfl

/-- Under `[DecidableEq ι]`, adjacency in `seqDualGraph d σ` via `Finset` intersection. -/
theorem seqDualGraph_adj_finset [DecidableEq ι] {d m : ℕ} {σ : Fin m → Finset ι} {i j : Fin m} :
    (seqDualGraph d σ).Adj i j ↔ i ≠ j ∧ (σ i ∩ σ j).Nonempty ∧ (σ i ∩ σ j).card = d := by
  rw [seqDualGraph_adj, ← Finset.coe_inter, Finset.coe_nonempty, Set.ncard_coe_finset]

/-- The *intrinsic facet dual graph* `G_d(K)` on `K.facets`, in which `α` and `β` are adjacent iff
`α ≠ β`, `(α.1 : Set ι) ∩ (β.1 : Set ι)` is nonempty, and its `Set.ncard` equals `d`. -/
def facetDualGraph (K : PreAbstractSimplicialComplex ι) (d : ℕ) : SimpleGraph K.facets where
  Adj α β := α ≠ β ∧ ((α.1 : Set ι) ∩ (β.1 : Set ι)).Nonempty ∧
    ((α.1 : Set ι) ∩ (β.1 : Set ι)).ncard = d
  symm.symm _ _ h := ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2.1, Set.inter_comm _ _ ▸ h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional formula for `PreAbstractSimplicialComplex.facetDualGraph`. -/
theorem facetDualGraph_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.facetDualGraph d =
      { Adj := fun α β ↦ α ≠ β ∧ ((α.1 : Set ι) ∩ (β.1 : Set ι)).Nonempty ∧
          ((α.1 : Set ι) ∩ (β.1 : Set ι)).ncard = d
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2.1, Set.inter_comm _ _ ▸ h.2.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `K.facetDualGraph d`. -/
@[simp, grind =] theorem facetDualGraph_adj {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {α β : K.facets} :
    (K.facetDualGraph d).Adj α β ↔
      α ≠ β ∧ ((α.1 : Set ι) ∩ (β.1 : Set ι)).Nonempty ∧
        ((α.1 : Set ι) ∩ (β.1 : Set ι)).ncard = d := by rfl

/-- Under `[DecidableEq ι]`, adjacency in `K.facetDualGraph d` via `Finset` intersection. -/
theorem facetDualGraph_adj_finset [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {α β : K.facets} :
    (K.facetDualGraph d).Adj α β ↔
      α ≠ β ∧ (α.1 ∩ β.1).Nonempty ∧ (α.1 ∩ β.1).card = d := by
  rw [facetDualGraph_adj, ← Finset.coe_inter, Finset.coe_nonempty, Set.ncard_coe_finset]

/-- A stacking sequence `σ : Fin m → Finset ι` of dimension `d` is a *linear stacking sequence*
if every consecutive pair `σ_i, σ_{i+1}` (`i + 1 < m`) has nonempty intersection of `Set.ncard`
equal to `d`. -/
def IsLinearStackingSeq (d : ℕ) {m : ℕ} (σ : Fin m → Finset ι) : Prop :=
  IsStackingSeq d σ ∧ ∀ (i : ℕ) (hi : i + 1 < m),
    ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)).Nonempty ∧
      ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)).ncard = d

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsLinearStackingSeq`. -/
theorem isLinearStackingSeq_def (d : ℕ) {m : ℕ} (σ : Fin m → Finset ι) :
    IsLinearStackingSeq d σ ↔
      IsStackingSeq d σ ∧ ∀ (i : ℕ) (hi : i + 1 < m),
        ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)).Nonempty ∧
          ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)).ncard = d := by rfl

/-- Characterization of `IsLinearStackingSeq d σ`. -/
@[simp, grind =] theorem isLinearStackingSeq_iff {d m : ℕ} {σ : Fin m → Finset ι} :
    IsLinearStackingSeq d σ ↔
      IsStackingSeq d σ ∧ ∀ (i : ℕ) (hi : i + 1 < m),
        ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)).Nonempty ∧
          ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)).ncard = d := by rfl

/-- Under `[DecidableEq ι]`, `IsLinearStackingSeq d σ` via `Finset` intersections. -/
theorem isLinearStackingSeq_iff_finset [DecidableEq ι] {d m : ℕ} {σ : Fin m → Finset ι} :
    IsLinearStackingSeq d σ ↔
      IsStackingSeq d σ ∧ ∀ (i : ℕ) (hi : i + 1 < m),
        (σ ⟨i, Nat.lt_of_succ_lt hi⟩ ∩ σ ⟨i + 1, hi⟩).Nonempty ∧
          (σ ⟨i, Nat.lt_of_succ_lt hi⟩ ∩ σ ⟨i + 1, hi⟩).card = d := by
  rw [isLinearStackingSeq_iff]
  refine and_congr_right' (forall₂_congr fun _ _ ↦ ?_)
  rw [← Finset.coe_inter, Finset.coe_nonempty, Set.ncard_coe_finset]

/-- Every linear stacking sequence is a stacking sequence. -/
theorem IsLinearStackingSeq.isStackingSeq {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsLinearStackingSeq d σ) : IsStackingSeq d σ := hσ.1

/-- A simplicial precomplex `B` is a *linear stacked `d`-ball* if `B = ofFacets σ` for some
`d`-dimensional stacking sequence `σ : Fin m → Finset ι` whose sequence dual graph
`seqDualGraph d σ` is isomorphic to `SimpleGraph.pathGraph m`. -/
def IsLinearStackedBall (B : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (σ : Fin m → Finset ι), IsStackingSeq d σ ∧ B = ofFacets σ ∧
    Nonempty (seqDualGraph d σ ≃g SimpleGraph.pathGraph m)

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsLinearStackedBall`. -/
theorem isLinearStackedBall_def (B : PreAbstractSimplicialComplex ι) (d : ℕ) :
    B.IsLinearStackedBall d ↔
      ∃ (m : ℕ) (σ : Fin m → Finset ι), IsStackingSeq d σ ∧ B = ofFacets σ ∧
        Nonempty (seqDualGraph d σ ≃g SimpleGraph.pathGraph m) := by rfl

/-- Characterization of `B.IsLinearStackedBall d`. -/
@[simp, grind =] theorem isLinearStackedBall_iff {B : PreAbstractSimplicialComplex ι} {d : ℕ} :
    B.IsLinearStackedBall d ↔
      ∃ (m : ℕ) (σ : Fin m → Finset ι), IsStackingSeq d σ ∧ B = ofFacets σ ∧
        Nonempty (seqDualGraph d σ ≃g SimpleGraph.pathGraph m) := by rfl

/-- Every linear stacked `d`-ball is a stacked `d`-ball. -/
theorem IsLinearStackedBall.isStackedBall {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsLinearStackedBall d) : B.IsStackedBall d :=
  let ⟨m, σ, hσ, hEq, _⟩ := isLinearStackedBall_iff.mp hB; ⟨m, σ, hσ, hEq⟩

/-- A simplicial precomplex `S` is a *linear stacked `d`-sphere* if
`S = B.pseudomanifoldBoundary (d + 1)` for some linear stacked `(d + 1)`-ball `B`. -/
def IsLinearStackedSphere (S : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ B : PreAbstractSimplicialComplex ι,
    B.IsLinearStackedBall (d + 1) ∧ S = B.pseudomanifoldBoundary (d + 1)

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsLinearStackedSphere`. -/
theorem isLinearStackedSphere_def (S : PreAbstractSimplicialComplex ι) (d : ℕ) :
    S.IsLinearStackedSphere d ↔
      ∃ B : PreAbstractSimplicialComplex ι,
        B.IsLinearStackedBall (d + 1) ∧ S = B.pseudomanifoldBoundary (d + 1) := by rfl

/-- Characterization of `S.IsLinearStackedSphere d`. -/
@[simp, grind =] theorem isLinearStackedSphere_iff {S : PreAbstractSimplicialComplex ι} {d : ℕ} :
    S.IsLinearStackedSphere d ↔
      ∃ B : PreAbstractSimplicialComplex ι,
        B.IsLinearStackedBall (d + 1) ∧ S = B.pseudomanifoldBoundary (d + 1) := by rfl

/-- The `(d + 1)`-boundary of a linear stacked `(d + 1)`-ball is a linear stacked `d`-sphere. -/
theorem IsLinearStackedBall.isLinearStackedSphere {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsLinearStackedBall (d + 1)) :
    (B.pseudomanifoldBoundary (d + 1)).IsLinearStackedSphere d := ⟨B, hB, rfl⟩

/-- Every linear stacked `d`-sphere is a stacked `d`-sphere. -/
theorem IsLinearStackedSphere.isStackedSphere {S : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hS : S.IsLinearStackedSphere d) : S.IsStackedSphere d :=
  let ⟨B, hB, hEq⟩ := isLinearStackedSphere_iff.mp hS; ⟨B, hB.isStackedBall, hEq⟩

end Definitions

/-! ### 2. General Boundary-Ridge Update and Stellar-Subdivision Transition -/

section BoundaryTransition

variable {ι : Type*}

private lemma notMem_of_isBoundaryRidge_notMem_vertices
    {B : PreAbstractSimplicialComplex ι} {k : ℕ} {η : Finset ι} {v : ι}
    (hη : B.IsBoundaryRidge k η) (hv : v ∉ B.vertices) : v ∉ η :=
  fun hvη ↦ hv (mem_vertices_of_mem (isRidge_iff.mp (isBoundaryRidge_iff.mp hη).1).1 hvη)

variable [DecidableEq ι]

private lemma injOn_insert_erase {η : Finset ι} {v : ι} (hv : v ∉ η) :
    Set.InjOn (fun u ↦ insert v (η.erase u)) (η : Set ι) := by
  intro u₁ hu₁ u₂ hu₂ hEq
  have her : η.erase u₁ = η.erase u₂ := by
    have h1 : v ∉ η.erase u₁ := fun h ↦ hv (mem_of_mem_erase h)
    have h2 : v ∉ η.erase u₂ := fun h ↦ hv (mem_of_mem_erase h)
    simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using
      congrArg (fun s : Finset ι ↦ s.erase v) hEq
  by_contra hne
  exact notMem_erase u₁ η (her ▸ mem_erase.mpr ⟨hne, hu₁⟩)

private lemma mem_sup_simplex_insert_of_notMem {B : PreAbstractSimplicialComplex ι}
    {η τ : Finset ι} {v : ι} (hηB : η ∈ B) (hvτ : v ∉ τ) :
    τ ∈ B ⊔ simplex (insert v η) ↔ τ ∈ B := by
  rw [mem_sup, mem_simplex]
  refine ⟨fun h ↦ h.elim id fun ⟨hτne, hsub⟩ ↦ ?_, Or.inl⟩
  exact (B.isRelLowerSet_faces hηB).2
    (fun x hx ↦ (mem_insert.mp (hsub hx)).resolve_left fun h ↦ hvτ (h ▸ hx)) hτne

private lemma mem_image_insert_erase_iff {η ρ : Finset ι} {v : ι} {k : ℕ}
    (hvη : v ∉ η) (hηc : η.card = k) (hvρ : v ∈ ρ) (hρc : ρ.card = k) :
    ρ ⊆ insert v η ↔ ∃ u ∈ η, insert v (η.erase u) = ρ := by
  constructor
  · intro hsub
    have her_sub : ρ.erase v ⊆ η := fun x hx ↦
      (mem_insert.mp (hsub (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
    have hdiff_c : (η \ ρ.erase v).card = 1 := by
      rw [card_sdiff_of_subset her_sub, card_erase_of_mem hvρ, hηc, hρc]
      have h1 : 1 ≤ k := hρc ▸ card_pos.mpr ⟨v, hvρ⟩; omega
    obtain ⟨u, hu⟩ := card_eq_one.mp hdiff_c
    obtain ⟨huη, -⟩ := mem_sdiff.mp (hu.symm ▸ mem_singleton_self u)
    refine ⟨u, huη, ?_⟩
    have her_eq : η.erase u = ρ.erase v := eq_of_subset_of_card_le
      (subset_erase.mpr ⟨fun x hx ↦ by
        by_contra hnot
        have hmem : x ∈ η \ ρ.erase v := mem_sdiff.mpr
          ⟨mem_of_mem_erase hx, fun h ↦ hnot (mem_of_mem_erase h)⟩
        rw [hu, mem_singleton] at hmem; exact (mem_erase.mp hx).1 hmem,
        fun h ↦ hvη (mem_of_mem_erase h)⟩)
      (by rw [card_erase_of_mem huη, card_erase_of_mem hvρ, hηc, hρc])
    rw [her_eq, insert_erase hvρ]
  · rintro ⟨u, -, rfl⟩; exact insert_subset_insert v (erase_subset u η)

private lemma incidentFacets_sup_simplex_insert_of_eq {B : PreAbstractSimplicialComplex ι}
    {k : ℕ} {η : Finset ι} {v : ι} (hη : B.IsBoundaryRidge k η) (hv : v ∉ B.vertices) :
    (B ⊔ simplex (insert v η)).incidentFacets k η = insert (insert v η) (B.incidentFacets k η) ∧
      insert v η ∉ B.incidentFacets k η := by
  have hvη := notMem_of_isBoundaryRidge_notMem_vertices hη hv
  have hcard : (insert v η).card = k + 1 := by
    rw [card_insert_of_notMem hvη, (isRidge_iff.mp (isBoundaryRidge_iff.mp hη).1).2]
  have hnotB : insert v η ∉ B := fun h ↦ hv (mem_vertices_of_mem h (mem_insert_self v η))
  refine ⟨Set.ext fun σ ↦ ?_, fun h ↦ hnotB (mem_incidentFacets_iff.mp h).1⟩
  simp only [mem_incidentFacets_iff, mem_sup, mem_simplex, Set.mem_insert_iff]
  constructor
  · rintro ⟨hσ, hησ, hσc⟩
    exact Or.elim hσ (fun hB ↦ Or.inr ⟨hB, hησ, hσc⟩)
      (fun ⟨_, hsub⟩ ↦ Or.inl (eq_of_subset_of_card_le hsub (by rw [hcard, hσc])))
  · rintro (rfl | ⟨hB, hησ, hσc⟩)
    · exact ⟨Or.inr ⟨insert_nonempty v η, Subset.rfl⟩, subset_insert v η, hcard⟩
    · exact ⟨Or.inl hB, hησ, hσc⟩

private lemma incidentFacets_sup_simplex_insert_of_mem {B : PreAbstractSimplicialComplex ι}
    {k : ℕ} {η ρ : Finset ι} {v : ι} (hη : B.IsBoundaryRidge k η) (hv : v ∉ B.vertices)
    (hvρ : v ∈ ρ) :
    (B ⊔ simplex (insert v η)).incidentFacets k ρ =
      {σ : Finset ι | σ = insert v η ∧ ρ ⊆ insert v η} := by
  have hvη := notMem_of_isBoundaryRidge_notMem_vertices hη hv
  have hcard : (insert v η).card = k + 1 := by
    rw [card_insert_of_notMem hvη, (isRidge_iff.mp (isBoundaryRidge_iff.mp hη).1).2]
  ext σ; simp only [mem_incidentFacets_iff, mem_sup, mem_simplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hσ, hρσ, hσc⟩
    exact Or.elim hσ (fun hB ↦ False.elim (hv (mem_vertices_of_mem hB (hρσ hvρ))))
      (fun ⟨_, hsub⟩ ↦ ⟨eq_of_subset_of_card_le hsub (by rw [hcard, hσc]), hρσ.trans hsub⟩)
  · rintro ⟨rfl, hρsub⟩
    exact ⟨Or.inr ⟨insert_nonempty v η, Subset.rfl⟩, hρsub, hcard⟩

private lemma incidentFacets_sup_simplex_insert_of_notMem_ne {B : PreAbstractSimplicialComplex ι}
    {k : ℕ} {η ρ : Finset ι} {v : ι} (hη : B.IsBoundaryRidge k η)
    (hvρ : v ∉ ρ) (hne : ρ ≠ η) (hρc : ρ.card = k) :
    (B ⊔ simplex (insert v η)).incidentFacets k ρ = B.incidentFacets k ρ := by
  have hηc := (isRidge_iff.mp (isBoundaryRidge_iff.mp hη).1).2
  ext σ; simp only [mem_incidentFacets_iff, mem_sup, mem_simplex]
  constructor
  · rintro ⟨hσ, hρσ, hσc⟩
    exact Or.elim hσ (fun hB ↦ ⟨hB, hρσ, hσc⟩) (fun ⟨_, hsub⟩ ↦ False.elim <| hne <|
      eq_of_subset_of_card_le (fun x hx ↦ (mem_insert.mp (hsub (hρσ hx))).resolve_left
        fun h ↦ hvρ (h ▸ hx)) (by rw [hρc, hηc]))
  · rintro ⟨hB, hρσ, hσc⟩
    exact ⟨Or.inl hB, hρσ, hσc⟩

private lemma isBoundaryRidge_sup_simplex_insert_of_mem {B : PreAbstractSimplicialComplex ι}
    {k : ℕ} {η ρ : Finset ι} {v : ι} (hη : B.IsBoundaryRidge k η) (hv : v ∉ B.vertices)
    (hvρ : v ∈ ρ) :
    (B ⊔ simplex (insert v η)).IsBoundaryRidge k ρ ↔ ∃ u ∈ η, insert v (η.erase u) = ρ := by
  have hvη := notMem_of_isBoundaryRidge_notMem_vertices hη hv
  have hη_rid := (isBoundaryRidge_iff.mp hη).1
  have hηc := (isRidge_iff.mp hη_rid).2
  rw [isBoundaryRidge_iff, isRidge_iff, incidentFacets_sup_simplex_insert_of_mem hη hv hvρ]
  refine ⟨fun ⟨⟨hρB', hρc⟩, _⟩ ↦ (mem_sup.mp hρB').elim
      (fun hB ↦ False.elim (hv (mem_vertices_of_mem hB hvρ)))
      (fun hS ↦ (mem_image_insert_erase_iff hvη hηc hvρ hρc).mp (mem_simplex.mp hS).2),
    fun ⟨u, huη, hEq⟩ ↦ ?_⟩
  subst hEq
  have hcard : (insert v (η.erase u)).card = k := by
    have h1 : 1 ≤ k := hη_rid.one_le
    rw [card_insert_of_notMem (fun h ↦ hvη (mem_of_mem_erase h)), card_erase_of_mem huη, hηc]; omega
  have hsub : insert v (η.erase u) ⊆ insert v η := insert_subset_insert v (erase_subset u η)
  refine ⟨⟨mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨insert_nonempty _ _, hsub⟩)), hcard⟩, ?_⟩
  have hset : {σ : Finset ι | σ = insert v η ∧ insert v (η.erase u) ⊆ insert v η} =
      {insert v η} := by ext σ; simp [hsub]
  rw [hset, Set.encard_singleton]

/-- **General boundary-ridge update**: adjoining a `(d + 2)`-simplex `insert v η` along a boundary
`(d + 1)`-ridge `η` of `B` using a fresh vertex `v ∉ B.vertices` replaces the facet `η` of
`B.pseudomanifoldBoundary (d + 1)` by the `d + 1` disjoint new facets `insert v (η.erase u)`
(`u ∈ η`), for every `d : ℕ` (including `d = 0`). -/
theorem facets_pseudomanifoldBoundary_sup_simplex_insert
    {B : PreAbstractSimplicialComplex ι} {d : ℕ} {η : Finset ι} {v : ι}
    (hη : B.IsBoundaryRidge (d + 1) η) (hv : v ∉ B.vertices) :
    ((B ⊔ simplex (insert v η)).pseudomanifoldBoundary (d + 1)).facets =
      ((B.pseudomanifoldBoundary (d + 1)).facets \ {η}) ∪
        (fun u ↦ insert v (η.erase u)) '' (η : Set ι) ∧
      Disjoint ((B.pseudomanifoldBoundary (d + 1)).facets \ {η})
        ((fun u ↦ insert v (η.erase u)) '' (η : Set ι)) := by
  have hηB : η ∈ B := (isRidge_iff.mp (isBoundaryRidge_iff.mp hη).1).1
  have hdisj : Disjoint ((B.pseudomanifoldBoundary (d + 1)).facets \ {η})
      ((fun u ↦ insert v (η.erase u)) '' (η : Set ι)) := by
    rw [Set.disjoint_left]
    rintro ρ ⟨hρ_fac, -⟩ ⟨u, -, rfl⟩
    rw [facets_pseudomanifoldBoundary] at hρ_fac
    exact hv (mem_vertices_of_mem (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ_fac).1).1
      (mem_insert_self v _))
  refine ⟨?_, hdisj⟩
  ext ρ
  rw [facets_pseudomanifoldBoundary, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
    facets_pseudomanifoldBoundary, Set.mem_image, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_cases hvρ : v ∈ ρ
  · have hleft : ¬ B.IsBoundaryRidge (d + 1) ρ := fun h ↦
      hv (mem_vertices_of_mem (isRidge_iff.mp (isBoundaryRidge_iff.mp h).1).1 hvρ)
    rw [isBoundaryRidge_sup_simplex_insert_of_mem hη hv hvρ]
    exact ⟨fun ⟨u, hu, hEq⟩ ↦ Or.inr ⟨u, hu, hEq⟩,
      fun h ↦ h.elim (fun hB ↦ (hleft hB.1).elim) fun ⟨u, hu, hEq⟩ ↦ ⟨u, hu, hEq⟩⟩
  · have hnot_img : ¬ ∃ u ∈ (η : Set ι), insert v (η.erase u) = ρ := by
      rintro ⟨u, -, rfl⟩; exact hvρ (mem_insert_self v _)
    by_cases hρη : ρ = η
    · subst hρη
      have ⟨hinc, hnot⟩ := incidentFacets_sup_simplex_insert_of_eq hη hv
      have hnot_bdry : ¬ (B ⊔ simplex (insert v ρ)).IsBoundaryRidge (d + 1) ρ := fun hbd ↦ by
        have h1 : ((B ⊔ simplex (insert v ρ)).incidentFacets (d + 1) ρ).encard = 1 :=
          (isBoundaryRidge_iff.mp hbd).2
        rw [hinc, Set.encard_insert_of_notMem hnot, (isBoundaryRidge_iff.mp hη).2] at h1
        exact absurd h1 (by decide)
      simp only [hnot_bdry, not_true_eq_false, and_false, hnot_img, or_self]
    · simp only [hnot_img, or_false]
      by_cases hρc : ρ.card = d + 1
      · have hinc := incidentFacets_sup_simplex_insert_of_notMem_ne hη hvρ hρη hρc
        have hmem := mem_sup_simplex_insert_of_notMem hηB hvρ (τ := ρ)
        simp only [isBoundaryRidge_iff, isRidge_iff, hinc, hmem]; tauto
      · have hl : ¬ (B ⊔ simplex (insert v η)).IsBoundaryRidge (d + 1) ρ := fun h ↦
          hρc (isRidge_iff.mp (isBoundaryRidge_iff.mp h).1).2
        have hr : ¬ B.IsBoundaryRidge (d + 1) ρ := fun h ↦
          hρc (isRidge_iff.mp (isBoundaryRidge_iff.mp h).1).2
        simp only [hl, hr, false_and]

/-- **Stellar-subdivision boundary transition**: adjoining a `(d + 2)`-simplex `insert v η` along
a boundary `(d + 1)`-ridge `η` of `B` using a fresh vertex `v ∉ B.vertices` transforms the
`(d + 1)`-pseudomanifold boundary by stellar subdivision at `η` with apex `v`, for every `d : ℕ`
(including `d = 0`). -/
theorem pseudomanifoldBoundary_sup_simplex_insert
    {B : PreAbstractSimplicialComplex ι} {d : ℕ} {η : Finset ι} {v : ι}
    (hη : B.IsBoundaryRidge (d + 1) η) (hv : v ∉ B.vertices) :
    (B ⊔ simplex (insert v η)).pseudomanifoldBoundary (d + 1) =
      stellarSubdivision (B.pseudomanifoldBoundary (d + 1)) η v := by
  let L := B.pseudomanifoldBoundary (d + 1)
  let B' := B ⊔ simplex (insert v η)
  have hfac := (facets_pseudomanifoldBoundary_sup_simplex_insert hη hv).1
  have hη_fac : η ∈ L.facets := by rw [facets_pseudomanifoldBoundary]; exact hη
  have hη_isFac : L.IsFacet η := mem_facets_iff.mp hη_fac
  have hvL : ({v} : Finset ι) ∉ L := fun h ↦
    hv (mem_vertices.mpr (pseudomanifoldBoundary_le B (d + 1) h))
  have hmem_bdry : ∀ (K : PreAbstractSimplicialComplex ι) (τ : Finset ι),
      τ ∈ K.pseudomanifoldBoundary (d + 1) ↔
        τ.Nonempty ∧ ∃ ρ ∈ (K.pseudomanifoldBoundary (d + 1)).facets, τ ⊆ ρ := fun K τ ↦ by
    rw [mem_pseudomanifoldBoundary_iff, facets_pseudomanifoldBoundary]; rfl
  refine SetLike.ext fun τ ↦ ?_
  by_cases hvτ : v ∈ τ
  · let ρ := τ.erase v
    have hvρ : v ∉ ρ := notMem_erase v τ
    rw [← insert_erase hvτ, insert_mem_stellarSubdivision_iff hvρ, hmem_bdry B' (insert v ρ)]
    have hlhs : (insert v ρ).Nonempty ∧
        (∃ ω ∈ (B'.pseudomanifoldBoundary (d + 1)).facets, insert v ρ ⊆ ω) ↔
        ∃ u ∈ η, ρ ⊆ η.erase u := by
      refine ⟨fun ⟨_, ω, hω, hsub⟩ ↦ ?_, fun ⟨u, huη, hsub⟩ ↦
          ⟨insert_nonempty v ρ, insert v (η.erase u),
            hfac.symm ▸ Or.inr ⟨u, huη, rfl⟩, insert_subset_insert v hsub⟩⟩
      rw [hfac] at hω
      rcases hω with ⟨hωL, -⟩ | ⟨u, huη, rfl⟩
      · exact False.elim (hvL (singleton_mem_of_mem (mem_facets_iff.mp hωL).mem
          (hsub (mem_insert_self v ρ))))
      · exact ⟨u, huη, fun x hx ↦
          (mem_insert.mp (hsub (mem_insert_of_mem hx))).resolve_left fun h ↦ hvρ (h ▸ hx)⟩
    have hrhs : (¬ η ⊆ ρ ∧ ρ ∪ η ∈ L) ↔ ∃ u ∈ η, ρ ⊆ η.erase u := by
      have hL_iff : ρ ∪ η ∈ L ↔ ρ ⊆ η :=
        ⟨fun h ↦ (hη_isFac.eq_of_subset h subset_union_right) ▸ subset_union_left,
          fun h ↦ by rw [union_eq_right.mpr h]; exact hη_isFac.mem⟩
      rw [hL_iff]
      exact ⟨fun ⟨hnot, hsub⟩ ↦ let ⟨u, huη, huρ⟩ := not_subset.mp hnot
          ⟨u, huη, subset_erase.mpr ⟨hsub, huρ⟩⟩,
        fun ⟨u, huη, hsub⟩ ↦ ⟨fun h ↦ notMem_erase u η (hsub (h huη)),
          hsub.trans (erase_subset u η)⟩⟩
    exact hlhs.trans hrhs.symm
  · rw [mem_stellarSubdivision_iff_of_notMem hvτ, hmem_bdry B' τ]
    constructor
    · rintro ⟨hτne, ω, hω, hτω⟩
      rw [hfac] at hω
      rcases hω with ⟨hωL, hωη⟩ | ⟨u, huη, rfl⟩
      · have hω_mem := (mem_facets_iff.mp hωL).mem
        exact ⟨(L.isRelLowerSet_faces hω_mem).2 hτω hτne, fun hητ ↦
          hωη (hη_isFac.eq_of_subset hω_mem (hητ.trans hτω))⟩
      · have hsub : τ ⊆ η.erase u := fun x hx ↦
          (mem_insert.mp (hτω hx)).resolve_left fun h ↦ hvτ (h ▸ hx)
        exact ⟨(L.isRelLowerSet_faces hη_isFac.mem).2 (hsub.trans (erase_subset u η)) hτne,
          fun hητ ↦ notMem_erase u η (hsub (hητ huη))⟩
    · rintro ⟨hτL, hnotη⟩
      obtain ⟨hτne, ρ, hρ_fac, hτρ⟩ := (hmem_bdry B τ).mp hτL
      by_cases hρη : ρ = η
      · subst hρη
        obtain ⟨u, huη, huτ⟩ := not_subset.mp hnotη
        exact ⟨hτne, insert v (ρ.erase u), hfac.symm ▸ Or.inr ⟨u, huη, rfl⟩,
          (subset_erase.mpr ⟨hτρ, huτ⟩).trans (subset_insert v _)⟩
      · exact ⟨hτne, ρ, hfac.symm ▸ Or.inl ⟨hρ_fac, hρη⟩, hτρ⟩

end BoundaryTransition

/-! ### 3. Structure Theorem for Stacked Balls and Stacked Spheres -/

section StackingStructure

variable {ι : Type*}

private def prefixTake {m : ℕ} (σ : Fin m → Finset ι) (r : ℕ) (hr : r ≤ m) :
    PreAbstractSimplicialComplex ι :=
  ofFacets (fun i : Fin r ↦ σ ⟨i.1, i.2.trans_le hr⟩)

private lemma prefixTake_one {m : ℕ} (σ : Fin m → Finset ι) (hm : 0 < m) :
    prefixTake σ 1 hm = simplex (σ ⟨0, hm⟩) := by
  have hfun : (fun i : Fin 1 ↦ σ ⟨i.1, i.2.trans_le hm⟩) = fun _ : Fin 1 ↦ σ ⟨0, hm⟩ :=
    funext fun i ↦ congrArg σ (Fin.ext (Nat.lt_one_iff.mp i.2))
  rw [prefixTake, hfun, ofFacets_singleton]

private lemma prefixTake_lt {m : ℕ} (σ : Fin m → Finset ι) {r : ℕ} (hr : r < m) :
    prefixTake σ r (le_of_lt hr) = ofFacetsPrefix σ ⟨r, hr⟩ := by
  refine SetLike.ext fun τ ↦ ?_
  rw [prefixTake, mem_ofFacets_iff, mem_ofFacetsPrefix_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨i, hsub⟩ ↦ ⟨⟨i.1, i.2.trans hr⟩, i.2, hsub⟩, fun ⟨i, hij, hsub⟩ ↦ ⟨⟨i.1, hij⟩, hsub⟩⟩

private lemma prefixTake_succ {m : ℕ} (σ : Fin m → Finset ι) {r : ℕ} (hr1 : r + 1 ≤ m) :
    prefixTake σ (r + 1) hr1 =
      prefixTake σ r (Nat.le_of_succ_le hr1) ⊔ simplex (σ ⟨r, hr1⟩) := by
  refine SetLike.ext fun τ ↦ ?_
  rw [prefixTake, prefixTake, mem_ofFacets_iff, mem_sup, mem_ofFacets_iff, mem_simplex]
  constructor
  · rintro ⟨hτne, i, hτi⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hlt | heq
    · exact Or.inl ⟨hτne, ⟨i.1, hlt⟩, hτi⟩
    · exact Or.inr ⟨hτne, (Fin.ext heq : (⟨i.1, i.2.trans_le hr1⟩ : Fin m) = ⟨r, hr1⟩) ▸ hτi⟩
  · rintro (⟨hτne, i, hτi⟩ | ⟨hτne, hτr⟩)
    · exact ⟨hτne, ⟨i.1, Nat.lt_succ_of_lt i.2⟩, hτi⟩
    · exact ⟨hτne, ⟨r, Nat.lt_succ_self r⟩, hτr⟩

private lemma prefixTake_induction {m : ℕ} (hm : 0 < m) (P : ∀ r : ℕ, r ≤ m → Prop)
    (hbase : ∀ hr : 1 ≤ m, P 1 hr)
    (hstep : ∀ r, 0 < r → ∀ hr1 : r + 1 ≤ m, P r (Nat.le_of_succ_le hr1) → P (r + 1) hr1) :
    P m le_rfl := by
  have hind : ∀ r, 0 < r → ∀ hr : r ≤ m, P r hr := by
    intro r; induction r with
    | zero => intro hr_pos; exact absurd hr_pos (Nat.lt_irrefl 0)
    | succ r ih =>
      intro _ hr1
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · exact hbase hr1
      · exact hstep r hr_pos hr1 (ih hr_pos (Nat.le_of_succ_le hr1))
  exact hind m hm le_rfl

private lemma isStackingSeq_prefixTake {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {r : ℕ} (hr_pos : 0 < r) (hr : r ≤ m) :
    IsStackingSeq d (fun i : Fin r ↦ σ ⟨i.1, i.2.trans_le hr⟩) := by
  refine isStackingSeq_iff.mpr ⟨hr_pos, fun i ↦ hσ.card_eq ⟨i.1, i.2.trans_le hr⟩, fun k hk ↦ ?_⟩
  let j : Fin m := ⟨k.1, k.2.trans_le hr⟩
  have hpre : ofFacetsPrefix (fun i : Fin r ↦ σ ⟨i.1, i.2.trans_le hr⟩) k =
      ofFacetsPrefix σ j := SetLike.ext fun τ ↦ by
    rw [mem_ofFacetsPrefix_iff, mem_ofFacetsPrefix_iff]
    exact and_congr_right fun _ ↦ ⟨fun ⟨i, hik, hsub⟩ ↦ ⟨⟨i.1, i.2.trans_le hr⟩, hik, hsub⟩,
      fun ⟨i, hij, hsub⟩ ↦ ⟨⟨i.1, Nat.lt_trans hij k.2⟩, hij, hsub⟩⟩
  rw [hpre]; exact hσ.exists_attachment (j := j) hk

private lemma isPure_ofFacetsPrefix {d m : ℕ} {σ : Fin m → Finset ι}
    (hcard : ∀ i : Fin m, (σ i).card = d + 1) (j : Fin m) :
    (ofFacetsPrefix σ j).IsPure d :=
  isPure_iff.mpr fun _ hτ ↦
    let ⟨_, i, hij, hsub⟩ := mem_ofFacetsPrefix_iff.mp hτ
    ⟨σ i, mem_ofFacetsPrefix_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hcard i]; omega), i, hij, Finset.Subset.rfl⟩, hsub, hcard i⟩

private lemma coe_attachment_eq_inter_vertices {d m : ℕ} {σ : Fin m → Finset ι}
    (hd : 1 ≤ d) {j : Fin m} {η : Finset ι} (hηc : η.card = d)
    (hinf : ofFacetsPrefix σ j ⊓ simplex (σ j) = simplex η) :
    (η : Set ι) = (σ j : Set ι) ∩ (ofFacetsPrefix σ j).vertices := by
  have hη_mem := hinf ▸ self_mem_simplex.mpr (Finset.card_pos.mp (by omega))
  obtain ⟨hη_pre, hη_sim⟩ := mem_inf.mp hη_mem
  ext x; simp only [Finset.mem_coe, Set.mem_inter_iff, mem_vertices]
  exact ⟨fun hx ↦ ⟨(mem_simplex.mp hη_sim).2 hx, singleton_mem_of_mem hη_pre hx⟩,
    fun ⟨hxσ, hxpre⟩ ↦ singleton_mem_simplex.mp
      (hinf ▸ mem_inf.mpr ⟨hxpre, singleton_mem_simplex.mpr hxσ⟩)⟩

/-! #### Part (1): Zero-dimensional degeneracy, fresh apices, and vertex count -/

/-- A `0`-dimensional stacking sequence necessarily has length `m = 1`. -/
theorem IsStackingSeq.eq_one_of_zero {m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq 0 σ) : m = 1 := by
  have hm := hσ.pos
  by_contra hne
  obtain ⟨η, hη, hηc, -⟩ := hσ.exists_attachment (j := ⟨1, by omega⟩) Nat.zero_lt_one
  have hpos := Finset.card_pos.mpr ((ofFacetsPrefix σ ⟨1, by omega⟩).isRelLowerSet_faces hη.mem).1
  omega

/-- **Fresh apex decomposition**: for `1 ≤ d` and `0 < j.1`, `σ j` contains a unique fresh vertex
`v` outside `(ofFacetsPrefix σ j).vertices`. -/
theorem IsStackingSeq.existsUnique_fresh_apex {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (hd : 1 ≤ d) {j : Fin m} (hj : 0 < j.1) :
    ∃! v : ι, v ∈ σ j ∧ v ∉ (ofFacetsPrefix σ j).vertices := by
  classical
  obtain ⟨η, -, hηc, hinf⟩ := hσ.exists_attachment hj
  have hcoe := coe_attachment_eq_inter_vertices hd hηc hinf
  have hη_sub : η ⊆ σ j := fun x hx ↦ by
    have hx' : x ∈ (η : Set ι) := hx; rw [hcoe] at hx'; exact hx'.1
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hη_sub, hσ.card_eq j, hηc]; omega : (σ j \ η).card = 1)
  obtain ⟨hvσ, hvη⟩ := Finset.mem_sdiff.mp (hv.symm ▸ Finset.mem_singleton_self v)
  have hv_not : v ∉ (ofFacetsPrefix σ j).vertices := fun h ↦
    hvη (show v ∈ (η : Set ι) from hcoe ▸ ⟨hvσ, h⟩)
  refine ⟨v, ⟨hvσ, hv_not⟩, fun w ⟨hwσ, hw_not⟩ ↦ ?_⟩
  have hwη : w ∉ η := fun hw ↦ hw_not (by
    have hw' : w ∈ (η : Set ι) := hw; rw [hcoe] at hw'; exact hw'.2)
  have hws := Finset.mem_sdiff.mpr ⟨hwσ, hwη⟩
  rwa [hv, Finset.mem_singleton] at hws

private lemma attachment_step_prefixTake [DecidableEq ι] {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {r : ℕ} (hr_pos : 0 < r) (hr1 : r + 1 ≤ m) :
    1 ≤ d ∧ ∃ (η : Finset ι) (v : ι),
      let B := prefixTake σ r (Nat.le_of_succ_le hr1)
      B.IsFreeFace η ∧ η.card = d ∧ B ⊓ simplex (σ ⟨r, hr1⟩) = simplex η ∧
        v ∉ B.vertices ∧ v ∈ σ ⟨r, hr1⟩ ∧ v ∉ η ∧
        σ ⟨r, hr1⟩ = insert v η ∧ B.IsBoundaryRidge d η ∧
        prefixTake σ (r + 1) hr1 = B ⊔ simplex (insert v η) := by
  have hd : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    subst hd0; have := hσ.eq_one_of_zero; omega
  let j : Fin m := ⟨r, hr1⟩
  obtain ⟨η, hη, hηc, hinf⟩ := hσ.exists_attachment (j := j) hr_pos
  obtain ⟨v, ⟨hvσ, hv_not⟩, -⟩ := hσ.existsUnique_fresh_apex hd (j := j) hr_pos
  have hcoe := coe_attachment_eq_inter_vertices hd hηc hinf
  have hη_sub : η ⊆ σ j := fun x hx ↦ by
    have hx' : x ∈ (η : Set ι) := hx; rw [hcoe] at hx'; exact hx'.1
  have hvη : v ∉ η := fun h ↦
    hv_not (by have hx' : v ∈ (η : Set ι) := h; rw [hcoe] at hx'; exact hx'.2)
  have hσ_eq : σ j = insert v η := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hvσ hη_sub)
    (by rw [Finset.card_insert_of_notMem hvη, hηc, hσ.card_eq j])).symm
  have hbdry := (isPure_ofFacetsPrefix hσ.card_eq j).isFreeFace_and_card_eq_iff_isBoundaryRidge.mp
    ⟨hη, hηc⟩
  have hB : prefixTake σ r (Nat.le_of_succ_le hr1) = ofFacetsPrefix σ j :=
    prefixTake_lt σ (Nat.lt_of_succ_le hr1)
  refine ⟨hd, η, v, ?_⟩; dsimp only; rw [hB]
  exact ⟨hη, hηc, hinf, hv_not, hvσ, hvη, hσ_eq, hbdry, by rw [prefixTake_succ, hB, ← hσ_eq]⟩

/-- **Vertex count of `ofFacets σ`**: for any `d`-dimensional stacking sequence `σ` of length `m`,
the active vertex set `(ofFacets σ).vertices` is finite of cardinality `d + m` (for all `d : ℕ`,
including `d = 0`). -/
theorem IsStackingSeq.ncard_vertices_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : (ofFacets σ).vertices.ncard = d + m := by
  classical
  refine (prefixTake_induction hσ.pos (fun r hr ↦
      (prefixTake σ r hr).vertices.Finite ∧ (prefixTake σ r hr).vertices.ncard = d + r)
    (fun hr1 ↦ ?_) (fun r hr_pos hr1 ⟨hfin, hncard⟩ ↦ ?_)).2
  · rw [prefixTake_one σ hr1]
    have hV : (simplex (σ ⟨0, hr1⟩)).vertices = (σ ⟨0, hr1⟩ : Set ι) := by
      ext x; simp [mem_vertices]
    rw [hV]
    exact ⟨(σ ⟨0, hr1⟩).finite_toSet, by rw [Set.ncard_coe_finset, hσ.card_eq ⟨0, hr1⟩]⟩
  · obtain ⟨-, η, v, hη, -, -, hv_not, -, -, -, -, hstep⟩ :=
      attachment_step_prefixTake hσ hr_pos hr1
    let B := prefixTake σ r (Nat.le_of_succ_le hr1)
    have hη_sub : (η : Set ι) ⊆ B.vertices := fun x hx ↦ mem_vertices_of_mem hη.mem hx
    have hverts : (prefixTake σ (r + 1) hr1).vertices = insert v B.vertices := by
      rw [hstep]; ext x
      simp only [mem_vertices, mem_sup, singleton_mem_simplex, Set.mem_insert_iff, mem_insert]
      exact ⟨fun h ↦ h.elim Or.inr (fun h ↦ h.elim Or.inl fun hxη ↦
          Or.inr (mem_vertices.mp (hη_sub hxη))),
        fun h ↦ h.elim (fun hxv ↦ Or.inr (Or.inl hxv)) Or.inl⟩
    rw [hverts]
    exact ⟨hfin.insert v, by rw [Set.ncard_insert_of_notMem hv_not hfin, hncard]; omega⟩

/-! #### Part (2): Shellability, facet enumeration, and strong pseudomanifold structure -/

/-- Every `d`-dimensional stacking sequence generates a pure `d`-dimensional precomplex. -/
theorem IsStackingSeq.isPure_ofFacets {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsStackingSeq d σ) :
    (ofFacets σ).IsPure d :=
  PreAbstractSimplicialComplex.isPure_ofFacets hσ.card_eq

/-- Every `d`-dimensional stacking sequence is a shelling order of dimension `d`. -/
theorem IsStackingSeq.isShellingOrder {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : IsShellingOrder d σ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl := hσ.eq_one_of_zero
    exact isShellingOrder_iff.mpr ⟨hσ.card_eq, fun i j hij ↦
      absurd hij (by have := i.2; have := j.2; omega)⟩
  · refine (isShellingOrder_iff_prefix_inf hd hσ.card_eq).mpr fun j hj ↦ ?_
    obtain ⟨η, -, hηc, hinf⟩ := hσ.exists_attachment hj
    rw [hinf]
    have hne : simplex η ≠ ⊥ := fun hbot ↦ by
      have hm := self_mem_simplex.mpr (Finset.card_pos.mp (by rw [hηc]; omega))
      rw [hbot] at hm; exact hm.elim
    refine ⟨hne, isPure_simplex (by omega), fun hmem ↦ ?_⟩
    have hsub : σ j ⊆ η := (mem_simplex.mp (hinf ▸ mem_inf.mpr
      ⟨hmem, self_mem_simplex.mpr (Finset.card_pos.mp (by rw [hσ.card_eq j]; omega))⟩)).2
    have hc := Finset.card_le_card hsub; rw [hσ.card_eq j, hηc] at hc; omega

/-- Every `d`-dimensional stacking sequence `σ : Fin m → Finset ι` is injective. -/
theorem IsStackingSeq.injective {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsStackingSeq d σ) :
    Function.Injective σ :=
  hσ.isShellingOrder.injective

/-- The facets of `ofFacets σ` for a stacking sequence `σ` are precisely `Set.range σ`. -/
theorem IsStackingSeq.facets_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : (ofFacets σ).facets = Set.range σ := by
  rw [hσ.isPure_ofFacets.facets_eq]; ext τ
  simp only [Set.mem_ofPred_eq, mem_ofFacets_iff, Set.mem_range]
  refine ⟨fun ⟨⟨_, j, hj⟩, hτc⟩ ↦ ⟨j, (Finset.eq_of_subset_of_card_le hj
    (by rw [hτc, hσ.card_eq j])).symm⟩, ?_⟩
  rintro ⟨j, rfl⟩
  exact ⟨⟨Finset.card_pos.mp (by rw [hσ.card_eq j]; omega), j, Finset.Subset.rfl⟩, hσ.card_eq j⟩

/-- The number of facets of `ofFacets σ` for a stacking sequence `σ : Fin m → Finset ι` is `m`. -/
theorem IsStackingSeq.ncard_facets_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : (ofFacets σ).facets.ncard = m := by
  rw [hσ.facets_ofFacets, Set.ncard_range_of_injective hσ.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Every stacked `d`-ball has at least one facet (`1 ≤ B.facets.ncard`). -/
theorem IsStackedBall.ncard_facets_pos {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : 1 ≤ B.facets.ncard := by
  obtain ⟨_, σ, hσ, rfl⟩ := isStackedBall_iff.mp hB
  rw [hσ.ncard_facets_ofFacets]; exact hσ.pos

/-- **Vertex count of a stacked ball**: every stacked `d`-ball `B` satisfies
`B.vertices.ncard = d + B.facets.ncard`. -/
theorem IsStackedBall.ncard_vertices {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : B.vertices.ncard = d + B.facets.ncard := by
  obtain ⟨_, σ, hσ, rfl⟩ := isStackedBall_iff.mp hB
  rw [hσ.ncard_vertices_ofFacets, hσ.ncard_facets_ofFacets]

/-- Every stacking sequence generates a complex with finitely many faces. -/
theorem IsStackingSeq.finite_faces_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (_ : IsStackingSeq d σ) : (ofFacets σ).faces.Finite :=
  PreAbstractSimplicialComplex.finite_faces_ofFacets σ

/-- Every stacking sequence generates a finite simplicial precomplex. -/
theorem IsStackingSeq.isFinite_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : (ofFacets σ).IsFinite :=
  isFinite_iff_faces_finite.mpr hσ.finite_faces_ofFacets

/-- Every stacking sequence generates a `d`-shellable simplicial precomplex. -/
theorem IsStackingSeq.isShellable_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : (ofFacets σ).IsShellable d :=
  isShellable_iff.mpr ⟨m, σ, hσ.isShellingOrder, rfl⟩

/-- For `1 ≤ d` and `0 < j.1`, the shelling restriction set `restrictionSet σ j` of a stacking
sequence `σ` is the singleton `{v}` of the unique fresh apex `v ∈ σ j \ V(B_j)`. -/
theorem IsStackingSeq.restrictionSet_eq_singleton {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (hd : 1 ≤ d) {j : Fin m} (hj : 0 < j.1) {v : ι}
    (hvσ : v ∈ σ j) (hv_not : v ∉ (ofFacetsPrefix σ j).vertices) :
    restrictionSet σ j = {v} := by
  classical
  obtain ⟨η, hη, hηc, hinf⟩ := hσ.exists_attachment hj
  have hcoe := coe_attachment_eq_inter_vertices hd hηc hinf
  have hη_eq : η = (σ j).erase v := by
    refine Finset.ext fun x ↦ ?_
    have hx' : x ∈ (η : Set ι) ↔ x ∈ (σ j : Set ι) ∩ (ofFacetsPrefix σ j).vertices := by rw [hcoe]
    simp only [Finset.mem_coe, Set.mem_inter_iff, Finset.mem_erase] at hx' ⊢
    refine ⟨fun hx ↦ ⟨fun hxv ↦ hv_not (hxv ▸ (hx'.mp hx).2), (hx'.mp hx).1⟩,
      fun ⟨hxv, hxσ⟩ ↦ hx'.mpr ⟨hxσ, ?_⟩⟩
    by_contra hnot
    obtain ⟨w, -, huniq⟩ := hσ.existsUnique_fresh_apex hd hj
    exact hxv ((huniq x ⟨hxσ, hnot⟩).trans (huniq v ⟨hvσ, hv_not⟩).symm)
  ext x; rw [mem_restrictionSet_iff_erase_subset, Finset.mem_singleton]
  refine ⟨fun ⟨_, i, hij, hier⟩ ↦ ?_, fun h ↦ h ▸ ⟨hvσ, ?_⟩⟩
  · by_contra hxv
    exact hv_not (mem_vertices.mpr (mem_ofFacetsPrefix_iff.mpr ⟨Finset.singleton_nonempty v, i, hij,
      Finset.singleton_subset_iff.mpr (hier (Finset.mem_erase.mpr ⟨Ne.symm hxv, hvσ⟩))⟩))
  · obtain ⟨_, i, hij, hsub⟩ := mem_ofFacetsPrefix_iff.mp hη.mem
    exact ⟨i, hij, hη_eq ▸ hsub⟩

/-- Every complex generated by a stacking sequence collapses elementarily to `point v` for any
vertex `v ∈ σ 0`. -/
theorem IsStackingSeq.collapsesTo_point_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) {v : ι} (hv : v ∈ σ ⟨0, hσ.pos⟩) :
    CollapsesTo (ofFacets σ) (point v) := by
  classical
  refine hσ.isShellingOrder.collapsesTo_point_ofFacets hσ.pos (fun j ↦ ?_) hv
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · rw [show j = ⟨0, hσ.pos⟩ from Fin.ext hj0, restrictionSet_zero]
    exact (Finset.card_pos.mp (by rw [hσ.card_eq ⟨0, hσ.pos⟩]; omega)).ne_empty.symm
  · have hd : 1 ≤ d := by
      by_contra h0; have hd0 : d = 0 := by omega
      subst hd0; have := hσ.eq_one_of_zero; omega
    obtain ⟨u, ⟨huσ, hu_not⟩, -⟩ := hσ.existsUnique_fresh_apex hd hjpos
    rw [hσ.restrictionSet_eq_singleton hd hjpos huσ hu_not]
    intro hEq; have hc := congrArg Finset.card hEq
    rw [Finset.card_singleton, hσ.card_eq j] at hc; omega

/-- Every complex generated by a stacking sequence is collapsible. -/
theorem IsStackingSeq.collapsible_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : Collapsible (ofFacets σ) := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hσ.card_eq ⟨0, hσ.pos⟩]; omega)
  exact collapsible_iff.mpr ⟨v, hσ.collapsesTo_point_ofFacets hv⟩

/-- **Strong pseudomanifold structure**: for every `d`-dimensional stacking sequence `σ`,
`ofFacets σ` is a strong `d`-pseudomanifold. -/
theorem IsStackingSeq.isPseudomanifold_ofFacets {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) : (ofFacets σ).IsPseudomanifold d := by
  classical
  refine prefixTake_induction hσ.pos (fun r hr ↦ (prefixTake σ r hr).IsPseudomanifold d)
    (fun hr1 ↦ by rw [prefixTake_one σ hr1]; exact isPseudomanifold_simplex (hσ.card_eq ⟨0, hr1⟩))
    (fun r hr_pos hr1 ih ↦ ?_)
  obtain ⟨hweak_r, hconn_r⟩ := isPseudomanifold_iff.mp ih
  obtain ⟨_, η, v, hη, hηc, -, hv_not, _, hvη, -, hbdry, hstep⟩ :=
    attachment_step_prefixTake hσ hr_pos hr1
  let B := prefixTake σ r (Nat.le_of_succ_le hr1)
  let B' := prefixTake σ (r + 1) hr1
  have hstep' : B' = B ⊔ simplex (insert v η) := hstep
  have hpure_r1 : B'.IsPure d :=
    (isStackingSeq_prefixTake hσ (Nat.succ_pos r) hr1).isPure_ofFacets
  have hweak_r1 : B'.IsWeakPseudomanifold d := by
    refine isWeakPseudomanifold_iff.mpr ⟨hpure_r1, fun ρ hρ ↦ ?_⟩
    rw [hstep']
    by_cases hρη : ρ = η
    · subst hρη
      have ⟨hinc, hnot⟩ := incidentFacets_sup_simplex_insert_of_eq hbdry hv_not
      rw [hinc, Set.encard_insert_of_notMem hnot, (isBoundaryRidge_iff.mp hbdry).2]; decide
    · by_cases hvρ : v ∈ ρ
      · rw [incidentFacets_sup_simplex_insert_of_mem hbdry hv_not hvρ]
        exact (Set.encard_mono fun _ h ↦ Set.mem_singleton_iff.mpr
          (Set.mem_ofPred_eq.mp h).1).trans (by simp)
      · have hρc : ρ.card = d := (isRidge_iff.mp hρ).2
        rw [incidentFacets_sup_simplex_insert_of_notMem_ne hbdry hvρ hρη hρc]
        exact (isWeakPseudomanifold_iff.mp hweak_r).2 (isRidge_iff.mpr
          ⟨(mem_sup_simplex_insert_of_notMem hη.mem hvρ).mp
            (hstep' ▸ (isRidge_iff.mp hρ).1), hρc⟩)
  refine isPseudomanifold_iff.mpr ⟨hweak_r1, fun τ₁ τ₂ ↦ ?_⟩
  obtain ⟨σ₀, hσ₀_inc, -⟩ := (isBoundaryRidge_iff_existsUnique.mp hbdry).2
  obtain ⟨hσ₀B, hησ₀, hσ₀c⟩ := mem_incidentFacets_iff.mp hσ₀_inc
  have hadj_step : RidgeAdjacent d σ₀ (insert v η) := by
    refine ridgeAdjacent_iff_card_inter.mpr ⟨fun h ↦ hv_not
      (mem_vertices_of_mem hσ₀B (h ▸ Finset.mem_insert_self v η)), ?_⟩
    have hinter : σ₀ ∩ insert v η = η := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx₀, hx⟩ ↦ hx.elim
        (fun hxv ↦ False.elim (hv_not (mem_vertices_of_mem hσ₀B (hxv ▸ hx₀)))) id,
        fun hx ↦ ⟨hησ₀ hx, Or.inr hx⟩⟩
    rw [hinter, hηc]
  let s₀ : {τ : Finset ι // τ ∈ B' ∧ τ.card = d + 1} :=
    ⟨σ₀, hstep' ▸ mem_sup.mpr (Or.inl hσ₀B), hσ₀c⟩
  let liftB : {τ : Finset ι // τ ∈ B ∧ τ.card = d + 1} →
      {τ : Finset ι // τ ∈ B' ∧ τ.card = d + 1} :=
    fun τ ↦ ⟨τ.1, hstep' ▸ mem_sup.mpr (Or.inl τ.2.1), τ.2.2⟩
  have hlift : ∀ a b : {τ : Finset ι // τ ∈ B ∧ τ.card = d + 1},
      Relation.ReflTransGen (fun u w ↦ RidgeAdjacent d u.1 w.1) a b →
      Relation.ReflTransGen (fun u w ↦ RidgeAdjacent d u.1 w.1) (liftB a) (liftB b) := by
    intro a b hr; induction hr with
    | refl => exact .refl
    | @tail _ _ _ hbc ih => exact ih.tail hbc
  have hto_s₀ : ∀ τ : {ω : Finset ι // ω ∈ B' ∧ ω.card = d + 1},
      Relation.ReflTransGen (fun u w ↦ RidgeAdjacent d u.1 w.1) τ s₀ ∧
      Relation.ReflTransGen (fun u w ↦ RidgeAdjacent d u.1 w.1) s₀ τ := by
    intro τ
    have hτB' : τ.1 ∈ B ⊔ simplex (insert v η) := hstep' ▸ τ.2.1
    rcases mem_sup.mp hτB' with hτB | hS
    · let τB : {ω : Finset ι // ω ∈ B ∧ ω.card = d + 1} := ⟨τ.1, hτB, τ.2.2⟩
      let σ₀B : {ω : Finset ι // ω ∈ B ∧ ω.card = d + 1} := ⟨σ₀, hσ₀B, hσ₀c⟩
      have h1 : liftB τB = τ := Subtype.ext rfl
      have h2 : liftB σ₀B = s₀ := Subtype.ext rfl
      exact ⟨h1 ▸ h2 ▸ hlift τB σ₀B (hconn_r τB σ₀B),
        h1 ▸ h2 ▸ hlift σ₀B τB (hconn_r σ₀B τB)⟩
    · have hτ_eq : τ.1 = insert v η := Finset.eq_of_subset_of_card_le (mem_simplex.mp hS).2
        (by rw [Finset.card_insert_of_notMem hvη, hηc, τ.2.2])
      have hτ_sub : τ = ⟨insert v η, hstep' ▸ mem_sup.mpr
          (Or.inr (self_mem_simplex.mpr (Finset.insert_nonempty v η))),
          by rw [Finset.card_insert_of_notMem hvη, hηc]⟩ := Subtype.ext hτ_eq
      exact ⟨hτ_sub ▸ Relation.ReflTransGen.single hadj_step.symm,
        hτ_sub ▸ Relation.ReflTransGen.single hadj_step⟩
  exact (hto_s₀ τ₁).1.trans (hto_s₀ τ₂).2

/-- Every stacked `d`-ball has finitely many faces. -/
theorem IsStackedBall.finite_faces {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : B.faces.Finite := by
  obtain ⟨_, _, hσ, rfl⟩ := isStackedBall_iff.mp hB; exact hσ.finite_faces_ofFacets

/-- Every stacked `d`-ball is finite. -/
theorem IsStackedBall.isFinite {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : B.IsFinite :=
  isFinite_iff_faces_finite.mpr hB.finite_faces

/-- Every stacked `d`-ball is nonvoid (`B ≠ ⊥`). -/
theorem IsStackedBall.ne_bot {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : B ≠ ⊥ := by
  obtain ⟨_, σ, hσ, rfl⟩ := isStackedBall_iff.mp hB
  intro hbot
  have hmem : σ ⟨0, hσ.pos⟩ ∈ ofFacets σ := mem_ofFacets_iff.mpr
    ⟨Finset.card_pos.mp (by rw [hσ.card_eq ⟨0, hσ.pos⟩]; omega), ⟨0, hσ.pos⟩, Finset.Subset.rfl⟩
  rw [hbot] at hmem; exact hmem.elim

/-- Every stacked `d`-ball is pure of dimension `d`. -/
theorem IsStackedBall.isPure {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : B.IsPure d := by
  obtain ⟨_, _, hσ, rfl⟩ := isStackedBall_iff.mp hB; exact hσ.isPure_ofFacets

/-- Every stacked `d`-ball is shellable of dimension `d`. -/
theorem IsStackedBall.isShellable {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : B.IsShellable d := by
  obtain ⟨_, _, hσ, rfl⟩ := isStackedBall_iff.mp hB; exact hσ.isShellable_ofFacets

/-- Every stacked `d`-ball is collapsible. -/
theorem IsStackedBall.collapsible {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : Collapsible B := by
  obtain ⟨_, _, hσ, rfl⟩ := isStackedBall_iff.mp hB; exact hσ.collapsible_ofFacets

/-- Every stacked `d`-ball is a weak `d`-pseudomanifold. -/
theorem IsStackedBall.isWeakPseudomanifold {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : B.IsWeakPseudomanifold d := by
  obtain ⟨_, _, hσ, rfl⟩ := isStackedBall_iff.mp hB
  exact hσ.isPseudomanifold_ofFacets.isWeakPseudomanifold

/-- Every stacked `d`-ball is a strong `d`-pseudomanifold. -/
theorem IsStackedBall.isPseudomanifold {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsStackedBall d) : B.IsPseudomanifold d := by
  obtain ⟨_, _, hσ, rfl⟩ := isStackedBall_iff.mp hB; exact hσ.isPseudomanifold_ofFacets

/-! #### Part (3): Stellar-subdivision boundary transition and combinatorial `d`-sphere structure -/

/-- **Stacked-ball boundary transition**: attaching a `(d + 2)`-simplex `insert v η` along a free
`(d + 1)`-element face `η` of a stacked `(d + 1)`-ball `B` using a fresh vertex `v ∉ B.vertices`
transforms `B.pseudomanifoldBoundary (d + 1)` by stellar subdivision at `η` with apex `v`. -/
theorem IsStackedBall.pseudomanifoldBoundary_sup_simplex_insert [DecidableEq ι]
    {B : PreAbstractSimplicialComplex ι} {d : ℕ} {η : Finset ι} {v : ι}
    (hB : B.IsStackedBall (d + 1)) (hη : B.IsFreeFace η) (hηc : η.card = d + 1)
    (hv : v ∉ B.vertices) :
    (B ⊔ simplex (insert v η)).pseudomanifoldBoundary (d + 1) =
      stellarSubdivision (B.pseudomanifoldBoundary (d + 1)) η v :=
  PreAbstractSimplicialComplex.pseudomanifoldBoundary_sup_simplex_insert
    (hB.isPure.isFreeFace_and_card_eq_iff_isBoundaryRidge.mp ⟨hη, hηc⟩) hv

/-- Every stacked `d`-sphere is a combinatorial `d`-sphere (for every `d : ℕ`, including
`d = 0`). -/
theorem IsStackedSphere.isCombinatorialSphere [DecidableEq ι]
    {S : PreAbstractSimplicialComplex ι} {d : ℕ} (hS : S.IsStackedSphere d) :
    S.IsCombinatorialSphere d := by
  obtain ⟨B, hB, rfl⟩ := isStackedSphere_iff.mp hS
  obtain ⟨_, σ, hσ, rfl⟩ := isStackedBall_iff.mp hB
  refine prefixTake_induction hσ.pos
    (fun r hr ↦ ((prefixTake σ r hr).pseudomanifoldBoundary (d + 1)).IsCombinatorialSphere d)
    (fun hr1 ↦ by
      rw [prefixTake_one σ hr1, pseudomanifoldBoundary_simplex (by omega) (hσ.card_eq ⟨0, hr1⟩)]
      exact isCombinatorialSphere_simplexBoundary (by rw [hσ.card_eq ⟨0, hr1⟩]))
    (fun r hr_pos hr1 hIH ↦ ?_)
  obtain ⟨-, η, v, -, hηc, -, hv_not, -, -, -, hbdry, hstep⟩ :=
    attachment_step_prefixTake hσ hr_pos hr1
  let B_r := prefixTake σ r (Nat.le_of_succ_le hr1)
  have hη_mem : η ∈ B_r.pseudomanifoldBoundary (d + 1) :=
    mem_pseudomanifoldBoundary_iff.mpr ⟨Finset.card_pos.mp (by rw [hηc]; omega), η, hbdry,
      Finset.Subset.rfl⟩
  have hv_mem : ({v} : Finset ι) ∉ B_r.pseudomanifoldBoundary (d + 1) := fun h ↦
    hv_not (mem_vertices.mpr (pseudomanifoldBoundary_le B_r (d + 1) h))
  rw [hstep, pseudomanifoldBoundary_sup_simplex_insert hbdry hv_not]
  exact hIH.stellarSubdivision hη_mem hv_mem

/-- Every stacked `d`-sphere has finitely many faces. -/
theorem IsStackedSphere.finite_faces {S : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hS : S.IsStackedSphere d) : S.faces.Finite := by
  classical
  exact hS.isCombinatorialSphere.finite_faces

/-- Every stacked `d`-sphere is finite. -/
theorem IsStackedSphere.isFinite {S : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hS : S.IsStackedSphere d) : S.IsFinite :=
  isFinite_iff_faces_finite.mpr hS.finite_faces

/-- Every stacked `d`-sphere is pure of dimension `d`. -/
theorem IsStackedSphere.isPure {S : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hS : S.IsStackedSphere d) : S.IsPure d := by
  classical
  exact hS.isCombinatorialSphere.isPure

/-- Every stacked `d`-sphere is a closed weak `d`-pseudomanifold. -/
theorem IsStackedSphere.isClosedWeakPseudomanifold {S : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hS : S.IsStackedSphere d) : S.IsClosedWeakPseudomanifold d := by
  classical
  exact hS.isCombinatorialSphere.isClosedWeakPseudomanifold

/-- Every stacked `d`-sphere is a strong `d`-pseudomanifold. -/
theorem IsStackedSphere.isPseudomanifold {S : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hS : S.IsStackedSphere d) : S.IsPseudomanifold d := by
  classical
  exact hS.isCombinatorialSphere.isPseudomanifold

/-- **Topological sphere realization**: the geometric realization of the active-vertex complex
`S.activeComplex` of every stacked `d`-sphere `S` is homeomorphic to the unit Euclidean `d`-sphere
`S^d`. -/
theorem IsStackedSphere.nonempty_homeomorph_sphere_realization
    {S : PreAbstractSimplicialComplex ι} {d : ℕ} (hS : S.IsStackedSphere d) :
    Nonempty ((activeComplex S).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  have hAsph : (activeComplex S).toPreAbstractSimplicialComplex.IsCombinatorialSphere d := by
    rw [← isCombinatorialSphere_map_iff Subtype.val_injective, map_val_activeComplex]
    exact hS.isCombinatorialSphere
  exact AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization hAsph

/-! #### Part (4): Facet, skeleton, and vertex counts of stacked `d`-spheres -/

/-- **Facet count of a stacked `d`-sphere**: for a `(d + 1)`-stacking sequence `σ` of length `m`,
`((ofFacets σ).pseudomanifoldBoundary (d + 1)).facets.ncard = d * m + 2`. -/
theorem IsStackingSeq.ncard_facets_pseudomanifoldBoundary {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) :
    ((ofFacets σ).pseudomanifoldBoundary (d + 1)).facets.ncard = d * m + 2 := by
  classical
  refine prefixTake_induction hσ.pos
    (fun r hr ↦ ((prefixTake σ r hr).pseudomanifoldBoundary (d + 1)).facets.ncard = d * r + 2)
    (fun hr1 ↦ ?_) (fun r hr_pos hr1 hIH ↦ ?_)
  · rw [prefixTake_one σ hr1, pseudomanifoldBoundary_simplex (by omega) (hσ.card_eq ⟨0, hr1⟩),
      facets_simplexBoundary_eq_image_erase (by rw [hσ.card_eq ⟨0, hr1⟩]; omega)]
    have hinj : Set.InjOn (fun v ↦ (σ ⟨0, hr1⟩).erase v) (σ ⟨0, hr1⟩ : Set ι) := by
      intro x hx y hy hEq
      have hnot : x ∉ (σ ⟨0, hr1⟩).erase y := fun h ↦ by
        dsimp only at hEq; rw [← hEq] at h; exact Finset.notMem_erase x _ h
      by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hx⟩)
    rw [hinj.ncard_image, Set.ncard_coe_finset, hσ.card_eq ⟨0, hr1⟩]; ring
  · obtain ⟨-, η, v, -, hηc, -, hv_not, -, hvη, -, hbdry, hstep⟩ :=
      attachment_step_prefixTake hσ hr_pos hr1
    let B := prefixTake σ r (Nat.le_of_succ_le hr1)
    let S := B.pseudomanifoldBoundary (d + 1)
    obtain ⟨hfac, hdisj⟩ := facets_pseudomanifoldBoundary_sup_simplex_insert hbdry hv_not
    have hSfin : S.facets.Finite := finite_facets_of_finite_faces
      ((isStackingSeq_prefixTake hσ hr_pos (Nat.le_of_succ_le hr1)).finite_faces_ofFacets.subset
        (pseudomanifoldBoundary_le B (d + 1)))
    have hη_mem : η ∈ S.facets := by rw [facets_pseudomanifoldBoundary]; exact hbdry
    have himg_ncard : ((fun u ↦ insert v (η.erase u)) '' (η : Set ι)).ncard = d + 1 := by
      rw [(injOn_insert_erase hvη).ncard_image, Set.ncard_coe_finset, hηc]
    rw [hstep, hfac, Set.ncard_union_eq hdisj hSfin.sdiff (η.finite_toSet.image _),
      Set.ncard_sdiff_singleton_of_mem hη_mem, hIH, himg_ncard, Nat.mul_succ]
    omega

/-- **Codimension-one skeleton preservation**: for `1 ≤ d` and any `(d + 1)`-stacking sequence `σ`,
the `(d - 1)`-skeleton of `(ofFacets σ).pseudomanifoldBoundary (d + 1)` equals the
`(d - 1)`-skeleton of `ofFacets σ`. -/
theorem IsStackingSeq.skeleton_pseudomanifoldBoundary_eq {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 1 ≤ d) :
    ((ofFacets σ).pseudomanifoldBoundary (d + 1)).skeleton (d - 1) =
      (ofFacets σ).skeleton (d - 1) := by
  classical
  refine prefixTake_induction hσ.pos (fun r hr ↦
      ((prefixTake σ r hr).pseudomanifoldBoundary (d + 1)).skeleton (d - 1) =
        (prefixTake σ r hr).skeleton (d - 1)) (fun hr1 ↦ ?_) (fun r hr_pos hr1 hIH ↦ ?_)
  · rw [prefixTake_one σ hr1, pseudomanifoldBoundary_simplex (by omega) (hσ.card_eq ⟨0, hr1⟩)]
    refine SetLike.ext fun ω ↦ ?_
    simp only [mem_skeleton, mem_simplexBoundary, mem_simplex, Finset.ssubset_iff_subset_ne]
    refine and_congr_left fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ h.1, fun hsub ↦ ⟨hsub, fun hEq ↦ ?_⟩⟩
    have hc := congrArg Finset.card hEq; rw [hσ.card_eq ⟨0, hr1⟩] at hc; omega
  · obtain ⟨-, η, v, hη, hηc, -, hv_not, -, -, -, hbdry, hstep⟩ :=
      attachment_step_prefixTake hσ hr_pos hr1
    let B := prefixTake σ r (Nat.le_of_succ_le hr1)
    let B' := prefixTake σ (r + 1) hr1
    let S := B.pseudomanifoldBoundary (d + 1)
    have hstep' : B' = B ⊔ simplex (insert v η) := hstep
    have hS' : B'.pseudomanifoldBoundary (d + 1) = stellarSubdivision S η v := by
      rw [hstep', pseudomanifoldBoundary_sup_simplex_insert hbdry hv_not]
    refine le_antisymm (skeleton_mono (pseudomanifoldBoundary_le B' (d + 1)) le_rfl) fun ω hω ↦ ?_
    change ω ∈ B'.skeleton (d - 1) at hω
    change ω ∈ (B'.pseudomanifoldBoundary (d + 1)).skeleton (d - 1)
    obtain ⟨hωB', hωc⟩ := mem_skeleton.mp hω
    rw [mem_skeleton, hS']
    refine ⟨?_, hωc⟩
    by_cases hvω : v ∈ ω
    · have hω_notB : ω ∉ B := fun h ↦ hv_not (mem_vertices_of_mem h hvω)
      have hω_sub : ω ⊆ insert v η := by
        rw [hstep', mem_sup, mem_simplex] at hωB'; exact (hωB'.resolve_left hω_notB).2
      let ρ := ω.erase v
      have hvρ : v ∉ ρ := Finset.notMem_erase v ω
      have hρ_sub : ρ ⊆ η := fun x hx ↦
        (Finset.mem_insert.mp (hω_sub (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.mem_erase.mp hx).1
      have hρc : ρ.card < d + 1 := by
        rw [Finset.card_erase_of_mem hvω]; have := hd; omega
      have hηS : η ∈ S := mem_pseudomanifoldBoundary_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hηc]; omega), η, hbdry, Finset.Subset.rfl⟩
      rw [← Finset.insert_erase hvω, insert_mem_stellarSubdivision_iff hvρ]
      exact ⟨fun h ↦ by have := Finset.card_le_card h; rw [hηc] at this; omega,
        by rwa [Finset.union_eq_right.mpr hρ_sub]⟩
    · have hωB : ω ∈ B := (mem_sup_simplex_insert_of_notMem hη.mem hvω).mp (hstep' ▸ hωB')
      have hωS : ω ∈ S := (mem_skeleton.mp (hIH.symm ▸ mem_skeleton.mpr ⟨hωB, hωc⟩)).1
      exact (mem_stellarSubdivision_iff_of_notMem hvω).mpr
        ⟨hωS, fun h ↦ by have := Finset.card_le_card h; rw [hηc] at this; have := hd; omega⟩

/-- For `1 ≤ d` and any `(d + 1)`-stacking sequence `σ`, the boundary sphere
`(ofFacets σ).pseudomanifoldBoundary (d + 1)` has the exact same active vertices as
`ofFacets σ`. -/
theorem IsStackingSeq.vertices_pseudomanifoldBoundary_eq {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 1 ≤ d) :
    ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices = (ofFacets σ).vertices := by
  have hsk := hσ.skeleton_pseudomanifoldBoundary_eq hd
  ext v
  have hmem : ∀ (K : PreAbstractSimplicialComplex ι),
      v ∈ K.vertices ↔ ({v} : Finset ι) ∈ K.skeleton (d - 1) := fun K ↦ by
    simp [mem_skeleton, mem_vertices]
  rw [hmem, hsk, ← hmem]

/-- **Vertex count of a stacked `d`-sphere (`1 ≤ d`)**: for `1 ≤ d` and a `(d + 1)`-stacking
sequence `σ` of length `m`,
`((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices.ncard = d + m + 1`. -/
theorem IsStackingSeq.ncard_vertices_pseudomanifoldBoundary {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq (d + 1) σ) (hd : 1 ≤ d) :
    ((ofFacets σ).pseudomanifoldBoundary (d + 1)).vertices.ncard = d + m + 1 := by
  rw [hσ.vertices_pseudomanifoldBoundary_eq hd, hσ.ncard_vertices_ofFacets]; omega

/-- **Vertex count of a stacked `0`-sphere**: every stacked `0`-sphere has exactly `2` active
vertices. -/
theorem IsStackedSphere.ncard_vertices_zero {S : PreAbstractSimplicialComplex ι}
    (hS : S.IsStackedSphere 0) : S.vertices.ncard = 2 := by
  classical
  obtain ⟨V, hV, hEq⟩ := IsCombinatorialSphere.zero_iff.mp hS.isCombinatorialSphere
  obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hV
  have hverts : (simplexBoundary {u, w}).vertices = ({u, w} : Set ι) := by
    ext x
    rw [mem_vertices, mem_simplexBoundary, Finset.ssubset_iff_subset_ne]
    simp only [Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun h ↦ ?_⟩⟩
    have hc := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair huw] at hc; omega
  rw [hEq, hverts, Set.ncard_pair huw]

/-- Every stacked `0`-sphere is a linear stacked `0`-sphere. -/
theorem IsStackedSphere.isLinearStackedSphere_of_zero {S : PreAbstractSimplicialComplex ι}
    (hS : S.IsStackedSphere 0) : S.IsLinearStackedSphere 0 := by
  classical
  obtain ⟨V, hV, hEq⟩ := IsCombinatorialSphere.zero_iff.mp hS.isCombinatorialSphere
  let σ : Fin 1 → Finset ι := fun _ ↦ V
  have hσ : IsStackingSeq 1 σ := isStackingSeq_iff.mpr
    ⟨Nat.zero_lt_one, fun _ ↦ hV, fun j hj ↦ absurd hj (by have := j.2; omega)⟩
  have hiso : seqDualGraph 1 σ ≃g SimpleGraph.pathGraph 1 :=
    { toEquiv := Equiv.refl (Fin 1)
      map_rel_iff' := fun {a b} ↦ by fin_cases a; fin_cases b; simp }
  refine isLinearStackedSphere_iff.mpr ⟨ofFacets σ, ⟨1, σ, hσ, rfl, ⟨hiso⟩⟩, ?_⟩
  rw [ofFacets_singleton, pseudomanifoldBoundary_simplex le_rfl hV, hEq]

end StackingStructure

/-! ### 4. Invariance Under Injective Vertex Relabelings -/

section RelabelingInvariance

variable {ι κ : Type*} [DecidableEq κ]

/-- Pushing `ofFacets σ` forward along a vertex map `f` yields
`ofFacets (fun i ↦ (σ i).image f)`. -/
theorem ofFacets_image {m : ℕ} (σ : Fin m → Finset ι) (f : ι → κ) :
    (ofFacets σ).map f = ofFacets (fun i ↦ (σ i).image f) := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff, mem_ofFacets_iff]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρne, i, hρi⟩ := mem_ofFacets_iff.mp hρ
    exact ⟨hρne.image f, i, Finset.image_subset_image hρi⟩
  · rintro ⟨hτne, i, hτi⟩
    obtain ⟨ρ, hρi, rfl⟩ := Finset.subset_image_iff.mp hτi
    exact ⟨ρ, mem_ofFacets_iff.mpr ⟨Finset.image_nonempty.mp hτne, i, hρi⟩, rfl⟩

private lemma ofFacetsPrefix_image {m : ℕ} (σ : Fin m → Finset ι) (j : Fin m) (f : ι → κ) :
    (ofFacetsPrefix σ j).map f = ofFacetsPrefix (fun i ↦ (σ i).image f) j := by
  rw [ofFacetsPrefix_def, ofFacetsPrefix_def, ofFacets_image]

private lemma map_inf_of_injective (A B : PreAbstractSimplicialComplex ι) {f : ι → κ}
    (hf : Function.Injective f) : (A ⊓ B).map f = A.map f ⊓ B.map f := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff, mem_inf, mem_map_iff, mem_map_iff]
  constructor
  · rintro ⟨σ, ⟨hA, hB⟩, rfl⟩; exact ⟨⟨σ, hA, rfl⟩, ⟨σ, hB, rfl⟩⟩
  · rintro ⟨⟨σ₁, hA, h1⟩, ⟨σ₂, hB, h2⟩⟩
    obtain rfl : σ₁ = σ₂ := Finset.image_injective hf (h1.trans h2.symm)
    exact ⟨σ₁, ⟨hA, hB⟩, h1⟩

private lemma map_eq_map_iff_of_injective {A B : PreAbstractSimplicialComplex ι} {f : ι → κ}
    (hf : Function.Injective f) : A.map f = B.map f ↔ A = B := by
  refine ⟨fun h ↦ SetLike.ext fun σ ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hiff : σ.image f ∈ A.map f ↔ σ.image f ∈ B.map f := by rw [h]
  rw [mem_map_iff, mem_map_iff] at hiff
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨τ, hτB, heq⟩ := hiff.mp ⟨σ, hA, rfl⟩; exact Finset.image_injective hf heq ▸ hτB
  · obtain ⟨τ, hτA, heq⟩ := hiff.mpr ⟨σ, hB, rfl⟩; exact Finset.image_injective hf heq ▸ hτA

/-- An injective vertex relabeling preserves and reflects stacking sequences. -/
theorem isStackingSeq_image_iff {d m : ℕ} {σ : Fin m → Finset ι} {f : ι → κ}
    (hf : Function.Injective f) :
    IsStackingSeq d (fun i ↦ (σ i).image f) ↔ IsStackingSeq d σ := by
  rw [isStackingSeq_iff, isStackingSeq_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
  · exact forall_congr' fun i ↦ by rw [Finset.card_image_of_injective (σ i) hf]
  · rw [← ofFacetsPrefix_image, ← map_simplex, ← map_inf_of_injective _ _ hf]
    constructor
    · rintro ⟨η', hη'free, hη'c, hinf⟩
      obtain ⟨η, -, rfl⟩ := mem_map_iff.mp hη'free.mem
      refine ⟨η, (isFreeFace_map_iff hf).mp hη'free, ?_, ?_⟩
      · rwa [Finset.card_image_of_injective η hf] at hη'c
      · rwa [← map_simplex, map_eq_map_iff_of_injective hf] at hinf
    · rintro ⟨η, hηfree, hηc, hinf⟩
      refine ⟨η.image f, (isFreeFace_map_iff hf).mpr hηfree,
        by rw [Finset.card_image_of_injective η hf, hηc], by rw [← map_simplex, hinf]⟩

/-- An injective vertex relabeling preserves and reflects linear stacking sequences. -/
theorem isLinearStackingSeq_image_iff {d m : ℕ} {σ : Fin m → Finset ι} {f : ι → κ}
    (hf : Function.Injective f) :
    IsLinearStackingSeq d (fun i ↦ (σ i).image f) ↔ IsLinearStackingSeq d σ := by
  rw [isLinearStackingSeq_iff, isLinearStackingSeq_iff, isStackingSeq_image_iff hf]
  refine and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
  have himg : (((σ ⟨i, Nat.lt_of_succ_lt hi⟩).image f : Finset κ) : Set κ) ∩
      (((σ ⟨i + 1, hi⟩).image f : Finset κ) : Set κ) =
      f '' ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)) := by
    rw [Finset.coe_image, Finset.coe_image, ← Set.image_inter hf]
  rw [himg, Set.image_nonempty, Set.ncard_image_of_injective _ hf]

/-- An injective vertex relabeling preserves the sequence dual graph `seqDualGraph`. -/
theorem seqDualGraph_image {d m : ℕ} (σ : Fin m → Finset ι) {f : ι → κ}
    (hf : Function.Injective f) :
    seqDualGraph d (fun i ↦ (σ i).image f) = seqDualGraph d σ := by
  ext i j
  rw [seqDualGraph_adj, seqDualGraph_adj]
  have himg : (((σ i).image f : Finset κ) : Set κ) ∩ (((σ j).image f : Finset κ) : Set κ) =
      f '' ((σ i : Set ι) ∩ (σ j : Set ι)) := by
    rw [Finset.coe_image, Finset.coe_image, ← Set.image_inter hf]
  rw [himg, Set.image_nonempty, Set.ncard_image_of_injective _ hf]

/-- An injective vertex relabeling commutes with `pseudomanifoldBoundary`. -/
theorem pseudomanifoldBoundary_map {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ}
    (hf : Function.Injective f) :
    (K.map f).pseudomanifoldBoundary d = (K.pseudomanifoldBoundary d).map f := by
  have hbdry : ∀ ρ : Finset ι, (K.map f).IsBoundaryRidge d (ρ.image f) ↔ K.IsBoundaryRidge d ρ :=
    fun ρ ↦ by
      have hrid : (K.map f).IsRidge d (ρ.image f) ↔ K.IsRidge d ρ := by
        rw [isRidge_iff, isRidge_iff, mem_map_iff, Finset.card_image_of_injective ρ hf]
        exact and_congr_left fun _ ↦
          ⟨fun ⟨τ, hτ, hEq⟩ ↦ Finset.image_injective hf hEq ▸ hτ, fun h ↦ ⟨ρ, h, rfl⟩⟩
      have hinc : (K.map f).incidentFacets d (ρ.image f) =
          (fun σ : Finset ι ↦ σ.image f) '' K.incidentFacets d ρ := by
        ext ω; rw [mem_incidentFacets_iff, Set.mem_image, mem_map_iff]
        constructor
        · rintro ⟨⟨σ, hσK, rfl⟩, hsub, hωc⟩
          rw [Finset.image_subset_image_iff hf] at hsub
          rw [Finset.card_image_of_injective σ hf] at hωc
          exact ⟨σ, mem_incidentFacets_iff.mpr ⟨hσK, hsub, hωc⟩, rfl⟩
        · rintro ⟨σ, hσ, rfl⟩
          obtain ⟨hσK, hρσ, hσc⟩ := mem_incidentFacets_iff.mp hσ
          exact ⟨⟨σ, hσK, rfl⟩, Finset.image_subset_image hρσ,
            by rw [Finset.card_image_of_injective σ hf, hσc]⟩
      rw [isBoundaryRidge_iff, isBoundaryRidge_iff, hrid, hinc,
        (Finset.image_injective hf).injOn.encard_image]
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_pseudomanifoldBoundary_iff, mem_map_iff]
  constructor
  · rintro ⟨hτne, ω, hω, hτω⟩
    obtain ⟨ρ, -, rfl⟩ := mem_map_iff.mp (isRidge_iff.mp (isBoundaryRidge_iff.mp hω).1).1
    obtain ⟨τ₀, hτ₀ρ, rfl⟩ := Finset.subset_image_iff.mp hτω
    exact ⟨τ₀, mem_pseudomanifoldBoundary_iff.mpr
      ⟨Finset.image_nonempty.mp hτne, ρ, (hbdry ρ).mp hω, hτ₀ρ⟩, rfl⟩
  · rintro ⟨τ₀, hτ₀, rfl⟩
    obtain ⟨hτ₀ne, ρ, hρ, hτ₀ρ⟩ := mem_pseudomanifoldBoundary_iff.mp hτ₀
    exact ⟨hτ₀ne.image f, ρ.image f, (hbdry ρ).mpr hρ, Finset.image_subset_image hτ₀ρ⟩

/-- Canonical graph isomorphism between the intrinsic facet dual graphs `K.facetDualGraph d` and
`(K.map f).facetDualGraph d` induced by an injective vertex relabeling `f : ι → κ`. -/
noncomputable def facetDualGraphMapIso (K : PreAbstractSimplicialComplex ι) (d : ℕ)
    (f : ι → κ) (hf : Function.Injective f) :
    K.facetDualGraph d ≃g (K.map f).facetDualGraph d where
  toFun α := ⟨α.1.image f, (facets_map hf).symm ▸ ⟨α.1, α.2, rfl⟩⟩
  invFun β :=
    ⟨((facets_map hf ▸ β.2 : β.1 ∈ (fun σ : Finset ι ↦ σ.image f) '' K.facets)).choose,
      ((facets_map hf ▸ β.2 : β.1 ∈ (fun σ : Finset ι ↦ σ.image f) '' K.facets)).choose_spec.1⟩
  left_inv α := Subtype.ext (Finset.image_injective hf
    ((facets_map hf ▸ (⟨α.1.image f, (facets_map hf).symm ▸ ⟨α.1, α.2, rfl⟩⟩ :
      (K.map f).facets).2 :
      α.1.image f ∈ (fun σ : Finset ι ↦ σ.image f) '' K.facets)).choose_spec.2)
  right_inv β := Subtype.ext
    ((facets_map hf ▸ β.2 : β.1 ∈ (fun σ : Finset ι ↦ σ.image f) '' K.facets)).choose_spec.2
  map_rel_iff' {α β} := by
    change ((K.map f).facetDualGraph d).Adj
        ⟨α.1.image f, (facets_map hf).symm ▸ ⟨α.1, α.2, rfl⟩⟩
        ⟨β.1.image f, (facets_map hf).symm ▸ ⟨β.1, β.2, rfl⟩⟩ ↔
      (K.facetDualGraph d).Adj α β
    rw [facetDualGraph_adj, facetDualGraph_adj]
    have himg : (((α.1).image f : Finset κ) : Set κ) ∩ (((β.1).image f : Finset κ) : Set κ) =
        f '' ((α.1 : Set ι) ∩ (β.1 : Set ι)) := by
      rw [Finset.coe_image, Finset.coe_image, ← Set.image_inter hf]
    have hne : (⟨(α.1).image f, (facets_map hf).symm ▸ ⟨α.1, α.2, rfl⟩⟩ : (K.map f).facets) ≠
        ⟨(β.1).image f, (facets_map hf).symm ▸ ⟨β.1, β.2, rfl⟩⟩ ↔ α ≠ β := by
      rw [ne_eq, ne_eq, Subtype.mk.injEq, Subtype.ext_iff, (Finset.image_injective hf).eq_iff]
    rw [hne, himg, Set.image_nonempty, Set.ncard_image_of_injective _ hf]

/-- Evaluation of `facetDualGraphMapIso` on a facet `α : K.facets`. -/
@[simp]
theorem facetDualGraphMapIso_apply {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ}
    (hf : Function.Injective f) (α : K.facets) :
    (K.facetDualGraphMapIso d f hf α).1 = α.1.image f := by rfl

private lemma vertices_map (K : PreAbstractSimplicialComplex ι) (f : ι → κ) :
    (K.map f).vertices = f '' K.vertices := by
  ext y
  simp only [mem_vertices, mem_map_iff, Set.mem_image]
  constructor
  · rintro ⟨σ, hσ, hEq⟩
    obtain ⟨x, hxσ⟩ := (K.isRelLowerSet_faces hσ).1
    exact ⟨x, singleton_mem_of_mem hσ hxσ,
      Finset.mem_singleton.mp (hEq ▸ Finset.mem_image_of_mem f hxσ)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨{x}, hx, Finset.image_singleton f x⟩

private lemma exists_preimage_finset_of_subset_range {f : ι → κ} (T : Finset κ)
    (hT : (T : Set κ) ⊆ Set.range f) : ∃ S : Finset ι, S.image f = T := by
  classical
  refine ⟨T.attach.image fun y ↦ (hT y.2).choose, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hT a.2).choose_spec.symm ▸ a.2
  · exact Finset.mem_image.mpr ⟨(hT hy).choose,
      Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, (hT hy).choose_spec⟩

private lemma pullback_ofFacets {K : PreAbstractSimplicialComplex ι} {d m : ℕ}
    {τ : Fin m → Finset κ} {f : ι → κ} (hf : Function.Injective f)
    (hτ : IsStackingSeq d τ) (hEq : K.map f = ofFacets τ) :
    ∃ σ : Fin m → Finset ι,
      (fun i ↦ (σ i).image f) = τ ∧ IsStackingSeq d σ ∧ K = ofFacets σ := by
  classical
  have hmem : ∀ i : Fin m, ∃ σ_i ∈ K, σ_i.image f = τ i := fun i ↦
    mem_map_iff.mp (hEq ▸ mem_ofFacets_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hτ.card_eq i]; omega), i, Finset.Subset.rfl⟩)
  let σ : Fin m → Finset ι := fun i ↦ (hmem i).choose
  have himg : (fun i ↦ (σ i).image f) = τ := funext fun i ↦ (hmem i).choose_spec.2
  exact ⟨σ, himg, (isStackingSeq_image_iff hf).mp (himg ▸ hτ),
    (map_eq_map_iff_of_injective hf).mp (by rw [ofFacets_image, himg, hEq])⟩

private lemma pullback_sphere_ball {K : PreAbstractSimplicialComplex ι} {d m : ℕ}
    {τ : Fin m → Finset κ} {f : ι → κ} (hf : Function.Injective f) (hd : 1 ≤ d)
    (hτ : IsStackingSeq (d + 1) τ) (hEq : K.map f = (ofFacets τ).pseudomanifoldBoundary (d + 1)) :
    ∃ σ : Fin m → Finset ι, (fun i ↦ (σ i).image f) = τ ∧ IsStackingSeq (d + 1) σ ∧
      K = (ofFacets σ).pseudomanifoldBoundary (d + 1) := by
  classical
  have hV : (ofFacets τ).vertices = (K.map f).vertices := by
    rw [hEq, hτ.vertices_pseudomanifoldBoundary_eq hd]
  have hτ_sub : ∀ i : Fin m, (τ i : Set κ) ⊆ Set.range f := fun i y hy ↦ by
    have hyV : y ∈ (K.map f).vertices := hV ▸ mem_vertices_of_mem
      (mem_ofFacets_iff.mpr ⟨Finset.card_pos.mp (by rw [hτ.card_eq i]; omega), i,
        Finset.Subset.rfl⟩) hy
    rw [vertices_map] at hyV
    obtain ⟨x, -, rfl⟩ := hyV; exact ⟨x, rfl⟩
  let σ : Fin m → Finset ι :=
    fun i ↦ (exists_preimage_finset_of_subset_range (τ i) (hτ_sub i)).choose
  have himg : (fun i ↦ (σ i).image f) = τ :=
    funext fun i ↦ (exists_preimage_finset_of_subset_range (τ i) (hτ_sub i)).choose_spec
  exact ⟨σ, himg, (isStackingSeq_image_iff hf).mp (himg ▸ hτ),
    (map_eq_map_iff_of_injective hf).mp (by
      rw [← pseudomanifoldBoundary_map hf, ofFacets_image, himg, hEq])⟩

/-- An injective vertex relabeling preserves and reflects `IsStackedBall`. -/
theorem isStackedBall_map_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ}
    (hf : Function.Injective f) :
    (K.map f).IsStackedBall d ↔ K.IsStackedBall d := by
  rw [isStackedBall_iff, isStackedBall_iff]
  constructor
  · rintro ⟨m, τ, hτ, hEq⟩
    obtain ⟨σ, -, hσ, hK⟩ := pullback_ofFacets hf hτ hEq; exact ⟨m, σ, hσ, hK⟩
  · rintro ⟨m, σ, hσ, rfl⟩
    exact ⟨m, fun i ↦ (σ i).image f, (isStackingSeq_image_iff hf).mpr hσ, ofFacets_image σ f⟩

/-- An injective vertex relabeling preserves and reflects `IsLinearStackedBall`. -/
theorem isLinearStackedBall_map_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ}
    (hf : Function.Injective f) :
    (K.map f).IsLinearStackedBall d ↔ K.IsLinearStackedBall d := by
  rw [isLinearStackedBall_iff, isLinearStackedBall_iff]
  constructor
  · rintro ⟨m, τ, hτ, hEq, ⟨hiso⟩⟩
    obtain ⟨σ, himg, hσ, hK⟩ := pullback_ofFacets hf hτ hEq
    have hiso' : seqDualGraph d σ ≃g SimpleGraph.pathGraph m := by
      rw [← seqDualGraph_image σ hf, himg]; exact hiso
    exact ⟨m, σ, hσ, hK, ⟨hiso'⟩⟩
  · rintro ⟨m, σ, hσ, rfl, ⟨hiso⟩⟩
    refine ⟨m, fun i ↦ (σ i).image f, (isStackingSeq_image_iff hf).mpr hσ, ofFacets_image σ f,
      ⟨?_⟩⟩
    rwa [seqDualGraph_image σ hf]

/-- An injective vertex relabeling preserves and reflects `IsStackedSphere`. -/
theorem isStackedSphere_map_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ}
    (hf : Function.Injective f) :
    (K.map f).IsStackedSphere d ↔ K.IsStackedSphere d := by
  classical
  constructor
  · intro hKf
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨V, hV, hEq⟩ := IsCombinatorialSphere.zero_iff.mp hKf.isCombinatorialSphere
      have hV_sub : (V : Set κ) ⊆ Set.range f := fun y hy ↦ by
        have hy_mem : ({y} : Finset κ) ∈ K.map f := hEq ▸ singleton_mem_simplexBoundary.mpr
          ⟨hy, fun h ↦ by have := congrArg Finset.card h; simp [hV] at this⟩
        obtain ⟨x, -, rfl⟩ := (vertices_map K f ▸ mem_vertices.mpr hy_mem : y ∈ f '' K.vertices)
        exact ⟨x, rfl⟩
      obtain ⟨U, hUf⟩ := exists_preimage_finset_of_subset_range V hV_sub
      have hU_card : U.card = 2 := by rw [← Finset.card_image_of_injective U hf, hUf, hV]
      have hK_eq : K = simplexBoundary U := (map_eq_map_iff_of_injective hf).mp (by
        let e : ι ↪ κ := ⟨f, hf⟩
        have he : (simplexBoundary U).map f = simplexBoundary (U.image f) :=
          map_simplexBoundary U e
        rw [he, hUf, hEq])
      have hσ : IsStackingSeq 1 (fun _ : Fin 1 ↦ U) := isStackingSeq_iff.mpr
        ⟨Nat.zero_lt_one, fun _ ↦ hU_card, fun j hj ↦ absurd hj (by have := j.2; omega)⟩
      refine isStackedSphere_iff.mpr ⟨ofFacets (fun _ : Fin 1 ↦ U), hσ.isStackedBall, ?_⟩
      rw [ofFacets_singleton, pseudomanifoldBoundary_simplex le_rfl hU_card, hK_eq]
    · obtain ⟨B', hB', hEq⟩ := isStackedSphere_iff.mp hKf
      obtain ⟨m, τ, hτ, rfl⟩ := isStackedBall_iff.mp hB'
      obtain ⟨σ, -, hσ, hK⟩ := pullback_sphere_ball hf hd hτ hEq
      exact isStackedSphere_iff.mpr ⟨ofFacets σ, hσ.isStackedBall, hK⟩
  · intro hK
    obtain ⟨B, hB, rfl⟩ := isStackedSphere_iff.mp hK
    exact isStackedSphere_iff.mpr
      ⟨B.map f, (isStackedBall_map_iff hf).mpr hB, (pseudomanifoldBoundary_map hf).symm⟩

/-- An injective vertex relabeling preserves and reflects `IsLinearStackedSphere`. -/
theorem isLinearStackedSphere_map_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ}
    (hf : Function.Injective f) :
    (K.map f).IsLinearStackedSphere d ↔ K.IsLinearStackedSphere d := by
  constructor
  · intro hKf
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ((isStackedSphere_map_iff hf).mp hKf.isStackedSphere).isLinearStackedSphere_of_zero
    · obtain ⟨B', hB', hEq⟩ := isLinearStackedSphere_iff.mp hKf
      obtain ⟨m, τ, hτ, rfl, ⟨hiso⟩⟩ := isLinearStackedBall_iff.mp hB'
      obtain ⟨σ, himg, hσ, hK⟩ := pullback_sphere_ball hf hd hτ hEq
      have hiso' : seqDualGraph (d + 1) σ ≃g SimpleGraph.pathGraph m := by
        rw [← seqDualGraph_image σ hf, himg]; exact hiso
      exact isLinearStackedSphere_iff.mpr ⟨ofFacets σ, ⟨m, σ, hσ, rfl, ⟨hiso'⟩⟩, hK⟩
  · intro hK
    obtain ⟨B, hB, rfl⟩ := isLinearStackedSphere_iff.mp hK
    exact isLinearStackedSphere_iff.mpr
      ⟨B.map f, (isLinearStackedBall_map_iff hf).mpr hB, (pseudomanifoldBoundary_map hf).symm⟩

end RelabelingInvariance

end PreAbstractSimplicialComplex

end
