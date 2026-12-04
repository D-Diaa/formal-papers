module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Geometry.Convex.Polytope.BoundaryComplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Tactic.Ring

/-!
# Simplicial Forman–Ricci Curvature: Faces, Neighbors, and Definitions

Foundational definitions, simplicial structure theorems, isomorphism invariance, and extremal
complex evaluations for unweighted Forman–Ricci curvature on finite abstract simplicial complexes:
dimension-indexed face finsets, simplicial boundaries and cofaces, parallel and transverse
neighbor relations, integer-valued and average Forman–Ricci curvature, bijection and cardinality
identities, full-simplex and coface-free formulas, common-neighbor finsets on simple graphs, and
concrete `Fin 3` witnesses.

## Main declarations

- `PaperLib.AbstractSimplicialComplex.facesOfDim`,
  `PaperLib.AbstractSimplicialComplex.facesOfDim_def`,
  `PaperLib.AbstractSimplicialComplex.mem_facesOfDim_iff`,
  `PaperLib.AbstractSimplicialComplex.facesOfDim_cliqueComplex_eq_cliqueFinset`:
  `d`-dimensional faces and identification with `(d + 1)`-cliques of a simple graph.
- `PaperLib.AbstractSimplicialComplex.simplicialBoundary`,
  `PaperLib.AbstractSimplicialComplex.cofaceFinset`,
  `PaperLib.AbstractSimplicialComplex.simplicialBoundary_succ_eq_powersetCard`,
  `PaperLib.AbstractSimplicialComplex.mem_simplicialBoundary_succ_iff_exists_erase`,
  `PaperLib.AbstractSimplicialComplex.simplicialBoundary_eq_image_erase`,
  `PaperLib.AbstractSimplicialComplex.card_simplicialBoundary`:
  codimension-one boundary faces, erase characterizations, cardinality `d + 1`, and cofaces.
- `PaperLib.AbstractSimplicialComplex.HaveCommonBoundary`,
  `PaperLib.AbstractSimplicialComplex.HaveCommonCoface`,
  `PaperLib.AbstractSimplicialComplex.AreFaceNeighbors`,
  `PaperLib.AbstractSimplicialComplex.AreParallelNeighbors`,
  `PaperLib.AbstractSimplicialComplex.AreTransverseNeighbors`,
  `PaperLib.AbstractSimplicialComplex.faceNeighborFinset`,
  `PaperLib.AbstractSimplicialComplex.parallelNeighborFinset`,
  `PaperLib.AbstractSimplicialComplex.transverseNeighborFinset`,
  `PaperLib.AbstractSimplicialComplex.card_faceNeighborFinset_eq_add`:
  neighbor relations, finsets, and disjoint partition `|N_α| = |P_α| + |T_α|`.
- `PaperLib.AbstractSimplicialComplex.formanCurvature`,
  `PaperLib.AbstractSimplicialComplex.formanCurvature_eq_add_dim_add_one`,
  `PaperLib.AbstractSimplicialComplex.avgFormanCurvature`,
  `PaperLib.AbstractSimplicialComplex.avgFormanCurvature_mul_card`:
  unweighted simplicial Forman–Ricci curvature `F_d(α)` and average curvature `F̄_d(K)`.
- `PaperLib.AbstractSimplicialComplex.haveCommonCoface_iff_union_mem_facesOfDim`,
  `PaperLib.AbstractSimplicialComplex.haveCommonBoundary_iff_card_inter`,
  `PaperLib.AbstractSimplicialComplex.cofaceFinset_inter_eq_singleton_of_haveCommonCoface`,
  `PaperLib.AbstractSimplicialComplex.simplicialBoundary_inter_eq_singleton_of_haveCommonBoundary`,
  `PaperLib.AbstractSimplicialComplex.haveCommonBoundary_of_haveCommonCoface`,
  `PaperLib.AbstractSimplicialComplex.areFaceNeighbors_iff_haveCommonBoundary`,
  `PaperLib.AbstractSimplicialComplex.areTransverseNeighbors_iff_haveCommonCoface`,
  `PaperLib.AbstractSimplicialComplex.mem_parallelNeighborFinset_iff_union_notMem`,
  `PaperLib.AbstractSimplicialComplex.transverseNeighborFinset_eq_image_prod`,
  `PaperLib.AbstractSimplicialComplex.card_transverseNeighborFinset`,
  `PaperLib.AbstractSimplicialComplex.card_parallelNeighborFinset_eq_sub`,
  `PaperLib.AbstractSimplicialComplex.faceNeighborFinset_eq_biUnion_cofaceFinset`,
  `PaperLib.AbstractSimplicialComplex.card_faceNeighborFinset_eq_sum_coface_sub`,
  `PaperLib.AbstractSimplicialComplex.formanCurvature_eq_mul_coface_sub_card_faceNeighborFinset`,
  `PaperLib.AbstractSimplicialComplex.formanCurvature_eq_sum_coface_simplicialBoundary`:
  simplicial neighbor structure, transverse and boundary-coface bijections, and
  coface–neighbor and boundary-degree curvature identities for `1 ≤ d`.
- `PaperLib.AbstractSimplicialComplex.facesOfDim_mapEquiv`,
  `PaperLib.AbstractSimplicialComplex.simplicialBoundary_mapEquiv`,
  `PaperLib.AbstractSimplicialComplex.cofaceFinset_mapEquiv`,
  `PaperLib.AbstractSimplicialComplex.formanCurvature_mapEquiv`,
  `PaperLib.AbstractSimplicialComplex.cofaceFinset_top_eq_image`,
  `PaperLib.AbstractSimplicialComplex.card_cofaceFinset_top`,
  `PaperLib.AbstractSimplicialComplex.parallelNeighborFinset_top`,
  `PaperLib.AbstractSimplicialComplex.formanCurvature_top`,
  `PaperLib.AbstractSimplicialComplex.formanCurvature_eq_succ_sub_card_of_cofaceFinset_eq_empty`:
  isomorphism invariance, full-simplex evaluations, and coface-free curvature formulas.
- `PaperLib.SimpleGraph.faceNeighborFinset`, `PaperLib.SimpleGraph.faceNeighborFinset_empty`,
  `PaperLib.SimpleGraph.faceNeighborFinset_singleton`,
  `PaperLib.SimpleGraph.coe_faceNeighborFinset_pair`,
  `PaperLib.SimpleGraph.disjoint_faceNeighborFinset`,
  `PaperLib.SimpleGraph.faceNeighborFinset_antitone`,
  `PaperLib.SimpleGraph.faceNeighborFinset_insert`,
  `PaperLib.SimpleGraph.mem_cliqueComplex_facesOfDim_iff_isNClique`:
  common-neighbor finsets of vertex subsets and clique-face identification.
- `PaperLib.AbstractSimplicialComplex.formanCurvature_top_fin_three_pair`,
  `PaperLib.AbstractSimplicialComplex.formanCurvature_simplexBoundaryUniv_fin_three_pair`,
  `PaperLib.AbstractSimplicialComplex.formanCurvature_bot_fin_three_singleton`:
  concrete `Fin 3` witnesses on `⊤`, `simplexBoundaryUniv`, and `⊥`.

## References

- R. Forman, *Bochner's Method for Cell Complexes and Combinatorial Ricci Curvature*,
  Discrete & Computational Geometry 29 (2003), 323–374, `doi:10.1007/s00454-002-0743-x`.
- M. Weber, E. Saucan, and J. Jost, *Characterizing complex networks with Forman–Ricci curvature
  and associated geometric flows*, Journal of Complex Networks 5 (2017), 527–550,
  `doi:10.1093/comnet/cnw030`.
- W. Leal, G. Restrepo, P. F. Stadler, and J. Jost, *Forman–Ricci Curvature for Hypergraphs*,
  Advances in Complex Systems 24 (2021), 2150003, `doi:10.1142/s021952592150003x`.
-/

public section

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

section SimplicialFacesAndNeighbors

variable {ι : Type*}

/-! ### Dimension-Indexed Faces, Boundary Faces, and Cofaces -/

/-- The finite set of `d`-dimensional faces of an abstract simplicial complex `K` on a finite
vertex type `ι`, consisting of all `α ∈ K` with cardinality `d + 1`. -/
noncomputable def facesOfDim (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ) :
    Finset (Finset ι) := by
  classical exact Finset.univ.filter fun α ↦ α ∈ K ∧ α.card = d + 1

/-- Definitional equation for `AbstractSimplicialComplex.facesOfDim`. -/
lemma facesOfDim_def (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ) :
    facesOfDim K d =
      by classical exact Finset.univ.filter fun α ↦ α ∈ K ∧ α.card = d + 1 := (rfl)

/-- Membership characterization for `K.facesOfDim d`: `α` belongs to `K.facesOfDim d` iff `α ∈ K`
and `α.card = d + 1`. -/
@[simp, grind =]
theorem mem_facesOfDim_iff {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α : Finset ι} :
    α ∈ facesOfDim K d ↔ α ∈ K ∧ α.card = d + 1 := by
  rw [facesOfDim_def]
  simp

/-- The `d`-dimensional faces of the Whitney clique complex `G.cliqueComplex` coincide with the
`(d + 1)`-clique finset `G.cliqueFinset (d + 1)`. -/
theorem facesOfDim_cliqueComplex_eq_cliqueFinset [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (d : ℕ) :
    facesOfDim G.cliqueComplex d = G.cliqueFinset (d + 1) := by
  ext α
  rw [mem_facesOfDim_iff, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.mem_cliqueComplex_iff,
    SimpleGraph.isNClique_iff]
  refine ⟨fun ⟨⟨_, hcl⟩, hcard⟩ ↦ ⟨hcl, hcard⟩, fun ⟨hcl, hcard⟩ ↦ ⟨⟨?_, hcl⟩, hcard⟩⟩
  exact Finset.card_pos.mp (by omega)

/-- The finite set of codimension-one boundary faces of `α` in `K` at dimension `d`: empty when
`d = 0`, and otherwise all `(d - 1)`-faces `γ` of `K` contained in `α`. -/
noncomputable def simplicialBoundary (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) : Finset (Finset ι) := by
  classical exact if d = 0 then ∅ else (facesOfDim K (d - 1)).filter fun γ ↦ γ ⊆ α

/-- Definitional equation for `AbstractSimplicialComplex.simplicialBoundary`. -/
lemma simplicialBoundary_def (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) :
    simplicialBoundary K d α =
      by classical exact if d = 0 then ∅ else (facesOfDim K (d - 1)).filter fun γ ↦ γ ⊆ α := (rfl)

/-- The simplicial boundary of any set in dimension `0` is empty. -/
@[simp, grind =]
theorem simplicialBoundary_zero (K : AbstractSimplicialComplex ι) [Fintype ι] (α : Finset ι) :
    simplicialBoundary K 0 α = ∅ := by
  rw [simplicialBoundary_def]
  simp

/-- Membership characterization for `K.simplicialBoundary d α`: `γ` is a boundary face of `α` at
dimension `d` iff `1 ≤ d`, `γ ∈ K`, `γ.card = d`, and `γ ⊆ α`. -/
@[grind =]
theorem mem_simplicialBoundary_iff {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α γ : Finset ι} :
    γ ∈ simplicialBoundary K d α ↔ 1 ≤ d ∧ γ ∈ K ∧ γ.card = d ∧ γ ⊆ α := by
  rw [simplicialBoundary_def]
  cases d with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Finset.mem_filter, mem_facesOfDim_iff, Nat.le_add_left, true_and]
    tauto

/-- For any face `α ∈ K` and positive dimension `m + 1`, the simplicial boundary
`K.simplicialBoundary (m + 1) α` equals `α.powersetCard (m + 1)`. -/
theorem simplicialBoundary_succ_eq_powersetCard {K : AbstractSimplicialComplex ι} [Fintype ι]
    {m : ℕ} {α : Finset ι} (hα : α ∈ K) :
    simplicialBoundary K (m + 1) α = α.powersetCard (m + 1) := by
  ext γ
  rw [mem_simplicialBoundary_iff, Finset.mem_powersetCard]
  refine ⟨fun ⟨_, _, hcard, hsub⟩ ↦ ⟨hsub, hcard⟩, fun ⟨hsub, hcard⟩ ↦ ?_⟩
  have hne : γ.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨Nat.succ_pos m, (K.isRelLowerSet_faces hα).2 hsub hne, hcard, hsub⟩

/-- For an `(m + 1)`-face `α ∈ K.facesOfDim (m + 1)`, the boundary faces in
`K.simplicialBoundary (m + 1) α` are precisely the vertex deletions `α.erase x` for `x ∈ α`. -/
theorem mem_simplicialBoundary_succ_iff_exists_erase {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {m : ℕ} {α γ : Finset ι} (hα : α ∈ facesOfDim K (m + 1)) :
    γ ∈ simplicialBoundary K (m + 1) α ↔ ∃ x ∈ α, γ = α.erase x := by
  have hmem : α ∈ K := (mem_facesOfDim_iff.mp hα).1
  have hcard : α.card = m + 2 := (mem_facesOfDim_iff.mp hα).2
  rw [simplicialBoundary_succ_eq_powersetCard hmem, Finset.mem_powersetCard]
  refine ⟨fun ⟨hsub, hγcard⟩ ↦ ?_, ?_⟩
  · have hsdiff : (α \ γ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨x, hx⟩ := hsdiff
    rw [Finset.mem_sdiff] at hx
    refine ⟨x, hx.1, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · exact Finset.subset_erase.mpr ⟨hsub, hx.2⟩
    · rw [Finset.card_erase_of_mem hx.1, hcard, hγcard]; omega
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Finset.erase_subset x α, ?_⟩
    rw [Finset.card_erase_of_mem hx, hcard]; omega

/-- Every `d`-face `α ∈ K.facesOfDim d` of positive dimension `1 ≤ d` has exactly `d + 1`
codimension-one boundary faces. -/
theorem card_simplicialBoundary {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    (simplicialBoundary K d α).card = d + 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  subst hm
  obtain ⟨hmem, hcard⟩ := mem_facesOfDim_iff.mp hα
  rw [simplicialBoundary_succ_eq_powersetCard hmem, Finset.card_powersetCard, hcard]
  rw [← Nat.choose_symm (Nat.le_add_right (m + 1) 1), Nat.add_sub_cancel_left,
    Nat.choose_one_right]

/-- The finite set of `(d + 1)`-dimensional faces `β` of `K` containing `α`. -/
noncomputable def cofaceFinset (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) : Finset (Finset ι) := by
  classical exact (facesOfDim K (d + 1)).filter fun β ↦ α ⊆ β

/-- Definitional equation for `AbstractSimplicialComplex.cofaceFinset`. -/
lemma cofaceFinset_def (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ) (α : Finset ι) :
    cofaceFinset K d α =
      by classical exact (facesOfDim K (d + 1)).filter fun β ↦ α ⊆ β := (rfl)

/-- Membership characterization for `K.cofaceFinset d α`: `β ∈ K.cofaceFinset d α` iff `β ∈ K`,
`β.card = d + 2`, and `α ⊆ β`. -/
@[grind =]
theorem mem_cofaceFinset_iff {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α β : Finset ι} :
    β ∈ cofaceFinset K d α ↔ β ∈ K ∧ β.card = d + 2 ∧ α ⊆ β := by
  rw [cofaceFinset_def]
  simp [and_assoc]

/-! ### Face-Neighbor, Parallel-Neighbor, and Transverse-Neighbor Relations -/

/-- Two vertex sets `α` and `α'` share a codimension-one boundary face in `K` at dimension `d`
when `1 ≤ d` and there exists `γ ∈ K` with `γ.card = d` and `γ ⊆ α`, `γ ⊆ α'`. -/
def HaveCommonBoundary (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) : Prop :=
  1 ≤ d ∧ ∃ γ ∈ K, γ.card = d ∧ γ ⊆ α ∧ γ ⊆ α'

/-- Definitional equation for `AbstractSimplicialComplex.HaveCommonBoundary`. -/
lemma haveCommonBoundary_def (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) :
    HaveCommonBoundary K d α α' =
      (1 ≤ d ∧ ∃ γ ∈ K, γ.card = d ∧ γ ⊆ α ∧ γ ⊆ α') := (rfl)

/-- Characterization of `K.HaveCommonBoundary d α α'`. -/
@[grind =]
theorem haveCommonBoundary_iff {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι} :
    HaveCommonBoundary K d α α' ↔ 1 ≤ d ∧ ∃ γ ∈ K, γ.card = d ∧ γ ⊆ α ∧ γ ⊆ α' :=
  Iff.rfl

/-- Sharing a common boundary face in `K` is symmetric. -/
theorem HaveCommonBoundary.symm {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι}
    (h : HaveCommonBoundary K d α α') : HaveCommonBoundary K d α' α := by
  rcases h with ⟨hd, γ, hγ, hcard, h1, h2⟩
  exact ⟨hd, γ, hγ, hcard, h2, h1⟩

/-- Two vertex sets `α` and `α'` share a codimension-one coface in `K` at dimension `d` when
there exists `β ∈ K` with `β.card = d + 2` and `α ⊆ β`, `α' ⊆ β`. -/
def HaveCommonCoface (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) : Prop :=
  ∃ β ∈ K, β.card = d + 2 ∧ α ⊆ β ∧ α' ⊆ β

/-- Definitional equation for `AbstractSimplicialComplex.HaveCommonCoface`. -/
lemma haveCommonCoface_def (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) :
    HaveCommonCoface K d α α' = ∃ β ∈ K, β.card = d + 2 ∧ α ⊆ β ∧ α' ⊆ β := (rfl)

/-- Characterization of `K.HaveCommonCoface d α α'`. -/
@[grind =]
theorem haveCommonCoface_iff {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι} :
    HaveCommonCoface K d α α' ↔ ∃ β ∈ K, β.card = d + 2 ∧ α ⊆ β ∧ α' ⊆ β :=
  Iff.rfl

/-- Sharing a common coface in `K` is symmetric. -/
theorem HaveCommonCoface.symm {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι}
    (h : HaveCommonCoface K d α α') : HaveCommonCoface K d α' α := by
  rcases h with ⟨β, hβ, hcard, h1, h2⟩
  exact ⟨β, hβ, hcard, h2, h1⟩

/-- Distinct `d`-faces `α ≠ α'` of `K` are face neighbors when they share either a common
boundary `(d - 1)`-face or a common `(d + 1)`-coface. -/
def AreFaceNeighbors (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) : Prop :=
  α ≠ α' ∧ α ∈ K ∧ α.card = d + 1 ∧ α' ∈ K ∧ α'.card = d + 1 ∧
    (HaveCommonBoundary K d α α' ∨ HaveCommonCoface K d α α')

/-- Definitional equation for `AbstractSimplicialComplex.AreFaceNeighbors`. -/
lemma areFaceNeighbors_def (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) :
    AreFaceNeighbors K d α α' =
      (α ≠ α' ∧ α ∈ K ∧ α.card = d + 1 ∧ α' ∈ K ∧ α'.card = d + 1 ∧
        (HaveCommonBoundary K d α α' ∨ HaveCommonCoface K d α α')) := (rfl)

/-- Characterization of `K.AreFaceNeighbors d α α'`. -/
theorem areFaceNeighbors_iff {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι} :
    AreFaceNeighbors K d α α' ↔
      α ≠ α' ∧ α ∈ K ∧ α.card = d + 1 ∧ α' ∈ K ∧ α'.card = d + 1 ∧
        (HaveCommonBoundary K d α α' ∨ HaveCommonCoface K d α α') :=
  Iff.rfl

/-- The face-neighbor relation `K.AreFaceNeighbors d` is symmetric. -/
theorem AreFaceNeighbors.symm {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι}
    (h : AreFaceNeighbors K d α α') : AreFaceNeighbors K d α' α :=
  ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1,
    h.2.2.2.2.2.elim (fun hb ↦ Or.inl hb.symm) (fun hc ↦ Or.inr hc.symm)⟩

/-- The face-neighbor relation `K.AreFaceNeighbors d` is irreflexive. -/
theorem AreFaceNeighbors.irrefl (K : AbstractSimplicialComplex ι) (d : ℕ) (α : Finset ι) :
    ¬ AreFaceNeighbors K d α α :=
  fun h ↦ h.1 rfl

/-- Face neighbors `α` and `α'` in dimension `d` are parallel neighbors when they do not share
both a common boundary `(d - 1)`-face and a common `(d + 1)`-coface. -/
def AreParallelNeighbors (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) : Prop :=
  AreFaceNeighbors K d α α' ∧ ¬ (HaveCommonBoundary K d α α' ∧ HaveCommonCoface K d α α')

/-- Definitional equation for `AbstractSimplicialComplex.AreParallelNeighbors`. -/
lemma areParallelNeighbors_def (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) :
    AreParallelNeighbors K d α α' =
      (AreFaceNeighbors K d α α' ∧
        ¬ (HaveCommonBoundary K d α α' ∧ HaveCommonCoface K d α α')) := (rfl)

/-- Characterization of `K.AreParallelNeighbors d α α'`. -/
theorem areParallelNeighbors_iff {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι} :
    AreParallelNeighbors K d α α' ↔
      AreFaceNeighbors K d α α' ∧ ¬ (HaveCommonBoundary K d α α' ∧ HaveCommonCoface K d α α') :=
  Iff.rfl

/-- The parallel-neighbor relation `K.AreParallelNeighbors d` is symmetric. -/
theorem AreParallelNeighbors.symm {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι}
    (h : AreParallelNeighbors K d α α') : AreParallelNeighbors K d α' α :=
  ⟨h.1.symm, fun ⟨hb, hc⟩ ↦ h.2 ⟨hb.symm, hc.symm⟩⟩

/-- Face neighbors `α` and `α'` in dimension `d` are transverse neighbors when they share both a
common boundary `(d - 1)`-face and a common `(d + 1)`-coface. -/
def AreTransverseNeighbors (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) : Prop :=
  AreFaceNeighbors K d α α' ∧ HaveCommonBoundary K d α α' ∧ HaveCommonCoface K d α α'

/-- Definitional equation for `AbstractSimplicialComplex.AreTransverseNeighbors`. -/
lemma areTransverseNeighbors_def (K : AbstractSimplicialComplex ι) (d : ℕ) (α α' : Finset ι) :
    AreTransverseNeighbors K d α α' =
      (AreFaceNeighbors K d α α' ∧ HaveCommonBoundary K d α α' ∧ HaveCommonCoface K d α α') :=
  (rfl)

/-- Characterization of `K.AreTransverseNeighbors d α α'`. -/
theorem areTransverseNeighbors_iff {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι} :
    AreTransverseNeighbors K d α α' ↔
      AreFaceNeighbors K d α α' ∧ HaveCommonBoundary K d α α' ∧ HaveCommonCoface K d α α' :=
  Iff.rfl

/-- The transverse-neighbor relation `K.AreTransverseNeighbors d` is symmetric. -/
theorem AreTransverseNeighbors.symm {K : AbstractSimplicialComplex ι} {d : ℕ} {α α' : Finset ι}
    (h : AreTransverseNeighbors K d α α') : AreTransverseNeighbors K d α' α :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-! ### Neighbor Finsets and Partition Identity -/

/-- The finite set of all `d`-faces `α'` of `K` that are face neighbors of `α`. -/
noncomputable def faceNeighborFinset (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) : Finset (Finset ι) := by
  classical exact (facesOfDim K d).filter fun α' ↦ AreFaceNeighbors K d α α'

/-- Definitional equation for `AbstractSimplicialComplex.faceNeighborFinset`. -/
lemma faceNeighborFinset_def (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) :
    faceNeighborFinset K d α =
      by classical exact (facesOfDim K d).filter fun α' ↦ AreFaceNeighbors K d α α' := (rfl)

/-- Membership characterization for `K.faceNeighborFinset d α`. -/
@[grind =]
theorem mem_faceNeighborFinset_iff {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α α' : Finset ι} :
    α' ∈ faceNeighborFinset K d α ↔ AreFaceNeighbors K d α α' := by
  rw [faceNeighborFinset_def]
  simp only [Finset.mem_filter, mem_facesOfDim_iff, and_iff_right_iff_imp]
  intro h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- The finite set of all `d`-faces `α'` of `K` that are parallel neighbors of `α`. -/
noncomputable def parallelNeighborFinset (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) : Finset (Finset ι) := by
  classical exact (facesOfDim K d).filter fun α' ↦ AreParallelNeighbors K d α α'

/-- Definitional equation for `AbstractSimplicialComplex.parallelNeighborFinset`. -/
lemma parallelNeighborFinset_def (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) :
    parallelNeighborFinset K d α =
      by classical exact (facesOfDim K d).filter fun α' ↦ AreParallelNeighbors K d α α' := (rfl)

/-- Membership characterization for `K.parallelNeighborFinset d α`. -/
@[simp, grind =]
theorem mem_parallelNeighborFinset_iff {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α α' : Finset ι} :
    α' ∈ parallelNeighborFinset K d α ↔ AreParallelNeighbors K d α α' := by
  rw [parallelNeighborFinset_def]
  simp only [Finset.mem_filter, mem_facesOfDim_iff, and_iff_right_iff_imp]
  intro h
  exact ⟨h.1.2.2.2.1, h.1.2.2.2.2.1⟩

/-- The finite set of all `d`-faces `α'` of `K` that are transverse neighbors of `α`. -/
noncomputable def transverseNeighborFinset (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) : Finset (Finset ι) := by
  classical exact (facesOfDim K d).filter fun α' ↦ AreTransverseNeighbors K d α α'

/-- Definitional equation for `AbstractSimplicialComplex.transverseNeighborFinset`. -/
lemma transverseNeighborFinset_def (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) :
    transverseNeighborFinset K d α =
      by classical exact (facesOfDim K d).filter fun α' ↦ AreTransverseNeighbors K d α α' := (rfl)

/-- Membership characterization for `K.transverseNeighborFinset d α`. -/
@[simp, grind =]
theorem mem_transverseNeighborFinset_iff {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α α' : Finset ι} :
    α' ∈ transverseNeighborFinset K d α ↔ AreTransverseNeighbors K d α α' := by
  rw [transverseNeighborFinset_def]
  simp only [Finset.mem_filter, mem_facesOfDim_iff, and_iff_right_iff_imp]
  intro h
  exact ⟨h.1.2.2.2.1, h.1.2.2.2.2.1⟩

/-- The parallel-neighbor and transverse-neighbor finsets of `α` are disjoint. -/
theorem parallelNeighborFinset_disjoint_transverseNeighborFinset
    (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ) (α : Finset ι) :
    Disjoint (parallelNeighborFinset K d α) (transverseNeighborFinset K d α) :=
  Finset.disjoint_left.mpr fun _ hp ht ↦
    (mem_parallelNeighborFinset_iff.mp hp).2 (mem_transverseNeighborFinset_iff.mp ht).2

/-- The union of the parallel-neighbor and transverse-neighbor finsets of `α` equals the full
face-neighbor finset `K.faceNeighborFinset d α`. -/
theorem parallelNeighborFinset_union_transverseNeighborFinset
    (K : AbstractSimplicialComplex ι) [Fintype ι] [DecidableEq ι] (d : ℕ) (α : Finset ι) :
    parallelNeighborFinset K d α ∪ transverseNeighborFinset K d α = faceNeighborFinset K d α := by
  ext α'
  simp only [Finset.mem_union, mem_parallelNeighborFinset_iff, mem_transverseNeighborFinset_iff,
    mem_faceNeighborFinset_iff, areParallelNeighbors_iff, areTransverseNeighbors_iff]
  tauto

/-- The number of face neighbors of `α` splits as the sum of the numbers of parallel and
transverse neighbors: `|N_α| = |P_α| + |T_α|`. -/
theorem card_faceNeighborFinset_eq_add (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) :
    (faceNeighborFinset K d α).card =
      (parallelNeighborFinset K d α).card + (transverseNeighborFinset K d α).card := by
  classical
  rw [← parallelNeighborFinset_union_transverseNeighborFinset K d α,
    Finset.card_union_of_disjoint (parallelNeighborFinset_disjoint_transverseNeighborFinset K d α)]

/-! ### Simplicial Forman–Ricci Curvature and Average Curvature -/

/-- The unweighted integer-valued simplicial Forman–Ricci curvature `F_d(α)` of a `d`-face `α` in
`K`, given by `|cofaceFinset| + |simplicialBoundary| - |parallelNeighborFinset|`. -/
noncomputable def formanCurvature (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) : ℤ :=
  ((cofaceFinset K d α).card : ℤ) + ((simplicialBoundary K d α).card : ℤ) -
    ((parallelNeighborFinset K d α).card : ℤ)

/-- Definitional equation for `AbstractSimplicialComplex.formanCurvature`. -/
lemma formanCurvature_def (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ)
    (α : Finset ι) :
    formanCurvature K d α =
      ((cofaceFinset K d α).card : ℤ) + ((simplicialBoundary K d α).card : ℤ) -
        ((parallelNeighborFinset K d α).card : ℤ) := (rfl)

/-- For a `d`-face `α ∈ K.facesOfDim d` of positive dimension `1 ≤ d`, the unweighted Forman–Ricci
curvature simplifies to `|cofaceFinset| + (d + 1) - |parallelNeighborFinset|`. -/
theorem formanCurvature_eq_add_dim_add_one {K : AbstractSimplicialComplex ι} [Fintype ι]
    {d : ℕ} {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    formanCurvature K d α =
      ((cofaceFinset K d α).card : ℤ) + ((d : ℤ) + 1) -
        ((parallelNeighborFinset K d α).card : ℤ) := by
  rw [formanCurvature_def, card_simplicialBoundary hd hα]
  push_cast
  rfl

/-- The average unweighted `d`-dimensional Forman–Ricci curvature of a finite abstract simplicial
complex `K` (totalized to `0` when `K.facesOfDim d = ∅`). -/
noncomputable def avgFormanCurvature (K : AbstractSimplicialComplex ι) [Fintype ι]
    (d : ℕ) : ℝ :=
  (∑ α ∈ facesOfDim K d, (formanCurvature K d α : ℝ)) / ((facesOfDim K d).card : ℝ)

/-- Definitional equation for `AbstractSimplicialComplex.avgFormanCurvature`. -/
lemma avgFormanCurvature_def (K : AbstractSimplicialComplex ι) [Fintype ι] (d : ℕ) :
    avgFormanCurvature K d =
      (∑ α ∈ facesOfDim K d, (formanCurvature K d α : ℝ)) / ((facesOfDim K d).card : ℝ) := (rfl)

/-- Multiplying the average `d`-dimensional Forman–Ricci curvature by the number of `d`-faces
recovers the total curvature sum whenever `K.facesOfDim d` is nonempty. -/
theorem avgFormanCurvature_mul_card {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    (hne : (facesOfDim K d).Nonempty) :
    avgFormanCurvature K d * ((facesOfDim K d).card : ℝ) =
      ∑ α ∈ facesOfDim K d, (formanCurvature K d α : ℝ) := by
  have hcard : ((facesOfDim K d).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  rw [avgFormanCurvature_def, div_mul_cancel₀ _ hcard]

end SimplicialFacesAndNeighbors

section SimplicialStructure

variable {ι : Type*}

/-! ### Simplicial Structure in Positive Dimension -/

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`, the simplicial boundary `K.simplicialBoundary d α`
equals the image of `α` under single-vertex deletion `x ↦ α.erase x`. -/
theorem simplicialBoundary_eq_image_erase {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    simplicialBoundary K d α = α.image fun x ↦ α.erase x := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  subst hm
  ext γ
  rw [mem_simplicialBoundary_succ_iff_exists_erase hα, Finset.mem_image]
  simp [eq_comm]

private lemma card_union_ge_add_two_of_ne {d : ℕ} {α α' : Finset ι} [DecidableEq ι]
    (hcard : α.card = d + 1) (hcard' : α'.card = d + 1) (hne : α ≠ α') :
    d + 2 ≤ (α ∪ α').card := by
  have hss : α ⊂ α ∪ α' := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, fun heq ↦ hne ?_⟩
    exact (Finset.eq_of_subset_of_card_le (heq ▸ Finset.subset_union_right)
      (by omega)).symm
  have hlt : α.card < (α ∪ α').card := Finset.card_lt_card hss
  omega

/-- Distinct `d`-faces `α ≠ α'` share a common `(d + 1)`-coface in `K` iff `α ∪ α'` is a
`(d + 1)`-face of `K`. -/
theorem haveCommonCoface_iff_union_mem_facesOfDim {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α α' : Finset ι} (hα : α ∈ facesOfDim K d)
    (hα' : α' ∈ facesOfDim K d) (hne : α ≠ α') :
    HaveCommonCoface K d α α' ↔ α ∪ α' ∈ facesOfDim K (d + 1) := by
  rw [haveCommonCoface_iff, mem_facesOfDim_iff]
  have hcard : α.card = d + 1 := (mem_facesOfDim_iff.mp hα).2
  have hcard' : α'.card = d + 1 := (mem_facesOfDim_iff.mp hα').2
  constructor
  · rintro ⟨β, hβmem, hβcard, hsub, hsub'⟩
    have hle := card_union_ge_add_two_of_ne hcard hcard' hne
    have hunion : α ∪ α' = β :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset hsub hsub') (by omega)
    exact hunion ▸ ⟨hβmem, hβcard⟩
  · rintro ⟨hmem, hucard⟩
    exact ⟨α ∪ α', hmem, hucard, Finset.subset_union_left, Finset.subset_union_right⟩

/-- For `1 ≤ d`, distinct `d`-faces `α ≠ α'` share a common boundary `(d - 1)`-face iff
`|(α ∩ α')| = d`. -/
theorem haveCommonBoundary_iff_card_inter {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α α' : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d)
    (hα' : α' ∈ facesOfDim K d) (hne : α ≠ α') :
    HaveCommonBoundary K d α α' ↔ (α ∩ α').card = d := by
  obtain ⟨hαmem, hαcard⟩ := mem_facesOfDim_iff.mp hα
  obtain ⟨_, hα'card⟩ := mem_facesOfDim_iff.mp hα'
  rw [haveCommonBoundary_iff]
  constructor
  · rintro ⟨_, γ, _, hγcard, hsub, hsub'⟩
    have hle : γ.card ≤ (α ∩ α').card := Finset.card_le_card (Finset.subset_inter hsub hsub')
    have hss : α ∩ α' ⊂ α := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_left, fun heq ↦ hne ?_⟩
      exact Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by omega)
    have hlt : (α ∩ α').card < α.card := Finset.card_lt_card hss
    omega
  · intro hinter
    have hne_inter : (α ∩ α').Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hd, α ∩ α', (K.isRelLowerSet_faces hαmem).2 Finset.inter_subset_left hne_inter,
      hinter, Finset.inter_subset_left, Finset.inter_subset_right⟩

/-- If distinct `d`-faces `α ≠ α'` share a `(d + 1)`-coface, their unique common coface is
`α ∪ α'`. -/
theorem cofaceFinset_inter_eq_singleton_of_haveCommonCoface {K : AbstractSimplicialComplex ι}
    [Fintype ι] [DecidableEq ι] {d : ℕ} {α α' : Finset ι} (hα : α ∈ facesOfDim K d)
    (hα' : α' ∈ facesOfDim K d) (hne : α ≠ α') (hco : HaveCommonCoface K d α α') :
    cofaceFinset K d α ∩ cofaceFinset K d α' = {α ∪ α'} := by
  obtain ⟨hmem, hucard⟩ :=
    mem_facesOfDim_iff.mp ((haveCommonCoface_iff_union_mem_facesOfDim hα hα' hne).mp hco)
  ext β
  simp only [Finset.mem_inter, mem_cofaceFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, hβcard, hsub⟩, ⟨_, _, hsub'⟩⟩
    exact (Finset.eq_of_subset_of_card_le (Finset.union_subset hsub hsub') (by omega)).symm
  · rintro rfl
    exact ⟨⟨hmem, hucard, Finset.subset_union_left⟩, ⟨hmem, hucard, Finset.subset_union_right⟩⟩

/-- If distinct `d`-faces `α ≠ α'` share a `(d + 1)`-coface, then `|(α ∩ α')| = d`. -/
theorem card_inter_eq_of_haveCommonCoface {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α α' : Finset ι} (hα : α ∈ facesOfDim K d)
    (hα' : α' ∈ facesOfDim K d) (hne : α ≠ α') (hco : HaveCommonCoface K d α α') :
    (α ∩ α').card = d := by
  have hucard : (α ∪ α').card = d + 2 :=
    (mem_facesOfDim_iff.mp ((haveCommonCoface_iff_union_mem_facesOfDim hα hα' hne).mp hco)).2
  have hsum := Finset.card_union_add_card_inter α α'
  have hαcard := (mem_facesOfDim_iff.mp hα).2
  have hα'card := (mem_facesOfDim_iff.mp hα').2
  omega

/-- If distinct `d`-faces `α ≠ α'` share a boundary `(d - 1)`-face, their unique shared boundary
face is `α ∩ α'`. -/
theorem simplicialBoundary_inter_eq_singleton_of_haveCommonBoundary
    {K : AbstractSimplicialComplex ι} [Fintype ι] [DecidableEq ι] {d : ℕ} {α α' : Finset ι}
    (hα : α ∈ facesOfDim K d) (hα' : α' ∈ facesOfDim K d) (hne : α ≠ α')
    (hbd : HaveCommonBoundary K d α α') :
    simplicialBoundary K d α ∩ simplicialBoundary K d α' = {α ∩ α'} := by
  have hd : 1 ≤ d := hbd.1
  have hinter : (α ∩ α').card = d :=
    (haveCommonBoundary_iff_card_inter hd hα hα' hne).mp hbd
  have himem : α ∩ α' ∈ K :=
    (K.isRelLowerSet_faces (mem_facesOfDim_iff.mp hα).1).2 Finset.inter_subset_left
      (Finset.card_pos.mp (by omega))
  ext γ
  simp only [Finset.mem_inter, mem_simplicialBoundary_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, _, hγcard, hsub⟩, ⟨_, _, _, hsub'⟩⟩
    exact Finset.eq_of_subset_of_card_le (Finset.subset_inter hsub hsub') (by omega)
  · rintro rfl
    exact ⟨⟨hd, himem, hinter, Finset.inter_subset_left⟩,
      ⟨hd, himem, hinter, Finset.inter_subset_right⟩⟩

/-- If distinct `d`-faces `α ≠ α'` share a boundary `(d - 1)`-face, then `|(α ∪ α')| = d + 2`. -/
theorem card_union_eq_of_haveCommonBoundary {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α α' : Finset ι} (hα : α ∈ facesOfDim K d)
    (hα' : α' ∈ facesOfDim K d) (hne : α ≠ α') (hbd : HaveCommonBoundary K d α α') :
    (α ∪ α').card = d + 2 := by
  have hinter : (α ∩ α').card = d :=
    (haveCommonBoundary_iff_card_inter hbd.1 hα hα' hne).mp hbd
  have hsum := Finset.card_union_add_card_inter α α'
  have hαcard := (mem_facesOfDim_iff.mp hα).2
  have hα'card := (mem_facesOfDim_iff.mp hα').2
  omega

/-- For `1 ≤ d`, upper adjacency of `d`-faces implies lower adjacency: if `α, α' ∈ K.facesOfDim d`
share a `(d + 1)`-coface, then they share a boundary `(d - 1)`-face. -/
theorem haveCommonBoundary_of_haveCommonCoface {K : AbstractSimplicialComplex ι} [Fintype ι]
    {d : ℕ} {α α' : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d)
    (hα' : α' ∈ facesOfDim K d) (hco : HaveCommonCoface K d α α') :
    HaveCommonBoundary K d α α' := by
  classical
  by_cases hne : α = α'
  · subst hne
    have hpos : 0 < (simplicialBoundary K d α).card := by rw [card_simplicialBoundary hd hα]; omega
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, hγmem, hγcard, hsub⟩ := mem_simplicialBoundary_iff.mp hγ
    exact ⟨hd, γ, hγmem, hγcard, hsub, hsub⟩
  · exact (haveCommonBoundary_iff_card_inter hd hα hα' hne).mpr
      (card_inter_eq_of_haveCommonCoface hα hα' hne hco)

/-- For `1 ≤ d`, distinct `d`-faces `α ≠ α'` are face neighbors iff they share a boundary
`(d - 1)`-face. -/
theorem areFaceNeighbors_iff_haveCommonBoundary {K : AbstractSimplicialComplex ι} [Fintype ι]
    {d : ℕ} {α α' : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d)
    (hα' : α' ∈ facesOfDim K d) (hne : α ≠ α') :
    AreFaceNeighbors K d α α' ↔ HaveCommonBoundary K d α α' := by
  obtain ⟨hαmem, hαcard⟩ := mem_facesOfDim_iff.mp hα
  obtain ⟨hα'mem, hα'card⟩ := mem_facesOfDim_iff.mp hα'
  rw [areFaceNeighbors_iff]
  refine ⟨fun ⟨_, _, _, _, _, hor⟩ ↦ hor.elim id
    (haveCommonBoundary_of_haveCommonCoface hd hα hα'),
    fun hbd ↦ ⟨hne, hαmem, hαcard, hα'mem, hα'card, Or.inl hbd⟩⟩

/-- For `1 ≤ d`, distinct `d`-faces `α ≠ α'` are transverse neighbors iff they share a common
`(d + 1)`-coface. -/
theorem areTransverseNeighbors_iff_haveCommonCoface {K : AbstractSimplicialComplex ι} [Fintype ι]
    {d : ℕ} {α α' : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d)
    (hα' : α' ∈ facesOfDim K d) (hne : α ≠ α') :
    AreTransverseNeighbors K d α α' ↔ HaveCommonCoface K d α α' := by
  rw [areTransverseNeighbors_iff, areFaceNeighbors_iff_haveCommonBoundary hd hα hα' hne]
  exact ⟨fun ⟨_, _, hco⟩ ↦ hco, fun hco ↦
    let hbd := haveCommonBoundary_of_haveCommonCoface hd hα hα' hco
    ⟨hbd, hbd, hco⟩⟩

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`, a `d`-face `α'` is a parallel neighbor of `α` iff it is
a face neighbor of `α` with `α ∪ α' ∉ K`. -/
theorem mem_parallelNeighborFinset_iff_union_notMem {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α α' : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    α' ∈ parallelNeighborFinset K d α ↔ α' ∈ faceNeighborFinset K d α ∧ α ∪ α' ∉ K := by
  rw [mem_parallelNeighborFinset_iff, mem_faceNeighborFinset_iff, areParallelNeighbors_iff]
  constructor
  · rintro ⟨hface, hnot⟩
    refine ⟨hface, fun hunion ↦ hnot ?_⟩
    have hne : α ≠ α' := hface.1
    have hα' : α' ∈ facesOfDim K d := mem_facesOfDim_iff.mpr ⟨hface.2.2.2.1, hface.2.2.2.2.1⟩
    have hbd := (areFaceNeighbors_iff_haveCommonBoundary hd hα hα' hne).mp hface
    have hucard := card_union_eq_of_haveCommonBoundary hα hα' hne hbd
    exact ⟨hbd, (haveCommonCoface_iff_union_mem_facesOfDim hα hα' hne).mpr
      (mem_facesOfDim_iff.mpr ⟨hunion, hucard⟩)⟩
  · rintro ⟨hface, hnotun⟩
    refine ⟨hface, fun ⟨_, hco⟩ ↦ hnotun ?_⟩
    have hα' : α' ∈ facesOfDim K d := mem_facesOfDim_iff.mpr ⟨hface.2.2.2.1, hface.2.2.2.2.1⟩
    exact (mem_facesOfDim_iff.mp ((haveCommonCoface_iff_union_mem_facesOfDim hα hα' hface.1).mp
      hco)).1

private lemma erase_mem_transverse_of_mem_prod {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d) {x : ι} {β : Finset ι}
    (hx : x ∈ α) (hβ : β ∈ cofaceFinset K d α) :
    β.erase x ∈ facesOfDim K d ∧ α ≠ β.erase x ∧ HaveCommonCoface K d α (β.erase x) := by
  obtain ⟨hβmem, hβcard, hsub⟩ := mem_cofaceFinset_iff.mp hβ
  have hcard : (β.erase x).card = d + 1 := by rw [Finset.card_erase_of_mem (hsub hx), hβcard]; omega
  have hne : (β.erase x).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : β.erase x ∈ K := (K.isRelLowerSet_faces hβmem).2 (Finset.erase_subset x β) hne
  have hne_α : α ≠ β.erase x := fun heq ↦ (Finset.notMem_erase x β) (heq ▸ hx)
  exact ⟨mem_facesOfDim_iff.mpr ⟨hmem, hcard⟩, hne_α,
    ⟨β, hβmem, hβcard, hsub, Finset.erase_subset x β⟩⟩

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`, the map `(x, β) ↦ β.erase x` is injective on
`α ×ˢ K.cofaceFinset d α`. -/
theorem injOn_erase_prod_cofaceFinset {K : AbstractSimplicialComplex ι} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    Set.InjOn (fun p : ι × Finset ι ↦ p.2.erase p.1) ↑(α ×ˢ cofaceFinset K d α) := by
  rintro ⟨x₁, β₁⟩ h1 ⟨x₂, β₂⟩ h2 heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
  obtain ⟨hα₁, hne₁, hco₁⟩ := erase_mem_transverse_of_mem_prod hd h1.1 h1.2
  have hβ₁_inter : β₁ ∈ cofaceFinset K d α ∩ cofaceFinset K d (β₁.erase x₁) := by
    obtain ⟨hβmem, hβcard, _⟩ := mem_cofaceFinset_iff.mp h1.2
    exact Finset.mem_inter.mpr ⟨h1.2, mem_cofaceFinset_iff.mpr
      ⟨hβmem, hβcard, Finset.erase_subset x₁ β₁⟩⟩
  have hβ₂_inter : β₂ ∈ cofaceFinset K d α ∩ cofaceFinset K d (β₁.erase x₁) := by
    obtain ⟨hβmem, hβcard, _⟩ := mem_cofaceFinset_iff.mp h2.2
    exact Finset.mem_inter.mpr ⟨h2.2, mem_cofaceFinset_iff.mpr
      ⟨hβmem, hβcard, heq.symm ▸ Finset.erase_subset x₂ β₂⟩⟩
  have hinter := cofaceFinset_inter_eq_singleton_of_haveCommonCoface hα hα₁ hne₁ hco₁
  have hβeq : β₁ = β₂ := by
    rw [hinter, Finset.mem_singleton] at hβ₁_inter hβ₂_inter
    exact hβ₁_inter.trans hβ₂_inter.symm
  subst hβeq
  have hx₁β : x₁ ∈ β₁ := (mem_cofaceFinset_iff.mp h1.2).2.2 h1.1
  have hxnot : x₁ ∉ β₁.erase x₂ := by rw [← heq]; exact Finset.notMem_erase x₁ β₁
  have hx : x₁ = x₂ := by
    by_contra hne_x
    exact hxnot (Finset.mem_erase.mpr ⟨hne_x, hx₁β⟩)
  exact Prod.ext hx rfl

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`, the transverse neighbor finset
`K.transverseNeighborFinset d α` is the image of `α ×ˢ K.cofaceFinset d α` under
`(x, β) ↦ β.erase x`. -/
theorem transverseNeighborFinset_eq_image_prod {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    transverseNeighborFinset K d α = (α ×ˢ cofaceFinset K d α).image fun p ↦ p.2.erase p.1 := by
  ext α'
  rw [mem_transverseNeighborFinset_iff, Finset.mem_image]
  constructor
  · intro htr
    have hne : α ≠ α' := htr.1.1
    have hα' : α' ∈ facesOfDim K d := mem_facesOfDim_iff.mpr ⟨htr.1.2.2.2.1, htr.1.2.2.2.2.1⟩
    have hco := (areTransverseNeighbors_iff_haveCommonCoface hd hα hα' hne).mp htr
    obtain ⟨hucard_mem, hucard⟩ :=
      mem_facesOfDim_iff.mp ((haveCommonCoface_iff_union_mem_facesOfDim hα hα' hne).mp hco)
    have hsdiff : (α \ α').Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub
        (by rw [(mem_facesOfDim_iff.mp hα).2, (mem_facesOfDim_iff.mp hα').2]))
    obtain ⟨x, hx⟩ := hsdiff
    rw [Finset.mem_sdiff] at hx
    refine ⟨(x, α ∪ α'), Finset.mem_product.mpr ⟨hx.1, mem_cofaceFinset_iff.mpr
      ⟨hucard_mem, hucard, Finset.subset_union_left⟩⟩, ?_⟩
    dsimp only
    refine (Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨Finset.subset_union_right, hx.2⟩) ?_).symm
    have hxu : x ∈ α ∪ α' := Finset.mem_union_left α' hx.1
    rw [Finset.card_erase_of_mem hxu, hucard, (mem_facesOfDim_iff.mp hα').2]
    omega
  · rintro ⟨⟨x, β⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp
    obtain ⟨hα', hne, hco⟩ := erase_mem_transverse_of_mem_prod hd hp.1 hp.2
    exact (areTransverseNeighbors_iff_haveCommonCoface hd hα hα' hne).mpr hco

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`, `|N_K^⋔(α)| = (d + 1) * |cof_K(α)|`. -/
theorem card_transverseNeighborFinset {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    (transverseNeighborFinset K d α).card = (d + 1) * (cofaceFinset K d α).card := by
  classical
  rw [transverseNeighborFinset_eq_image_prod hd hα,
    Finset.card_image_of_injOn (injOn_erase_prod_cofaceFinset hd hα), Finset.card_product,
    (mem_facesOfDim_iff.mp hα).2]

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`,
`|P_K(α)| = |N_K(α)| - (d + 1) * |cof_K(α)|` in `ℤ`. -/
theorem card_parallelNeighborFinset_eq_sub {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ}
    {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    ((parallelNeighborFinset K d α).card : ℤ) =
      ((faceNeighborFinset K d α).card : ℤ) -
        ((d : ℤ) + 1) * ((cofaceFinset K d α).card : ℤ) := by
  have hsum := card_faceNeighborFinset_eq_add K d α
  have htr := card_transverseNeighborFinset hd hα
  zify at hsum htr
  omega

/-- For `α ∈ K.facesOfDim d`, the deleted coface finsets `(K.cofaceFinset (d - 1) γ).erase α`
for distinct boundary faces `γ ∈ K.simplicialBoundary d α` are pairwise disjoint. -/
theorem pairwiseDisjoint_cofaceFinset_erase {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α : Finset ι} (hα : α ∈ facesOfDim K d) :
    (simplicialBoundary K d α : Set (Finset ι)).PairwiseDisjoint
      fun γ ↦ (cofaceFinset K (d - 1) γ).erase α := by
  intro γ₁ hγ₁ γ₂ hγ₂ hne
  dsimp only [Function.onFun]
  rw [Finset.mem_coe, mem_simplicialBoundary_iff] at hγ₁ hγ₂
  rw [Finset.disjoint_left]
  intro α' h1 h2
  rw [Finset.mem_erase, mem_cofaceFinset_iff] at h1 h2
  have hne' : α ≠ α' := h1.1.symm
  have hα'card : α'.card = d - 1 + 2 := h1.2.2.1
  have hα' : α' ∈ facesOfDim K d := mem_facesOfDim_iff.mpr ⟨h1.2.1, by omega⟩
  have hbd : HaveCommonBoundary K d α α' := ⟨hγ₁.1, γ₁, hγ₁.2.1, hγ₁.2.2.1, hγ₁.2.2.2, h1.2.2.2⟩
  have hinter : (α ∩ α').card = d := (haveCommonBoundary_iff_card_inter hγ₁.1 hα hα' hne').mp hbd
  have h1eq : γ₁ = α ∩ α' :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hγ₁.2.2.2 h1.2.2.2) (by omega)
  have h2eq : γ₂ = α ∩ α' :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hγ₂.2.2.2 h2.2.2.2) (by omega)
  exact hne (h1eq.trans h2eq.symm)

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`, the face-neighbor finset `K.faceNeighborFinset d α`
decomposes as the disjoint union over `γ ∈ K.simplicialBoundary d α` of
`(K.cofaceFinset (d - 1) γ).erase α`. -/
theorem faceNeighborFinset_eq_biUnion_cofaceFinset {K : AbstractSimplicialComplex ι} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    faceNeighborFinset K d α =
      (simplicialBoundary K d α).biUnion fun γ ↦ (cofaceFinset K (d - 1) γ).erase α := by
  ext α'
  rw [mem_faceNeighborFinset_iff, Finset.mem_biUnion]
  constructor
  · intro hface
    have hne : α ≠ α' := hface.1
    have hα' : α' ∈ facesOfDim K d := mem_facesOfDim_iff.mpr ⟨hface.2.2.2.1, hface.2.2.2.2.1⟩
    have hbd := (areFaceNeighbors_iff_haveCommonBoundary hd hα hα' hne).mp hface
    have hinter : (α ∩ α').card = d := (haveCommonBoundary_iff_card_inter hd hα hα' hne).mp hbd
    have himem : α ∩ α' ∈ K :=
      (K.isRelLowerSet_faces (mem_facesOfDim_iff.mp hα).1).2 Finset.inter_subset_left
        (Finset.card_pos.mp (by omega))
    refine ⟨α ∩ α', mem_simplicialBoundary_iff.mpr
      ⟨hd, himem, hinter, Finset.inter_subset_left⟩, ?_⟩
    have hα'card : α'.card = d + 1 := hface.2.2.2.2.1
    rw [Finset.mem_erase, mem_cofaceFinset_iff]
    exact ⟨hne.symm, hface.2.2.2.1, by omega, Finset.inter_subset_right⟩
  · rintro ⟨γ, hγ, hα'⟩
    rw [mem_simplicialBoundary_iff] at hγ
    rw [Finset.mem_erase, mem_cofaceFinset_iff] at hα'
    have hne : α ≠ α' := hα'.1.symm
    have hcard' : α'.card = d - 1 + 2 := hα'.2.2.1
    have hα'mem : α' ∈ facesOfDim K d := mem_facesOfDim_iff.mpr ⟨hα'.2.1, by omega⟩
    exact (areFaceNeighbors_iff_haveCommonBoundary hd hα hα'mem hne).mpr
      ⟨hd, γ, hγ.2.1, hγ.2.2.1, hγ.2.2.2, hα'.2.2.2⟩

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`,
`|N_K(α)| = (∑ γ ∈ K.simplicialBoundary d α, |cof_K(γ)|) - (d + 1)` in `ℤ`. -/
theorem card_faceNeighborFinset_eq_sum_coface_sub {K : AbstractSimplicialComplex ι} [Fintype ι]
    {d : ℕ} {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    ((faceNeighborFinset K d α).card : ℤ) =
      (∑ γ ∈ simplicialBoundary K d α, ((cofaceFinset K (d - 1) γ).card : ℤ)) -
        ((d : ℤ) + 1) := by
  classical
  have hbi :
      (faceNeighborFinset K d α).card =
        ∑ γ ∈ simplicialBoundary K d α, ((cofaceFinset K (d - 1) γ).erase α).card := by
    rw [faceNeighborFinset_eq_biUnion_cofaceFinset hd hα,
      Finset.card_biUnion (pairwiseDisjoint_cofaceFinset_erase hα)]
  have hterm :
      ∀ γ ∈ simplicialBoundary K d α,
        (((cofaceFinset K (d - 1) γ).erase α).card : ℤ) =
          ((cofaceFinset K (d - 1) γ).card : ℤ) - 1 := by
    intro γ hγ
    rw [mem_simplicialBoundary_iff] at hγ
    obtain ⟨hαmem, hαcard⟩ := mem_facesOfDim_iff.mp hα
    have hmem_cof : α ∈ cofaceFinset K (d - 1) γ :=
      mem_cofaceFinset_iff.mpr ⟨hαmem, by omega, hγ.2.2.2⟩
    have hsucc := Finset.card_erase_add_one hmem_cof
    zify at hsucc
    omega
  rw [hbi, Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
    card_simplicialBoundary hd hα, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`,
`F_d^K(α) = (d + 2) * |cof_K(α)| + (d + 1) - |N_K(α)|`. -/
theorem formanCurvature_eq_mul_coface_sub_card_faceNeighborFinset
    {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d)
    (hα : α ∈ facesOfDim K d) :
    formanCurvature K d α =
      ((d : ℤ) + 2) * ((cofaceFinset K d α).card : ℤ) + ((d : ℤ) + 1) -
        ((faceNeighborFinset K d α).card : ℤ) := by
  rw [formanCurvature_eq_add_dim_add_one hd hα, card_parallelNeighborFinset_eq_sub hd hα]
  ring

/-- For `1 ≤ d` and `α ∈ K.facesOfDim d`,
`F_d^K(α) = 2 * (d + 1) + (d + 2) * |cof_K(α)| - ∑ γ ∈ ∂_K(α), |cof_K(γ)|`. -/
theorem formanCurvature_eq_sum_coface_simplicialBoundary {K : AbstractSimplicialComplex ι}
    [Fintype ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d) (hα : α ∈ facesOfDim K d) :
    formanCurvature K d α =
      2 * ((d : ℤ) + 1) + ((d : ℤ) + 2) * ((cofaceFinset K d α).card : ℤ) -
        ∑ γ ∈ simplicialBoundary K d α, ((cofaceFinset K (d - 1) γ).card : ℤ) := by
  rw [formanCurvature_eq_mul_coface_sub_card_faceNeighborFinset hd hα,
    card_faceNeighborFinset_eq_sum_coface_sub hd hα]
  ring

end SimplicialStructure

section BasicExamples

variable {ι ι' : Type*}

/-! ### Isomorphism Invariance, Full Simplex, and Coface-Free Faces -/

/-- Helper equivalence: a finset `τ : Finset ι'` belongs to `K.mapEquiv e` iff `τ = σ.image e` for
some `σ ∈ K`. -/
private lemma mem_mapEquiv_iff_exists_image {K : AbstractSimplicialComplex ι} [DecidableEq ι']
    (e : ι ≃ ι') {τ : Finset ι'} :
    τ ∈ K.mapEquiv e ↔ ∃ σ ∈ K, σ.image e = τ := by
  rw [mem_mapEquiv_iff]
  constructor
  · intro hτ
    refine ⟨τ.map e.symm.toEmbedding, hτ, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_map_equiv, Equiv.symm_symm]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha,
      fun hx ↦ ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    have heq : (σ.image e).map e.symm.toEmbedding = σ := by
      ext x
      simp
    rwa [heq]

/-- An image `σ.image e` belongs to `K.mapEquiv e` iff `σ ∈ K`. -/
theorem image_mem_mapEquiv_iff {K : AbstractSimplicialComplex ι} [DecidableEq ι'] (e : ι ≃ ι')
    {σ : Finset ι} :
    σ.image e ∈ K.mapEquiv e ↔ σ ∈ K := by
  rw [mem_mapEquiv_iff_exists_image e]
  refine ⟨?_, fun h ↦ ⟨σ, h, rfl⟩⟩
  rintro ⟨σ', hσ', heq⟩
  rwa [← (Finset.image_injective e.injective) heq]

/-- The `d`-faces of `K.mapEquiv e` are the `e`-images of the `d`-faces of `K`. -/
theorem facesOfDim_mapEquiv (K : AbstractSimplicialComplex ι) [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (d : ℕ) :
    facesOfDim (K.mapEquiv e) d = (facesOfDim K d).image (·.image e) := by
  classical
  ext τ
  rw [mem_facesOfDim_iff, mem_mapEquiv_iff_exists_image e, Finset.mem_image]
  constructor
  · rintro ⟨⟨σ, hσ, rfl⟩, hcard⟩
    rw [Finset.card_image_of_injective σ e.injective] at hcard
    exact ⟨σ, mem_facesOfDim_iff.mpr ⟨hσ, hcard⟩, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hσmem, hcard⟩ := mem_facesOfDim_iff.mp hσ
    exact ⟨⟨σ, hσmem, rfl⟩, by rw [Finset.card_image_of_injective σ e.injective, hcard]⟩

/-- The simplicial boundary commutes with `mapEquiv e`. -/
theorem simplicialBoundary_mapEquiv (K : AbstractSimplicialComplex ι) [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (d : ℕ) (α : Finset ι) :
    simplicialBoundary (K.mapEquiv e) d (α.image e) =
      (simplicialBoundary K d α).image (·.image e) := by
  classical
  ext τ
  rw [mem_simplicialBoundary_iff, mem_mapEquiv_iff_exists_image e, Finset.mem_image]
  constructor
  · rintro ⟨hd, ⟨γ, hγ, rfl⟩, hcard, hsub⟩
    rw [Finset.card_image_of_injective γ e.injective] at hcard
    rw [Finset.image_subset_image_iff e.injective] at hsub
    exact ⟨γ, mem_simplicialBoundary_iff.mpr ⟨hd, hγ, hcard, hsub⟩, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨hd, hγmem, hcard, hsub⟩ := mem_simplicialBoundary_iff.mp hγ
    exact ⟨hd, ⟨γ, hγmem, rfl⟩, by rw [Finset.card_image_of_injective γ e.injective, hcard],
      Finset.image_subset_image hsub⟩

/-- The coface finset commutes with `mapEquiv e`. -/
theorem cofaceFinset_mapEquiv (K : AbstractSimplicialComplex ι) [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (d : ℕ) (α : Finset ι) :
    cofaceFinset (K.mapEquiv e) d (α.image e) = (cofaceFinset K d α).image (·.image e) := by
  classical
  ext τ
  rw [mem_cofaceFinset_iff, mem_mapEquiv_iff_exists_image e, Finset.mem_image]
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, hcard, hsub⟩
    rw [Finset.card_image_of_injective β e.injective] at hcard
    rw [Finset.image_subset_image_iff e.injective] at hsub
    exact ⟨β, mem_cofaceFinset_iff.mpr ⟨hβ, hcard, hsub⟩, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨hβmem, hcard, hsub⟩ := mem_cofaceFinset_iff.mp hβ
    exact ⟨⟨β, hβmem, rfl⟩, by rw [Finset.card_image_of_injective β e.injective, hcard],
      Finset.image_subset_image hsub⟩

private lemma haveCommonBoundary_mapEquiv_iff (K : AbstractSimplicialComplex ι) [DecidableEq ι']
    (e : ι ≃ ι') (d : ℕ) (α α' : Finset ι) :
    HaveCommonBoundary (K.mapEquiv e) d (α.image e) (α'.image e) ↔
      HaveCommonBoundary K d α α' := by
  simp only [haveCommonBoundary_iff, mem_mapEquiv_iff_exists_image e]
  constructor
  · rintro ⟨hd, _, ⟨γ, hγ, rfl⟩, hcard, h1, h2⟩
    rw [Finset.card_image_of_injective γ e.injective] at hcard
    rw [Finset.image_subset_image_iff e.injective] at h1 h2
    exact ⟨hd, γ, hγ, hcard, h1, h2⟩
  · rintro ⟨hd, γ, hγ, hcard, h1, h2⟩
    exact ⟨hd, γ.image e, ⟨γ, hγ, rfl⟩,
      by rw [Finset.card_image_of_injective γ e.injective, hcard],
      Finset.image_subset_image h1, Finset.image_subset_image h2⟩

private lemma haveCommonCoface_mapEquiv_iff (K : AbstractSimplicialComplex ι) [DecidableEq ι']
    (e : ι ≃ ι') (d : ℕ) (α α' : Finset ι) :
    HaveCommonCoface (K.mapEquiv e) d (α.image e) (α'.image e) ↔ HaveCommonCoface K d α α' := by
  simp only [haveCommonCoface_iff, mem_mapEquiv_iff_exists_image e]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, hcard, h1, h2⟩
    rw [Finset.card_image_of_injective β e.injective] at hcard
    rw [Finset.image_subset_image_iff e.injective] at h1 h2
    exact ⟨β, hβ, hcard, h1, h2⟩
  · rintro ⟨β, hβ, hcard, h1, h2⟩
    exact ⟨β.image e, ⟨β, hβ, rfl⟩,
      by rw [Finset.card_image_of_injective β e.injective, hcard],
      Finset.image_subset_image h1, Finset.image_subset_image h2⟩

private lemma areFaceNeighbors_mapEquiv_iff (K : AbstractSimplicialComplex ι) [DecidableEq ι']
    (e : ι ≃ ι') (d : ℕ) (α α' : Finset ι) :
    AreFaceNeighbors (K.mapEquiv e) d (α.image e) (α'.image e) ↔ AreFaceNeighbors K d α α' := by
  simp only [areFaceNeighbors_iff, image_mem_mapEquiv_iff,
    Finset.card_image_of_injective _ e.injective,
    (Finset.image_injective e.injective).ne_iff,
    haveCommonBoundary_mapEquiv_iff, haveCommonCoface_mapEquiv_iff]

private lemma image_finset_eq_of_pred_iff [DecidableEq ι'] (e : ι ≃ ι')
    (P : Finset ι → Prop) (Q : Finset ι' → Prop)
    (hPQ : ∀ α' : Finset ι, Q (α'.image e) ↔ P α')
    (A : Finset (Finset ι)) (B : Finset (Finset ι'))
    (hA : ∀ α', α' ∈ A ↔ P α') (hB : ∀ τ, τ ∈ B ↔ Q τ) :
    B = A.image (·.image e) := by
  classical
  ext τ
  rw [hB, Finset.mem_image]
  constructor
  · intro hQ
    have hτ : (τ.image e.symm).image e = τ := by simp [Finset.image_image]
    exact ⟨τ.image e.symm, (hA _).mpr ((hPQ _).mp (hτ.symm ▸ hQ)), hτ⟩
  · rintro ⟨α', hα', rfl⟩
    exact (hPQ α').mpr ((hA α').mp hα')

/-- The face-neighbor finset commutes with `mapEquiv e`. -/
theorem faceNeighborFinset_mapEquiv (K : AbstractSimplicialComplex ι) [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (d : ℕ) (α : Finset ι) :
    faceNeighborFinset (K.mapEquiv e) d (α.image e) =
      (faceNeighborFinset K d α).image (·.image e) :=
  image_finset_eq_of_pred_iff e (AreFaceNeighbors K d α)
    (AreFaceNeighbors (K.mapEquiv e) d (α.image e))
    (fun α' ↦ areFaceNeighbors_mapEquiv_iff K e d α α')
    (faceNeighborFinset K d α) (faceNeighborFinset (K.mapEquiv e) d (α.image e))
    (fun _ ↦ mem_faceNeighborFinset_iff) (fun _ ↦ mem_faceNeighborFinset_iff)

/-- The parallel-neighbor finset commutes with `mapEquiv e`. -/
theorem parallelNeighborFinset_mapEquiv (K : AbstractSimplicialComplex ι) [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (d : ℕ) (α : Finset ι) :
    parallelNeighborFinset (K.mapEquiv e) d (α.image e) =
      (parallelNeighborFinset K d α).image (·.image e) :=
  image_finset_eq_of_pred_iff e (AreParallelNeighbors K d α)
    (AreParallelNeighbors (K.mapEquiv e) d (α.image e))
    (fun α' ↦ by simp only [areParallelNeighbors_iff, areFaceNeighbors_mapEquiv_iff,
      haveCommonBoundary_mapEquiv_iff, haveCommonCoface_mapEquiv_iff])
    (parallelNeighborFinset K d α) (parallelNeighborFinset (K.mapEquiv e) d (α.image e))
    (fun _ ↦ mem_parallelNeighborFinset_iff) (fun _ ↦ mem_parallelNeighborFinset_iff)

/-- The transverse-neighbor finset commutes with `mapEquiv e`. -/
theorem transverseNeighborFinset_mapEquiv (K : AbstractSimplicialComplex ι) [Fintype ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (d : ℕ) (α : Finset ι) :
    transverseNeighborFinset (K.mapEquiv e) d (α.image e) =
      (transverseNeighborFinset K d α).image (·.image e) :=
  image_finset_eq_of_pred_iff e (AreTransverseNeighbors K d α)
    (AreTransverseNeighbors (K.mapEquiv e) d (α.image e))
    (fun α' ↦ by simp only [areTransverseNeighbors_iff, areFaceNeighbors_mapEquiv_iff,
      haveCommonBoundary_mapEquiv_iff, haveCommonCoface_mapEquiv_iff])
    (transverseNeighborFinset K d α) (transverseNeighborFinset (K.mapEquiv e) d (α.image e))
    (fun _ ↦ mem_transverseNeighborFinset_iff) (fun _ ↦ mem_transverseNeighborFinset_iff)

/-- Isomorphism invariance of unweighted simplicial Forman–Ricci curvature under `mapEquiv e`. -/
theorem formanCurvature_mapEquiv (K : AbstractSimplicialComplex ι) [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (d : ℕ) (α : Finset ι) :
    formanCurvature (K.mapEquiv e) d (α.image e) = formanCurvature K d α := by
  have hinj : Function.Injective (Finset.image e) := Finset.image_injective e.injective
  rw [formanCurvature_def, formanCurvature_def, cofaceFinset_mapEquiv,
    simplicialBoundary_mapEquiv, parallelNeighborFinset_mapEquiv,
    Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]

/-- On the full simplex `⊤ : AbstractSimplicialComplex ι`, the `(d + 1)`-cofaces of a `d`-face
`α` are the single-vertex extensions `insert v α` for `v ∈ Finset.univ \ α`. -/
theorem cofaceFinset_top_eq_image [Fintype ι] [DecidableEq ι] {d : ℕ} {α : Finset ι}
    (hα : α ∈ facesOfDim (⊤ : AbstractSimplicialComplex ι) d) :
    cofaceFinset (⊤ : AbstractSimplicialComplex ι) d α =
      (Finset.univ \ α).image fun v ↦ insert v α := by
  have hαcard : α.card = d + 1 := (mem_facesOfDim_iff.mp hα).2
  ext β
  rw [mem_cofaceFinset_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, hβcard, hsub⟩
    have hsdiff : (β \ α).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨v, hv⟩ := hsdiff
    rw [Finset.mem_sdiff] at hv
    refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv.2⟩, ?_⟩
    exact Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv.1, hsub⟩)
      (by rw [Finset.card_insert_of_notMem hv.2, hαcard, hβcard])
  · rintro ⟨v, hv, rfl⟩
    rw [Finset.mem_sdiff] at hv
    exact ⟨Finset.insert_nonempty v α, by rw [Finset.card_insert_of_notMem hv.2, hαcard],
      Finset.subset_insert v α⟩

/-- On the full simplex `⊤ : AbstractSimplicialComplex ι`, every `d`-face `α` has
`Fintype.card ι - (d + 1)` codimension-one cofaces. -/
theorem card_cofaceFinset_top [Fintype ι] {d : ℕ} {α : Finset ι}
    (hα : α ∈ facesOfDim (⊤ : AbstractSimplicialComplex ι) d) :
    (cofaceFinset (⊤ : AbstractSimplicialComplex ι) d α).card = Fintype.card ι - (d + 1) := by
  classical
  have hinj : Set.InjOn (fun v ↦ insert v α) ↑(Finset.univ \ α) := by
    intro v₁ hv₁ v₂ hv₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_sdiff] at hv₁ hv₂
    rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self v₁ α) with rfl | hmem
    · rfl
    · exact absurd hmem hv₁.2
  rw [cofaceFinset_top_eq_image hα, Finset.card_image_of_injOn hinj,
    Finset.card_sdiff_of_subset (Finset.subset_univ α), Finset.card_univ,
    (mem_facesOfDim_iff.mp hα).2]

/-- On the full simplex `⊤ : AbstractSimplicialComplex ι`, for `1 ≤ d`, no `d`-face `α` has
any parallel neighbors. -/
theorem parallelNeighborFinset_top [Fintype ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d)
    (hα : α ∈ facesOfDim (⊤ : AbstractSimplicialComplex ι) d) :
    parallelNeighborFinset (⊤ : AbstractSimplicialComplex ι) d α = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α' hα'
  have hnot := (mem_parallelNeighborFinset_iff_union_notMem hd hα).mp hα' |>.2
  have hne : (α ∪ α').Nonempty := by
    rw [← Finset.card_pos]
    have hle : α.card ≤ (α ∪ α').card := Finset.card_le_card Finset.subset_union_left
    have hαcard : α.card = d + 1 := (mem_facesOfDim_iff.mp hα).2
    omega
  exact hnot (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hne)

/-- On the full simplex `⊤ : AbstractSimplicialComplex ι`, for `1 ≤ d`, every `d`-face `α` has
unweighted Forman–Ricci curvature `Fintype.card ι`. -/
theorem formanCurvature_top [Fintype ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d)
    (hα : α ∈ facesOfDim (⊤ : AbstractSimplicialComplex ι) d) :
    formanCurvature (⊤ : AbstractSimplicialComplex ι) d α = (Fintype.card ι : ℤ) := by
  have hle : d + 1 ≤ Fintype.card ι := by
    rw [← (mem_facesOfDim_iff.mp hα).2]
    exact Finset.card_le_univ α
  rw [formanCurvature_eq_add_dim_add_one hd hα, card_cofaceFinset_top hα,
    parallelNeighborFinset_top hd hα, Finset.card_empty]
  zify [hle]
  omega

/-- For `1 ≤ d`, if a `d`-face `α ∈ K.facesOfDim d` has no `(d + 1)`-cofaces, then it has no
transverse neighbors. -/
theorem transverseNeighborFinset_eq_empty_of_cofaceFinset_eq_empty
    {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d)
    (hα : α ∈ facesOfDim K d) (hco : cofaceFinset K d α = ∅) :
    transverseNeighborFinset K d α = ∅ := by
  classical
  simp [transverseNeighborFinset_eq_image_prod hd hα, hco]

/-- For `1 ≤ d`, if a `d`-face `α ∈ K.facesOfDim d` has no `(d + 1)`-cofaces, then all of its
face neighbors are parallel neighbors. -/
theorem parallelNeighborFinset_eq_faceNeighborFinset_of_cofaceFinset_eq_empty
    {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d)
    (hα : α ∈ facesOfDim K d) (hco : cofaceFinset K d α = ∅) :
    parallelNeighborFinset K d α = faceNeighborFinset K d α := by
  classical
  rw [← parallelNeighborFinset_union_transverseNeighborFinset K d α,
    transverseNeighborFinset_eq_empty_of_cofaceFinset_eq_empty hd hα hco, Finset.union_empty]

/-- For `1 ≤ d`, if a `d`-face `α ∈ K.facesOfDim d` has no `(d + 1)`-cofaces, then
`F_d^K(α) = (d + 1) - |N_K(α)|`. -/
theorem formanCurvature_eq_succ_sub_card_of_cofaceFinset_eq_empty
    {K : AbstractSimplicialComplex ι} [Fintype ι] {d : ℕ} {α : Finset ι} (hd : 1 ≤ d)
    (hα : α ∈ facesOfDim K d) (hco : cofaceFinset K d α = ∅) :
    formanCurvature K d α = ((d : ℤ) + 1) - ((faceNeighborFinset K d α).card : ℤ) := by
  rw [formanCurvature_eq_add_dim_add_one hd hα, hco,
    parallelNeighborFinset_eq_faceNeighborFinset_of_cofaceFinset_eq_empty hd hα hco,
    Finset.card_empty, Nat.cast_zero, zero_add]

end BasicExamples

end PaperLib.AbstractSimplicialComplex

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section FaceNeighborFinset

variable {V : Type*}

/-- The finite set of vertices in a finite simple graph `G` that are adjacent to every vertex of a
vertex set `α`. -/
noncomputable def faceNeighborFinset (G : SimpleGraph V) [Fintype V] (α : Finset V) : Finset V := by
  classical exact Finset.univ.filter fun y ↦ ∀ x ∈ α, G.Adj x y

/-- Definitional equation for `SimpleGraph.faceNeighborFinset`. -/
lemma faceNeighborFinset_def (G : SimpleGraph V) [Fintype V] (α : Finset V) :
    faceNeighborFinset G α =
      by classical exact Finset.univ.filter fun y ↦ ∀ x ∈ α, G.Adj x y := (rfl)

/-- Membership characterization for `G.faceNeighborFinset α`: `y ∈ G.faceNeighborFinset α` iff
`G.Adj x y` for every `x ∈ α`. -/
@[grind =]
theorem mem_faceNeighborFinset_iff {G : SimpleGraph V} [Fintype V] {α : Finset V} {y : V} :
    y ∈ faceNeighborFinset G α ↔ ∀ x ∈ α, G.Adj x y := by
  rw [faceNeighborFinset_def]
  simp

/-- The common-neighbor finset of the empty vertex set is `Finset.univ`. -/
@[simp]
theorem faceNeighborFinset_empty (G : SimpleGraph V) [Fintype V] :
    faceNeighborFinset G ∅ = Finset.univ := by
  ext y
  simp [mem_faceNeighborFinset_iff]

/-- The common-neighbor finset of a singleton `{x}` coincides with `G.neighborFinset x`. -/
@[simp]
theorem faceNeighborFinset_singleton (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V) :
    faceNeighborFinset G {x} = G.neighborFinset x := by
  ext y
  simp [mem_faceNeighborFinset_iff]

/-- The coercion of `G.faceNeighborFinset {u, v}` to `Set V` equals `G.commonNeighbors u v`. -/
theorem coe_faceNeighborFinset_pair (G : SimpleGraph V) [Fintype V] [DecidableEq V] (u v : V) :
    (faceNeighborFinset G {u, v} : Set V) = G.commonNeighbors u v := by
  ext y
  simp [mem_faceNeighborFinset_iff, _root_.SimpleGraph.mem_commonNeighbors]

/-- Any vertex set `α` is disjoint from its common-neighbor finset `G.faceNeighborFinset α`. -/
theorem disjoint_faceNeighborFinset (G : SimpleGraph V) [Fintype V] (α : Finset V) :
    Disjoint α (faceNeighborFinset G α) :=
  Finset.disjoint_left.mpr fun x hx hmem ↦
    G.loopless.irrefl x ((mem_faceNeighborFinset_iff.mp hmem) x hx)

/-- `G.faceNeighborFinset` is antitone with respect to finset inclusion. -/
theorem faceNeighborFinset_antitone (G : SimpleGraph V) [Fintype V] {γ α : Finset V}
    (hsub : γ ⊆ α) :
    faceNeighborFinset G α ⊆ faceNeighborFinset G γ := fun _ hy ↦
  mem_faceNeighborFinset_iff.mpr fun x hx ↦ mem_faceNeighborFinset_iff.mp hy x (hsub hx)

/-- Inserting a vertex `x` into `γ` intersects `G.faceNeighborFinset γ` with
`G.neighborFinset x`. -/
@[simp]
theorem faceNeighborFinset_insert (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (x : V) (γ : Finset V) :
    faceNeighborFinset G (insert x γ) = G.neighborFinset x ∩ faceNeighborFinset G γ := by
  ext y
  simp [mem_faceNeighborFinset_iff, Finset.mem_inter, mem_neighborFinset,
    Finset.mem_insert, forall_eq_or_imp]

/-- A finite set `α` is a `d`-face of `G.cliqueComplex` iff `α` is a `(d + 1)`-clique in `G`. -/
theorem mem_cliqueComplex_facesOfDim_iff_isNClique (G : SimpleGraph V) [Fintype V] {d : ℕ}
    {α : Finset V} :
    α ∈ AbstractSimplicialComplex.facesOfDim G.cliqueComplex d ↔ G.IsNClique (d + 1) α := by
  rw [AbstractSimplicialComplex.mem_facesOfDim_iff, mem_cliqueComplex_iff, isNClique_iff]
  refine ⟨fun ⟨⟨_, hcl⟩, hcard⟩ ↦ ⟨hcl, hcard⟩, fun ⟨hcl, hcard⟩ ↦ ⟨⟨?_, hcl⟩, hcard⟩⟩
  exact Finset.card_pos.mp (by omega)

end FaceNeighborFinset

end PaperLib.SimpleGraph

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

section Witnesses

/-- On the full `2`-simplex `⊤ : AbstractSimplicialComplex (Fin 3)`, the edge `{0, 1}` has
unweighted Forman–Ricci curvature `3`. -/
theorem formanCurvature_top_fin_three_pair :
    formanCurvature (⊤ : AbstractSimplicialComplex (Fin 3)) 1 ({0, 1} : Finset (Fin 3)) = 3 := by
  have hmem :
      ({0, 1} : Finset (Fin 3)) ∈ facesOfDim (⊤ : AbstractSimplicialComplex (Fin 3)) 1 :=
    mem_facesOfDim_iff.mpr
      ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide), by decide⟩
  rw [formanCurvature_top (by omega) hmem]
  norm_num

/-- On the hollow triangle `simplexBoundaryUniv (Fin 3)`, the edge `{0, 1}` has unweighted
Forman–Ricci curvature `0` (no `2`-cofaces and two face neighbors `{0, 2}` and `{1, 2}`). -/
theorem formanCurvature_simplexBoundaryUniv_fin_three_pair :
    formanCurvature (simplexBoundaryUniv (Fin 3)) 1 ({0, 1} : Finset (Fin 3)) = 0 := by
  have hsb : ∀ s : Finset (Fin 3), s.Nonempty → s ≠ Finset.univ →
      s ∈ simplexBoundaryUniv (Fin 3) := fun s hne hnu ↦
    mem_simplexBoundaryUniv_iff.mpr ⟨hne, Finset.ssubset_univ_iff.mpr hnu⟩
  have hmem : ({0, 1} : Finset (Fin 3)) ∈ facesOfDim (simplexBoundaryUniv (Fin 3)) 1 :=
    mem_facesOfDim_iff.mpr ⟨hsb {0, 1} (by decide) (by decide), by decide⟩
  have hcoface :
      cofaceFinset (simplexBoundaryUniv (Fin 3)) 1 ({0, 1} : Finset (Fin 3)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro β hβ
    obtain ⟨hβmem, hβcard, _⟩ := mem_cofaceFinset_iff.mp hβ
    have huniv : β = Finset.univ := Finset.eq_univ_of_card β (by simpa using hβcard)
    exact ssubset_irrefl Finset.univ (huniv ▸ (mem_simplexBoundaryUniv_iff.mp hβmem).2)
  have hface :
      faceNeighborFinset (simplexBoundaryUniv (Fin 3)) 1 ({0, 1} : Finset (Fin 3)) =
        {({0, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))} := by
    ext α'
    rw [mem_faceNeighborFinset_iff, areFaceNeighbors_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, _, _, _, hcard, _⟩
      have hall : ∀ s : Finset (Fin 3), ({0, 1} : Finset (Fin 3)) ≠ s → s.card = 2 →
          s = {0, 2} ∨ s = {1, 2} := by decide
      exact hall α' hne hcard
    · rintro (rfl | rfl)
      · exact ⟨by decide, (mem_facesOfDim_iff.mp hmem).1, by decide,
          hsb {0, 2} (by decide) (by decide), by decide,
          Or.inl ⟨le_rfl, {0}, hsb {0} (by decide) (by decide), by decide, by decide, by decide⟩⟩
      · exact ⟨by decide, (mem_facesOfDim_iff.mp hmem).1, by decide,
          hsb {1, 2} (by decide) (by decide), by decide,
          Or.inl ⟨le_rfl, {1}, hsb {1} (by decide) (by decide), by decide, by decide, by decide⟩⟩
  rw [formanCurvature_eq_succ_sub_card_of_cofaceFinset_eq_empty (by omega) hmem hcoface,
    hface, Finset.card_pair (by decide)]
  norm_num

/-- On the discrete complex `⊥ : AbstractSimplicialComplex (Fin 3)`, every vertex `{0}` has
unweighted `0`-dimensional Forman–Ricci curvature `0`. -/
theorem formanCurvature_bot_fin_three_singleton :
    formanCurvature (⊥ : AbstractSimplicialComplex (Fin 3)) 0 ({0} : Finset (Fin 3)) = 0 := by
  have hcoface :
      cofaceFinset (⊥ : AbstractSimplicialComplex (Fin 3)) 0 ({0} : Finset (Fin 3)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro β hβ
    obtain ⟨hmem, hcard, _⟩ := mem_cofaceFinset_iff.mp hβ
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hmem; simp at hcard
  have hpar :
      parallelNeighborFinset (⊥ : AbstractSimplicialComplex (Fin 3)) 0 ({0} : Finset (Fin 3)) =
        ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro α' hα'
    obtain ⟨hface, _⟩ := areParallelNeighbors_iff.mp (mem_parallelNeighborFinset_iff.mp hα')
    rcases (areFaceNeighbors_iff.mp hface).2.2.2.2.2 with ⟨hd, _⟩ | ⟨β, hβmem, hβcard, _⟩
    · omega
    · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hβmem; simp at hβcard
  rw [formanCurvature_def, hcoface, Finset.card_empty, simplicialBoundary_zero, Finset.card_empty,
    hpar, Finset.card_empty]; norm_num

end Witnesses

end PaperLib.AbstractSimplicialComplex
