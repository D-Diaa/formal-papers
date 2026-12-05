module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.OutForest

/-!
# Phylogenetic Networks: Definitions, Invariants, and Vertex Suppression

Foundational theory of rooted phylogenetic networks on finite vertex types `V` and taxon label
types `X`, building on `Digraph V` and `Digraph.IsOutForest`:

1. **Core structure and vertex classification**: `PhylogeneticNetwork V X`, `taxonVertex`,
   `nonempty_taxa`, `IsLeaf`, `IsTreeNode`, `IsReticulate`, `IsBelow`, and `vertex_cases`.
2. **Classes and invariants**: `reticulateNodes`, `hybridizationNumber`, `IsBinary`, `IsTree`,
   `IsTreeChild`, `IsLineTree`, hybridization-number formulas, tree-child unique-child properties,
   and tree out-forest / unique directed path theorems.
3. **Isomorphisms**: `PhylogeneticNetwork.Iso` (`refl`, `symm`, `trans`), `mapEquiv`, and
   preservation of `hybridizationNumber`, `IsBinary`, `IsTree`, `IsTreeChild`, and `IsLineTree`.
4. **Degree-2 vertex suppression (`suppressVertices`)**: acyclicity preservation
   `isAcyclic_suppressVertices`, reachability bridge `reflTransGen_suppressVertices_iff`,
   and exact indegree/outdegree preservation (`outDegree_suppressVertices`,
   `inDegree_suppressVertices`, `outDegree_suppressVertices_of_inDegree_le_one`,
   `inDegree_suppressVertices_of_inDegree_le_one`).
5. **Non-degenerate 3-leaf witnesses**: 3-leaf binary line trees (`treeCherry12`, `treeCherry01`),
   a 3-leaf 1-reticulation tree-child network (`tcNet3`), and a 3-leaf 2-reticulation
   non-tree-child network (`nonTCNet3`).

## Main definitions

- `PaperLib.PhylogeneticNetwork`, `PaperLib.PhylogeneticNetwork.taxonVertex`, `IsLeaf`,
  `IsTreeNode`, `IsReticulate`, `IsBelow`, `reticulateNodes`, `hybridizationNumber`, `IsBinary`,
  `IsTree`, `IsTreeChild`, `IsLineTree`, `Iso`, `mapEquiv`, `suppressVertices`.

## Main results

- `nonempty_taxa`, `vertex_cases`, `hybridizationNumber_eq_sum_inDegree_sub_card`,
  `IsBinary.hybridizationNumber_eq_card`, `hybridizationNumber_eq_zero_iff_isTree`,
  `IsTree.isTreeChild`, `IsTree.isOutForest`, `isAcyclic_suppressVertices`,
  `reflTransGen_suppressVertices_iff`, `outDegree_suppressVertices`, `inDegree_suppressVertices`,
  `nonTCNet3_not_isTreeChild`.

## References

- A. Dress, K. T. Huber, J. Koolen, V. Moulton, and A. Spillner, *Basic Phylogenetic
  Combinatorics*, Cambridge Univ. Press, 2011. DOI: `10.1017/cbo9781139019767`.
- G. Cardona, F. Rossello, and G. Valiente, *Comparison of tree-child phylogenetic networks*,
  IEEE/ACM Trans. Comput. Biol. Bioinform. **6** (2009), 552–569. DOI: `10.1109/tcbb.2007.70270`.
- M. Bordewich and C. Semple, *Determining phylogenetic networks from inter-taxa distances*,
  J. Math. Biol. **73** (2015), 283–303. DOI: `10.1007/s00285-015-0950-8`.
- L. van Iersel and V. Moulton, *Trinets encode tree-child and level-2 phylogenetic networks*,
  J. Math. Biol. (2013). DOI: `10.1007/s00285-013-0683-5`.
- P. Gambette, A. D. M. Gunawan, A. Labarre, S. Vialette, and L. Zhang, *Locating a tree in a
  phylogenetic network in quadratic time*, LNCS, Springer, 2015.
  DOI: `10.1007/978-3-319-16706-0_12`.
-/

public section

open Finset Function Relation

namespace PaperLib

/-- A rooted phylogenetic network on a finite vertex type `V` with leaves bijectively labeled by
a taxon type `X`. Every vertex is reachable from the unique root (indegree `0`, outdegree `1`),
leaves have indegree `1` and outdegree `0`, and every other vertex is either a tree node (indegree
`1`, outdegree `2`) or a reticulate node (indegree `> 1`, outdegree `1`). -/
@[ext]
structure PhylogeneticNetwork (V X : Type*) [Fintype V] [DecidableEq V] where
  /-- The underlying directed acyclic graph. -/
  digraph : Digraph V
  /-- The unique root vertex. -/
  root : V
  /-- Bijection between leaf vertices (outdegree `0`) and taxon labels `X`. -/
  leafEquiv : {v : V // digraph.outDegree v = 0} ≃ X
  /-- Directed acyclicity of `digraph`. -/
  isAcyclic : digraph.IsAcyclic
  /-- The root has indegree `0`. -/
  inDegree_root : digraph.inDegree root = 0
  /-- The root has outdegree `1`. -/
  outDegree_root : digraph.outDegree root = 1
  /-- Every vertex is reachable from the root. -/
  reachable_from_root : ∀ v : V, ReflTransGen digraph.Adj root v
  /-- Every leaf has indegree `1`. -/
  inDegree_leaf : ∀ v : V, digraph.outDegree v = 0 → digraph.inDegree v = 1
  /-- Every non-root, non-leaf vertex is a tree node or reticulate node. -/
  node_dichotomy : ∀ v : V, v ≠ root → digraph.outDegree v ≠ 0 →
    (digraph.inDegree v = 1 ∧ digraph.outDegree v = 2) ∨
      (1 < digraph.inDegree v ∧ digraph.outDegree v = 1)

namespace PhylogeneticNetwork

/-! ### Section 1: Taxon Vertices, Vertex Classification, and Reachability Order -/

section Basic
variable {V X : Type*} [Fintype V] [DecidableEq V]

/-- The injective map sending each taxon `x : X` to its unique leaf vertex in `N`. -/
@[expose] def taxonVertex (N : PhylogeneticNetwork V X) : X ↪ V where
  toFun x := (N.leafEquiv.symm x).1
  inj' _ _ h := N.leafEquiv.symm.injective (Subtype.ext h)

lemma taxonVertex_def (N : PhylogeneticNetwork V X) (x : X) :
    N.taxonVertex x = (N.leafEquiv.symm x).1 := by rfl

@[simp, grind =] theorem leafEquiv_taxonVertex (N : PhylogeneticNetwork V X) (x : X)
    (hx : N.digraph.outDegree (N.taxonVertex x) = 0) :
    N.leafEquiv ⟨N.taxonVertex x, hx⟩ = x := by
  have hsub : (⟨N.taxonVertex x, hx⟩ : {v : V // N.digraph.outDegree v = 0}) =
      N.leafEquiv.symm x := Subtype.ext rfl
  rw [hsub, Equiv.apply_symm_apply]

@[simp, grind =] theorem taxonVertex_leafEquiv (N : PhylogeneticNetwork V X)
    (v : {v : V // N.digraph.outDegree v = 0}) : N.taxonVertex (N.leafEquiv v) = v.1 := by
  rw [taxonVertex_def, Equiv.symm_apply_apply]

/-- Extensionality of phylogenetic networks via `digraph`, `root`, and `taxonVertex`. -/
theorem ext_of_taxonVertex {N₁ N₂ : PhylogeneticNetwork V X}
    (hd : N₁.digraph = N₂.digraph) (hr : N₁.root = N₂.root)
    (ht : ∀ x : X, N₁.taxonVertex x = N₂.taxonVertex x) : N₁ = N₂ := by
  cases N₁ with | mk d₁ r₁ l₁ a₁ i₁ o₁ rc₁ il₁ nd₁ =>
  cases N₂ with | mk d₂ r₂ l₂ a₂ i₂ o₂ rc₂ il₂ nd₂ =>
  dsimp only at hd hr; subst hd hr
  have hl : l₁ = l₂ := by
    ext ⟨v, hv⟩
    have htv := ht (l₁ ⟨v, hv⟩)
    simp only [taxonVertex_def, Equiv.symm_apply_apply] at htv
    have hsub : l₂.symm (l₁ ⟨v, hv⟩) = ⟨v, hv⟩ := Subtype.ext htv.symm
    exact ((congrArg l₂ hsub).symm.trans (l₂.apply_symm_apply (l₁ ⟨v, hv⟩))).symm
  subst hl; rfl

/-- Every phylogenetic network has at least one taxon (since `N.root` reaches a sink). -/
theorem nonempty_taxa (N : PhylogeneticNetwork V X) : Nonempty X := by
  obtain ⟨l, hl, -⟩ := Digraph.IsAcyclic.exists_isSink_reflTransGen N.isAcyclic N.root
  exact ⟨N.leafEquiv ⟨l, Digraph.isSink_iff_outDegree_eq_zero.mp hl⟩⟩

/-- A vertex `v` of `N` is a leaf if it has outdegree `0`. -/
def IsLeaf (N : PhylogeneticNetwork V X) (v : V) : Prop := N.digraph.outDegree v = 0

lemma isLeaf_def (N : PhylogeneticNetwork V X) (v : V) :
    N.IsLeaf v = (N.digraph.outDegree v = 0) := by rfl

@[grind =] theorem isLeaf_iff {N : PhylogeneticNetwork V X} {v : V} :
    N.IsLeaf v ↔ N.digraph.outDegree v = 0 := by rfl

/-- A vertex is a leaf if and only if it is a sink of `N.digraph`. -/
theorem isLeaf_iff_isSink {N : PhylogeneticNetwork V X} {v : V} :
    N.IsLeaf v ↔ N.digraph.IsSink v := Digraph.isSink_iff_outDegree_eq_zero.symm

@[simp] theorem isLeaf_taxonVertex (N : PhylogeneticNetwork V X) (x : X) :
    N.IsLeaf (N.taxonVertex x) := (N.leafEquiv.symm x).2

/-- Every leaf has indegree `1`. -/
theorem IsLeaf.inDegree_eq_one {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsLeaf v) :
    N.digraph.inDegree v = 1 := N.inDegree_leaf v hv

@[simp] theorem not_isLeaf_root (N : PhylogeneticNetwork V X) : ¬ N.IsLeaf N.root := by
  rw [isLeaf_iff, N.outDegree_root]; decide

/-- Every leaf is distinct from the root. -/
theorem IsLeaf.ne_root {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsLeaf v) :
    v ≠ N.root := by rintro rfl; exact N.not_isLeaf_root hv

/-- Every leaf corresponds to a unique taxon. -/
theorem IsLeaf.existsUnique_taxon {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsLeaf v) :
    ∃! x : X, N.taxonVertex x = v :=
  ⟨N.leafEquiv ⟨v, hv⟩, N.taxonVertex_leafEquiv ⟨v, hv⟩, fun _ hy ↦ by
    subst hy; exact (N.leafEquiv_taxonVertex _ hv).symm⟩

/-- A vertex `v` of `N` is a tree node if it has indegree `1` and outdegree `2`. -/
def IsTreeNode (N : PhylogeneticNetwork V X) (v : V) : Prop :=
  N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2

lemma isTreeNode_def (N : PhylogeneticNetwork V X) (v : V) :
    N.IsTreeNode v = (N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2) := by rfl

@[grind =] theorem isTreeNode_iff {N : PhylogeneticNetwork V X} {v : V} :
    N.IsTreeNode v ↔ N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2 := by rfl

/-- A tree node has indegree `1`. -/
theorem IsTreeNode.inDegree_eq_one {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsTreeNode v) :
    N.digraph.inDegree v = 1 := hv.1

/-- A tree node has outdegree `2`. -/
theorem IsTreeNode.outDegree_eq_two {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsTreeNode v) :
    N.digraph.outDegree v = 2 := hv.2

/-- A tree node is distinct from the root. -/
theorem IsTreeNode.ne_root {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsTreeNode v) :
    v ≠ N.root := by
  rintro rfl; have h01 := hv.1; rw [N.inDegree_root] at h01; exact Nat.zero_ne_one h01

/-- A tree node is not a leaf. -/
theorem IsTreeNode.not_isLeaf {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsTreeNode v) :
    ¬ N.IsLeaf v := by rw [isLeaf_iff, hv.2]; decide

/-- A vertex `v` of `N` is a reticulate node if its indegree is strictly greater than `1`. -/
def IsReticulate (N : PhylogeneticNetwork V X) (v : V) : Prop :=
  1 < N.digraph.inDegree v

lemma isReticulate_def (N : PhylogeneticNetwork V X) (v : V) :
    N.IsReticulate v = (1 < N.digraph.inDegree v) := by rfl

@[grind =] theorem isReticulate_iff {N : PhylogeneticNetwork V X} {v : V} :
    N.IsReticulate v ↔ 1 < N.digraph.inDegree v := by rfl

/-- A reticulate node has indegree strictly greater than `1`. -/
theorem IsReticulate.one_lt_inDegree {N : PhylogeneticNetwork V X} {v : V}
    (hv : N.IsReticulate v) : 1 < N.digraph.inDegree v := hv

/-- A reticulate node is distinct from the root. -/
theorem IsReticulate.ne_root {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsReticulate v) :
    v ≠ N.root := by
  rintro rfl; have h1 := hv.one_lt_inDegree; rw [N.inDegree_root] at h1; omega

/-- A reticulate node is not a leaf. -/
theorem IsReticulate.not_isLeaf {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsReticulate v) :
    ¬ N.IsLeaf v := fun hl ↦ by have h1 := hv.one_lt_inDegree; rw [hl.inDegree_eq_one] at h1; omega

/-- A reticulate node is not a tree node. -/
theorem IsReticulate.not_isTreeNode {N : PhylogeneticNetwork V X} {v : V}
    (hv : N.IsReticulate v) : ¬ N.IsTreeNode v := fun ht ↦ by
  have h1 := hv.one_lt_inDegree; rw [ht.inDegree_eq_one] at h1; omega

/-- Every leaf is not a reticulate node. -/
theorem IsLeaf.not_isReticulate {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsLeaf v) :
    ¬ N.IsReticulate v := fun hr ↦ hr.not_isLeaf hv

/-- Every tree node is not a reticulate node. -/
theorem IsTreeNode.not_isReticulate {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsTreeNode v) :
    ¬ N.IsReticulate v := fun hr ↦ hr.not_isTreeNode hv

/-- Every reticulate node has outdegree `1`. -/
theorem IsReticulate.outDegree_eq_one {N : PhylogeneticNetwork V X} {v : V}
    (hv : N.IsReticulate v) : N.digraph.outDegree v = 1 := by
  rcases N.node_dichotomy v hv.ne_root hv.not_isLeaf with ⟨hin, _⟩ | ⟨_, hout⟩
  · have h1 := hv.one_lt_inDegree; omega
  · exact hout

/-- Four-way vertex classification: every vertex of `N` is either the root, a leaf, a tree node,
or a reticulate node. -/
theorem vertex_cases (N : PhylogeneticNetwork V X) (v : V) :
    v = N.root ∨ N.IsLeaf v ∨ N.IsTreeNode v ∨ N.IsReticulate v := by
  by_cases hr : v = N.root
  · exact .inl hr
  · by_cases hl : N.IsLeaf v
    · exact .inr (.inl hl)
    · rcases N.node_dichotomy v hr hl with ht | hret
      · exact .inr (.inr (.inl ht))
      · exact .inr (.inr (.inr hret.1))

/-- A vertex has indegree `1` if and only if it is a tree node or a leaf. -/
theorem inDegree_eq_one_iff {N : PhylogeneticNetwork V X} {v : V} :
    N.digraph.inDegree v = 1 ↔ N.IsTreeNode v ∨ N.IsLeaf v := by
  constructor
  · intro hin
    rcases N.vertex_cases v with rfl | hl | ht | hret
    · rw [N.inDegree_root] at hin; exact absurd hin (by decide)
    · exact .inr hl
    · exact .inl ht
    · have h1 := hret.one_lt_inDegree; omega
  · rintro (ht | hl)
    exacts [ht.inDegree_eq_one, hl.inDegree_eq_one]

/-- Every non-root vertex has positive indegree. -/
theorem inDegree_pos_of_ne_root {N : PhylogeneticNetwork V X} {v : V} (hv : v ≠ N.root) :
    0 < N.digraph.inDegree v := by
  rcases N.vertex_cases v with rfl | hl | ht | hret
  · exact absurd rfl hv
  · rw [hl.inDegree_eq_one]; decide
  · rw [ht.inDegree_eq_one]; decide
  · have h1 := hret.one_lt_inDegree; omega

/-- A vertex `u` is below `v` in `N` if `v` reaches `u` by a directed path in `N.digraph`. -/
def IsBelow (N : PhylogeneticNetwork V X) (u v : V) : Prop :=
  ReflTransGen N.digraph.Adj v u

lemma isBelow_def (N : PhylogeneticNetwork V X) (u v : V) :
    N.IsBelow u v = ReflTransGen N.digraph.Adj v u := by rfl

@[grind =] theorem isBelow_iff {N : PhylogeneticNetwork V X} {u v : V} :
    N.IsBelow u v ↔ ReflTransGen N.digraph.Adj v u := by rfl

@[simp] theorem isBelow_refl (N : PhylogeneticNetwork V X) (v : V) : N.IsBelow v v := .refl

/-- Transitivity of `PhylogeneticNetwork.IsBelow`. -/
theorem IsBelow.trans {N : PhylogeneticNetwork V X} {u v w : V}
    (huv : N.IsBelow u v) (hvw : N.IsBelow v w) : N.IsBelow u w :=
  ReflTransGen.trans hvw huv

/-- Antisymmetry of `PhylogeneticNetwork.IsBelow` (by acyclicity). -/
theorem IsBelow.antisymm {N : PhylogeneticNetwork V X} {u v : V}
    (huv : N.IsBelow u v) (hvu : N.IsBelow v u) : u = v :=
  N.isAcyclic.eq_of_reflTransGen hvu huv

@[simp] theorem isBelow_root (N : PhylogeneticNetwork V X) (v : V) :
    N.IsBelow v N.root := N.reachable_from_root v

/-- If `u` is adjacent from `v`, then `u` is below `v`. -/
theorem isBelow_of_adj {N : PhylogeneticNetwork V X} {v u : V} (hvu : N.digraph.Adj v u) :
    N.IsBelow u v := .single hvu

/-- Only `v` itself is below a leaf `v`. -/
theorem IsLeaf.eq_of_isBelow {N : PhylogeneticNetwork V X} {v u : V}
    (hv : N.IsLeaf v) (huv : N.IsBelow u v) : u = v :=
  (isLeaf_iff_isSink.mp hv).eq_of_reflTransGen huv

end Basic

/-! ### Section 2: Reticulations, Hybridization Number, and Network Classes -/

section InvariantsAndClasses
variable {V X : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of all reticulate nodes of `N`. -/
noncomputable def reticulateNodes (N : PhylogeneticNetwork V X) : Finset V :=
  @Finset.filter V N.IsReticulate (Classical.decPred _) Finset.univ

lemma reticulateNodes_def (N : PhylogeneticNetwork V X) :
    N.reticulateNodes =
      @Finset.filter V N.IsReticulate (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_reticulateNodes_iff {N : PhylogeneticNetwork V X} {v : V} :
    v ∈ N.reticulateNodes ↔ N.IsReticulate v := by simp [reticulateNodes_def]

/-- The hybridization number of a phylogenetic network `N`, equal to
`∑ v ∈ N.reticulateNodes, (N.digraph.inDegree v - 1)`. -/
noncomputable def hybridizationNumber (N : PhylogeneticNetwork V X) : ℕ :=
  ∑ v ∈ N.reticulateNodes, (N.digraph.inDegree v - 1)

lemma hybridizationNumber_def (N : PhylogeneticNetwork V X) :
    N.hybridizationNumber = ∑ v ∈ N.reticulateNodes, (N.digraph.inDegree v - 1) := by rfl

/-- Additive identity relating `N.hybridizationNumber`, `N.reticulateNodes.card`, and the sum
of indegrees over all reticulate nodes. -/
theorem hybridizationNumber_add_card_eq_sum_inDegree (N : PhylogeneticNetwork V X) :
    N.hybridizationNumber + N.reticulateNodes.card =
      ∑ v ∈ N.reticulateNodes, N.digraph.inDegree v := by
  rw [hybridizationNumber_def, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have h1 : 1 < N.digraph.inDegree v := mem_reticulateNodes_iff.mp hv
  omega

/-- The hybridization number equals the total indegree of reticulate nodes minus the number
of reticulate nodes. -/
theorem hybridizationNumber_eq_sum_inDegree_sub_card (N : PhylogeneticNetwork V X) :
    N.hybridizationNumber =
      (∑ v ∈ N.reticulateNodes, N.digraph.inDegree v) - N.reticulateNodes.card :=
  Nat.eq_sub_of_add_eq N.hybridizationNumber_add_card_eq_sum_inDegree

/-- A phylogenetic network is binary if every reticulate node has indegree `2`. -/
def IsBinary (N : PhylogeneticNetwork V X) : Prop :=
  ∀ v : V, N.IsReticulate v → N.digraph.inDegree v = 2

lemma isBinary_def (N : PhylogeneticNetwork V X) :
    N.IsBinary = ∀ v : V, N.IsReticulate v → N.digraph.inDegree v = 2 := by rfl

@[grind =] theorem isBinary_iff {N : PhylogeneticNetwork V X} :
    N.IsBinary ↔ ∀ v : V, N.IsReticulate v → N.digraph.inDegree v = 2 := by rfl

/-- In a binary phylogenetic network, the hybridization number equals the number of reticulate
nodes. -/
theorem IsBinary.hybridizationNumber_eq_card {N : PhylogeneticNetwork V X} (hB : N.IsBinary) :
    N.hybridizationNumber = N.reticulateNodes.card := by
  rw [hybridizationNumber_def, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [hB v (mem_reticulateNodes_iff.mp hv)]

/-- A phylogenetic network is a (binary phylogenetic) tree if it has no reticulate nodes. -/
def IsTree (N : PhylogeneticNetwork V X) : Prop := ∀ v : V, ¬ N.IsReticulate v

lemma isTree_def (N : PhylogeneticNetwork V X) :
    N.IsTree = ∀ v : V, ¬ N.IsReticulate v := by rfl

@[grind =] theorem isTree_iff {N : PhylogeneticNetwork V X} :
    N.IsTree ↔ ∀ v : V, ¬ N.IsReticulate v := by rfl

/-- Every phylogenetic tree is binary. -/
theorem IsTree.isBinary {N : PhylogeneticNetwork V X} (hT : N.IsTree) : N.IsBinary :=
  fun v hv ↦ absurd hv (hT v)

@[simp] theorem IsTree.reticulateNodes_eq_empty {N : PhylogeneticNetwork V X} (hT : N.IsTree) :
    N.reticulateNodes = ∅ := by
  ext v; simp only [mem_reticulateNodes_iff, Finset.notMem_empty, iff_false]; exact hT v

/-- Every phylogenetic tree has hybridization number `0`. -/
theorem IsTree.hybridizationNumber_eq_zero {N : PhylogeneticNetwork V X} (hT : N.IsTree) :
    N.hybridizationNumber = 0 := by
  rw [hybridizationNumber_def, hT.reticulateNodes_eq_empty, Finset.sum_empty]

/-- A phylogenetic network has hybridization number `0` if and only if it is a tree. -/
theorem hybridizationNumber_eq_zero_iff_isTree {N : PhylogeneticNetwork V X} :
    N.hybridizationNumber = 0 ↔ N.IsTree := by
  refine ⟨fun h0 v hret ↦ ?_, IsTree.hybridizationNumber_eq_zero⟩
  have hmem : v ∈ N.reticulateNodes := mem_reticulateNodes_iff.mpr hret
  have hle : N.digraph.inDegree v - 1 ≤ N.hybridizationNumber :=
    Finset.single_le_sum (f := fun w ↦ N.digraph.inDegree w - 1) (fun _ _ ↦ Nat.zero_le _) hmem
  have h1 : 1 < N.digraph.inDegree v := hret
  omega

/-- Every non-root vertex of a phylogenetic tree has indegree `1`. -/
theorem IsTree.inDegree_eq_one_of_ne_root {N : PhylogeneticNetwork V X} (hT : N.IsTree)
    {v : V} (hv : v ≠ N.root) : N.digraph.inDegree v = 1 := by
  rcases N.vertex_cases v with rfl | hl | ht | hret
  exacts [absurd rfl hv, hl.inDegree_eq_one, ht.inDegree_eq_one, absurd hret (hT v)]

/-- Every non-root, non-leaf vertex of a phylogenetic tree is a tree node. -/
theorem IsTree.isTreeNode_of_ne_root_of_not_isLeaf {N : PhylogeneticNetwork V X} (hT : N.IsTree)
    {v : V} (hr : v ≠ N.root) (hl : ¬ N.IsLeaf v) : N.IsTreeNode v := by
  rcases N.vertex_cases v with rfl | hleaf | htree | hret
  exacts [absurd rfl hr, absurd hleaf hl, htree, absurd hret (hT v)]

/-- The underlying digraph of a phylogenetic tree is an out-forest (`Digraph.IsOutForest`). -/
theorem IsTree.isOutForest {N : PhylogeneticNetwork V X} (hT : N.IsTree) :
    N.digraph.IsOutForest := by
  refine Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one.mpr ⟨N.isAcyclic, fun v ↦ ?_⟩
  by_cases hv : v = N.root
  · subst hv; rw [N.inDegree_root]; exact Nat.zero_le 1
  · rw [hT.inDegree_eq_one_of_ne_root hv]

/-- In a phylogenetic tree, any two directed walks between the same endpoints are equal. -/
theorem IsTree.eq_of_arrowWalk {N : PhylogeneticNetwork V X} (hT : N.IsTree) {u v : V}
    (p q : TauCeti.ArrowWalk N.digraph.AdjHom u v) : p = q := hT.isOutForest.eq_of_arrowWalk p q

/-- In a phylogenetic tree, there is a unique directed walk from the root to any vertex `v`. -/
theorem IsTree.existsUnique_arrowWalk_from_root {N : PhylogeneticNetwork V X} (hT : N.IsTree)
    (v : V) : ∃! _ : TauCeti.ArrowWalk N.digraph.AdjHom N.root v, True := by
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (N.reachable_from_root v)
  exact ⟨p, trivial, fun q _ ↦ hT.eq_of_arrowWalk q p⟩

/-- In a phylogenetic tree, there is a unique directed walk from `u` to `v` whenever `v` is
below `u`. -/
theorem IsTree.existsUnique_arrowWalk_of_isBelow {N : PhylogeneticNetwork V X} (hT : N.IsTree)
    {u v : V} (hvu : N.IsBelow v u) :
    ∃! _ : TauCeti.ArrowWalk N.digraph.AdjHom u v, True := by
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvu
  exact ⟨p, trivial, fun q _ ↦ hT.eq_of_arrowWalk q p⟩

/-- In a phylogenetic tree, there is a unique `Digraph.IsDirectedPathFromTo` from `u` to `v`
whenever `v` is below `u`. -/
theorem IsTree.existsUnique_isDirectedPathFromTo_of_isBelow {N : PhylogeneticNetwork V X}
    (hT : N.IsTree) {u v : V} (hvu : N.IsBelow v u) :
    ∃! P : List V, N.digraph.IsDirectedPathFromTo P u v := by
  let _ : Quiver V := ⟨N.digraph.AdjHom⟩
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvu
  have hP : N.digraph.IsDirectedPathFromTo p.vertices u v :=
    ⟨⟨fun hnil ↦ by
        have hmem : v ∈ p.vertices := @Quiver.Path.end_mem_vertices V ⟨N.digraph.AdjHom⟩ u v p
        rw [hnil] at hmem; exact List.not_mem_nil hmem,
      (TauCeti.ArrowWalk.isPath_def p).mp (N.isAcyclic.isPath_arrowWalk p),
      Digraph.isChain_vertices p⟩,
      @Quiver.Path.vertices_head? V ⟨N.digraph.AdjHom⟩ u v p,
      TauCeti.ArrowWalk.vertices_getLast? p⟩
  refine ⟨p.vertices, hP, fun Q hQ ↦ ?_⟩
  let q := (N.digraph.arrowWalkEquiv u v).symm ⟨Q, hQ.1.isChain, hQ.2.1, hQ.2.2⟩
  simpa [q] using congrArg (fun r : TauCeti.ArrowWalk N.digraph.AdjHom u v ↦ r.vertices)
    (hT.eq_of_arrowWalk q p)

/-- A phylogenetic network `N` is tree-child if every non-leaf vertex has at least one child
that is either a tree node or a leaf. -/
def IsTreeChild (N : PhylogeneticNetwork V X) : Prop :=
  ∀ v : V, ¬ N.IsLeaf v → ∃ c : V, N.digraph.Adj v c ∧ (N.IsTreeNode c ∨ N.IsLeaf c)

lemma isTreeChild_def (N : PhylogeneticNetwork V X) :
    N.IsTreeChild =
      ∀ v : V, ¬ N.IsLeaf v → ∃ c : V, N.digraph.Adj v c ∧ (N.IsTreeNode c ∨ N.IsLeaf c) := by rfl

@[grind =] theorem isTreeChild_iff {N : PhylogeneticNetwork V X} :
    N.IsTreeChild ↔
      ∀ v : V, ¬ N.IsLeaf v → ∃ c : V, N.digraph.Adj v c ∧ (N.IsTreeNode c ∨ N.IsLeaf c) := by rfl

/-- Characterization of `IsTreeChild` via having a child of indegree `1`. -/
theorem isTreeChild_iff_exists_adj_inDegree_eq_one {N : PhylogeneticNetwork V X} :
    N.IsTreeChild ↔ ∀ v : V, ¬ N.IsLeaf v → ∃ c : V, N.digraph.Adj v c ∧ N.digraph.inDegree c = 1 :=
  forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ inDegree_eq_one_iff.symm

/-- Characterization of `IsTreeChild` via having a non-reticulate child. -/
theorem isTreeChild_iff_exists_adj_not_isReticulate {N : PhylogeneticNetwork V X} :
    N.IsTreeChild ↔ ∀ v : V, ¬ N.IsLeaf v → ∃ c : V, N.digraph.Adj v c ∧ ¬ N.IsReticulate c := by
  refine forall₂_congr fun v _ ↦ exists_congr fun c ↦ and_congr_right fun hvc ↦ ?_
  have hcne : c ≠ N.root := by
    rintro rfl
    have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨v, hvc⟩
    rw [N.inDegree_root] at hpos; exact Nat.lt_irrefl 0 hpos
  rcases N.vertex_cases c with rfl | hl | ht | hret
  · exact absurd rfl hcne
  · exact ⟨fun _ ↦ hl.not_isReticulate, fun _ ↦ .inr hl⟩
  · exact ⟨fun _ ↦ ht.not_isReticulate, fun _ ↦ .inl ht⟩
  · exact ⟨fun h ↦ h.elim (fun ht ↦ absurd ht hret.not_isTreeNode)
      (fun hl ↦ absurd hl hret.not_isLeaf), fun h ↦ absurd hret h⟩

private lemma existsUnique_adj_of_outDegree_one {N : PhylogeneticNetwork V X} {v : V}
    (hv : N.digraph.outDegree v = 1) : ∃! c : V, N.digraph.Adj v c := by
  have h1 : (N.digraph.outNeighborSet v).ncard = 1 := by rw [← Digraph.outDegree_def, hv]
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h1
  refine ⟨c, Digraph.mem_outNeighborSet_iff.mp (hc ▸ Set.mem_singleton c), fun c' hc' ↦ ?_⟩
  have hmem : c' ∈ N.digraph.outNeighborSet v := Digraph.mem_outNeighborSet_iff.mpr hc'
  rw [hc, Set.mem_singleton_iff] at hmem; exact hmem

/-- In any phylogenetic network, the root has a unique child. -/
theorem existsUnique_adj_root (N : PhylogeneticNetwork V X) :
    ∃! c : V, N.digraph.Adj N.root c := existsUnique_adj_of_outDegree_one N.outDegree_root

/-- In any phylogenetic network, every reticulate node has a unique child. -/
theorem IsReticulate.existsUnique_adj {N : PhylogeneticNetwork V X} {r : V}
    (hr : N.IsReticulate r) : ∃! c : V, N.digraph.Adj r c :=
  existsUnique_adj_of_outDegree_one hr.outDegree_eq_one

/-- In a tree-child network, the unique child of the root is not a reticulate node. -/
theorem IsTreeChild.uniqueChild_of_root_not_reticulate {N : PhylogeneticNetwork V X}
    (hTC : N.IsTreeChild) {c : V} (hc : N.digraph.Adj N.root c) : ¬ N.IsReticulate c := by
  obtain ⟨c₀, hc₀, hnot⟩ := isTreeChild_iff_exists_adj_not_isReticulate.mp hTC N.root
    N.not_isLeaf_root
  obtain ⟨_, _, hu⟩ := N.existsUnique_adj_root; rw [hu c hc, ← hu c₀ hc₀]; exact hnot

/-- In a tree-child network, the unique child of any reticulate node is not a reticulate node. -/
theorem IsTreeChild.uniqueChild_of_reticulate_not_reticulate {N : PhylogeneticNetwork V X}
    (hTC : N.IsTreeChild) {r c : V} (hr : N.IsReticulate r) (hc : N.digraph.Adj r c) :
    ¬ N.IsReticulate c := by
  obtain ⟨c₀, hc₀, hnot⟩ := isTreeChild_iff_exists_adj_not_isReticulate.mp hTC r hr.not_isLeaf
  obtain ⟨_, _, hu⟩ := hr.existsUnique_adj; rw [hu c hc, ← hu c₀ hc₀]; exact hnot

/-- Every phylogenetic tree is tree-child. -/
theorem IsTree.isTreeChild {N : PhylogeneticNetwork V X} (hT : N.IsTree) : N.IsTreeChild := by
  rw [isTreeChild_iff_exists_adj_not_isReticulate]
  intro v hv
  obtain ⟨c, hvc⟩ := Digraph.outDegree_pos_iff.mp (Nat.pos_of_ne_zero (mt isLeaf_iff.mpr hv))
  exact ⟨c, hvc, hT c⟩

/-- A phylogenetic network `N` is a line tree if it is a tree in which every tree node
(every non-root internal node) has at least one leaf child. -/
def IsLineTree (N : PhylogeneticNetwork V X) : Prop :=
  N.IsTree ∧ ∀ v : V, N.IsTreeNode v → ∃ c : V, N.digraph.Adj v c ∧ N.IsLeaf c

lemma isLineTree_def (N : PhylogeneticNetwork V X) :
    N.IsLineTree =
      (N.IsTree ∧ ∀ v : V, N.IsTreeNode v → ∃ c : V, N.digraph.Adj v c ∧ N.IsLeaf c) := by rfl

@[grind =] theorem isLineTree_iff {N : PhylogeneticNetwork V X} :
    N.IsLineTree ↔
      N.IsTree ∧ ∀ v : V, N.IsTreeNode v → ∃ c : V, N.digraph.Adj v c ∧ N.IsLeaf c := by rfl

/-- Every line tree is a phylogenetic tree. -/
theorem IsLineTree.isTree {N : PhylogeneticNetwork V X} (hL : N.IsLineTree) : N.IsTree := hL.1

end InvariantsAndClasses

/-! ### Section 3: Network Isomorphisms and Equivalence Transport -/

section Iso
variable {V W U X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-- An isomorphism between two phylogenetic networks on the same taxon set `X`, consisting of
a digraph isomorphism preserving the root and all taxon leaf vertices. -/
@[ext]
structure Iso (N₁ : PhylogeneticNetwork V X) (N₂ : PhylogeneticNetwork W X) where
  /-- The underlying digraph isomorphism. -/
  toIso : N₁.digraph.Iso N₂.digraph
  /-- Preservation of the root vertex. -/
  map_root : toIso N₁.root = N₂.root
  /-- Preservation of every taxon vertex. -/
  map_taxonVertex : ∀ x : X, toIso (N₁.taxonVertex x) = N₂.taxonVertex x

namespace Iso

instance {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X} :
    CoeFun (N₁.Iso N₂) (fun _ ↦ V → W) where coe φ := φ.toIso

/-- The identity isomorphism on a phylogenetic network. -/
def refl (N : PhylogeneticNetwork V X) : N.Iso N where
  toIso := RelIso.refl N.digraph.Adj
  map_root := rfl
  map_taxonVertex _ := rfl

@[simp] theorem refl_apply (N : PhylogeneticNetwork V X) (v : V) : Iso.refl N v = v := by rfl

/-- The inverse of a phylogenetic network isomorphism. -/
def symm {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X} (φ : N₁.Iso N₂) :
    N₂.Iso N₁ where
  toIso := φ.toIso.symm
  map_root := φ.toIso.symm_apply_eq.mpr φ.map_root.symm
  map_taxonVertex x := φ.toIso.symm_apply_eq.mpr (φ.map_taxonVertex x).symm

@[simp] theorem symm_apply_apply {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (v : V) : φ.symm (φ v) = v := φ.toIso.symm_apply_apply v

@[simp] theorem apply_symm_apply {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (w : W) : φ (φ.symm w) = w := φ.toIso.apply_symm_apply w

/-- Composition of two phylogenetic network isomorphisms. -/
def trans {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    {N₃ : PhylogeneticNetwork U X} (φ : N₁.Iso N₂) (ψ : N₂.Iso N₃) : N₁.Iso N₃ where
  toIso := φ.toIso.trans ψ.toIso
  map_root := by change ψ (φ N₁.root) = N₃.root; rw [φ.map_root, ψ.map_root]
  map_taxonVertex x := by
    change ψ (φ (N₁.taxonVertex x)) = N₃.taxonVertex x
    rw [φ.map_taxonVertex, ψ.map_taxonVertex]

@[simp] theorem trans_apply {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    {N₃ : PhylogeneticNetwork U X} (φ : N₁.Iso N₂) (ψ : N₂.Iso N₃) (v : V) :
    (φ.trans ψ) v = ψ (φ v) := by rfl

/-- Isomorphisms preserve and reflect digraph adjacency. -/
theorem adj_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) {u v : V} : N₂.digraph.Adj (φ u) (φ v) ↔ N₁.digraph.Adj u v :=
  φ.toIso.map_rel_iff

/-- Isomorphisms preserve vertex outdegrees. -/
theorem outDegree_eq {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (v : V) : N₂.digraph.outDegree (φ v) = N₁.digraph.outDegree v :=
  Digraph.Iso.outDegree_eq φ.toIso v

/-- Isomorphisms preserve vertex indegrees. -/
theorem inDegree_eq {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (v : V) : N₂.digraph.inDegree (φ v) = N₁.digraph.inDegree v :=
  Digraph.Iso.inDegree_eq φ.toIso v

/-- Isomorphisms preserve leaf labels. -/
theorem leafEquiv_apply {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) {v : V} (hv₁ : N₁.digraph.outDegree v = 0)
    (hv₂ : N₂.digraph.outDegree (φ v) = 0) :
    N₂.leafEquiv ⟨φ v, hv₂⟩ = N₁.leafEquiv ⟨v, hv₁⟩ := by
  let x := N₁.leafEquiv ⟨v, hv₁⟩
  have h1 : N₁.taxonVertex x = v := N₁.taxonVertex_leafEquiv ⟨v, hv₁⟩
  have h2 : N₂.taxonVertex x = φ v := by rw [← φ.map_taxonVertex x, h1]
  have hsub : (⟨φ v, hv₂⟩ : {w : W // N₂.digraph.outDegree w = 0}) = ⟨N₂.taxonVertex x,
      h2 ▸ hv₂⟩ := Subtype.ext h2.symm
  rw [hsub, N₂.leafEquiv_taxonVertex]

@[simp] theorem isLeaf_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (v : V) : N₂.IsLeaf (φ v) ↔ N₁.IsLeaf v := by
  simp [PhylogeneticNetwork.isLeaf_iff, φ.outDegree_eq v]

@[simp] theorem isTreeNode_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (v : V) : N₂.IsTreeNode (φ v) ↔ N₁.IsTreeNode v := by
  simp [PhylogeneticNetwork.isTreeNode_iff, φ.inDegree_eq v, φ.outDegree_eq v]

@[simp] theorem isReticulate_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (v : V) : N₂.IsReticulate (φ v) ↔ N₁.IsReticulate v := by
  simp [PhylogeneticNetwork.isReticulate_iff, φ.inDegree_eq v]

@[simp] theorem isBelow_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (u v : V) : N₂.IsBelow (φ u) (φ v) ↔ N₁.IsBelow u v := by
  simp only [PhylogeneticNetwork.isBelow_iff]
  constructor
  · intro h
    have hrev : ∀ {a b : W}, ReflTransGen N₂.digraph.Adj a b →
        ReflTransGen N₁.digraph.Adj (φ.symm a) (φ.symm b) := fun hab ↦ by
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail (φ.symm.adj_iff.mpr hbc)
    simpa using hrev h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (φ.adj_iff.mpr hbc)

/-- Isomorphisms preserve `hybridizationNumber`. -/
theorem hybridizationNumber_eq {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) : N₂.hybridizationNumber = N₁.hybridizationNumber := by
  rw [hybridizationNumber_def, hybridizationNumber_def]
  refine Finset.sum_bij (fun w _ ↦ φ.symm w) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_reticulateNodes_iff] at hw ⊢
    exact (φ.symm.isReticulate_iff w).mpr hw
  · intro _ _ _ _ h; exact φ.symm.toIso.injective h
  · intro v hv
    refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
    simp only [mem_reticulateNodes_iff] at hv ⊢; exact (φ.isReticulate_iff v).mpr hv
  · intro w _; have hd := φ.symm.inDegree_eq w; rw [hd]

/-- Isomorphisms preserve and reflect `IsBinary`. -/
theorem isBinary_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) : N₁.IsBinary ↔ N₂.IsBinary := by
  simp only [PhylogeneticNetwork.isBinary_iff]
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← φ.symm.inDegree_eq w]; exact h (φ.symm w) ((φ.symm.isReticulate_iff w).mpr hw)
  · rw [← φ.inDegree_eq v]; exact h (φ v) ((φ.isReticulate_iff v).mpr hv)

/-- Isomorphisms preserve and reflect `IsTree`. -/
theorem isTree_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) : N₁.IsTree ↔ N₂.IsTree := by
  simp only [PhylogeneticNetwork.isTree_iff]
  exact ⟨fun h w hw ↦ h (φ.symm w) ((φ.symm.isReticulate_iff w).mpr hw),
    fun h v hv ↦ h (φ v) ((φ.isReticulate_iff v).mpr hv)⟩

/-- Isomorphisms preserve and reflect `IsTreeChild`. -/
theorem isTreeChild_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) : N₁.IsTreeChild ↔ N₂.IsTreeChild := by
  simp only [PhylogeneticNetwork.isTreeChild_iff]
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := φ.toIso.surjective w
    obtain ⟨c, hvc, hc⟩ := h v (mt (φ.isLeaf_iff v).mpr hw)
    exact ⟨φ c, φ.adj_iff.mpr hvc,
      hc.imp (fun h' ↦ (φ.isTreeNode_iff c).mpr h') (fun h' ↦ (φ.isLeaf_iff c).mpr h')⟩
  · intro h v hv
    obtain ⟨c', hvc', hc'⟩ := h (φ v) (mt (φ.isLeaf_iff v).mp hv)
    exact ⟨φ.symm c', (φ.adj_iff).mp (by simpa using hvc'),
      hc'.imp (fun h' ↦ by simpa using (φ.symm.isTreeNode_iff c').mpr h')
        (fun h' ↦ by simpa using (φ.symm.isLeaf_iff c').mpr h')⟩

/-- Isomorphisms preserve and reflect `IsLineTree`. -/
theorem isLineTree_iff {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) : N₁.IsLineTree ↔ N₂.IsLineTree := by
  simp only [PhylogeneticNetwork.isLineTree_iff]
  refine and_congr φ.isTree_iff ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.toIso.surjective w
    obtain ⟨c, hvc, hc⟩ := h v ((φ.isTreeNode_iff v).mp hw)
    exact ⟨φ c, φ.adj_iff.mpr hvc, (φ.isLeaf_iff c).mpr hc⟩
  · obtain ⟨c', hvc', hc'⟩ := h (φ v) ((φ.isTreeNode_iff v).mpr hv)
    exact ⟨φ.symm c', (φ.adj_iff).mp (by simpa using hvc'),
      by simpa using (φ.symm.isLeaf_iff c').mpr hc'⟩

end Iso

/-- Transport a phylogenetic network `N` on `V` across a vertex bijection `e : V ≃ W`,
producing an isomorphic phylogenetic network on `W`. -/
def mapEquiv (N : PhylogeneticNetwork V X) (e : V ≃ W) : PhylogeneticNetwork W X :=
  let D : Digraph W := ⟨fun x y ↦ N.digraph.Adj (e.symm x) (e.symm y)⟩
  let φ : N.digraph.Iso D := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [D] }
  have hout : ∀ w : W, D.outDegree w = N.digraph.outDegree (e.symm w) := fun w ↦ by
    have h := φ.outDegree_eq (e.symm w); simpa [φ] using h
  have hin : ∀ w : W, D.inDegree w = N.digraph.inDegree (e.symm w) := fun w ↦ by
    have h := φ.inDegree_eq (e.symm w); simpa [φ] using h
  { digraph := D, root := e N.root
    leafEquiv :=
      { toFun := fun ⟨w, hw⟩ ↦ N.leafEquiv ⟨e.symm w, by rw [← hout w]; exact hw⟩
        invFun := fun x ↦ ⟨e (N.leafEquiv.symm x).1, by
          rw [hout, Equiv.symm_apply_apply]; exact (N.leafEquiv.symm x).2⟩
        left_inv := fun ⟨w, hw⟩ ↦ by apply Subtype.ext; simp
        right_inv := fun x ↦ by simp }
    isAcyclic := φ.isAcyclic_iff.mp N.isAcyclic
    inDegree_root := by rw [hin, Equiv.symm_apply_apply, N.inDegree_root]
    outDegree_root := by rw [hout, Equiv.symm_apply_apply, N.outDegree_root]
    reachable_from_root := fun w ↦ by
      have hlift : ∀ {a b : V}, ReflTransGen N.digraph.Adj a b →
          ReflTransGen D.Adj (e a) (e b) := fun hab ↦ by
        induction hab with | refl => exact .refl | tail _ hbc ih => exact ih.tail (by simp [D, hbc])
      simpa using hlift (N.reachable_from_root (e.symm w))
    inDegree_leaf := fun w hw ↦ by rw [hin]; apply N.inDegree_leaf; rw [← hout]; exact hw
    node_dichotomy := fun w hwr hwout ↦ by
      rw [hin, hout]
      exact N.node_dichotomy (e.symm w) (fun h ↦ hwr (e.symm_apply_eq.mp h))
        (by rw [← hout]; exact hwout) }

/-- The canonical isomorphism between `N` and `N.mapEquiv e`. -/
def isoMapEquiv (N : PhylogeneticNetwork V X) (e : V ≃ W) : N.Iso (N.mapEquiv e) where
  toIso := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [mapEquiv] }
  map_root := rfl
  map_taxonVertex _ := rfl

@[simp] theorem mapEquiv_root (N : PhylogeneticNetwork V X) (e : V ≃ W) :
    (N.mapEquiv e).root = e N.root := by rfl

@[simp] theorem mapEquiv_taxonVertex (N : PhylogeneticNetwork V X) (e : V ≃ W) (x : X) :
    (N.mapEquiv e).taxonVertex x = e (N.taxonVertex x) := by rfl

@[simp] theorem mapEquiv_digraph_adj (N : PhylogeneticNetwork V X) (e : V ≃ W) (x y : W) :
    (N.mapEquiv e).digraph.Adj x y ↔ N.digraph.Adj (e.symm x) (e.symm y) := by rfl

end Iso

/-! ### Section 4: Degree-2 Vertex Suppression (`suppressVertices`) -/

section SuppressVertices

/-- Suppressing all vertices outside `S : Set V` in a digraph `D`: vertices `u, w : S` are
adjacent in `suppressVertices D S` whenever there is a directed path in `D` from `u.1` to
`w.1` whose first step leaves `u.1` and whose intermediate vertices all lie outside `S`. -/
def suppressVertices {V : Type*} (D : Digraph V) (S : Set V) : Digraph S where
  Adj u w := ∃ m : V, D.Adj u.1 m ∧ ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m w.1

lemma suppressVertices_def {V : Type*} (D : Digraph V) (S : Set V) :
    suppressVertices D S = ⟨fun u w ↦
      ∃ m : V, D.Adj u.1 m ∧ ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m w.1⟩ := by rfl

@[grind =] theorem suppressVertices_adj {V : Type*} (D : Digraph V) (S : Set V)
    (u w : S) : (suppressVertices D S).Adj u w ↔
      ∃ m : V, D.Adj u.1 m ∧ ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m w.1 := by rfl

private lemma transGen_of_suppressVertices_adj {V : Type*} {D : Digraph V} {S : Set V}
    {u w : S} (h : (suppressVertices D S).Adj u w) : TransGen D.Adj u.1 w.1 :=
  let ⟨m, hum, hmw⟩ := h
  TransGen.head' hum (ReflTransGen.mono (fun _ _ hadj ↦ hadj.2) m w.1 hmw)

private lemma transGen_of_transGen_suppressVertices {V : Type*} {D : Digraph V} {S : Set V}
    {u w : S} (h : TransGen (suppressVertices D S).Adj u w) : TransGen D.Adj u.1 w.1 := by
  induction h with
  | single hadj => exact transGen_of_suppressVertices_adj hadj
  | tail _ hadj ih => exact ih.trans (transGen_of_suppressVertices_adj hadj)

/-- Suppressing vertices preserves directed acyclicity. -/
theorem isAcyclic_suppressVertices {V : Type*} {D : Digraph V} (h : D.IsAcyclic) (S : Set V) :
    (suppressVertices D S).IsAcyclic := fun u huu ↦
  h u.1 (transGen_of_transGen_suppressVertices huu)

private lemma split_chain_at_first_mem {V : Type*} {D : Digraph V} {S : Set V}
    {L : List V} {m w : V} (hne : L ≠ []) (hch : L.IsChain D.Adj)
    (hh : L.head? = some m) (hl : L.getLast? = some w) (hw : w ∈ S) :
    ∃ z : S, ∃ L₂ : List V, L₂ ≠ [] ∧ L₂.IsChain D.Adj ∧ L₂.head? = some z.1 ∧
      L₂.getLast? = some w ∧ L₂.length ≤ L.length ∧
      ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m z.1 := by
  induction L generalizing m with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    have ha : a = m := Option.some.inj (by simpa using hh)
    rw [ha] at hne hch hh hl
    by_cases hm : m ∈ S
    · exact ⟨⟨m, hm⟩, m :: rest, hne, hch, hh, hl, le_rfl, .refl⟩
    · cases rest with
      | nil => exact absurd ((Option.some.inj (by simpa using hl)) ▸ hw) hm
      | cons b rest' =>
        have hch' : D.Adj m b ∧ (b :: rest').IsChain D.Adj := by
          simpa [List.isChain_cons_cons] using hch
        obtain ⟨z, L₂, hne₂, hch₂, hh₂, hl₂, hlen₂, hrt⟩ :=
          ih (List.cons_ne_nil _ _) hch'.2 rfl (by simpa [List.getLast?_cons_cons] using hl)
        exact ⟨z, L₂, hne₂, hch₂, hh₂, hl₂, hlen₂.trans (Nat.le_succ _), .head ⟨hm, hch'.1⟩ hrt⟩

private lemma reflTransGen_suppressVertices_of_chain {V : Type*} {D : Digraph V} {S : Set V} :
    ∀ (n : ℕ) (L : List V) (u w : S), L.length ≤ n → L ≠ [] → L.IsChain D.Adj →
      L.head? = some u.1 → L.getLast? = some w.1 → ReflTransGen (suppressVertices D S).Adj u w := by
  intro n; induction n with
  | zero => intro L _ _ hlen hne; have := List.length_pos_iff.mpr hne; omega
  | succ n ih =>
    intro L u w hlen hne hch hh hl; cases L with
    | nil => exact absurd rfl hne
    | cons a rest =>
      have ha : a = u.1 := Option.some.inj (by simpa using hh)
      cases rest with
      | nil => exact Subtype.ext (ha.symm.trans (Option.some.inj (by simpa using hl))) ▸ .refl
      | cons m rest' =>
        have hch' : D.Adj u.1 m ∧ (m :: rest').IsChain D.Adj := by
          simpa [List.isChain_cons_cons, ha] using hch
        obtain ⟨z, L₂, hne₂, hch₂, hh₂, hl₂, hlen₂, hrt⟩ := split_chain_at_first_mem
          (List.cons_ne_nil _ _) hch'.2 rfl (by simpa [List.getLast?_cons_cons] using hl) w.2
        have hL₂len : L₂.length ≤ n := by
          have : (a :: m :: rest').length ≤ n + 1 := hlen
          simp only [List.length_cons] at this hlen₂ ⊢; omega
        exact .head ⟨m, hch'.1, hrt⟩ (ih L₂ z w hL₂len hne₂ hch₂ hh₂ hl₂)

/-- Reachability between vertices of `S` in `suppressVertices D S` coincides with reachability
in `D`. -/
theorem reflTransGen_suppressVertices_iff {V : Type*} (D : Digraph V) (S : Set V) (u w : S) :
    ReflTransGen (suppressVertices D S).Adj u w ↔ ReflTransGen D.Adj u.1 w.1 := by
  constructor
  · intro h; induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.trans (transGen_of_suppressVertices_adj hadj).to_reflTransGen
  · intro h; let _ : Quiver V := ⟨D.AdjHom⟩
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
    have hne : p.vertices ≠ [] := fun hnil ↦ by
      have hmem : w.1 ∈ p.vertices := @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ u.1 w.1 p
      rw [hnil] at hmem; exact List.not_mem_nil hmem
    exact reflTransGen_suppressVertices_of_chain p.vertices.length p.vertices u w le_rfl hne
      (Digraph.isChain_vertices p) (@Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ u.1 w.1 p)
      (TauCeti.ArrowWalk.vertices_getLast? p)

private lemma backward_suppress_iff {V : Type*} {D : Digraph V} {S : Set V} {p : V} {u : S} :
    ReflTransGen (fun y x ↦ y ∉ S ∧ D.Adj x y) p u.1 ↔
      p = u.1 ∨ (∃ m : V, D.Adj u.1 m ∧ ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m p ∧
        p ∉ S) := by
  constructor
  · intro h; induction h using ReflTransGen.head_induction_on with
    | refl => exact .inl rfl
    | @head a _ hab _ ih =>
      rcases ih with rfl | ⟨m, hum, hmb, hb⟩
      exacts [.inr ⟨a, hab.2, .refl, hab.1⟩, .inr ⟨m, hum, hmb.tail ⟨hb, hab.2⟩, hab.1⟩]
  · rintro (rfl | ⟨m, hum, hmp, hp⟩)
    · exact .refl
    · suffices ∀ {x y : V}, ReflTransGen (fun a b ↦ a ∉ S ∧ D.Adj a b) x y →
          y ∉ S → D.Adj u.1 x → ReflTransGen (fun b a ↦ b ∉ S ∧ D.Adj a b) y u.1 from
        this hmp hp hum
      intro x y hxy; induction hxy with
      | refl => intro hy hux; exact .single ⟨hy, hux⟩
      | @tail _ _ _ hzw ih => intro hw hux; exact ReflTransGen.head ⟨hw, hzw.2⟩ (ih hzw.1 hux)

private lemma eq_of_reflTransGen_step_mem {V : Type*} {R : V → V → Prop} {S : Set V}
    (hstep : ∀ ⦃x y₁ y₂⦄, x ∉ S → R x y₁ → R x y₂ → y₁ = y₂) {m : V} {w₁ w₂ : S}
    (h₁ : ReflTransGen (fun x y ↦ x ∉ S ∧ R x y) m w₁.1)
    (h₂ : ReflTransGen (fun x y ↦ x ∉ S ∧ R x y) m w₂.1) : w₁ = w₂ := by
  apply Subtype.ext; induction h₁ using ReflTransGen.head_induction_on with
  | refl =>
    rcases ReflTransGen.cases_head h₂ with heq | ⟨_, ⟨hnot, _⟩, _⟩
    exacts [heq, absurd w₁.2 hnot]
  | @head a b hab _ ih =>
    rcases ReflTransGen.cases_head h₂ with heq | ⟨b', hab', hbw'⟩
    · exact absurd w₂.2 (heq ▸ hab.1)
    · have hbb' : b = b' := hstep hab.1 hab.2 hab'.2; subst hbb'; exact ih hbw'

private lemma exists_step_mem {V : Type*} [Finite V] {R : V → V → Prop} {S : Set V}
    (hacyc : ({ Adj := R } : Digraph V).IsAcyclic) (hstep : ∀ v, v ∉ S → ∃ y, R v y) (m : V) :
    ∃ w : S, ReflTransGen (fun x y ↦ x ∉ S ∧ R x y) m w.1 := by
  have hDR : ({ Adj := fun x y ↦ x ∉ S ∧ R x y } : Digraph V).IsAcyclic :=
    hacyc.anti fun _ _ h ↦ h.2
  obtain ⟨w, hw_sink, hmw⟩ := Digraph.IsAcyclic.exists_isSink_reflTransGen hDR m
  refine ⟨⟨w, ?_⟩, hmw⟩; by_contra hw; obtain ⟨y, hy⟩ := hstep w hw; exact hw_sink y ⟨hw, hy⟩

section SuppressDegrees
variable {V : Type*} [Fintype V]

private lemma suppress_step_unique {D : Digraph V} {S : Set V}
    (hdeg : ∀ v, v ∉ S → D.inDegree v = 1 ∧ D.outDegree v = 1) :
    (∀ ⦃x y₁ y₂⦄, x ∉ S → D.Adj x y₁ → D.Adj x y₂ → y₁ = y₂) ∧
    (∀ ⦃x y₁ y₂⦄, x ∉ S → D.Adj y₁ x → D.Adj y₂ x → y₁ = y₂) := by
  refine ⟨fun x y₁ y₂ hx h₁ h₂ ↦ ?_, fun x y₁ y₂ hx h₁ h₂ ↦ ?_⟩
  · have h1 : (D.outNeighborSet x).ncard = 1 := by rw [← Digraph.outDegree_def, (hdeg x hx).2]
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h1
    have hz₁ : y₁ ∈ D.outNeighborSet x := Digraph.mem_outNeighborSet_iff.mpr h₁
    have hz₂ : y₂ ∈ D.outNeighborSet x := Digraph.mem_outNeighborSet_iff.mpr h₂
    rw [hz, Set.mem_singleton_iff] at hz₁ hz₂; exact hz₁.trans hz₂.symm
  · have h1 : (D.inNeighborSet x).ncard = 1 := by rw [← Digraph.inDegree_def, (hdeg x hx).1]
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h1
    have hz₁ : y₁ ∈ D.inNeighborSet x := Digraph.mem_inNeighborSet_iff.mpr h₁
    have hz₂ : y₂ ∈ D.inNeighborSet x := Digraph.mem_inNeighborSet_iff.mpr h₂
    rw [hz, Set.mem_singleton_iff] at hz₁ hz₂; exact hz₁.trans hz₂.symm

private lemma eq_of_before_sink {D : Digraph V} {S : Set V}
    (hdeg : ∀ v, v ∉ S → D.inDegree v = 1 ∧ D.outDegree v = 1) {a b c : V} {w : S}
    (hab : ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) a b)
    (hac : ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) a c)
    (hbw : b ∉ S ∧ D.Adj b w.1) (hcw : c ∉ S ∧ D.Adj c w.1) : b = c := by
  have hu := (suppress_step_unique hdeg).1
  induction hab using ReflTransGen.head_induction_on with
  | refl =>
    rcases ReflTransGen.cases_head hac with heq | ⟨z, haz, hzc⟩
    · exact heq
    · have hzw : z = w.1 := hu hbw.1 haz.2 hbw.2; subst hzw
      rcases ReflTransGen.cases_head hzc with heq | ⟨_, hnot, _⟩
      · exact absurd (heq ▸ w.2) hcw.1
      · exact absurd w.2 hnot.1
  | @head x y hxy _ ih =>
    rcases ReflTransGen.cases_head hac with heq | ⟨y', hxy', hy'c⟩
    · rw [heq] at hxy; have hyw : y = w.1 := hu hcw.1 hxy.2 hcw.2; subst hyw
      rcases ReflTransGen.cases_head ‹_› with heq' | ⟨_, hnot, _⟩
      · exact absurd (heq' ▸ w.2) hbw.1
      · exact absurd w.2 hnot.1
    · have hyy' : y = y' := hu hxy.1 hxy.2 hxy'.2; subst hyy'; exact ih hy'c

/-- Exact outdegree preservation under `suppressVertices` assuming acyclicity, degree-2
suppression conditions off `S`, and the no-parallel-suppression property. -/
theorem outDegree_suppressVertices {D : Digraph V} {S : Set V} [Fintype S]
    (hacyc : D.IsAcyclic) (hdeg : ∀ v, v ∉ S → D.inDegree v = 1 ∧ D.outDegree v = 1)
    (huniq : ∀ ⦃u w : S⦄ ⦃m₁ m₂ : V⦄,
      D.Adj u.1 m₁ → ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m₁ w.1 →
      D.Adj u.1 m₂ → ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m₂ w.1 → m₁ = m₂)
    (u : S) : (suppressVertices D S).outDegree u = D.outDegree u.1 := by
  have hex : ∀ m : V, ∃ w : S, ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m w.1 :=
    exists_step_mem hacyc fun v hv ↦ Digraph.outDegree_pos_iff.mp (by rw [(hdeg v hv).2]; decide)
  rw [Digraph.outDegree_def, Digraph.outDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective (fun m ↦
    ⟨(hex m.1).choose, m.1, m.2, (hex m.1).choose_spec⟩) ⟨?_, ?_⟩)).symm
  · rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hEq
    have hhw : (hex m₁).choose = (hex m₂).choose := congrArg Subtype.val hEq
    have hr₂ := (hex m₂).choose_spec; rw [← hhw] at hr₂
    exact Subtype.ext (huniq hm₁ (hex m₁).choose_spec hm₂ hr₂)
  · rintro ⟨w, m, hm, hmw⟩
    exact ⟨⟨m, hm⟩, Subtype.ext (eq_of_reflTransGen_step_mem (suppress_step_unique hdeg).1
      (hex m).choose_spec hmw)⟩

/-- Exact indegree preservation under `suppressVertices` assuming acyclicity, degree-2
suppression conditions off `S`, and the no-parallel-suppression property. -/
theorem inDegree_suppressVertices {D : Digraph V} {S : Set V} [Fintype S]
    (hacyc : D.IsAcyclic) (hdeg : ∀ v, v ∉ S → D.inDegree v = 1 ∧ D.outDegree v = 1)
    (huniq : ∀ ⦃u w : S⦄ ⦃m₁ m₂ : V⦄,
      D.Adj u.1 m₁ → ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m₁ w.1 →
      D.Adj u.1 m₂ → ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m₂ w.1 → m₁ = m₂)
    (w : S) : (suppressVertices D S).inDegree w = D.inDegree w.1 := by
  have hex : ∀ p : V, ∃ u : S, ReflTransGen (fun y x ↦ y ∉ S ∧ D.Adj x y) p u.1 :=
    exists_step_mem hacyc.reverse fun v hv ↦
      Digraph.inDegree_pos_iff.mp (by rw [(hdeg v hv).1]; decide)
  rw [Digraph.inDegree_def, Digraph.inDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have hmap : ∀ p : D.inNeighborSet w.1, (suppressVertices D S).Adj (hex p.1).choose w := by
    intro ⟨p, hp⟩
    rcases backward_suppress_iff.mp (hex p).choose_spec with heq | ⟨m, hum, hmp, hpnot⟩
    · exact ⟨w.1, heq ▸ hp, .refl⟩
    · exact ⟨m, hum, hmp.tail ⟨hpnot, hp⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective (fun p ↦ ⟨(hex p.1).choose, hmap p⟩) ⟨?_, ?_⟩)).symm
  · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq
    have hu : (hex p₁).choose = (hex p₂).choose := congrArg Subtype.val hEq
    have hs₂ : ReflTransGen (fun y x ↦ y ∉ S ∧ D.Adj x y) p₂ (hex p₁).choose.1 :=
      hu ▸ (hex p₂).choose_spec
    rcases backward_suppress_iff.mp (hex p₁).choose_spec with hp₁eq | ⟨m₁, hum₁, hmp₁, hp₁not⟩
    · rcases backward_suppress_iff.mp hs₂ with hp₂eq | ⟨m₂, hum₂, hmp₂, hp₂not⟩
      · exact Subtype.ext (hp₁eq.trans hp₂eq.symm)
      · have hm : w.1 = m₂ := huniq (hp₁eq ▸ hp₁) .refl hum₂ (hmp₂.tail ⟨hp₂not, hp₂⟩)
        rw [← hm] at hmp₂
        exact absurd (TransGen.tail' (ReflTransGen.mono (fun _ _ h ↦ h.2) _ _ hmp₂) hp₂)
          (hacyc w.1)
    · rcases backward_suppress_iff.mp hs₂ with hp₂eq | ⟨m₂, hum₂, hmp₂, hp₂not⟩
      · have hm : m₁ = w.1 := huniq hum₁ (hmp₁.tail ⟨hp₁not, hp₁⟩) (hp₂eq ▸ hp₂) .refl
        rw [hm] at hmp₁
        exact absurd (TransGen.tail' (ReflTransGen.mono (fun _ _ h ↦ h.2) _ _ hmp₁) hp₁)
          (hacyc w.1)
      · have hm : m₁ = m₂ :=
          huniq hum₁ (hmp₁.tail ⟨hp₁not, hp₁⟩) hum₂ (hmp₂.tail ⟨hp₂not, hp₂⟩)
        rw [← hm] at hmp₂
        exact Subtype.ext (eq_of_before_sink hdeg hmp₁ hmp₂ ⟨hp₁not, hp₁⟩ ⟨hp₂not, hp₂⟩)
  · rintro ⟨u, m, hum, hmw⟩
    by_cases hmw_eq : m = w.1
    · subst hmw_eq
      exact ⟨⟨u.1, hum⟩, Subtype.ext (eq_of_reflTransGen_step_mem (suppress_step_unique hdeg).2
        (hex u.1).choose_spec .refl)⟩
    · rcases ReflTransGen.cases_tail hmw with hEq | ⟨p, hmp, hpw⟩
      · exact absurd hEq.symm hmw_eq
      · exact ⟨⟨p, hpw.2⟩, Subtype.ext (eq_of_reflTransGen_step_mem (suppress_step_unique hdeg).2
          (hex p).choose_spec (backward_suppress_iff.mpr (.inr ⟨m, hum, hmp, hpw.1⟩)))⟩

private lemma unique_branch_of_inDegree_le_one {D : Digraph V} {S : Set V}
    (hin : ∀ v : V, D.inDegree v ≤ 1) {u w : S} {m₁ m₂ : V}
    (hum₁ : D.Adj u.1 m₁) (hmw₁ : ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m₁ w.1)
    (hum₂ : D.Adj u.1 m₂) (hmw₂ : ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m₂ w.1) :
    m₁ = m₂ := by
  have hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton := fun v x hx y hy ↦
    (Set.ncard_le_one_iff (Set.toFinite _)).mp (by rw [← Digraph.inDegree_def]; exact hin v) hx hy
  have hwalk : ∀ {a b : V}, ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) a b →
      ∀ {c : V}, ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) c b →
      D.Adj u.1 a → D.Adj u.1 c → a = c := by
    intro a b hab
    induction hab with
    | refl =>
      intro c hc hua huc
      rcases ReflTransGen.cases_tail hc with rfl | ⟨z, -, hzb⟩
      · rfl
      · exact absurd ((hsub a hua hzb.2) ▸ u.2) hzb.1
    | @tail x y _ hxy ih =>
      intro c hc hua huc
      rcases ReflTransGen.cases_tail hc with rfl | ⟨z, hcz, hzy⟩
      · exact absurd ((hsub y hxy.2 huc) ▸ u.2) hxy.1
      · have hxz : x = z := hsub y hxy.2 hzy.2
        subst hxz; exact ih hcz hua huc
  exact hwalk hmw₁ hmw₂ hum₁ hum₂

/-- Exact outdegree preservation under `suppressVertices` when `D` is acyclic, every vertex
outside `S` has indegree `1` and outdegree `1`, and every vertex has indegree at most `1`. -/
theorem outDegree_suppressVertices_of_inDegree_le_one {D : Digraph V} {S : Set V} [Fintype S]
    (hacyc : D.IsAcyclic) (hdeg : ∀ v, v ∉ S → D.inDegree v = 1 ∧ D.outDegree v = 1)
    (hin : ∀ v : V, D.inDegree v ≤ 1) (u : S) :
    (suppressVertices D S).outDegree u = D.outDegree u.1 :=
  outDegree_suppressVertices hacyc hdeg (fun _ _ _ _ ↦ unique_branch_of_inDegree_le_one hin) u

/-- Exact indegree preservation under `suppressVertices` when `D` is acyclic, every vertex
outside `S` has indegree `1` and outdegree `1`, and every vertex has indegree at most `1`. -/
theorem inDegree_suppressVertices_of_inDegree_le_one {D : Digraph V} {S : Set V} [Fintype S]
    (hacyc : D.IsAcyclic) (hdeg : ∀ v, v ∉ S → D.inDegree v = 1 ∧ D.outDegree v = 1)
    (hin : ∀ v : V, D.inDegree v ≤ 1) (w : S) :
    (suppressVertices D S).inDegree w = D.inDegree w.1 :=
  inDegree_suppressVertices hacyc hdeg (fun _ _ _ _ ↦ unique_branch_of_inDegree_le_one hin) w

end SuppressDegrees
end SuppressVertices

/-! ### Section 5: Concrete 3-Leaf Positive and Negative Witnesses -/

section Witnesses

/-- Boolean certificate checking acyclicity (by `<` on `Fin n`), root degrees, parent existence,
leaf bijection, and node dichotomy for a `Bool`-valued digraph on `Fin n`. -/
@[expose] def checkFinNetwork {n k : ℕ} (adj : Fin n → Fin n → Bool) (r : Fin n)
    (toTax : Fin n → Fin k) (toLeaf : Fin k → Fin n) : Bool :=
  let outDeg (v : Fin n) : ℕ := #{w : Fin n | adj v w = true}
  let inDeg (v : Fin n) : ℕ := #{u : Fin n | adj u v = true}
  decide (
    (∀ u v : Fin n, adj u v = true → u < v) ∧
    (inDeg r = 0 ∧ outDeg r = 1) ∧
    (∀ v : Fin n, v = r ∨ ∃ u : Fin n, adj u v = true) ∧
    (∀ v : Fin n, outDeg v = 0 → inDeg v = 1 ∧ toLeaf (toTax v) = v) ∧
    (∀ x : Fin k, outDeg (toLeaf x) = 0 ∧ toTax (toLeaf x) = x) ∧
    (∀ v : Fin n, v ≠ r → outDeg v ≠ 0 →
      (inDeg v = 1 ∧ outDeg v = 2) ∨ (1 < inDeg v ∧ outDeg v = 1)))

/-- Construct a `PhylogeneticNetwork (Fin n) (Fin k)` from a `Bool` adjacency matrix certified by
`checkFinNetwork`. -/
@[expose] def mkFinNetwork {n k : ℕ} (adj : Fin n → Fin n → Bool) (r : Fin n)
    (toTax : Fin n → Fin k) (toLeaf : Fin k → Fin n)
    (hcheck : checkFinNetwork adj r toTax toLeaf = true) :
    PhylogeneticNetwork (Fin n) (Fin k) :=
  let h := of_decide_eq_true hcheck
  { digraph := Digraph.mk' adj
    root := r
    leafEquiv :=
      { toFun := fun ⟨v, _⟩ ↦ toTax v
        invFun := fun x ↦ ⟨toLeaf x, by
          rw [Digraph.outDegree_eq_card_filter]; exact (h.2.2.2.2.1 x).1⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| (h.2.2.2.1 v (by
          rw [Digraph.outDegree_eq_card_filter] at hv; exact hv)).2
        right_inv := fun x ↦ (h.2.2.2.2.1 x).2 }
    isAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v huv ↦ h.1 u v huv⟩
    inDegree_root := by rw [Digraph.inDegree_eq_card_filter]; exact h.2.1.1
    outDegree_root := by rw [Digraph.outDegree_eq_card_filter]; exact h.2.1.2
    reachable_from_root := fun v ↦ by
      have hreach : ∀ m : ℕ, ∀ w : Fin n, w.1 ≤ m →
          ReflTransGen (Digraph.mk' adj).Adj r w := fun m ↦ by
        induction m with
        | zero =>
          intro w hw; rcases h.2.2.1 w with rfl | ⟨u, hu⟩
          · exact .refl
          · have hlt' : u.1 < w.1 := h.1 u w hu; omega
        | succ m ih =>
          intro w hw; rcases h.2.2.1 w with rfl | ⟨u, hu⟩
          · exact .refl
          · have hlt' : u.1 < w.1 := h.1 u w hu; exact (ih u (by omega)).tail hu
      exact hreach v.1 v le_rfl
    inDegree_leaf := fun v hv ↦ by
      rw [Digraph.outDegree_eq_card_filter] at hv; rw [Digraph.inDegree_eq_card_filter]
      exact (h.2.2.2.1 v hv).1
    node_dichotomy := fun v hr hout ↦ by
      rw [Digraph.outDegree_eq_card_filter] at hout
      rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      exact h.2.2.2.2.2 v hr hout }

/-- Adjacency predicate for `treeCherry12`. -/
@[expose] def tree12Adj (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && (v == 2 || v == 3)) || (u == 2 && (v == 4 || v == 5))

/-- A concrete 3-leaf binary line tree on `Fin 3` with cherry `{1, 2}`:
`0 → 1`, `1 → 3 (0)`, `1 → 2`, `2 → 4 (1)`, `2 → 5 (2)`. -/
@[expose] def treeCherry12 : PhylogeneticNetwork (Fin 6) (Fin 3) :=
  mkFinNetwork tree12Adj 0 (fun v ↦ if v = 3 then 0 else if v = 4 then 1 else 2)
    (fun x ↦ if x = 0 then 3 else if x = 1 then 4 else 5) (by decide)

/-- `treeCherry12` is a phylogenetic tree, tree-child network, and line tree with hybridization
number `0`. -/
theorem treeCherry12_properties :
    treeCherry12.IsTree ∧ treeCherry12.IsTreeChild ∧ treeCherry12.IsLineTree ∧
      treeCherry12.hybridizationNumber = 0 := by
  have htree : treeCherry12.IsTree := fun v hv ↦ by
    have hlt : 1 < (Digraph.mk' tree12Adj).inDegree v := hv.one_lt_inDegree
    rw [Digraph.inDegree_eq_card_filter] at hlt; fin_cases v <;> revert hlt <;> decide
  refine ⟨htree, htree.isTreeChild, ⟨htree, fun v hv ↦ ?_⟩, htree.hybridizationNumber_eq_zero⟩
  have h1 : (Digraph.mk' tree12Adj).inDegree v = 1 := hv.1
  have h2 : (Digraph.mk' tree12Adj).outDegree v = 2 := hv.2
  rw [Digraph.inDegree_eq_card_filter] at h1; rw [Digraph.outDegree_eq_card_filter] at h2
  fin_cases v
  · exact absurd h1 (by decide)
  · refine ⟨3, show (Digraph.mk' tree12Adj).Adj 1 3 from by decide, ?_⟩
    rw [isLeaf_iff]; change (Digraph.mk' tree12Adj).outDegree 3 = 0
    rw [Digraph.outDegree_eq_card_filter]; decide
  · refine ⟨4, show (Digraph.mk' tree12Adj).Adj 2 4 from by decide, ?_⟩
    rw [isLeaf_iff]; change (Digraph.mk' tree12Adj).outDegree 4 = 0
    rw [Digraph.outDegree_eq_card_filter]; decide
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)

/-- Adjacency predicate for `treeCherry01`. -/
@[expose] def tree01Adj (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && (v == 2 || v == 5)) || (u == 2 && (v == 3 || v == 4))

/-- A second 3-leaf binary line tree on `Fin 3` with cherry `{0, 1}`:
`0 → 1`, `1 → 5 (2)`, `1 → 2`, `2 → 3 (0)`, `2 → 4 (1)`. -/
@[expose] def treeCherry01 : PhylogeneticNetwork (Fin 6) (Fin 3) :=
  mkFinNetwork tree01Adj 0 (fun v ↦ if v = 3 then 0 else if v = 4 then 1 else 2)
    (fun x ↦ if x = 0 then 3 else if x = 1 then 4 else 5) (by decide)

/-- Adjacency predicate for `tcNet3`. -/
@[expose] def tcNet3Adj (u v : Fin 8) : Bool :=
  (u == 0 && v == 1) || (u == 1 && (v == 2 || v == 3)) ||
  (u == 2 && (v == 4 || v == 5)) || (u == 3 && (v == 4 || v == 6)) || (u == 4 && v == 7)

/-- A concrete 3-leaf, 1-reticulation binary tree-child network on `Fin 3` (`0 → 1`,
`1 → 2, 3`, `2 → 4, 5`, `3 → 4, 6`, `4 → 7`, with leaves `6 ↦ 0, 5 ↦ 1, 7 ↦ 2`). -/
@[expose] def tcNet3 : PhylogeneticNetwork (Fin 8) (Fin 3) :=
  mkFinNetwork tcNet3Adj 0 (fun v ↦ if v = 6 then 0 else if v = 5 then 1 else 2)
    (fun x ↦ if x = 0 then 6 else if x = 1 then 5 else 7) (by decide)

private lemma tcNet3_isReticulate_iff (v : Fin 8) : tcNet3.IsReticulate v ↔ v = 4 := by
  rw [isReticulate_iff]
  change 1 < (Digraph.mk' tcNet3Adj).inDegree v ↔ v = 4
  rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide

/-- `tcNet3` is a binary tree-child network with hybridization number `1`, and is neither a
tree nor a line tree. -/
theorem tcNet3_properties :
    tcNet3.IsBinary ∧ tcNet3.IsTreeChild ∧ ¬ tcNet3.IsTree ∧ ¬ tcNet3.IsLineTree ∧
      tcNet3.hybridizationNumber = 1 := by
  have hbin : tcNet3.IsBinary := fun v hv ↦ by
    rw [(tcNet3_isReticulate_iff v).mp hv]
    change (Digraph.mk' tcNet3Adj).inDegree 4 = 2
    rw [Digraph.inDegree_eq_card_filter]; decide
  have hTC : tcNet3.IsTreeChild := by
    rw [isTreeChild_iff_exists_adj_not_isReticulate]
    intro v hv
    rw [isLeaf_iff] at hv
    change (Digraph.mk' tcNet3Adj).outDegree v ≠ 0 at hv
    rw [Digraph.outDegree_eq_card_filter] at hv
    have hnret : ∀ {w : Fin 8}, (Digraph.mk' tcNet3Adj).inDegree w ≤ 1 →
        ¬ tcNet3.IsReticulate w := fun {w} hle hw ↦ by
      have h1 : 1 < (Digraph.mk' tcNet3Adj).inDegree w := hw; omega
    fin_cases v
    · exact ⟨1, show (Digraph.mk' tcNet3Adj).Adj 0 1 from by decide,
        hnret (by rw [Digraph.inDegree_eq_card_filter]; decide)⟩
    · exact ⟨2, show (Digraph.mk' tcNet3Adj).Adj 1 2 from by decide,
        hnret (by rw [Digraph.inDegree_eq_card_filter]; decide)⟩
    · exact ⟨5, show (Digraph.mk' tcNet3Adj).Adj 2 5 from by decide,
        hnret (by rw [Digraph.inDegree_eq_card_filter]; decide)⟩
    · exact ⟨6, show (Digraph.mk' tcNet3Adj).Adj 3 6 from by decide,
        hnret (by rw [Digraph.inDegree_eq_card_filter]; decide)⟩
    · exact ⟨7, show (Digraph.mk' tcNet3Adj).Adj 4 7 from by decide,
        hnret (by rw [Digraph.inDegree_eq_card_filter]; decide)⟩
    · exact absurd (by decide : #{x : Fin 8 | tcNet3Adj 5 x = true} = 0) hv
    · exact absurd (by decide : #{x : Fin 8 | tcNet3Adj 6 x = true} = 0) hv
    · exact absurd (by decide : #{x : Fin 8 | tcNet3Adj 7 x = true} = 0) hv
  have hnotTree : ¬ tcNet3.IsTree := fun h ↦ h 4 ((tcNet3_isReticulate_iff 4).mpr rfl)
  have hhn : tcNet3.hybridizationNumber = 1 := by
    rw [hbin.hybridizationNumber_eq_card]
    have hset : tcNet3.reticulateNodes = {4} := by
      ext v; simp only [mem_reticulateNodes_iff, Finset.mem_singleton]
      exact tcNet3_isReticulate_iff v
    rw [hset, Finset.card_singleton]
  exact ⟨hbin, hTC, hnotTree, fun hL ↦ hnotTree hL.isTree, hhn⟩

/-- Adjacency predicate for `nonTCNet3`. -/
def nonTCNet3Adj (u v : Fin 10) : Bool :=
  (u == 0 && v == 1) || (u == 1 && (v == 2 || v == 3)) || (u == 2 && (v == 4 || v == 5)) ||
  (u == 3 && (v == 4 || v == 6)) || (u == 4 && v == 7) || (u == 6 && (v == 7 || v == 8)) ||
  (u == 7 && v == 9)

/-- A concrete 3-leaf, 2-reticulation binary phylogenetic network that is NOT tree-child
(reticulate node `4` has unique child `7`, which is also a reticulate node). -/
def nonTCNet3 : PhylogeneticNetwork (Fin 10) (Fin 3) :=
  mkFinNetwork nonTCNet3Adj 0 (fun v ↦ if v = 5 then 0 else if v = 8 then 1 else 2)
    (fun x ↦ if x = 0 then 5 else if x = 1 then 8 else 9) (by decide)

/-- `nonTCNet3` is a binary phylogenetic network with hybridization number `2` that is not
tree-child. -/
theorem nonTCNet3_not_isTreeChild :
    nonTCNet3.IsBinary ∧ ¬ nonTCNet3.IsTreeChild ∧ nonTCNet3.hybridizationNumber = 2 := by
  have hret : ∀ v : Fin 10, nonTCNet3.IsReticulate v ↔ v = 4 ∨ v = 7 := fun v ↦ by
    rw [isReticulate_iff]; change 1 < (Digraph.mk' nonTCNet3Adj).inDegree v ↔ v = 4 ∨ v = 7
    rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide
  have hbin : nonTCNet3.IsBinary := fun v hv ↦ by
    rcases (hret v).mp hv with rfl | rfl <;>
    · change (Digraph.mk' nonTCNet3Adj).inDegree _ = 2
      rw [Digraph.inDegree_eq_card_filter]; decide
  have hnotTC : ¬ nonTCNet3.IsTreeChild := fun hTC ↦
    hTC.uniqueChild_of_reticulate_not_reticulate ((hret 4).mpr (.inl rfl))
      (by decide : (Digraph.mk' nonTCNet3Adj).Adj 4 7) ((hret 7).mpr (.inr rfl))
  have hhn : nonTCNet3.hybridizationNumber = 2 := by
    rw [hbin.hybridizationNumber_eq_card]
    have hset : nonTCNet3.reticulateNodes = {4, 7} := by
      ext v; simp only [mem_reticulateNodes_iff, Finset.mem_insert, Finset.mem_singleton]
      exact hret v
    rw [hset, Finset.card_pair (by decide)]
  exact ⟨hbin, hnotTC, hhn⟩

end Witnesses

end PhylogeneticNetwork

end PaperLib
