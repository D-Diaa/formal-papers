module

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.LinearAlgebra.TensorProduct.RealTensor
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hierarchical Tucker Dimension Trees, Subset Matricizations, and HT-HOSVD Truncation

Reusable infrastructure for the Hierarchical Tucker (HT) tensor format inside
`namespace HierarchicalTucker`:

1. **Dimension trees (`HierarchicalTucker.BinaryDimTree`)**:
   Inductive binary partition trees over finite mode-index subsets `S : Finset (Fin d)` with
   nonempty disjoint sibling splits, node/leaf/internal-node collections, completeness and
   singleton-leaf predicates, cardinality laws, and the canonical 4D `unsplitTree4` and
   `splitTree4` architectures.
2. **Subset (`t`-mode) matricization and mode projections (`modeMatricize`, `applyModeProj`)**:
   Canonical index splitting `splitEquiv` between `(j : Fin d) → Fin (n j)` and
   `SubIdx n t × CompIdx n t`, Frobenius-isometric matricization and unmatricization, symmetric
   idempotent mode-`t` projection calculus, disjoint-mode commutation, and Kronecker joint
   mode projectors on `s ∪ t`.
3. **Rank-`r` left-singular orthogonal projector and HT-HOSVD truncation (`leftTruncProj`,
   `htProj`, `htTrunc`)**:
   Symmetric idempotent rank-`r` left-singular projectors spanning the top `r` left singular
   vectors, Eckart–Young Frobenius tail identity, singular-value contraction under orthogonal
   projections, bottom-up HT-HOSVD projection `htTrunc`, Grasedyck's Frobenius error bound,
   leading-discarded-singular-value corollary, and exact recovery for low-rank and rank-1
   tensors.
4. **Storage degrees of freedom (`htDof`) and concrete `2 × 2 × 2 × 2` witnesses**:
   Recursive hierarchical Tucker DOF count, `O(d N r + (d - 2) r^3 + r^2)` bound for
   complete singleton-leaf trees, and concrete `2 × 2 × 2 × 2` witnesses on `unsplitTree4`
   and `splitTree4`.

## Main declarations

* `HierarchicalTucker.PartitionTree`, `HierarchicalTucker.BinaryDimTree`,
  `HierarchicalTucker.BinaryDimTree.leaf`, `HierarchicalTucker.BinaryDimTree.node`,
  `HierarchicalTucker.BinaryDimTree.nodes`, `HierarchicalTucker.BinaryDimTree.leaves`,
  `HierarchicalTucker.BinaryDimTree.internalNodes`, `HierarchicalTucker.BinaryDimTree.IsComplete`,
  `HierarchicalTucker.BinaryDimTree.IsSingletonLeaf`, `HierarchicalTucker.unsplitTree4`,
  `HierarchicalTucker.splitTree4`.
* `HierarchicalTucker.SubIdx`, `HierarchicalTucker.CompIdx`, `HierarchicalTucker.splitEquiv`,
  `HierarchicalTucker.modeMatricize`, `HierarchicalTucker.modeUnmatricize`,
  `HierarchicalTucker.frobNorm_modeMatricize`, `HierarchicalTucker.applyModeProj`,
  `HierarchicalTucker.applyModeProj_comm`.
* `HierarchicalTucker.leftTruncProj`, `HierarchicalTucker.frobNorm_sub_leftTruncProj_mul_sq`,
  `HierarchicalTucker.singularValues_mul_le_of_isSymm_idemp`, `HierarchicalTucker.htProj`,
  `HierarchicalTucker.htTrunc`, `HierarchicalTucker.norm_sub_htTrunc_sq_le`,
  `HierarchicalTucker.norm_sub_htTrunc_le`, `HierarchicalTucker.norm_sub_htTrunc_le_const_mul_sup`,
  `HierarchicalTucker.htTrunc_outerProd`.
* `HierarchicalTucker.htDof`, `HierarchicalTucker.htDof_le_of_singletonLeaf`,
  `HierarchicalTucker.rankOneWitness4`, `HierarchicalTucker.rankTwoWitness4`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Kronecker

namespace HierarchicalTucker

open PaperLib

/-! ### 1. Dimension trees -/

section BinaryDimTree

/-- An inductively constructed binary partition tree rooted at a mode subset `S : Finset (Fin d)`
whose sibling subtrees partition their parent into disjoint nonempty mode subsets. -/
inductive PartitionTree (d : ℕ) : Finset (Fin d) → Type
  /-- A leaf labeled by a nonempty mode subset `S : Finset (Fin d)`. -/
  | leaf (S : Finset (Fin d)) (hS : S.Nonempty) : PartitionTree d S
  /-- An internal node joining disjoint subtrees on `S₁` and `S₂` into `S₁ ∪ S₂`. -/
  | node {S₁ S₂ : Finset (Fin d)} (left : PartitionTree d S₁) (right : PartitionTree d S₂)
      (hd : Disjoint S₁ S₂) : PartitionTree d (S₁ ∪ S₂)

/-- Every `PartitionTree d S` has a nonempty root mode subset `S`. -/
theorem PartitionTree.modes_nonempty {d : ℕ} {S : Finset (Fin d)} (t : PartitionTree d S) :
    S.Nonempty := by
  induction t with
  | leaf _ hS => exact hS
  | node _ _ _ ihL _ => exact ihL.mono Finset.subset_union_left

namespace PartitionTree

/-- The finite set of all mode subsets appearing at nodes of a `PartitionTree`. -/
def nodes {d : ℕ} : {S : Finset (Fin d)} → PartitionTree d S → Finset (Finset (Fin d))
  | S, .leaf _ _ => {S}
  | _, .node (S₁ := S₁) (S₂ := S₂) left right _ => insert (S₁ ∪ S₂) (left.nodes ∪ right.nodes)

/-- The finite set of leaf mode subsets of a `PartitionTree`. -/
def leaves {d : ℕ} : {S : Finset (Fin d)} → PartitionTree d S → Finset (Finset (Fin d))
  | S, .leaf _ _ => {S}
  | _, .node left right _ => left.leaves ∪ right.leaves

/-- The finite set of internal node mode subsets of a `PartitionTree`. -/
def internalNodes {d : ℕ} : {S : Finset (Fin d)} → PartitionTree d S → Finset (Finset (Fin d))
  | _, .leaf _ _ => ∅
  | _, .node (S₁ := S₁) (S₂ := S₂) left right _ =>
      insert (S₁ ∪ S₂) (left.internalNodes ∪ right.internalNodes)

end PartitionTree

/-- A **Hierarchical Tucker dimension tree** over `d` modes: a nonempty root mode subset `modes`
together with a binary partition tree `tree : PartitionTree d modes`. -/
structure BinaryDimTree (d : ℕ) : Type where
  /-- Root mode subset covered by this dimension tree. -/
  modes : Finset (Fin d)
  /-- Underlying binary partition tree on `modes`. -/
  tree : PartitionTree d modes

namespace BinaryDimTree

/-- Constructs a leaf dimension tree on a nonempty subset `S : Finset (Fin d)`. -/
def leaf {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) : BinaryDimTree d :=
  ⟨S, PartitionTree.leaf S hS⟩

/-- Joins two dimension trees with disjoint mode sets into a binary node. -/
def node {d : ℕ} (left right : BinaryDimTree d) (hd : Disjoint left.modes right.modes) :
    BinaryDimTree d :=
  ⟨left.modes ∪ right.modes, PartitionTree.node left.tree right.tree hd⟩

@[simp, grind =] theorem modes_leaf {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    (leaf S hS).modes = S := rfl

@[simp, grind =] theorem modes_node {d : ℕ} (left right : BinaryDimTree d)
    (hd : Disjoint left.modes right.modes) :
    (node left right hd).modes = left.modes ∪ right.modes := rfl

/-- The root mode set of any dimension tree is nonempty. -/
theorem modes_nonempty {d : ℕ} (T : BinaryDimTree d) : T.modes.Nonempty := T.tree.modes_nonempty

/-- Auxiliary structural recursor on `PartitionTree d S` powering `BinaryDimTree.induction`. -/
def inductionAux {d : ℕ} {motive : BinaryDimTree d → Sort*}
    (hleaf : ∀ (S : Finset (Fin d)) (hS : S.Nonempty), motive (leaf S hS))
    (hnode : ∀ (left right : BinaryDimTree d) (hd : Disjoint left.modes right.modes),
      motive left → motive right → motive (node left right hd)) :
    {S : Finset (Fin d)} → (t : PartitionTree d S) → motive ⟨S, t⟩
  | S, .leaf _ hS => hleaf S hS
  | _, .node left right hd =>
    hnode ⟨_, left⟩ ⟨_, right⟩ hd (inductionAux hleaf hnode left) (inductionAux hleaf hnode right)

/-- Structural eliminator on `BinaryDimTree d` matching `leaf` and `node`. -/
@[elab_as_elim, induction_eliminator]
def induction {d : ℕ} {motive : BinaryDimTree d → Sort*} (T : BinaryDimTree d)
    (hleaf : ∀ (S : Finset (Fin d)) (hS : S.Nonempty), motive (leaf S hS))
    (hnode : ∀ (left right : BinaryDimTree d) (hd : Disjoint left.modes right.modes),
      motive left → motive right → motive (node left right hd)) : motive T :=
  inductionAux hleaf hnode T.tree

/-- The finite set of all mode subsets appearing at nodes of `T`. -/
def nodes {d : ℕ} (T : BinaryDimTree d) : Finset (Finset (Fin d)) := T.tree.nodes

/-- Definitional expansion of `BinaryDimTree.nodes`. -/
theorem nodes_def {d : ℕ} (T : BinaryDimTree d) : T.nodes = T.tree.nodes := rfl

@[simp, grind =] theorem nodes_leaf {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    (leaf S hS).nodes = {S} := rfl

@[simp, grind =] theorem nodes_node {d : ℕ} (left right : BinaryDimTree d)
    (hd : Disjoint left.modes right.modes) :
    (node left right hd).nodes = insert (left.modes ∪ right.modes) (left.nodes ∪ right.nodes) :=
  rfl

/-- The finite set of leaf mode subsets of `T`. -/
def leaves {d : ℕ} (T : BinaryDimTree d) : Finset (Finset (Fin d)) := T.tree.leaves

/-- Definitional expansion of `BinaryDimTree.leaves`. -/
theorem leaves_def {d : ℕ} (T : BinaryDimTree d) : T.leaves = T.tree.leaves := rfl

@[simp, grind =] theorem leaves_leaf {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    (leaf S hS).leaves = {S} := rfl

@[simp, grind =] theorem leaves_node {d : ℕ} (left right : BinaryDimTree d)
    (hd : Disjoint left.modes right.modes) :
    (node left right hd).leaves = left.leaves ∪ right.leaves := rfl

/-- The finite set of internal (non-leaf) node mode subsets of `T`. -/
def internalNodes {d : ℕ} (T : BinaryDimTree d) : Finset (Finset (Fin d)) := T.tree.internalNodes

/-- Definitional expansion of `BinaryDimTree.internalNodes`. -/
theorem internalNodes_def {d : ℕ} (T : BinaryDimTree d) :
    T.internalNodes = T.tree.internalNodes := rfl

@[simp, grind =] theorem internalNodes_leaf {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    (leaf S hS).internalNodes = ∅ := rfl

@[simp, grind =] theorem internalNodes_node {d : ℕ} (left right : BinaryDimTree d)
    (hd : Disjoint left.modes right.modes) :
    (node left right hd).internalNodes =
      insert (left.modes ∪ right.modes) (left.internalNodes ∪ right.internalNodes) := rfl

/-- Every dimension tree has at least its root mode set in `T.nodes`. -/
theorem modes_mem_nodes {d : ℕ} (T : BinaryDimTree d) : T.modes ∈ T.nodes := by
  induction T with | hleaf _ _ => simp | hnode _ _ _ _ _ => simp

/-- The node set of any dimension tree is nonempty. -/
theorem nodes_nonempty {d : ℕ} (T : BinaryDimTree d) : T.nodes.Nonempty :=
  ⟨T.modes, T.modes_mem_nodes⟩

/-- Every leaf belongs to `T.nodes`. -/
theorem leaves_subset_nodes {d : ℕ} (T : BinaryDimTree d) : T.leaves ⊆ T.nodes := by
  induction T with
  | hleaf _ _ => simp
  | hnode L R _ ihL ihR =>
    intro t ht; simp only [leaves_node, Finset.mem_union] at ht
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union]
    exact ht.elim (fun h ↦ Or.inr (Or.inl (ihL h))) (fun h ↦ Or.inr (Or.inr (ihR h)))

/-- The leaf set of any dimension tree is nonempty. -/
theorem leaves_nonempty {d : ℕ} (T : BinaryDimTree d) : T.leaves.Nonempty := by
  induction T with
  | hleaf S _ => exact ⟨S, by simp⟩
  | hnode L R _ ihL _ => obtain ⟨S, hS⟩ := ihL; exact ⟨S, by simp [hS]⟩

/-- Every internal node belongs to `T.nodes`. -/
theorem internalNodes_subset_nodes {d : ℕ} (T : BinaryDimTree d) :
    T.internalNodes ⊆ T.nodes := by
  induction T with
  | hleaf _ _ => simp
  | hnode L R _ ihL ihR =>
    intro t ht; simp only [internalNodes_node, Finset.mem_insert, Finset.mem_union] at ht
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union]
    rcases ht with rfl | hL | hR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ihL hL))
    · exact Or.inr (Or.inr (ihR hR))

/-- Every node of `T` is a subset of `T.modes`. -/
theorem mem_nodes_subset_modes {d : ℕ} (T : BinaryDimTree d) {t : Finset (Fin d)}
    (ht : t ∈ T.nodes) : t ⊆ T.modes := by
  induction T with
  | hleaf _ _ => simp only [nodes_leaf, Finset.mem_singleton] at ht; subst ht; rfl
  | hnode L R _ ihL ihR =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union] at ht; simp only [modes_node]
    rcases ht with rfl | hL | hR
    · rfl
    · exact (ihL hL).trans Finset.subset_union_left
    · exact (ihR hR).trans Finset.subset_union_right

/-- Every node of `T` is nonempty. -/
theorem nonempty_of_mem_nodes {d : ℕ} (T : BinaryDimTree d) {t : Finset (Fin d)}
    (ht : t ∈ T.nodes) : t.Nonempty := by
  induction T with
  | hleaf S hS => simp only [nodes_leaf, Finset.mem_singleton] at ht; exact ht ▸ hS
  | hnode L R _ ihL ihR =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | hL | hR
    · exact L.modes_nonempty.mono Finset.subset_union_left
    · exact ihL hL
    · exact ihR hR

/-- Sibling subtrees of an internal node have disjoint node collections. -/
theorem disjoint_nodes_of_node {d : ℕ} {L R : BinaryDimTree d} (hd : Disjoint L.modes R.modes) :
    Disjoint L.nodes R.nodes := by
  rw [Finset.disjoint_left]; intro t htL htR
  have hsub : t ⊆ L.modes ∩ R.modes :=
    Finset.subset_inter (L.mem_nodes_subset_modes htL) (R.mem_nodes_subset_modes htR)
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.subset_empty] at hsub
  exact (L.nonempty_of_mem_nodes htL).ne_empty hsub

private theorem union_modes_notMem_left_nodes {d : ℕ} {L R : BinaryDimTree d}
    (hd : Disjoint L.modes R.modes) : L.modes ∪ R.modes ∉ L.nodes := by
  intro hmem
  have hinter : R.modes ⊆ L.modes ∩ R.modes :=
    Finset.subset_inter (Finset.subset_union_right.trans (L.mem_nodes_subset_modes hmem))
      (Finset.Subset.refl _)
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.subset_empty] at hinter
  exact R.modes_nonempty.ne_empty hinter

private theorem union_modes_notMem_right_nodes {d : ℕ} {L R : BinaryDimTree d}
    (hd : Disjoint L.modes R.modes) : L.modes ∪ R.modes ∉ R.nodes := by
  intro hmem
  have hinter : L.modes ⊆ L.modes ∩ R.modes :=
    Finset.subset_inter (Finset.Subset.refl _)
      (Finset.subset_union_left.trans (R.mem_nodes_subset_modes hmem))
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.subset_empty] at hinter
  exact L.modes_nonempty.ne_empty hinter

private theorem union_modes_notMem_internalNodes {d : ℕ} {L R : BinaryDimTree d}
    (hd : Disjoint L.modes R.modes) :
    L.modes ∪ R.modes ∉ L.internalNodes ∪ R.internalNodes := fun h ↦ by
  simp only [Finset.mem_union] at h
  exact h.elim (fun hL ↦ union_modes_notMem_left_nodes hd (L.internalNodes_subset_nodes hL))
    (fun hR ↦ union_modes_notMem_right_nodes hd (R.internalNodes_subset_nodes hR))

/-- A sum over `(node L R hd).nodes` splits additively into the root term, `L.nodes`, and
`R.nodes`. -/
theorem sum_nodes_node {d : ℕ} {M : Type*} [AddCommMonoid M] (L R : BinaryDimTree d)
    (hd : Disjoint L.modes R.modes) (f : Finset (Fin d) → M) :
    ∑ t ∈ (node L R hd).nodes, f t =
      f (L.modes ∪ R.modes) + ∑ t ∈ L.nodes, f t + ∑ t ∈ R.nodes, f t := by
  have hnotmem : L.modes ∪ R.modes ∉ L.nodes ∪ R.nodes := by
    simp [union_modes_notMem_left_nodes hd, union_modes_notMem_right_nodes hd]
  rw [nodes_node, Finset.sum_insert hnotmem, Finset.sum_union (disjoint_nodes_of_node hd),
    add_assoc]

/-- Distinct leaves of a dimension tree are pairwise disjoint. -/
theorem disjoint_of_mem_leaves {d : ℕ} (T : BinaryDimTree d) :
    (T.leaves : Set (Finset (Fin d))).Pairwise Disjoint := by
  induction T with
  | hleaf _ _ => simp
  | hnode L R hd ihL ihR =>
    intro s hs t ht hne
    simp only [leaves_node, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hs ht
    have hLsub {u} (hu : u ∈ L.leaves) : u ⊆ L.modes :=
      L.mem_nodes_subset_modes (L.leaves_subset_nodes hu)
    have hRsub {u} (hu : u ∈ R.leaves) : u ⊆ R.modes :=
      R.mem_nodes_subset_modes (R.leaves_subset_nodes hu)
    rcases hs with hsL | hsR <;> rcases ht with htL | htR
    · exact ihL hsL htL hne
    · exact hd.mono (hLsub hsL) (hRsub htR)
    · exact hd.symm.mono (hRsub hsR) (hLsub htL)
    · exact ihR hsR htR hne

/-- The union of all leaves of `T` equals `T.modes`. -/
theorem biUnion_leaves_eq_modes {d : ℕ} (T : BinaryDimTree d) :
    T.leaves.biUnion id = T.modes := by
  induction T with
  | hleaf _ _ => simp
  | hnode L R _ ihL ihR => rw [leaves_node, Finset.union_biUnion, ihL, ihR, modes_node]

/-- For every dimension tree, `T.internalNodes.card + 1 = T.leaves.card`. -/
theorem card_internalNodes_add_one {d : ℕ} (T : BinaryDimTree d) :
    T.internalNodes.card + 1 = T.leaves.card := by
  induction T with
  | hleaf _ _ => simp
  | hnode L R hd ihL ihR =>
    have hdisj_int : Disjoint L.internalNodes R.internalNodes :=
      (disjoint_nodes_of_node hd).mono L.internalNodes_subset_nodes R.internalNodes_subset_nodes
    have hdisj_leaf : Disjoint L.leaves R.leaves :=
      (disjoint_nodes_of_node hd).mono L.leaves_subset_nodes R.leaves_subset_nodes
    rw [internalNodes_node, leaves_node,
      Finset.card_insert_of_notMem (union_modes_notMem_internalNodes hd),
      Finset.card_union_of_disjoint hdisj_int, Finset.card_union_of_disjoint hdisj_leaf]
    omega

/-- The leaf count of any dimension tree is at most `T.modes.card`. -/
theorem card_leaves_le_card_modes {d : ℕ} (T : BinaryDimTree d) :
    T.leaves.card ≤ T.modes.card := by
  have hcard : (T.leaves.biUnion id).card = ∑ S ∈ T.leaves, S.card :=
    Finset.card_biUnion T.disjoint_of_mem_leaves
  rw [T.biUnion_leaves_eq_modes] at hcard; rw [hcard]
  calc T.leaves.card = ∑ _S ∈ T.leaves, 1 := by simp
    _ ≤ ∑ S ∈ T.leaves, S.card := Finset.sum_le_sum fun S hS ↦
        (T.nonempty_of_mem_nodes (T.leaves_subset_nodes hS)).card_pos

/-- Predicate asserting that `T` covers all `d` modes (`T.modes = Finset.univ`). -/
def IsComplete {d : ℕ} (T : BinaryDimTree d) : Prop := T.modes = Finset.univ

/-- Definitional unfolding of `BinaryDimTree.IsComplete`. -/
theorem isComplete_def {d : ℕ} (T : BinaryDimTree d) :
    T.IsComplete ↔ T.modes = Finset.univ := Iff.rfl

@[simp, grind =] theorem isComplete_iff {d : ℕ} {T : BinaryDimTree d} :
    T.IsComplete ↔ T.modes = Finset.univ := Iff.rfl

/-- Predicate asserting that every leaf of `T` is a singleton mode set. -/
def IsSingletonLeaf {d : ℕ} (T : BinaryDimTree d) : Prop := ∀ S ∈ T.leaves, S.card = 1

/-- Definitional unfolding of `BinaryDimTree.IsSingletonLeaf`. -/
theorem isSingletonLeaf_def {d : ℕ} (T : BinaryDimTree d) :
    T.IsSingletonLeaf ↔ ∀ S ∈ T.leaves, S.card = 1 := Iff.rfl

/-- Characterization of `BinaryDimTree.IsSingletonLeaf`. -/
theorem isSingletonLeaf_iff {d : ℕ} {T : BinaryDimTree d} :
    T.IsSingletonLeaf ↔ ∀ S ∈ T.leaves, S.card = 1 := Iff.rfl

/-- A complete singleton-leaf dimension tree over `d` modes has exactly `d` leaves. -/
theorem IsComplete.card_leaves_eq {d : ℕ} {T : BinaryDimTree d}
    (hc : T.IsComplete) (hs : T.IsSingletonLeaf) : T.leaves.card = d := by
  have hcard : (T.leaves.biUnion id).card = ∑ S ∈ T.leaves, S.card :=
    Finset.card_biUnion T.disjoint_of_mem_leaves
  rw [T.biUnion_leaves_eq_modes, isComplete_iff.mp hc, Finset.card_fin] at hcard
  have hones : ∑ S ∈ T.leaves, S.card = T.leaves.card := by
    calc ∑ S ∈ T.leaves, S.card = ∑ _S ∈ T.leaves, 1 := Finset.sum_congr rfl fun S hS ↦ hs S hS
      _ = T.leaves.card := by simp
  exact hones.symm.trans hcard.symm

end BinaryDimTree

/-- The canonical 4D **unsplit** dimension tree: root `{0, 1, 2, 3}`, left leaf `{0, 1}`, and
right internal node `{2, 3}` with singleton leaves `{2}`, `{3}`. -/
def unsplitTree4 : BinaryDimTree 4 :=
  BinaryDimTree.node (BinaryDimTree.leaf {0, 1} (by decide))
    (BinaryDimTree.node (BinaryDimTree.leaf {2} (Finset.singleton_nonempty 2))
      (BinaryDimTree.leaf {3} (Finset.singleton_nonempty 3)) (by decide)) (by decide)

/-- The canonical 4D **split** dimension tree: root `{0, 1, 2, 3}`, left node `{0, 1}` with
leaves `{0}`, `{1}`, and right node `{2, 3}` with leaves `{2}`, `{3}`. -/
def splitTree4 : BinaryDimTree 4 :=
  BinaryDimTree.node
    (BinaryDimTree.node (BinaryDimTree.leaf {0} (Finset.singleton_nonempty 0))
      (BinaryDimTree.leaf {1} (Finset.singleton_nonempty 1)) (by decide))
    (BinaryDimTree.node (BinaryDimTree.leaf {2} (Finset.singleton_nonempty 2))
      (BinaryDimTree.leaf {3} (Finset.singleton_nonempty 3)) (by decide)) (by decide)

/-- `unsplitTree4` is complete (`unsplitTree4.modes = Finset.univ`). -/
theorem isComplete_unsplitTree4 : unsplitTree4.IsComplete := by
  rw [BinaryDimTree.isComplete_iff]; decide

/-- `splitTree4` is complete (`splitTree4.modes = Finset.univ`). -/
theorem isComplete_splitTree4 : splitTree4.IsComplete := by
  rw [BinaryDimTree.isComplete_iff]; decide

/-- Every leaf of `splitTree4` is a singleton. -/
theorem isSingletonLeaf_splitTree4 : splitTree4.IsSingletonLeaf := by
  rw [BinaryDimTree.isSingletonLeaf_iff]; intro S hS
  simp only [splitTree4, BinaryDimTree.leaves_node, BinaryDimTree.leaves_leaf, Finset.mem_union,
    Finset.mem_singleton] at hS
  rcases hS with (rfl | rfl) | (rfl | rfl) <;> rfl

/-- `unsplitTree4` does not have singleton leaves because `{0, 1}` is a leaf of cardinality `2`. -/
theorem not_isSingletonLeaf_unsplitTree4 : ¬ unsplitTree4.IsSingletonLeaf := by
  rw [BinaryDimTree.isSingletonLeaf_iff]; intro h
  have h01 := h {0, 1} (by simp [unsplitTree4]); simp at h01

/-- Negative completeness witness on `BinaryDimTree 4`: the single-mode leaf `{0}` is incomplete. -/
theorem not_isComplete_leaf_zero_fin4 :
    ¬ (BinaryDimTree.leaf ({0} : Finset (Fin 4)) (Finset.singleton_nonempty 0)).IsComplete := by
  rw [BinaryDimTree.isComplete_iff]; decide

end BinaryDimTree

/-! ### 2. Subset (`t`-mode) matricization and mode projections -/

section Matricization

variable {d : ℕ} {n : Fin d → ℕ}

/-- Multi-index type on the mode subset `t : Finset (Fin d)`. -/
abbrev SubIdx (n : Fin d → ℕ) (t : Finset (Fin d)) := (j : t) → Fin (n j.1)

/-- Complementary multi-index type on modes outside `t : Finset (Fin d)`. -/
abbrev CompIdx (n : Fin d → ℕ) (t : Finset (Fin d)) := (j : {j : Fin d // j ∉ t}) → Fin (n j.1)

/-- Canonical bijection splitting a full multi-index `(j : Fin d) → Fin (n j)` into its `t`-mode
part `SubIdx n t` and complementary part `CompIdx n t`. -/
def splitEquiv (n : Fin d → ℕ) (t : Finset (Fin d)) :
    ((j : Fin d) → Fin (n j)) ≃ SubIdx n t × CompIdx n t where
  toFun I := (fun j ↦ I j.1, fun j ↦ I j.1)
  invFun p j := if h : j ∈ t then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
  left_inv I := funext fun j ↦ by by_cases h : j ∈ t <;> simp [h]
  right_inv p := Prod.ext (funext fun j ↦ by simp [j.2]) (funext fun j ↦ by simp [j.2])

@[simp, grind =] theorem splitEquiv_apply_fst (n : Fin d → ℕ) (t : Finset (Fin d))
    (I : (j : Fin d) → Fin (n j)) (j : t) : (splitEquiv n t I).1 j = I j.1 := rfl

@[simp, grind =] theorem splitEquiv_apply_snd (n : Fin d → ℕ) (t : Finset (Fin d))
    (I : (j : Fin d) → Fin (n j)) (j : {j : Fin d // j ∉ t}) :
    (splitEquiv n t I).2 j = I j.1 := rfl

theorem splitEquiv_symm_apply (n : Fin d → ℕ) (t : Finset (Fin d))
    (p : SubIdx n t × CompIdx n t) (j : Fin d) :
    (splitEquiv n t).symm p j = if h : j ∈ t then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩ := rfl

/-- The `t`-mode matricization `A^{(t)}` of `A : RealTensor d n`, grouping modes in `t` as rows
and modes outside `t` as columns. -/
def modeMatricize (t : Finset (Fin d)) (A : RealTensor d n) : Matrix (SubIdx n t) (CompIdx n t) ℝ :=
  Matrix.of fun i k ↦ A ((splitEquiv n t).symm (i, k))

/-- Definitional expansion of `modeMatricize`. -/
theorem modeMatricize_def (t : Finset (Fin d)) (A : RealTensor d n) :
    modeMatricize t A = Matrix.of fun i k ↦ A ((splitEquiv n t).symm (i, k)) := rfl

@[simp, grind =] theorem modeMatricize_apply (t : Finset (Fin d)) (A : RealTensor d n)
    (i : SubIdx n t) (k : CompIdx n t) :
    modeMatricize t A i k = A ((splitEquiv n t).symm (i, k)) := rfl

/-- Reassembles a `t`-mode matricized array `M : Matrix (SubIdx n t) (CompIdx n t) ℝ` into a
tensor in `RealTensor d n`. -/
def modeUnmatricize (t : Finset (Fin d)) (M : Matrix (SubIdx n t) (CompIdx n t) ℝ) :
    RealTensor d n :=
  WithLp.toLp 2 (fun I ↦ M (splitEquiv n t I).1 (splitEquiv n t I).2)

/-- Definitional expansion of `modeUnmatricize`. -/
theorem modeUnmatricize_def (t : Finset (Fin d)) (M : Matrix (SubIdx n t) (CompIdx n t) ℝ) :
    modeUnmatricize t M = WithLp.toLp 2 (fun I ↦ M (splitEquiv n t I).1 (splitEquiv n t I).2) := rfl

@[simp, grind =] theorem modeUnmatricize_apply (t : Finset (Fin d))
    (M : Matrix (SubIdx n t) (CompIdx n t) ℝ) (I : (j : Fin d) → Fin (n j)) :
    modeUnmatricize t M I = M (splitEquiv n t I).1 (splitEquiv n t I).2 := rfl

@[simp] theorem modeMatricize_modeUnmatricize (t : Finset (Fin d))
    (M : Matrix (SubIdx n t) (CompIdx n t) ℝ) : modeMatricize t (modeUnmatricize t M) = M := by
  ext i k; simp [modeMatricize_apply, modeUnmatricize_apply]

@[simp] theorem modeUnmatricize_modeMatricize (t : Finset (Fin d)) (A : RealTensor d n) :
    modeUnmatricize t (modeMatricize t A) = A := by
  ext I; simp [modeUnmatricize_apply, modeMatricize_apply]

@[simp] theorem modeMatricize_zero (t : Finset (Fin d)) :
    modeMatricize t (0 : RealTensor d n) = 0 := rfl

theorem modeMatricize_add (t : Finset (Fin d)) (A B : RealTensor d n) :
    modeMatricize t (A + B) = modeMatricize t A + modeMatricize t B := rfl

theorem modeMatricize_sub (t : Finset (Fin d)) (A B : RealTensor d n) :
    modeMatricize t (A - B) = modeMatricize t A - modeMatricize t B := rfl

theorem modeMatricize_smul (t : Finset (Fin d)) (c : ℝ) (A : RealTensor d n) :
    modeMatricize t (c • A) = c • modeMatricize t A := rfl

@[simp] theorem modeUnmatricize_zero (t : Finset (Fin d)) :
    modeUnmatricize t (0 : Matrix (SubIdx n t) (CompIdx n t) ℝ) = 0 := rfl

theorem modeUnmatricize_add (t : Finset (Fin d)) (M N : Matrix (SubIdx n t) (CompIdx n t) ℝ) :
    modeUnmatricize t (M + N) = modeUnmatricize t M + modeUnmatricize t N := rfl

theorem modeUnmatricize_sub (t : Finset (Fin d)) (M N : Matrix (SubIdx n t) (CompIdx n t) ℝ) :
    modeUnmatricize t (M - N) = modeUnmatricize t M - modeUnmatricize t N := rfl

theorem modeUnmatricize_smul (t : Finset (Fin d)) (c : ℝ)
    (M : Matrix (SubIdx n t) (CompIdx n t) ℝ) :
    modeUnmatricize t (c • M) = c • modeUnmatricize t M := rfl

/-- Squared Frobenius isometry of `modeMatricize`: `frobNorm (modeMatricize t A) ^ 2 = ‖A‖ ^ 2`. -/
theorem frobNorm_sq_modeMatricize (t : Finset (Fin d)) (A : RealTensor d n) :
    Matrix.frobNorm (modeMatricize t A) ^ 2 = ‖A‖ ^ 2 := by
  rw [Matrix.frobNorm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq, ← Fintype.sum_prod_type']
  simpa [modeMatricize_apply, Real.norm_eq_abs, sq_abs] using
    (splitEquiv n t).symm.sum_comp fun I ↦ (A I) ^ 2

/-- Frobenius isometry of `modeMatricize`: `Matrix.frobNorm (modeMatricize t A) = ‖A‖`. -/
theorem frobNorm_modeMatricize (t : Finset (Fin d)) (A : RealTensor d n) :
    Matrix.frobNorm (modeMatricize t A) = ‖A‖ :=
  (sq_eq_sq₀ (Matrix.frobNorm_nonneg _) (norm_nonneg _)).mp (frobNorm_sq_modeMatricize t A)

/-- Frobenius isometry of `modeUnmatricize`: `‖modeUnmatricize t M‖ = Matrix.frobNorm M`. -/
theorem norm_modeUnmatricize (t : Finset (Fin d)) (M : Matrix (SubIdx n t) (CompIdx n t) ℝ) :
    ‖modeUnmatricize t M‖ = Matrix.frobNorm M := by
  simpa [modeMatricize_modeUnmatricize] using (frobNorm_modeMatricize t (modeUnmatricize t M)).symm

/-- Inner product preservation under `modeMatricize`. -/
theorem inner_modeMatricize (t : Finset (Fin d)) (A B : RealTensor d n) :
    ∑ i : SubIdx n t, ∑ k : CompIdx n t,
      modeMatricize t A i k * modeMatricize t B i k = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, ← Fintype.sum_prod_type']
  simpa [modeMatricize_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
    (splitEquiv n t).symm.sum_comp fun I ↦ A I * B I

/-- Applies a matrix `P : Matrix (SubIdx n t) (SubIdx n t) ℝ` along the `t`-mode matricization of
a tensor `A : RealTensor d n`. -/
def applyModeProj (t : Finset (Fin d)) (P : Matrix (SubIdx n t) (SubIdx n t) ℝ)
    (A : RealTensor d n) : RealTensor d n := modeUnmatricize t (P * modeMatricize t A)

/-- Definitional expansion of `applyModeProj`. -/
theorem applyModeProj_def (t : Finset (Fin d)) (P : Matrix (SubIdx n t) (SubIdx n t) ℝ)
    (A : RealTensor d n) : applyModeProj t P A = modeUnmatricize t (P * modeMatricize t A) := rfl

@[simp] theorem modeMatricize_applyModeProj (t : Finset (Fin d))
    (P : Matrix (SubIdx n t) (SubIdx n t) ℝ) (A : RealTensor d n) :
    modeMatricize t (applyModeProj t P A) = P * modeMatricize t A :=
  modeMatricize_modeUnmatricize t _

@[simp] theorem applyModeProj_zero (t : Finset (Fin d))
    (P : Matrix (SubIdx n t) (SubIdx n t) ℝ) : applyModeProj t P (0 : RealTensor d n) = 0 := by
  simp [applyModeProj_def]

theorem applyModeProj_add (t : Finset (Fin d)) (P : Matrix (SubIdx n t) (SubIdx n t) ℝ)
    (A B : RealTensor d n) :
    applyModeProj t P (A + B) = applyModeProj t P A + applyModeProj t P B := by
  simp [applyModeProj_def, modeMatricize_add, Matrix.mul_add, modeUnmatricize_add]

theorem applyModeProj_sub (t : Finset (Fin d)) (P : Matrix (SubIdx n t) (SubIdx n t) ℝ)
    (A B : RealTensor d n) :
    applyModeProj t P (A - B) = applyModeProj t P A - applyModeProj t P B := by
  simp [applyModeProj_def, modeMatricize_sub, Matrix.mul_sub, modeUnmatricize_sub]

theorem applyModeProj_smul (t : Finset (Fin d)) (P : Matrix (SubIdx n t) (SubIdx n t) ℝ)
    (c : ℝ) (A : RealTensor d n) : applyModeProj t P (c • A) = c • applyModeProj t P A := by
  simp [applyModeProj_def, modeMatricize_smul, Matrix.mul_smul, modeUnmatricize_smul]

@[simp] theorem applyModeProj_one (t : Finset (Fin d)) (A : RealTensor d n) :
    applyModeProj t 1 A = A := by simp [applyModeProj_def]

theorem applyModeProj_mul (t : Finset (Fin d)) (P Q : Matrix (SubIdx n t) (SubIdx n t) ℝ)
    (A : RealTensor d n) : applyModeProj t P (applyModeProj t Q A) = applyModeProj t (P * Q) A := by
  simp [applyModeProj_def, Matrix.mul_assoc]

/-- Symmetry of `applyModeProj t P` whenever `P.IsSymm`. -/
theorem inner_applyModeProj_left (t : Finset (Fin d)) {P : Matrix (SubIdx n t) (SubIdx n t) ℝ}
    (hP : P.IsSymm) (A B : RealTensor d n) :
    ⟪applyModeProj t P A, B⟫_ℝ = ⟪A, applyModeProj t P B⟫_ℝ := by
  rw [← inner_modeMatricize t, ← inner_modeMatricize t]
  simp only [modeMatricize_applyModeProj, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ i, ∑ k, ∑ i', P i i' * modeMatricize t A i' k * modeMatricize t B i k
      = ∑ i, ∑ i', ∑ k, P i i' * modeMatricize t A i' k * modeMatricize t B i k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i', ∑ i, ∑ k, P i i' * modeMatricize t A i' k * modeMatricize t B i k := Finset.sum_comm
    _ = ∑ i', ∑ k, ∑ i, modeMatricize t A i' k * (P i' i * modeMatricize t B i k) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hP.apply i i']; ring

/-- Idempotence of `applyModeProj t P` whenever `P * P = P`. -/
theorem applyModeProj_applyModeProj (t : Finset (Fin d))
    {P : Matrix (SubIdx n t) (SubIdx n t) ℝ} (hP : P * P = P) (A : RealTensor d n) :
    applyModeProj t P (applyModeProj t P A) = applyModeProj t P A := by
  rw [applyModeProj_mul, hP]

/-- Orthogonality between `applyModeProj t P A` and its residual `A - applyModeProj t P A`. -/
theorem inner_applyModeProj_sub_self (t : Finset (Fin d))
    {P : Matrix (SubIdx n t) (SubIdx n t) ℝ} (hPsym : P.IsSymm) (hPidemp : P * P = P)
    (A : RealTensor d n) : ⟪applyModeProj t P A, A - applyModeProj t P A⟫_ℝ = 0 := by
  rw [inner_applyModeProj_left t hPsym, applyModeProj_sub, applyModeProj_applyModeProj t hPidemp,
    sub_self, inner_zero_right]

/-- Pythagorean decomposition for an orthogonal mode-`t` projector `P`. -/
theorem norm_sq_eq_norm_applyModeProj_sq_add_norm_sub_sq (t : Finset (Fin d))
    {P : Matrix (SubIdx n t) (SubIdx n t) ℝ} (hPsym : P.IsSymm) (hPidemp : P * P = P)
    (A : RealTensor d n) : ‖A‖ ^ 2 = ‖applyModeProj t P A‖ ^ 2 + ‖A - applyModeProj t P A‖ ^ 2 := by
  have horth := inner_applyModeProj_sub_self t hPsym hPidemp A
  have hsum : applyModeProj t P A + (A - applyModeProj t P A) = A := by abel
  conv_lhs => rw [← hsum]; rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Non-expansiveness of an orthogonal mode-`t` projector `P`. -/
theorem norm_applyModeProj_le (t : Finset (Fin d)) {P : Matrix (SubIdx n t) (SubIdx n t) ℝ}
    (hPsym : P.IsSymm) (hPidemp : P * P = P) (A : RealTensor d n) :
    ‖applyModeProj t P A‖ ≤ ‖A‖ := by
  have hsq : ‖applyModeProj t P A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [norm_sq_eq_norm_applyModeProj_sq_add_norm_sub_sq t hPsym hPidemp A]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Residual contraction of an orthogonal mode-`t` projector `P`. -/
theorem norm_sub_applyModeProj_le (t : Finset (Fin d)) {P : Matrix (SubIdx n t) (SubIdx n t) ℝ}
    (hPsym : P.IsSymm) (hPidemp : P * P = P) (A : RealTensor d n) :
    ‖A - applyModeProj t P A‖ ≤ ‖A‖ := by
  have hsq : ‖A - applyModeProj t P A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [norm_sq_eq_norm_applyModeProj_sq_add_norm_sub_sq t hPsym hPidemp A]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem applyModeProj_apply_coord (t : Finset (Fin d))
    (P : Matrix (SubIdx n t) (SubIdx n t) ℝ) (A : RealTensor d n)
    (I : (j : Fin d) → Fin (n j)) :
    applyModeProj t P A I =
      ∑ i' : SubIdx n t,
        P (splitEquiv n t I).1 i' * A ((splitEquiv n t).symm (i', (splitEquiv n t I).2)) := by
  simp [applyModeProj_def, modeUnmatricize_apply, Matrix.mul_apply, modeMatricize_apply]

/-- **Commutation of disjoint mode projections**: if `Disjoint s t`, then `applyModeProj s P` and
`applyModeProj t Q` commute. -/
theorem applyModeProj_comm {s t : Finset (Fin d)} (hd : Disjoint s t)
    (P : Matrix (SubIdx n s) (SubIdx n s) ℝ) (Q : Matrix (SubIdx n t) (SubIdx n t) ℝ)
    (A : RealTensor d n) :
    applyModeProj s P (applyModeProj t Q A) = applyModeProj t Q (applyModeProj s P A) := by
  ext I; rw [applyModeProj_apply_coord, applyModeProj_apply_coord]
  simp_rw [applyModeProj_apply_coord, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  have hQ_arg : (splitEquiv n t ((splitEquiv n s).symm (i', (splitEquiv n s I).2))).1 =
      (splitEquiv n t I).1 := by
    ext j; simp [splitEquiv_symm_apply, Finset.disjoint_right.mp hd j.2]
  have hP_arg : (splitEquiv n s ((splitEquiv n t).symm (j', (splitEquiv n t I).2))).1 =
      (splitEquiv n s I).1 := by
    ext j; simp [splitEquiv_symm_apply, Finset.disjoint_left.mp hd j.2]
  have hA_arg :
      (splitEquiv n t).symm (j', (splitEquiv n t ((splitEquiv n s).symm (i',
        (splitEquiv n s I).2))).2) =
      (splitEquiv n s).symm (i', (splitEquiv n s ((splitEquiv n t).symm (j',
        (splitEquiv n t I).2))).2) := by
    ext j; by_cases hjt : j ∈ t
    · simp [splitEquiv_symm_apply, hjt, Finset.disjoint_right.mp hd hjt]
    · by_cases hjs : j ∈ s <;> simp [splitEquiv_symm_apply, hjt, hjs]
  rw [hQ_arg, hP_arg, hA_arg]; ring

/-- Canonical bijection splitting `SubIdx n (s ∪ t)` into `SubIdx n s × SubIdx n t` when
`Disjoint s t`. -/
def unionSubEquiv (n : Fin d → ℕ) {s t : Finset (Fin d)} (hd : Disjoint s t) :
    SubIdx n (s ∪ t) ≃ SubIdx n s × SubIdx n t where
  toFun u := (fun j ↦ u ⟨j.1, Finset.mem_union_left t j.2⟩,
    fun j ↦ u ⟨j.1, Finset.mem_union_right s j.2⟩)
  invFun p j := if h : j.1 ∈ s then p.1 ⟨j.1, h⟩
    else p.2 ⟨j.1, (Finset.mem_union.mp j.2).resolve_left h⟩
  left_inv u := funext fun j ↦ by by_cases h : j.1 ∈ s <;> simp [h]
  right_inv p := Prod.ext (funext fun j ↦ by simp [j.2])
    (funext fun j ↦ by simp [Finset.disjoint_right.mp hd j.2])

/-- Kronecker joint mode projector on `SubIdx n (s ∪ t)` associated with disjoint mode
projectors `P` on `s` and `Q` on `t`. -/
def jointModeProj {s t : Finset (Fin d)} (hd : Disjoint s t)
    (P : Matrix (SubIdx n s) (SubIdx n s) ℝ) (Q : Matrix (SubIdx n t) (SubIdx n t) ℝ) :
    Matrix (SubIdx n (s ∪ t)) (SubIdx n (s ∪ t)) ℝ :=
  (P ⊗ₖ Q).submatrix (unionSubEquiv n hd) (unionSubEquiv n hd)

/-- Definitional expansion of `jointModeProj`. -/
theorem jointModeProj_def {s t : Finset (Fin d)} (hd : Disjoint s t)
    (P : Matrix (SubIdx n s) (SubIdx n s) ℝ) (Q : Matrix (SubIdx n t) (SubIdx n t) ℝ) :
    jointModeProj hd P Q = (P ⊗ₖ Q).submatrix (unionSubEquiv n hd) (unionSubEquiv n hd) := rfl

/-- Applying `jointModeProj hd P Q` along `s ∪ t` equals sequentially applying `P` along `s`
and `Q` along `t`. -/
theorem applyModeProj_jointModeProj {s t : Finset (Fin d)} (hd : Disjoint s t)
    (P : Matrix (SubIdx n s) (SubIdx n s) ℝ) (Q : Matrix (SubIdx n t) (SubIdx n t) ℝ)
    (A : RealTensor d n) :
    applyModeProj (s ∪ t) (jointModeProj hd P Q) A = applyModeProj s P (applyModeProj t Q A) := by
  ext I; rw [applyModeProj_apply_coord, applyModeProj_apply_coord]
  simp_rw [applyModeProj_apply_coord, Finset.mul_sum]
  rw [← Fintype.sum_equiv (unionSubEquiv n hd).symm
    (fun p : SubIdx n s × SubIdx n t ↦
      jointModeProj hd P Q (splitEquiv n (s ∪ t) I).1 ((unionSubEquiv n hd).symm p) *
        A ((splitEquiv n (s ∪ t)).symm ((unionSubEquiv n hd).symm p, (splitEquiv n (s ∪ t) I).2)))
    (fun u : SubIdx n (s ∪ t) ↦
      jointModeProj hd P Q (splitEquiv n (s ∪ t) I).1 u *
        A ((splitEquiv n (s ∪ t)).symm (u, (splitEquiv n (s ∪ t) I).2)))
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  have hQ_arg : (splitEquiv n t ((splitEquiv n s).symm (i', (splitEquiv n s I).2))).1 =
      (splitEquiv n t I).1 := by
    ext j; simp [splitEquiv_symm_apply, Finset.disjoint_right.mp hd j.2]
  have hjoint : jointModeProj hd P Q (splitEquiv n (s ∪ t) I).1
      ((unionSubEquiv n hd).symm (i', j')) =
      P (splitEquiv n s I).1 i' * Q (splitEquiv n t I).1 j' := by
    simp [jointModeProj_def, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]; rfl
  have hA_arg :
      (splitEquiv n (s ∪ t)).symm ((unionSubEquiv n hd).symm (i', j'),
        (splitEquiv n (s ∪ t) I).2) =
      (splitEquiv n t).symm (j', (splitEquiv n t ((splitEquiv n s).symm (i',
        (splitEquiv n s I).2))).2) := by
    ext j; by_cases hjs : j ∈ s
    · simp [splitEquiv_symm_apply, hjs, Finset.mem_union_left t hjs, unionSubEquiv,
        Finset.disjoint_left.mp hd hjs]
    · by_cases hjt : j ∈ t
      · simp [splitEquiv_symm_apply, hjs, hjt, Finset.mem_union_right s hjt, unionSubEquiv]
      · simp [splitEquiv_symm_apply, hjs, hjt, show j ∉ s ∪ t by simp [hjs, hjt]]
  rw [hjoint, hQ_arg, hA_arg]; ring

/-- Symmetry of `jointModeProj hd P Q` whenever `P.IsSymm` and `Q.IsSymm`. -/
theorem isSymm_jointModeProj {s t : Finset (Fin d)} (hd : Disjoint s t)
    {P : Matrix (SubIdx n s) (SubIdx n s) ℝ} {Q : Matrix (SubIdx n t) (SubIdx n t) ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) : (jointModeProj hd P Q).IsSymm := by
  rw [Matrix.IsSymm, jointModeProj_def, Matrix.transpose_submatrix, ← Matrix.kroneckerMap_transpose,
    hP.eq, hQ.eq]

/-- Idempotence of `jointModeProj hd P Q` whenever `P * P = P` and `Q * Q = Q`. -/
theorem jointModeProj_mul_self {s t : Finset (Fin d)} (hd : Disjoint s t)
    {P : Matrix (SubIdx n s) (SubIdx n s) ℝ} {Q : Matrix (SubIdx n t) (SubIdx n t) ℝ}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    jointModeProj hd P Q * jointModeProj hd P Q = jointModeProj hd P Q := by
  rw [jointModeProj_def, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hP, hQ]

end Matricization

/-! ### 3. Rank-`r` left-singular orthogonal projector and Grasedyck HT-HOSVD truncation -/

section LeftTruncProj

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Orthogonal projector onto the span of the top `r` left singular vectors of `M` (retaining
only strictly positive singular components, as `leftSingularVector i = 0` when `σ_i(M) = 0`). -/
noncomputable def leftTruncProj (M : Matrix α β ℝ) (r : ℕ) : Matrix α α ℝ :=
  Matrix.of fun a b ↦
    ∑ i ∈ Finset.univ.filter
        (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)) ↦ (i : ℕ) < r),
      M.toEuclideanLin.leftSingularVector i a * M.toEuclideanLin.leftSingularVector i b

/-- Definitional expansion of `leftTruncProj`. -/
theorem leftTruncProj_def (M : Matrix α β ℝ) (r : ℕ) :
    leftTruncProj M r =
      Matrix.of fun a b ↦
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)) ↦ (i : ℕ) < r),
          M.toEuclideanLin.leftSingularVector i a * M.toEuclideanLin.leftSingularVector i b :=
  rfl

/-- `leftTruncProj M r` is symmetric. -/
theorem isSymm_leftTruncProj (M : Matrix α β ℝ) (r : ℕ) : (leftTruncProj M r).IsSymm := by
  ext a b; simp [leftTruncProj_def, mul_comm]

private theorem toEuclideanLin_leftTruncProj_apply [DecidableEq α] (M : Matrix α β ℝ) (r : ℕ)
    (y : EuclideanSpace ℝ α) :
    (leftTruncProj M r).toEuclideanLin y =
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)) ↦ (i : ℕ) < r),
        ⟪M.toEuclideanLin.leftSingularVector i, y⟫_ℝ • M.toEuclideanLin.leftSingularVector i := by
  ext a
  change (leftTruncProj M r *ᵥ y.ofLp) a = _
  simp only [Matrix.mulVec, dotProduct, leftTruncProj_def, Matrix.of_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ b : α, (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)) ↦ (i : ℕ) < r),
        M.toEuclideanLin.leftSingularVector i a * M.toEuclideanLin.leftSingularVector i b) * y b
      = ∑ b : α, ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)) ↦ (i : ℕ) < r),
          (M.toEuclideanLin.leftSingularVector i b * y b) *
            M.toEuclideanLin.leftSingularVector i a := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)) ↦ (i : ℕ) < r),
          (∑ b : α, M.toEuclideanLin.leftSingularVector i b * y b) *
            M.toEuclideanLin.leftSingularVector i a := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)) ↦ (i : ℕ) < r),
          ⟪M.toEuclideanLin.leftSingularVector i, y⟫_ℝ *
            M.toEuclideanLin.leftSingularVector i a := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [RCLike.inner_apply, mul_comm]

private theorem toEuclideanLin_leftTruncProj_leftSingularVector [DecidableEq α]
    (M : Matrix α β ℝ) (r : ℕ) (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ β))) :
    (leftTruncProj M r).toEuclideanLin (M.toEuclideanLin.leftSingularVector j) =
      if (j : ℕ) < r then M.toEuclideanLin.leftSingularVector j else 0 := by
  rw [toEuclideanLin_leftTruncProj_apply]
  let L := M.toEuclideanLin
  let S := Finset.univ.filter
    (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)) ↦ (i : ℕ) < r)
  have hinner (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β))) :
      ⟪L.leftSingularVector i, L.leftSingularVector j⟫_ℝ =
        if i = j ∧ L.singularValues i ≠ 0 then 1 else 0 := L.inner_leftSingularVector i j
  by_cases hj : (j : ℕ) < r
  · rw [ite_eq_left hj]
    by_cases hσ : L.singularValues j = 0
    · have hu0 : M.toEuclideanLin.leftSingularVector j = 0 :=
        L.leftSingularVector_eq_zero_iff.mpr hσ
      simp [hu0]
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [Finset.sum_eq_single j]
      · rw [hinner j]; simp [hσ]
      · intro i _ hij; rw [hinner i]; simp [hij]
      · intro hnot; exact False.elim (hnot hjS)
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := fun heq ↦ hj (heq ▸ (Finset.mem_filter.mp hi).2)
    rw [hinner i]; simp [hij]

/-- `leftTruncProj M r` is idempotent (`leftTruncProj M r * leftTruncProj M r = leftTruncProj M r`).
-/
@[simp]
theorem leftTruncProj_mul_self (M : Matrix α β ℝ) (r : ℕ) :
    leftTruncProj M r * leftTruncProj M r = leftTruncProj M r := by
  classical
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ?_)
  have hcomp :
      (leftTruncProj M r * leftTruncProj M r).toEuclideanLin y =
        (leftTruncProj M r).toEuclideanLin ((leftTruncProj M r).toEuclideanLin y) :=
    LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 (leftTruncProj M r) (leftTruncProj M r)) y
  rw [hcomp, toEuclideanLin_leftTruncProj_apply (M := M) (r := r) y, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_smul, toEuclideanLin_leftTruncProj_leftSingularVector]
  simp [(Finset.mem_filter.mp hi).2]

/-- **Eckart–Young Frobenius tail identity** for `leftTruncProj M r`:
`Matrix.frobNorm (M - leftTruncProj M r * M) ^ 2 = ∑ i ∈ Finset.Ico r (Fintype.card α), σ_i(M)^2`.
-/
theorem frobNorm_sub_leftTruncProj_mul_sq (M : Matrix α β ℝ) (r : ℕ) :
    Matrix.frobNorm (M - leftTruncProj M r * M) ^ 2 =
      ∑ i ∈ Finset.Ico r (Fintype.card α), (M.toEuclideanLin.singularValues i) ^ 2 := by
  classical
  let L := M.toEuclideanLin
  let v := L.rightSingularBasis
  rw [Matrix.frobNorm_eq_unitarilyInvariant_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
  have happly (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ β))) :
      ‖(M - leftTruncProj M r * M).toEuclideanLin (v j)‖ ^ 2 =
        if r ≤ (j : ℕ) then L.singularValues j ^ 2 else 0 := by
    have hcomp :
        (leftTruncProj M r * M).toEuclideanLin (v j) =
          (leftTruncProj M r).toEuclideanLin (L (v j)) :=
      LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 (leftTruncProj M r) M) (v j)
    rw [map_sub, LinearMap.sub_apply, hcomp]
    change ‖L (v j) - (leftTruncProj M r).toEuclideanLin (L (v j))‖ ^ 2 = _
    rw [L.apply_rightSingularBasis j, map_smul, toEuclideanLin_leftTruncProj_leftSingularVector]
    by_cases hj : (j : ℕ) < r
    · dsimp only [L]
      rw [ite_eq_left hj, sub_self, norm_zero, zero_pow two_ne_zero, ite_eq_right (not_le_of_gt hj)]
    · have hge : r ≤ (j : ℕ) := not_lt.mp hj
      rw [ite_eq_right hj, smul_zero, sub_zero, ← L.apply_rightSingularBasis j,
        L.norm_apply_rightSingularBasis j, ite_eq_left hge]
  simp_rw [happly, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun i _ hne ↦ ⟨i, ?_⟩) ?_ ?_ ?_ ?_
  · by_contra hge
    have h0 : L.singularValues i = 0 := L.singularValues_of_finrank_le (not_lt.mp hge)
    exact hne (by simpa [L] using h0)
  · intro i hi _; simp [(Finset.mem_Ico.mp hi).1]
  · intro i₁ _ _ i₂ _ _ h; exact congrArg Fin.val h
  · intro j hj hne
    have hj_lt : (j : ℕ) < Fintype.card α := by
      rw [← finrank_euclideanSpace (𝕜 := ℝ) (ι := α)]
      by_contra hge
      have h0 : L.singularValues j = 0 := L.singularValues_of_finrank_le_right (not_lt.mp hge)
      exact hne (by simpa [L] using h0)
    exact ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, hj_lt⟩, hne, by ext; rfl⟩
  · intro _ _ _; rfl

/-- If `Q * M = M`, then `Q * leftTruncProj M r = leftTruncProj M r`. -/
theorem mul_leftTruncProj_eq_of_mul_eq (M : Matrix α β ℝ) (r : ℕ) {Q : Matrix α α ℝ}
    (hQM : Q * M = M) : Q * leftTruncProj M r = leftTruncProj M r := by
  classical
  have hQ_u (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β))) :
      Q.toEuclideanLin (M.toEuclideanLin.leftSingularVector i) =
        M.toEuclideanLin.leftSingularVector i := by
    have hcomp :
        (Q * M).toEuclideanLin (M.toEuclideanLin.rightSingularBasis i) =
          Q.toEuclideanLin (M.toEuclideanLin (M.toEuclideanLin.rightSingularBasis i)) :=
      LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 Q M) _
    rw [LinearMap.leftSingularVector_def, map_smul, ← hcomp, hQM]
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ?_)
  have hcomp :
      (Q * leftTruncProj M r).toEuclideanLin y =
        Q.toEuclideanLin ((leftTruncProj M r).toEuclideanLin y) :=
    LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 Q (leftTruncProj M r)) y
  rw [hcomp, toEuclideanLin_leftTruncProj_apply (M := M) (r := r) y, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hQ_u i]

/-- If `Q` is symmetric and `Q * M = M`, then `leftTruncProj M r * Q = leftTruncProj M r`. -/
theorem leftTruncProj_mul_eq_of_isSymm_mul_eq (M : Matrix α β ℝ) (r : ℕ) {Q : Matrix α α ℝ}
    (hQsym : Q.IsSymm) (hQM : Q * M = M) : leftTruncProj M r * Q = leftTruncProj M r := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul, hQsym.eq, (isSymm_leftTruncProj M r).eq]
  exact mul_leftTruncProj_eq_of_mul_eq M r hQM

/-- **Singular value contraction under orthogonal projection**: if `Q : Matrix α α ℝ` is symmetric
and idempotent, then every singular value of `Q * M` is at most that of `M`. -/
theorem singularValues_mul_le_of_isSymm_idemp (M : Matrix α β ℝ) {Q : Matrix α α ℝ}
    (hQsym : Q.IsSymm) (hQidemp : Q * Q = Q) (i : ℕ) :
    (Q * M).toEuclideanLin.singularValues i ≤ M.toEuclideanLin.singularValues i := by
  classical
  have hQ_le : ∀ y : EuclideanSpace ℝ α, ‖Q.toEuclideanLin y‖ ≤ 1 * ‖y‖ := by
    intro y; rw [one_mul]
    have hconj : Qᵀ = Qᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
    have hadj : LinearMap.adjoint Q.toEuclideanLin = Q.toEuclideanLin := by
      calc LinearMap.adjoint Q.toEuclideanLin
          = Qᴴ.toEuclideanLin := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint Q).symm
        _ = Qᵀ.toEuclideanLin := by rw [← hconj]
        _ = Q.toEuclideanLin := by rw [hQsym.eq]
    have horth : ⟪Q.toEuclideanLin y, y - Q.toEuclideanLin y⟫_ℝ = 0 := by
      have hQQ : (Q * Q).toEuclideanLin y = Q.toEuclideanLin (Q.toEuclideanLin y) :=
        LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 Q Q) y
      rw [← LinearMap.adjoint_inner_right, hadj, map_sub, ← hQQ, hQidemp, sub_self,
        inner_zero_right]
    have hsum : Q.toEuclideanLin y + (y - Q.toEuclideanLin y) = y := by abel
    have hsq : ‖Q.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      conv_rhs => rw [← hsum]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hcomp : (Q * M).toEuclideanLin = Q.toEuclideanLin ∘ₗ M.toEuclideanLin :=
    Matrix.toLpLin_mul_same 2 Q M
  rw [hcomp]
  simpa using LinearMap.singularValues_comp_le Q.toEuclideanLin M.toEuclideanLin hQ_le i

end LeftTruncProj

/-! ### 4. Hierarchical Tucker HOSVD projection and Grasedyck Frobenius error bound -/

section HTTruncation

variable {d : ℕ} {n : Fin d → ℕ}

namespace PartitionTree

/-- Bottom-up HT-HOSVD orthogonal projector on a `PartitionTree`. -/
noncomputable def htProj (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    {S : Finset (Fin d)} → PartitionTree d S → Matrix (SubIdx n S) (SubIdx n S) ℝ
  | S, .leaf _ _ => leftTruncProj (modeMatricize S A) (r S)
  | _, .node (S₁ := S₁) (S₂ := S₂) left right _ =>
      let P_L := left.htProj r A
      let P_R := right.htProj r A
      let B := applyModeProj S₁ P_L (applyModeProj S₂ P_R A)
      leftTruncProj (modeMatricize (S₁ ∪ S₂) B) (r (S₁ ∪ S₂))

end PartitionTree

/-- Bottom-up **Grasedyck HT-HOSVD orthogonal projector** `htProj T r A` on the root mode set
`T.modes` of `T : BinaryDimTree d`. -/
noncomputable def htProj (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    Matrix (SubIdx n T.modes) (SubIdx n T.modes) ℝ := T.tree.htProj r A

/-- Definitional expansion of `htProj`. -/
theorem htProj_def (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    htProj T r A = T.tree.htProj r A := rfl

@[simp] theorem htProj_leaf (S : Finset (Fin d)) (hS : S.Nonempty) (r : Finset (Fin d) → ℕ)
    (A : RealTensor d n) :
    htProj (BinaryDimTree.leaf S hS) r A = leftTruncProj (modeMatricize S A) (r S) := rfl

@[simp] theorem htProj_node (L R : BinaryDimTree d) (hd : Disjoint L.modes R.modes)
    (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    htProj (BinaryDimTree.node L R hd) r A =
      leftTruncProj (modeMatricize (L.modes ∪ R.modes)
        (applyModeProj L.modes (htProj L r A) (applyModeProj R.modes (htProj R r A) A)))
        (r (L.modes ∪ R.modes)) := rfl

/-- Every HT-HOSVD projector `htProj T r A` is symmetric. -/
theorem isSymm_htProj (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    (htProj T r A).IsSymm := by
  induction T with
  | hleaf _ _ => exact isSymm_leftTruncProj _ _
  | hnode _ _ _ _ _ => exact isSymm_leftTruncProj _ _

/-- Every HT-HOSVD projector `htProj T r A` is idempotent. -/
@[simp] theorem htProj_mul_self (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ)
    (A : RealTensor d n) : htProj T r A * htProj T r A = htProj T r A := by
  induction T with
  | hleaf _ _ => exact leftTruncProj_mul_self _ _
  | hnode _ _ _ _ _ => exact leftTruncProj_mul_self _ _

/-- **Grasedyck HT-HOSVD truncation** `htTrunc T r A` of `A : RealTensor d n` with respect to
dimension tree `T` and target hierarchical ranks `r : Finset (Fin d) → ℕ`. -/
noncomputable def htTrunc (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    RealTensor d n := applyModeProj T.modes (htProj T r A) A

/-- Definitional expansion of `htTrunc`. -/
theorem htTrunc_def (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    htTrunc T r A = applyModeProj T.modes (htProj T r A) A := rfl

/-- Evaluation of `htTrunc` at a leaf. -/
theorem htTrunc_leaf (S : Finset (Fin d)) (hS : S.Nonempty) (r : Finset (Fin d) → ℕ)
    (A : RealTensor d n) :
    htTrunc (BinaryDimTree.leaf S hS) r A =
      applyModeProj S (leftTruncProj (modeMatricize S A) (r S)) A := rfl

/-- Evaluation of `htTrunc` at an internal node. -/
theorem htTrunc_node (L R : BinaryDimTree d) (hd : Disjoint L.modes R.modes)
    (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    htTrunc (BinaryDimTree.node L R hd) r A =
      applyModeProj (L.modes ∪ R.modes) (htProj (BinaryDimTree.node L R hd) r A) A := rfl

private theorem frobNorm_sub_mul_sq_eq_add {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) {Q P : Matrix α α ℝ} (hQsym : Q.IsSymm) (hQidemp : Q * Q = Q)
    (hQP : Q * P = P) (hPQ : P * Q = P) :
    Matrix.frobNorm (M - P * M) ^ 2 =
      Matrix.frobNorm (M - Q * M) ^ 2 + Matrix.frobNorm (Q * M - P * (Q * M)) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hsplit : M - P * M = (M - Q * M) + (Q * M - P * (Q * M)) := by
    rw [← Matrix.mul_assoc, hPQ]; abel
  have horth : ⟪M - Q * M, Q * M - P * (Q * M)⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : (M - Q * M)ᵀ * (Q * M - P * (Q * M)) = 0 := by
      have hR : Q * M - P * (Q * M) = Q * (M - P * (Q * M)) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc Q P (Q * M), hQP]
      rw [hR, Matrix.transpose_sub, Matrix.transpose_mul, hQsym.eq, ← Matrix.mul_assoc,
        Matrix.sub_mul, Matrix.mul_assoc Mᵀ Q Q, hQidemp, sub_self, Matrix.zero_mul]
    rw [hmul, Matrix.trace_zero]
  rw [Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_eq_frobenius_norm,
    Matrix.frobNorm_eq_frobenius_norm, hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

private theorem norm_sub_comm_proj_sq_eq_add {s t : Finset (Fin d)} (hd : Disjoint s t)
    {P : Matrix (SubIdx n s) (SubIdx n s) ℝ} {Q : Matrix (SubIdx n t) (SubIdx n t) ℝ}
    (hQsym : Q.IsSymm) (hQidemp : Q * Q = Q) (A : RealTensor d n) :
    ‖A - applyModeProj s P (applyModeProj t Q A)‖ ^ 2 =
      ‖A - applyModeProj t Q A‖ ^ 2 + ‖applyModeProj t Q (A - applyModeProj s P A)‖ ^ 2 := by
  let C := applyModeProj t Q A
  let B := applyModeProj s P C
  have hCB : C - B = applyModeProj t Q (A - applyModeProj s P A) := by
    dsimp only [B, C]; rw [applyModeProj_sub, applyModeProj_comm hd]
  have horth : ⟪A - C, C - B⟫_ℝ = 0 := by
    rw [hCB, real_inner_comm, inner_applyModeProj_left t hQsym, applyModeProj_sub,
      applyModeProj_applyModeProj t hQidemp, sub_self, inner_zero_right]
  have hsplit : A - B = (A - C) + (C - B) := by abel
  calc ‖A - B‖ ^ 2 = ‖(A - C) + (C - B)‖ ^ 2 := by rw [hsplit]
    _ = ‖A - C‖ ^ 2 + ‖C - B‖ ^ 2 := by rw [norm_add_sq_real, horth, mul_zero, add_zero]
    _ = ‖A - C‖ ^ 2 + ‖applyModeProj t Q (A - applyModeProj s P A)‖ ^ 2 := by rw [hCB]

/-- Exact nodewise residual splitting for `htTrunc` at an internal node `BinaryDimTree.node L R hd`.
-/
theorem norm_sub_htTrunc_node_sq_eq (L R : BinaryDimTree d) (hd : Disjoint L.modes R.modes)
    (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    let P_L := htProj L r A
    let P_R := htProj R r A
    let B := applyModeProj L.modes P_L (applyModeProj R.modes P_R A)
    let S := L.modes ∪ R.modes
    ‖A - htTrunc (BinaryDimTree.node L R hd) r A‖ ^ 2 =
      ‖A - B‖ ^ 2 + Matrix.frobNorm
        (modeMatricize S B - leftTruncProj (modeMatricize S B) (r S) * modeMatricize S B) ^ 2 := by
  intro P_L P_R B S
  let Q := jointModeProj hd P_L P_R
  let P_S : Matrix (SubIdx n S) (SubIdx n S) ℝ := leftTruncProj (modeMatricize S B) (r S)
  have hB_eq : B = applyModeProj S Q A := (applyModeProj_jointModeProj hd P_L P_R A).symm
  have hQsym : Q.IsSymm := isSymm_jointModeProj hd (isSymm_htProj L r A) (isSymm_htProj R r A)
  have hQidemp : Q * Q = Q :=
    jointModeProj_mul_self hd (htProj_mul_self L r A) (htProj_mul_self R r A)
  have hMB : modeMatricize S B = Q * modeMatricize S A := by rw [hB_eq, modeMatricize_applyModeProj]
  have hQM : Q * modeMatricize S B = modeMatricize S B := by rw [hMB, ← Matrix.mul_assoc, hQidemp]
  have hQP : Q * P_S = P_S := mul_leftTruncProj_eq_of_mul_eq (modeMatricize S B) (r S) hQM
  have hPQ : P_S * Q = P_S :=
    leftTruncProj_mul_eq_of_isSymm_mul_eq (modeMatricize S B) (r S) hQsym hQM
  rw [htTrunc_node, htProj_node, ← frobNorm_sq_modeMatricize S, modeMatricize_sub]
  change Matrix.frobNorm (modeMatricize S A - modeMatricize S (applyModeProj S P_S A)) ^ 2 = _
  rw [modeMatricize_applyModeProj,
    frobNorm_sub_mul_sq_eq_add (modeMatricize S A) hQsym hQidemp hQP hPQ,
    ← hMB, ← modeMatricize_sub, frobNorm_sq_modeMatricize S]

/-- Right-child monotonicity of HT-HOSVD truncation error:
`‖A - htTrunc R r A‖ ≤ ‖A - htTrunc (BinaryDimTree.node L R hd) r A‖`. -/
theorem norm_sub_htTrunc_right_le (L R : BinaryDimTree d) (hd : Disjoint L.modes R.modes)
    (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    ‖A - htTrunc R r A‖ ≤ ‖A - htTrunc (BinaryDimTree.node L R hd) r A‖ := by
  have hsq : ‖A - htTrunc R r A‖ ^ 2 ≤ ‖A - htTrunc (BinaryDimTree.node L R hd) r A‖ ^ 2 := by
    rw [norm_sub_htTrunc_node_sq_eq L R hd r A,
      norm_sub_comm_proj_sq_eq_add hd (isSymm_htProj R r A) (htProj_mul_self R r A)]
    change ‖A - applyModeProj R.modes (htProj R r A) A‖ ^ 2 ≤ _
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (sq_nonneg _)) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Grasedyck squared HT-HOSVD truncation error bound**:
`‖A - htTrunc T r A‖ ^ 2 ≤ ∑ t ∈ T.nodes, ∑ i ∈ Finset.Ico (r t) |SubIdx n t|, σ_i(A^{(t)})^2`. -/
theorem norm_sub_htTrunc_sq_le (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ)
    (A : RealTensor d n) :
    ‖A - htTrunc T r A‖ ^ 2 ≤
      ∑ t ∈ T.nodes, ∑ i ∈ Finset.Ico (r t) (Fintype.card (SubIdx n t)),
        ((modeMatricize t A).toEuclideanLin.singularValues i) ^ 2 := by
  induction T with
  | hleaf S hS =>
    rw [htTrunc_leaf, ← frobNorm_sq_modeMatricize S, modeMatricize_sub, modeMatricize_applyModeProj,
      frobNorm_sub_leftTruncProj_mul_sq, BinaryDimTree.nodes_leaf, Finset.sum_singleton]
  | hnode L R hd ihL ihR =>
    let P_L := htProj L r A
    let P_R := htProj R r A
    let B := applyModeProj L.modes P_L (applyModeProj R.modes P_R A)
    let S := L.modes ∪ R.modes
    let Q := jointModeProj hd P_L P_R
    have hQsym : Q.IsSymm := isSymm_jointModeProj hd (isSymm_htProj L r A) (isSymm_htProj R r A)
    have hQidemp : Q * Q = Q :=
      jointModeProj_mul_self hd (htProj_mul_self L r A) (htProj_mul_self R r A)
    have hMB : modeMatricize S B = Q * modeMatricize S A := by
      have hB_eq : B = applyModeProj S Q A := (applyModeProj_jointModeProj hd P_L P_R A).symm
      rw [hB_eq, modeMatricize_applyModeProj]
    have hB_le : ‖A - B‖ ^ 2 ≤ ‖A - htTrunc L r A‖ ^ 2 + ‖A - htTrunc R r A‖ ^ 2 := by
      have hproj : ‖applyModeProj R.modes P_R (A - applyModeProj L.modes P_L A)‖ ^ 2 ≤
          ‖A - applyModeProj L.modes P_L A‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_applyModeProj_le R.modes (isSymm_htProj R r A) (htProj_mul_self R r A) _) 2
      dsimp only [B]
      rw [norm_sub_comm_proj_sq_eq_add hd (isSymm_htProj R r A) (htProj_mul_self R r A)]
      change ‖A - htTrunc R r A‖ ^ 2 + ‖applyModeProj R.modes P_R (A - htTrunc L r A)‖ ^ 2 ≤
        ‖A - htTrunc L r A‖ ^ 2 + ‖A - htTrunc R r A‖ ^ 2
      rw [add_comm (‖A - htTrunc L r A‖ ^ 2)]
      exact add_le_add_right hproj _
    have htail :
        Matrix.frobNorm
          (modeMatricize S B - leftTruncProj (modeMatricize S B) (r S) * modeMatricize S B) ^ 2 ≤
          ∑ i ∈ Finset.Ico (r S) (Fintype.card (SubIdx n S)),
            ((modeMatricize S A).toEuclideanLin.singularValues i) ^ 2 := by
      rw [frobNorm_sub_leftTruncProj_mul_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hMB]
      exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
        (singularValues_mul_le_of_isSymm_idemp (modeMatricize S A) hQsym hQidemp i) 2
    rw [norm_sub_htTrunc_node_sq_eq L R hd r A, BinaryDimTree.sum_nodes_node L R hd]
    linarith

/-- **Grasedyck HT-HOSVD truncation Frobenius error bound**:
`‖A - htTrunc T r A‖ ≤ √(∑ t ∈ T.nodes, ∑ i ∈ Finset.Ico (r t) |SubIdx n t|, σ_i(A^{(t)})^2)`. -/
theorem norm_sub_htTrunc_le (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ) (A : RealTensor d n) :
    ‖A - htTrunc T r A‖ ≤
      Real.sqrt (∑ t ∈ T.nodes, ∑ i ∈ Finset.Ico (r t) (Fintype.card (SubIdx n t)),
        ((modeMatricize t A).toEuclideanLin.singularValues i) ^ 2) :=
  Real.le_sqrt_of_sq_le (norm_sub_htTrunc_sq_le T r A)

/-- **Leading-discarded-singular-value corollary** for HT-HOSVD truncation:
`‖A - htTrunc T r A‖ ≤ √(∑ t ∈ T.nodes, |SubIdx n t|) * sup_{t ∈ T.nodes} σ_{r t}(A^{(t)})`. -/
theorem norm_sub_htTrunc_le_const_mul_sup (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ)
    (A : RealTensor d n) :
    ‖A - htTrunc T r A‖ ≤
      Real.sqrt (∑ t ∈ T.nodes, (Fintype.card (SubIdx n t) : ℝ)) *
        (T.nodes.sup' T.nodes_nonempty fun t ↦
          (modeMatricize t A).toEuclideanLin.singularValues (r t)) := by
  let f : Finset (Fin d) → ℝ := fun t ↦ (modeMatricize t A).toEuclideanLin.singularValues (r t)
  let M_sup := T.nodes.sup' T.nodes_nonempty f
  obtain ⟨t₀, ht₀⟩ := T.nodes_nonempty
  have hM_nn : 0 ≤ M_sup := (LinearMap.singularValues_nonneg _ _).trans (Finset.le_sup' f ht₀)
  have hsq :
      ∑ t ∈ T.nodes, ∑ i ∈ Finset.Ico (r t) (Fintype.card (SubIdx n t)),
        ((modeMatricize t A).toEuclideanLin.singularValues i) ^ 2 ≤
      (∑ t ∈ T.nodes, (Fintype.card (SubIdx n t) : ℝ)) * M_sup ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hterm : ∀ i ∈ Finset.Ico (r t) (Fintype.card (SubIdx n t)),
        ((modeMatricize t A).toEuclideanLin.singularValues i) ^ 2 ≤ M_sup ^ 2 := fun i hi ↦ by
      have hle_rt :=
        (modeMatricize t A).toEuclideanLin.singularValues_antitone (Finset.mem_Ico.mp hi).1
      exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
        (hle_rt.trans (Finset.le_sup' f ht)) 2
    calc
      ∑ i ∈ Finset.Ico (r t) (Fintype.card (SubIdx n t)),
          ((modeMatricize t A).toEuclideanLin.singularValues i) ^ 2
        ≤ ∑ _i ∈ Finset.Ico (r t) (Fintype.card (SubIdx n t)), M_sup ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ico (r t) (Fintype.card (SubIdx n t))).card : ℝ) * M_sup ^ 2 := by simp
      _ ≤ (Fintype.card (SubIdx n t) : ℝ) * M_sup ^ 2 := by
          gcongr; rw [Nat.card_Ico]; exact Nat.sub_le _ _
  calc ‖A - htTrunc T r A‖
      ≤ Real.sqrt (∑ t ∈ T.nodes, ∑ i ∈ Finset.Ico (r t) (Fintype.card (SubIdx n t)),
          ((modeMatricize t A).toEuclideanLin.singularValues i) ^ 2) :=
        norm_sub_htTrunc_le T r A
    _ ≤ Real.sqrt ((∑ t ∈ T.nodes, (Fintype.card (SubIdx n t) : ℝ)) * M_sup ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ t ∈ T.nodes, (Fintype.card (SubIdx n t) : ℝ)) * M_sup := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), Real.sqrt_sq hM_nn]

/-- Exact recovery for low-rank tensors: if
`(modeMatricize t A).toEuclideanLin.singularValues (r t) = 0` at every node `t ∈ T.nodes`, then
`htTrunc T r A = A`. -/
theorem htTrunc_eq_self_of_singularValues_eq_zero (T : BinaryDimTree d)
    (r : Finset (Fin d) → ℕ) (A : RealTensor d n)
    (hzero : ∀ t ∈ T.nodes, (modeMatricize t A).toEuclideanLin.singularValues (r t) = 0) :
    htTrunc T r A = A := by
  have hsq : ‖A - htTrunc T r A‖ ^ 2 ≤ 0 := by
    refine (norm_sub_htTrunc_sq_le T r A).trans_eq ?_
    refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    have hle : (modeMatricize t A).toEuclideanLin.singularValues i ≤ 0 := by
      simpa [hzero t ht] using
        (modeMatricize t A).toEuclideanLin.singularValues_antitone (Finset.mem_Ico.mp hi).1
    simp [le_antisymm hle (LinearMap.singularValues_nonneg _ _)]
  have hnorm0 : ‖A - htTrunc T r A‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- Every `t`-mode matricization of a rank-1 outer product `RealTensor.outerProd v` has matrix rank
at most `1`. -/
theorem rank_modeMatricize_outerProd_le_one (t : Finset (Fin d))
    (v : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    Matrix.rank (modeMatricize t (RealTensor.outerProd v)) ≤ 1 := by
  have hfac :
      modeMatricize t (RealTensor.outerProd v) =
        Matrix.vecMulVec
          (fun i : SubIdx n t ↦ ∏ j : t, v j.1 (i j))
          (fun k : CompIdx n t ↦ ∏ j : {j : Fin d // j ∉ t}, v j.1 (k j)) := by
    ext i k
    simp only [modeMatricize_apply, RealTensor.outerProd_apply, Matrix.vecMulVec_apply]
    rw [← (Equiv.sumCompl (fun j : Fin d ↦ j ∈ t)).prod_comp, Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by simp [splitEquiv_symm_apply, j.2]
    · exact Finset.prod_congr rfl fun j _ ↦ by simp [splitEquiv_symm_apply, j.2]
  rw [hfac]; exact Matrix.rank_vecMulVec_le _ _

/-- Exact recovery for rank-1 outer products: if `1 ≤ r t` for every `t ∈ T.nodes`, then
`htTrunc T r (RealTensor.outerProd v) = RealTensor.outerProd v`. -/
theorem htTrunc_outerProd (T : BinaryDimTree d) (r : Finset (Fin d) → ℕ)
    (hr : ∀ t ∈ T.nodes, 1 ≤ r t) (v : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    htTrunc T r (RealTensor.outerProd v) = RealTensor.outerProd v := by
  refine htTrunc_eq_self_of_singularValues_eq_zero T r (RealTensor.outerProd v) fun t ht ↦ ?_
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact (rank_modeMatricize_outerProd_le_one t v).trans (hr t ht)

end HTTruncation

/-! ### 5. Storage degrees of freedom and concrete `2 × 2 × 2 × 2` witnesses -/

section StorageDof

namespace PartitionTree

/-- Storage degree-of-freedom count of a `PartitionTree` with mode sizes `n` and ranks `r`. -/
def htDof {d : ℕ} :
    {S : Finset (Fin d)} → PartitionTree d S → (Fin d → ℕ) → (Finset (Fin d) → ℕ) → ℕ
  | S, .leaf _ _, n, r => r S * ∏ j ∈ S, n j
  | _, .node (S₁ := S₁) (S₂ := S₂) left right _, n, r =>
      r (S₁ ∪ S₂) * r S₁ * r S₂ + left.htDof n r + right.htDof n r

end PartitionTree

/-- Hierarchical Tucker storage degrees of freedom `htDof T n r` for dimension tree `T`,
mode dimensions `n : Fin d → ℕ`, and hierarchical ranks `r : Finset (Fin d) → ℕ`:
`r S * ∏ j ∈ S, n j` at each leaf and `r S * r L * r R` at each internal node. -/
def htDof {d : ℕ} (T : BinaryDimTree d) (n : Fin d → ℕ) (r : Finset (Fin d) → ℕ) : ℕ :=
  T.tree.htDof n r

/-- Definitional expansion of `htDof`. -/
theorem htDof_def {d : ℕ} (T : BinaryDimTree d) (n : Fin d → ℕ) (r : Finset (Fin d) → ℕ) :
    htDof T n r = T.tree.htDof n r := rfl

@[simp, grind =] theorem htDof_leaf {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (n : Fin d → ℕ)
    (r : Finset (Fin d) → ℕ) : htDof (BinaryDimTree.leaf S hS) n r = r S * ∏ j ∈ S, n j := rfl

@[simp, grind =] theorem htDof_node {d : ℕ} (L R : BinaryDimTree d) (hd : Disjoint L.modes R.modes)
    (n : Fin d → ℕ) (r : Finset (Fin d) → ℕ) :
    htDof (BinaryDimTree.node L R hd) n r =
      r (L.modes ∪ R.modes) * r L.modes * r R.modes + htDof L n r + htDof R n r := rfl

private theorem htDof_le_aux {d : ℕ} (T : BinaryDimTree d) (n : Fin d → ℕ)
    (r : Finset (Fin d) → ℕ) {N R : ℕ} (hs : T.IsSingletonLeaf) (hn : ∀ j, n j ≤ N)
    (hr : ∀ t ∈ T.nodes, r t ≤ R) :
    htDof T n r ≤ T.leaves.card * N * R + T.internalNodes.card * R ^ 3 := by
  induction T with
  | hleaf S hS =>
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (hs S (by simp))
    have hprod : ∏ j ∈ S, n j ≤ N := by rw [hj₀, Finset.prod_singleton]; exact hn j₀
    simp only [htDof_leaf, BinaryDimTree.leaves_leaf, BinaryDimTree.internalNodes_leaf,
      Finset.card_singleton, Finset.card_empty, one_mul, zero_mul, add_zero]
    exact (Nat.mul_le_mul (hr S (by simp)) hprod).trans_eq (Nat.mul_comm R N)
  | hnode L R₀ hd ihL ihR =>
    have hsL : L.IsSingletonLeaf := fun S hS ↦ hs S (by simp [hS])
    have hsR : R₀.IsSingletonLeaf := fun S hS ↦ hs S (by simp [hS])
    have hrL : ∀ t ∈ L.nodes, r t ≤ R := fun t ht ↦ hr t (by simp [ht])
    have hrR : ∀ t ∈ R₀.nodes, r t ≤ R := fun t ht ↦ hr t (by simp [ht])
    have hL := ihL hsL hrL
    have hR := ihR hsR hrR
    have hroot : r (L.modes ∪ R₀.modes) * r L.modes * r R₀.modes ≤ R ^ 3 := by
      have h1 : r (L.modes ∪ R₀.modes) ≤ R := hr _ (by simp)
      calc r (L.modes ∪ R₀.modes) * r L.modes * r R₀.modes
          ≤ R * R * R := Nat.mul_le_mul (Nat.mul_le_mul h1 (hrL _ L.modes_mem_nodes))
              (hrR _ R₀.modes_mem_nodes)
        _ = R ^ 3 := by ring
    have hdisj_leaf : Disjoint L.leaves R₀.leaves :=
      (BinaryDimTree.disjoint_nodes_of_node hd).mono L.leaves_subset_nodes R₀.leaves_subset_nodes
    have hdisj_int : Disjoint L.internalNodes R₀.internalNodes :=
      (BinaryDimTree.disjoint_nodes_of_node hd).mono
        L.internalNodes_subset_nodes R₀.internalNodes_subset_nodes
    rw [htDof_node, BinaryDimTree.leaves_node, Finset.card_union_of_disjoint hdisj_leaf,
      BinaryDimTree.internalNodes_node,
      Finset.card_insert_of_notMem (BinaryDimTree.union_modes_notMem_internalNodes hd),
      Finset.card_union_of_disjoint hdisj_int]
    nlinarith

/-- **Hierarchical Tucker storage complexity bound**: for any complete singleton-leaf dimension tree
`T : BinaryDimTree d` with mode bounds `n j ≤ N`, rank bounds `r t ≤ R`, and unit root rank
`r T.modes = 1`, `htDof T n r ≤ d * N * R + (d - 2) * R ^ 3 + R ^ 2`. -/
theorem htDof_le_of_singletonLeaf {d : ℕ} (T : BinaryDimTree d) (n : Fin d → ℕ)
    (r : Finset (Fin d) → ℕ) {N R : ℕ} (hc : T.IsComplete) (hs : T.IsSingletonLeaf)
    (hn : ∀ j, n j ≤ N) (hr : ∀ t ∈ T.nodes, r t ≤ R) (hroot : r T.modes = 1) :
    htDof T n r ≤ d * N * R + (d - 2) * R ^ 3 + R ^ 2 := by
  have hR_pos : 1 ≤ R := hroot ▸ hr T.modes T.modes_mem_nodes
  cases T using BinaryDimTree.induction with
  | hleaf S hS =>
    have hcard_univ : S.card = d := by
      rw [show S = (BinaryDimTree.leaf S hS).modes from rfl, hc, Finset.card_fin]
    have hcard1 : S.card = 1 := hs S (by simp)
    have hd1 : d = 1 := hcard_univ.symm.trans hcard1
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
    have hprod : ∏ j ∈ S, n j ≤ N := by rw [hj₀, Finset.prod_singleton]; exact hn j₀
    have hrhs : d * N * R + (d - 2) * R ^ 3 + R ^ 2 = 1 * N * R + (1 - 2) * R ^ 3 + R ^ 2 := by
      rw [hd1]
    rw [htDof_leaf, show r S = 1 from hroot, one_mul, hrhs]
    calc ∏ j ∈ S, n j ≤ N := hprod
      _ = 1 * N * 1 := by ring
      _ ≤ 1 * N * R := Nat.mul_le_mul_left (1 * N) hR_pos
      _ ≤ 1 * N * R + (1 - 2) * R ^ 3 + R ^ 2 := by omega
  | hnode L R₀ hd =>
    have hleaves := hc.card_leaves_eq hs
    have hint := (BinaryDimTree.node L R₀ hd).card_internalNodes_add_one
    have hdisj_leaf : Disjoint L.leaves R₀.leaves :=
      (BinaryDimTree.disjoint_nodes_of_node hd).mono L.leaves_subset_nodes R₀.leaves_subset_nodes
    have hdisj_int : Disjoint L.internalNodes R₀.internalNodes :=
      (BinaryDimTree.disjoint_nodes_of_node hd).mono
        L.internalNodes_subset_nodes R₀.internalNodes_subset_nodes
    have hcardL : L.leaves.card + R₀.leaves.card = d := by
      rw [← Finset.card_union_of_disjoint hdisj_leaf, ← BinaryDimTree.leaves_node L R₀ hd, hleaves]
    have hcardI : L.internalNodes.card + R₀.internalNodes.card = d - 2 := by
      rw [BinaryDimTree.internalNodes_node,
        Finset.card_insert_of_notMem (BinaryDimTree.union_modes_notMem_internalNodes hd),
        Finset.card_union_of_disjoint hdisj_int] at hint
      omega
    have hL := htDof_le_aux L n r (fun S hS ↦ hs S (by simp [hS])) hn
      (fun t ht ↦ hr t (by simp [ht]))
    have hR := htDof_le_aux R₀ n r (fun S hS ↦ hs S (by simp [hS])) hn
      (fun t ht ↦ hr t (by simp [ht]))
    have hroot_le : r (L.modes ∪ R₀.modes) * r L.modes * r R₀.modes ≤ R ^ 2 := by
      rw [show r (L.modes ∪ R₀.modes) = 1 from hroot, one_mul]
      exact (Nat.mul_le_mul (hr L.modes (by simp [L.modes_mem_nodes]))
        (hr R₀.modes (by simp [R₀.modes_mem_nodes]))).trans_eq (sq R).symm
    rw [htDof_node]
    calc r (L.modes ∪ R₀.modes) * r L.modes * r R₀.modes + htDof L n r + htDof R₀ n r
        ≤ R ^ 2 + (L.leaves.card * N * R + L.internalNodes.card * R ^ 3) +
            (R₀.leaves.card * N * R + R₀.internalNodes.card * R ^ 3) := by linarith
      _ = (L.leaves.card + R₀.leaves.card) * N * R +
            (L.internalNodes.card + R₀.internalNodes.card) * R ^ 3 + R ^ 2 := by ring
      _ = d * N * R + (d - 2) * R ^ 3 + R ^ 2 := by rw [hcardL, hcardI]

end StorageDof

section Witnesses

/-- Concrete nonzero `2 × 2 × 2 × 2` rank-1 tensor `e₀ ⊗ e₀ ⊗ e₀ ⊗ e₀`. -/
noncomputable def rankOneWitness4 : RealTensor 4 (fun _ : Fin 4 ↦ 2) :=
  RealTensor.outerProd (d := 4) (n := fun _ ↦ 2)
    (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- `rankOneWitness4` is nonzero. -/
theorem rankOneWitness4_ne_zero : rankOneWitness4 ≠ 0 := by
  intro h
  have h0 := congr_arg (fun A : RealTensor 4 (fun _ ↦ 2) ↦ A (fun _ ↦ 0)) h
  simp [rankOneWitness4, RealTensor.outerProd_apply] at h0

/-- Exact HT-HOSVD recovery of `rankOneWitness4` at rank `1` on `unsplitTree4`. -/
theorem htTrunc_unsplitTree4_rankOneWitness4 :
    htTrunc unsplitTree4 (fun _ ↦ 1) rankOneWitness4 = rankOneWitness4 :=
  htTrunc_outerProd unsplitTree4 (fun _ ↦ 1) (fun _ _ ↦ le_rfl) _

/-- Exact HT-HOSVD recovery of `rankOneWitness4` at rank `1` on `splitTree4`. -/
theorem htTrunc_splitTree4_rankOneWitness4 :
    htTrunc splitTree4 (fun _ ↦ 1) rankOneWitness4 = rankOneWitness4 :=
  htTrunc_outerProd splitTree4 (fun _ ↦ 1) (fun _ _ ↦ le_rfl) _

/-- Concrete `2 × 2 × 2 × 2` rank-2 tensor `e₀ ⊗ e₀ ⊗ e₀ ⊗ e₀ + e₁ ⊗ e₁ ⊗ e₁ ⊗ e₁`. -/
noncomputable def rankTwoWitness4 : RealTensor 4 (fun _ : Fin 4 ↦ 2) :=
  RealTensor.outerProd (d := 4) (n := fun _ ↦ 2)
      (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    RealTensor.outerProd (d := 4) (n := fun _ ↦ 2)
      (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private theorem two_le_rank_modeMatricize_leaf3_rankTwoWitness4 :
    2 ≤ Matrix.rank (modeMatricize ({3} : Finset (Fin 4)) rankTwoWitness4) := by
  let M := modeMatricize ({3} : Finset (Fin 4)) rankTwoWitness4
  let rIdx : Fin 2 → SubIdx (fun _ : Fin 4 ↦ 2) ({3} : Finset (Fin 4)) := fun i _ ↦ i
  let cIdx : Fin 2 → CompIdx (fun _ : Fin 4 ↦ 2) ({3} : Finset (Fin 4)) := fun j _ ↦ j
  have hsub : M.submatrix rIdx cIdx = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, rIdx, cIdx, rankTwoWitness4, splitEquiv_symm_apply, EuclideanSpace.single,
        Fin.prod_univ_four]
  calc 2 = Matrix.rank (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp
    _ = Matrix.rank (M.submatrix rIdx cIdx) := by rw [hsub]
    _ ≤ Matrix.rank M := Matrix.rank_submatrix_le M rIdx cIdx

private theorem norm_sub_htTrunc_leaf3_rankTwoWitness4_pos :
    0 < ‖rankTwoWitness4 -
      htTrunc (BinaryDimTree.leaf ({3} : Finset (Fin 4)) (Finset.singleton_nonempty 3))
        (fun _ ↦ 1) rankTwoWitness4‖ := by
  let L₃ := BinaryDimTree.leaf ({3} : Finset (Fin 4)) (Finset.singleton_nonempty 3)
  have hsq : 0 < ‖rankTwoWitness4 - htTrunc L₃ (fun _ ↦ 1) rankTwoWitness4‖ ^ 2 := by
    rw [htTrunc_leaf, ← frobNorm_sq_modeMatricize {3}, modeMatricize_sub,
      modeMatricize_applyModeProj, frobNorm_sub_leftTruncProj_mul_sq]
    have hmem :
        1 ∈ Finset.Ico 1 (Fintype.card (SubIdx (fun _ : Fin 4 ↦ 2) ({3} : Finset (Fin 4)))) := by
      simp
    have hpos :
        0 < ((modeMatricize ({3} : Finset (Fin 4))
          rankTwoWitness4).toEuclideanLin.singularValues 1) ^ 2 := by
      refine sq_pos_of_pos ((LinearMap.singularValues_pos_iff_ne_zero _ 1).mpr fun h0 ↦ ?_)
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin] at h0
      have := two_le_rank_modeMatricize_leaf3_rankTwoWitness4
      omega
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hmem)
  exact norm_pos_iff.mpr fun h0 ↦ by simp [L₃, h0] at hsq

/-- Strict positive truncation error for `rankTwoWitness4` truncated to rank `1` on `unsplitTree4`.
-/
theorem norm_sub_htTrunc_unsplitTree4_rankTwoWitness4_pos :
    0 < ‖rankTwoWitness4 - htTrunc unsplitTree4 (fun _ ↦ 1) rankTwoWitness4‖ := by
  let L₁ := BinaryDimTree.leaf ({0, 1} : Finset (Fin 4)) (by decide)
  let L₂ := BinaryDimTree.leaf ({2} : Finset (Fin 4)) (Finset.singleton_nonempty 2)
  let L₃ := BinaryDimTree.leaf ({3} : Finset (Fin 4)) (Finset.singleton_nonempty 3)
  have h1 := norm_sub_htTrunc_right_le L₂ L₃ (by decide) (fun _ ↦ 1) rankTwoWitness4
  have h2 := norm_sub_htTrunc_right_le L₁ (BinaryDimTree.node L₂ L₃ (by decide)) (by decide)
    (fun _ ↦ 1) rankTwoWitness4
  exact norm_sub_htTrunc_leaf3_rankTwoWitness4_pos.trans_le (h1.trans h2)

/-- Strict positive truncation error for `rankTwoWitness4` truncated to rank `1` on `splitTree4`. -/
theorem norm_sub_htTrunc_splitTree4_rankTwoWitness4_pos :
    0 < ‖rankTwoWitness4 - htTrunc splitTree4 (fun _ ↦ 1) rankTwoWitness4‖ := by
  let L₀ := BinaryDimTree.leaf ({0} : Finset (Fin 4)) (Finset.singleton_nonempty 0)
  let L₁ := BinaryDimTree.leaf ({1} : Finset (Fin 4)) (Finset.singleton_nonempty 1)
  let L₂ := BinaryDimTree.leaf ({2} : Finset (Fin 4)) (Finset.singleton_nonempty 2)
  let L₃ := BinaryDimTree.leaf ({3} : Finset (Fin 4)) (Finset.singleton_nonempty 3)
  have h1 := norm_sub_htTrunc_right_le L₂ L₃ (by decide) (fun _ ↦ 1) rankTwoWitness4
  have h2 := norm_sub_htTrunc_right_le (BinaryDimTree.node L₀ L₁ (by decide))
    (BinaryDimTree.node L₂ L₃ (by decide)) (by decide) (fun _ ↦ 1) rankTwoWitness4
  exact norm_sub_htTrunc_leaf3_rankTwoWitness4_pos.trans_le (h1.trans h2)

end Witnesses

end HierarchicalTucker
