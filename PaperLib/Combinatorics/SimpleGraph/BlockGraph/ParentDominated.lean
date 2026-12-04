/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Parent-Dominated Block Graphs

Foundational theory of **parent-dominated block graphs**: block graphs whose block--cut
incidence tree admits a root block `B₀` such that every block has extended cardinality at most
`|B₀|` and block cardinalities are monotone non-increasing along every root-to-leaf path in the
block--cut tree.

## Main declarations

- **Parent-dominated block graphs**: `PaperLib.SimpleGraph.IsParentDominatedBlockGraph`,
  `PaperLib.SimpleGraph.IsDominatingRoot`, `PaperLib.SimpleGraph.isParentDominatedBlockGraph_def`,
  `PaperLib.SimpleGraph.isParentDominatedBlockGraph_iff`,
  `PaperLib.SimpleGraph.IsParentDominatedBlockGraph.isBlockGraph`,
  `PaperLib.SimpleGraph.IsParentDominatedBlockGraph.connected`,
  `PaperLib.SimpleGraph.isParentDominatedBlockGraph_iff_exists_isDominatingRoot`,
  `PaperLib.SimpleGraph.Iso.blockCutGraph`,
  `PaperLib.SimpleGraph.Iso.isParentDominatedBlockGraph_iff`,
  `PaperLib.SimpleGraph.isParentDominatedBlockGraph_completeGraph`,
  `PaperLib.SimpleGraph.IsTree.isParentDominatedBlockGraph`.
- **Root cut-vertex and parent block in the block--cut tree**:
  `PaperLib.SimpleGraph.Connected.rootCutVertex`,
  `PaperLib.SimpleGraph.IsBlockGraph.rootCutVertex`,
  `PaperLib.SimpleGraph.IsBlockGraph.rootCutVertex_mem`,
  `PaperLib.SimpleGraph.IsBlockGraph.parentBlock`,
  `PaperLib.SimpleGraph.IsBlockGraph.parentBlock_ne`,
  `PaperLib.SimpleGraph.IsBlockGraph.rootCutVertex_mem_parentBlock`,
  `PaperLib.SimpleGraph.IsBlockGraph.dist_parentBlock_add_two`,
  `PaperLib.SimpleGraph.isParentDominatedBlockGraph_iff_parentBlock`.
- **Rooted vertex partition and clique partition**:
  `PaperLib.SimpleGraph.Connected.mem_root_sdiff_or_existsUnique_block_sdiff`,
  `PaperLib.SimpleGraph.Connected.rootVertexPartitionEquiv`,
  `PaperLib.SimpleGraph.Connected.card_eq_ncard_root_add_sum_block`,
  `PaperLib.SimpleGraph.IsBlockGraph.encard_le_of_mem_sdiff_of_isAncestor`,
  `PaperLib.SimpleGraph.IsBlockGraph.ncard_le_of_mem_sdiff_of_isAncestor`,
  `PaperLib.SimpleGraph.IsDominatingRoot.encard_le_of_mem_sdiff`,
  `PaperLib.SimpleGraph.IsDominatingRoot.ncard_le_of_mem_sdiff`,
  `PaperLib.SimpleGraph.IsParentDominatedBlockGraph.exists_root_vertex_partition`,
  `PaperLib.SimpleGraph.IsNClique.existsUnique_block`,
  `PaperLib.SimpleGraph.existsUnique_block_of_mem_cliqueFinset`,
  `PaperLib.SimpleGraph.card_cliqueFinset_eq_sum_block`.
- **Concrete witnesses**:
  `PaperLib.SimpleGraph.isParentDominatedBlockGraph_twoTriangleCactus`,
  `PaperLib.SimpleGraph.bridgeTrianglesGraph`,
  `PaperLib.SimpleGraph.isBlockGraph_bridgeTrianglesGraph`,
  `PaperLib.SimpleGraph.not_isParentDominatedBlockGraph_bridgeTrianglesGraph`.

## References

- A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*, SIAM Monographs on
  Discrete Mathematics and Applications, SIAM, Philadelphia, PA, 1999,
  `doi:10.1137/1.9780898719796`.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer, Berlin,
  2017, `doi:10.1007/978-3-662-53622-3`.
- F. Gavril, "The intersection graphs of subtrees in trees are exactly the chordal graphs,"
  *J. Combin. Theory Ser. B* **16** (1974), no. 1, 47–56,
  `doi:10.1016/0095-8956(74)90094-x`.
- F. Harary, "A characterization of block-graphs," *Canad. Math. Bull.* **6** (1963), no. 1,
  1–6, `doi:10.4153/cmb-1963-001-x`.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

section BasicDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is a **parent-dominated block graph** if it is a block graph whose
block--cut incidence tree admits a root block `B₀` such that every block `B` satisfies
`B.1.encard ≤ B₀.1.encard` and whenever a block `B'` is an ancestor of a block `B` in the
block--cut tree rooted at `B₀`, one has `B.1.encard ≤ B'.1.encard`. -/
@[expose]
def IsParentDominatedBlockGraph (G : SimpleGraph V) : Prop :=
  IsBlockGraph G ∧
    ∃ (hT : G.blockCutGraph.IsTree) (B₀ : G.BlockVertex),
      (∀ B : G.BlockVertex, B.1.encard ≤ B₀.1.encard) ∧
        ∀ B B' : G.BlockVertex,
          hT.IsAncestor (.inl B₀) (.inl B') (.inl B) → B.1.encard ≤ B'.1.encard

/-- A block `B₀` of a block graph `G` is a **dominating root** if in the block--cut tree rooted
at `B₀`, every block `B` satisfies `B.1.encard ≤ B₀.1.encard` and every ancestor block `B'` of `B`
satisfies `B.1.encard ≤ B'.1.encard`. -/
@[expose]
def IsDominatingRoot (G : SimpleGraph V) (B₀ : G.BlockVertex) : Prop :=
  IsBlockGraph G ∧
    ∃ hT : G.blockCutGraph.IsTree,
      (∀ B : G.BlockVertex, B.1.encard ≤ B₀.1.encard) ∧
        ∀ B B' : G.BlockVertex,
          hT.IsAncestor (.inl B₀) (.inl B') (.inl B) → B.1.encard ≤ B'.1.encard

/-- Definitional expansion of `PaperLib.SimpleGraph.IsParentDominatedBlockGraph`. -/
theorem isParentDominatedBlockGraph_def (G : SimpleGraph V) :
    IsParentDominatedBlockGraph G =
      (IsBlockGraph G ∧
        ∃ (hT : G.blockCutGraph.IsTree) (B₀ : G.BlockVertex),
          (∀ B : G.BlockVertex, B.1.encard ≤ B₀.1.encard) ∧
            ∀ B B' : G.BlockVertex,
              hT.IsAncestor (.inl B₀) (.inl B') (.inl B) → B.1.encard ≤ B'.1.encard) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsParentDominatedBlockGraph`. -/
@[grind =]
theorem isParentDominatedBlockGraph_iff :
    IsParentDominatedBlockGraph G ↔
      IsBlockGraph G ∧
        ∃ (hT : G.blockCutGraph.IsTree) (B₀ : G.BlockVertex),
          (∀ B : G.BlockVertex, B.1.encard ≤ B₀.1.encard) ∧
            ∀ B B' : G.BlockVertex,
              hT.IsAncestor (.inl B₀) (.inl B') (.inl B) → B.1.encard ≤ B'.1.encard :=
  Iff.rfl

/-- Every parent-dominated block graph is a block graph. -/
theorem IsParentDominatedBlockGraph.isBlockGraph (hG : IsParentDominatedBlockGraph G) :
    IsBlockGraph G :=
  hG.1

/-- Every parent-dominated block graph is connected. -/
theorem IsParentDominatedBlockGraph.connected (hG : IsParentDominatedBlockGraph G) :
    G.Connected :=
  hG.1.connected

/-- A graph is a parent-dominated block graph if and only if it admits a dominating root. -/
theorem isParentDominatedBlockGraph_iff_exists_isDominatingRoot :
    IsParentDominatedBlockGraph G ↔ ∃ B₀ : G.BlockVertex, IsDominatingRoot G B₀ := by
  simp only [isParentDominatedBlockGraph_iff, IsDominatingRoot]
  tauto

/-- Every dominating root witnesses that the underlying graph is a parent-dominated block graph. -/
theorem IsDominatingRoot.isParentDominatedBlockGraph {B₀ : G.BlockVertex}
    (hDom : IsDominatingRoot G B₀) : IsParentDominatedBlockGraph G :=
  isParentDominatedBlockGraph_iff_exists_isDominatingRoot.mpr ⟨B₀, hDom⟩

/-- The underlying graph of a dominating root is a block graph. -/
theorem IsDominatingRoot.isBlockGraph {B₀ : G.BlockVertex} (hDom : IsDominatingRoot G B₀) :
    IsBlockGraph G :=
  hDom.1

/-- A graph isomorphism `e : G ≃g H` induces a canonical isomorphism between `G.blockCutGraph`
and `H.blockCutGraph`. -/
@[expose]
def Iso.blockCutGraph (e : G ≃g H) : G.blockCutGraph ≃g H.blockCutGraph where
  toFun
    | .inl B => .inl ⟨e '' B.1, (e.isBlock_image_iff (B := B.1)).mpr B.2⟩
    | .inr v => .inr ⟨e v.1, (e.isCutVertex_iff (v := v.1)).mpr v.2⟩
  invFun
    | .inl C => .inl ⟨e.symm '' C.1, (e.symm.isBlock_image_iff (B := C.1)).mpr C.2⟩
    | .inr w => .inr ⟨e.symm w.1, (e.symm.isCutVertex_iff (v := w.1)).mpr w.2⟩
  left_inv x := by
    rcases x with B | v
    · simp only [Sum.inl.injEq, Subtype.ext_iff]
      ext a
      simp
    · simp
  right_inv y := by
    rcases y with C | w
    · simp only [Sum.inl.injEq, Subtype.ext_iff]
      ext b
      simp
    · simp
  map_rel_iff' {x y} := by
    rcases x with B | v <;> rcases y with C | w
    · simp
    · simp [e.injective.mem_set_image]
    · simp [e.injective.mem_set_image]
    · simp

@[simp]
theorem Iso.blockCutGraph_apply_inl (e : G ≃g H) (B : G.BlockVertex) :
    Iso.blockCutGraph e (.inl B) = .inl ⟨e '' B.1, (e.isBlock_image_iff (B := B.1)).mpr B.2⟩ :=
  rfl

@[simp]
theorem Iso.blockCutGraph_apply_inr (e : G ≃g H) (v : G.CutVertex) :
    Iso.blockCutGraph e (.inr v) = .inr ⟨e v.1, (e.isCutVertex_iff (v := v.1)).mpr v.2⟩ :=
  rfl

private lemma isAncestor_map_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (hT : G₁.IsTree) (o u v : V₁) :
    (φ.isTree_iff.mp hT).IsAncestor (φ o) (φ u) (φ v) ↔ hT.IsAncestor o u v := by
  rw [_root_.SimpleGraph.IsTree.isAncestor_def, _root_.SimpleGraph.IsTree.isAncestor_def]
  have hpath : ((hT.uniquePath o v).map φ.toHom).IsPath :=
    (hT.uniquePath_isPath o v).map φ.injective
  have heq : (hT.uniquePath o v).map φ.toHom = (φ.isTree_iff.mp hT).uniquePath (φ o) (φ v) :=
    (φ.isTree_iff.mp hT).uniquePath_eq_of_isPath hpath
  rw [← heq, Walk.support_map, List.mem_map]
  exact ⟨fun ⟨y, hy, hyu⟩ ↦ φ.injective hyu ▸ hy, fun hu ↦ ⟨u, hu, rfl⟩⟩

private lemma isParentDominatedBlockGraph_of_iso (e : G ≃g H)
    (hG : IsParentDominatedBlockGraph G) : IsParentDominatedBlockGraph H := by
  refine ⟨(Iso.isBlockGraph_iff e).mpr hG.1, ?_⟩
  obtain ⟨hT, B₀, hmax, hanc⟩ := hG.2
  let φ := Iso.blockCutGraph e
  let B₀' : H.BlockVertex := ⟨e '' B₀.1, (e.isBlock_image_iff (B := B₀.1)).mpr B₀.2⟩
  refine ⟨φ.isTree_iff.mp hT, B₀', fun C ↦ ?_, fun C C' hC ↦ ?_⟩
  · let B : G.BlockVertex := ⟨e.symm '' C.1, (e.symm.isBlock_image_iff (B := C.1)).mpr C.2⟩
    have h1 : C.1.encard = B.1.encard :=
      (e.symm.injective.encard_image C.1).symm
    have h2 : B₀'.1.encard = B₀.1.encard :=
      e.injective.encard_image B₀.1
    rw [h1, h2]
    exact hmax B
  · let B : G.BlockVertex := ⟨e.symm '' C.1, (e.symm.isBlock_image_iff (B := C.1)).mpr C.2⟩
    let B' : G.BlockVertex := ⟨e.symm '' C'.1, (e.symm.isBlock_image_iff (B := C'.1)).mpr C'.2⟩
    have hCeq : φ (.inl B) = .inl C := by
      simp only [φ, Iso.blockCutGraph_apply_inl, Sum.inl.injEq, Subtype.ext_iff]
      ext w
      simp [B]
    have hCeq' : φ (.inl B') = .inl C' := by
      simp only [φ, Iso.blockCutGraph_apply_inl, Sum.inl.injEq, Subtype.ext_iff]
      ext w
      simp [B']
    have hB₀eq : φ (.inl B₀) = .inl B₀' := rfl
    rw [← hB₀eq, ← hCeq', ← hCeq, isAncestor_map_iff φ hT (.inl B₀) (.inl B') (.inl B)] at hC
    have h1 : C.1.encard = B.1.encard :=
      (e.symm.injective.encard_image C.1).symm
    have h2 : C'.1.encard = B'.1.encard :=
      (e.symm.injective.encard_image C'.1).symm
    rw [h1, h2]
    exact hanc B B' hC

/-- Being a parent-dominated block graph is invariant under graph isomorphism. -/
theorem Iso.isParentDominatedBlockGraph_iff (e : G ≃g H) :
    IsParentDominatedBlockGraph H ↔ IsParentDominatedBlockGraph G :=
  ⟨isParentDominatedBlockGraph_of_iso e.symm, isParentDominatedBlockGraph_of_iso e⟩

/-- Every nonempty complete graph is a parent-dominated block graph. -/
theorem isParentDominatedBlockGraph_completeGraph [Nonempty V] :
    IsParentDominatedBlockGraph (completeGraph V) := by
  refine ⟨isBlockGraph_completeGraph, ?_⟩
  have hT : (completeGraph V).blockCutGraph.IsTree :=
    blockCutGraph_isTree_iff.mpr connected_top
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨B₀s, hB₀, _⟩ := (completeGraph V).exists_isBlock_mem v
  let B₀ : (completeGraph V).BlockVertex := ⟨B₀s, hB₀⟩
  have hcard : ∀ B : (completeGraph V).BlockVertex, B.1.encard = B₀.1.encard := fun B ↦ by
    rw [isBlock_completeGraph_iff.mp B.2, isBlock_completeGraph_iff.mp B₀.2]
  exact ⟨hT, B₀, fun B ↦ le_of_eq (hcard B),
    fun B B' _ ↦ le_of_eq ((hcard B).trans (hcard B').symm)⟩

/-- Every tree is a parent-dominated block graph. -/
theorem IsTree.isParentDominatedBlockGraph (hT : G.IsTree) :
    IsParentDominatedBlockGraph G := by
  refine ⟨IsTree.isBlockGraph hT, ?_⟩
  have hBT : G.blockCutGraph.IsTree := blockCutGraph_isTree_iff.mpr hT.connected
  obtain ⟨v⟩ := hT.connected.nonempty
  obtain ⟨B₀s, hB₀, _⟩ := G.exists_isBlock_mem v
  let B₀ : G.BlockVertex := ⟨B₀s, hB₀⟩
  have hcard_all : ∀ B : G.BlockVertex, B.1.encard = B₀.1.encard := by
    by_cases hnt : Nontrivial V
    · have h2 : ∀ B : G.BlockVertex, B.1.encard = 2 := fun B ↦ by
        obtain ⟨x, y, hadj, heq⟩ :=
          hT.isAcyclic.exists_adj_pair_of_isBlock B.2 (B.2.nontrivial_of_connected hT.connected)
        rw [heq, Set.encard_pair hadj.ne]
      exact fun B ↦ (h2 B).trans (h2 B₀).symm
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have h1 : ∀ B : G.BlockVertex, B.1.encard = 1 := fun B ↦
        le_antisymm (Set.encard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton)
          (Order.one_le_iff_pos.mpr (Set.encard_pos.mpr B.2.nonempty))
      exact fun B ↦ (h1 B).trans (h1 B₀).symm
  exact ⟨hBT, B₀, fun B ↦ le_of_eq (hcard_all B),
    fun B B' _ ↦ le_of_eq ((hcard_all B).trans (hcard_all B').symm)⟩

end BasicDefs

section RootedBlockTree

variable {V : Type*} {G : SimpleGraph V}

/-- For a connected graph `G`, a root block `B₀`, and any block `B ≠ B₀`, the unique cut
vertex of `G` that is the parent of `.inl B` in `(G.blockCutGraph, .inl B₀)`. -/
@[expose]
noncomputable def Connected.rootCutVertex (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) : G.CutVertex :=
  let hT : G.blockCutGraph.IsTree := blockCutGraph_isTree_iff.mpr hConn
  match hp : hT.treeParent (.inl B₀) (.inl B) with
  | .inl C => False.elim ((G.not_blockCutGraph_adj_block_block C B)
      (hp ▸ hT.adj_treeParent (Sum.inl_injective.ne hB)))
  | .inr c => c

/-- For a block graph `G`, a root block `B₀`, and any block `B ≠ B₀`, the unique cut
vertex of `G` that is the parent of `.inl B` in `(G.blockCutGraph, .inl B₀)`. -/
noncomputable abbrev IsBlockGraph.rootCutVertex (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) : G.CutVertex :=
  Connected.rootCutVertex hBG.connected B₀ B hB

theorem Connected.sum_inr_rootCutVertex (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (.inr (Connected.rootCutVertex hConn B₀ B hB) : G.BlockCutVertex) =
      (blockCutGraph_isTree_iff.mpr hConn).treeParent (.inl B₀) (.inl B) := by
  dsimp [Connected.rootCutVertex]
  split
  · next C hp =>
    exact False.elim ((G.not_blockCutGraph_adj_block_block C B)
      (hp ▸ (blockCutGraph_isTree_iff.mpr hConn).adj_treeParent (Sum.inl_injective.ne hB)))
  · next c hp => exact hp.symm

theorem Connected.isChild_rootCutVertex (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (blockCutGraph_isTree_iff.mpr hConn).IsChild
      (.inl B₀) (.inr (Connected.rootCutVertex hConn B₀ B hB)) (.inl B) := by
  rw [Connected.sum_inr_rootCutVertex hConn B₀ B hB]
  exact (blockCutGraph_isTree_iff.mpr hConn).isChild_treeParent (Sum.inl_injective.ne hB)

theorem Connected.rootCutVertex_eq_iff (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) (c : G.CutVertex) :
    Connected.rootCutVertex hConn B₀ B hB = c ↔
      (blockCutGraph_isTree_iff.mpr hConn).IsChild (.inl B₀) (.inr c) (.inl B) := by
  rw [← Sum.inr.injEq, Connected.sum_inr_rootCutVertex hConn B₀ B hB,
    (blockCutGraph_isTree_iff.mpr hConn).treeParent_eq_iff (Sum.inl_injective.ne hB)]

/-- Uniqueness characterization of `Connected.rootCutVertex`. -/
theorem Connected.existsUnique_rootCutVertex (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    ∃! c : G.CutVertex,
      (blockCutGraph_isTree_iff.mpr hConn).IsChild (.inl B₀) (.inr c) (.inl B) :=
  ⟨Connected.rootCutVertex hConn B₀ B hB, Connected.isChild_rootCutVertex hConn B₀ B hB,
    fun c hc ↦ ((Connected.rootCutVertex_eq_iff hConn B₀ B hB c).mpr hc).symm⟩

/-- The parent cut-vertex of a non-root block `B` belongs to `B`. -/
theorem Connected.rootCutVertex_mem (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (Connected.rootCutVertex hConn B₀ B hB : V) ∈ (B : Set V) :=
  (G.blockCutGraph_adj_cutVertex_block _ B).mp (Connected.isChild_rootCutVertex hConn B₀ B hB).adj

/-- The parent cut-vertex of a non-root block `B` in a block graph belongs to `B`. -/
theorem IsBlockGraph.rootCutVertex_mem (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (IsBlockGraph.rootCutVertex hBG B₀ B hB : V) ∈ (B : Set V) :=
  Connected.rootCutVertex_mem hBG.connected B₀ B hB

/-- Uniqueness characterization of `IsBlockGraph.rootCutVertex`. -/
theorem IsBlockGraph.existsUnique_rootCutVertex (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    ∃! c : G.CutVertex,
      (blockCutGraph_isTree_iff.mpr hBG.connected).IsChild (.inl B₀) (.inr c) (.inl B) :=
  Connected.existsUnique_rootCutVertex hBG.connected B₀ B hB

/-- For a block graph `G`, a root block `B₀`, and any block `B ≠ B₀`, the unique block
`B'` that is the parent of `.inr (IsBlockGraph.rootCutVertex hBG B₀ B hB)` in
`(G.blockCutGraph, .inl B₀)`. -/
@[expose]
noncomputable def IsBlockGraph.parentBlock (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) : G.BlockVertex :=
  let hT : G.blockCutGraph.IsTree := blockCutGraph_isTree_iff.mpr hBG.connected
  let c : G.CutVertex := IsBlockGraph.rootCutVertex hBG B₀ B hB
  match hp : hT.treeParent (.inl B₀) (.inr c) with
  | .inl B' => B'
  | .inr w => False.elim ((G.not_blockCutGraph_adj_cutVertex_cutVertex w c)
      (hp ▸ hT.adj_treeParent (by simp)))

theorem IsBlockGraph.sum_inl_parentBlock (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (.inl (IsBlockGraph.parentBlock hBG B₀ B hB) : G.BlockCutVertex) =
      (blockCutGraph_isTree_iff.mpr hBG.connected).treeParent
        (.inl B₀) (.inr (IsBlockGraph.rootCutVertex hBG B₀ B hB)) := by
  dsimp [IsBlockGraph.parentBlock]
  split
  · next B' hp => exact hp.symm
  · next w hp =>
    exact False.elim ((G.not_blockCutGraph_adj_cutVertex_cutVertex w
      (IsBlockGraph.rootCutVertex hBG B₀ B hB))
      (hp ▸ (blockCutGraph_isTree_iff.mpr hBG.connected).adj_treeParent (by simp)))

theorem IsBlockGraph.isChild_parentBlock (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (blockCutGraph_isTree_iff.mpr hBG.connected).IsChild
      (.inl B₀) (.inl (IsBlockGraph.parentBlock hBG B₀ B hB))
      (.inr (IsBlockGraph.rootCutVertex hBG B₀ B hB)) := by
  rw [IsBlockGraph.sum_inl_parentBlock hBG B₀ B hB]
  exact (blockCutGraph_isTree_iff.mpr hBG.connected).isChild_treeParent (by simp)

theorem IsBlockGraph.parentBlock_eq_iff (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) (B' : G.BlockVertex) :
    IsBlockGraph.parentBlock hBG B₀ B hB = B' ↔
      (blockCutGraph_isTree_iff.mpr hBG.connected).IsChild
        (.inl B₀) (.inl B') (.inr (IsBlockGraph.rootCutVertex hBG B₀ B hB)) := by
  rw [← Sum.inl.injEq, IsBlockGraph.sum_inl_parentBlock hBG B₀ B hB,
    (blockCutGraph_isTree_iff.mpr hBG.connected).treeParent_eq_iff (by simp)]

/-- Uniqueness characterization of `IsBlockGraph.parentBlock`. -/
theorem IsBlockGraph.existsUnique_parentBlock (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    ∃! B' : G.BlockVertex,
      (blockCutGraph_isTree_iff.mpr hBG.connected).IsChild
        (.inl B₀) (.inl B') (.inr (IsBlockGraph.rootCutVertex hBG B₀ B hB)) :=
  ⟨IsBlockGraph.parentBlock hBG B₀ B hB, IsBlockGraph.isChild_parentBlock hBG B₀ B hB,
    fun B' hB' ↦ ((IsBlockGraph.parentBlock_eq_iff hBG B₀ B hB B').mpr hB').symm⟩

/-- The shared cut-vertex `IsBlockGraph.rootCutVertex hBG B₀ B hB` belongs to
`IsBlockGraph.parentBlock hBG B₀ B hB`. -/
theorem IsBlockGraph.rootCutVertex_mem_parentBlock (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (IsBlockGraph.rootCutVertex hBG B₀ B hB : V) ∈
      (IsBlockGraph.parentBlock hBG B₀ B hB : Set V) :=
  (G.blockCutGraph_adj_block_cutVertex _ _).mp (IsBlockGraph.isChild_parentBlock hBG B₀ B hB).adj

/-- In `G.blockCutGraph`, the parent block of `B` is at distance `2` closer to `B₀` than `B`. -/
theorem IsBlockGraph.dist_parentBlock_add_two (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    G.blockCutGraph.dist (.inl B₀) (.inl (IsBlockGraph.parentBlock hBG B₀ B hB)) + 2 =
      G.blockCutGraph.dist (.inl B₀) (.inl B) := by
  have hT := blockCutGraph_isTree_iff.mpr hBG.connected
  have h1 : G.blockCutGraph.dist (.inl B₀) (.inl (IsBlockGraph.parentBlock hBG B₀ B hB)) + 1 =
      G.blockCutGraph.dist (.inl B₀) (.inr (IsBlockGraph.rootCutVertex hBG B₀ B hB)) := by
    rw [IsBlockGraph.sum_inl_parentBlock hBG B₀ B hB]
    exact hT.vertexLength_treeParent_add_one (by simp)
  have h2 : G.blockCutGraph.dist (.inl B₀) (.inr (IsBlockGraph.rootCutVertex hBG B₀ B hB)) + 1 =
      G.blockCutGraph.dist (.inl B₀) (.inl B) := by
    rw [Connected.sum_inr_rootCutVertex hBG.connected B₀ B hB]
    exact hT.vertexLength_treeParent_add_one (Sum.inl_injective.ne hB)
  omega

/-- The parent block of `B` is distinct from `B`. -/
theorem IsBlockGraph.parentBlock_ne (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    IsBlockGraph.parentBlock hBG B₀ B hB ≠ B := by
  intro heq
  have hd := IsBlockGraph.dist_parentBlock_add_two hBG B₀ B hB
  rw [heq] at hd
  omega

/-- The parent block of `B` is an ancestor of `B` in `(G.blockCutGraph, .inl B₀)`. -/
theorem IsBlockGraph.isAncestor_parentBlock (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (blockCutGraph_isTree_iff.mpr hBG.connected).IsAncestor
      (.inl B₀) (.inl (IsBlockGraph.parentBlock hBG B₀ B hB)) (.inl B) :=
  (blockCutGraph_isTree_iff.mpr hBG.connected).isAncestor_trans
    (IsBlockGraph.isChild_parentBlock hBG B₀ B hB).isAncestor
    (Connected.isChild_rootCutVertex hBG.connected B₀ B hB).isAncestor

/-- `IsBlockGraph.rootCutVertex hBG B₀ B hB` lies in `B₀` if and only if
`IsBlockGraph.parentBlock hBG B₀ B hB = B₀`. -/
theorem IsBlockGraph.rootCutVertex_mem_root_iff (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (IsBlockGraph.rootCutVertex hBG B₀ B hB : V) ∈ (B₀ : Set V) ↔
      IsBlockGraph.parentBlock hBG B₀ B hB = B₀ := by
  constructor
  · intro hmem
    exact (IsBlockGraph.parentBlock_eq_iff hBG B₀ B hB B₀).mpr
      ⟨(G.blockCutGraph_adj_block_cutVertex B₀ _).mpr hmem,
        (blockCutGraph_isTree_iff.mpr hBG.connected).isAncestor_root _ _⟩
  · intro heq
    have hset : (IsBlockGraph.parentBlock hBG B₀ B hB : Set V) = (B₀ : Set V) :=
      congrArg Subtype.val heq
    rw [← hset]
    exact IsBlockGraph.rootCutVertex_mem_parentBlock hBG B₀ B hB

/-- Whenever `IsBlockGraph.parentBlock hBG B₀ B hB ≠ B₀`, the cut-vertex
`IsBlockGraph.rootCutVertex hBG B₀ B hB` does not lie in `B₀`. -/
theorem IsBlockGraph.notMem_root_of_parentBlock_ne (hBG : IsBlockGraph G)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀)
    (hne : IsBlockGraph.parentBlock hBG B₀ B hB ≠ B₀) :
    (IsBlockGraph.rootCutVertex hBG B₀ B hB : V) ∉ (B₀ : Set V) :=
  mt (IsBlockGraph.rootCutVertex_mem_root_iff hBG B₀ B hB).mp hne

private lemma encard_le_of_forall_parentBlock (hBG : IsBlockGraph G) (B₀ : G.BlockVertex)
    (hpar : ∀ (B : G.BlockVertex) (hB : B ≠ B₀),
      B.1.encard ≤ (IsBlockGraph.parentBlock hBG B₀ B hB).1.encard) :
    ∀ (n : ℕ) (B B' : G.BlockVertex),
      G.blockCutGraph.dist (.inl B₀) (.inl B) ≤ n →
      (blockCutGraph_isTree_iff.mpr hBG.connected).IsAncestor (.inl B₀) (.inl B') (.inl B) →
      B.1.encard ≤ B'.1.encard := by
  intro n
  induction n with
  | zero =>
    intro B B' hdist hanc
    have hT := blockCutGraph_isTree_iff.mpr hBG.connected
    have hBeq : (.inl B : G.BlockCutVertex) = .inl B₀ :=
      (hT.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hdist)).symm
    obtain rfl : B = B₀ := Sum.inl.inj hBeq
    obtain rfl : B' = B := Sum.inl.inj (hT.isAncestor_root_iff.mp hanc)
    exact le_rfl
  | succ n ih =>
    intro B B' hdist hanc
    have hT := blockCutGraph_isTree_iff.mpr hBG.connected
    by_cases hB : B = B₀
    · obtain rfl : B = B₀ := hB
      obtain rfl : B' = B := Sum.inl.inj (hT.isAncestor_root_iff.mp hanc)
      exact le_rfl
    · rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent (Sum.inl_injective.ne hB)] at hanc
      rcases hanc with heq | hanc_cut
      · obtain rfl : B' = B := Sum.inl.inj heq
        exact le_rfl
      · rw [← Connected.sum_inr_rootCutVertex hBG.connected B₀ B hB,
          hT.isAncestor_iff_eq_or_isAncestor_treeParent (by simp)] at hanc_cut
        rcases hanc_cut with heq | hanc_par
        · simp at heq
        · rw [← IsBlockGraph.sum_inl_parentBlock hBG B₀ B hB] at hanc_par
          have hdist_par :
              G.blockCutGraph.dist (.inl B₀) (.inl (IsBlockGraph.parentBlock hBG B₀ B hB)) ≤
                n := by
            have hd := IsBlockGraph.dist_parentBlock_add_two hBG B₀ B hB
            omega
          exact (hpar B hB).trans
            (ih (IsBlockGraph.parentBlock hBG B₀ B hB) B' hdist_par hanc_par)

/-- **Parent-block characterization of parent-dominated block graphs.** A block graph `G`
is parent-dominated if and only if there exists a root block `B₀` such that every block `B`
satisfies `B.1.encard ≤ B₀.1.encard` and every non-root block `B ≠ B₀` satisfies
`B.1.encard ≤ (IsBlockGraph.parentBlock hBG B₀ B hB).1.encard`. -/
theorem isParentDominatedBlockGraph_iff_parentBlock (hBG : IsBlockGraph G) :
    IsParentDominatedBlockGraph G ↔
      ∃ B₀ : G.BlockVertex,
        (∀ B : G.BlockVertex, B.1.encard ≤ B₀.1.encard) ∧
          ∀ (B : G.BlockVertex) (hB : B ≠ B₀),
            B.1.encard ≤ (IsBlockGraph.parentBlock hBG B₀ B hB).1.encard := by
  constructor
  · rintro ⟨-, hT, B₀, hmax, hanc⟩
    exact ⟨B₀, hmax, fun B hB ↦ hanc B (IsBlockGraph.parentBlock hBG B₀ B hB)
      (IsBlockGraph.isAncestor_parentBlock hBG B₀ B hB)⟩
  · rintro ⟨B₀, hmax, hpar⟩
    refine ⟨hBG, blockCutGraph_isTree_iff.mpr hBG.connected, B₀, hmax, fun B B' hanc ↦ ?_⟩
    exact encard_le_of_forall_parentBlock hBG B₀ hpar _ B B' le_rfl hanc

end RootedBlockTree

section FinitePartitions

variable {V : Type*} {G : SimpleGraph V}

/-- Local canonical `Fintype` instance on `G.BlockVertex` when `V` is finite. -/
noncomputable local instance instFintypeBlockVertex [Finite V] : Fintype G.BlockVertex :=
  Fintype.ofFinite _

private lemma rootCutVertex_eq_of_mem_root (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) {v : V} (hvB₀ : v ∈ (B₀ : Set V))
    (hvB : v ∈ (B : Set V)) :
    (Connected.rootCutVertex hConn B₀ B hB : V) = v := by
  have hvcut : G.IsCutVertex v :=
    B₀.2.isCutVertex_of_ne B.2 (Subtype.coe_ne_coe.mpr hB.symm) hvB₀ hvB
  let c : G.CutVertex := ⟨v, hvcut⟩
  have hT := blockCutGraph_isTree_iff.mpr hConn
  have hchild₀ : hT.IsChild (.inl B₀) (.inl B₀) (.inr c) :=
    ⟨(G.blockCutGraph_adj_block_cutVertex B₀ c).2 hvB₀, hT.isAncestor_root _ _⟩
  have hchildB : hT.IsChild (.inl B₀) (.inr c) (.inl B) := by
    rcases (hT.adj_iff_isChild_or_isChild (o := .inl B₀)).mp
        ((G.blockCutGraph_adj_cutVertex_block c B).2 hvB) with h | h
    · exact h
    · exact False.elim (hB (Sum.inl.inj (h.unique_parent hchild₀)))
  exact congrArg Subtype.val ((Connected.rootCutVertex_eq_iff hConn B₀ B hB c).mpr hchildB)

private lemma isChild_of_mem_of_ne_rootCutVertex (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) {v : V} (hvB : v ∈ (B : Set V))
    (hvne : v ≠ (Connected.rootCutVertex hConn B₀ B hB : V))
    {B' : G.BlockVertex} (hvB' : v ∈ (B' : Set V)) (hBB' : B' ≠ B) :
    let hvcut : G.IsCutVertex v :=
      B.2.isCutVertex_of_ne B'.2 (Subtype.coe_ne_coe.mpr hBB'.symm) hvB hvB'
    let c : G.CutVertex := ⟨v, hvcut⟩
    let hT := blockCutGraph_isTree_iff.mpr hConn
    hT.IsChild (.inl B₀) (.inl B) (.inr c) ∧ hT.IsChild (.inl B₀) (.inr c) (.inl B') := by
  intro hvcut c hT
  have hBc : hT.IsChild (.inl B₀) (.inl B) (.inr c) := by
    rcases (hT.adj_iff_isChild_or_isChild (o := .inl B₀)).mp
        ((G.blockCutGraph_adj_block_cutVertex B c).2 hvB) with h | h
    · exact h
    · exfalso
      exact hvne
        (congrArg Subtype.val ((Connected.rootCutVertex_eq_iff hConn B₀ B hB c).mpr h)).symm
  have hcB' : hT.IsChild (.inl B₀) (.inr c) (.inl B') := by
    rcases (hT.adj_iff_isChild_or_isChild (o := .inl B₀)).mp
        ((G.blockCutGraph_adj_cutVertex_block c B').2 hvB') with h | h
    · exact h
    · exfalso
      exact hBB' (Sum.inl.inj (h.unique_parent hBc))
  exact ⟨hBc, hcB'⟩

/-- Disjointness of `(B₀ : Set V) \ {u}` and
`(B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}` for every non-root block `B ≠ B₀`. -/
theorem Connected.disjoint_root_sdiff_block_sdiff (hConn : G.Connected)
    (B₀ : G.BlockVertex) (u : V) (B : G.BlockVertex) (hB : B ≠ B₀) :
    Disjoint ((B₀ : Set V) \ {u})
      ((B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}) := by
  rw [Set.disjoint_left]
  rintro v ⟨hvB₀, -⟩ ⟨hvB, hvne⟩
  exact hvne (rootCutVertex_eq_of_mem_root hConn B₀ B hB hvB₀ hvB).symm

/-- Pairwise disjointness of `(B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}` across
distinct non-root blocks `B ≠ B₀`. -/
theorem Connected.disjoint_block_sdiff_of_ne (hConn : G.Connected)
    (B₀ : G.BlockVertex) {B₁ B₂ : G.BlockVertex} (hB₁ : B₁ ≠ B₀) (hB₂ : B₂ ≠ B₀)
    (hne : B₁ ≠ B₂) :
    Disjoint ((B₁ : Set V) \ {(Connected.rootCutVertex hConn B₀ B₁ hB₁ : V)})
      ((B₂ : Set V) \ {(Connected.rootCutVertex hConn B₀ B₂ hB₂ : V)}) := by
  rw [Set.disjoint_left]
  rintro v ⟨hvB₁, hvne₁⟩ ⟨hvB₂, hvne₂⟩
  obtain ⟨_, hcB₂⟩ := isChild_of_mem_of_ne_rootCutVertex hConn B₀ B₁ hB₁ hvB₁ hvne₁ hvB₂ hne.symm
  exact hvne₂
    (congrArg Subtype.val ((Connected.rootCutVertex_eq_iff hConn B₀ B₂ hB₂ _).mpr hcB₂)).symm

/-- Every vertex outside `B₀` lies in `(B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}`
for a unique non-root block `B ≠ B₀`. -/
theorem Connected.existsUnique_block_sdiff_of_notMem_root (hConn : G.Connected)
    (B₀ : G.BlockVertex) {v : V} (hvB₀ : v ∉ (B₀ : Set V)) :
    ∃! B : G.BlockVertex,
      ∃ hB : B ≠ B₀, v ∈ (B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)} := by
  have hex : ∃ B : G.BlockVertex,
      ∃ hB : B ≠ B₀, v ∈ (B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)} := by
    by_cases hvcut : G.IsCutVertex v
    · let c : G.CutVertex := ⟨v, hvcut⟩
      have hT := blockCutGraph_isTree_iff.mpr hConn
      cases hp : hT.treeParent (.inl B₀) (.inr c) with
      | inr w =>
        exact False.elim ((G.not_blockCutGraph_adj_cutVertex_cutVertex w c)
          (hp ▸ hT.adj_treeParent (by simp)))
      | inl B =>
        have hchild : hT.IsChild (.inl B₀) (.inl B) (.inr c) :=
          (hT.treeParent_eq_iff (by simp)).mp hp
        have hvB : v ∈ (B : Set V) :=
          (G.blockCutGraph_adj_block_cutVertex B c).mp hchild.adj
        have hB : B ≠ B₀ := fun heq ↦ hvB₀ (heq ▸ hvB)
        refine ⟨B, hB, hvB, fun heq ↦ ?_⟩
        have hceq : Connected.rootCutVertex hConn B₀ B hB = c := Subtype.ext heq.symm
        have hchild' : hT.IsChild (.inl B₀) (.inr c) (.inl B) :=
          (Connected.rootCutVertex_eq_iff hConn B₀ B hB c).mp hceq
        have hl1 := hchild.vertexLength_eq
        have hl2 := hchild'.vertexLength_eq
        omega
    · obtain ⟨Bs, hBs, hvBs⟩ := G.exists_isBlock_mem v
      let B : G.BlockVertex := ⟨Bs, hBs⟩
      have hB : B ≠ B₀ := fun heq ↦ hvB₀ (heq ▸ hvBs)
      refine ⟨B, hB, hvBs, fun heq ↦ hvcut ?_⟩
      rw [heq]
      exact (Connected.rootCutVertex hConn B₀ B hB).2
  obtain ⟨B, hB, hvB⟩ := hex
  refine ⟨B, ⟨hB, hvB⟩, fun B' ⟨hB', hvB'⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp
    (Connected.disjoint_block_sdiff_of_ne hConn B₀ hB' hB hne) hvB' hvB

/-- **Rooted vertex partition around `B₀`.** For a connected graph `G`, a root block `B₀`, and
`u ∈ B₀`, every vertex `v ≠ u` lies either in `(B₀ : Set V) \ {u}` or in
`(B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}` for a unique block `B ≠ B₀`, and
these two cases are mutually exclusive. -/
theorem Connected.mem_root_sdiff_or_existsUnique_block_sdiff
    (hConn : G.Connected) (B₀ : G.BlockVertex) (u : V) {v : V} (hv : v ≠ u) :
    (v ∈ (B₀ : Set V) \ {u} ∧
        ∀ (B : G.BlockVertex) (hB : B ≠ B₀),
          v ∉ (B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}) ∨
      (v ∉ (B₀ : Set V) \ {u} ∧
        ∃! B : G.BlockVertex,
          ∃ hB : B ≠ B₀, v ∈ (B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}) := by
  by_cases hvB₀ : v ∈ (B₀ : Set V)
  · refine Or.inl ⟨⟨hvB₀, hv⟩, fun B hB hmem ↦ ?_⟩
    exact Set.disjoint_left.mp
      (Connected.disjoint_root_sdiff_block_sdiff hConn B₀ u B hB) ⟨hvB₀, hv⟩ hmem
  · refine Or.inr
      ⟨fun h ↦ hvB₀ h.1, Connected.existsUnique_block_sdiff_of_notMem_root hConn B₀ hvB₀⟩

/-- A vertex in `(B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}` for `B ≠ B₀` does
not lie in `B₀`. -/
theorem Connected.notMem_root_of_mem_block_sdiff (hConn : G.Connected)
    (B₀ B : G.BlockVertex) (hB : B ≠ B₀) {v : V}
    (hv : v ∈ (B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}) :
    v ∉ (B₀ : Set V) := fun hvB₀ ↦
  hv.2 (rootCutVertex_eq_of_mem_root hConn B₀ B hB hvB₀ hv.1).symm

/-- Canonical bijection partitioning `{v : V // v ≠ u}` into `(B₀ : Set V) \ {u}` together with
the disjoint union of `(B : Set V) \ {(Connected.rootCutVertex hConn B₀ B hB : V)}` over
`B ≠ B₀`. -/
@[expose]
noncomputable def Connected.rootVertexPartitionEquiv
    (hConn : G.Connected) (B₀ : G.BlockVertex) {u : V} (hu : u ∈ (B₀ : Set V)) :
    {v : V // v ≠ u} ≃
      {v : V // v ∈ (B₀ : Set V) \ {u}} ⊕
        Σ B : {B : G.BlockVertex // B ≠ B₀},
          {v : V // v ∈ (B.1 : Set V) \ {(Connected.rootCutVertex hConn B₀ B.1 B.2 : V)}} := by
  classical
  refine
    { toFun := fun ⟨v, hv⟩ ↦
        if hvB₀ : v ∈ (B₀ : Set V) then
          .inl ⟨v, hvB₀, hv⟩
        else
          let hex := Connected.existsUnique_block_sdiff_of_notMem_root hConn B₀ hvB₀
          .inr ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1.1⟩,
            ⟨v, (Classical.choose_spec hex).1.2⟩⟩
      invFun
        | .inl ⟨v, hv⟩ => ⟨v, hv.2⟩
        | .inr ⟨⟨B, hB⟩, ⟨v, hv⟩⟩ => ⟨v, fun hvu ↦
            Connected.notMem_root_of_mem_block_sdiff hConn B₀ B hB hv (hvu ▸ hu)⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩ | ⟨⟨B, hB⟩, ⟨v, hv⟩⟩
        · dsimp only
          split_ifs with hvB₀'
          · rfl
          · exact False.elim (hvB₀' hv.1)
        · have hvB₀ : v ∉ (B₀ : Set V) :=
            Connected.notMem_root_of_mem_block_sdiff hConn B₀ B hB hv
          dsimp only
          split_ifs
          have hex := Connected.existsUnique_block_sdiff_of_notMem_root hConn B₀ hvB₀
          have hsigma : ∀ {B₁ B₂ : G.BlockVertex} (hB₁ : B₁ ≠ B₀) (hB₂ : B₂ ≠ B₀)
              (h1 : v ∈ (B₁ : Set V) \ {(Connected.rootCutVertex hConn B₀ B₁ hB₁ : V)})
              (h2 : v ∈ (B₂ : Set V) \ {(Connected.rootCutVertex hConn B₀ B₂ hB₂ : V)}),
              B₁ = B₂ →
                (⟨⟨B₁, hB₁⟩, ⟨v, h1⟩⟩ :
                  Σ B' : {B' : G.BlockVertex // B' ≠ B₀},
                    {w : V // w ∈ (B'.1 : Set V) \
                      {(Connected.rootCutVertex hConn B₀ B'.1 B'.2 : V)}}) =
                  ⟨⟨B₂, hB₂⟩, ⟨v, h2⟩⟩ := fun hB₁ hB₂ h1 h2 heq ↦ by
            subst heq
            rfl
          exact congrArg Sum.inr
            (hsigma (Classical.choose_spec hex).1.1 hB (Classical.choose_spec hex).1.2 hv
              ((Classical.choose_spec hex).2 B ⟨hB, hv⟩).symm) }

/-- Vertex-count decomposition of a finite connected graph around a root block `B₀`:
`Fintype.card V = B₀.1.ncard + ∑ B : {B : G.BlockVertex // B ≠ B₀}, (B.1.1.ncard - 1)`. -/
theorem Connected.card_eq_ncard_root_add_sum_block [Fintype V]
    (hConn : G.Connected) (B₀ : G.BlockVertex) {u : V} (hu : u ∈ (B₀ : Set V)) :
    Fintype.card V =
      B₀.1.ncard + ∑ B : {B : G.BlockVertex // B ≠ B₀}, (B.1.1.ncard - 1) := by
  classical
  have heqv := Connected.rootVertexPartitionEquiv hConn B₀ hu
  have hcard_ne : Fintype.card {v : V // v ≠ u} = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hcard_root : Fintype.card {v : V // v ∈ (B₀ : Set V) \ {u}} = B₀.1.ncard - 1 := by
    rw [Fintype.card_of_subtype (B₀.1.toFinset.erase u) (fun x ↦ by simp [and_comm]),
      Finset.card_erase_of_mem (Set.mem_toFinset.mpr hu), Set.ncard_eq_toFinset_card']
  have hcard_block : ∀ B : {B : G.BlockVertex // B ≠ B₀},
      Fintype.card {v : V // v ∈ (B.1 : Set V) \
        {(Connected.rootCutVertex hConn B₀ B.1 B.2 : V)}} =
        B.1.1.ncard - 1 := fun B ↦ by
    rw [Fintype.card_of_subtype
        (B.1.1.toFinset.erase (Connected.rootCutVertex hConn B₀ B.1 B.2 : V))
        (fun x ↦ by simp [and_comm]),
      Finset.card_erase_of_mem
        (Set.mem_toFinset.mpr (Connected.rootCutVertex_mem hConn B₀ B.1 B.2)),
      Set.ncard_eq_toFinset_card']
  have hsum := Fintype.card_congr heqv
  rw [hcard_ne, Fintype.card_sum, hcard_root, Fintype.card_sigma] at hsum
  simp_rw [hcard_block] at hsum
  have hpos_card : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hpos_root : 0 < B₀.1.ncard := (Set.ncard_pos (Set.toFinite B₀.1)).mpr ⟨u, hu⟩
  omega

/-- Ancestor-dominance inequality for vertices away from `rootCutVertex`: if `B₀` is an
ancestor-dominating root block, `B ≠ B₀`, and `v ∈ B \ {rootCutVertex B₀ B hB}`, then every
block `B'` containing `v` satisfies `B'.1.encard ≤ B.1.encard`. -/
theorem IsBlockGraph.encard_le_of_mem_sdiff_of_isAncestor (hBG : IsBlockGraph G)
    (hT : G.blockCutGraph.IsTree) (B₀ : G.BlockVertex)
    (hAnc : ∀ X Y : G.BlockVertex,
      hT.IsAncestor (.inl B₀) (.inl Y) (.inl X) → X.1.encard ≤ Y.1.encard)
    {B : G.BlockVertex} (hB : B ≠ B₀) {v : V}
    (hv : v ∈ (B : Set V) \ {(IsBlockGraph.rootCutVertex hBG B₀ B hB : V)})
    {B' : G.BlockVertex} (hvB' : v ∈ (B' : Set V)) :
    B'.1.encard ≤ B.1.encard := by
  by_cases hBB' : B' = B
  · subst hBB'
    exact le_rfl
  · obtain ⟨hBc, hcB'⟩ :=
      isChild_of_mem_of_ne_rootCutVertex hBG.connected B₀ B hB hv.1 hv.2 hvB' hBB'
    have hT_eq : blockCutGraph_isTree_iff.mpr hBG.connected = hT := Subsingleton.elim _ _
    rw [hT_eq] at hBc hcB'
    exact hAnc B' B (hT.isAncestor_trans hBc.isAncestor hcB'.isAncestor)

/-- Finite-graph `Set.ncard` ancestor-dominance inequality for vertices away from
`rootCutVertex`: if `B₀` is an ancestor-dominating root block, `B ≠ B₀`, and
`v ∈ B \ {rootCutVertex B₀ B hB}`, then every block `B'` containing `v` satisfies
`B'.1.ncard ≤ B.1.ncard`. -/
theorem IsBlockGraph.ncard_le_of_mem_sdiff_of_isAncestor [Finite V] (hBG : IsBlockGraph G)
    (hT : G.blockCutGraph.IsTree) (B₀ : G.BlockVertex)
    (hAnc : ∀ X Y : G.BlockVertex,
      hT.IsAncestor (.inl B₀) (.inl Y) (.inl X) → X.1.encard ≤ Y.1.encard)
    {B : G.BlockVertex} (hB : B ≠ B₀) {v : V}
    (hv : v ∈ (B : Set V) \ {(IsBlockGraph.rootCutVertex hBG B₀ B hB : V)})
    {B' : G.BlockVertex} (hvB' : v ∈ (B' : Set V)) :
    B'.1.ncard ≤ B.1.ncard := by
  rw [← ENat.natCast_le_natCast, (Set.toFinite B'.1).cast_ncard_eq,
    (Set.toFinite B.1).cast_ncard_eq]
  exact IsBlockGraph.encard_le_of_mem_sdiff_of_isAncestor hBG hT B₀ hAnc hB hv hvB'

/-- In a block graph with dominating root `B₀`, for every block `B ≠ B₀` and every vertex
`v ∈ (B : Set V) \ {(IsBlockGraph.rootCutVertex hDom.isBlockGraph B₀ B hB : V)}`, every block `B'`
containing `v` satisfies `B'.1.encard ≤ B.1.encard`. -/
theorem IsDominatingRoot.encard_le_of_mem_sdiff {B₀ : G.BlockVertex}
    (hDom : IsDominatingRoot G B₀) {B : G.BlockVertex} (hB : B ≠ B₀) {v : V}
    (hv : v ∈ (B : Set V) \ {(IsBlockGraph.rootCutVertex hDom.isBlockGraph B₀ B hB : V)})
    {B' : G.BlockVertex} (hvB' : v ∈ (B' : Set V)) :
    B'.1.encard ≤ B.1.encard := by
  obtain ⟨hBG, hT, _, hAnc⟩ := hDom
  exact IsBlockGraph.encard_le_of_mem_sdiff_of_isAncestor hBG hT B₀ hAnc hB hv hvB'

/-- In a finite block graph with dominating root `B₀`, for every block `B ≠ B₀` and every vertex
`v ∈ (B : Set V) \ {(IsBlockGraph.rootCutVertex hDom.isBlockGraph B₀ B hB : V)}`, every block `B'`
containing `v` satisfies `B'.1.ncard ≤ B.1.ncard`. -/
theorem IsDominatingRoot.ncard_le_of_mem_sdiff [Finite V] {B₀ : G.BlockVertex}
    (hDom : IsDominatingRoot G B₀) {B : G.BlockVertex} (hB : B ≠ B₀) {v : V}
    (hv : v ∈ (B : Set V) \ {(IsBlockGraph.rootCutVertex hDom.isBlockGraph B₀ B hB : V)})
    {B' : G.BlockVertex} (hvB' : v ∈ (B' : Set V)) :
    B'.1.ncard ≤ B.1.ncard := by
  obtain ⟨hBG, hT, _, hAnc⟩ := hDom
  exact IsBlockGraph.ncard_le_of_mem_sdiff_of_isAncestor hBG hT B₀ hAnc hB hv hvB'

/-- Every finite parent-dominated block graph admits a root block `B₀` of maximum order such
that for every `B ≠ B₀` and every `v ∈ (B : Set V) \ {(rootCutVertex ... : V)}`, every block
`B'` containing `v` satisfies `B'.1.ncard ≤ B.1.ncard`. -/
theorem IsParentDominatedBlockGraph.exists_root_vertex_partition [Finite V]
    (hPD : IsParentDominatedBlockGraph G) :
    ∃ B₀ : G.BlockVertex,
      (∀ B : G.BlockVertex, B.1.ncard ≤ B₀.1.ncard) ∧
        ∀ (B : G.BlockVertex) (hB : B ≠ B₀) {v : V},
          v ∈ (B : Set V) \ {(IsBlockGraph.rootCutVertex hPD.isBlockGraph B₀ B hB : V)} →
            ∀ B' : G.BlockVertex, v ∈ (B' : Set V) → B'.1.ncard ≤ B.1.ncard := by
  obtain ⟨hBG, hT, B₀, hmax, hAnc⟩ := hPD
  refine ⟨B₀, fun B ↦ ?_, fun B hB v hv B' hvB' ↦
    IsBlockGraph.ncard_le_of_mem_sdiff_of_isAncestor hBG hT B₀ hAnc hB hv hvB'⟩
  rw [← ENat.natCast_le_natCast, (Set.toFinite B.1).cast_ncard_eq,
    (Set.toFinite B₀.1).cast_ncard_eq]
  exact hmax B

/-- Every clique of cardinality `s ≥ 2` in a simple graph is contained in a unique block. -/
theorem IsNClique.existsUnique_block {s : ℕ} (hs : 2 ≤ s) {S : Finset V}
    (hS : G.IsNClique s S) :
    ∃! B : G.BlockVertex, (S : Set V) ⊆ (B : Set V) := by
  have hcard : S.card = s := hS.card_eq
  have hne : (S : Set V).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  let _ : Nonempty ↑(S : Set V) := ⟨⟨hne.some, hne.some_mem⟩⟩
  have hconn : (G.induce (S : Set V)).Connected := by
    refine Connected.mk fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; rfl
    · exact Adj.reachable (hS.1 x.2 y.2 (Subtype.coe_ne_coe.mpr hxy))
  have hcut : ∀ x : ↑(S : Set V), ¬(G.induce (S : Set V)).IsCutVertex x := by
    rw [G.induce_eq_top.mpr hS.1]
    exact not_isCutVertex_completeGraph
  obtain ⟨Bs, hBs, hSBs⟩ := exists_isBlock_superset hconn hcut
  let B : G.BlockVertex := ⟨Bs, hBs⟩
  refine ⟨B, hSBs, fun B' hSB' ↦ Subtype.ext ?_⟩
  have hnt : (S : Set V).Nontrivial :=
    Finset.one_lt_card_iff_nontrivial.mp (by omega : 1 < S.card)
  exact B'.2.eq_of_inter_nontrivial B.2 (hnt.mono (Set.subset_inter hSB' hSBs))

/-- Every `S ∈ G.cliqueFinset s` (`2 ≤ s`) is contained in a unique block `B : G.BlockVertex`. -/
theorem existsUnique_block_of_mem_cliqueFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {s : ℕ} (hs : 2 ≤ s) {S : Finset V} (hS : S ∈ G.cliqueFinset s) :
    ∃! B : G.BlockVertex, (S : Set V) ⊆ (B : Set V) :=
  IsNClique.existsUnique_block hs (mem_cliqueFinset_iff.mp hS)

/-- **Clique partition of block graphs.** In a finite block graph `G`, for every `s ≥ 2`, the
number of `s`-cliques equals `∑ B : G.BlockVertex, Nat.choose B.1.ncard s`. -/
theorem card_cliqueFinset_eq_sum_block [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {s : ℕ} (hs : 2 ≤ s) (hBG : IsBlockGraph G) :
    #(G.cliqueFinset s) = ∑ B : G.BlockVertex, Nat.choose B.1.ncard s := by
  classical
  let f : G.BlockVertex → Finset (Finset V) := fun B ↦ (B.1.toFinset).powersetCard s
  have hdisj : ((Finset.univ : Finset G.BlockVertex) : Set G.BlockVertex).PairwiseDisjoint f := by
    intro B₁ _ B₂ _ hne
    change Disjoint (f B₁) (f B₂)
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard, Set.subset_toFinset] at hS₁ hS₂
    obtain ⟨_, _, huniq⟩ :=
      IsNClique.existsUnique_block hs ⟨(hBG.isClique_of_isBlock B₁.2).subset hS₁.1, hS₁.2⟩
    exact hne ((huniq B₁ hS₁.1).trans (huniq B₂ hS₂.1).symm)
  have hunion : G.cliqueFinset s = (Finset.univ : Finset G.BlockVertex).biUnion f := by
    ext S
    simp only [mem_cliqueFinset_iff, Finset.mem_biUnion, Finset.mem_univ, true_and, f,
      Finset.mem_powersetCard, Set.subset_toFinset]
    constructor
    · intro hS
      obtain ⟨B, hSB, -⟩ := IsNClique.existsUnique_block hs hS
      exact ⟨B, hSB, hS.2⟩
    · rintro ⟨B, hSB, hcard⟩
      exact ⟨(hBG.isClique_of_isBlock B.2).subset hSB, hcard⟩
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.card_powersetCard, Set.ncard_eq_toFinset_card']

end FinitePartitions

section ConcreteWitnesses

/-- Positive witness: `twoTriangleCactus` (two triangles joined at one shared cut vertex on `5`
vertices) is a parent-dominated block graph. -/
theorem isParentDominatedBlockGraph_twoTriangleCactus :
    IsParentDominatedBlockGraph twoTriangleCactus := by
  refine ⟨isBlockGraph_twoTriangleCactus, ?_⟩
  have hT : twoTriangleCactus.blockCutGraph.IsTree :=
    blockCutGraph_isTree_iff.mpr isBlockGraph_twoTriangleCactus.connected
  have hB₀ : twoTriangleCactus.IsBlock (Sum.inl '' Set.univ) := by
    rw [twoTriangleCactus_def,
      isBlock_attachGraph_iff connected_cycleGraph_three
        (connected_induce_attachTriangle (cycleGraph 3) 0)
        (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0)]
    exact Or.inr ⟨Set.univ, isBlock_cycleGraph_three_iff.mpr rfl, rfl⟩
  let B₀ : twoTriangleCactus.BlockVertex := ⟨Sum.inl '' Set.univ, hB₀⟩
  have hcard : ∀ B : twoTriangleCactus.BlockVertex, B.1.encard = 3 := by
    intro B
    have hB : (attachGraph (cycleGraph 3) 0 Set.univ (pathGraph 2)).IsBlock B.1 := B.2
    rw [isBlock_attachGraph_iff connected_cycleGraph_three
        (connected_induce_attachTriangle (cycleGraph 3) 0)
        (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0)] at hB
    rcases hB with hright | ⟨B', hB', hleft⟩
    · rw [hright, attachRightSet_def]
      have hnot : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 2) ∉
          (Sum.inr '' Set.univ : Set (Fin 3 ⊕ Fin 2)) := by simp
      rw [Set.encard_insert_of_notMem hnot, Sum.inr_injective.encard_image, Set.encard_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      rfl
    · rw [hleft, isBlock_cycleGraph_three_iff.mp hB', Sum.inl_injective.encard_image,
        Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      rfl
  exact ⟨hT, B₀, fun B ↦ by rw [hcard B, hcard B₀],
    fun B B' _ ↦ by rw [hcard B, hcard B']⟩

/-- Two triangles `{0, 1, 2}` and `{3, 4, 5}` joined by the bridge edge `{2, 3}` on `Fin 6`:
a block graph whose block--cut tree is a path `K_3 - K_2 - K_3`, hence not parent-dominated. -/
@[expose]
def bridgeTrianglesGraph : SimpleGraph (Fin 6) where
  Adj i j :=
    i ≠ j ∧
      ((i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance : DecidableRel bridgeTrianglesGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨
    (3 ≤ i.val ∧ 3 ≤ j.val) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))))

theorem bridgeTrianglesGraph_def (i j : Fin 6) :
    bridgeTrianglesGraph.Adj i j ↔
      i ≠ j ∧
        ((i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) :=
  Iff.rfl

private lemma connected_bridgeTrianglesGraph : bridgeTrianglesGraph.Connected := by
  refine (connected_iff_exists_forall_reachable bridgeTrianglesGraph).mpr ⟨2, fun x ↦ ?_⟩
  fin_cases x
  · exact (Adj.reachable (by decide : bridgeTrianglesGraph.Adj 2 0))
  · exact (Adj.reachable (by decide : bridgeTrianglesGraph.Adj 2 1))
  · exact Reachable.refl 2
  · exact (Adj.reachable (by decide : bridgeTrianglesGraph.Adj 2 3))
  · exact (Adj.reachable (by decide : bridgeTrianglesGraph.Adj 2 3)).trans
      (Adj.reachable (by decide : bridgeTrianglesGraph.Adj 3 4))
  · exact (Adj.reachable (by decide : bridgeTrianglesGraph.Adj 2 3)).trans
      (Adj.reachable (by decide : bridgeTrianglesGraph.Adj 3 5))

private lemma bridgeTrianglesGraph_adj_lt_two {a c : Fin 6}
    (ha : a.val < 2) (hadj : bridgeTrianglesGraph.Adj a c) (hc : c ≠ 2) : c.val < 2 := by
  fin_cases a <;> fin_cases c <;> simp_all [bridgeTrianglesGraph_def]

private lemma bridgeTrianglesGraph_adj_lt_three {a c : Fin 6}
    (ha : a.val < 3) (hadj : bridgeTrianglesGraph.Adj a c) (hc : c ≠ 3) : c.val < 3 := by
  fin_cases a <;> fin_cases c <;> simp_all [bridgeTrianglesGraph_def]

private lemma walk_mem_two_of_lt_two_of_three_le :
    ∀ {a b : Fin 6} (p : bridgeTrianglesGraph.Walk a b),
      a.val < 2 → 3 ≤ b.val → (2 : Fin 6) ∈ p.support
  | a, _, .nil, ha, hb => by omega
  | a, _, .cons (v := c) hadj q, ha, hb => by
    by_cases hc2 : c = 2
    · subst hc2
      exact List.mem_cons_of_mem _ q.start_mem_support
    · exact List.mem_cons_of_mem _
        (walk_mem_two_of_lt_two_of_three_le q
          (bridgeTrianglesGraph_adj_lt_two ha hadj hc2) hb)

private lemma walk_mem_three_of_lt_three_of_three_lt :
    ∀ {a b : Fin 6} (p : bridgeTrianglesGraph.Walk a b),
      a.val < 3 → 3 < b.val → (3 : Fin 6) ∈ p.support
  | a, _, .nil, ha, hb => by omega
  | a, _, .cons (v := c) hadj q, ha, hb => by
    by_cases hc3 : c = 3
    · subst hc3
      exact List.mem_cons_of_mem _ q.start_mem_support
    · exact List.mem_cons_of_mem _
        (walk_mem_three_of_lt_three_of_three_lt q
          (bridgeTrianglesGraph_adj_lt_three ha hadj hc3) hb)

private lemma isClique_leftTriangle :
    bridgeTrianglesGraph.IsClique ({0, 1, 2} : Set (Fin 6)) := by
  intro x hx y hy hxy
  fin_cases x <;> fin_cases y <;> simp_all [bridgeTrianglesGraph_def]

private lemma isClique_rightTriangle :
    bridgeTrianglesGraph.IsClique ({3, 4, 5} : Set (Fin 6)) := by
  intro x hx y hy hxy
  fin_cases x <;> fin_cases y <;> simp_all [bridgeTrianglesGraph_def]

private lemma isBlock_bridgeTrianglesGraph_mp {B : Set (Fin 6)}
    (hB : bridgeTrianglesGraph.IsBlock B) :
    B = {0, 1, 2} ∨ B = {2, 3} ∨ B = {3, 4, 5} := by
  have hno_left : ¬((∃ a ∈ B, a.val < 2) ∧ (∃ b ∈ B, 3 ≤ b.val)) := by
    rintro ⟨⟨a, haB, ha⟩, ⟨b, hbB, hb⟩⟩
    obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
      (x := 2) haB hbB (fun h ↦ by subst h; simp at ha) (fun h ↦ by subst h; simp at hb)
    exact (hp 2 (walk_mem_two_of_lt_two_of_three_le p ha hb)).2 rfl
  have hno_right : ¬((∃ a ∈ B, a.val < 3) ∧ (∃ b ∈ B, 3 < b.val)) := by
    rintro ⟨⟨a, haB, ha⟩, ⟨b, hbB, hb⟩⟩
    obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
      (x := 3) haB hbB (fun h ↦ by subst h; simp at ha) (fun h ↦ by subst h; simp at hb)
    exact (hp 3 (walk_mem_three_of_lt_three_of_three_lt p ha hb)).2 rfl
  by_cases h01 : ∃ a ∈ B, a.val < 2
  · refine Or.inl (hB.eq_of_subset ?_ ?_ fun x hxB ↦ ?_)
    · rw [bridgeTrianglesGraph.induce_eq_top.mpr isClique_leftTriangle]
      exact connected_top
    · rw [bridgeTrianglesGraph.induce_eq_top.mpr isClique_leftTriangle]
      exact not_isCutVertex_completeGraph
    · have hlt3 : x.val < 3 := by
        by_contra hge
        exact hno_left ⟨h01, ⟨x, hxB, by omega⟩⟩
      rcases x with ⟨x, hx⟩
      interval_cases x <;> simp_all
  · push Not at h01
    by_cases h45 : ∃ b ∈ B, 3 < b.val
    · refine Or.inr (Or.inr (hB.eq_of_subset ?_ ?_ fun x hxB ↦ ?_))
      · rw [bridgeTrianglesGraph.induce_eq_top.mpr isClique_rightTriangle]
        exact connected_top
      · rw [bridgeTrianglesGraph.induce_eq_top.mpr isClique_rightTriangle]
        exact not_isCutVertex_completeGraph
      · have hge3 : 3 ≤ x.val := by
          by_contra hlt
          exact hno_right ⟨⟨x, hxB, by omega⟩, h45⟩
        rcases x with ⟨x, hx⟩
        interval_cases x <;> simp_all
    · push Not at h45
      have hsub : B ⊆ {2, 3} := fun x hxB ↦ by
        have h1 := h01 x hxB
        have h2 := h45 x hxB
        rcases x with ⟨x, hx⟩
        interval_cases x <;> simp_all
      obtain ⟨u, huB, v, hvB, huv⟩ := hB.nontrivial_of_connected connected_bridgeTrianglesGraph
      refine Or.inr (Or.inl (Set.Subset.antisymm hsub fun x hx ↦ ?_))
      have hu' := hsub huB
      have hv' := hsub hvB
      rcases hx with rfl | rfl <;> fin_cases u <;> fin_cases v <;> simp_all

private lemma isBlock_bridgeTrianglesGraph_iff {B : Set (Fin 6)} :
    bridgeTrianglesGraph.IsBlock B ↔ B = {0, 1, 2} ∨ B = {2, 3} ∨ B = {3, 4, 5} := by
  refine ⟨isBlock_bridgeTrianglesGraph_mp, ?_⟩
  rintro (rfl | rfl | rfl)
  · obtain ⟨B, hB, hsub⟩ := exists_isBlock_superset
      (by rw [bridgeTrianglesGraph.induce_eq_top.mpr isClique_leftTriangle]; exact connected_top)
      (by rw [bridgeTrianglesGraph.induce_eq_top.mpr isClique_leftTriangle]
          exact not_isCutVertex_completeGraph)
    rcases isBlock_bridgeTrianglesGraph_mp hB with rfl | rfl | rfl
    · exact hB
    · exfalso; have h0 : (0 : Fin 6) ∈ ({2, 3} : Set (Fin 6)) := hsub (by simp); simp at h0
    · exfalso; have h0 : (0 : Fin 6) ∈ ({3, 4, 5} : Set (Fin 6)) := hsub (by simp); simp at h0
  · obtain ⟨B, hB, hsub⟩ := exists_isBlock_superset
      (bridgeTrianglesGraph.induce_pair_connected_of_adj (by decide : bridgeTrianglesGraph.Adj 2 3))
      (bridgeTrianglesGraph.not_isCutVertex_induce_pair 2 3)
    rcases isBlock_bridgeTrianglesGraph_mp hB with rfl | rfl | rfl
    · exfalso; have h3 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := hsub (by simp); simp at h3
    · exact hB
    · exfalso; have h2 : (2 : Fin 6) ∈ ({3, 4, 5} : Set (Fin 6)) := hsub (by simp); simp at h2
  · obtain ⟨B, hB, hsub⟩ := exists_isBlock_superset
      (by rw [bridgeTrianglesGraph.induce_eq_top.mpr isClique_rightTriangle]; exact connected_top)
      (by rw [bridgeTrianglesGraph.induce_eq_top.mpr isClique_rightTriangle]
          exact not_isCutVertex_completeGraph)
    rcases isBlock_bridgeTrianglesGraph_mp hB with rfl | rfl | rfl
    · exfalso; have h4 : (4 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := hsub (by simp); simp at h4
    · exfalso; have h4 : (4 : Fin 6) ∈ ({2, 3} : Set (Fin 6)) := hsub (by simp); simp at h4
    · exact hB

/-- `bridgeTrianglesGraph` is a block graph. -/
theorem isBlockGraph_bridgeTrianglesGraph : IsBlockGraph bridgeTrianglesGraph := by
  refine ⟨connected_bridgeTrianglesGraph, fun B hB ↦ ?_⟩
  rcases isBlock_bridgeTrianglesGraph_iff.mp hB with rfl | rfl | rfl
  · exact isClique_leftTriangle
  · intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;> simp_all [bridgeTrianglesGraph_def]
  · exact isClique_rightTriangle

/-- Negative witness: `bridgeTrianglesGraph` is not a parent-dominated block graph, because its
block--cut tree is a path `K_3 - K_2 - K_3` whose middle bridge block `{2, 3}` has size `2 < 3`. -/
theorem not_isParentDominatedBlockGraph_bridgeTrianglesGraph :
    ¬IsParentDominatedBlockGraph bridgeTrianglesGraph := by
  rintro ⟨-, hT, B₀, hmax, hanc⟩
  have hB₁ : bridgeTrianglesGraph.IsBlock {0, 1, 2} :=
    isBlock_bridgeTrianglesGraph_iff.mpr (Or.inl rfl)
  have hBE : bridgeTrianglesGraph.IsBlock {2, 3} :=
    isBlock_bridgeTrianglesGraph_iff.mpr (Or.inr (Or.inl rfl))
  have hB₂ : bridgeTrianglesGraph.IsBlock {3, 4, 5} :=
    isBlock_bridgeTrianglesGraph_iff.mpr (Or.inr (Or.inr rfl))
  let T₁ : bridgeTrianglesGraph.BlockVertex := ⟨{0, 1, 2}, hB₁⟩
  let E : bridgeTrianglesGraph.BlockVertex := ⟨{2, 3}, hBE⟩
  let T₂ : bridgeTrianglesGraph.BlockVertex := ⟨{3, 4, 5}, hB₂⟩
  have hne₁E : ({0, 1, 2} : Set (Fin 6)) ≠ {2, 3} := by
    intro h
    have h0 : (0 : Fin 6) ∈ ({2, 3} : Set (Fin 6)) := h ▸ by simp
    simp at h0
  have hneE₂ : ({2, 3} : Set (Fin 6)) ≠ {3, 4, 5} := by
    intro h
    have h2 : (2 : Fin 6) ∈ ({3, 4, 5} : Set (Fin 6)) := h ▸ by simp
    simp at h2
  have hne₁₂ : ({0, 1, 2} : Set (Fin 6)) ≠ {3, 4, 5} := by
    intro h
    have h0 : (0 : Fin 6) ∈ ({3, 4, 5} : Set (Fin 6)) := h ▸ by simp
    simp at h0
  let c₂ : bridgeTrianglesGraph.CutVertex :=
    ⟨2, hB₁.isCutVertex_of_ne hBE hne₁E (by simp) (by simp)⟩
  let c₃ : bridgeTrianglesGraph.CutVertex :=
    ⟨3, hBE.isCutVertex_of_ne hB₂ hneE₂ (by simp) (by simp)⟩
  have hadj₁ : bridgeTrianglesGraph.blockCutGraph.Adj (.inl T₁) (.inr c₂) := by simp [T₁, c₂]
  have hadj₂ : bridgeTrianglesGraph.blockCutGraph.Adj (.inr c₂) (.inl E) := by simp [E, c₂]
  have hadj₃ : bridgeTrianglesGraph.blockCutGraph.Adj (.inl E) (.inr c₃) := by simp [E, c₃]
  have hadj₄ : bridgeTrianglesGraph.blockCutGraph.Adj (.inr c₃) (.inl T₂) := by simp [T₂, c₃]
  let p : bridgeTrianglesGraph.blockCutGraph.Walk (.inl T₁) (.inl T₂) :=
    Walk.cons hadj₁ (Walk.cons hadj₂ (Walk.cons hadj₃ (Walk.cons hadj₄ Walk.nil)))
  have hp_nodup : p.support.Nodup := by
    simp only [p, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Sum.inl.injEq, Sum.inr.injEq, Subtype.ext_iff, not_or]
    refine ⟨⟨by simp, hne₁E, by simp, hne₁₂⟩,
      ⟨by simp, fun h ↦ (by decide : (2 : Fin 6) ≠ 3) h, by simp⟩,
      ⟨by simp, hneE₂⟩, by simp, ⟨not_false, List.nodup_nil⟩⟩
  have hp_trail : p.IsTrail := by
    rw [Walk.isTrail_def]
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Subtype.ext_iff, not_or, not_and]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨not_false, List.nodup_nil⟩⟩ <;>
      simp [T₁, E, T₂, c₂, c₃, hne₁E, hneE₂, hne₁₂]
  have hp_path : p.IsPath := ⟨hp_trail, hp_nodup⟩
  have hcard_T₁ : T₁.1.encard = 3 := by
    have hfin : ({0, 1, 2} : Set (Fin 6)) = (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; simp
    rw [show T₁.1 = {0, 1, 2} from rfl, hfin, Set.encard_coe_eq_coe_finsetCard]
    decide
  have hcard_E : E.1.encard = 2 := Set.encard_pair (by decide : (2 : Fin 6) ≠ 3)
  have hcard_T₂ : T₂.1.encard = 3 := by
    have hfin : ({3, 4, 5} : Set (Fin 6)) = (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; simp
    rw [show T₂.1 = {3, 4, 5} from rfl, hfin, Set.encard_coe_eq_coe_finsetCard]
    decide
  rcases isBlock_bridgeTrianglesGraph_iff.mp B₀.2 with hB₀ | hB₀ | hB₀
  · have hB₀eq : B₀ = T₁ := Subtype.ext hB₀
    rw [hB₀eq] at hanc
    have heq : hT.uniquePath (.inl T₁) (.inl T₂) = p :=
      (hT.uniquePath_eq_of_isPath hp_path).symm
    have hEanc : hT.IsAncestor (.inl T₁) (.inl E) (.inl T₂) := by
      rw [_root_.SimpleGraph.IsTree.isAncestor_def, heq]
      simp [p]
    have hle := hanc T₂ E hEanc
    rw [hcard_T₂, hcard_E] at hle
    exact absurd hle (by decide)
  · have hB₀eq : B₀ = E := Subtype.ext hB₀
    rw [hB₀eq] at hmax
    have hle := hmax T₁
    rw [hcard_T₁, hcard_E] at hle
    exact absurd hle (by decide)
  · have hB₀eq : B₀ = T₂ := Subtype.ext hB₀
    rw [hB₀eq] at hanc
    have heq : hT.uniquePath (.inl T₂) (.inl T₁) = p.reverse :=
      (hT.uniquePath_eq_of_isPath hp_path.reverse).symm
    have hEanc : hT.IsAncestor (.inl T₂) (.inl E) (.inl T₁) := by
      rw [_root_.SimpleGraph.IsTree.isAncestor_def, heq, Walk.support_reverse, List.mem_reverse]
      simp [p]
    have hle := hanc T₁ E hEanc
    rw [hcard_T₁, hcard_E] at hle
    exact absurd hle (by decide)

end ConcreteWitnesses

end PaperLib.SimpleGraph
