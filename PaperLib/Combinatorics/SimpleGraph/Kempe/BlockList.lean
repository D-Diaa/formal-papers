module

public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.BlockMetric
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

import PaperLib.Combinatorics.SimpleGraph.Kempe.DegreeChoosability
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Borodin–Erdős–Rubin–Taylor Block-List Characterization and List Brooks' Theorem

This module develops the block-level structure of uncolorable list assignments on finite simple
graphs and deduces the list-coloring analogue of Brooks' theorem:

1. **Supervalent list assignments (`SimpleGraph.IsSupervalent`)**: list assignments
   `L : V → Finset α` satisfying `G.degree v ≤ (L v).card` at every vertex `v`, with isomorphism
   invariance.
2. **Endblocks (`SimpleGraph.IsEndblock`)**: blocks containing at most one cut vertex of `G`
   (unifying single-block cut-vertex-free graphs and leaf blocks
   `PaperLib.SimpleGraph.IsLeafBlock`), existence of a non-cut interior vertex, existence of at
   least one endblock in any finite connected graph, and characterization via degree `≤ 1` in
   `G.blockCutGraph`.
3. **Gallai block regularity, vertex-degree decomposition across blocks, and Gallai block-list
   decompositions (`SimpleGraph.IsGallaiBlockListDecomp`)**: regularity and chromatic number of
   clique and odd-cycle blocks, `(χ(G[B]) - 1)`-regularity of every block in a finite Gallai
   forest, exact vertex-degree additivity `G.degree v = ∑_{B ni v} deg_{G[B]}(v)`, and the
   Borodin (1977) / Erdős–Rubin–Taylor (1979) characterization of supervalent list assignments on
   finite connected graphs admitting no list coloring.
4. **List-coloring Brooks' theorem**: every finite connected simple graph that is neither complete
   nor an odd cycle admits an `L`-list coloring whenever `G.maxDegree ≤ (L v).card` for all `v`
   (and in particular whenever `3 ≤ G.maxDegree` and `G ≠ ⊤`).
5. **Concrete `[Nontrivial]` witnesses**: positive and negative endblock, block-list, and
   list-Brooks witnesses on `pathGraph 3`, `completeGraph (Fin 3)`, `pathGraph 4`, `cycleGraph 4`,
   `cycleGraph 5`, and `⊤ : SimpleGraph (Fin 4)`.

## Main declarations

- **Supervalent list assignments**: `SimpleGraph.IsSupervalent`, `SimpleGraph.isSupervalent_def`,
  `SimpleGraph.isSupervalent_iff`, `SimpleGraph.Iso.isSupervalent_iff`.
- **Endblocks**: `SimpleGraph.IsEndblock`, `SimpleGraph.isEndblock_def`,
  `SimpleGraph.isEndblock_iff`, `SimpleGraph.IsEndblock.isBlock`,
  `SimpleGraph.IsEndblock.subsingleton_cutVertex`, `SimpleGraph.Iso.isEndblock_image_iff`,
  `SimpleGraph.isEndblock_of_forall_not_isCutVertex`,
  `SimpleGraph.isEndblock_of_existsUnique_isCutVertex`, `SimpleGraph.IsLeafBlock.isEndblock`,
  `SimpleGraph.IsEndblock.exists_mem_not_isCutVertex`, `SimpleGraph.exists_isEndblock`,
  `SimpleGraph.isEndblock_iff_degree_blockCutGraph_le_one`.
- **Gallai block degrees and Borodin–ERT characterization**:
  `SimpleGraph.chromaticNumber_induce_of_isClique`,
  `SimpleGraph.isRegularOfDegree_induce_of_isClique`,
  `SimpleGraph.IsOddCycle.chromaticNumber_eq_three`,
  `SimpleGraph.IsOddCycle.isRegularOfDegree_two`,
  `SimpleGraph.IsGallaiForest.one_le_chromaticNumber_toNat_block`,
  `SimpleGraph.IsGallaiTree.two_le_chromaticNumber_toNat_block`,
  `SimpleGraph.IsGallaiForest.isRegularOfDegree_block`,
  `SimpleGraph.degree_eq_sum_blockVertex`,
  `SimpleGraph.IsGallaiBlockListDecomp`, `SimpleGraph.isGallaiBlockListDecomp_def`,
  `SimpleGraph.isGallaiBlockListDecomp_iff`, `SimpleGraph.isGallaiBlockListDecomp_iff_biUnion`,
  `SimpleGraph.IsGallaiBlockListDecomp.list_eq_biUnion`,
  `SimpleGraph.IsGallaiBlockListDecomp.isRegularOfDegree_block`,
  `SimpleGraph.IsGallaiBlockListDecomp.card_list_le_degree`,
  `SimpleGraph.IsGallaiBlockListDecomp.list_eq_of_not_isCutVertex`,
  `SimpleGraph.IsGallaiBlockListDecomp.pairwiseDisjoint`,
  `SimpleGraph.IsGallaiBlockListDecomp.not_hasListColoring`,
  `SimpleGraph.not_hasListColoring_iff_of_isSupervalent`.
- **List-coloring Brooks' theorem**:
  `SimpleGraph.hasListColoring_of_connected_of_ne_top_of_not_isOddCycle`,
  `SimpleGraph.hasListColoring_of_connected_of_ne_top_of_three_le_maxDegree`.
- **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.isEndblock_pathGraph_three_left`,
  `SimpleGraph.isEndblock_univ_completeGraph_fin3`,
  `SimpleGraph.not_isEndblock_pathGraph_four_middle`,
  `SimpleGraph.isGallaiTree_pathGraph_three`,
  `SimpleGraph.isSupervalent_pathGraph_three_bad`,
  `SimpleGraph.exists_isGallaiBlockListDecomp_pathGraph_three_bad`,
  `SimpleGraph.not_hasListColoring_pathGraph_three_bad`,
  `SimpleGraph.hasListColoring_pathGraph_three_good`,
  `SimpleGraph.not_exists_isGallaiBlockListDecomp_pathGraph_three_good`,
  `SimpleGraph.hasListColoring_cycleGraph_four_of_two_le_card`,
  `SimpleGraph.not_hasListColoring_cycleGraph_five_pair`,
  `SimpleGraph.not_hasListColoring_top_four_triple`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph
  (IsLeafBlock isLeafBlock_pathGraph_three_left isBlock_univ_completeGraph_fin3)

/-! ### 1. Supervalent List Assignments -/

section Supervalent

variable {V W α : Type*}

/-- A list assignment `L : V → Finset α` on a finite simple graph `G` is **supervalent**
(`IsSupervalent G L`) if `G.degree v ≤ (L v).card` at every vertex `v : V`. -/
def IsSupervalent [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) : Prop :=
  ∀ v, G.degree v ≤ (L v).card

/-- Definitional expansion of `SimpleGraph.IsSupervalent`. -/
lemma isSupervalent_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) :
    G.IsSupervalent L = ∀ v, G.degree v ≤ (L v).card := rfl

/-- Logical characterization of `SimpleGraph.IsSupervalent`. -/
@[simp, grind =]
theorem isSupervalent_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} :
    G.IsSupervalent L ↔ ∀ v, G.degree v ≤ (L v).card := Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsSupervalent`. -/
theorem Iso.isSupervalent_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (L : V → Finset α) :
    H.IsSupervalent (fun w ↦ L (e.symm w)) ↔ G.IsSupervalent L := by
  simp only [SimpleGraph.isSupervalent_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · simpa [e.degree_eq v] using h (e v)
  · rw [← e.symm.degree_eq w]; exact h (e.symm w)

end Supervalent

/-! ### 2. Endblocks -/

section Endblock

variable {V W : Type*}

/-- A vertex subset `B` is an **endblock** of `G` (`IsEndblock G B`) if `B` is a block of `G`
containing at most one cut vertex of `G`. This covers both cut-vertex-free blocks (`0` cut
vertices) and leaf blocks (`1` cut vertex). -/
def IsEndblock (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ {v ∈ B | G.IsCutVertex v}.Subsingleton

/-- Definitional expansion of `SimpleGraph.IsEndblock`. -/
lemma isEndblock_def (G : SimpleGraph V) (B : Set V) :
    G.IsEndblock B = (G.IsBlock B ∧ {v ∈ B | G.IsCutVertex v}.Subsingleton) := rfl

/-- Logical characterization of `SimpleGraph.IsEndblock`. -/
@[simp, grind =]
theorem isEndblock_iff {G : SimpleGraph V} {B : Set V} :
    G.IsEndblock B ↔ G.IsBlock B ∧ {v ∈ B | G.IsCutVertex v}.Subsingleton := Iff.rfl

/-- Every endblock is a block. -/
theorem IsEndblock.isBlock {G : SimpleGraph V} {B : Set V} (hB : G.IsEndblock B) :
    G.IsBlock B := hB.1

/-- The set of cut vertices of `G` lying in an endblock is a subsingleton. -/
theorem IsEndblock.subsingleton_cutVertex {G : SimpleGraph V} {B : Set V} (hB : G.IsEndblock B) :
    {v ∈ B | G.IsCutVertex v}.Subsingleton := hB.2

/-- Graph isomorphisms preserve and reflect endblocks via vertex-set image. -/
theorem Iso.isEndblock_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) : H.IsEndblock (e '' B) ↔ G.IsEndblock B := by
  rw [isEndblock_iff, isEndblock_iff, e.isBlock_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsub u hu v hv ↦ ?_, fun hsub x hx y hy ↦ ?_⟩
  · exact e.injective (hsub ⟨Set.mem_image_of_mem e hu.1, (e.isCutVertex_iff (v := u)).mpr hu.2⟩
      ⟨Set.mem_image_of_mem e hv.1, (e.isCutVertex_iff (v := v)).mpr hv.2⟩)
  · obtain ⟨u, huB, rfl⟩ := hx.1; obtain ⟨v, hvB, rfl⟩ := hy.1
    exact congrArg e (hsub ⟨huB, (e.isCutVertex_iff (v := u)).mp hx.2⟩
      ⟨hvB, (e.isCutVertex_iff (v := v)).mp hy.2⟩)

/-- A block containing no cut vertices of `G` is an endblock. -/
theorem isEndblock_of_forall_not_isCutVertex {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B)
    (hcut : ∀ v ∈ B, ¬ G.IsCutVertex v) : G.IsEndblock B :=
  ⟨hB, fun u hu ↦ (hcut u hu.1 hu.2).elim⟩

/-- A block containing a unique cut vertex of `G` is an endblock. -/
theorem isEndblock_of_existsUnique_isCutVertex {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B)
    (hcut : ∃! c, c ∈ B ∧ G.IsCutVertex c) : G.IsEndblock B := by
  obtain ⟨c, _, huniq⟩ := hcut
  exact ⟨hB, fun u hu v hv ↦ (huniq u hu).trans (huniq v hv).symm⟩

/-- Every leaf block (`PaperLib.SimpleGraph.IsLeafBlock`, having a unique cut vertex) is an
endblock. -/
theorem IsLeafBlock.isEndblock {G : SimpleGraph V} {B : Set V} (hB : IsLeafBlock G B) :
    G.IsEndblock B := by
  obtain ⟨c, hc, huniq⟩ := hB.existsUnique_cutVertex
  exact isEndblock_of_existsUnique_isCutVertex hB.isBlock
    ⟨c, hc.symm, fun v hv ↦ huniq v hv.symm⟩

/-- Every endblock `B` of a simple graph `G` contains at least one vertex `u ∈ B` that is not a
cut vertex of `G`. -/
theorem IsEndblock.exists_mem_not_isCutVertex {G : SimpleGraph V} {B : Set V}
    (hB : G.IsEndblock B) : ∃ u ∈ B, ¬ G.IsCutVertex u := by
  by_cases hcut : ∃ c ∈ B, G.IsCutVertex c
  · obtain ⟨c, hcB, hc⟩ := hcut
    obtain ⟨u, huB, huc⟩ :=
      (hB.isBlock.nontrivial_of_not_isIsolated hcB hc.not_isIsolated).exists_ne c
    exact ⟨u, huB, fun hcu ↦ huc (hB.subsingleton_cutVertex ⟨huB, hcu⟩ ⟨hcB, hc⟩)⟩
  · push Not at hcut
    obtain ⟨u, huB⟩ := hB.isBlock.nonempty
    exact ⟨u, huB, hcut u huB⟩

/-- Every finite connected simple graph possesses at least one endblock. -/
theorem exists_isEndblock [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ B : Set V, G.IsEndblock B := by
  by_cases hcut : ∃ v, G.IsCutVertex v
  · obtain ⟨B₁, -, -, hB₁, -, huniq₁, -⟩ := exists_two_endblocks_of_exists_isCutVertex hconn hcut
    exact ⟨B₁, isEndblock_of_existsUnique_isCutVertex hB₁ huniq₁⟩
  · push Not at hcut
    exact ⟨Set.univ, isEndblock_of_forall_not_isCutVertex
      (isBlock_univ_of_forall_not_isCutVertex hconn hcut) fun v _ ↦ hcut v⟩

/-- A block `B : G.BlockVertex` is an endblock of `G` if and only if its degree in the block--cut
incidence graph `G.blockCutGraph` is at most `1`. -/
theorem isEndblock_iff_degree_blockCutGraph_le_one (G : SimpleGraph V) (B : G.BlockVertex)
    [Fintype ↑(G.blockCutGraph.neighborSet (.inl B))] :
    G.IsEndblock B.1 ↔ G.blockCutGraph.degree (.inl B) ≤ 1 := by
  rw [isEndblock_iff, and_iff_right B.2, ← card_neighborSet_eq_degree]
  let e : G.blockCutGraph.neighborSet (.inl B) ≃ ↑{v ∈ B.1 | G.IsCutVertex v} :=
    (G.neighborSetBlockEquiv B).trans
      { toFun := fun v ↦ ⟨v.1.1, v.2, v.1.2⟩, invFun := fun v ↦ ⟨⟨v.1, v.2.2⟩, v.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have : Fintype ↑{v ∈ B.1 | G.IsCutVertex v} := Fintype.ofEquiv _ e
  rw [Fintype.card_congr e, Fintype.card_le_one_iff_subsingleton, Set.subsingleton_coe]

end Endblock

/-! ### 3. Gallai Block Degrees, Block-Degree Decomposition, and Block-List Characterization -/

section GallaiBlockDegrees

variable {V W : Type*}

/-- If `B` is a finite clique of `G`, then `(G.induce B).chromaticNumber = Fintype.card B`. -/
theorem chromaticNumber_induce_of_isClique {G : SimpleGraph V} {B : Set V} [Fintype B]
    (hcl : G.IsClique B) : (G.induce B).chromaticNumber = Fintype.card B := by
  have htop : G.induce B = ⊤ :=
    eq_top_iff.mpr fun x y hxy ↦ hcl x.2 y.2 (Subtype.val_injective.ne hxy)
  rw [htop, chromaticNumber_top]

/-- If `B` is a finite clique of `G`, then `G.induce B` is `(Fintype.card B - 1)`-regular. -/
theorem isRegularOfDegree_induce_of_isClique {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
    [Fintype B] (hcl : G.IsClique B) :
    (G.induce B).IsRegularOfDegree (Fintype.card B - 1) := by
  classical
  intro x
  have hnf : (G.induce B).neighborFinset x = Finset.univ.erase x := by
    ext y
    simp only [mem_neighborFinset, induce_adj, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ Subtype.ext_iff.not.mpr h.ne',
      fun h ↦ hcl x.2 y.2 (Subtype.val_injective.ne (Ne.symm h))⟩
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ]

/-- Every odd cycle has chromatic number `3`. -/
theorem IsOddCycle.chromaticNumber_eq_three {H : SimpleGraph W} (hH : H.IsOddCycle) :
    H.chromaticNumber = 3 := by
  obtain ⟨n, hn3, hodd, ⟨e⟩⟩ := isOddCycle_iff.mp hH
  rw [chromaticNumber_congr e, chromaticNumber_cycleGraph_of_odd n (by omega) hodd]

/-- Every finite odd cycle is `2`-regular. -/
theorem IsOddCycle.isRegularOfDegree_two [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsOddCycle) : H.IsRegularOfDegree 2 := by
  obtain ⟨n, hn3, _, ⟨e⟩⟩ := isOddCycle_iff.mp hH
  exact (connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph.mpr ⟨n, hn3, ⟨e⟩⟩).2

/-- Every block `B` of a finite Gallai forest satisfies
`1 ≤ (G.induce B.1).chromaticNumber.toNat`. -/
theorem IsGallaiForest.one_le_chromaticNumber_toNat_block {G : SimpleGraph V}
    (hG : G.IsGallaiForest) (B : G.BlockVertex) [Finite B.1] :
    1 ≤ (G.induce B.1).chromaticNumber.toNat := by
  have : Fintype B.1 := Fintype.ofFinite B.1
  rcases isGallaiForest_iff.mp hG B.1 B.2 with hcl | hodd
  · rw [chromaticNumber_induce_of_isClique hcl, ENat.toNat_natCast]
    have : Nonempty B.1 := B.2.connected.nonempty
    exact Fintype.card_pos
  · rw [hodd.chromaticNumber_eq_three]; decide

/-- Every block `B` of a finite Gallai tree on `[Nontrivial V]` satisfies
`2 ≤ (G.induce B.1).chromaticNumber.toNat`. -/
theorem IsGallaiTree.two_le_chromaticNumber_toNat_block [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsGallaiTree) (B : G.BlockVertex) [Finite B.1] :
    2 ≤ (G.induce B.1).chromaticNumber.toNat := by
  have : Fintype B.1 := Fintype.ofFinite B.1
  obtain ⟨hconn, hforest⟩ := isGallaiTree_iff.mp hG
  rcases isGallaiForest_iff.mp hforest B.1 B.2 with hcl | hodd
  · rw [chromaticNumber_induce_of_isClique hcl, ENat.toNat_natCast]
    have : Nontrivial B.1 := Set.nontrivial_coe_sort.mpr (B.2.nontrivial_of_connected hconn)
    exact Fintype.one_lt_card
  · rw [hodd.chromaticNumber_eq_three]; decide

/-- Every block `B` of a finite Gallai forest is regular of degree
`(G.induce B.1).chromaticNumber.toNat - 1`. -/
theorem IsGallaiForest.isRegularOfDegree_block {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsGallaiForest) (B : G.BlockVertex) [Fintype B.1] :
    (G.induce B.1).IsRegularOfDegree ((G.induce B.1).chromaticNumber.toNat - 1) := by
  rcases isGallaiForest_iff.mp hG B.1 B.2 with hcl | hodd
  · rw [chromaticNumber_induce_of_isClique hcl, ENat.toNat_natCast]
    exact isRegularOfDegree_induce_of_isClique hcl
  · rw [hodd.chromaticNumber_eq_three]; exact hodd.isRegularOfDegree_two

/-- **Vertex-degree decomposition across blocks**: in any finite simple graph `G`, the degree of a
vertex `v` equals the sum of its induced degrees across all blocks of `G` containing `v`. -/
theorem degree_eq_sum_blockVertex [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V)
    [Fintype {B : G.BlockVertex // v ∈ B.1}]
    [∀ B : G.BlockVertex, (G.induce B.1).LocallyFinite] :
    G.degree v = ∑ B : {B : G.BlockVertex // v ∈ B.1}, (G.induce B.1.1).degree ⟨v, B.2⟩ := by
  simp_rw [← card_neighborSet_eq_degree]
  rw [← Fintype.card_sigma]
  symm
  refine Fintype.card_of_bijective
    (f := fun p : Σ B : {B : G.BlockVertex // v ∈ B.1}, (G.induce B.1.1).neighborSet ⟨v, B.2⟩ ↦
      (⟨p.2.1.1, p.2.2⟩ : G.neighborSet v)) ⟨?_, ?_⟩
  · rintro ⟨B₁, ⟨⟨w₁, hw₁⟩, hadj₁⟩⟩ ⟨B₂, ⟨⟨w₂, hw₂⟩, _⟩⟩ heq
    dsimp only at heq
    have hw : w₁ = w₂ := congrArg Subtype.val heq
    subst hw
    have hBeq : B₁ = B₂ := Subtype.ext (Subtype.ext
      (B₁.1.2.eq_of_adj_mem B₂.1.2 hadj₁ B₁.2 hw₁ B₂.2 hw₂))
    subst hBeq; rfl
  · rintro ⟨w, hadj⟩
    obtain ⟨B, hB, hvwB⟩ := hadj.exists_isBlock_superset_pair
    exact ⟨⟨⟨⟨B, hB⟩, hvwB (Set.mem_insert v {w})⟩,
      ⟨⟨w, hvwB (Set.mem_insert_of_mem v (Set.mem_singleton w))⟩, hadj⟩⟩, rfl⟩

end GallaiBlockDegrees

section BorodinERT

variable {V α : Type*}

/-- A family of block color lists `L_B : G.BlockVertex → Finset α` is a **Gallai block-list
decomposition** (`IsGallaiBlockListDecomp G L L_B`) of `L : V → Finset α` on `G` if
`(L_B B).card + 1 = (G.induce B.1).chromaticNumber.toNat` for every block `B : G.BlockVertex` and
every vertex list `L v` is the union of `L_B B` over all blocks `B` containing `v`. -/
def IsGallaiBlockListDecomp (G : SimpleGraph V) (L : V → Finset α)
    (L_B : G.BlockVertex → Finset α) : Prop :=
  (∀ B : G.BlockVertex, (L_B B).card + 1 = (G.induce B.1).chromaticNumber.toNat) ∧
    ∀ v : V, (L v : Set α) = ⋃ B : {B : G.BlockVertex // v ∈ B.1}, (L_B B.1 : Set α)

/-- Definitional expansion of `SimpleGraph.IsGallaiBlockListDecomp`. -/
lemma isGallaiBlockListDecomp_def (G : SimpleGraph V) (L : V → Finset α)
    (L_B : G.BlockVertex → Finset α) :
    G.IsGallaiBlockListDecomp L L_B =
      ((∀ B : G.BlockVertex, (L_B B).card + 1 = (G.induce B.1).chromaticNumber.toNat) ∧
        ∀ v : V, (L v : Set α) = ⋃ B : {B : G.BlockVertex // v ∈ B.1}, (L_B B.1 : Set α)) := rfl

/-- Logical characterization of `SimpleGraph.IsGallaiBlockListDecomp`. -/
@[simp, grind =]
theorem isGallaiBlockListDecomp_iff {G : SimpleGraph V} {L : V → Finset α}
    {L_B : G.BlockVertex → Finset α} :
    G.IsGallaiBlockListDecomp L L_B ↔
      (∀ B : G.BlockVertex, (L_B B).card + 1 = (G.induce B.1).chromaticNumber.toNat) ∧
        ∀ v : V, (L v : Set α) = ⋃ B : {B : G.BlockVertex // v ∈ B.1}, (L_B B.1 : Set α) :=
  Iff.rfl

/-- Under `IsGallaiBlockListDecomp`, `L v` equals the `Finset.biUnion` of `L_B B.1` over all
incident blocks `B : {B : G.BlockVertex // v ∈ B.1}`. -/
theorem IsGallaiBlockListDecomp.list_eq_biUnion [DecidableEq α] {G : SimpleGraph V}
    {L : V → Finset α} {L_B : G.BlockVertex → Finset α} (h : G.IsGallaiBlockListDecomp L L_B)
    (v : V) [Fintype {B : G.BlockVertex // v ∈ B.1}] :
    L v = Finset.univ.biUnion fun B : {B : G.BlockVertex // v ∈ B.1} ↦ L_B B.1 := by
  rw [← Finset.coe_inj, h.2 v, Finset.coe_biUnion]; simp

/-- `Finset.biUnion` characterization of `SimpleGraph.IsGallaiBlockListDecomp`. -/
theorem isGallaiBlockListDecomp_iff_biUnion [DecidableEq α] (G : SimpleGraph V)
    (L : V → Finset α) (L_B : G.BlockVertex → Finset α)
    [∀ v : V, Fintype {B : G.BlockVertex // v ∈ B.1}] :
    G.IsGallaiBlockListDecomp L L_B ↔
      (∀ B : G.BlockVertex, (L_B B).card + 1 = (G.induce B.1).chromaticNumber.toNat) ∧
        ∀ v : V, L v = Finset.univ.biUnion fun B : {B : G.BlockVertex // v ∈ B.1} ↦ L_B B.1 := by
  refine ⟨fun h ↦ ⟨h.1, fun v ↦ h.list_eq_biUnion v⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun v ↦ ?_⟩⟩
  rw [h2 v, Finset.coe_biUnion]; simp

/-- In a Gallai forest with block-list decomposition `L_B`, every block `B` induces a regular
graph of degree `(L_B B).card`. -/
theorem IsGallaiBlockListDecomp.isRegularOfDegree_block {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {L_B : G.BlockVertex → Finset α} (h : G.IsGallaiBlockListDecomp L L_B)
    (hG : G.IsGallaiForest) (B : G.BlockVertex) [Fintype B.1] :
    (G.induce B.1).IsRegularOfDegree (L_B B).card := by
  have hreg := hG.isRegularOfDegree_block B; have hcard := h.1 B
  rwa [show (G.induce B.1).chromaticNumber.toNat - 1 = (L_B B).card by omega] at hreg

/-- In a finite Gallai forest with block-list decomposition `L_B`, every vertex satisfies
`(L v).card ≤ G.degree v`. -/
theorem IsGallaiBlockListDecomp.card_list_le_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {L_B : G.BlockVertex → Finset α}
    (h : G.IsGallaiBlockListDecomp L L_B) (hG : G.IsGallaiForest) (v : V) :
    (L v).card ≤ G.degree v := by
  classical
  rw [h.list_eq_biUnion v, degree_eq_sum_blockVertex v]
  exact Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun B _ ↦ (h.isRegularOfDegree_block hG B.1 ⟨v, B.2⟩).symm.le)

/-- Under a Gallai block-list decomposition, if `v ∈ B.1` is not a cut vertex of `G`, then
`L v = L_B B`. -/
theorem IsGallaiBlockListDecomp.list_eq_of_not_isCutVertex {G : SimpleGraph V}
    {L : V → Finset α} {L_B : G.BlockVertex → Finset α} (h : G.IsGallaiBlockListDecomp L L_B)
    (B : G.BlockVertex) {v : V} (hvB : v ∈ B.1) (hcut : ¬ G.IsCutVertex v) :
    L v = L_B B := by
  rw [← Finset.coe_inj, h.2 v]
  ext a; simp only [Set.mem_iUnion, SetLike.mem_coe]
  refine ⟨fun ⟨⟨C, hvC⟩, ha⟩ ↦ ?_, fun ha ↦ ⟨⟨B, hvB⟩, ha⟩⟩
  have hCB : C = B := Subtype.ext (by_contra fun hne ↦
    hcut (C.2.isCutVertex_of_ne B.2 hne hvC hvB))
  exact hCB ▸ ha

/-- In a finite Gallai forest with block-list decomposition `L_B`, if `(L v).card = G.degree v`,
then the block lists `L_B B.1` over all blocks `B` containing `v` are pairwise disjoint. -/
theorem IsGallaiBlockListDecomp.pairwiseDisjoint [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {L_B : G.BlockVertex → Finset α}
    (h : G.IsGallaiBlockListDecomp L L_B) (hG : G.IsGallaiForest) {v : V}
    (hcard : (L v).card = G.degree v) :
    Pairwise fun B₁ B₂ : {B : G.BlockVertex // v ∈ B.1} ↦ Disjoint (L_B B₁.1) (L_B B₂.1) := by
  classical
  intro B₁ B₂ hne; rw [Finset.disjoint_left]; intro a ha₁ ha₂
  let f : {B : G.BlockVertex // v ∈ B.1} → Finset α := fun B ↦ L_B B.1
  have hsum_eq : (Finset.univ.biUnion f).card =
      ∑ B : {B : G.BlockVertex // v ∈ B.1}, (f B).card := by
    rw [← h.list_eq_biUnion v, hcard, degree_eq_sum_blockVertex v]
    exact Finset.sum_congr rfl fun B _ ↦ h.isRegularOfDegree_block hG B.1 ⟨v, B.2⟩
  let R : Finset {B : G.BlockVertex // v ∈ B.1} := (Finset.univ.erase B₁).erase B₂
  have hB₂_mem : B₂ ∈ Finset.univ.erase B₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ B₂⟩
  have huniv_eq : (Finset.univ : Finset {B : G.BlockVertex // v ∈ B.1}) =
      insert B₁ (insert B₂ R) := by
    rw [Finset.insert_erase hB₂_mem, Finset.insert_erase (Finset.mem_univ B₁)]
  have hbi : Finset.univ.biUnion f = (f B₁ ∪ f B₂) ∪ R.biUnion f := by
    rw [huniv_eq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
  have hsum_split : ∑ B : {B : G.BlockVertex // v ∈ B.1}, (f B).card =
      (f B₁).card + (f B₂).card + ∑ B ∈ R, (f B).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B₁), ← Finset.add_sum_erase _ _ hB₂_mem,
      add_assoc]
  have hinter_pos : 1 ≤ (f B₁ ∩ f B₂).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha₁, ha₂⟩⟩
  have hunion_lt : (f B₁ ∪ f B₂).card < (f B₁).card + (f B₂).card := by
    have := Finset.card_union_add_card_inter (f B₁) (f B₂); omega
  have hcard_le : (Finset.univ.biUnion f).card ≤
      (f B₁ ∪ f B₂).card + ∑ B ∈ R, (f B).card := by
    rw [hbi]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  omega

/-- Bijection between blocks of `G' := G.induce ((B \ {c})ᶜ)` and blocks `D ≠ B` of `G` when `B`
is an endblock of a finite connected graph `G` with unique cut vertex `c ∈ B`. -/
private noncomputable def endblockComplBlockEquiv {G : SimpleGraph V}
    (hconn : G.Connected) {B : Set V} (hB : G.IsBlock B) {c : V} (hcB : c ∈ B)
    (hc_cut : G.IsCutVertex c) (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c) :
    (G.induce ((B \ {c})ᶜ : Set V)).BlockVertex ≃ {D : G.BlockVertex // D.1 ≠ B} := by
  let V' : Set V := (B \ {c})ᶜ; let G' : SimpleGraph V' := G.induce V'
  have hcV' : c ∈ V' := fun h ↦ h.2 rfl
  have hconn' : G'.Connected := connected_induce_compl_endblock_noncut hconn hB hcB huniq
  have hntV' : Nontrivial V' := by
    obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hcB₁, hcB₂⟩ := hc_cut.exists_isBlock_ne
    obtain ⟨D, hD, hDB, hcD⟩ : ∃ D, G.IsBlock D ∧ D ≠ B ∧ c ∈ D :=
      if h1 : B₁ = B then ⟨B₂, hB₂, h1 ▸ hB₁₂.symm, hcB₂⟩ else ⟨B₁, hB₁, h1, hcB₁⟩
    obtain ⟨w, hwD, hcw⟩ := hD.exists_adj_of_ne hB hDB hcD hcB
    have hwV' : w ∈ V' := fun ⟨hwB, hwc⟩ ↦
      hwc (hD.inter_subsingleton hB hDB ⟨hwD, hwB⟩ ⟨hcD, hcB⟩)
    exact ⟨⟨⟨c, hcV'⟩, ⟨w, hwV'⟩, fun h ↦ hcw.ne (congrArg Subtype.val h)⟩⟩
  have hsub_of_ne : ∀ {D : Set V}, G.IsBlock D → D ≠ B → D ⊆ V' :=
    fun hD hDB x hxD ⟨hxB, hxc⟩ ↦ hxc (huniq x hxB (hD.isCutVertex_of_ne hB hDB hxD hxB))
  have hiso_pre : ∀ {D : Set V} (hD : G.IsBlock D) (hDB : D ≠ B),
      G'.induce (Subtype.val ⁻¹' D) ≃g G.induce D := fun hD hDB ↦
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hsub_of_ne hD hDB y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hpre_isBlock : ∀ (D : G.BlockVertex), D.1 ≠ B →
      G'.IsBlock (Subtype.val ⁻¹' D.1) := fun D hDB ↦ by
    let ψ := hiso_pre D.2 hDB
    refine isBlock_iff.mpr ⟨ψ.symm.connected_iff.mp D.2.connected, fun w ↦ ?_,
      fun {E'} hE'conn hE'cut hDE' ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := ψ.symm.surjective w; rw [ψ.symm.isCutVertex_iff]
      exact D.2.not_isCutVertex y
    · let φ := isoInduceImage G V' E'
      obtain ⟨B₀, hB₀, hEB₀⟩ := exists_isBlock_superset (φ.connected_iff.mp hE'conn) fun w ↦ by
        obtain ⟨w', rfl⟩ := φ.surjective w; rw [φ.isCutVertex_iff]; exact hE'cut w'
      have hDB₀ : D.1 = B₀ := D.2.eq_of_subset hB₀.connected hB₀.not_isCutVertex fun x hx ↦
        hEB₀ ⟨⟨x, hsub_of_ne D.2 hDB hx⟩, hDE' hx, rfl⟩
      subst hDB₀; exact Set.Subset.antisymm hDE' fun x hx ↦ hEB₀ ⟨x, hx, rfl⟩
  have himg_pre : ∀ {D : Set V}, D ⊆ V' → Subtype.val '' (Subtype.val ⁻¹' D : Set V') = D :=
    fun hsub ↦ Set.Subset.antisymm (Set.image_preimage_subset _ _) fun x hx ↦
      ⟨⟨x, hsub hx⟩, hx, rfl⟩
  have himg_isBlock : ∀ E' : G'.BlockVertex,
      G.IsBlock (Subtype.val '' E'.1) ∧ Subtype.val '' E'.1 ≠ B := fun E' ↦ by
    let φ := isoInduceImage G V' E'.1
    obtain ⟨B₀, hB₀, hEB₀⟩ := exists_isBlock_superset (φ.connected_iff.mp E'.2.connected)
      fun w ↦ by
        obtain ⟨w', rfl⟩ := φ.surjective w; rw [φ.isCutVertex_iff]; exact E'.2.not_isCutVertex w'
    have hB₀_ne : B₀ ≠ B := fun hEq ↦ by
      subst hEq
      obtain ⟨x, hx, y, hy, hxy⟩ := E'.2.nontrivial_of_connected hconn'
      have hxc : x.1 = c := by_contra fun h ↦ x.2 ⟨hEB₀ ⟨x, hx, rfl⟩, h⟩
      have hyc : y.1 = c := by_contra fun h ↦ y.2 ⟨hEB₀ ⟨y, hy, rfl⟩, h⟩
      exact hxy (Subtype.ext (hxc.trans hyc.symm))
    have hB₀' := hpre_isBlock ⟨B₀, hB₀⟩ hB₀_ne
    have hE'eq : E'.1 = Subtype.val ⁻¹' B₀ :=
      E'.2.eq_of_subset hB₀'.connected hB₀'.not_isCutVertex fun x hx ↦ hEB₀ ⟨x, hx, rfl⟩
    have himg : Subtype.val '' E'.1 = B₀ := hE'eq ▸ himg_pre (hsub_of_ne hB₀ hB₀_ne)
    exact himg ▸ ⟨hB₀, hB₀_ne⟩
  exact
    { toFun := fun E' ↦ ⟨⟨Subtype.val '' E'.1, (himg_isBlock E').1⟩, (himg_isBlock E').2⟩
      invFun := fun D ↦ ⟨Subtype.val ⁻¹' D.1.1, hpre_isBlock D.1 D.2⟩
      left_inv := fun E' ↦ Subtype.ext (by ext x; simp)
      right_inv := fun D ↦ Subtype.ext (Subtype.ext (himg_pre (hsub_of_ne D.1.2 D.2))) }

private lemma mem_endblockComplBlockEquiv_iff {G : SimpleGraph V}
    (hconn : G.Connected) {B : Set V} (hB : G.IsBlock B) {c : V} (hcB : c ∈ B)
    (hc_cut : G.IsCutVertex c) (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c)
    (E' : (G.induce ((B \ {c})ᶜ : Set V)).BlockVertex) (x : ((B \ {c})ᶜ : Set V)) :
    x.1 ∈ (endblockComplBlockEquiv hconn hB hcB hc_cut huniq E').1.1 ↔ x ∈ E'.1 :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ (Subtype.ext hyx : y = x) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma isoInduce_endblockComplBlockEquiv {G : SimpleGraph V}
    (hconn : G.Connected) {B : Set V} (hB : G.IsBlock B) {c : V} (hcB : c ∈ B)
    (hc_cut : G.IsCutVertex c) (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c)
    (E' : (G.induce ((B \ {c})ᶜ : Set V)).BlockVertex) :
    Nonempty (((G.induce ((B \ {c})ᶜ : Set V)).induce E'.1) ≃g
      G.induce (endblockComplBlockEquiv hconn hB hcB hc_cut huniq E').1.1) :=
  ⟨isoInduceImage G ((B \ {c})ᶜ : Set V) E'.1⟩

private lemma isGallaiTree_endblockCompl {G : SimpleGraph V} (hgt : G.IsGallaiTree)
    {B : Set V} (hB : G.IsBlock B) {c : V} (hcB : c ∈ B) (hc_cut : G.IsCutVertex c)
    (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c) :
    (G.induce ((B \ {c})ᶜ : Set V)).IsGallaiTree := by
  obtain ⟨hconn, hforest⟩ := isGallaiTree_iff.mp hgt
  refine isGallaiTree_iff.mpr ⟨connected_induce_compl_endblock_noncut hconn hB hcB huniq,
    isGallaiForest_iff.mpr fun E' hE' ↦ ?_⟩
  let eqv := endblockComplBlockEquiv hconn hB hcB hc_cut huniq
  let D := (eqv ⟨E', hE'⟩).1
  obtain ⟨φ⟩ := isoInduce_endblockComplBlockEquiv hconn hB hcB hc_cut huniq ⟨E', hE'⟩
  rcases isGallaiForest_iff.mp hforest D.1 D.2 with hcl | hodd
  · exact Or.inl fun x hx y hy hxy ↦ hcl ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (Subtype.val_injective.ne hxy)
  · exact Or.inr (φ.isOddCycle_iff.mpr hodd)

private lemma not_colorable_of_card_add_one_eq_chi [Finite V] {H : SimpleGraph V} (S : Finset α)
    (φ : H.Coloring α) (hφ : ∀ v : V, φ v ∈ S) (hcard : S.card + 1 = H.chromaticNumber.toNat) :
    False := by
  have : Fintype V := Fintype.ofFinite V
  let e : S ≃ Fin S.card := S.equivFin
  let col : H.Coloring (Fin S.card) :=
    Coloring.mk (fun v ↦ e ⟨φ v, hφ v⟩) fun {x y} hxy heq ↦
      φ.valid hxy (Subtype.mk.inj (e.injective heq))
  have hchi_fin : H.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) chromaticNumber_le_card
  have hle_nat : H.chromaticNumber.toNat ≤ S.card :=
    (ENat.toNat_le_toNat col.colorable.chromaticNumber_le (ENat.natCast_ne_top _)).trans (by simp)
  omega

private lemma not_hasListColoring_of_decomp_ind :
    ∀ (n : ℕ) {V α : Type*} [Fintype V] (G : SimpleGraph V) (L : V → Finset α)
      (L_B : G.BlockVertex → Finset α),
      Fintype.card V = n → G.IsGallaiTree → G.IsGallaiBlockListDecomp L L_B →
      ¬ G.HasListColoring L := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V α _ G L L_B hn hgt hdecomp hcol; classical
    obtain ⟨φ, hφ⟩ := hasListColoring_iff.mp hcol
    obtain ⟨hconn, _⟩ := isGallaiTree_iff.mp hgt
    by_cases hcut : ∃ v, G.IsCutVertex v
    · obtain ⟨B, -, -, hB, -, ⟨c, ⟨hcB, hc_cut⟩, huniq₀⟩, -⟩ :=
        exists_two_endblocks_of_exists_isCutVertex hconn hcut
      have huniq : ∀ v ∈ B, G.IsCutVertex v → v = c := fun v hv hc ↦ huniq₀ v ⟨hv, hc⟩
      let B_v : G.BlockVertex := ⟨B, hB⟩
      have hφc_notMem : φ c ∉ L_B B_v := fun hc_mem ↦
        not_colorable_of_card_add_one_eq_chi (L_B B_v) (φ.comp (Embedding.induce B).toHom)
          (fun b ↦ if hbc : b.1 = c then by simpa [hbc] using hc_mem else by
            change φ b.1 ∈ L_B B_v
            rw [← hdecomp.list_eq_of_not_isCutVertex B_v b.2 fun hc' ↦ hbc (huniq b.1 b.2 hc')]
            exact hφ b.1) (hdecomp.1 B_v)
      let V' : Set V := (B \ {c})ᶜ; let G' : SimpleGraph V' := G.induce V'
      let eqv := endblockComplBlockEquiv hconn hB hcB hc_cut huniq
      let L'_B : G'.BlockVertex → Finset α := fun E' ↦ L_B (eqv E').1
      let L' : V' → Finset α := fun x ↦
        Finset.univ.biUnion fun E' : {E' : G'.BlockVertex // x ∈ E'.1} ↦ L'_B E'.1
      have hdecomp' : G'.IsGallaiBlockListDecomp L' L'_B :=
        (isGallaiBlockListDecomp_iff_biUnion G' L' L'_B).mpr ⟨fun E' ↦ by
          obtain ⟨ψ⟩ := isoInduce_endblockComplBlockEquiv hconn hB hcB hc_cut huniq E'
          rw [chromaticNumber_congr ψ]; exact hdecomp.1 (eqv E').1, fun _ ↦ rfl⟩
      have hcol' : G'.HasListColoring L' := by
        refine hasListColoring_iff.mpr ⟨φ.comp (Embedding.induce V').toHom, fun x ↦ ?_⟩
        have hmem_L : φ x.1 ∈ (L x.1 : Set α) := hφ x.1
        rw [hdecomp.2 x.1, Set.mem_iUnion] at hmem_L
        obtain ⟨⟨D, hxD⟩, hφD⟩ := hmem_L
        have hDB : D.1 ≠ B := fun hEq ↦
          if hxc : x.1 = c then hφc_notMem ((Subtype.ext hEq : D = B_v) ▸ hxc ▸ hφD)
          else x.2 ⟨hEq ▸ hxD, hxc⟩
        let E' : G'.BlockVertex := eqv.symm ⟨D, hDB⟩
        have hxE' : x ∈ E'.1 := by
          rw [← mem_endblockComplBlockEquiv_iff hconn hB hcB hc_cut huniq E' x,
            eqv.apply_symm_apply]; exact hxD
        exact Finset.mem_biUnion.mpr ⟨⟨E', hxE'⟩, Finset.mem_univ _, by
          simpa [L'_B, E', eqv.apply_symm_apply] using hφD⟩
      obtain ⟨u₀, hu₀B, hu₀_ncut⟩ := IsEndblock.exists_mem_not_isCutVertex
        (isEndblock_of_existsUnique_isCutVertex hB ⟨c, ⟨hcB, hc_cut⟩, huniq₀⟩)
      have hcard_lt : Fintype.card V' < n := hn ▸
        Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ let ⟨z, hz⟩ := hsurj u₀; z.2 (hz ▸ ⟨hu₀B, fun h ↦ hu₀_ncut (h ▸ hc_cut)⟩)
      exact ih _ hcard_lt G' L' L'_B rfl
        (isGallaiTree_endblockCompl hgt hB hcB hc_cut huniq) hdecomp' hcol'
    · push Not at hcut
      let B_u : G.BlockVertex := ⟨Set.univ, isBlock_univ_of_forall_not_isCutVertex hconn hcut⟩
      exact not_colorable_of_card_add_one_eq_chi (L_B B_u) φ
        (fun v ↦ by
          rw [← hdecomp.list_eq_of_not_isCutVertex B_u (Set.mem_univ v) (hcut v)]; exact hφ v)
        (by have h := hdecomp.1 B_u; rwa [chromaticNumber_congr G.induceUnivIso] at h)

/-- **Borodin–Erdős–Rubin–Taylor Sufficiency**: if `G` is a finite Gallai tree and `L` admits a
Gallai block-list decomposition `L_B`, then `G` admits no `L`-list coloring. -/
theorem IsGallaiBlockListDecomp.not_hasListColoring [Finite V] {G : SimpleGraph V}
    {L : V → Finset α} {L_B : G.BlockVertex → Finset α} (h : G.IsGallaiBlockListDecomp L L_B)
    (hgt : G.IsGallaiTree) : ¬ G.HasListColoring L := by
  have : Fintype V := Fintype.ofFinite V
  exact not_hasListColoring_of_decomp_ind (Fintype.card V) G L L_B rfl hgt h

private def pathReachable [DecidableEq α] {m : ℕ} (hm : 1 ≤ m) (L_p : Fin m → Finset α)
    (z : α) : ℕ → Finset α
  | 0 => L_p ⟨0, hm⟩ \ {z}
  | j + 1 =>
    if h : j + 1 < m then
      if (pathReachable hm L_p z j).card = 1 then L_p ⟨j + 1, h⟩ \ pathReachable hm L_p z j
      else L_p ⟨j + 1, h⟩
    else ∅

/-- Path dynamic-programming helper for odd-cycle endblocks: if `m ≥ 2` lists `L_p : Fin m →
Finset α` of cardinality `2` admit a set `Bad` of cardinality `2 ≤ Bad.card` of colors `z` failing
to extend along `0 .. m - 1` avoiding `z` at both endpoints, then `Bad.card = 2` and `L_p` is
constant with value `Bad`. -/
private lemma oddCycle_endblock_bad_colors {m : ℕ} (hm2 : 2 ≤ m) (L_p : Fin m → Finset α)
    (hLp_card : ∀ j : Fin m, (L_p j).card = 2) (Bad : Finset α) (hBad_card : 2 ≤ Bad.card)
    (hBad_no_ext : ∀ z ∈ Bad, ¬ ∃ f : Fin m → α,
      (∀ j : Fin m, f j ∈ L_p j) ∧ f ⟨0, by omega⟩ ≠ z ∧ f ⟨m - 1, by omega⟩ ≠ z ∧
      ∀ (j : ℕ) (hj : j + 1 < m), f ⟨j, by omega⟩ ≠ f ⟨j + 1, hj⟩) :
    Bad.card = 2 ∧ ∀ j : Fin m, L_p j = Bad := by
  classical
  have hm1 : 1 ≤ m := by omega
  let A := pathReachable hm1 L_p
  have hA_ne : ∀ (z : α) (j : ℕ), j < m → (A z j).Nonempty := by
    intro z j; induction j with
    | zero =>
      intro _
      have h1 := Finset.le_card_sdiff {z} (L_p ⟨0, hm1⟩)
      rw [hLp_card, Finset.card_singleton] at h1
      exact Finset.card_pos.mp (by dsimp [A, pathReachable]; omega)
    | succ j ih =>
      intro hj; dsimp only [A, pathReachable]; rw [dite_eq_left hj]; split_ifs with hc1
      · have h1 := Finset.le_card_sdiff (pathReachable hm1 L_p z j) (L_p ⟨j + 1, hj⟩)
        rw [hLp_card, hc1] at h1; exact Finset.card_pos.mp (by omega)
      · exact Finset.card_pos.mp (by rw [hLp_card]; omega)
  have hA_ach : ∀ (z : α) (j : ℕ) (hj : j < m), ∀ b ∈ A z j,
      ∃ f : Fin m → α, (∀ t : Fin m, t.val ≤ j → f t ∈ L_p t) ∧ f ⟨0, hm1⟩ ≠ z ∧ f ⟨j, hj⟩ = b ∧
        ∀ (t : ℕ) (_ : t + 1 ≤ j), f ⟨t, by omega⟩ ≠ f ⟨t + 1, by omega⟩ := by
    intro z j; induction j with
    | zero =>
      intro hj b hb
      obtain ⟨hb_in, hbz⟩ := Finset.mem_sdiff.mp hb
      refine ⟨fun _ ↦ b, fun t ht ↦ (Fin.ext (by dsimp; omega) : t = ⟨0, hm1⟩) ▸ hb_in,
        Finset.notMem_singleton.mp hbz, rfl, fun _ ht ↦ by omega⟩
    | succ j ih =>
      intro hj b hb
      have hb' : b ∈ if (A z j).card = 1 then L_p ⟨j + 1, hj⟩ \ A z j else L_p ⟨j + 1, hj⟩ := by
        simpa [A, pathReachable, hj] using hb
      have hex : ∃ a ∈ A z j, a ≠ b ∧ b ∈ L_p ⟨j + 1, hj⟩ := by
        split_ifs at hb' with hc1
        · obtain ⟨hb_in, hb_not⟩ := Finset.mem_sdiff.mp hb'
          obtain ⟨a, ha⟩ := hA_ne z j (by omega)
          exact ⟨a, ha, fun hab ↦ hb_not (hab ▸ ha), hb_in⟩
        · have hpos := Finset.card_pos.mpr (hA_ne z j (by omega))
          obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (A z j).card)
          exact if h1 : a₁ = b then ⟨a₂, ha₂, fun h2 ↦ ha₁₂ (h1.trans h2.symm), hb'⟩
            else ⟨a₁, ha₁, h1, hb'⟩
      obtain ⟨a, ha, hab, hb_in⟩ := hex
      obtain ⟨f, hf_mem, hf0, hfj, hf_adj⟩ := ih (by omega) a ha
      refine ⟨fun t ↦ if t.val = j + 1 then b else f t, fun t ht ↦ ?_, by simp [hf0], by simp,
        fun t ht ↦ ?_⟩
      · by_cases htj : t.val = j + 1
        · simpa [htj] using (Fin.ext htj : t = ⟨j + 1, hj⟩) ▸ hb_in
        · simp [htj, hf_mem t (by omega)]
      · by_cases htj : t = j
        · subst htj; simp [hab, hfj]
        · have h1 : t ≠ j + 1 := by omega
          have h2 : t + 1 ≠ j + 1 := by omega
          dsimp only
          rw [ite_eq_right h1, ite_eq_right h2]
          exact hf_adj t (by omega)
  have hA_card_one : ∀ z ∈ Bad, ∀ j < m, (A z j).card = 1 := fun z hz ↦ by
    have hlast : (A z (m - 1)).card = 1 := by
      obtain ⟨b₀, hb₀⟩ := hA_ne z (m - 1) (by omega)
      have hsub : A z (m - 1) ⊆ {z} := fun b hb ↦ Finset.mem_singleton.mpr <| by_contra fun hbz ↦
        let ⟨f, hfm, hf0, hfl, hfa⟩ := hA_ach z (m - 1) (by omega) b hb
        hBad_no_ext z hz ⟨f, fun t ↦ hfm t (by omega), hf0, hfl ▸ hbz, fun t ht ↦ hfa t (by omega)⟩
      exact Finset.card_eq_one.mpr ⟨z, Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsub hb₀) ▸ hb₀))⟩
    intro j hj; by_contra hne1
    have htwo : ∀ k, j < k → k < m → (A z k).card = 2 := by
      intro k hjk; induction k with
      | zero => omega
      | succ k ihk =>
        intro hk; dsimp only [A, pathReachable]; rw [dite_eq_left hk]
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl | hlt
        · simp [show (pathReachable hm1 L_p z j).card ≠ 1 from hne1, hLp_card]
        · have hk2 : (pathReachable hm1 L_p z k).card = 2 := ihk hlt (by omega)
          simp [hk2, hLp_card]
    rcases eq_or_lt_of_le (show j ≤ m - 1 by omega) with rfl | hlt
    · exact hne1 hlast
    · have := htwo (m - 1) hlt (by omega); omega
  have hBad_L0 : ∀ z ∈ Bad, z ∈ L_p ⟨0, hm1⟩ := fun z hz ↦ by_contra fun hnot ↦ by
    have h0 := hA_card_one z hz 0 (by omega)
    dsimp only [A, pathReachable] at h0
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot, hLp_card] at h0; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Bad.card)
  have hsdiff_pair_left : ({x, y} : Finset α) \ {x} = {y} := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert_eq_erase,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hxy)]
  have hsdiff_pair_right : ({x, y} : Finset α) \ {y} = {x} := by
    rw [Finset.pair_comm, Finset.sdiff_singleton_eq_erase, Finset.erase_insert_eq_erase,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hxy.symm)]
  have hpair_step : ∀ (j : ℕ) (hj : j < m),
      L_p ⟨j, hj⟩ = {x, y} ∧ ((A x j = {x} ∧ A y j = {y}) ∨ (A x j = {y} ∧ A y j = {x})) := by
    intro j; induction j with
    | zero =>
      intro hj
      have hsub : ({x, y} : Finset α) ⊆ L_p ⟨0, hj⟩ := fun w hw ↦
        (Finset.mem_insert.mp hw).elim (· ▸ hBad_L0 x hx)
          (fun h ↦ Finset.mem_singleton.mp h ▸ hBad_L0 y hy)
      have hL0 : L_p ⟨0, hj⟩ = {x, y} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hLp_card, Finset.card_pair hxy])).symm
      exact ⟨hL0, Or.inr ⟨by dsimp [A, pathReachable]; rw [hL0, hsdiff_pair_left],
        by dsimp [A, pathReachable]; rw [hL0, hsdiff_pair_right]⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨_, hprev⟩ := ih (by omega)
      have hx1 := hA_card_one x hx (j + 1) hj; have hy1 := hA_card_one y hy (j + 1) hj
      have hAx : A x (j + 1) = L_p ⟨j + 1, hj⟩ \ A x j := by
        dsimp only [A, pathReachable]
        rw [dite_eq_left hj, ite_eq_left (hA_card_one x hx j (by omega))]
      have hAy : A y (j + 1) = L_p ⟨j + 1, hj⟩ \ A y j := by
        dsimp only [A, pathReachable]
        rw [dite_eq_left hj, ite_eq_left (hA_card_one y hy j (by omega))]
      have hmem_sdiff : ∀ c : α, (L_p ⟨j + 1, hj⟩ \ {c}).card = 1 → c ∈ L_p ⟨j + 1, hj⟩ :=
        fun c hc ↦ by_contra fun hnc ↦ by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnc, hLp_card] at hc
          omega
      rcases hprev with ⟨hAxj, hAyj⟩ | ⟨hAxj, hAyj⟩ <;> rw [hAxj] at hAx <;> rw [hAyj] at hAy
      · have hx_in := hmem_sdiff x (hAx ▸ hx1); have hy_in := hmem_sdiff y (hAy ▸ hy1)
        have hsub : ({x, y} : Finset α) ⊆ L_p ⟨j + 1, hj⟩ := fun w hw ↦
          (Finset.mem_insert.mp hw).elim (· ▸ hx_in) (fun h ↦ Finset.mem_singleton.mp h ▸ hy_in)
        have hLj : L_p ⟨j + 1, hj⟩ = {x, y} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hLp_card, Finset.card_pair hxy])).symm
        exact ⟨hLj, Or.inr ⟨by rw [hAx, hLj, hsdiff_pair_left],
          by rw [hAy, hLj, hsdiff_pair_right]⟩⟩
      · have hy_in := hmem_sdiff y (hAx ▸ hx1); have hx_in := hmem_sdiff x (hAy ▸ hy1)
        have hsub : ({x, y} : Finset α) ⊆ L_p ⟨j + 1, hj⟩ := fun w hw ↦
          (Finset.mem_insert.mp hw).elim (· ▸ hx_in) (fun h ↦ Finset.mem_singleton.mp h ▸ hy_in)
        have hLj : L_p ⟨j + 1, hj⟩ = {x, y} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hLp_card, Finset.card_pair hxy])).symm
        exact ⟨hLj, Or.inl ⟨by rw [hAx, hLj, hsdiff_pair_right],
          by rw [hAy, hLj, hsdiff_pair_left]⟩⟩
  have hBad_eq : Bad = {x, y} := Finset.Subset.antisymm
    (fun z hz ↦ (hpair_step 0 hm1).1 ▸ hBad_L0 z hz) fun z hz ↦
      (Finset.mem_insert.mp hz).elim (· ▸ hx) (fun h ↦ Finset.mem_singleton.mp h ▸ hy)
  exact ⟨hBad_eq ▸ Finset.card_pair hxy, fun j ↦ (hpair_step j.val j.isLt).1.trans hBad_eq.symm⟩

private lemma degree_induce_eq_of_forall_adj_mem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] (x : S) (hall : ∀ y, G.Adj x.1 y → y ∈ S) :
    (G.induce S).degree x = G.degree x.1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_of_bijective (f := fun y : (G.induce S).neighborSet x ↦
    (⟨y.1.1, y.2⟩ : G.neighborSet x.1)) ⟨fun a b h ↦ ?_, fun y ↦ ⟨⟨⟨y.1, hall y.1 y.2⟩, y.2⟩, rfl⟩⟩
  exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))

private lemma degree_cut_eq_endblock_add [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} [Fintype B] {c : V} (hcB : c ∈ B) [Fintype ((B \ {c})ᶜ : Set V)] :
    G.degree c = (G.induce ((B \ {c})ᶜ : Set V)).degree ⟨c, fun h ↦ h.2 rfl⟩ +
      (G.induce B).degree ⟨c, hcB⟩ := by
  classical
  let V' : Set V := (B \ {c})ᶜ; have hcV' : c ∈ V' := fun h ↦ h.2 rfl
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    ← Fintype.card_sum]
  symm
  refine Fintype.card_of_bijective
    (f := Sum.elim (fun y : (G.induce V').neighborSet ⟨c, hcV'⟩ ↦ (⟨y.1.1, y.2⟩ : G.neighborSet c))
      (fun y : (G.induce B).neighborSet ⟨c, hcB⟩ ↦ (⟨y.1.1, y.2⟩ : G.neighborSet c))) ⟨?_, ?_⟩
  · rintro (y₁ | y₁) (y₂ | y₂) heq <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Subtype.mk.inj heq)))
    · exact (y₁.1.2 ⟨Subtype.mk.inj heq ▸ y₂.1.2, y₁.2.ne'⟩).elim
    · exact (y₂.1.2 ⟨(Subtype.mk.inj heq).symm ▸ y₁.1.2, y₂.2.ne'⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (Subtype.mk.inj heq)))
  · rintro ⟨w, hadj⟩
    exact if hwB : w ∈ B then ⟨Sum.inr ⟨⟨w, hwB⟩, hadj⟩, rfl⟩
      else ⟨Sum.inl ⟨⟨w, fun h ↦ hwB h.1⟩, hadj⟩, rfl⟩

/-- Single-block base case: if `G` has no cut vertex, is regular, satisfies `(L v).card = G.degree
v`, and admits no `L`-list coloring, then `L` is constant on adjacent vertices. -/
private lemma list_eq_of_adj_of_not_isCutVertex [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hcut : ∀ v, ¬ G.IsCutVertex v)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hcard : ∀ v, (L v).card = G.degree v)
    (hncol : ¬ G.HasListColoring L) {u v : V} (huv : G.Adj u v) : L u = L v := by
  classical
  by_contra hne
  have hcard_uv : (L u).card = (L v).card := by rw [hcard u, hcard v, hreg u, hreg v]
  obtain ⟨c₀, hc₀u, hc₀v⟩ := Finset.not_subset.mp fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub hcard_uv.symm.le)
  have hconn_u : (G.induce ({u}ᶜ : Set V)).Connected := by
    have : Nonempty ({u}ᶜ : Set V) := ⟨⟨v, huv.ne'⟩⟩
    refine Connected.mk fun x y ↦ ?_
    obtain ⟨p, hp⟩ := (hconn x.1 y.1).exists_walk_notMem_support_of_not_isCutVertex (hcut u) x.2 y.2
    exact ⟨p.induce ({u}ᶜ : Set V) fun z hz hzu ↦ hp (hzu ▸ hz)⟩
  let L_u : ({u}ᶜ : Set V) → Finset α :=
    fun x ↦ if G.Adj u x.1 then (L x.1).erase c₀ else L x.1
  have hdeg_le_erase : ∀ x : ({u}ᶜ : Set V),
      (G.induce ({u}ᶜ : Set V)).degree x ≤ ((G.neighborFinset x.1).erase u).card := fun x ↦ by
    let emb : ({u}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb]
    refine Finset.card_le_card fun z hz ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_erase.mpr ⟨w.2, (mem_neighborFinset G x.1 w.1).mpr
      ((mem_neighborFinset (G.induce _) x w).mp hw)⟩
  have hdeg_le : ∀ x : ({u}ᶜ : Set V), (G.induce ({u}ᶜ : Set V)).degree x ≤ (L_u x).card :=
    fun x ↦ by
      have hle := hdeg_le_erase x
      by_cases hux : G.Adj u x.1
      · rw [Finset.card_erase_of_mem ((mem_neighborFinset G x.1 u).mpr hux.symm),
          card_neighborFinset_eq_degree] at hle
        simp only [L_u, hux, ↓reduceIte]; rw [← Finset.sdiff_singleton_eq_erase]
        have h1 := Finset.le_card_sdiff {c₀} (L x.1)
        rw [Finset.card_singleton, hcard x.1] at h1; omega
      · rw [Finset.erase_eq_of_notMem (fun h ↦ hux ((mem_neighborFinset G x.1 u).mp h).symm),
          card_neighborFinset_eq_degree] at hle
        simpa [L_u, hux, hcard x.1] using hle
  have hv_lt : (G.induce ({u}ᶜ : Set V)).degree ⟨v, huv.ne'⟩ < (L_u ⟨v, huv.ne'⟩).card := by
    have hle := hdeg_le_erase ⟨v, huv.ne'⟩
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm),
      card_neighborFinset_eq_degree] at hle
    have hv_pos : 1 ≤ G.degree v :=
      Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr huv.symm⟩
    simp only [L_u, huv, ↓reduceIte, Finset.erase_eq_of_notMem hc₀v, hcard v]; omega
  obtain ⟨C, hC⟩ := hasListColoring_iff.mp
    (hasListColoring_of_connected_of_exists_degree_lt hconn_u hdeg_le ⟨⟨v, huv.ne'⟩, hv_lt⟩)
  apply hncol
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun x ↦ if hx : x = u then c₀ else C ⟨x, hx⟩) ?_, fun x ↦ ?_⟩
  · intro a b hab; by_cases ha : a = u <;> by_cases hb : b = u
    · exact absurd (ha.trans hb.symm) hab.ne
    · simp only [ha, hb, ↓reduceDIte]
      have hCb := hC ⟨b, hb⟩
      simp only [L_u, show G.Adj u b from ha ▸ hab, ↓reduceIte, Finset.mem_erase] at hCb
      exact hCb.1.symm
    · simp only [ha, hb, ↓reduceDIte]
      have hCa := hC ⟨a, ha⟩
      simp only [L_u, show G.Adj u a from hb ▸ hab.symm, ↓reduceIte, Finset.mem_erase] at hCa
      exact hCa.1
    · simp only [ha, hb, ↓reduceDIte]; exact C.valid hab
  · by_cases hx : x = u
    · change (if h : x = u then c₀ else C ⟨x, h⟩) ∈ L x; simp [hx, hc₀u]
    · change (if h : x = u then c₀ else C ⟨x, h⟩) ∈ L x; simp only [hx, ↓reduceDIte]
      have hCx := hC ⟨x, hx⟩; dsimp only [L_u] at hCx; split_ifs at hCx
      · exact Finset.mem_of_mem_erase hCx
      · exact hCx

/-- Endblock bad-color analysis: for a Gallai block `B` (`G.IsClique B ∨ (G.induce B).IsOddCycle`)
with `c ∈ B` and `B.Nontrivial`, if every `u ∈ B \ {c}` has `(L u).card = d_B`
(`d_B = χ(G[B]) - 1`) and `Bad` is a set of at least `d_B` colors whose assignment to `c` fails to
extend to `B \ {c}`, then `Bad.card = d_B` and `L u = Bad` for all `u ∈ B \ {c}`. -/
private lemma gallai_endblock_bad_colors [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} (hB_gal : G.IsClique B ∨ (G.induce B).IsOddCycle)
    (hB_nt : B.Nontrivial) {c : V} (hcB : c ∈ B) {L : V → Finset α}
    (hLu_card : ∀ u ∈ B \ {c}, (L u).card = (G.induce B).chromaticNumber.toNat - 1)
    (Bad : Finset α) (hBad_ge : (G.induce B).chromaticNumber.toNat - 1 ≤ Bad.card)
    (hBad_ncol : ∀ z ∈ Bad, by
      classical
      exact ¬ (G.induce (B \ {c})).HasListColoring
        (fun u ↦ if G.Adj c u.1 then (L u.1).erase z else L u.1)) :
    Bad.card = (G.induce B).chromaticNumber.toNat - 1 ∧ ∀ u ∈ B \ {c}, L u = Bad := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype B := Fintype.ofFinite B
  set d_B := (G.induce B).chromaticNumber.toNat - 1
  rcases hB_gal with hcl | hodd
  · obtain ⟨u₁, hu₁B, hu₁c⟩ := hB_nt.exists_ne c
    have : Nonempty (B \ {c} : Set V) := ⟨⟨u₁, hu₁B, hu₁c⟩⟩
    have htop_Bc : G.induce (B \ {c}) = ⊤ :=
      eq_top_iff.mpr fun x y hxy ↦ hcl x.2.1 y.2.1 (Subtype.val_injective.ne hxy)
    have hcard_Bc : Fintype.card (B \ {c} : Set V) = d_B := by
      have hdB_eq : d_B = Fintype.card B - 1 := by
        dsimp only [d_B]
        rw [chromaticNumber_induce_of_isClique hcl, ENat.toNat_natCast]
      let emb : (B \ {c} : Set V) ≃ ↑(Finset.univ.erase (⟨c, hcB⟩ : B)) :=
        { toFun := fun u ↦ ⟨⟨u.1, u.2.1⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ u.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
          invFun := fun u ↦ ⟨u.1.1, u.1.2,
            fun h ↦ (Finset.mem_erase.mp u.2).1 (Subtype.ext h)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [hdB_eq, Fintype.card_congr emb, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hdB_pos : 1 ≤ d_B := by rw [← hcard_Bc]; exact Fintype.card_pos
    have hreg_Bc : (G.induce (B \ {c})).IsRegularOfDegree (d_B - 1) := by
      rw [← hcard_Bc]
      exact isRegularOfDegree_induce_of_isClique fun x hx y hy hxy ↦ hcl hx.1 hy.1 hxy
    have hconn_Bc : (G.induce (B \ {c})).Connected := htop_Bc ▸ connected_top
    have hBad_sub : ∀ u ∈ B \ {c}, Bad ⊆ L u := fun u₀ hu₀ z hz ↦ by_contra fun hz_not ↦
      hBad_ncol z hz (hasListColoring_of_connected_of_exists_degree_lt hconn_Bc
        (fun u ↦ by
          rw [hreg_Bc u]
          simp only [hcl hcB u.2.1 (Ne.symm u.2.2), ↓reduceIte]
          rw [← Finset.sdiff_singleton_eq_erase]
          have h1 := Finset.le_card_sdiff {z} (L u.1)
          rw [Finset.card_singleton, hLu_card u.1 u.2] at h1; omega)
        ⟨⟨u₀, hu₀⟩, by
          rw [hreg_Bc ⟨u₀, hu₀⟩]
          simp only [hcl hcB hu₀.1 (Ne.symm hu₀.2), ↓reduceIte, Finset.erase_eq_of_notMem hz_not,
            hLu_card u₀ hu₀]; omega⟩)
    have hBad_card_eq : Bad.card = d_B := le_antisymm
      ((Finset.card_le_card (hBad_sub u₁ ⟨hu₁B, hu₁c⟩)).trans (hLu_card u₁ ⟨hu₁B, hu₁c⟩).le)
      hBad_ge
    exact ⟨hBad_card_eq, fun u hu ↦
      Finset.eq_of_subset_of_card_le (hBad_sub u hu) (by rw [hLu_card u hu, hBad_card_eq]) |>.symm⟩
  · have hdB_two : d_B = 2 := by simp [d_B, hodd.chromaticNumber_eq_three]
    obtain ⟨k, hk3, _, ⟨e₀⟩⟩ := isOddCycle_iff.mp hodd
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
    set i₀ : Fin (r + 3) := e₀ ⟨c, hcB⟩
    let shift : cycleGraph (r + 3) ≃g cycleGraph (r + 3) :=
      { toFun := fun i ↦ i - i₀, invFun := fun i ↦ i + i₀
        left_inv := fun i ↦ sub_add_cancel i i₀, right_inv := fun i ↦ add_sub_cancel_right i i₀
        map_rel_iff' := fun {a b} ↦ by
          change (cycleGraph ((r + 1) + 2)).Adj (a - i₀) (b - i₀) ↔
            (cycleGraph ((r + 1) + 2)).Adj a b
          rw [cycleGraph_adj, cycleGraph_adj, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] }
    let e : G.induce B ≃g cycleGraph (r + 3) := e₀.trans shift
    have hec : e ⟨c, hcB⟩ = 0 := by simp [e, shift, i₀]
    let p (j : Fin (r + 2)) : (B \ {c} : Set V) :=
      ⟨(e.symm j.succ).1, (e.symm j.succ).2, fun h ↦ Fin.succ_ne_zero j <| by
        rw [← hec, ← e.apply_symm_apply j.succ]
        exact congrArg e (Subtype.ext h)⟩
    have hp_surj : ∀ u : (B \ {c} : Set V), ∃ j : Fin (r + 2), p j = u := fun u ↦ by
      have hne0 : e ⟨u.1, u.2.1⟩ ≠ 0 := fun h ↦
        u.2.2 (congrArg Subtype.val (e.injective (h.trans hec.symm)))
      obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne0
      have heq : (e.symm j.succ).1 = u.1 := congrArg Subtype.val (e.symm_apply_eq.mpr hj.symm)
      exact ⟨j, Subtype.ext heq⟩
    have hcyc_adj_val : ∀ x y : Fin (r + 3), x.val < y.val →
        (cycleGraph (r + 3)).Adj x y →
        y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val = r + 2) := fun x y hxy hadj ↦ by
      change (cycleGraph ((r + 1) + 2)).Adj x y at hadj
      rcases cycleGraph_adj.mp hadj with h | h <;> have hv := congrArg Fin.val h
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hxy), Fin.val_one' (r + 3),
          Nat.mod_eq_of_lt (by omega)] at hv; right; omega
      · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (le_of_lt hxy)), Fin.val_one' (r + 3),
          Nat.mod_eq_of_lt (by omega)] at hv; left; omega
    let L_p : Fin (r + 2) → Finset α := fun j ↦ L (p j).1
    have hLp_card : ∀ j : Fin (r + 2), (L_p j).card = 2 := fun j ↦
      (hLu_card (p j).1 (p j).2).trans hdB_two
    obtain ⟨hBad2, hall_Lp⟩ := oddCycle_endblock_bad_colors (by omega : 2 ≤ r + 2) L_p hLp_card
      Bad (hdB_two ▸ hBad_ge) fun z hz ⟨f, hf_mem, hf0, hfm, hf_step⟩ ↦ by
        apply hBad_ncol z hz
        let idx (u : (B \ {c} : Set V)) : Fin (r + 2) := (hp_surj u).choose
        have hidx : ∀ u, p (idx u) = u := fun u ↦ (hp_surj u).choose_spec
        refine hasListColoring_iff.mpr ⟨Coloring.mk (fun u ↦ f (idx u)) ?_, fun u ↦ ?_⟩
        · intro u₁ u₂ hadj
          have hadj_cyc : (cycleGraph (r + 3)).Adj (idx u₁).succ (idx u₂).succ := by
            have h1 : (G.induce B).Adj ⟨(p (idx u₁)).1, (p (idx u₁)).2.1⟩
                ⟨(p (idx u₂)).1, (p (idx u₂)).2.1⟩ := by simpa [hidx u₁, hidx u₂] using hadj
            simpa [p] using e.map_rel_iff.mpr h1
          rcases lt_trichotomy (idx u₁).val (idx u₂).val with hlt | heq | hgt
          · rcases hcyc_adj_val _ _ (by simp [Fin.val_succ, hlt]) hadj_cyc with hst | ⟨h0, _⟩
            · simp only [Fin.val_succ] at hst
              have hij : idx u₂ = ⟨(idx u₁).val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hij]; exact hf_step (idx u₁).val (by omega)
            · simp at h0
          · exact absurd (Fin.ext heq ▸ hadj_cyc) ((cycleGraph (r + 3)).loopless.irrefl _)
          · rcases hcyc_adj_val _ _ (by simp [Fin.val_succ, hgt]) hadj_cyc.symm with hst | ⟨h0, _⟩
            · simp only [Fin.val_succ] at hst
              have hij : idx u₁ = ⟨(idx u₂).val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hij]; exact (hf_step (idx u₂).val (by omega)).symm
            · simp at h0
        · change f (idx u) ∈ if G.Adj c u.1 then (L u.1).erase z else L u.1
          split_ifs with hcu
          · refine Finset.mem_erase.mpr ⟨?_, by simpa [L_p, hidx u] using hf_mem (idx u)⟩
            have hadj_cyc : (cycleGraph (r + 3)).Adj 0 (idx u).succ := by
              have h1 : (G.induce B).Adj ⟨c, hcB⟩ ⟨(p (idx u)).1, (p (idx u)).2.1⟩ := by
                simpa [hidx u] using hcu
              simpa [hec, p] using e.map_rel_iff.mpr h1
            rcases hcyc_adj_val 0 (idx u).succ (Fin.succ_pos _) hadj_cyc with hst | ⟨_, hm_eq⟩
            · simp only [Fin.val_zero, Fin.val_succ, zero_add] at hst
              rwa [show idx u = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)]
            · simp only [Fin.val_succ] at hm_eq
              rwa [show idx u = ⟨r + 2 - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          · simpa [L_p, hidx u] using hf_mem (idx u)
    refine ⟨hBad2.trans hdB_two.symm, fun u hu ↦ ?_⟩
    obtain ⟨j, hj⟩ := hp_surj ⟨u, hu⟩
    simpa [L_p, hj] using hall_Lp j

private lemma exists_blockListDecomp_ind :
    ∀ (n : ℕ) {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (L : V → Finset α),
      Fintype.card V = n → G.IsGallaiTree → (∀ v, (L v).card = G.degree v) →
      ¬ G.HasListColoring L →
      ∃ L_B : G.BlockVertex → Finset α, G.IsGallaiBlockListDecomp L L_B := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V α _ G _ L hn hgt hcard hncol; classical
    obtain ⟨hconn, hforest⟩ := isGallaiTree_iff.mp hgt
    by_cases hcut : ∃ v, G.IsCutVertex v
    · obtain ⟨B, -, -, hB, -, ⟨c, ⟨hcB, hc_cut⟩, huniq₀⟩, -⟩ :=
        exists_two_endblocks_of_exists_isCutVertex hconn hcut
      have huniq : ∀ v ∈ B, G.IsCutVertex v → v = c := fun v hv hc ↦ huniq₀ v ⟨hv, hc⟩
      let V' : Set V := (B \ {c})ᶜ; let G' : SimpleGraph V' := G.induce V'
      have hcV' : c ∈ V' := fun h ↦ h.2 rfl
      have hconn' : G'.Connected := connected_induce_compl_endblock_noncut hconn hB hcB huniq
      have hgt' : G'.IsGallaiTree := isGallaiTree_endblockCompl hgt hB hcB hc_cut huniq
      have : Nontrivial V := by
        have hex : ∃ w, G.Adj c w := by by_contra h; push Not at h; exact hc_cut.not_isIsolated h
        obtain ⟨w, hadj⟩ := hex; exact ⟨⟨c, w, hadj.ne⟩⟩
      let B_v : G.BlockVertex := ⟨B, hB⟩
      set d_B : ℕ := (G.induce B).chromaticNumber.toNat - 1
      have hreg_B : (G.induce B).IsRegularOfDegree d_B := hforest.isRegularOfDegree_block B_v
      have hLu_card : ∀ u ∈ B \ {c}, (L u).card = d_B := fun u ⟨huB, huc⟩ ↦ by
        rw [hcard u, ← degree_induce_eq_of_forall_adj_mem (S := B) ⟨u, huB⟩
          (fun y hadj ↦ forall_adj_mem_isBlock_of_not_isCutVertex hB huB
            (fun hc' ↦ huc (huniq u huB hc')) hadj), hreg_B ⟨u, huB⟩]
      have hdeg_V' : ∀ w : V', w.1 ≠ c → G'.degree w = G.degree w.1 := fun w hwc ↦
        degree_induce_eq_of_forall_adj_mem w fun y hadj ⟨hyB, hyc⟩ ↦
          w.2 ⟨forall_adj_mem_isBlock_of_not_isCutVertex hB hyB
            (fun hc' ↦ hyc (huniq y hyB hc')) hadj.symm, hwc⟩
      have hdeg_c : G.degree c = G'.degree ⟨c, hcV'⟩ + d_B := by
        rw [degree_cut_eq_endblock_add hcB, hreg_B ⟨c, hcB⟩]
      let L_red (z : α) : (B \ {c} : Set V) → Finset α :=
        fun u ↦ if G.Adj c u.1 then (L u.1).erase z else L u.1
      let S : Finset α := (L c).filter fun z ↦ (G.induce (B \ {c})).HasListColoring (L_red z)
      let Bad : Finset α := (L c).filter fun z ↦ ¬ (G.induce (B \ {c})).HasListColoring (L_red z)
      have hS_Bad_card : S.card + Bad.card = G'.degree ⟨c, hcV'⟩ + d_B := by
        rw [Finset.card_filter_add_card_filter_not, hcard c, hdeg_c]
      let L' : V' → Finset α := fun w ↦ if w.1 = c then S else L w.1
      have hncol' : ¬ G'.HasListColoring L' := fun hcol' ↦ by
        obtain ⟨φ', hφ'⟩ := hasListColoring_iff.mp hcol'
        have hcS : φ' ⟨c, hcV'⟩ ∈ S := by simpa [L'] using hφ' ⟨c, hcV'⟩
        obtain ⟨_, hcolB⟩ := Finset.mem_filter.mp hcS
        obtain ⟨φ_B, hφB⟩ := hasListColoring_iff.mp hcolB
        apply hncol; refine hasListColoring_iff.mpr
          ⟨Coloring.mk (fun v ↦ if hv : v ∈ V' then φ' ⟨v, hv⟩
              else φ_B ⟨v, by_contra fun h ↦ hv h⟩) ?_, fun v ↦ ?_⟩
        · intro x y hxy; by_cases hx : x ∈ V' <;> by_cases hy : y ∈ V'
          · simp only [hx, hy, ↓reduceDIte]; exact φ'.valid hxy
          · simp only [hx, hy, ↓reduceDIte]
            have hyBc : y ∈ B \ {c} := by_contra fun h ↦ hy h
            have hxc : x = c := by_contra fun hxc ↦ hx ⟨forall_adj_mem_isBlock_of_not_isCutVertex
              hB hyBc.1 (fun hc' ↦ hyBc.2 (huniq y hyBc.1 hc')) hxy.symm, hxc⟩
            subst hxc; have hmem := hφB ⟨y, hyBc⟩
            simp only [L_red, hxy, ↓reduceIte, Finset.mem_erase] at hmem; exact hmem.1.symm
          · simp only [hx, hy, ↓reduceDIte]
            have hxBc : x ∈ B \ {c} := by_contra fun h ↦ hx h
            have hyc : y = c := by_contra fun hyc ↦ hy ⟨forall_adj_mem_isBlock_of_not_isCutVertex
              hB hxBc.1 (fun hc' ↦ hxBc.2 (huniq x hxBc.1 hc')) hxy, hyc⟩
            subst hyc; have hmem := hφB ⟨x, hxBc⟩
            simp only [L_red, hxy.symm, ↓reduceIte, Finset.mem_erase] at hmem; exact hmem.1
          · simp only [hx, hy, ↓reduceDIte]; exact φ_B.valid hxy
        · by_cases hv : v ∈ V'
          · change (if h : v ∈ V' then φ' ⟨v, h⟩ else _) ∈ L v; simp only [hv, ↓reduceDIte]
            by_cases hvc : v = c
            · exact hvc ▸ (Finset.mem_filter.mp hcS).1
            · simpa [L', hvc] using hφ' ⟨v, hv⟩
          · change (if h : v ∈ V' then φ' ⟨v, h⟩ else _) ∈ L v; simp only [hv, ↓reduceDIte]
            have hmem := hφB ⟨v, by_contra fun h ↦ hv h⟩
            dsimp only [L_red] at hmem; split_ifs at hmem
            · exact Finset.mem_of_mem_erase hmem
            · exact hmem
      have hS_le : S.card ≤ G'.degree ⟨c, hcV'⟩ := by
        by_contra hgt_S; push Not at hgt_S
        refine hncol' (hasListColoring_of_connected_of_exists_degree_lt hconn' (fun w ↦ ?_)
          ⟨⟨c, hcV'⟩, by simpa [L'] using hgt_S⟩)
        by_cases hwc : w.1 = c
        · rw [show w = ⟨c, hcV'⟩ from Subtype.ext hwc]; simpa [L'] using hgt_S.le
        · simp [L', hwc, hcard w.1, hdeg_V' w hwc]
      obtain ⟨hBad_card, hall_Bad⟩ := gallai_endblock_bad_colors
        (isGallaiForest_iff.mp hforest B hB) (hB.nontrivial_of_connected hconn) hcB hLu_card Bad
        (by omega) fun z hz ↦ (Finset.mem_filter.mp hz).2
      have hS_card : S.card = G'.degree ⟨c, hcV'⟩ := by omega
      have hBad_sub_Lc : Bad ⊆ L c := Finset.filter_subset _ _
      have hS_eq : S = L c \ Bad := by
        ext z; simp only [S, Bad, Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1, fun ⟨_, hn⟩ ↦ hn h.2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by_contra fun hn ↦ h2 ⟨h1, hn⟩⟩⟩
      have hcard' : ∀ w : V', (L' w).card = G'.degree w := fun w ↦
        if hwc : w.1 = c then by
          rw [show w = ⟨c, hcV'⟩ from Subtype.ext hwc]; simpa [L'] using hS_card
        else by simp [L', hwc, hcard w.1, hdeg_V' w hwc]
      obtain ⟨u₀, hu₀B, hu₀_ncut⟩ := IsEndblock.exists_mem_not_isCutVertex
        (isEndblock_of_existsUnique_isCutVertex hB ⟨c, ⟨hcB, hc_cut⟩, huniq₀⟩)
      have hcard_lt : Fintype.card V' < n := hn ▸
        Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ let ⟨z, hz⟩ := hsurj u₀; z.2 (hz ▸ ⟨hu₀B, fun h ↦ hu₀_ncut (h ▸ hc_cut)⟩)
      obtain ⟨L'_B, hdecomp'⟩ := ih _ hcard_lt G' L' rfl hgt' hcard' hncol'
      let eqv := endblockComplBlockEquiv hconn hB hcB hc_cut huniq
      let L_B : G.BlockVertex → Finset α :=
        fun D ↦ if hDB : D.1 = B then Bad else L'_B (eqv.symm ⟨D, hDB⟩)
      refine ⟨L_B, fun D ↦ ?_, fun v ↦ ?_⟩
      · by_cases hDB : D.1 = B
        · have hDeq : D = B_v := Subtype.ext hDB; subst hDeq
          dsimp only [L_B, B_v]; rw [dite_eq_left rfl, hBad_card]
          have h2 : 2 ≤ (G.induce B).chromaticNumber.toNat :=
            hgt.two_le_chromaticNumber_toNat_block ⟨B, hB⟩
          omega
        · dsimp only [L_B]; rw [dite_eq_right hDB]
          let E' := eqv.symm ⟨D, hDB⟩
          obtain ⟨ψ⟩ := isoInduce_endblockComplBlockEquiv hconn hB hcB hc_cut huniq E'
          have h1 := hdecomp'.1 E'
          rwa [chromaticNumber_congr ψ, show (eqv E').1 = D by simp [E']] at h1
      · by_cases hvV' : v ∈ V'
        · by_cases hvc : v = c
          · subst hvc; ext a; simp only [Finset.mem_coe, Set.mem_iUnion]
            constructor
            · intro ha; by_cases haBad : a ∈ Bad
              · exact ⟨⟨B_v, hcB⟩, by dsimp [L_B, B_v]; rwa [dite_eq_left rfl]⟩
              · have haS : a ∈ (L' ⟨v, hcV'⟩ : Set α) := by
                  simp [L', hS_eq, ha, haBad]
                rw [hdecomp'.2 ⟨v, hcV'⟩, Set.mem_iUnion] at haS
                obtain ⟨⟨E', hcE'⟩, haE'⟩ := haS
                let D := (eqv E').1; have hDB : D.1 ≠ B := (eqv E').2
                have hcD : v ∈ D.1 :=
                  (mem_endblockComplBlockEquiv_iff hconn hB hcB hc_cut huniq E' ⟨v, hcV'⟩).mpr hcE'
                refine ⟨⟨D, hcD⟩, ?_⟩
                dsimp only [L_B]; rw [dite_eq_right hDB]
                have hsym : eqv.symm ⟨D, hDB⟩ = E' := eqv.symm_apply_apply E'
                rwa [hsym]
            · rintro ⟨⟨D, hcD⟩, haD⟩
              by_cases hDB : D.1 = B
              · dsimp only [L_B] at haD; rw [dite_eq_left hDB] at haD
                exact hBad_sub_Lc haD
              · dsimp only [L_B] at haD; rw [dite_eq_right hDB] at haD
                let E' := eqv.symm ⟨D, hDB⟩
                have hcE' : (⟨v, hcV'⟩ : V') ∈ E'.1 := by
                  rw [← mem_endblockComplBlockEquiv_iff hconn hB hcB hc_cut huniq E' ⟨v, hcV'⟩,
                    eqv.apply_symm_apply]; exact hcD
                have haL' : a ∈ (L' ⟨v, hcV'⟩ : Set α) := by
                  rw [hdecomp'.2 ⟨v, hcV'⟩, Set.mem_iUnion]; exact ⟨⟨E', hcE'⟩, haD⟩
                simp only [L', ↓reduceIte, hS_eq, Finset.coe_sdiff] at haL'
                exact haL'.1
          · have hvB : v ∉ B := fun hvB ↦ hvV' ⟨hvB, hvc⟩
            have hLv : (L v : Set α) = (L' ⟨v, hvV'⟩ : Set α) := by simp [L', hvc]
            rw [hLv, hdecomp'.2 ⟨v, hvV'⟩]; ext a; simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨⟨E', hvE'⟩, haE'⟩
              let D := (eqv E').1; have hDB : D.1 ≠ B := (eqv E').2
              have hvD : v ∈ D.1 :=
                (mem_endblockComplBlockEquiv_iff hconn hB hcB hc_cut huniq E' ⟨v, hvV'⟩).mpr hvE'
              refine ⟨⟨D, hvD⟩, ?_⟩
              dsimp only [L_B]; rw [dite_eq_right hDB]
              have hsym : eqv.symm ⟨D, hDB⟩ = E' := eqv.symm_apply_apply E'
              rwa [hsym]
            · rintro ⟨⟨D, hvD⟩, haD⟩
              have hDB : D.1 ≠ B := fun hEq ↦ hvB (hEq ▸ hvD)
              dsimp only [L_B] at haD; rw [dite_eq_right hDB] at haD
              let E' := eqv.symm ⟨D, hDB⟩
              have hvE' : (⟨v, hvV'⟩ : V') ∈ E'.1 := by
                rw [← mem_endblockComplBlockEquiv_iff hconn hB hcB hc_cut huniq E' ⟨v, hvV'⟩,
                  eqv.apply_symm_apply]; exact hvD
              exact ⟨⟨E', hvE'⟩, haD⟩
        · have hvBc : v ∈ B \ {c} := by_contra fun h ↦ hvV' h
          rw [hall_Bad v hvBc]; ext a; simp only [Set.mem_iUnion]
          refine ⟨fun ha ↦ ⟨⟨B_v, hvBc.1⟩, by dsimp [L_B, B_v]; rwa [dite_eq_left rfl]⟩, ?_⟩
          rintro ⟨⟨D, hvD⟩, haD⟩
          have hDB : D.1 = B := by_contra fun hne ↦
            hvBc.2 (huniq v hvBc.1 (D.2.isCutVertex_of_ne hB hne hvD hvBc.1))
          dsimp only [L_B] at haD; rwa [dite_eq_left hDB] at haD
    · push Not at hcut
      let B_u : G.BlockVertex := ⟨Set.univ, isBlock_univ_of_forall_not_isCutVertex hconn hcut⟩
      have hreg_u : G.IsRegularOfDegree ((G.induce B_u.1).chromaticNumber.toNat - 1) := fun v ↦ by
        rw [← G.induceUnivIso.symm.degree_eq v]
        exact hforest.isRegularOfDegree_block B_u ⟨v, Set.mem_univ v⟩
      obtain ⟨v₀⟩ := hconn.nonempty
      have hL_const : ∀ v : V, L v = L v₀ := fun v ↦ by
        obtain ⟨p⟩ := hconn v v₀
        induction p with
        | nil => rfl
        | cons hxy _ ihp =>
          exact (list_eq_of_adj_of_not_isCutVertex hconn hcut hreg_u hcard hncol hxy).trans ihp
      refine ⟨fun _ ↦ L v₀, fun D ↦ ?_, fun v ↦ ?_⟩
      · have hDeq : D = B_u :=
          Subtype.ext ((isBlock_iff_eq_univ_of_forall_not_isCutVertex hconn hcut).mp D.2)
        subst hDeq; dsimp only
        have h1 := hforest.one_le_chromaticNumber_toNat_block B_u
        have h2 := hreg_u v₀; have h3 := hcard v₀; omega
      · rw [hL_const v]; ext a; simp only [Set.mem_iUnion]
        exact ⟨fun ha ↦ ⟨⟨B_u, Set.mem_univ v⟩, ha⟩, fun ⟨_, ha⟩ ↦ ha⟩

/-- **Borodin (1977) / Erdős–Rubin–Taylor (1979) Block-List Characterization**: for any finite
connected simple graph `G` and any supervalent list assignment `L : V → Finset α`
(`G.IsSupervalent L`), `G` admits no `L`-list coloring if and only if `(L v).card = G.degree v`
for all `v : V`, `G` is a Gallai tree, and `L` admits a Gallai block-list decomposition `L_B`. -/
theorem not_hasListColoring_iff_of_isSupervalent [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hsup : G.IsSupervalent L) :
    ¬ G.HasListColoring L ↔
      (∀ v, (L v).card = G.degree v) ∧ G.IsGallaiTree ∧
        ∃ L_B : G.BlockVertex → Finset α, G.IsGallaiBlockListDecomp L L_B := by
  constructor
  · intro hncol
    have hcard : ∀ v, (L v).card = G.degree v := fun v ↦
      le_antisymm (by_contra fun hgt_v ↦ hncol
        (hasListColoring_of_connected_of_exists_degree_lt hconn (isSupervalent_iff.mp hsup)
          ⟨v, Nat.lt_of_not_le hgt_v⟩)) (isSupervalent_iff.mp hsup v)
    have hgt : G.IsGallaiTree := by_contra fun hng ↦
      hncol (hasListColoring_of_connected_of_not_isGallaiTree hconn hng
        (isSupervalent_iff.mp hsup))
    exact ⟨hcard, hgt, exists_blockListDecomp_ind (Fintype.card V) G L rfl hgt hcard hncol⟩
  · rintro ⟨_, hgt, L_B, hdecomp⟩
    exact hdecomp.not_hasListColoring hgt

end BorodinERT

/-! ### 4. List-Coloring Brooks' Theorem -/

section ListBrooks

variable {V α : Type*}

/-- **List-Coloring Brooks' Theorem**: every finite connected simple graph `G` that is neither
complete (`G ≠ ⊤`) nor an odd cycle (`¬ G.IsOddCycle`) admits an `L`-list coloring for every list
assignment `L : V → Finset α` satisfying `G.maxDegree ≤ (L v).card` for all `v : V`. -/
theorem hasListColoring_of_connected_of_ne_top_of_not_isOddCycle [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hntop : G ≠ ⊤)
    (hnodd : ¬ G.IsOddCycle) (hL : ∀ v, G.maxDegree ≤ (L v).card) : G.HasListColoring L := by
  classical
  have hsup : G.IsSupervalent L :=
    isSupervalent_iff.mpr fun v ↦ (G.degree_le_maxDegree v).trans (hL v)
  by_contra hncol
  obtain ⟨hcard, hgt, -⟩ := (not_hasListColoring_iff_of_isSupervalent hconn hsup).mp hncol
  obtain ⟨_, hforest⟩ := isGallaiTree_iff.mp hgt
  have hreg_max : ∀ v : V, G.degree v = G.maxDegree := fun v ↦
    le_antisymm (G.degree_le_maxDegree v) (hcard v ▸ hL v)
  by_cases hcut : ∃ v, G.IsCutVertex v
  · obtain ⟨B, -, -, hB, -, ⟨c, ⟨hcB, hc_cut⟩, huniq₀⟩, -⟩ :=
      exists_two_endblocks_of_exists_isCutVertex hconn hcut
    obtain ⟨u, huB, hu_ncut⟩ := IsEndblock.exists_mem_not_isCutVertex
      (isEndblock_of_existsUnique_isCutVertex hB ⟨c, ⟨hcB, hc_cut⟩, huniq₀⟩)
    have hdeg_u : G.degree u = (G.induce B).degree ⟨u, huB⟩ :=
      (degree_induce_eq_of_forall_adj_mem ⟨u, huB⟩ fun y hadj ↦
        forall_adj_mem_isBlock_of_not_isCutVertex hB huB hu_ncut hadj).symm
    have hreg_B := hforest.isRegularOfDegree_block ⟨B, hB⟩
    have hdeg_Bc : (G.induce B).degree ⟨u, huB⟩ = (G.induce B).degree ⟨c, hcB⟩ :=
      (hreg_B ⟨u, huB⟩).trans (hreg_B ⟨c, hcB⟩).symm
    obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hcB₁, hcB₂⟩ := hc_cut.exists_isBlock_ne
    obtain ⟨D, hD, hDB, hcD⟩ : ∃ D, G.IsBlock D ∧ D ≠ B ∧ c ∈ D :=
      if h1 : B₁ = B then ⟨B₂, hB₂, h1 ▸ hB₁₂.symm, hcB₂⟩ else ⟨B₁, hB₁, h1, hcB₁⟩
    obtain ⟨w, hwD, hcw⟩ := hD.exists_adj_of_ne hB hDB hcD hcB
    have hw_notB : w ∉ B := fun hwB ↦
      hcw.ne' (hD.inter_subsingleton hB hDB ⟨hwD, hwB⟩ ⟨hcD, hcB⟩)
    have hdeg_G'_pos : 1 ≤ (G.induce ((B \ {c})ᶜ : Set V)).degree ⟨c, fun h ↦ h.2 rfl⟩ := by
      rw [← card_neighborSet_eq_degree]
      exact Fintype.card_pos_iff.mpr ⟨⟨⟨w, fun h ↦ hw_notB h.1⟩, hcw⟩⟩
    have hdeg_c := degree_cut_eq_endblock_add (G := G) hcB
    have hmax_u := hreg_max u; have hmax_c := hreg_max c
    omega
  · push Not at hcut
    have hBu : G.IsBlock Set.univ := isBlock_univ_of_forall_not_isCutVertex hconn hcut
    rcases isGallaiForest_iff.mp hforest Set.univ hBu with hcl | hodd
    · exact hntop (eq_top_iff.mpr fun x y hxy ↦ hcl (Set.mem_univ x) (Set.mem_univ y) hxy)
    · exact hnodd ((G.induceUnivIso.isOddCycle_iff).mp hodd)

/-- **List-Coloring Brooks' Theorem (`Δ ≥ 3` form)**: every finite connected non-complete simple
graph `G` with `3 ≤ G.maxDegree` admits an `L`-list coloring whenever `G.maxDegree ≤ (L v).card`
for all `v : V`. -/
theorem hasListColoring_of_connected_of_ne_top_of_three_le_maxDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected)
    (hntop : G ≠ ⊤) (hmax : 3 ≤ G.maxDegree) (hL : ∀ v, G.maxDegree ≤ (L v).card) :
    G.HasListColoring L := by
  refine hasListColoring_of_connected_of_ne_top_of_not_isOddCycle hconn hntop (fun hodd ↦ ?_) hL
  have hle : G.maxDegree ≤ 2 :=
    G.maxDegree_le_of_forall_degree_le 2 fun v ↦ (hodd.isRegularOfDegree_two v).le
  omega

end ListBrooks

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive endblock witness (with `1` cut vertex): `{0, 1}` is an endblock of `pathGraph 3`. -/
theorem isEndblock_pathGraph_three_left :
    (pathGraph 3).IsEndblock ({0, 1} : Set (Fin 3)) :=
  SimpleGraph.IsLeafBlock.isEndblock isLeafBlock_pathGraph_three_left

/-- Positive endblock witness (with `0` cut vertices, hence not a leaf block): `Set.univ` is an
endblock of `completeGraph (Fin 3)`. -/
theorem isEndblock_univ_completeGraph_fin3 :
    (completeGraph (Fin 3)).IsEndblock Set.univ :=
  isEndblock_of_forall_not_isCutVertex isBlock_univ_completeGraph_fin3 fun v _ ↦
    not_isCutVertex_completeGraph v

/-- Negative endblock witness: on `pathGraph 4` (`0 - 1 - 2 - 3`), the middle bridge `{1, 2}` is a
block containing two distinct cut vertices (`1` and `2`), hence is not an endblock. -/
theorem not_isEndblock_pathGraph_four_middle :
    ¬ (pathGraph 4).IsEndblock ({1, 2} : Set (Fin 4)) := by
  have hB01 : (pathGraph 4).IsBlock ({0, 1} : Set (Fin 4)) :=
    (isAcyclic_pathGraph 4).isBlock_pair (by decide : (pathGraph 4).Adj 0 1)
  have hB12 : (pathGraph 4).IsBlock ({1, 2} : Set (Fin 4)) :=
    (isAcyclic_pathGraph 4).isBlock_pair (by decide : (pathGraph 4).Adj 1 2)
  have hB23 : (pathGraph 4).IsBlock ({2, 3} : Set (Fin 4)) :=
    (isAcyclic_pathGraph 4).isBlock_pair (by decide : (pathGraph 4).Adj 2 3)
  have hcut1 : (pathGraph 4).IsCutVertex (1 : Fin 4) :=
    hB01.isCutVertex_of_ne hB12 (fun h ↦ by
      have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
      simp at this) (by simp) (by simp)
  have hcut2 : (pathGraph 4).IsCutVertex (2 : Fin 4) :=
    hB12.isCutVertex_of_ne hB23 (fun h ↦ by
      have : (1 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ by simp
      simp at this) (by simp) (by simp)
  intro hend
  exact absurd (hend.subsingleton_cutVertex ⟨by simp, hcut1⟩ ⟨by simp, hcut2⟩) (by decide)

/-- `pathGraph 3` is a Gallai tree (its two blocks `{0, 1}` and `{1, 2}` are cliques). -/
theorem isGallaiTree_pathGraph_three : (pathGraph 3).IsGallaiTree := by
  refine isGallaiTree_iff.mpr ⟨connected_pathGraph_three, isGallaiForest_iff.mpr fun B hB ↦ ?_⟩
  rcases isBlock_pathGraph_three_iff.mp hB with rfl | rfl <;> left <;>
    (intro x hx y hy hxy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy;
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hxy rfl).elim | decide)

/-- Supervalence of the obstructed list assignment `![{0}, {0, 1}, {1}]` on `pathGraph 3`. -/
theorem isSupervalent_pathGraph_three_bad :
    (pathGraph 3).IsSupervalent (![{0}, {0, 1}, {1}] : Fin 3 → Finset ℕ) := by
  rw [isSupervalent_iff]; intro v; fin_cases v <;> decide

/-- Explicit Gallai block-list decomposition of `![{0}, {0, 1}, {1}]` on `pathGraph 3` assigning
`{0}` to block `{0, 1}` and `{1}` to block `{1, 2}`. -/
theorem exists_isGallaiBlockListDecomp_pathGraph_three_bad :
    ∃ L_B : (pathGraph 3).BlockVertex → Finset ℕ,
      (pathGraph 3).IsGallaiBlockListDecomp (![{0}, {0, 1}, {1}] : Fin 3 → Finset ℕ) L_B := by
  classical
  refine ⟨fun B ↦ if (0 : Fin 3) ∈ B.1 then {0} else {1}, fun B ↦ ?_, fun v ↦ ?_⟩
  · have : Fintype B.1 := Fintype.ofFinite B.1
    rcases isBlock_pathGraph_three_iff.mp B.2 with hB | hB
    · have hcl : (pathGraph 3).IsClique B.1 := by
        rw [hB]; intro x hx y hy hxy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact (hxy rfl).elim | decide
      have hcard : Fintype.card B.1 = 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hB]
        exact Set.ncard_pair (by decide)
      rw [chromaticNumber_induce_of_isClique hcl, hcard, ENat.toNat_natCast]
      have h0 : (0 : Fin 3) ∈ B.1 := hB ▸ by simp
      simp [h0]
    · have hcl : (pathGraph 3).IsClique B.1 := by
        rw [hB]; intro x hx y hy hxy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact (hxy rfl).elim | decide
      have hcard : Fintype.card B.1 = 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hB]
        exact Set.ncard_pair (by decide)
      rw [chromaticNumber_induce_of_isClique hcl, hcard, ENat.toNat_natCast]
      have h0 : (0 : Fin 3) ∉ B.1 := by rw [hB]; decide
      simp [h0]
  · have hB01 : (pathGraph 3).IsBlock ({0, 1} : Set (Fin 3)) :=
      isBlock_pathGraph_three_iff.mpr (Or.inl rfl)
    have hB12 : (pathGraph 3).IsBlock ({1, 2} : Set (Fin 3)) :=
      isBlock_pathGraph_three_iff.mpr (Or.inr rfl)
    ext a; simp only [Finset.mem_coe, Set.mem_iUnion]
    fin_cases v
    · refine ⟨fun ha ↦ ⟨⟨⟨{0, 1}, hB01⟩, by simp⟩, ?_⟩, fun ⟨⟨B, h0B⟩, ha⟩ ↦ ?_⟩
      · have ha0 : a = 0 := by simpa using ha
        simp [ha0]
      · have h0 : (0 : Fin 3) ∈ B.1 := h0B
        dsimp only at ha
        rw [ite_eq_left h0] at ha
        have ha0 : a = 0 := Finset.mem_singleton.mp ha
        simp [ha0]
    · refine ⟨fun ha ↦ ?_, fun ⟨⟨B, _⟩, ha⟩ ↦ ?_⟩
      · have ha01 : a = 0 ∨ a = 1 := by simpa using ha
        rcases ha01 with rfl | rfl
        · exact ⟨⟨⟨{0, 1}, hB01⟩, by simp⟩, by simp⟩
        · exact ⟨⟨⟨{1, 2}, hB12⟩, by simp⟩, by simp⟩
      · by_cases h0 : (0 : Fin 3) ∈ B.1 <;> simp_all
    · refine ⟨fun ha ↦ ⟨⟨⟨{1, 2}, hB12⟩, by simp⟩, ?_⟩, fun ⟨⟨B, h2B⟩, ha⟩ ↦ ?_⟩
      · have ha1 : a = 1 := by simpa using ha
        simp [ha1]
      · have h0 : (0 : Fin 3) ∉ B.1 := by
          rcases isBlock_pathGraph_three_iff.mp B.2 with hB | hB
          · rw [hB] at h2B; simp at h2B
          · rw [hB]; decide
        dsimp only at ha
        rw [ite_eq_right h0] at ha
        have ha1 : a = 1 := Finset.mem_singleton.mp ha
        simp [ha1]

/-- Negative colorability witness on `pathGraph 3`: `![{0}, {0, 1}, {1}]` is supervalent yet admits
no list coloring. -/
theorem not_hasListColoring_pathGraph_three_bad :
    ¬ (pathGraph 3).HasListColoring (![{0}, {0, 1}, {1}] : Fin 3 → Finset ℕ) := by
  obtain ⟨L_B, hdecomp⟩ := exists_isGallaiBlockListDecomp_pathGraph_three_bad
  exact hdecomp.not_hasListColoring isGallaiTree_pathGraph_three

/-- Positive colorability witness on `pathGraph 3`: `![{0}, {0, 1}, {0}]` has exact degree list
sizes `(1, 2, 1)` on the Gallai tree `pathGraph 3` and admits a proper list coloring. -/
theorem hasListColoring_pathGraph_three_good :
    (pathGraph 3).HasListColoring (![{0}, {0, 1}, {0}] : Fin 3 → Finset ℕ) := by
  refine hasListColoring_iff.mpr ⟨Coloring.mk ![0, 1, 0] fun {u v} huv ↦ ?_, fun v ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> revert huv <;> decide
  · fin_cases v <;> decide

/-- Negative decomposition witness on `pathGraph 3`: `![{0}, {0, 1}, {0}]` admits no Gallai
block-list decomposition. -/
theorem not_exists_isGallaiBlockListDecomp_pathGraph_three_good :
    ¬ ∃ L_B : (pathGraph 3).BlockVertex → Finset ℕ,
      (pathGraph 3).IsGallaiBlockListDecomp (![{0}, {0, 1}, {0}] : Fin 3 → Finset ℕ) L_B :=
  fun ⟨_, hdecomp⟩ ↦
    hdecomp.not_hasListColoring isGallaiTree_pathGraph_three hasListColoring_pathGraph_three_good

/-- Positive list-Brooks witness on `cycleGraph 4`: every list assignment with `2 ≤ (L v).card` at
every vertex admits a proper list coloring. -/
theorem hasListColoring_cycleGraph_four_of_two_le_card {α : Type*} {L : Fin 4 → Finset α}
    (hL : ∀ v, 2 ≤ (L v).card) : (cycleGraph 4).HasListColoring L := by
  refine hasListColoring_of_connected_of_ne_top_of_not_isOddCycle connected_cycleGraph_four
    (fun htop ↦ (by decide : ¬ (cycleGraph 4).Adj 0 2) (by rw [htop]; decide))
    not_isOddCycle_cycleGraph_four fun v ↦ ?_
  have hmax : (cycleGraph 4).maxDegree ≤ 2 :=
    (cycleGraph 4).maxDegree_le_of_forall_degree_le 2 fun w ↦ by fin_cases w <;> decide
  exact hmax.trans (hL v)

/-- Hypothesis-sharpness witness (`¬ G.IsOddCycle` in list-Brooks): `cycleGraph 5` is connected,
`cycleGraph 5 ≠ ⊤`, and `(cycleGraph 5).maxDegree = 2`, yet admits no `{0, 1}`-list coloring. -/
theorem not_hasListColoring_cycleGraph_five_pair :
    ¬ (cycleGraph 5).HasListColoring (fun _ : Fin 5 ↦ ({0, 1} : Finset ℕ)) := by
  intro hcol; obtain ⟨c, hc⟩ := hasListColoring_iff.mp hcol
  let col : (cycleGraph 5).Coloring (Fin 2) :=
    Coloring.mk (fun v ↦ if c v = 0 then 0 else 1) fun {u v} huv heq ↦ c.valid huv <| by
      have hu := hc u; have hv := hc v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all
  have hle := col.colorable.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩] at hle
  exact absurd hle (by decide)

/-- Hypothesis-sharpness witness (`G ≠ ⊤` in list-Brooks for `Δ ≥ 3`): `⊤ : SimpleGraph (Fin 4)`
is connected, not an odd cycle, and has `maxDegree = 3`, yet admits no `{0, 1, 2}`-list
coloring. -/
theorem not_hasListColoring_top_four_triple :
    ¬ (⊤ : SimpleGraph (Fin 4)).HasListColoring (fun _ : Fin 4 ↦ ({0, 1, 2} : Finset ℕ)) := by
  intro hcol; obtain ⟨c, hc⟩ := hasListColoring_iff.mp hcol
  have hinj : Function.Injective c := fun u v heq ↦ by by_contra hne; exact c.valid hne heq
  have hle := Finset.card_le_card (s := Finset.univ.image c) (t := {0, 1, 2}) fun z hz ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hz; exact hc v
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
  exact absurd hle (by decide)

end Witnesses

end SimpleGraph
