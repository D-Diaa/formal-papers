module

public import PaperLib.Combinatorics.GeneralPosition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Maximal General Position Sets, Lower General Position Number, Trees, and Multipartite Graphs

This module develops maximal general position sets, the *lower general position number*
$\mathrm{gp}^{-}(G)$, and exact general position and lower general position formulas for trees
and complete multipartite graphs:

1. **Maximal general position sets (`SimpleGraph.IsMaximalGeneralPositionSet`)**:
   equivalence with non-extendability by a single vertex, finite extension of any general
   position set to a maximal one, and graph isomorphism transport.
2. **Lower general position number (`SimpleGraph.lowerGeneralPositionNumber`)**:
   finite attainment by a maximal general position set, the sandwich inequalities
   $\mathrm{gp}^{-}(G) \le \mathrm{gp}(G) \le |V(G)|$, universal lower bound
   $2 \le \mathrm{gp}^{-}(G)$ whenever $|V(G)| \ge 2$, and isomorphism invariance.
3. **Exact formula on trees (Manuel--Klav\v{z}ar)**:
   equivalence `T.IsSimplicial v ↔ T.IsLeaf v` on any nontrivial tree,
   `T.simplicialVerts = T.leafSet`, and
   $\mathrm{gp}(T) = |L(T)|$ for every finite nontrivial tree $T$.
4. **Complete multipartite graphs (Klav\v{z}ar--Neethu--Chandran)**:
   exact shortest-path distances, classification of general position and maximal general position
   sets in `completeMultipartiteGraph V`, and exact formulas for $\mathrm{gp}(K_{r_1,\dots,r_t})$
   and $\mathrm{gp}^{-}(K_{r_1,\dots,r_t})$.
5. **Concrete witnesses**:
   exact evaluations on `pathGraph 4` and `completeBipartiteGraph (Fin 2) (Fin 3)`.

## Main declarations

- **Maximal general position sets**: `SimpleGraph.IsMaximalGeneralPositionSet`,
  `SimpleGraph.isMaximalGeneralPositionSet_def`, `SimpleGraph.isMaximalGeneralPositionSet_iff`,
  `SimpleGraph.isMaximalGeneralPositionSet_iff_not_insert`,
  `SimpleGraph.IsMaximalGeneralPositionSet.isGeneralPositionSet`,
  `SimpleGraph.IsGeneralPositionSet.exists_superset_isMaximalGeneralPositionSet`,
  `SimpleGraph.Iso.isMaximalGeneralPositionSet_image_iff`,
  `SimpleGraph.Iso.isMaximalGeneralPositionSet_preimage_iff`.
- **Lower general position number**: `SimpleGraph.lowerGeneralPositionNumber`,
  `SimpleGraph.lowerGeneralPositionNumber_def`,
  `SimpleGraph.IsMaximalGeneralPositionSet.lowerGeneralPositionNumber_le_card`,
  `SimpleGraph.IsMaximalGeneralPositionSet.lowerGeneralPositionNumber_le`,
  `SimpleGraph.exists_isMaximalGeneralPositionSet_ncard_eq`,
  `SimpleGraph.lowerGeneralPositionNumber_le_generalPositionNumber`,
  `SimpleGraph.lowerGeneralPositionNumber_le_card`,
  `SimpleGraph.two_le_lowerGeneralPositionNumber`,
  `SimpleGraph.Iso.lowerGeneralPositionNumber_eq`.
- **Trees**: `SimpleGraph.IsTree.isSimplicial_iff_isLeaf`,
  `SimpleGraph.IsTree.simplicialVerts_eq_leafSet`,
  `SimpleGraph.IsTree.generalPositionNumber_eq_ncard_leafSet`,
  `SimpleGraph.IsTree.generalPositionNumber_eq_card_leafFinset`.
- **Complete multipartite graphs**: `SimpleGraph.completeMultipartiteGraph.edist_eq_one_or_two`,
  `SimpleGraph.completeMultipartiteGraph.dist_eq_one_or_two`,
  `SimpleGraph.completeMultipartiteGraph.isGeneralPositionSet_iff`,
  `SimpleGraph.completeMultipartiteGraph.isMaximalGeneralPositionSet_iff`,
  `SimpleGraph.completeMultipartiteGraph.generalPositionNumber_eq`,
  `SimpleGraph.completeMultipartiteGraph.lowerGeneralPositionNumber_eq`.
- **Witnesses**: `SimpleGraph.lowerGeneralPositionNumber_pathGraph_four`,
  `SimpleGraph.isMaximalGeneralPositionSet_completeBipartiteGraph_left`.
-/

public section

namespace SimpleGraph

/-! ### 1. Maximal General Position Sets and Lower General Position Number -/

section MaximalAndLower

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subset `X ⊆ V` is a *maximal general position set* of `G` if `X` is a general position set
and no proper superset of `X` is a general position set. -/
def IsMaximalGeneralPositionSet (G : SimpleGraph V) (X : Set V) : Prop :=
  G.IsGeneralPositionSet X ∧ ∀ Y : Set V, G.IsGeneralPositionSet Y → X ⊆ Y → Y = X

/-- Definitional expansion of `SimpleGraph.IsMaximalGeneralPositionSet`. -/
lemma isMaximalGeneralPositionSet_def (G : SimpleGraph V) (X : Set V) :
    G.IsMaximalGeneralPositionSet X =
      (G.IsGeneralPositionSet X ∧ ∀ Y : Set V, G.IsGeneralPositionSet Y → X ⊆ Y → Y = X) := by
  rfl

/-- Characterization of `SimpleGraph.IsMaximalGeneralPositionSet`. -/
@[simp, grind =]
theorem isMaximalGeneralPositionSet_iff {X : Set V} :
    G.IsMaximalGeneralPositionSet X ↔
      G.IsGeneralPositionSet X ∧ ∀ Y : Set V, G.IsGeneralPositionSet Y → X ⊆ Y → Y = X := by
  rfl

/-- Every maximal general position set is a general position set. -/
theorem IsMaximalGeneralPositionSet.isGeneralPositionSet {X : Set V}
    (hX : G.IsMaximalGeneralPositionSet X) : G.IsGeneralPositionSet X :=
  hX.1

/-- A subset `X ⊆ V` is a maximal general position set of `G` if and only if `X` is a general
position set and inserting any element outside `X` destroys general position. -/
theorem isMaximalGeneralPositionSet_iff_not_insert {X : Set V} :
    G.IsMaximalGeneralPositionSet X ↔
      G.IsGeneralPositionSet X ∧ ∀ x : V, x ∉ X → ¬ G.IsGeneralPositionSet (insert x X) := by
  refine ⟨fun ⟨hX, hmax⟩ ↦ ⟨hX, fun x hx hins ↦ hx ?_⟩, fun ⟨hX, hno⟩ ↦ ⟨hX, fun Y hY hXY ↦ ?_⟩⟩
  · have heq := hmax (insert x X) hins (Set.subset_insert x X)
    exact heq ▸ Set.mem_insert x X
  · refine Set.Subset.antisymm (fun x hxY ↦ ?_) hXY
    by_contra hxX
    exact hno x hxX (hY.subset (Set.insert_subset hxY hXY))

/-- Every general position set in a finite graph is contained in a maximal general position set. -/
theorem IsGeneralPositionSet.exists_superset_isMaximalGeneralPositionSet [Finite V] {S : Set V}
    (hS : G.IsGeneralPositionSet S) :
    ∃ M : Set V, S ⊆ M ∧ G.IsMaximalGeneralPositionSet M := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let P : Set (Finset V) := {T : Finset V | S ⊆ (T : Set V) ∧ G.IsGeneralPositionSet (T : Set V)}
  have hSfin : S.Finite := S.toFinite
  have hPne : P.Nonempty := ⟨hSfin.toFinset, by simpa [P] using hS⟩
  obtain ⟨M, hM, hmax⟩ := Set.Finite.exists_maximal (Set.toFinite P) hPne
  refine ⟨(M : Set V), hM.1,
    isMaximalGeneralPositionSet_iff_not_insert.mpr ⟨hM.2, fun x hx hins ↦ ?_⟩⟩
  have hmem : insert x M ∈ P := by
    refine ⟨hM.1.trans (Finset.coe_subset.mpr (Finset.subset_insert x M)), ?_⟩
    rw [Finset.coe_insert]
    exact hins
  have hsub : insert x M ⊆ M := hmax hmem (Finset.subset_insert x M)
  exact hx (Finset.mem_coe.mpr ((Finset.insert_subset_iff.mp hsub).1))

private lemma iso_isMaximalGeneralPositionSet_image (e : G ≃g H) {X : Set V}
    (hX : G.IsMaximalGeneralPositionSet X) : H.IsMaximalGeneralPositionSet (e '' X) := by
  refine ⟨e.isGeneralPositionSet_image_iff.mpr hX.1, fun Y hY hsub ↦ ?_⟩
  have hpre : G.IsGeneralPositionSet (e.symm '' Y) := e.symm.isGeneralPositionSet_image_iff.mpr hY
  have hXpre : X ⊆ e.symm '' Y := fun x hx ↦ ⟨e x, hsub (Set.mem_image_of_mem e hx), by simp⟩
  have heq := hX.2 (e.symm '' Y) hpre hXpre
  have himg := congrArg (fun S : Set V ↦ (e '' S)) heq
  simpa [Set.image_image] using himg

/-- Graph isomorphisms preserve maximal general position sets under image. -/
theorem Iso.isMaximalGeneralPositionSet_image_iff (e : G ≃g H) {X : Set V} :
    H.IsMaximalGeneralPositionSet (e '' X) ↔ G.IsMaximalGeneralPositionSet X :=
  ⟨fun h ↦ by simpa [Set.image_image] using iso_isMaximalGeneralPositionSet_image e.symm h,
    iso_isMaximalGeneralPositionSet_image e⟩

/-- Graph isomorphisms preserve maximal general position sets under preimage. -/
theorem Iso.isMaximalGeneralPositionSet_preimage_iff (e : G ≃g H) {Y : Set W} :
    G.IsMaximalGeneralPositionSet (e ⁻¹' Y) ↔ H.IsMaximalGeneralPositionSet Y := by
  have himg : e '' (e ⁻¹' Y) = Y := Set.image_preimage_eq Y e.surjective
  simpa [himg] using (e.isMaximalGeneralPositionSet_image_iff (X := e ⁻¹' Y)).symm

/-- The *lower general position number* `G.lowerGeneralPositionNumber` ($\mathrm{gp}^{-}(G)$):
the minimum cardinality of a finite maximal general position set of `G` (taking default `0` if
none exists). -/
noncomputable def lowerGeneralPositionNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V, S.card = n ∧ G.IsMaximalGeneralPositionSet (S : Set V)}

/-- Definitional expansion of `SimpleGraph.lowerGeneralPositionNumber`. -/
lemma lowerGeneralPositionNumber_def (G : SimpleGraph V) :
    G.lowerGeneralPositionNumber =
      sInf {n | ∃ S : Finset V, S.card = n ∧ G.IsMaximalGeneralPositionSet (S : Set V)} := by
  rfl

private lemma nonempty_maximalGPCardSet [Finite V] (G : SimpleGraph V) :
    {n | ∃ S : Finset V, S.card = n ∧ G.IsMaximalGeneralPositionSet (S : Set V)}.Nonempty := by
  classical
  obtain ⟨M, -, hM⟩ := G.isGeneralPositionSet_empty.exists_superset_isMaximalGeneralPositionSet
  exact ⟨M.toFinite.toFinset.card, M.toFinite.toFinset, rfl, by simpa using hM⟩

/-- On any graph, `G.lowerGeneralPositionNumber` is at most the cardinality of any finite maximal
general position set. -/
theorem IsMaximalGeneralPositionSet.lowerGeneralPositionNumber_le_card {S : Finset V}
    (hS : G.IsMaximalGeneralPositionSet (S : Set V)) :
    G.lowerGeneralPositionNumber ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- On a finite graph, `G.lowerGeneralPositionNumber` is at most `S.ncard` for every maximal
general position set `S`. -/
theorem IsMaximalGeneralPositionSet.lowerGeneralPositionNumber_le [Finite V] {S : Set V}
    (hS : G.IsMaximalGeneralPositionSet S) :
    G.lowerGeneralPositionNumber ≤ S.ncard := by
  have hfin : S.Finite := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact IsMaximalGeneralPositionSet.lowerGeneralPositionNumber_le_card (by simpa using hS)

/-- Every finite graph admits a maximal general position set attaining
`G.lowerGeneralPositionNumber`. -/
theorem exists_isMaximalGeneralPositionSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMaximalGeneralPositionSet S ∧ S.ncard = G.lowerGeneralPositionNumber := by
  obtain ⟨S, hcard, hS⟩ := Nat.sInf_mem (nonempty_maximalGPCardSet G)
  exact ⟨S, hS, by rw [Set.ncard_coe_finset, hcard, ← lowerGeneralPositionNumber_def]⟩

/-- On a finite graph, `G.lowerGeneralPositionNumber ≤ G.generalPositionNumber`. -/
theorem lowerGeneralPositionNumber_le_generalPositionNumber [Finite V] (G : SimpleGraph V) :
    G.lowerGeneralPositionNumber ≤ G.generalPositionNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isMaximalGeneralPositionSet_ncard_eq
  exact hcard ▸ hS.isGeneralPositionSet.ncard_le_generalPositionNumber

/-- On a finite graph, `G.lowerGeneralPositionNumber ≤ Nat.card V`. -/
theorem lowerGeneralPositionNumber_le_card [Finite V] (G : SimpleGraph V) :
    G.lowerGeneralPositionNumber ≤ Nat.card V :=
  G.lowerGeneralPositionNumber_le_generalPositionNumber.trans G.generalPositionNumber_le_card

/-- On any finite graph with at least two vertices, `2 ≤ G.lowerGeneralPositionNumber`. -/
theorem two_le_lowerGeneralPositionNumber [Finite V] (G : SimpleGraph V)
    (hcard : 2 ≤ Nat.card V) : 2 ≤ G.lowerGeneralPositionNumber := by
  obtain ⟨S, hS, hS_eq⟩ := G.exists_isMaximalGeneralPositionSet_ncard_eq
  rw [← hS_eq]
  by_contra! hlt
  have hle : S.ncard ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hzero | hone
  · have hemp : S = ∅ := (Set.ncard_eq_zero (hs := S.toFinite)).mp hzero
    subst hemp
    have : Nonempty V := Finite.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := ‹Nonempty V›
    have heq := hS.2 {v} (G.isGeneralPositionSet_singleton v) (Set.empty_subset _)
    exact Set.singleton_ne_empty v heq
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hone
    subst hx
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hyx⟩ := exists_ne x
    have heq := hS.2 {x, y} (G.isGeneralPositionSet_pair x y)
      (Set.singleton_subset_iff.mpr (by simp))
    have hy : y ∈ ({x} : Set V) := heq ▸ (by simp)
    exact hyx (Set.mem_singleton_iff.mp hy)

/-- Graph isomorphisms preserve `lowerGeneralPositionNumber`. -/
theorem Iso.lowerGeneralPositionNumber_eq (e : G ≃g H) :
    G.lowerGeneralPositionNumber = H.lowerGeneralPositionNumber := by
  classical
  rw [lowerGeneralPositionNumber_def, lowerGeneralPositionNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.isMaximalGeneralPositionSet_image_iff.mpr hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.symm.isMaximalGeneralPositionSet_image_iff.mpr hT

end MaximalAndLower

/-! ### 2. Exact General Position Number of Trees -/

section Trees

variable {V : Type*} {T : SimpleGraph V}

/-- In a nontrivial tree `T`, a vertex is simplicial if and only if it is a leaf. -/
theorem IsTree.isSimplicial_iff_isLeaf [Nontrivial V] (hT : T.IsTree) (v : V) :
    T.IsSimplicial v ↔ T.IsLeaf v := by
  refine ⟨fun hsimp ↦ ?_, fun hleaf ↦ ?_⟩
  · rw [isSimplicial_iff] at hsimp
    have hsub : (T.neighborSet v).Subsingleton := by
      intro a ha b hb
      by_contra hab
      have hadj : T.Adj a b := hsimp ha hb hab
      rw [mem_neighborSet] at ha hb
      let c : T.Walk v v := Walk.cons ha (Walk.cons hadj (Walk.cons hb.symm Walk.nil))
      have hc : c.IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨Walk.IsPath.of_adj hb.symm, ?_⟩, ?_⟩
        · simp [hab, ha.symm.ne]
        · simp [Walk.edges, ha.ne', hb.ne, hab]
      exact hT.isAcyclic c hc
    obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr (hT.connected.preconnected.not_isIsolated v)
    refine ⟨w, hw, fun u hu ↦ hsub hu hw⟩
  · rw [isSimplicial_iff]
    exact hleaf.subsingleton_neighborSet.pairwise _

/-- In any nontrivial tree `T`, `T.simplicialVerts = T.leafSet`. -/
theorem IsTree.simplicialVerts_eq_leafSet [Nontrivial V] (hT : T.IsTree) :
    T.simplicialVerts = T.leafSet := by
  ext v
  simp only [mem_simplicialVerts_iff, mem_leafSet_iff]
  exact hT.isSimplicial_iff_isLeaf v

/-- **Manuel--Klavžar (2018, Cor. 3.7)**: for every finite nontrivial tree `T`,
`T.generalPositionNumber = T.leafSet.ncard`. -/
theorem IsTree.generalPositionNumber_eq_ncard_leafSet [Finite V] [Nontrivial V] (hT : T.IsTree) :
    T.generalPositionNumber = T.leafSet.ncard := by
  rw [IsBlockGraph.generalPositionNumber_eq_simplicialNumber hT.connected
      (PaperLib.SimpleGraph.IsTree.isBlockGraph hT),
    simplicialNumber_def, hT.simplicialVerts_eq_leafSet]

/-- Fintype version of `IsTree.generalPositionNumber_eq_ncard_leafSet` using `T.leafFinset.card`. -/
theorem IsTree.generalPositionNumber_eq_card_leafFinset [Fintype V] [Nontrivial V] (hT : T.IsTree) :
    T.generalPositionNumber = T.leafFinset.card :=
  hT.generalPositionNumber_eq_ncard_leafSet.trans T.card_leafFinset_eq_ncard_leafSet.symm

end Trees

/-! ### 3. Complete Multipartite Graphs -/

section CompleteMultipartite

variable {ι : Type*} {V : ι → Type*}

/-- Extended distance between distinct vertices in the same part of a complete multipartite graph
with at least two nonempty parts is `2`. -/
theorem completeMultipartiteGraph.edist_eq_two_of_eq [Nontrivial ι] [∀ i, Nonempty (V i)]
    {x y : Σ i, V i} (hxy : x ≠ y) (hpart : x.1 = y.1) :
    (completeMultipartiteGraph V).edist x y = 2 := by
  have hno : ¬ (completeMultipartiteGraph V).Adj x y := by
    simp [completeMultipartiteGraph, hpart]
  obtain ⟨j, hj⟩ := exists_ne x.1
  obtain ⟨w⟩ := ‹∀ i, Nonempty (V i)› j
  have h1 : (completeMultipartiteGraph V).Adj x ⟨j, w⟩ := by
    simp [completeMultipartiteGraph, hj.symm]
  have h2 : (completeMultipartiteGraph V).Adj ⟨j, w⟩ y := by
    simp [completeMultipartiteGraph, hpart ▸ hj]
  exact edist_eq_two_iff.mpr ⟨hxy, hno, ⟨⟨j, w⟩, h1, h2.symm⟩⟩

/-- Extended distance between vertices in distinct parts of a complete multipartite graph is `1`. -/
theorem completeMultipartiteGraph.edist_eq_one_of_ne {x y : Σ i, V i} (hpart : x.1 ≠ y.1) :
    (completeMultipartiteGraph V).edist x y = 1 :=
  edist_eq_one_iff_adj.mpr (by simpa [completeMultipartiteGraph])

/-- Extended distance between distinct vertices in a complete multipartite graph with at least two
nonempty parts is `1` (different parts) or `2` (same part). -/
theorem completeMultipartiteGraph.edist_eq_one_or_two [DecidableEq ι] [Nontrivial ι]
    [∀ i, Nonempty (V i)] {x y : Σ i, V i} (hxy : x ≠ y) :
    (completeMultipartiteGraph V).edist x y = if x.1 = y.1 then 2 else 1 := by
  split_ifs with hpart
  · exact completeMultipartiteGraph.edist_eq_two_of_eq hxy hpart
  · exact completeMultipartiteGraph.edist_eq_one_of_ne hpart

/-- Natural-number distance between distinct vertices in a complete multipartite graph with at
least two nonempty parts. -/
theorem completeMultipartiteGraph.dist_eq_one_or_two [DecidableEq ι] [Nontrivial ι]
    [∀ i, Nonempty (V i)] {x y : Σ i, V i} (hxy : x ≠ y) :
    (completeMultipartiteGraph V).dist x y = if x.1 = y.1 then 2 else 1 := by
  have hed := completeMultipartiteGraph.edist_eq_one_or_two (V := V) hxy
  rw [dist, hed]
  split_ifs <;> rfl

/-- A subset `S` of a complete multipartite graph (with at least two nonempty parts) is a general
position set if and only if either `S` lies in a single part or `S` contains at most one vertex in
each part (i.e. `S` is a clique). -/
theorem completeMultipartiteGraph.isGeneralPositionSet_iff [Nontrivial ι]
    [∀ i, Nonempty (V i)] {S : Set (Σ i, V i)} :
    (completeMultipartiteGraph V).IsGeneralPositionSet S ↔
      (∃ i : ι, ∀ x ∈ S, x.1 = i) ∨ (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y) := by
  constructor
  · intro hS
    by_cases hcl : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y
    · exact Or.inr hcl
    · push Not at hcl
      obtain ⟨x, hx, y, hy, hpart, hne⟩ := hcl
      refine Or.inl ⟨x.1, fun z hz ↦ ?_⟩
      by_contra hzx
      have hadj_xz : (completeMultipartiteGraph V).Adj x z := by
        simpa [completeMultipartiteGraph] using Ne.symm hzx
      have hadj_zy : (completeMultipartiteGraph V).Adj z y := by
        simpa [completeMultipartiteGraph] using hpart ▸ hzx
      let p : (completeMultipartiteGraph V).Walk x y :=
        Walk.cons hadj_xz (Walk.cons hadj_zy Walk.nil)
      have hp_isPath : p.IsPath := by
        refine (Walk.cons_isPath_iff hadj_xz _).mpr ⟨Walk.IsPath.of_adj hadj_zy, ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact hzx rfl
        · exact hne rfl
      have hed : (p.length : ℕ∞) = (completeMultipartiteGraph V).edist x y := by
        rw [completeMultipartiteGraph.edist_eq_two_of_eq hne hpart]
        simp [p]
      rcases hS hx hy p hp_isPath hed z (by simp [p]) hz with rfl | rfl
      · exact hzx rfl
      · exact hzx hpart.symm
  · rintro (⟨i, hi⟩ | hcl)
    · rw [SimpleGraph.isGeneralPositionSet_iff]
      intro u v hu hv p _ hlen z hzmem hzS
      by_cases huv : u = v
      · subst huv
        have hlen0 : p.length = 0 := by simpa using hlen
        cases p with
        | nil => simp only [Walk.support_nil, List.mem_singleton] at hzmem; exact Or.inl hzmem
        | cons _ _ => simp at hlen0
      · have heduv : (completeMultipartiteGraph V).edist u v = 2 :=
          completeMultipartiteGraph.edist_eq_two_of_eq huv ((hi u hu).trans (hi v hv).symm)
        have hlen2 : p.length = 2 := Nat.cast_injective (hlen.trans heduv)
        cases p with
        | nil => simp at hlen2
        | @cons _ w _ hadj₁ q =>
          cases q with
          | nil => simp at hlen2
          | @cons _ b _ _ r =>
            cases r with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hzmem
              rcases hzmem with rfl | rfl | rfl
              · exact Or.inl rfl
              · exfalso
                have hzi : z.1 = i := hi z hzS
                have hui : u.1 = i := hi u hu
                have hne : u.1 ≠ z.1 := by simpa [completeMultipartiteGraph] using hadj₁
                exact hne (hui.trans hzi.symm)
              · exact Or.inr rfl
            | cons _ _ => simp at hlen2
    · rw [SimpleGraph.isGeneralPositionSet_iff]
      intro u v hu hv p _ hlen z hzmem _
      by_cases huv : u = v
      · subst huv
        have hlen0 : p.length = 0 := by simpa using hlen
        cases p with
        | nil => simp only [Walk.support_nil, List.mem_singleton] at hzmem; exact Or.inl hzmem
        | cons _ _ => simp at hlen0
      · have hne_part : u.1 ≠ v.1 := fun h ↦ huv (hcl u hu v hv h)
        have heduv : (completeMultipartiteGraph V).edist u v = 1 :=
          completeMultipartiteGraph.edist_eq_one_of_ne hne_part
        have hlen1 : p.length = 1 := Nat.cast_injective (hlen.trans heduv)
        cases p with
        | nil => simp at hlen1
        | @cons _ w _ _ q =>
          cases q with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzmem
            exact hzmem
          | cons _ _ => simp at hlen1

/-- When every part has at least two vertices and there are at least two parts, a subset `S` of
`completeMultipartiteGraph V` is a maximal general position set if and only if `S` is either an
entire part `{x | x.1 = i}` or a clique meeting every part in a unique vertex. -/
theorem completeMultipartiteGraph.isMaximalGeneralPositionSet_iff [Nontrivial ι]
    [∀ i, Nontrivial (V i)] {S : Set (Σ i, V i)} :
    (completeMultipartiteGraph V).IsMaximalGeneralPositionSet S ↔
      (∃ i : ι, S = {x : Σ j, V j | x.1 = i}) ∨
        ((∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y) ∧ ∀ i : ι, ∃ x ∈ S, x.1 = i) := by
  have _ : ∀ i, Nonempty (V i) := fun _ ↦ inferInstance
  constructor
  · intro hS
    rcases (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mp hS.1 with
      ⟨i, hi⟩ | hcl
    · left
      refine ⟨i, Set.Subset.antisymm (fun x hx ↦ hi x hx) (fun x hx ↦ ?_)⟩
      have hgp : (completeMultipartiteGraph V).IsGeneralPositionSet (insert x S) :=
        (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mpr
          (Or.inl ⟨i, fun y hy ↦ hy.elim (fun h ↦ h ▸ hx) (hi y)⟩)
      have heq := hS.2 (insert x S) hgp (Set.subset_insert x S)
      exact heq ▸ Set.mem_insert x S
    · by_cases hempty : S = ∅
      · subst hempty
        exfalso
        obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
        obtain ⟨v₀⟩ := (inferInstance : Nonempty (V i₀))
        have hgp := (completeMultipartiteGraph V).isGeneralPositionSet_singleton ⟨i₀, v₀⟩
        exact Set.singleton_ne_empty _ (hS.2 _ hgp (Set.empty_subset _))
      · right
        refine ⟨hcl, fun i ↦ ?_⟩
        by_contra hmiss
        push Not at hmiss
        obtain ⟨v⟩ := (inferInstance : Nonempty (V i))
        have hgp : (completeMultipartiteGraph V).IsGeneralPositionSet (insert ⟨i, v⟩ S) := by
          refine (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mpr (Or.inr ?_)
          intro a ha b hb hpart
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · rfl
          · exact absurd hpart.symm (hmiss b hb)
          · exact absurd hpart (hmiss a ha)
          · exact hcl a ha b hb hpart
        have heq := hS.2 (insert ⟨i, v⟩ S) hgp (Set.subset_insert _ S)
        exact hmiss ⟨i, v⟩ (heq ▸ Set.mem_insert _ S) rfl
  · rintro (⟨i, rfl⟩ | ⟨hcl, hsurj⟩)
    · refine isMaximalGeneralPositionSet_iff_not_insert.mpr ⟨?_, fun x hx hins ↦ ?_⟩
      · exact (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mpr
          (Or.inl ⟨i, fun _ h ↦ h⟩)
      · have hxne : x.1 ≠ i := by simpa using hx
        rcases (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mp hins with
          ⟨j, hj⟩ | hcl
        · obtain ⟨v⟩ := (inferInstance : Nonempty (V i))
          have hvi : (⟨i, v⟩ : Σ k, V k) ∈ insert x {y : Σ k, V k | y.1 = i} :=
            Set.mem_insert_of_mem _ rfl
          have heq_ij : i = j := hj ⟨i, v⟩ hvi
          exact hxne ((hj x (Set.mem_insert _ _)).trans heq_ij.symm)
        · obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne (V i)
          have h1 : (⟨i, v₁⟩ : Σ k, V k) ∈ insert x {y : Σ k, V k | y.1 = i} :=
            Set.mem_insert_of_mem _ rfl
          have h2 : (⟨i, v₂⟩ : Σ k, V k) ∈ insert x {y : Σ k, V k | y.1 = i} :=
            Set.mem_insert_of_mem _ rfl
          have heqv := hcl ⟨i, v₁⟩ h1 ⟨i, v₂⟩ h2 rfl
          exact hne (by simpa using heqv)
    · refine isMaximalGeneralPositionSet_iff_not_insert.mpr ⟨?_, fun x hx hins ↦ ?_⟩
      · exact (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mpr (Or.inr hcl)
      · rcases (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mp hins with
          ⟨j, hj⟩ | hcl'
        · obtain ⟨k, hkj⟩ := exists_ne j
          obtain ⟨y, hyS, hyk⟩ := hsurj k
          exact hkj (hyk.symm.trans (hj y (Set.mem_insert_of_mem _ hyS)))
        · obtain ⟨y, hyS, hyx⟩ := hsurj x.1
          have heq := hcl' x (Set.mem_insert _ _) y (Set.mem_insert_of_mem _ hyS) hyx.symm
          exact hx (heq ▸ hyS)

private lemma ncard_completeMultipartite_part (V : ι → Type*) (i : ι) :
    ({x : Σ j, V j | x.1 = i}).ncard = Nat.card (V i) := by
  let e : ({x : Σ j, V j | x.1 = i} : Set (Σ j, V j)) ≃ V i :=
    { toFun := fun ⟨x, hx⟩ ↦ hx ▸ x.2
      invFun := fun v ↦ ⟨⟨i, v⟩, rfl⟩
      left_inv := by rintro ⟨⟨j, w⟩, rfl⟩; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-- Exact general position number of a finite complete multipartite graph where every part has at
least two vertices and there are at least two parts. -/
theorem completeMultipartiteGraph.generalPositionNumber_eq [Fintype ι] [Nontrivial ι]
    (V : ι → Type*) [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] :
    (completeMultipartiteGraph V).generalPositionNumber =
      max (Finset.univ.sup fun i ↦ Nat.card (V i)) (Fintype.card ι) := by
  have _ : ∀ i, Nonempty (V i) := fun _ ↦ inferInstance
  have _ : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  refine le_antisymm ?_ ?_
  · rw [generalPositionNumber_def]
    refine csSup_le
      ⟨0, ∅, rfl, by simp⟩ ?_
    rintro n ⟨S, rfl, hS⟩
    rcases (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mp hS with
      ⟨i, hi⟩ | hcl
    · have hle : S.card ≤ Nat.card (V i) := by
        let f : S → V i := fun ⟨x, hx⟩ ↦ (hi x hx) ▸ x.2
        have hinj : Function.Injective f := by
          rintro ⟨⟨a₁, b₁⟩, ha⟩ ⟨⟨a₂, b₂⟩, hb⟩ hfeq
          have ha_eq : a₁ = i := hi ⟨a₁, b₁⟩ ha
          have hb_eq : a₂ = i := hi ⟨a₂, b₂⟩ hb
          subst ha_eq hb_eq
          exact Subtype.ext (Sigma.ext rfl (heq_of_eq hfeq))
        simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hinj
      exact (hle.trans (Finset.le_sup (f := fun j ↦ Nat.card (V j)) (Finset.mem_univ i))).trans
        (le_max_left _ _)
    · have hle : S.card ≤ Fintype.card ι := by
        let f : S → ι := fun ⟨x, _⟩ ↦ x.1
        have hinj : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ h ↦
          Subtype.ext (hcl x hx y hy h)
        simpa using Fintype.card_le_of_injective f hinj
      exact hle.trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine Finset.sup_le fun i _ ↦ ?_
      have hgp : (completeMultipartiteGraph V).IsGeneralPositionSet
          {x : Σ j, V j | x.1 = i} :=
        (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mpr (Or.inl ⟨i, fun _ h ↦ h⟩)
      exact (ncard_completeMultipartite_part V i) ▸ hgp.ncard_le_generalPositionNumber
    · let f : ι → Σ i, V i := fun i ↦ ⟨i, Classical.arbitrary (V i)⟩
      have hinj : Function.Injective f := fun i j h ↦ congrArg Sigma.fst h
      have hgp : (completeMultipartiteGraph V).IsGeneralPositionSet (Set.range f) := by
        refine (completeMultipartiteGraph.isGeneralPositionSet_iff (V := V)).mpr (Or.inr ?_)
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
        exact congrArg f hij
      have hcard : (Set.range f).ncard = Fintype.card ι := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
      exact hcard ▸ hgp.ncard_le_generalPositionNumber

/-- Exact lower general position number of a finite complete multipartite graph where every part has
at least two vertices and there are at least two parts. -/
theorem completeMultipartiteGraph.lowerGeneralPositionNumber_eq [Fintype ι] [Nontrivial ι]
    (V : ι → Type*) [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] :
    (completeMultipartiteGraph V).lowerGeneralPositionNumber =
      min (Finset.univ.inf' Finset.univ_nonempty fun i ↦ Nat.card (V i)) (Fintype.card ι) := by
  have _ : ∀ i, Nonempty (V i) := fun _ ↦ inferInstance
  have _ : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ Nat.card (V i))
      rw [hi₀]
      have hmax : (completeMultipartiteGraph V).IsMaximalGeneralPositionSet
          {x : Σ j, V j | x.1 = i₀} :=
        (completeMultipartiteGraph.isMaximalGeneralPositionSet_iff (V := V)).mpr
          (Or.inl ⟨i₀, rfl⟩)
      exact (ncard_completeMultipartite_part V i₀) ▸ hmax.lowerGeneralPositionNumber_le
    · let f : ι → Σ i, V i := fun i ↦ ⟨i, Classical.arbitrary (V i)⟩
      have hinj : Function.Injective f := fun i j h ↦ congrArg Sigma.fst h
      have hmax : (completeMultipartiteGraph V).IsMaximalGeneralPositionSet (Set.range f) := by
        refine (completeMultipartiteGraph.isMaximalGeneralPositionSet_iff (V := V)).mpr
          (Or.inr ⟨?_, fun i ↦ ⟨f i, ⟨i, rfl⟩, rfl⟩⟩)
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
        exact congrArg f hij
      have hcard : (Set.range f).ncard = Fintype.card ι := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
      exact hcard ▸ hmax.lowerGeneralPositionNumber_le
  · obtain ⟨S, hS, hS_eq⟩ :=
      (completeMultipartiteGraph V).exists_isMaximalGeneralPositionSet_ncard_eq
    rw [← hS_eq]
    rcases (completeMultipartiteGraph.isMaximalGeneralPositionSet_iff (V := V)).mp hS with
      ⟨i, rfl⟩ | ⟨_, hsurj⟩
    · rw [ncard_completeMultipartite_part V i]
      exact (min_le_left _ _).trans
        (Finset.inf'_le (f := fun j ↦ Nat.card (V j)) (Finset.mem_univ i))
    · have hle : Fintype.card ι ≤ S.ncard := by
        let g : ι → S := fun i ↦ ⟨(hsurj i).choose, (hsurj i).choose_spec.1⟩
        have hinj : Function.Injective g := fun i j hij ↦ by
          have hi := (hsurj i).choose_spec.2
          have hj := (hsurj j).choose_spec.2
          exact hi.symm.trans ((congrArg (fun z : S ↦ z.1.1) hij).trans hj)
        rw [← Nat.card_coe_set_eq S, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective g hinj
      exact (min_le_right _ _).trans hle

end CompleteMultipartite

/-! ### 4. Concrete Witnesses -/

section ConcreteWitnesses

/-- Positive evaluation witness: `(pathGraph 4).lowerGeneralPositionNumber = 2`. -/
theorem lowerGeneralPositionNumber_pathGraph_four :
    (pathGraph 4).lowerGeneralPositionNumber = 2 := by
  have h1 := (pathGraph 4).two_le_lowerGeneralPositionNumber (by simp)
  have h2 := (pathGraph 4).lowerGeneralPositionNumber_le_generalPositionNumber
  rw [generalPositionNumber_pathGraph_four] at h2
  omega

/-- Concrete maximal general position set witness on `completeMultipartiteGraph` with two parts of
sizes `2` and `3`: the smaller part `{x | x.1 = 0}` is maximal of cardinality `2`. -/
theorem isMaximalGeneralPositionSet_completeBipartiteGraph_left :
    let V : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 2 else 3)
    (completeMultipartiteGraph V).IsMaximalGeneralPositionSet {x : Σ j, V j | x.1 = 0} := by
  intro V
  have _ : ∀ i, Nontrivial (V i) := fun i ↦ by
    fin_cases i
    · exact inferInstanceAs (Nontrivial (Fin 2))
    · exact inferInstanceAs (Nontrivial (Fin 3))
  exact (completeMultipartiteGraph.isMaximalGeneralPositionSet_iff (V := V)).mpr
    (Or.inl ⟨0, rfl⟩)

end ConcreteWitnesses

end SimpleGraph
