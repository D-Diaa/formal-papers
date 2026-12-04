/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Cactus Graphs and Block-Cut Transfer Foundations

Foundational Layer 3 theory of cactus graphs and $i$-uniform cactus graphs on canonical
Mathlib `SimpleGraph` carriers, extending Layer 2 `TauCeti` cut-vertex and block theory.

## Main declarations

- **Cut-vertex and block isomorphism bridges**:
  `SimpleGraph.Iso.isCutVertex_iff`, `SimpleGraph.Iso.isBlock_image_iff`,
  `SimpleGraph.IsBlock.eq_of_inter_nontrivial`, `SimpleGraph.IsBlock.ncard_inter_le_one_of_ne`,
  `SimpleGraph.blockCount`, `SimpleGraph.blockCount_def`, `SimpleGraph.Iso.blockCount_eq`,
  `SimpleGraph.Iso.ncard_inter_isCutVertex_image_eq`,
  `SimpleGraph.Iso.ncard_isBlock_and_mem_eq`, `SimpleGraph.IsBlock.nontrivial_of_connected`,
  `SimpleGraph.not_isCutVertex_of_preconnected_induce_compl`,
  `SimpleGraph.isBlock_univ_of_forall_not_isCutVertex`,
  `SimpleGraph.isBlock_iff_eq_univ_of_forall_not_isCutVertex`,
  `SimpleGraph.blockCount_eq_one_of_forall_not_isCutVertex`.
- **Cactus graph and $i$-uniform cactus hierarchy**:
  `SimpleGraph.IsEdgeBlock`, `SimpleGraph.isEdgeBlock_iff`,
  `SimpleGraph.Iso.isEdgeBlock_image_iff`,
  `SimpleGraph.isEdgeBlock_iff_nonempty_iso_completeGraph_two`,
  `SimpleGraph.IsCycleBlock`, `SimpleGraph.isCycleBlock_iff`,
  `SimpleGraph.Iso.isCycleBlock_image_iff`, `SimpleGraph.IsCycleBlock.ncard_eq`,
  `SimpleGraph.IsCycleBlock.three_le_ncard`, `SimpleGraph.IsCycleBlock.not_isEdgeBlock`,
  `SimpleGraph.IsCactus`, `SimpleGraph.isCactus_iff`,
  `SimpleGraph.IsCactus.isEdgeBlock_or_isCycleBlock_of_nontrivial`,
  `SimpleGraph.Iso.isCactus_iff`, `SimpleGraph.IsTree.isCactus`,
  `SimpleGraph.IsUniformCactus`, `SimpleGraph.isUniformCactus_iff`,
  `SimpleGraph.Iso.isUniformCactus_iff`, `SimpleGraph.IsUniformCactus.isCactus`.
- **General cycle/complete families and `[Nontrivial]` positive and negative witnesses**:
  `SimpleGraph.not_isCutVertex_cycleGraph`, `SimpleGraph.isBlock_cycleGraph_iff`,
  `SimpleGraph.blockCount_cycleGraph`, `SimpleGraph.isUniformCactus_cycleGraph`,
  `SimpleGraph.isCactus_cycleGraph`, `SimpleGraph.not_isUniformCactus_cycleGraph_of_ne`,
  `SimpleGraph.not_isCutVertex_completeGraph`, `SimpleGraph.isBlock_completeGraph_iff`,
  `SimpleGraph.connected_cycleGraph_three`, `SimpleGraph.not_isCutVertex_cycleGraph_three`,
  `SimpleGraph.isBlock_cycleGraph_three_iff`, `SimpleGraph.blockCount_cycleGraph_three`,
  `SimpleGraph.isUniformCactus_cycleGraph_three`, `SimpleGraph.isCactus_cycleGraph_three`,
  `SimpleGraph.not_isUniformCactus_cycleGraph_three_four`,
  `SimpleGraph.connected_cycleGraph_four`, `SimpleGraph.not_isCutVertex_cycleGraph_four`,
  `SimpleGraph.isBlock_cycleGraph_four_iff`, `SimpleGraph.blockCount_cycleGraph_four`,
  `SimpleGraph.isUniformCactus_cycleGraph_four`, `SimpleGraph.isCactus_cycleGraph_four`,
  `SimpleGraph.not_isUniformCactus_cycleGraph_four_three`,
  `SimpleGraph.connected_pathGraph_three`, `SimpleGraph.isBlock_pathGraph_three_iff`,
  `SimpleGraph.blockCount_pathGraph_three`, `SimpleGraph.isCactus_pathGraph_three`,
  `SimpleGraph.not_isUniformCactus_pathGraph_three_three`,
  `SimpleGraph.connected_completeGraph_four`, `SimpleGraph.not_isCutVertex_completeGraph_four`,
  `SimpleGraph.isBlock_completeGraph_four_iff`, `SimpleGraph.not_isCactus_completeGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

open Set

section CutVertexAndBlock

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {B C : Set V}

/-- Two blocks whose intersection is nontrivial must be equal. -/
theorem IsBlock.eq_of_inter_nontrivial (hB : G.IsBlock B) (hC : G.IsBlock C)
    (hinter : (B ∩ C).Nontrivial) : B = C :=
  by_contra fun hBC ↦ hinter.not_subsingleton (hB.inter_subsingleton hC hBC)

/-- Distinct blocks intersect in at most one vertex. -/
theorem IsBlock.ncard_inter_le_one_of_ne (hB : G.IsBlock B) (hC : G.IsBlock C)
    (hBC : B ≠ C) : (B ∩ C).ncard ≤ 1 := by
  have hsub := hB.inter_subsingleton hC hBC
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- The number of blocks of a simple graph (totalized to `0` when infinitely many exist). -/
noncomputable def blockCount (G : SimpleGraph V) : ℕ :=
  ({B : Set V | G.IsBlock B}).ncard

/-- Characterization of `SimpleGraph.blockCount` as the cardinality of the set of blocks. -/
theorem blockCount_def (G : SimpleGraph V) :
    G.blockCount = ({B : Set V | G.IsBlock B}).ncard :=
  rfl

/-- Isomorphic simple graphs have the same number of blocks. -/
theorem Iso.blockCount_eq (e : G ≃g H) : H.blockCount = G.blockCount := by
  rw [blockCount_def, blockCount_def]
  have himg : (Set.image e) '' {B : Set V | G.IsBlock B} = {C : Set W | H.IsBlock C} := by
    ext C
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact e.isBlock_image_iff.mpr hB
    · intro hC
      refine ⟨e.symm '' C, e.symm.isBlock_image_iff.mpr hC, ?_⟩
      ext w
      simp [RelIso.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]

/-- Graph isomorphisms preserve the number of cut vertices contained in a vertex subset. -/
theorem Iso.ncard_inter_isCutVertex_image_eq (e : G ≃g H) (B : Set V) :
    ((e '' B) ∩ {w : W | H.IsCutVertex w}).ncard =
      (B ∩ {v : V | G.IsCutVertex v}).ncard := by
  have himg : e '' (B ∩ {v : V | G.IsCutVertex v}) =
      (e '' B) ∩ {w : W | H.IsCutVertex w} := by
    ext w
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨hvB, hvcut⟩, rfl⟩
      exact ⟨⟨v, hvB, rfl⟩, e.isCutVertex_iff.mpr hvcut⟩
    · rintro ⟨⟨v, hvB, rfl⟩, hwcut⟩
      exact ⟨v, ⟨hvB, e.isCutVertex_iff.mp hwcut⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve the number of blocks containing a given vertex. -/
theorem Iso.ncard_isBlock_and_mem_eq (e : G ≃g H) (v : V) :
    {C : Set W | H.IsBlock C ∧ e v ∈ C}.ncard =
      {B : Set V | G.IsBlock B ∧ v ∈ B}.ncard := by
  have himg : (Set.image e) '' {B : Set V | G.IsBlock B ∧ v ∈ B} =
      {C : Set W | H.IsBlock C ∧ e v ∈ C} := by
    ext C
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨B, ⟨hB, hvB⟩, rfl⟩
      exact ⟨e.isBlock_image_iff.mpr hB, mem_image_of_mem _ hvB⟩
    · rintro ⟨hC, hvC⟩
      refine ⟨e.symm '' C, ⟨e.symm.isBlock_image_iff.mpr hC, ?_⟩, ?_⟩
      · exact ⟨e v, hvC, e.symm_apply_apply v⟩
      · ext w
        simp [RelIso.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]

/-- In a connected simple graph on at least two vertices, every block has at least two
vertices. -/
theorem IsBlock.nontrivial_of_connected [Nontrivial V] (hB : G.IsBlock B)
    (hG : G.Connected) : B.Nontrivial := by
  obtain ⟨v, hvB⟩ := hB.nonempty
  exact hB.nontrivial_of_not_isIsolated hvB (hG.preconnected.not_isIsolated v)

/-- If deleting `v` leaves a preconnected induced subgraph, then `v` is not a cut vertex. -/
theorem not_isCutVertex_of_preconnected_induce_compl {v : V}
    (h : (G.induce ({v}ᶜ : Set V)).Preconnected) : ¬G.IsCutVertex v := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, huv, hwv, -, hall⟩
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (h ⟨u, huv⟩ ⟨w, hwv⟩)
  exact hp v (hall p) rfl

/-- In a connected simple graph with no cut vertices, `Set.univ` is a block. -/
theorem isBlock_univ_of_forall_not_isCutVertex (hG : G.Connected)
    (hcut : ∀ v, ¬G.IsCutVertex v) : G.IsBlock Set.univ := by
  rw [isBlock_iff]
  refine ⟨G.induceUnivIso.symm.connected_iff.mp hG, fun v ↦ ?_,
    fun C _ _ hC ↦ (Set.univ_subset_iff.mp hC).symm⟩
  rw [← G.induceUnivIso.isCutVertex_iff]
  exact hcut (G.induceUnivIso v)

/-- In a connected simple graph with no cut vertices, `Set.univ` is the unique block. -/
theorem isBlock_iff_eq_univ_of_forall_not_isCutVertex (hG : G.Connected)
    (hcut : ∀ v, ¬G.IsCutVertex v) : G.IsBlock B ↔ B = Set.univ := by
  have hUniv := isBlock_univ_of_forall_not_isCutVertex hG hcut
  refine ⟨fun hB ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hUniv⟩
  obtain ⟨v, hvB⟩ := hB.nonempty
  exact hcut v (hB.isCutVertex_of_ne hUniv hne hvB (Set.mem_univ v))

/-- A connected simple graph with no cut vertices has block count equal to `1`. -/
theorem blockCount_eq_one_of_forall_not_isCutVertex (hG : G.Connected)
    (hcut : ∀ v, ¬G.IsCutVertex v) : G.blockCount = 1 := by
  rw [blockCount_def]
  have hset : {B : Set V | G.IsBlock B} = {Set.univ} := by
    ext B
    simp [isBlock_iff_eq_univ_of_forall_not_isCutVertex hG hcut]
  rw [hset, Set.ncard_singleton]

end CutVertexAndBlock

section CactusHierarchy

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {B : Set V}

/-- A block of a simple graph is an **edge block** (`K_2` block) when it has cardinality `2`. -/
def IsEdgeBlock (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ B.ncard = 2

/-- Characterization of an edge block by block membership and vertex cardinality `2`. -/
theorem isEdgeBlock_iff : G.IsEdgeBlock B ↔ G.IsBlock B ∧ B.ncard = 2 :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect edge blocks via vertex-set image. -/
@[simp]
theorem Iso.isEdgeBlock_image_iff (e : G ≃g H) (B : Set V) :
    H.IsEdgeBlock (e '' B) ↔ G.IsEdgeBlock B := by
  simp only [isEdgeBlock_iff, e.isBlock_image_iff, Set.ncard_image_of_injective _ e.injective]

/-- A vertex set is an edge block exactly when it is a block inducing a graph isomorphic to
`completeGraph (Fin 2)`. -/
theorem isEdgeBlock_iff_nonempty_iso_completeGraph_two :
    G.IsEdgeBlock B ↔ G.IsBlock B ∧ Nonempty (G.induce B ≃g completeGraph (Fin 2)) := by
  constructor
  · rintro ⟨hB, hcard⟩
    refine ⟨hB, ?_⟩
    have hfin : B.Finite := Set.finite_of_ncard_ne_zero (by omega)
    let _ : Fintype B := hfin.fintype
    have hcardB : Fintype.card B = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
    let e : B ≃ Fin 2 := Fintype.equivFinOfCardEq hcardB
    have htop : G.induce B = ⊤ := by
      rw [eq_top_iff]
      intro x y hxy
      obtain ⟨z, hxz⟩ := (hB.connected x y).nonempty_neighborSet_left hxy
      have hzy : z = y := e.injective (by
        have h1 : e x ≠ e y := e.injective.ne hxy
        have h2 : e x ≠ e z := e.injective.ne ((G.induce B).ne_of_adj hxz)
        omega)
      exact hzy ▸ hxz
    refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
    rw [htop]
    simp [e.injective.eq_iff]
  · rintro ⟨hB, ⟨e⟩⟩
    refine ⟨hB, ?_⟩
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]

/-- A block of a simple graph is a **cycle block** when its induced graph is isomorphic to
`cycleGraph i` for some `i ≥ 3`. -/
def IsCycleBlock (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ ∃ i, 3 ≤ i ∧ Nonempty (G.induce B ≃g cycleGraph i)

/-- Characterization of a cycle block as a block inducing a cycle graph of length `i ≥ 3`. -/
theorem isCycleBlock_iff : G.IsCycleBlock B ↔
    G.IsBlock B ∧ ∃ i, 3 ≤ i ∧ Nonempty (G.induce B ≃g cycleGraph i) :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect cycle blocks via vertex-set image. -/
@[simp]
theorem Iso.isCycleBlock_image_iff (e : G ≃g H) (B : Set V) :
    H.IsCycleBlock (e '' B) ↔ G.IsCycleBlock B := by
  rw [isCycleBlock_iff, isCycleBlock_iff, e.isBlock_image_iff]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  let φ : G.induce B ≃g H.induce (e '' B) := e.induce e.injective.injOn.bijOn_image
  exact ⟨fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩⟩

/-- Any vertex subset whose induced graph is isomorphic to `cycleGraph i` has cardinality
`i`. -/
theorem IsCycleBlock.ncard_eq {i : ℕ} (h : Nonempty (G.induce B ≃g cycleGraph i)) :
    B.ncard = i := by
  obtain ⟨e⟩ := h
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]

/-- Every cycle block has at least three vertices. -/
theorem IsCycleBlock.three_le_ncard (hB : G.IsCycleBlock B) : 3 ≤ B.ncard := by
  obtain ⟨_, _, hi, h⟩ := hB
  simpa [IsCycleBlock.ncard_eq h] using hi

/-- No vertex set can simultaneously be a cycle block and an edge block. -/
theorem IsCycleBlock.not_isEdgeBlock (hB : G.IsCycleBlock B) : ¬G.IsEdgeBlock B := by
  intro hE
  have h1 := hB.three_le_ncard
  have h2 := hE.2
  omega

/-- A simple graph is a **cactus graph** if it is connected and every block is a subsingleton,
an edge block (`K_2`), or a cycle block (`C_i` with `i ≥ 3`). On nontrivial connected graphs,
every block is an edge block or a cycle block
(`IsCactus.isEdgeBlock_or_isCycleBlock_of_nontrivial`). -/
def IsCactus (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B, G.IsBlock B → B.Subsingleton ∨ G.IsEdgeBlock B ∨ G.IsCycleBlock B

/-- Characterization of cactus graphs via connectedness and block classification. -/
theorem isCactus_iff : G.IsCactus ↔
    G.Connected ∧ ∀ B, G.IsBlock B → B.Subsingleton ∨ G.IsEdgeBlock B ∨ G.IsCycleBlock B :=
  Iff.rfl

/-- In a nontrivial cactus graph, every block is either an edge block or a cycle block. -/
theorem IsCactus.isEdgeBlock_or_isCycleBlock_of_nontrivial [Nontrivial V]
    (hG : G.IsCactus) (hB : G.IsBlock B) : G.IsEdgeBlock B ∨ G.IsCycleBlock B :=
  (hG.2 B hB).resolve_left (hB.nontrivial_of_connected hG.1).not_subsingleton

private lemma isCactus_of_iso (e : G ≃g H) (hG : G.IsCactus) : H.IsCactus := by
  refine ⟨e.connected_iff.mp hG.1, fun C hC ↦ ?_⟩
  have hB : G.IsBlock (e.symm '' C) := e.symm.isBlock_image_iff.mpr hC
  have himg : e '' (e.symm '' C) = C := by
    ext w
    simp [RelIso.apply_symm_apply]
  rcases hG.2 _ hB with hsub | hedge | hcyc
  · exact Or.inl (himg ▸ hsub.image e)
  · exact Or.inr (Or.inl (himg ▸ (e.isEdgeBlock_image_iff _).mpr hedge))
  · exact Or.inr (Or.inr (himg ▸ (e.isCycleBlock_image_iff _).mpr hcyc))

/-- The cactus-graph property is invariant under graph isomorphism. -/
theorem Iso.isCactus_iff (e : G ≃g H) : H.IsCactus ↔ G.IsCactus :=
  ⟨isCactus_of_iso e.symm, isCactus_of_iso e⟩

/-- Every tree is a cactus graph. -/
theorem IsTree.isCactus (hG : G.IsTree) : G.IsCactus := by
  refine ⟨hG.connected, fun B hB ↦ ?_⟩
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · refine Or.inr (Or.inl ⟨hB, ?_⟩)
    obtain ⟨u, v, hadj, rfl⟩ :=
      hG.isAcyclic.exists_adj_pair_of_isBlock hB (Set.not_subsingleton_iff.mp hsub)
    exact Set.ncard_pair hadj.ne

/-- A simple graph is an **`i`-uniform cactus** (`i ≥ 3`) if it is connected and every block
induces a graph isomorphic to `cycleGraph i`. -/
def IsUniformCactus (G : SimpleGraph V) (i : ℕ) : Prop :=
  3 ≤ i ∧ G.Connected ∧ ∀ B, G.IsBlock B → Nonempty (G.induce B ≃g cycleGraph i)

/-- Characterization of `i`-uniform cactus graphs. -/
theorem isUniformCactus_iff (i : ℕ) : G.IsUniformCactus i ↔
    3 ≤ i ∧ G.Connected ∧ ∀ B, G.IsBlock B → Nonempty (G.induce B ≃g cycleGraph i) :=
  Iff.rfl

private lemma isUniformCactus_of_iso (e : G ≃g H) {i : ℕ} (hG : G.IsUniformCactus i) :
    H.IsUniformCactus i := by
  refine ⟨hG.1, e.connected_iff.mp hG.2.1, fun C hC ↦ ?_⟩
  obtain ⟨ψ⟩ := hG.2.2 (e.symm '' C) (e.symm.isBlock_image_iff.mpr hC)
  let φ : H.induce C ≃g G.induce (e.symm '' C) :=
    e.symm.induce e.symm.injective.injOn.bijOn_image
  exact ⟨φ.trans ψ⟩

/-- The `i`-uniform cactus property is invariant under graph isomorphism. -/
theorem Iso.isUniformCactus_iff (e : G ≃g H) (i : ℕ) :
    H.IsUniformCactus i ↔ G.IsUniformCactus i :=
  ⟨isUniformCactus_of_iso e.symm, isUniformCactus_of_iso e⟩

/-- Every `i`-uniform cactus graph is a cactus graph. -/
theorem IsUniformCactus.isCactus {i : ℕ} (h : G.IsUniformCactus i) : G.IsCactus :=
  ⟨h.2.1, fun _ hB ↦ Or.inr (Or.inr ⟨hB, i, h.1, h.2.2 _ hB⟩)⟩

end CactusHierarchy

section ConcreteWitnesses

/-- A cycle graph on `n ≥ 3` vertices has no cut vertex. -/
theorem not_isCutVertex_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ¬(cycleGraph n).IsCutVertex v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  apply not_isCutVertex_of_preconnected_induce_compl
  have hsub (x y : Fin (m + 3)) (hxy : x.val + 1 = y.val) : (v + y) - (v + x) = 1 := by
    rw [add_sub_add_left_eq_sub, sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add]
    have hx1 : x.val + 1 < m + 3 := hxy ▸ y.isLt
    simpa [Nat.mod_eq_of_lt hx1] using hxy.symm
  let φ : pathGraph (m + 2) →g (cycleGraph (m + 3)).induce ({v}ᶜ : Set (Fin (m + 3))) :=
    { toFun k := ⟨v + ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩, fun h ↦ by
        simp only [Set.mem_singleton_iff, add_eq_left, Fin.ext_iff, Fin.val_zero] at h
        omega⟩
      map_rel' {a b} hab := by
        rw [pathGraph_adj] at hab
        rcases hab with hab | hab
        · exact cycleGraph_adj.mpr
            (Or.inr (hsub ⟨a.val + 1, Nat.add_lt_add_right a.isLt 1⟩
              ⟨b.val + 1, Nat.add_lt_add_right b.isLt 1⟩ (by simp [hab])))
        · exact cycleGraph_adj.mpr
            (Or.inl (hsub ⟨b.val + 1, Nat.add_lt_add_right b.isLt 1⟩
              ⟨a.val + 1, Nat.add_lt_add_right a.isLt 1⟩ (by simp [hab]))) }
  refine (preconnected_pathGraph (m + 2)).map φ fun ⟨w, hw⟩ ↦ ?_
  have hwv : (w - v).val ≠ 0 := fun h ↦ hw (sub_eq_zero.mp (Fin.ext h))
  refine ⟨⟨(w - v).val - 1, by omega⟩, Subtype.ext ?_⟩
  dsimp [φ]
  rw [← eq_sub_iff_add_eq', Fin.ext_iff]
  dsimp
  omega

/-- The only block of `cycleGraph n` (`n ≥ 3`) is `Set.univ`. -/
theorem isBlock_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {B : Set (Fin n)} :
    (cycleGraph n).IsBlock B ↔ B = Set.univ := by
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  exact isBlock_iff_eq_univ_of_forall_not_isCutVertex hconn (not_isCutVertex_cycleGraph hn)

/-- For `n ≥ 3`, `cycleGraph n` has block count `1`. -/
theorem blockCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).blockCount = 1 := by
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  exact blockCount_eq_one_of_forall_not_isCutVertex hconn (not_isCutVertex_cycleGraph hn)

/-- For `n ≥ 3`, `cycleGraph n` is an `n`-uniform cactus. -/
theorem isUniformCactus_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsUniformCactus n := by
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  refine ⟨hn, hconn, fun B hB ↦ ?_⟩
  rw [(isBlock_cycleGraph_iff hn).mp hB]
  exact ⟨(cycleGraph n).induceUnivIso⟩

/-- For `n ≥ 3`, `cycleGraph n` is a cactus graph. -/
theorem isCactus_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsCactus :=
  (isUniformCactus_cycleGraph hn).isCactus

/-- For `n ≥ 3`, `cycleGraph n` is not an `m`-uniform cactus whenever `m ≠ n`. -/
theorem not_isUniformCactus_cycleGraph_of_ne {n m : ℕ} (hn : 3 ≤ n) (hmn : m ≠ n) :
    ¬(cycleGraph n).IsUniformCactus m := by
  intro h
  have hB : (cycleGraph n).IsBlock Set.univ := (isBlock_cycleGraph_iff hn).mpr rfl
  have hm := IsCycleBlock.ncard_eq (h.2.2 Set.univ hB)
  rw [Set.ncard_univ, Nat.card_fin] at hm
  exact hmn hm.symm

/-- A complete graph has no cut vertex. -/
theorem not_isCutVertex_completeGraph {V : Type*} (v : V) :
    ¬(completeGraph V).IsCutVertex v := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, huv, hwv, -, hall⟩
  by_cases huw : u = w
  · subst huw
    have hmem := hall Walk.nil
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact huv hmem.symm
  · have hmem := hall (Walk.cons huw Walk.nil)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with rfl | rfl
    · exact huv rfl
    · exact hwv rfl

/-- On any nonempty vertex type, `Set.univ` is the unique block of `completeGraph V`. -/
theorem isBlock_completeGraph_iff {V : Type*} [Nonempty V] {B : Set V} :
    (completeGraph V).IsBlock B ↔ B = Set.univ :=
  isBlock_iff_eq_univ_of_forall_not_isCutVertex connected_top not_isCutVertex_completeGraph

/-! #### Concrete `cycleGraph 3` (`K_3`) witness -/

/-- `cycleGraph 3` is connected. -/
theorem connected_cycleGraph_three : (cycleGraph 3).Connected :=
  connected_cycleGraph_add_one

/-- `cycleGraph 3` has no cut vertex. -/
theorem not_isCutVertex_cycleGraph_three (v : Fin 3) : ¬(cycleGraph 3).IsCutVertex v :=
  not_isCutVertex_cycleGraph (by omega) v

/-- `Set.univ` is the unique block of `cycleGraph 3`. -/
theorem isBlock_cycleGraph_three_iff {B : Set (Fin 3)} :
    (cycleGraph 3).IsBlock B ↔ B = Set.univ :=
  isBlock_cycleGraph_iff (by omega)

/-- `cycleGraph 3` has `1` block. -/
theorem blockCount_cycleGraph_three : (cycleGraph 3).blockCount = 1 :=
  blockCount_cycleGraph (by omega)

/-- `cycleGraph 3` is a `3`-uniform cactus. -/
theorem isUniformCactus_cycleGraph_three : (cycleGraph 3).IsUniformCactus 3 :=
  isUniformCactus_cycleGraph (by omega)

/-- `cycleGraph 3` is a cactus graph. -/
theorem isCactus_cycleGraph_three : (cycleGraph 3).IsCactus :=
  isCactus_cycleGraph (by omega)

/-- `cycleGraph 3` is not a `4`-uniform cactus. -/
theorem not_isUniformCactus_cycleGraph_three_four : ¬(cycleGraph 3).IsUniformCactus 4 :=
  not_isUniformCactus_cycleGraph_of_ne (by omega) (by omega)

/-! #### Concrete `cycleGraph 4` (`C_4`) witness -/

/-- `cycleGraph 4` is connected. -/
theorem connected_cycleGraph_four : (cycleGraph 4).Connected :=
  connected_cycleGraph_add_one

/-- `cycleGraph 4` has no cut vertex. -/
theorem not_isCutVertex_cycleGraph_four (v : Fin 4) : ¬(cycleGraph 4).IsCutVertex v :=
  not_isCutVertex_cycleGraph (by omega) v

/-- `Set.univ` is the unique block of `cycleGraph 4`. -/
theorem isBlock_cycleGraph_four_iff {B : Set (Fin 4)} :
    (cycleGraph 4).IsBlock B ↔ B = Set.univ :=
  isBlock_cycleGraph_iff (by omega)

/-- `cycleGraph 4` has `1` block. -/
theorem blockCount_cycleGraph_four : (cycleGraph 4).blockCount = 1 :=
  blockCount_cycleGraph (by omega)

/-- `cycleGraph 4` is a `4`-uniform cactus. -/
theorem isUniformCactus_cycleGraph_four : (cycleGraph 4).IsUniformCactus 4 :=
  isUniformCactus_cycleGraph (by omega)

/-- `cycleGraph 4` is a cactus graph. -/
theorem isCactus_cycleGraph_four : (cycleGraph 4).IsCactus :=
  isCactus_cycleGraph (by omega)

/-- `cycleGraph 4` is not a `3`-uniform cactus. -/
theorem not_isUniformCactus_cycleGraph_four_three : ¬(cycleGraph 4).IsUniformCactus 3 :=
  not_isUniformCactus_cycleGraph_of_ne (by omega) (by omega)

/-! #### Concrete `pathGraph 3` (`P_3`) witness -/

/-- `pathGraph 3` is connected. -/
theorem connected_pathGraph_three : (pathGraph 3).Connected :=
  connected_pathGraph_add_one 2

/-- The blocks of `pathGraph 3` are exactly its two edges `{0, 1}` and `{1, 2}`. -/
theorem isBlock_pathGraph_three_iff {B : Set (Fin 3)} :
    (pathGraph 3).IsBlock B ↔ B = {0, 1} ∨ B = {1, 2} := by
  constructor
  · intro hB
    obtain ⟨u, v, hadj, rfl⟩ :=
      (isAcyclic_pathGraph 3).exists_adj_pair_of_isBlock hB
        (hB.nontrivial_of_connected connected_pathGraph_three)
    fin_cases u <;> fin_cases v
    all_goals
      try (exfalso; exact (by decide : ¬(pathGraph 3).Adj _ _) hadj)
    · exact Or.inl rfl
    · exact Or.inl (Set.pair_comm 1 0)
    · exact Or.inr rfl
    · exact Or.inr (Set.pair_comm 2 1)
  · rintro (rfl | rfl)
    · exact (isAcyclic_pathGraph 3).isBlock_pair (by decide : (pathGraph 3).Adj 0 1)
    · exact (isAcyclic_pathGraph 3).isBlock_pair (by decide : (pathGraph 3).Adj 1 2)

/-- `pathGraph 3` has `2` blocks. -/
theorem blockCount_pathGraph_three : (pathGraph 3).blockCount = 2 := by
  rw [blockCount_def]
  have hset : {B : Set (Fin 3) | (pathGraph 3).IsBlock B} = {{0, 1}, {1, 2}} := by
    ext B
    simp [isBlock_pathGraph_three_iff]
  have hne : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := by
    intro h
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ by simp
    simp at h0
  rw [hset, Set.ncard_pair hne]

/-- `pathGraph 3` is a cactus graph. -/
theorem isCactus_pathGraph_three : (pathGraph 3).IsCactus :=
  (isTree_pathGraph_add_one 2).isCactus

/-- `pathGraph 3` is not a `3`-uniform cactus (its blocks have size `2`). -/
theorem not_isUniformCactus_pathGraph_three_three : ¬(pathGraph 3).IsUniformCactus 3 := by
  intro h
  have hB : (pathGraph 3).IsBlock {0, 1} := isBlock_pathGraph_three_iff.mpr (Or.inl rfl)
  have hcard := IsCycleBlock.ncard_eq (h.2.2 {0, 1} hB)
  have htwo : ({0, 1} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
  omega

/-! #### Concrete `completeGraph (Fin 4)` (`K_4`) negative witness -/

/-- `completeGraph (Fin 4)` is connected. -/
theorem connected_completeGraph_four : (completeGraph (Fin 4)).Connected :=
  connected_top

/-- `completeGraph (Fin 4)` has no cut vertex. -/
theorem not_isCutVertex_completeGraph_four (v : Fin 4) :
    ¬(completeGraph (Fin 4)).IsCutVertex v :=
  not_isCutVertex_completeGraph v

/-- `Set.univ` is the unique block of `completeGraph (Fin 4)`. -/
theorem isBlock_completeGraph_four_iff {B : Set (Fin 4)} :
    (completeGraph (Fin 4)).IsBlock B ↔ B = Set.univ :=
  isBlock_completeGraph_iff

/-- `completeGraph (Fin 4)` is a nontrivial connected simple graph that is not a cactus. -/
theorem not_isCactus_completeGraph_four : ¬(completeGraph (Fin 4)).IsCactus := by
  intro h
  have hUniv : (completeGraph (Fin 4)).IsBlock Set.univ :=
    isBlock_completeGraph_four_iff.mpr rfl
  rcases h.isEdgeBlock_or_isCycleBlock_of_nontrivial hUniv with hedge | hcyc
  · have h2 : (Set.univ : Set (Fin 4)).ncard = 2 := hedge.2
    rw [Set.ncard_univ, Nat.card_fin] at h2
    omega
  · obtain ⟨_, i, _, ⟨e⟩⟩ := hcyc
    have hi : i = 4 := by
      have hcard := IsCycleBlock.ncard_eq ⟨e⟩
      rw [Set.ncard_univ, Nat.card_fin] at hcard
      exact hcard.symm
    subst hi
    have hne : (e.symm 0 : Fin 4) ≠ (e.symm 2 : Fin 4) := fun h02 ↦ by
      have : (0 : Fin 4) = 2 := e.symm.injective (Subtype.ext h02)
      omega
    have hadj : ((completeGraph (Fin 4)).induce Set.univ).Adj (e.symm 0) (e.symm 2) :=
      hne
    exact (by decide : ¬(cycleGraph 4).Adj 0 2) (by
      simpa using e.map_adj_iff.mpr hadj)

end ConcreteWitnesses

end SimpleGraph
