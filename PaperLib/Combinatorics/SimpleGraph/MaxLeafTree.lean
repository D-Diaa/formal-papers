module

public import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Optimization.Combinatorial.SpanningTree

/-!
# Maximum Leaf Number and Leafy Spanning Trees

This module develops the maximum leaf number invariant `SimpleGraph.maxLeafNum` ($\ell_{\max}(G)$)
of a finite simple graph and proves the Kleitman–West / Bonsma–Zickfeld leafy spanning tree order
bound on graphs without three consecutive degree-`2` internal path vertices and on length-reduced
subdivided multigraphs, under standard Lean axioms.

## Main declarations

* `SimpleGraph.maxLeafNum`, `SimpleGraph.maxLeafNum_def`, `SimpleGraph.bddAbove_maxLeafNum_set`,
  `SimpleGraph.le_maxLeafNum_of_isSpanningTree`, `SimpleGraph.le_maxLeafNum_of_le_of_isTree`,
  `SimpleGraph.maxLeafNum_eq_zero_of_not_connected`,
  `SimpleGraph.exists_isSpanningTree_leaves_eq_maxLeafNum`,
  `SimpleGraph.maxLeafNum_le_card_verts`, `SimpleGraph.two_le_maxLeafNum_of_connected`,
  `SimpleGraph.Iso.maxLeafNum_eq`, `SimpleGraph.IsTree.maxLeafNum_eq_card_leaves`,
  `SimpleGraph.card_leaves_le_maxLeafNum`:
  definition and core properties of the maximum leaf number over spanning trees.
* `SimpleGraph.cyclomaticNumber_completeGraph_fin_five`,
  `SimpleGraph.maxLeafNum_completeGraph_fin_five`,
  `SimpleGraph.lt_cyclomaticNumber_completeGraph_fin_five`:
  on $K_5$, $\nu(K_5) = 6$ whereas $\ell_{\max}(K_5) = 4 < \nu(K_5)$.
* `SimpleGraph.maxLeafNum_induce_compl_singleton_le`, `SimpleGraph.maxLeafNum_induce_erase_le`:
  deleting a degree-`1` leaf never increases `maxLeafNum`.
* `SimpleGraph.chainRedLen`, `SimpleGraph.chainRedLen_def`, `SimpleGraph.chainRedLen_apply`,
  `SimpleGraph.chainRedLen_of_eq`, `SimpleGraph.chainRedLen_of_ne`, `SimpleGraph.chainRedLen_le`,
  `SimpleGraph.isSimpleSubdivision_chainRedLen`,
  `SimpleGraph.connected_chainGraph_chainRedLen_iff`,
  `SimpleGraph.degree_chainGraph_chainRedLen_inl`,
  `SimpleGraph.maxLeafNum_chainGraph_chainRedLen_le`:
  capping loop chains at length `4` and proper chains at length `3` preserves simple-subdivision
  validity, connectedness, and branch degrees without increasing `maxLeafNum`.
* `SimpleGraph.card_verts_le_eight_mul_maxLeafNum_of_no_three_deg_two`,
  `SimpleGraph.card_chainGraph_chainRedLen_le_eight_mul_maxLeafNum`,
  `SimpleGraph.card_chainGraph_chainRedLen_le_eight_mul_chainGraph_maxLeafNum`:
  every finite connected simple graph of minimum degree at least `2` with no `5`-vertex path whose
  three internal vertices have degree `2` satisfies $|V| \le 8 \cdot \ell_{\max}(G)$, yielding the
  same bound on `chainGraph src dst (chainRedLen src dst len)`.
-/

public section

namespace SimpleGraph

/-! ### 1. Maximum Leaf Number (`maxLeafNum`) and Basic API -/

section MaxLeafBasic
variable {V W : Type*}
private noncomputable def cLeaves [Fintype V] (G : SimpleGraph V) : Finset V :=
  @leaves V G _ (Classical.decRel _)

private lemma leaves_eq_cLeaves [Fintype V] (G : SimpleGraph V) [d : DecidableRel G.Adj] :
    @leaves V G _ d = cLeaves G :=
  congrArg (@leaves V G _) (Subsingleton.elim d (Classical.decRel _))

private lemma card_leaves_eq_cLeaves [Fintype V] (G : SimpleGraph V) [d : DecidableRel G.Adj] :
    (@leaves V G _ d).card = (cLeaves G).card :=
  congrArg Finset.card (leaves_eq_cLeaves G)

private lemma fromEdgeSet_le_of_isSpanningTree {G : SimpleGraph V} {T : Set (Sym2 V)}
    (hT : G.IsSpanningTree T) : fromEdgeSet T ≤ G := fun x y hxy ↦ by
  have hm : s(x, y) ∈ (fromEdgeSet T).edgeSet := (fromEdgeSet T).mem_edgeSet.mpr hxy
  rw [edgeSet_fromEdgeSet] at hm; exact G.mem_edgeSet.mp ((isSpanningTree_iff.mp hT).1 hm.1)

/-- The *maximum leaf number* $\ell_{\max}(G)$ of a finite simple graph `G`, defined as the
supremum of leaf counts over all spanning trees of `G` (defaulting to `0` when `G` is
disconnected or empty). -/
noncomputable def maxLeafNum (G : SimpleGraph V) [Fintype V] : ℕ :=
  sSup (insert 0 {k : ℕ | ∃ T : Finset (Sym2 V), G.IsSpanningTree (T : Set (Sym2 V)) ∧
    (@leaves V (fromEdgeSet (T : Set (Sym2 V))) _ (Classical.decRel _)).card = k})

/-- Definitional formula for `SimpleGraph.maxLeafNum`. -/
theorem maxLeafNum_def (G : SimpleGraph V) [Fintype V] :
    G.maxLeafNum = sSup (insert 0 {k : ℕ | ∃ T : Finset (Sym2 V),
      G.IsSpanningTree (T : Set (Sym2 V)) ∧
        (@leaves V (fromEdgeSet (T : Set (Sym2 V))) _ (Classical.decRel _)).card = k}) := by
  rfl

/-- The set of spanning-tree leaf counts (with `0`) is bounded above by `Fintype.card V`. -/
theorem bddAbove_maxLeafNum_set (G : SimpleGraph V) [Fintype V] :
    BddAbove (insert 0 {k : ℕ | ∃ T : Finset (Sym2 V), G.IsSpanningTree (T : Set (Sym2 V)) ∧
      (@leaves V (fromEdgeSet (T : Set (Sym2 V))) _ (Classical.decRel _)).card = k}) := by
  refine ⟨Fintype.card V, fun k hk ↦ ?_⟩
  rcases hk with rfl | ⟨_, -, rfl⟩ <;> [exact Nat.zero_le _; exact Finset.card_le_univ _]

/-- Every spanning tree `T` of `G` has at most `G.maxLeafNum` leaves. -/
theorem le_maxLeafNum_of_isSpanningTree {G : SimpleGraph V} [Fintype V] {T : Finset (Sym2 V)}
    [DecidableRel (fromEdgeSet (T : Set (Sym2 V))).Adj]
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) :
    (fromEdgeSet (T : Set (Sym2 V))).leaves.card ≤ G.maxLeafNum := by
  rw [maxLeafNum_def, card_leaves_eq_cLeaves]
  exact le_csSup (bddAbove_maxLeafNum_set G) (Set.mem_insert_of_mem 0 ⟨T, hT, rfl⟩)

/-- Every spanning tree subgraph `H ≤ G` (`H.IsTree`) has at most `G.maxLeafNum` leaves. -/
theorem le_maxLeafNum_of_le_of_isTree {G H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    (hle : H ≤ G) (hH : H.IsTree) : H.leaves.card ≤ G.maxLeafNum := by
  classical
  have hST : G.IsSpanningTree (H.edgeFinset : Set (Sym2 V)) := by
    rw [isSpanningTree_iff, coe_edgeFinset, fromEdgeSet_edgeSet]; exact ⟨edgeSet_mono hle, hH⟩
  have heq : fromEdgeSet (H.edgeFinset : Set (Sym2 V)) = H := by
    rw [coe_edgeFinset, fromEdgeSet_edgeSet]
  rw [card_leaves_eq_cLeaves, ← heq, ← card_leaves_eq_cLeaves]
  exact le_maxLeafNum_of_isSpanningTree hST

private lemma card_cLeaves_le_maxLeafNum_of_equiv {K : SimpleGraph V} {G₂ : SimpleGraph W}
    [Fintype V] [Fintype W] (hK : K.IsTree) (eqv : V ≃ W)
    (hadj : ∀ ⦃a b : V⦄, K.Adj a b → G₂.Adj (eqv a) (eqv b)) :
    (cLeaves K).card ≤ G₂.maxLeafNum := by
  classical
  let H₂ : SimpleGraph W := K.comap eqv.symm
  have hH₂G₂ : H₂ ≤ G₂ := fun a b hab ↦ by
    simpa [H₂] using hadj (a := eqv.symm a) (b := eqv.symm b) hab
  let eKH : K ≃g H₂ := ⟨eqv, by intro a b; simp [H₂]⟩
  rw [← card_leaves_eq_cLeaves, eKH.card_leaves_eq]
  exact le_maxLeafNum_of_le_of_isTree hH₂G₂ (eKH.isTree_iff.mp hK)

private lemma maxLeafNum_le_of_forall_isTree {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Fintype V] [Fintype W]
    (h : ∀ H : SimpleGraph V, H ≤ G₁ → H.IsTree → (cLeaves H).card ≤ G₂.maxLeafNum) :
    G₁.maxLeafNum ≤ G₂.maxLeafNum := by
  rw [maxLeafNum_def]
  refine csSup_le (Set.insert_nonempty _ _) fun k hk ↦ ?_
  rcases hk with rfl | ⟨T, hT, rfl⟩
  · exact Nat.zero_le _
  · exact h (fromEdgeSet (T : Set (Sym2 V))) (fromEdgeSet_le_of_isSpanningTree hT)
      (isSpanningTree_iff.mp hT).2

/-- A disconnected or empty finite graph has maximum leaf number `0`. -/
theorem maxLeafNum_eq_zero_of_not_connected {G : SimpleGraph V} [Fintype V] (hG : ¬G.Connected) :
    G.maxLeafNum = 0 := by
  rw [maxLeafNum_def]
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) fun k hk ↦ ?_)
    (le_csSup (bddAbove_maxLeafNum_set G) (Set.mem_insert 0 _))
  rcases hk with rfl | ⟨_, hT, rfl⟩ <;> [exact le_rfl; exact (hG hT.connected_graph).elim]

/-- Every connected finite simple graph admits a spanning tree achieving `G.maxLeafNum` leaves. -/
theorem exists_isSpanningTree_leaves_eq_maxLeafNum {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) : ∃ T : Finset (Sym2 V), G.IsSpanningTree (T : Set (Sym2 V)) ∧
      (@leaves V (fromEdgeSet (T : Set (Sym2 V))) _ (Classical.decRel _)).card =
        G.maxLeafNum := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ T : Finset (Sym2 V), G.IsSpanningTree (T : Set (Sym2 V)) ∧
    (@leaves V (fromEdgeSet (T : Set (Sym2 V))) _ (Classical.decRel _)).card = k}
  let σ := (Fintype.equivFin ↥G.edgeFinset).symm
  have hne : S.Nonempty := ⟨_, G.kruskalFinset σ, hG.isSpanningTree_kruskalFinset σ, rfl⟩
  have hbdd : BddAbove S := (bddAbove_maxLeafNum_set G).mono (Set.subset_insert 0 S)
  have heq : G.maxLeafNum = sSup S := by
    rw [maxLeafNum_def]
    refine le_antisymm (csSup_le (Set.insert_nonempty _ _) fun k hk ↦ ?_)
      (csSup_le_csSup (bddAbove_maxLeafNum_set G) hne (Set.subset_insert 0 S))
    rcases hk with rfl | hk <;> [exact Nat.zero_le _; exact le_csSup hbdd hk]
  exact heq ▸ Nat.sSup_mem hne hbdd

/-- The maximum leaf number never exceeds the total number of vertices. -/
theorem maxLeafNum_le_card_verts (G : SimpleGraph V) [Fintype V] :
    G.maxLeafNum ≤ Fintype.card V := by
  rw [maxLeafNum_def]
  refine csSup_le (Set.insert_nonempty _ _) fun k hk ↦ ?_
  rcases hk with rfl | ⟨_, -, rfl⟩ <;> [exact Nat.zero_le _; exact Finset.card_le_univ _]

/-- Every connected finite graph on at least `2` vertices has `2 ≤ G.maxLeafNum`. -/
theorem two_le_maxLeafNum_of_connected {G : SimpleGraph V} [Fintype V] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : 2 ≤ G.maxLeafNum := by
  classical
  obtain ⟨T, hT, hleaves⟩ := exists_isSpanningTree_leaves_eq_maxLeafNum hG
  have h2 := (isSpanningTree_iff.mp hT).2.two_le_card_leaves hcard
  rw [card_leaves_eq_cLeaves] at h2
  change (cLeaves (fromEdgeSet (T : Set (Sym2 V)))).card = G.maxLeafNum at hleaves; omega

private lemma Iso.maxLeafNum_le {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : G ≃g H) : G.maxLeafNum ≤ H.maxLeafNum :=
  maxLeafNum_le_of_forall_isTree fun _ hKG hKtree ↦
    card_cLeaves_le_maxLeafNum_of_equiv hKtree e.toEquiv fun _ _ hxy ↦ e.map_rel_iff.mpr (hKG hxy)

/-- Graph isomorphisms preserve the maximum leaf number. -/
theorem Iso.maxLeafNum_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : G ≃g H) : G.maxLeafNum = H.maxLeafNum :=
  le_antisymm e.maxLeafNum_le e.symm.maxLeafNum_le

/-- On a finite tree `G`, `G.maxLeafNum` equals `G.leaves.card`. -/
theorem IsTree.maxLeafNum_eq_card_leaves {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsTree) : G.maxLeafNum = G.leaves.card := by
  classical
  refine le_antisymm ?_ (le_maxLeafNum_of_le_of_isTree le_rfl hG)
  rw [maxLeafNum_def]
  refine csSup_le (Set.insert_nonempty _ _) fun k hk ↦ ?_
  rcases hk with rfl | ⟨T, hT, rfl⟩
  · exact Nat.zero_le _
  · have hsub : T ⊆ G.edgeFinset := fun x hx ↦
      G.mem_edgeFinset.mpr ((isSpanningTree_iff.mp hT).1 hx)
    have hcT := hT.card_add_one; have hcG := hG.card_edgeFinset
    have hGeq : fromEdgeSet (T : Set (Sym2 V)) = G := by
      rw [Finset.eq_of_subset_of_card_le hsub (by omega), coe_edgeFinset, fromEdgeSet_edgeSet]
    change (cLeaves (fromEdgeSet (T : Set (Sym2 V)))).card ≤ G.leaves.card
    rw [hGeq, ← card_leaves_eq_cLeaves]

/-- In any connected finite graph `G`, every degree-`1` leaf of `G` is also a leaf of every
spanning tree of `G`, so `G.leaves.card ≤ G.maxLeafNum`. -/
theorem card_leaves_le_maxLeafNum {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) : G.leaves.card ≤ G.maxLeafNum := by
  classical
  by_cases hcard : 2 ≤ Fintype.card V
  · obtain ⟨T, hT, hTl⟩ := exists_isSpanningTree_leaves_eq_maxLeafNum hG
    set H : SimpleGraph V := fromEdgeSet (T : Set (Sym2 V))
    have hHtree : H.IsTree := (isSpanningTree_iff.mp hT).2
    have hHG : H ≤ G := fromEdgeSet_le_of_isSpanningTree hT
    have hsub : G.leaves ⊆ H.leaves := fun v hv ↦ by
      have hdG : G.degree v = 1 := mem_leaves_iff.mp hv
      have hd1 : 1 ≤ H.degree v := hHtree.one_le_degree hcard v
      have hdle : H.degree v ≤ G.degree v := degree_le_of_le hHG
      exact mem_leaves_iff.mpr (by omega)
    have hle : G.leaves.card ≤ (cLeaves H).card := by
      rw [← card_leaves_eq_cLeaves]; exact Finset.card_le_card hsub
    change (cLeaves H).card = G.maxLeafNum at hTl; omega
  · have hemp : G.leaves = ∅ := by
      ext v; simp only [mem_leaves_iff, Finset.notMem_empty, iff_false]
      have := G.degree_lt_card_verts v; omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- The complete graph $K_5$ (`⊤ : SimpleGraph (Fin 5)`) has cyclomatic number `6`. -/
theorem cyclomaticNumber_completeGraph_fin_five :
    (⊤ : SimpleGraph (Fin 5)).cyclomaticNumber = 6 := by
  rw [(connected_top : (⊤ : SimpleGraph (Fin 5)).Connected).cyclomaticNumber_eq,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide

/-- The complete graph $K_5$ (`⊤ : SimpleGraph (Fin 5)`) has maximum leaf number `4`. -/
theorem maxLeafNum_completeGraph_fin_five : (⊤ : SimpleGraph (Fin 5)).maxLeafNum = 4 := by
  classical
  apply le_antisymm
  · rw [maxLeafNum_def]
    refine csSup_le (Set.insert_nonempty _ _) fun k hk ↦ ?_
    rcases hk with rfl | ⟨T, _, rfl⟩
    · decide
    · set H : SimpleGraph (Fin 5) := fromEdgeSet (T : Set (Sym2 (Fin 5)))
      change (cLeaves H).card ≤ 4; rw [← card_leaves_eq_cLeaves]
      have hle5 : H.leaves.card ≤ 5 := by simpa using Finset.card_le_univ H.leaves
      have hne5 : H.leaves.card ≠ 5 := fun heq5 ↦ by
        have huniv : H.leaves = Finset.univ := Finset.eq_univ_of_card _ (by simpa using heq5)
        have hdeg1 : ∀ v : Fin 5, H.degree v = 1 := fun v ↦
          mem_leaves_iff.mp (huniv ▸ Finset.mem_univ v)
        have hhand := H.sum_degrees_eq_twice_card_edges
        have hsum5 : (∑ v : Fin 5, H.degree v) = 5 := by simp [hdeg1]
        omega
      omega
  · have hset : (starGraph (0 : Fin 5)).leaves = ({1, 2, 3, 4} : Finset (Fin 5)) := by
      ext v; rw [mem_leaves_iff]
      fin_cases v <;> simp [degree_starGraph_center, degree_starGraph_of_ne_center]
    have h4 : (starGraph (0 : Fin 5)).leaves.card = 4 := by rw [hset]; decide
    exact h4 ▸ le_maxLeafNum_of_le_of_isTree le_top (isTree_starGraph (0 : Fin 5))

/-- On $K_5$, the maximum leaf number (`4`) is strictly smaller than the cyclomatic number
(`6`). -/
theorem lt_cyclomaticNumber_completeGraph_fin_five :
    (⊤ : SimpleGraph (Fin 5)).maxLeafNum < (⊤ : SimpleGraph (Fin 5)).cyclomaticNumber := by
  rw [maxLeafNum_completeGraph_fin_five, cyclomaticNumber_completeGraph_fin_five]; decide

end MaxLeafBasic

/-! ### 2. Leaf-Attachment and Leaf-Deletion Monotonicity -/

section LeafDeletion
variable {V : Type*}
private lemma card_cLeaves_le_attachLeaf {U : Type*} [Fintype U] (H : SimpleGraph U) (r : U) :
    (cLeaves H).card ≤ (cLeaves (H.adjoinLeaf r)).card := by
  classical
  rw [← card_leaves_eq_cLeaves, ← card_leaves_eq_cLeaves]
  let f : U → Option U := fun u ↦ if u = r then none else some u
  have hfinj : Function.Injective f := fun u₁ u₂ h ↦ by
    dsimp only [f] at h
    by_cases h₁ : u₁ = r <;> by_cases h₂ : u₂ = r
    · exact h₁.trans h₂.symm
    · rw [ite_eq_left h₁, ite_eq_right h₂] at h; cases h
    · rw [ite_eq_right h₁, ite_eq_left h₂] at h; cases h
    · rw [ite_eq_right h₁, ite_eq_right h₂] at h; exact Option.some.inj h
  refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ hfinj h)
  rw [Finset.mem_coe] at hu ⊢; dsimp only [f]
  by_cases hur : u = r
  · rw [ite_eq_left hur, mem_leaves_iff]; exact degree_attachLeaf_none H r
  · rw [ite_eq_right hur, mem_leaves_iff]
    have hset : (H.adjoinLeaf r).neighborFinset (some u) =
        (H.neighborFinset u).map ⟨Option.some, Option.some_injective U⟩ := by
      ext (_ | w) <;> simp [hur]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, card_neighborFinset_eq_degree]
    exact mem_leaves_iff.mp hu

/-- Deleting a degree-`1` leaf `ℓ` from a finite simple graph `G` never increases `maxLeafNum`. -/
theorem maxLeafNum_induce_compl_singleton_le {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {ℓ : V} [Fintype {v : V | v ≠ ℓ}] (hℓ : G.degree ℓ = 1) :
    (G.induce {v : V | v ≠ ℓ}).maxLeafNum ≤ G.maxLeafNum := by
  classical
  obtain ⟨r, hℓr, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ
  let U := {v : V | v ≠ ℓ}
  let r' : U := ⟨r, hℓr.ne.symm⟩
  let eqv : Option U ≃ V :=
    { toFun := fun | none => ℓ | some u => u.1
      invFun := fun v ↦ if hv : v = ℓ then none else some ⟨v, hv⟩
      left_inv := fun | none => by simp | some u => by have hu : u.1 ≠ ℓ := u.2; simp [hu]
      right_inv := fun v ↦ by by_cases hv : v = ℓ <;> simp [hv] }
  refine maxLeafNum_le_of_forall_isTree fun H' hH'le hH'tree ↦
    (card_cLeaves_le_attachLeaf H' r').trans
      (card_cLeaves_le_maxLeafNum_of_equiv (isTree_attachLeaf hH'tree r') eqv ?_)
  rintro (_ | u) (_ | w) hxy
  · exact (attachLeaf_adj_none_none H' r' hxy).elim
  · change G.Adj ℓ w.1
    exact (congrArg Subtype.val ((attachLeaf_adj_none_some H' r' w).mp hxy)) ▸ hℓr
  · change G.Adj u.1 ℓ
    exact (congrArg Subtype.val ((attachLeaf_adj_some_none H' r' u).mp hxy)) ▸ hℓr.symm
  · exact hH'le ((attachLeaf_adj_some_some H' r' u w).mp hxy)

/-- Erasing a degree-`1` vertex `ℓ ∈ U` from an induced subgraph `G.induce U` never increases
`maxLeafNum`. -/
theorem maxLeafNum_induce_erase_le {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {U : Finset V} {ℓ : V} (hℓU : ℓ ∈ U) (hdeg : (G.induce (U : Set V)).degree ⟨ℓ, hℓU⟩ = 1) :
    (G.induce ((U.erase ℓ : Finset V) : Set V)).maxLeafNum ≤
      (G.induce (U : Set V)).maxLeafNum := by
  let e : G.induce ((U.erase ℓ : Finset V) : Set V) ≃g
      (G.induce (U : Set V)).induce {u : (U : Set V) | u ≠ ⟨ℓ, hℓU⟩} :=
    { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
        fun h ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
      invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h ↦ y.2 (Subtype.ext h), y.1.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  rw [e.maxLeafNum_eq]; exact maxLeafNum_induce_compl_singleton_le hdeg

end LeafDeletion

/-! ### 3. Reduced Chain Lengths and Subdivision Monotonicity on `chainGraph` -/

section ChainSubdivision
variable {B E : Type*}
private lemma inr_fin_eq {L : E → ℕ} {e : E} {i j : Fin (L e - 1)} (h : i.1 = j.1) :
    (Sum.inr ⟨e, i⟩ : B ⊕ Σ e : E, Fin (L e - 1)) = Sum.inr ⟨e, j⟩ :=
  congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext h)))

/-- Reduced chain length capping loop chains (`src e = dst e`) at `4` and proper chains
(`src e ≠ dst e`) at `3`. -/
noncomputable def chainRedLen (src dst : E → B) (len : E → ℕ) (e : E) : ℕ :=
  @ite _ (src e = dst e) (Classical.propDecidable _) (min (len e) 4) (min (len e) 3)

/-- Definitional formula for `SimpleGraph.chainRedLen`. -/
theorem chainRedLen_def (src dst : E → B) (len : E → ℕ) : chainRedLen src dst len = fun e ↦
    @ite _ (src e = dst e) (Classical.propDecidable _) (min (len e) 4) (min (len e) 3) := by
  rfl

/-- Pointwise formula for `SimpleGraph.chainRedLen` when equality on `B` is decidable. -/
@[simp, grind =]
theorem chainRedLen_apply [DecidableEq B] (src dst : E → B) (len : E → ℕ) (e : E) :
    chainRedLen src dst len e = if src e = dst e then min (len e) 4 else min (len e) 3 := by
  rw [chainRedLen_def]; dsimp only; split_ifs <;> rfl

/-- On a loop chain (`src e = dst e`), `chainRedLen` equals `min (len e) 4`. -/
theorem chainRedLen_of_eq {src dst : E → B} (len : E → ℕ) {e : E} (h : src e = dst e) :
    chainRedLen src dst len e = min (len e) 4 := by rw [chainRedLen_def]; exact ite_eq_left h

/-- On a proper chain (`src e ≠ dst e`), `chainRedLen` equals `min (len e) 3`. -/
theorem chainRedLen_of_ne {src dst : E → B} (len : E → ℕ) {e : E} (h : src e ≠ dst e) :
    chainRedLen src dst len e = min (len e) 3 := by rw [chainRedLen_def]; exact ite_eq_right h

/-- `chainRedLen` never exceeds the original chain length `len e`. -/
theorem chainRedLen_le (src dst : E → B) (len : E → ℕ) (e : E) :
    chainRedLen src dst len e ≤ len e := by
  by_cases h : src e = dst e <;> [rw [chainRedLen_of_eq len h]; rw [chainRedLen_of_ne len h]] <;>
    exact min_le_left _ _

/-- `chainRedLen` preserves `IsSimpleSubdivision`. -/
theorem isSimpleSubdivision_chainRedLen {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) :
    IsSimpleSubdivision src dst (chainRedLen src dst len) := by
  obtain ⟨h1, hloop, hpar⟩ := isSimpleSubdivision_iff.mp hValid
  have h1_iff : ∀ e : E, chainRedLen src dst len e = 1 ↔ len e = 1 := fun e ↦ by
    by_cases heq : src e = dst e <;>
      [rw [chainRedLen_of_eq len heq]; rw [chainRedLen_of_ne len heq]] <;> omega
  rw [isSimpleSubdivision_iff]
  refine ⟨fun e ↦ ?_, fun e heq ↦ ?_, fun e₁ e₂ hne hl₁ hl₂ ↦
    hpar e₁ e₂ hne ((h1_iff e₁).mp hl₁) ((h1_iff e₂).mp hl₂)⟩
  · by_cases heq : src e = dst e <;>
      [rw [chainRedLen_of_eq len heq]; rw [chainRedLen_of_ne len heq]] <;> (have := h1 e; omega)
  · rw [chainRedLen_of_eq len heq]; have := hloop e heq; omega

/-- `chainRedLen` preserves connectedness of `chainGraph`. -/
theorem connected_chainGraph_chainRedLen_iff {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) :
    (chainGraph src dst (chainRedLen src dst len)).Connected ↔
      (chainGraph src dst len).Connected := by
  by_cases hB : Nonempty B
  · rw [connected_chainGraph_iff (isSimpleSubdivision_chainRedLen hValid),
      connected_chainGraph_iff hValid]
  · rw [not_nonempty_iff] at hB
    constructor <;> intro hC <;>
      exact (hB.false (hC.nonempty.some.elim id (fun p ↦ src p.1))).elim

/-- `chainRedLen` preserves the exact degree of every branch vertex `Sum.inl b` in
`chainGraph`. -/
theorem degree_chainGraph_chainRedLen_inl [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) (b : B) :
    (chainGraph src dst (chainRedLen src dst len)).degree (Sum.inl b) =
      (chainGraph src dst len).degree (Sum.inl b) := by
  rw [degree_chainGraph_inl (isSimpleSubdivision_chainRedLen hValid) b,
    degree_chainGraph_inl hValid b]

private def subdivideEdge {V : Type*} (H : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some x => x = u ∨ x = v
    | some x, none => x = u ∨ x = v
    | some x, some y => H.Adj x y ∧ s(x, y) ≠ s(u, v)
  symm := ⟨by
    rintro (_ | x) (_ | y) h <;> try exact h
    exact ⟨h.1.symm, by have := h.2; rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨by rintro (_ | x) h <;> [exact h; exact H.loopless.irrefl x h.1]⟩

private lemma subdivideEdge_adj_none_none {V : Type*} (H : SimpleGraph V) (u v : V) :
    ¬(subdivideEdge H u v).Adj none none := id

@[simp] private lemma subdivideEdge_adj_none_some {V : Type*} (H : SimpleGraph V) (u v x : V) :
    (subdivideEdge H u v).Adj none (some x) ↔ x = u ∨ x = v := Iff.rfl

@[simp] private lemma subdivideEdge_adj_some_none {V : Type*} (H : SimpleGraph V) (u v x : V) :
    (subdivideEdge H u v).Adj (some x) none ↔ x = u ∨ x = v := Iff.rfl

@[simp] private lemma subdivideEdge_adj_some_some {V : Type*} (H : SimpleGraph V) (u v x y : V) :
    (subdivideEdge H u v).Adj (some x) (some y) ↔ H.Adj x y ∧ s(x, y) ≠ s(u, v) := Iff.rfl

private lemma subdivideEdge_symm_eq {V : Type*} (H : SimpleGraph V) (u v : V) :
    subdivideEdge H u v = subdivideEdge H v u := by
  ext (_ | x) (_ | y) <;> simp [or_comm, Sym2.eq_swap]

private lemma subdivideEdge_isTree_and_leaves {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hH : H.IsTree) {u v : V} (huv : H.Adj u v) : (subdivideEdge H u v).IsTree ∧
      (cLeaves (subdivideEdge H u v)).card = (cLeaves H).card := by
  classical
  set S := subdivideEdge H u v
  have hwalk : ∀ {a b : V}, H.Walk a b → S.Reachable (some a) (some b) := by
    intro a b p; induction p with
    | nil => exact Reachable.rfl
    | @cons a b _ hab _ ih =>
      refine Reachable.trans ?_ ih
      by_cases heq : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact (Adj.reachable (v := none) (by simp [S])).trans
            (Adj.reachable (u := none) (by simp [S]))
      · exact Adj.reachable ⟨hab, heq⟩
  have hConn : S.Connected := by
    have hr : ∀ z : Option V, S.Reachable (some u) z := fun
      | none => Adj.reachable (v := none) (by simp [S]) | some w => hwalk (hH.connected u w).some
    exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩
  have hdeg_none : S.degree none = 2 := by
    have hset : S.neighborFinset none = {some u, some v} := by ext (_ | x) <;> simp [S]
    rw [← card_neighborFinset_eq_degree, hset,
      Finset.card_pair ((Option.some_injective V).ne huv.ne)]
  have hdeg_end : ∀ {a b : V}, H.Adj a b →
      (subdivideEdge H a b).degree (some a) = H.degree a := by
    intro a b hab; have hset : (subdivideEdge H a b).neighborFinset (some a) = insert none
        (((H.neighborFinset a).erase b).map ⟨Option.some, Option.some_injective V⟩) := by
      ext (_ | y)
      · simp
      · simp only [mem_neighborFinset, subdivideEdge_adj_some_some, Finset.mem_insert,
          reduceCtorEq, false_or, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk,
          Option.some.injEq, exists_eq_right]
        exact ⟨fun ⟨hadj, hne⟩ ↦ ⟨fun hyb ↦ hne (hyb ▸ rfl), hadj⟩, fun ⟨hyb, hadj⟩ ↦ ⟨hadj,
          fun h ↦ (Sym2.eq_iff.mp h).elim (fun h1 ↦ hyb h1.2) (fun h2 ↦ hab.ne h2.1)⟩⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem (by simp),
      Finset.card_map, Finset.card_erase_add_one ((mem_neighborFinset H a b).mpr hab),
      card_neighborFinset_eq_degree]
  have hdeg_some : ∀ x : V, S.degree (some x) = H.degree x := fun x ↦ by
    by_cases hxu : x = u
    · subst hxu; exact hdeg_end huv
    · by_cases hxv : x = v
      · subst hxv; have heq := subdivideEdge_symm_eq H u x
        have hnf : S.neighborFinset (some x) = (subdivideEdge H x u).neighborFinset (some x) := by
          ext z; simp [S, heq]
        rw [← card_neighborFinset_eq_degree, hnf, card_neighborFinset_eq_degree]
        exact hdeg_end huv.symm
      · have hset : S.neighborFinset (some x) =
            (H.neighborFinset x).map ⟨Option.some, Option.some_injective V⟩ := by
          ext (_ | y)
          · simp [S, hxu, hxv]
          · simp only [S, mem_neighborFinset, subdivideEdge_adj_some_some, Finset.mem_map,
              Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right]
            exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun h ↦
              (Sym2.eq_iff.mp h).elim (fun h1 ↦ hxu h1.1) (fun h2 ↦ hxv h2.1)⟩⟩
        rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, card_neighborFinset_eq_degree]
  have hhandS := S.sum_degrees_eq_twice_card_edges; rw [Fintype.sum_option, hdeg_none] at hhandS
  have hsum_some : (∑ x : V, S.degree (some x)) = 2 * H.edgeFinset.card := by
    simp_rw [hdeg_some]; exact H.sum_degrees_eq_twice_card_edges
  have hcH := hH.card_edgeFinset
  have hTree : S.IsTree := isTree_iff_connected_and_card.mpr ⟨hConn, by
    rw [Nat.card_coe_set_eq, ← S.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_option]; omega⟩
  have hleaves : S.leaves = H.leaves.map ⟨Option.some, Option.some_injective V⟩ := by
    ext (_ | x) <;> simp [mem_leaves_iff, hdeg_none, hdeg_some]
  refine ⟨hTree, ?_⟩
  rw [← card_leaves_eq_cLeaves, ← card_leaves_eq_cLeaves, hleaves, Finset.card_map]

private lemma maxLeafNum_chainGraph_le_update_succ [Fintype B] [Fintype E] [DecidableEq E]
    {src dst : E → B} {len' : E → ℕ} (e₀ : E) (h3 : 3 ≤ len' e₀) :
    (chainGraph src dst len').maxLeafNum ≤
      (chainGraph src dst (Function.update len' e₀ (len' e₀ + 1))).maxLeafNum := by
  classical
  set len₂ := Function.update len' e₀ (len' e₀ + 1)
  let V₁ := B ⊕ Σ e : E, Fin (len' e - 1)
  let V₂ := B ⊕ Σ e : E, Fin (len₂ e - 1)
  have hl₂_eq : len₂ e₀ = len' e₀ + 1 := Function.update_self e₀ (len' e₀ + 1) len'
  have hl₂_ne : ∀ {e : E}, e ≠ e₀ → len₂ e = len' e := fun h ↦ Function.update_of_ne h _ _
  let z₀ : V₁ := Sum.inr ⟨e₀, ⟨0, by omega⟩⟩
  let z₁ : V₁ := Sum.inr ⟨e₀, ⟨1, by omega⟩⟩
  let w₁ : V₂ := Sum.inr ⟨e₀, ⟨1, by omega⟩⟩
  let ιIdx : ∀ (e : E), Fin (len' e - 1) → Fin (len₂ e - 1) := fun e i ↦
    if h : e = e₀ then
      if i.1 = 0 then ⟨0, by subst h; omega⟩ else ⟨i.1 + 1, by subst h; have := i.2; omega⟩
    else ⟨i.1, by rw [hl₂_ne h]; exact i.2⟩
  let ι : V₁ → V₂ := fun | Sum.inl b => Sum.inl b | Sum.inr ⟨e, i⟩ => Sum.inr ⟨e, ιIdx e i⟩
  let f : Option V₁ → V₂ := fun | none => w₁ | some x => ι x
  have hf_inj : Function.Injective f := by
    have hι_ne_w₁ : ∀ x : V₁, ι x ≠ w₁ := by
      rintro (b | ⟨e, i⟩) h
      · dsimp only [ι, w₁] at h; cases h
      · obtain ⟨rfl, hfin⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
        have hv := congrArg Fin.val (eq_of_heq hfin)
        by_cases hi0 : i.1 = 0
        · simp only [ιIdx, ↓reduceDIte, hi0, ↓reduceIte] at hv; cases hv
        · simp only [ιIdx, ↓reduceDIte, hi0, ↓reduceIte] at hv; omega
    have hι_inj : Function.Injective ι := by
      rintro (b₁ | ⟨e₁, i₁⟩) (b₂ | ⟨e₂, i₂⟩) h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · dsimp only [ι] at h; cases h
      · dsimp only [ι] at h; cases h
      · obtain ⟨rfl, hfin⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
        have hv := congrArg Fin.val (eq_of_heq hfin)
        by_cases he : e₁ = e₀
        · subst he; simp only [ιIdx, ↓reduceDIte] at hv
          by_cases h10 : i₁.1 = 0 <;> by_cases h20 : i₂.1 = 0 <;>
            simp only [h10, h20, ↓reduceIte] at hv <;> exact inr_fin_eq (by omega)
        · simp only [ιIdx, he, ↓reduceDIte] at hv; exact inr_fin_eq hv
    rintro (_ | x) (_ | y) h
    · rfl
    · exact (hι_ne_w₁ y h.symm).elim
    · exact (hι_ne_w₁ x h).elim
    · exact congrArg some (hι_inj h)
  have hcard_eq : Fintype.card (Option V₁) = Fintype.card V₂ := by
    simp only [V₁, V₂, Fintype.card_option, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_fin]
    have h1 := Finset.add_sum_erase Finset.univ (fun e ↦ len' e - 1) (Finset.mem_univ e₀)
    have h2 := Finset.add_sum_erase Finset.univ (fun e ↦ len₂ e - 1) (Finset.mem_univ e₀)
    have her : (Finset.univ.erase e₀).sum (fun e ↦ len' e - 1) =
        (Finset.univ.erase e₀).sum (fun e ↦ len₂ e - 1) :=
      Finset.sum_congr rfl fun e he ↦ by rw [hl₂_ne (Finset.mem_erase.mp he).1]
    omega
  let eqv : Option V₁ ≃ V₂ :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
  set G₁ := chainGraph src dst len'
  set G₂ := chainGraph src dst len₂
  have hadj_inl_inr : ∀ (u : B) (p : Σ e : E, Fin (len' e - 1)),
      G₁.Adj (Sum.inl u) (Sum.inr p) → G₂.Adj (Sum.inl u) (ι (Sum.inr p)) := by
    rintro u ⟨e, i⟩ hadj
    rw [chainGraph_adj_inl_inr] at hadj ⊢; dsimp only [ι, ιIdx] at hadj ⊢
    by_cases he : e = e₀
    · subst he; simp only [↓reduceDIte]
      rcases hadj with ⟨rfl, hi0⟩ | ⟨rfl, hi1⟩
      · exact Or.inl ⟨rfl, by rw [ite_eq_left hi0]⟩
      · refine Or.inr ⟨rfl, ?_⟩; rw [ite_eq_right (by omega : i.1 ≠ 0)]; dsimp only; omega
    · simp only [he, ↓reduceDIte, hl₂_ne he]; exact hadj
  have hadj_ι : ∀ {x y : V₁}, G₁.Adj x y → s(x, y) ≠ s(z₀, z₁) → G₂.Adj (ι x) (ι y) := by
    rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩) hadj hne_z
    · rw [chainGraph_adj_inl_inl] at hadj ⊢
      obtain ⟨huv, e, hle1, hsym⟩ := hadj
      exact ⟨huv, e, (hl₂_ne fun h ↦ by subst h; omega).trans hle1, hsym⟩
    · exact hadj_inl_inr u ⟨e₂, i₂⟩ hadj
    · exact (hadj_inl_inr v ⟨e₁, i₁⟩ hadj.symm).symm
    · have hadj' := (chainGraph_adj_inr_inr src dst len' _ _).mp hadj
      dsimp only at hadj'; obtain ⟨rfl, hij⟩ := hadj'
      rw [chainGraph_adj_inr_inr]; dsimp only [ι, ιIdx]; refine ⟨rfl, ?_⟩
      by_cases he : e₁ = e₀
      · subst he; simp only [↓reduceDIte]
        by_cases h10 : i₁.1 = 0
        · exact (hne_z (Sym2.eq_iff.mpr
            (Or.inl ⟨inr_fin_eq h10, inr_fin_eq (by dsimp only; omega)⟩))).elim
        · by_cases h20 : i₂.1 = 0
          · exact (hne_z (Sym2.eq_iff.mpr
              (Or.inr ⟨inr_fin_eq (by dsimp only; omega), inr_fin_eq h20⟩))).elim
          · rw [ite_eq_right h10, ite_eq_right h20]; dsimp only; omega
      · simp only [he, ↓reduceDIte]; exact hij
  have hw₁_z₀ : G₂.Adj w₁ (ι z₀) := by simp [w₁, z₀, ι, ιIdx, G₂]
  have hw₁_z₁ : G₂.Adj w₁ (ι z₁) := by simp [w₁, z₁, ι, ιIdx, G₂]
  refine maxLeafNum_le_of_forall_isTree fun H₁ hH₁G₁ hH₁tree ↦ ?_
  by_cases hadj01 : H₁.Adj z₀ z₁
  · obtain ⟨hKtree, hKleaves⟩ := subdivideEdge_isTree_and_leaves hH₁tree hadj01
    rw [← hKleaves]
    refine card_cLeaves_le_maxLeafNum_of_equiv hKtree eqv ?_
    rintro (_ | x) (_ | y) hab
    · exact hab.elim
    · exact (subdivideEdge_adj_none_some H₁ z₀ z₁ y).mp hab |>.elim (· ▸ hw₁_z₀) (· ▸ hw₁_z₁)
    · exact (subdivideEdge_adj_some_none H₁ z₀ z₁ x).mp hab |>.elim
        (· ▸ hw₁_z₀.symm) (· ▸ hw₁_z₁.symm)
    · exact hadj_ι (hH₁G₁ hab.1) hab.2
  · refine (card_cLeaves_le_attachLeaf H₁ z₀).trans
      (card_cLeaves_le_maxLeafNum_of_equiv (isTree_attachLeaf hH₁tree z₀) eqv ?_)
    rintro (_ | x) (_ | y) hab
    · exact (attachLeaf_adj_none_none H₁ z₀ hab).elim
    · rw [(attachLeaf_adj_none_some H₁ z₀ y).mp hab]; exact hw₁_z₀
    · rw [(attachLeaf_adj_some_none H₁ z₀ x).mp hab]; exact hw₁_z₀.symm
    · have hxy : H₁.Adj x y := (attachLeaf_adj_some_some H₁ z₀ x y).mp hab
      refine hadj_ι (hH₁G₁ hxy) fun heq ↦ hadj01 ?_
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxy; exact hxy.symm]

/-- Capping loop chains at length `4` and proper chains at length `3` never increases the maximum
leaf number of `chainGraph`. -/
theorem maxLeafNum_chainGraph_chainRedLen_le [Fintype B] [Fintype E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) :
    (chainGraph src dst (chainRedLen src dst len)).maxLeafNum ≤
      (chainGraph src dst len).maxLeafNum := by
  classical
  suffices ∀ (n : ℕ) (L : E → ℕ), IsSimpleSubdivision src dst L →
      (∑ e : E, (L e - chainRedLen src dst L e)) = n →
      (chainGraph src dst (chainRedLen src dst L)).maxLeafNum ≤
        (chainGraph src dst L).maxLeafNum from this _ len hValid rfl
  intro n; induction n with
  | zero =>
    intro L _ hsum
    have heq : chainRedLen src dst L = L := funext fun e ↦ by
      have := Finset.sum_eq_zero_iff.mp hsum e (Finset.mem_univ e)
      have := chainRedLen_le src dst L e; omega
    rw [heq]
  | succ m ih =>
    intro L hVL hsum
    have hex : ∃ e₀ : E, chainRedLen src dst L e₀ < L e₀ := by
      by_contra! hall
      have : (∑ e : E, (L e - chainRedLen src dst L e)) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ Nat.sub_eq_zero_of_le (hall e)
      omega
    obtain ⟨e₀, he₀⟩ := hex
    set L' : E → ℕ := Function.update L e₀ (L e₀ - 1)
    have hL'_self : L' e₀ = L e₀ - 1 := Function.update_self e₀ _ L
    have hL'_ne : ∀ {e : E}, e ≠ e₀ → L' e = L e := fun hne ↦ Function.update_of_ne hne _ L
    have h3 : 3 ≤ L' e₀ := by
      rw [hL'_self]
      by_cases heq : src e₀ = dst e₀ <;>
        [rw [chainRedLen_of_eq L heq] at he₀; rw [chainRedLen_of_ne L heq] at he₀] <;> omega
    have hred_eq : chainRedLen src dst L' = chainRedLen src dst L := funext fun e ↦ by
      by_cases he : e = e₀
      · subst he
        by_cases heq : src e = dst e
        · rw [chainRedLen_of_eq L' heq, chainRedLen_of_eq L heq, hL'_self]
          rw [chainRedLen_of_eq L heq] at he₀; omega
        · rw [chainRedLen_of_ne L' heq, chainRedLen_of_ne L heq, hL'_self]
          rw [chainRedLen_of_ne L heq] at he₀; omega
      · by_cases heq : src e = dst e
        · rw [chainRedLen_of_eq L' heq, chainRedLen_of_eq L heq, hL'_ne he]
        · rw [chainRedLen_of_ne L' heq, chainRedLen_of_ne L heq, hL'_ne he]
    have hVL' : IsSimpleSubdivision src dst L' := by
      obtain ⟨h1, hloop, hpar⟩ := isSimpleSubdivision_iff.mp hVL; rw [isSimpleSubdivision_iff]
      refine ⟨fun e ↦ ?_, fun e heq ↦ ?_, fun e₁ e₂ hne hl₁ hl₂ ↦ hpar e₁ e₂ hne ?_ ?_⟩
      · by_cases he : e = e₀ <;> [subst he; rw [hL'_ne he]] <;> [omega; exact h1 e]
      · by_cases he : e = e₀ <;> [subst he; rw [hL'_ne he]] <;> [omega; exact hloop e heq]
      · by_cases he : e₁ = e₀; · subst he; omega
        · rwa [hL'_ne he] at hl₁
      · by_cases he : e₂ = e₀; · subst he; omega
        · rwa [hL'_ne he] at hl₂
    have hsum' : (∑ e : E, (L' e - chainRedLen src dst L' e)) = m := by
      rw [hred_eq]
      have h1 := Finset.add_sum_erase Finset.univ (fun e ↦ L' e - chainRedLen src dst L e)
        (Finset.mem_univ e₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun e ↦ L e - chainRedLen src dst L e)
        (Finset.mem_univ e₀)
      have her : (Finset.univ.erase e₀).sum (fun e ↦ L' e - chainRedLen src dst L e) =
          (Finset.univ.erase e₀).sum (fun e ↦ L e - chainRedLen src dst L e) :=
        Finset.sum_congr rfl fun e he ↦ by rw [hL'_ne (Finset.mem_erase.mp he).1]
      omega
    have hL_upd : Function.update L' e₀ (L' e₀ + 1) = L := funext fun e ↦ by
      by_cases he : e = e₀
      · subst he; rw [Function.update_self]; omega
      · rw [Function.update_of_ne he, hL'_ne he]
    calc (chainGraph src dst (chainRedLen src dst L)).maxLeafNum
        = (chainGraph src dst (chainRedLen src dst L')).maxLeafNum := by rw [hred_eq]
      _ ≤ (chainGraph src dst L').maxLeafNum := ih L' hVL' hsum'
      _ ≤ (chainGraph src dst (Function.update L' e₀ (L' e₀ + 1))).maxLeafNum :=
          maxLeafNum_chainGraph_le_update_succ e₀ h3
      _ = (chainGraph src dst L).maxLeafNum := by rw [hL_upd]

end ChainSubdivision

/-! ### 4. Leafy Spanning Tree Bound (`≤ 8 * maxLeafNum`) -/

section LeafySpanningTree
private lemma mem_edge_adj {W : Type*} {u v x y : W} :
    (edge u v).Adj x y ↔ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y := edge_adj u v x y

private structure IsSubtreeOn {W : Type*} (J : SimpleGraph W) (U : Finset W)
    (T : SimpleGraph W) : Prop where
  le_graph : T ≤ J
  adj_mem : ∀ ⦃x y : W⦄, T.Adj x y → x ∈ U ∧ y ∈ U
  two_le_card : 2 ≤ U.card
  acyclic : T.IsAcyclic
  reachable : ∀ ⦃x y : W⦄, x ∈ U → y ∈ U → T.Reachable x y

private lemma IsSubtreeOn.notMem_degree_eq_zero {W : Type*} [Fintype W] {J T : SimpleGraph W}
    [DecidableRel T.Adj] {U : Finset W} (h : IsSubtreeOn J U T) {z : W} (hz : z ∉ U) :
    T.degree z = 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun w hw ↦ hz (h.adj_mem ((mem_neighborFinset T z w).mp hw)).1

private lemma IsSubtreeOn.cLeaves_subset {W : Type*} [Fintype W] {J T : SimpleGraph W}
    {U : Finset W} (h : IsSubtreeOn J U T) : cLeaves T ⊆ U := by
  classical
  rw [← leaves_eq_cLeaves]; intro z hz; by_contra hnot
  have := h.notMem_degree_eq_zero hnot; have := mem_leaves_iff.mp hz; omega

private lemma IsSubtreeOn.one_le_degree {W : Type*} [Fintype W] {J T : SimpleGraph W}
    [DecidableRel T.Adj] {U : Finset W} (h : IsSubtreeOn J U T) {u : W} (hu : u ∈ U) :
    1 ≤ T.degree u := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hu]; have := h.two_le_card; omega : 0 < (U.erase u).card)
  obtain ⟨p⟩ := h.reachable hu (Finset.mem_of_mem_erase hv); rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨p.snd, (mem_neighborFinset T u p.snd).mpr
    (p.adj_snd (Walk.not_nil_of_ne (Finset.mem_erase.mp hv).1.symm))⟩

private lemma isSubtreeOn_sup_edge {W : Type*} [DecidableEq W] {J T : SimpleGraph W}
    {U : Finset W} (h : IsSubtreeOn J U T) {a b : W} (ha : a ∈ U) (hb : b ∉ U)
    (hab : J.Adj a b) : IsSubtreeOn J (insert b U) (T ⊔ edge a b) := by
  have hne : a ≠ b := fun heq ↦ hb (heq ▸ ha)
  have hnotR : ¬T.Reachable a b := by
    suffices ∀ x ∈ U, ∀ y ∉ U, ¬T.Reachable x y from this a ha b hb
    intro x hx y hy ⟨p⟩
    induction p with | nil => exact hy hx | cons hxy _ ih => exact ih (h.adj_mem hxy).2 hy
  have hadj_ab : (T ⊔ edge a b).Adj a b := Or.inr (mem_edge_adj.mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  refine ⟨sup_le h.le_graph ?_, ?_, ?_, h.acyclic.sup_edge_of_not_reachable hnotR, ?_⟩
  · intro x y hxy
    rcases (mem_edge_adj.mp hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
  · intro x y hxy
    rcases hxy with hT | hedge
    · exact ⟨Finset.mem_insert_of_mem (h.adj_mem hT).1, Finset.mem_insert_of_mem (h.adj_mem hT).2⟩
    · rcases (mem_edge_adj.mp hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha]
  · rw [Finset.card_insert_of_notMem hb]; have := h.two_le_card; omega
  · have hr_a : ∀ z ∈ insert b U, (T ⊔ edge a b).Reachable a z := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzU
      · exact hadj_ab.reachable
      · exact (h.reachable ha hzU).mono le_sup_left
    exact fun x y hx hy ↦ (hr_a x hx).symm.trans (hr_a y hy)

private lemma cLeaves_sup_edge_eq {W : Type*} [Fintype W] [DecidableEq W] {J T : SimpleGraph W}
    {U : Finset W} (h : IsSubtreeOn J U T) {a b : W} (ha : a ∈ U) (hb : b ∉ U) :
    cLeaves (T ⊔ edge a b) = insert b ((cLeaves T).erase a) := by
  classical
  have hne : a ≠ b := fun heq ↦ hb (heq ▸ ha); have hd1 : 1 ≤ T.degree a := h.one_le_degree ha
  rw [← leaves_eq_cLeaves, ← leaves_eq_cLeaves]
  ext z; simp only [mem_leaves_iff, Finset.mem_insert, Finset.mem_erase]
  by_cases hzb : z = b
  · subst hzb; simp only [true_or, iff_true, ← card_neighborFinset_eq_degree]
    have hset : (T ⊔ edge a z).neighborFinset z = {a} := by
      ext w; rw [mem_neighborFinset, sup_adj, mem_edge_adj, Finset.mem_singleton]
      refine ⟨fun hw ↦ ?_, fun hwa ↦ Or.inr ⟨Or.inr ⟨rfl, hwa⟩, hwa ▸ hne.symm⟩⟩
      rcases hw with hT | ⟨⟨hba, -⟩ | ⟨-, haw⟩, -⟩
      · exact (hb (h.adj_mem hT).1).elim
      · exact (hne hba.symm).elim
      · exact haw
    rw [hset, Finset.card_singleton]
  · by_cases hza : z = a
    · subst hza; simp only [hzb, ne_eq, not_true_eq_false, false_and, or_self, iff_false]
      have hset : (T ⊔ edge z b).neighborFinset z = insert b (T.neighborFinset z) := by
        ext w
        rw [mem_neighborFinset, sup_adj, mem_edge_adj, Finset.mem_insert, mem_neighborFinset]
        refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
        · rcases hw with hT | ⟨⟨-, hwb⟩ | ⟨hab', -⟩, -⟩
          · exact Or.inr hT
          · exact Or.inl hwb
          · exact (hne hab').elim
        · rcases hw with rfl | hT <;> [exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩; exact Or.inl hT]
      have hb_not : b ∉ T.neighborFinset z := fun hm ↦
        hb (h.adj_mem ((mem_neighborFinset T z b).mp hm)).2
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hb_not,
        card_neighborFinset_eq_degree]; omega
    · have hset : (T ⊔ edge a b).neighborFinset z = T.neighborFinset z := by
        ext w; simp only [mem_neighborFinset, sup_adj, mem_edge_adj, or_iff_left_iff_imp]
        rintro ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩ <;> [exact (hza rfl).elim; exact (hzb rfl).elim]
      simp [← card_neighborFinset_eq_degree, hset, hzb, hza]

private lemma cLeaves_sup_edge_of_leaf {W : Type*} [Fintype W] {J T : SimpleGraph W}
    {U : Finset W} (h : IsSubtreeOn J U T) {a b : W} (ha : a ∈ cLeaves T) (hb : b ∉ U) :
    (cLeaves (T ⊔ edge a b)).card = (cLeaves T).card ∧
      b ∈ cLeaves (T ⊔ edge a b) ∧ a ∉ cLeaves (T ⊔ edge a b) := by
  classical
  have haU := h.cLeaves_subset ha; have hne : a ≠ b := fun heq ↦ hb (heq ▸ haU)
  have hb_not : b ∉ (cLeaves T).erase a := fun hm ↦
    hb (h.cLeaves_subset (Finset.mem_of_mem_erase hm))
  rw [cLeaves_sup_edge_eq h haU hb]
  exact ⟨by rw [Finset.card_insert_of_notMem hb_not, Finset.card_erase_add_one ha],
    Finset.mem_insert_self _ _, by simp [hne]⟩

private lemma cLeaves_sup_edge_of_notMem_cLeaves {W : Type*} [Fintype W] {J T : SimpleGraph W}
    {U : Finset W} (h : IsSubtreeOn J U T) {a b : W} (haU : a ∈ U) (ha_nl : a ∉ cLeaves T)
    (hb : b ∉ U) : (cLeaves (T ⊔ edge a b)).card = (cLeaves T).card + 1 := by
  classical
  rw [cLeaves_sup_edge_eq h haU hb, Finset.erase_eq_of_notMem ha_nl,
    Finset.card_insert_of_notMem fun hm ↦ hb (h.cLeaves_subset hm)]

private lemma le_maxLeafNum_of_isSubtreeOn {W : Type*} [Fintype W] {J : SimpleGraph W}
    (hConn : J.Connected) {U : Finset W} {T : SimpleGraph W} (hST : IsSubtreeOn J U T) :
    (cLeaves T).card ≤ J.maxLeafNum := by
  classical
  suffices ∀ (k : ℕ) (U' : Finset W) (T' : SimpleGraph W),
      IsSubtreeOn J U' T' → Fintype.card W - U'.card = k → (cLeaves T').card ≤ J.maxLeafNum from
    this (Fintype.card W - U.card) U T hST rfl
  intro k; induction k with
  | zero =>
    intro U' T' hST' hsub; have huniv : U' = Finset.univ := Finset.eq_univ_of_card U'
      (le_antisymm (Finset.card_le_univ U') (Nat.le_of_sub_eq_zero hsub))
    have : Nonempty W := hConn.nonempty; rw [← card_leaves_eq_cLeaves]
    exact le_maxLeafNum_of_le_of_isTree hST'.le_graph
      ⟨⟨fun x y ↦ hST'.reachable (by simp [huniv]) (by simp [huniv])⟩, hST'.acyclic⟩
  | succ m ih =>
    intro U' T' hST' hsub; obtain ⟨z, -, hzU⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_univ]; omega : U'.card < (Finset.univ : Finset W).card)
    obtain ⟨u₀, hu₀⟩ : U'.Nonempty := Finset.card_pos.mp (by have := hST'.two_le_card; omega)
    obtain ⟨d, -, hd1, hd2⟩ := (hConn u₀ z).some.exists_boundary_dart (U' : Set W) hu₀ hzU
    have hm' : Fintype.card W - (insert d.snd U').card = m := by
      rw [Finset.card_insert_of_notMem hd2]; omega
    have hle := ih (insert d.snd U') (T' ⊔ edge d.fst d.snd)
      (isSubtreeOn_sup_edge hST' hd1 hd2 d.adj) hm'
    by_cases hleaf : d.fst ∈ cLeaves T'
    · have hl := (cLeaves_sup_edge_of_leaf hST' hleaf hd2).1; omega
    · have hl := cLeaves_sup_edge_of_notMem_cLeaves hST' hd1 hleaf hd2; omega

private lemma extendSubtreeChain {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W} :
    ∀ (ps : List W) {U : Finset W} {T : SimpleGraph W} {x : W},
      IsSubtreeOn J U T → x ∈ cLeaves T → ps.Nodup → (∀ z ∈ ps, z ∉ U) → (x :: ps).IsChain J.Adj →
      ∃ T₁ : SimpleGraph W, IsSubtreeOn J (U ∪ ps.toFinset) T₁ ∧
        (cLeaves T₁).card = (cLeaves T).card ∧
        (x :: ps).getLast (List.cons_ne_nil _ _) ∈ cLeaves T₁
  | [], _, T, _, hST, hx, _, _, _ => ⟨T, by simpa using hST, rfl, hx⟩
  | y :: qs, U, T, _, hST, hx, hnodup, hnotU, hchain => by
    obtain ⟨hy_qs, hqs_nodup⟩ := List.nodup_cons.mp hnodup
    have hyU : y ∉ U := hnotU y List.mem_cons_self
    have hST' := isSubtreeOn_sup_edge hST (hST.cLeaves_subset hx) hyU (List.IsChain.rel hchain)
    obtain ⟨hl_card, hy_leaf, -⟩ := cLeaves_sup_edge_of_leaf hST hx hyU
    have hnotU' : ∀ z ∈ qs, z ∉ insert y U := fun z hz hm ↦
      (Finset.mem_insert.mp hm).elim (fun h ↦ hy_qs (h ▸ hz))
        (hnotU z (List.mem_cons_of_mem y hz))
    obtain ⟨T₁, hST₁, hcard₁, hlast₁⟩ :=
      extendSubtreeChain qs hST' hy_leaf hqs_nodup hnotU' (List.IsChain.tail hchain)
    have hunion : insert y U ∪ qs.toFinset = U ∪ (y :: qs).toFinset := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    exact ⟨T₁, hunion ▸ hST₁, hcard₁.trans hl_card, by simpa using hlast₁⟩

private lemma ruleTwo_step {W : Type*} [Fintype W] {J T : SimpleGraph W} {U : Finset W}
    (hST : IsSubtreeOn J U T) {x : W} (hx : x ∈ cLeaves T) {ps : List W} (hnodup : ps.Nodup)
    (hlen : ps.length ≤ 4) (hps : ∀ z ∈ ps, z ∉ U) (hchain : (x :: ps).IsChain J.Adj)
    {w₁ w₂ : W} (hw₁U : w₁ ∉ U) (hw₂U : w₂ ∉ U) (hw₁ps : w₁ ∉ ps) (hw₂ps : w₂ ∉ ps)
    (hw₁₂ : w₁ ≠ w₂) (hadj₁ : J.Adj ((x :: ps).getLast (List.cons_ne_nil _ _)) w₁)
    (hadj₂ : J.Adj ((x :: ps).getLast (List.cons_ne_nil _ _)) w₂) :
    ∃ (U' : Finset W) (T' : SimpleGraph W),
      IsSubtreeOn J U' T' ∧ U.card < U'.card ∧ U'.card ≤ U.card + 6 ∧
      (cLeaves T').card = (cLeaves T).card + 1 := by
  classical
  obtain ⟨T₁, hST₁, hcard₁, hlast₁⟩ := extendSubtreeChain ps hST hx hnodup hps hchain
  set U₁ := U ∪ ps.toFinset
  set last := (x :: ps).getLast (List.cons_ne_nil _ _)
  have hw₁_not : w₁ ∉ U₁ := by simp [U₁, hw₁U, hw₁ps]
  have hw₂_not : w₂ ∉ insert w₁ U₁ := by simp [U₁, hw₂U, hw₂ps, hw₁₂.symm]
  set T₂ := T₁ ⊔ edge last w₁
  have hST₂ := isSubtreeOn_sup_edge hST₁ (hST₁.cLeaves_subset hlast₁) hw₁_not hadj₁
  obtain ⟨hcard₂, -, hlast_nl⟩ := cLeaves_sup_edge_of_leaf hST₁ hlast₁ hw₁_not
  change (cLeaves T₂).card = (cLeaves T₁).card at hcard₂
  have hlast_U₂ : last ∈ insert w₁ U₁ := Finset.mem_insert_of_mem (hST₁.cLeaves_subset hlast₁)
  set T₃ := T₂ ⊔ edge last w₂
  have hST₃ := isSubtreeOn_sup_edge hST₂ hlast_U₂ hw₂_not hadj₂
  have hcard₃ : (cLeaves T₃).card = (cLeaves T₂).card + 1 :=
    cLeaves_sup_edge_of_notMem_cLeaves hST₂ hlast_U₂ hlast_nl hw₂_not
  have hdisj : Disjoint U ps.toFinset :=
    Finset.disjoint_right.mpr fun z hz ↦ hps z (List.mem_toFinset.mp hz)
  have hU₃_card : (insert w₂ (insert w₁ U₁)).card = U.card + ps.length + 2 := by
    rw [Finset.card_insert_of_notMem hw₂_not, Finset.card_insert_of_notMem hw₁_not,
      Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnodup]
  exact ⟨insert w₂ (insert w₁ U₁), T₃, hST₃, by omega, by omega, by omega⟩

private lemma exists_init_subtreeOn {W : Type*} [Fintype W] {J : SimpleGraph W}
    [DecidableRel J.Adj] (hConn : J.Connected) (hMin : ∀ v : W, 2 ≤ J.degree v) :
    ∃ (U₀ : Finset W) (T₀ : SimpleGraph W),
      IsSubtreeOn J U₀ T₀ ∧ U₀.card ≤ 6 * (cLeaves T₀).card := by
  classical
  obtain ⟨r⟩ := hConn.nonempty; obtain ⟨a₀, ha₀_mem⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree]; have := hMin r; omega : 0 < (J.neighborFinset r).card)
  have hra₀ : J.Adj r a₀ := (mem_neighborFinset J r a₀).mp ha₀_mem
  set U₀ : Finset W := {r, a₀}
  set T₀ : SimpleGraph W := edge r a₀
  have hST₀ : IsSubtreeOn J U₀ T₀ := by
    refine ⟨?_, ?_, Finset.card_pair hra₀.ne ▸ le_rfl, ?_, ?_⟩
    · intro x y hxy
      rcases (mem_edge_adj.mp hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hra₀
      · exact hra₀.symm
    · intro x y hxy
      rcases (mem_edge_adj.mp hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [U₀]
    · have hbot : (⊥ : SimpleGraph W) ⊔ edge r a₀ = T₀ := bot_sup_eq _
      rw [← hbot]; refine isAcyclic_bot.sup_edge_of_not_reachable ?_
      rintro ⟨p⟩; cases p with | nil => exact hra₀.ne rfl | cons h _ => exact h
    · have hr_r : ∀ z ∈ U₀, T₀.Reachable r z := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Reachable.rfl
        · rw [Finset.mem_singleton.mp hz']
          exact (mem_edge_adj.mpr ⟨Or.inl ⟨rfl, rfl⟩, hra₀.ne⟩).reachable
      exact fun x y hx hy ↦ (hr_r x hx).symm.trans (hr_r y hy)
  have hr_leaf : r ∈ cLeaves T₀ := by
    rw [← leaves_eq_cLeaves, mem_leaves_iff, ← card_neighborFinset_eq_degree]
    have hset : T₀.neighborFinset r = {a₀} := by
      ext w; rw [mem_neighborFinset, Finset.mem_singleton]
      change (edge r a₀).Adj r w ↔ w = a₀; rw [mem_edge_adj]
      exact ⟨fun h ↦ h.1.elim (fun h1 ↦ h1.2) (fun h2 ↦ (hra₀.ne h2.1).elim),
        fun h ↦ ⟨Or.inl ⟨rfl, h⟩, h ▸ hra₀.ne⟩⟩
    rw [hset, Finset.card_singleton]
  have hpos_l : 1 ≤ (cLeaves T₀).card := Finset.card_pos.mpr ⟨r, hr_leaf⟩
  have hcard_U₀ : U₀.card = 2 := Finset.card_pair hra₀.ne
  exact ⟨U₀, T₀, hST₀, by omega⟩

private lemma card_sdiff_le_two_mul_cLeaves_of_maximal {W : Type*} [Fintype W] [DecidableEq W]
    {J T : SimpleGraph W} [DecidableRel J.Adj] {U : Finset W} (hConn : J.Connected)
    (hMin : ∀ v : W, 2 ≤ J.degree v)
    (hNoThree : ∀ v₀ v₁ v₂ v₃ v₄ : W, ([v₀, v₁, v₂, v₃, v₄] : List W).Nodup →
      J.Adj v₀ v₁ → J.Adj v₁ v₂ → J.Adj v₂ v₃ → J.Adj v₃ v₄ →
        3 ≤ J.degree v₁ ∨ 3 ≤ J.degree v₂ ∨ 3 ≤ J.degree v₃) (hST : IsSubtreeOn J U T)
    (hRule1 : ∀ u ∈ U, u ∉ cLeaves T → ∀ y ∉ U, ¬J.Adj u y)
    (hRule2 : ∀ x ∈ cLeaves T, ∀ ps : List W, ps.Nodup → ps.length ≤ 4 →
      (∀ z ∈ ps, z ∉ U) → (x :: ps).IsChain J.Adj →
      ∀ w₁ w₂ : W, w₁ ∉ U → w₂ ∉ U → w₁ ∉ ps → w₂ ∉ ps → w₁ ≠ w₂ →
        J.Adj ((x :: ps).getLast (List.cons_ne_nil _ _)) w₁ →
        ¬J.Adj ((x :: ps).getLast (List.cons_ne_nil _ _)) w₂) :
    (Finset.univ \ U).card ≤ 2 * (cLeaves T).card := by
  classical
  set R : Finset W := Finset.univ \ U
  set L : Finset W := cLeaves T
  obtain ⟨r⟩ := hConn.nonempty
  have hFact1 : ∀ u ∈ U, ∀ y ∈ R, J.Adj u y → u ∈ L := fun u hu y hy huy ↦ by
    by_contra hnl; exact hRule1 u hu hnl y (Finset.mem_sdiff.mp hy).2 huy
  have hFact2 : ∀ x ∈ L, ∀ y₁ ∈ R, ∀ y₂ ∈ R, J.Adj x y₁ → J.Adj x y₂ → y₁ = y₂ := by
    intro x hx y₁ hy₁ y₂ hy₂ hx₁ hx₂; by_contra hne
    exact hRule2 x hx [] List.nodup_nil (by simp) (by simp) (List.isChain_singleton x)
      y₁ y₂ (Finset.mem_sdiff.mp hy₁).2 (Finset.mem_sdiff.mp hy₂).2 (by simp) (by simp) hne
      hx₁ hx₂
  have hFact3 : ∀ x ∈ L, ∀ y ∈ R, J.Adj x y →
      ∀ z₁ ∈ R, ∀ z₂ ∈ R, J.Adj y z₁ → J.Adj y z₂ → z₁ = z₂ := by
    intro x hx y hy hxy z₁ hz₁ z₂ hz₂ hyz₁ hyz₂; by_contra hne
    exact hRule2 x hx [y] (List.nodup_singleton y) (by simp)
      (by simpa using (Finset.mem_sdiff.mp hy).2)
      (List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton y⟩)
      z₁ z₂ (Finset.mem_sdiff.mp hz₁).2 (Finset.mem_sdiff.mp hz₂).2
      (by simp [hyz₁.ne.symm]) (by simp [hyz₂.ne.symm]) hne hyz₁ hyz₂
  have hDeg2Step : ∀ {x : W}, x ∈ L → ∀ {ps : List W} {prev z : W},
      ps.Nodup → ps.length ≤ 4 → (∀ u ∈ ps, u ∈ R) → (x :: ps).IsChain J.Adj →
      (x :: ps).getLast (List.cons_ne_nil _ _) = z →
      J.neighborFinset z ⊆ R → J.Adj prev z → (∀ u ∈ ps, J.Adj z u → u = prev) →
      J.degree z = 2 ∧ ∃ nxt ∈ R, nxt ≠ prev ∧ J.Adj z nxt := by
    intro x hxL ps prev z hnod hlen hpsR hch hlast hzsub hprev honly
    have hdeg2 : J.degree z = 2 := by
      have hge2 := hMin z; by_contra hne2
      have h3 : 3 ≤ (J.neighborFinset z).card := by rw [card_neighborFinset_eq_degree]; omega
      have her : 1 < ((J.neighborFinset z).erase prev).card := by
        rw [Finset.card_erase_of_mem ((mem_neighborFinset J z prev).mpr hprev.symm)]; omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ := Finset.one_lt_card.mp her
      obtain ⟨hw₁_ne, hw₁_nb⟩ := Finset.mem_erase.mp hw₁
      obtain ⟨hw₂_ne, hw₂_nb⟩ := Finset.mem_erase.mp hw₂
      have hadj₁ := (mem_neighborFinset J z w₁).mp hw₁_nb
      have hadj₂ := (mem_neighborFinset J z w₂).mp hw₂_nb
      exact hRule2 x hxL ps hnod hlen (fun u hu ↦ (Finset.mem_sdiff.mp (hpsR u hu)).2) hch
        w₁ w₂ (Finset.mem_sdiff.mp (hzsub hw₁_nb)).2 (Finset.mem_sdiff.mp (hzsub hw₂_nb)).2
        (fun hm ↦ hw₁_ne (honly w₁ hm hadj₁)) (fun hm ↦ hw₂_ne (honly w₂ hm hadj₂))
        hw₁₂ (hlast ▸ hadj₁) (hlast ▸ hadj₂)
    obtain ⟨nxt, hnxt⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset J z prev).mpr hprev.symm),
        card_neighborFinset_eq_degree, hdeg2]
      decide : 0 < ((J.neighborFinset z).erase prev).card)
    obtain ⟨hne, hnb⟩ := Finset.mem_erase.mp hnxt
    exact ⟨hdeg2, nxt, hzsub hnb, hne, (mem_neighborFinset J z nxt).mp hnb⟩
  let Depth0 : W → Prop := fun v ↦ ∃ x ∈ L, J.Adj x v
  let Depth1 : W → Prop := fun v ↦ ∃ x ∈ L, ∃ y ∈ R, J.Adj x y ∧ J.Adj y v
  have hCover : ∀ v ∈ R, Depth0 v ∨ Depth1 v := by
    intro v hvR; by_contra hnotP
    let S : Set W := (U : Set W) ∪ {z : W | z ∈ R ∧ (Depth0 z ∨ Depth1 z)}
    obtain ⟨u₀, hu₀⟩ : U.Nonempty := Finset.card_pos.mp (by have := hST.two_le_card; omega)
    have hv_notS : v ∉ S := fun hS ↦ hS.elim (Finset.mem_sdiff.mp hvR).2 (fun hP ↦ hnotP hP.2)
    obtain ⟨d, -, hd1, hd2⟩ :=
      (hConn u₀ v).some.exists_boundary_dart S (Set.mem_union_left _ hu₀) hv_notS
    set y₁ := d.fst; set y₂ := d.snd
    have hy₁y₂ : J.Adj y₁ y₂ := d.adj
    have hy₂R : y₂ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hd2 (Or.inl h)⟩
    have hy₂_notP : ¬(Depth0 y₂ ∨ Depth1 y₂) := fun hP ↦ hd2 (Or.inr ⟨hy₂R, hP⟩)
    have hy₁_notU : y₁ ∉ U := fun hU ↦
      hy₂_notP (Or.inl ⟨y₁, hFact1 y₁ hU y₂ hy₂R hy₁y₂, hy₁y₂⟩)
    obtain ⟨hy₁R, hy₁P⟩ := hd1.resolve_left hy₁_notU
    have hy₁_notD0 : ¬Depth0 y₁ := fun ⟨x, hxL, hxy₁⟩ ↦
      hy₂_notP (Or.inr ⟨x, hxL, y₁, hy₁R, hxy₁, hy₁y₂⟩)
    have hy₁D1 : Depth1 y₁ := hy₁P.resolve_left hy₁_notD0
    obtain ⟨x, hxL, y₀, hy₀R, hxy₀, hy₀y₁⟩ := hy₁D1
    have hy₀_ne_y₂ : y₀ ≠ y₂ := fun heq ↦ hy₂_notP (Or.inl ⟨x, hxL, heq ▸ hxy₀⟩)
    have hsub_R : ∀ z ∈ R, ¬Depth0 z → J.neighborFinset z ⊆ R := fun z hzR hnD0 w hw ↦ by
      have hzw := (mem_neighborFinset J z w).mp hw; by_contra hwR
      have hwU : w ∈ U := by
        by_contra hnU; exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnU⟩)
      exact hnD0 ⟨w, hFact1 w hwU z hzR hzw.symm, hzw.symm⟩
    obtain ⟨hdeg_y₁, -⟩ := hDeg2Step hxL (ps := [y₀, y₁]) (prev := y₀) (z := y₁)
      (by simp [hy₀y₁.ne]) (by simp) (by simp [hy₀R, hy₁R]) (by simp [hxy₀, hy₀y₁]) rfl
      (hsub_R y₁ hy₁R hy₁_notD0) hy₀y₁ (by
        intro u hu hadj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> [rfl; exact (J.loopless.irrefl _ hadj).elim])
    have hy₁_nb_eq : J.neighborFinset y₁ = {y₀, y₂} := (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (mem_neighborFinset J y₁ z).mpr hy₀y₁.symm
        · rw [Finset.mem_singleton.mp hz']; exact (mem_neighborFinset J y₁ y₂).mpr hy₁y₂)
      (by rw [card_neighborFinset_eq_degree, hdeg_y₁, Finset.card_pair hy₀_ne_y₂])).symm
    have hnot_y₀y₂ : ¬J.Adj y₀ y₂ := fun hadj ↦
      hy₁y₂.ne (hFact3 x hxL y₀ hy₀R hxy₀ y₁ hy₁R y₂ hy₂R hy₀y₁ hadj)
    obtain ⟨hdeg_y₂, y₃, hy₃R, hy₃_ne₁, hy₂y₃⟩ := hDeg2Step hxL (ps := [y₀, y₁, y₂])
      (prev := y₁) (z := y₂) (by simp [hy₀y₁.ne, hy₀_ne_y₂, hy₁y₂.ne]) (by simp)
      (by simp [hy₀R, hy₁R, hy₂R]) (by simp [hxy₀, hy₀y₁, hy₁y₂]) rfl
      (hsub_R y₂ hy₂R (fun hD ↦ hy₂_notP (Or.inl hD))) hy₁y₂ (by
        intro u hu hadj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;>
          [exact (hnot_y₀y₂ hadj.symm).elim; rfl; exact (J.loopless.irrefl _ hadj).elim])
    have hy₃_ne₀ : y₃ ≠ y₀ := fun h0 ↦ hnot_y₀y₂ (h0 ▸ hy₂y₃.symm)
    have hy₃_notD0 : ¬Depth0 y₃ := fun ⟨x', hx'L, hx'y₃⟩ ↦
      hy₂_notP (Or.inr ⟨x', hx'L, y₃, hy₃R, hx'y₃, hy₂y₃.symm⟩)
    have hnot_y₀y₃ : ¬J.Adj y₀ y₃ := fun hadj ↦
      hy₃_ne₁.symm (hFact3 x hxL y₀ hy₀R hxy₀ y₁ hy₁R y₃ hy₃R hy₀y₁ hadj)
    have hnot_y₁y₃ : ¬J.Adj y₁ y₃ := fun hadj ↦ by
      have hm := (mem_neighborFinset J y₁ y₃).mpr hadj
      rw [hy₁_nb_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim hy₃_ne₀ hy₂y₃.ne.symm
    obtain ⟨hdeg_y₃, y₄, -, hy₄_ne₂, hy₃y₄⟩ := hDeg2Step hxL (ps := [y₀, y₁, y₂, y₃])
      (prev := y₂) (z := y₃)
      (by simp [hy₀y₁.ne, hy₀_ne_y₂, hy₃_ne₀.symm, hy₁y₂.ne, hy₃_ne₁.symm, hy₂y₃.ne])
      (by simp) (by simp [hy₀R, hy₁R, hy₂R, hy₃R]) (by simp [hxy₀, hy₀y₁, hy₁y₂, hy₂y₃]) rfl
      (hsub_R y₃ hy₃R hy₃_notD0) hy₂y₃ (by
        intro u hu hadj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact (hnot_y₀y₃ hadj.symm).elim
        · exact (hnot_y₁y₃ hadj.symm).elim
        · rfl
        · exact (J.loopless.irrefl _ hadj).elim)
    have hy₄_ne₀ : y₄ ≠ y₀ := fun h0 ↦ hnot_y₀y₃ (h0 ▸ hy₃y₄.symm)
    have hy₄_ne₁ : y₄ ≠ y₁ := fun h1 ↦ hnot_y₁y₃ (h1 ▸ hy₃y₄.symm)
    have hnodup5 : ([y₀, y₁, y₂, y₃, y₄] : List W).Nodup := by
      simp [hy₀y₁.ne, hy₀_ne_y₂, hy₃_ne₀.symm, hy₄_ne₀.symm,
        hy₁y₂.ne, hy₃_ne₁.symm, hy₄_ne₁.symm, hy₂y₃.ne, hy₄_ne₂.symm, hy₃y₄.ne]
    have h3or := hNoThree y₀ y₁ y₂ y₃ y₄ hnodup5 hy₀y₁ hy₁y₂ hy₂y₃ hy₃y₄; omega
  have hInjCount : ∀ (Q : W → W → Prop) {dP : DecidablePred fun v ↦ ∃ x ∈ L, Q x v},
      (∀ x ∈ L, ∀ v₁ ∈ R, ∀ v₂ ∈ R, Q x v₁ → Q x v₂ → v₁ = v₂) →
      (@Finset.filter W _ dP R).card ≤ L.card := fun Q {dP} hQ ↦ by
    let f : W → W := fun v ↦ if hv : ∃ x ∈ L, Q x v then hv.choose else r
    refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    · obtain ⟨-, h0⟩ := (@Finset.mem_filter W _ dP R v).mp (Finset.mem_coe.mp hv)
      simp only [f, dite_eq_left h0, Finset.mem_coe]; exact h0.choose_spec.1
    · obtain ⟨hv₁R, h0₁⟩ := (@Finset.mem_filter W _ dP R v₁).mp (Finset.mem_coe.mp hv₁)
      obtain ⟨hv₂R, h0₂⟩ := (@Finset.mem_filter W _ dP R v₂).mp (Finset.mem_coe.mp hv₂)
      simp only [f, dite_eq_left h0₁, dite_eq_left h0₂] at heq
      exact hQ h0₁.choose h0₁.choose_spec.1 v₁ hv₁R v₂ hv₂R
        h0₁.choose_spec.2 (heq ▸ h0₂.choose_spec.2)
  have hR₀_le : (R.filter Depth0).card ≤ L.card := hInjCount J.Adj hFact2
  have hR₁_le : (R.filter Depth1).card ≤ L.card :=
    hInjCount (fun x v ↦ ∃ y ∈ R, J.Adj x y ∧ J.Adj y v)
      fun x hxL v₁ hv₁R v₂ hv₂R ⟨y₁, hy₁R, hxy₁, hy₁v₁⟩ ⟨y₂, hy₂R, hxy₂, hy₂v₂⟩ ↦
        hFact3 x hxL y₁ hy₁R hxy₁ v₁ hv₁R v₂ hv₂R hy₁v₁
          ((hFact2 x hxL y₁ hy₁R y₂ hy₂R hxy₁ hxy₂) ▸ hy₂v₂)
  have hR_sub : R ⊆ R.filter Depth0 ∪ R.filter Depth1 := fun v hv ↦ (hCover v hv).elim
    (fun h0 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h0⟩))
    (fun h1 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h1⟩))
  have := Finset.card_le_card hR_sub
  have := Finset.card_union_le (R.filter Depth0) (R.filter Depth1); omega

/-- **Leafy Spanning Tree Order Bound**: every finite connected simple graph `J` of minimum degree
at least `2` in which no `5`-vertex path `v₀ - v₁ - v₂ - v₃ - v₄` has all three internal vertices
`v₁, v₂, v₃` of degree `2` satisfies `Fintype.card W ≤ 8 * J.maxLeafNum`. -/
theorem card_verts_le_eight_mul_maxLeafNum_of_no_three_deg_two {W : Type*} [Fintype W]
    {J : SimpleGraph W} [DecidableRel J.Adj] (hConn : J.Connected)
    (hMin : ∀ v : W, 2 ≤ J.degree v)
    (hNoThree : ∀ v₀ v₁ v₂ v₃ v₄ : W, ([v₀, v₁, v₂, v₃, v₄] : List W).Nodup →
      J.Adj v₀ v₁ → J.Adj v₁ v₂ → J.Adj v₂ v₃ → J.Adj v₃ v₄ →
        3 ≤ J.degree v₁ ∨ 3 ≤ J.degree v₂ ∨ 3 ≤ J.degree v₃) :
    Fintype.card W ≤ 8 * J.maxLeafNum := by
  classical
  obtain ⟨U₀, T₀, hST₀, hU₀_le⟩ := exists_init_subtreeOn hConn hMin
  suffices ∀ (k : ℕ) (U : Finset W) (T : SimpleGraph W),
      IsSubtreeOn J U T → U.card ≤ 6 * (cLeaves T).card → Fintype.card W - U.card = k →
      Fintype.card W ≤ 8 * J.maxLeafNum from
    this (Fintype.card W - U₀.card) U₀ T₀ hST₀ hU₀_le rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U T hST hU_le hk
    by_cases hRule1 : ∃ u ∈ U, u ∉ cLeaves T ∧ ∃ y ∉ U, J.Adj u y
    · obtain ⟨u, huU, hu_nl, y, hyU, huy⟩ := hRule1
      set T' := T ⊔ edge u y
      have hST' := isSubtreeOn_sup_edge hST huU hyU huy
      have hl' : (cLeaves T').card = (cLeaves T).card + 1 :=
        cLeaves_sup_edge_of_notMem_cLeaves hST huU hu_nl hyU
      have hcard' := Finset.card_insert_of_notMem hyU
      have hle_univ : (insert y U).card ≤ Fintype.card W := Finset.card_le_univ _
      exact ih _ (by omega) (insert y U) T' hST' (by omega) rfl
    by_cases hRule2 : ∃ x ∈ cLeaves T, ∃ ps : List W, ps.Nodup ∧ ps.length ≤ 4 ∧
        (∀ z ∈ ps, z ∉ U) ∧ (x :: ps).IsChain J.Adj ∧
        ∃ w₁ w₂ : W, w₁ ∉ U ∧ w₂ ∉ U ∧ w₁ ∉ ps ∧ w₂ ∉ ps ∧ w₁ ≠ w₂ ∧
          J.Adj ((x :: ps).getLast (List.cons_ne_nil _ _)) w₁ ∧
          J.Adj ((x :: ps).getLast (List.cons_ne_nil _ _)) w₂
    · obtain ⟨x, hx, ps, hnodup, hlen, hps, hchain,
        w₁, w₂, hw₁U, hw₂U, hw₁ps, hw₂ps, hw₁₂, hadj₁, hadj₂⟩ := hRule2
      obtain ⟨U', T', hST', hU_lt, hU_add, hl_add⟩ :=
        ruleTwo_step hST hx hnodup hlen hps hchain hw₁U hw₂U hw₁ps hw₂ps hw₁₂ hadj₁ hadj₂
      have hle_univ : U'.card ≤ Fintype.card W := Finset.card_le_univ _
      exact ih _ (by omega) U' T' hST' (by omega) rfl
    push Not at hRule1 hRule2
    have hR := card_sdiff_le_two_mul_cLeaves_of_maximal hConn hMin hNoThree hST hRule1 hRule2
    have hpart : U.card + (Finset.univ \ U).card = Fintype.card W := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
    have hL_mln := le_maxLeafNum_of_isSubtreeOn hConn hST; omega

/-- **Order Bound on Reduced Subdivided Multigraphs**: for any finite connected simple subdivided
multigraph `chainGraph src dst len` in which every branch vertex has degree at least `3`, the
reduced chain graph `chainGraph src dst (chainRedLen src dst len)` has order at most `8` times its
maximum leaf number. -/
theorem card_chainGraph_chainRedLen_le_eight_mul_maxLeafNum
    {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len)
    (hConn : (chainGraph src dst len).Connected)
    (hBranch : ∀ b : B, 3 ≤ (chainGraph src dst len).degree (Sum.inl b)) :
    Fintype.card (B ⊕ Σ e : E, Fin (chainRedLen src dst len e - 1)) ≤
      8 * (chainGraph src dst (chainRedLen src dst len)).maxLeafNum := by
  set lenR := chainRedLen src dst len
  set H := chainGraph src dst lenR
  have hVR : IsSimpleSubdivision src dst lenR := isSimpleSubdivision_chainRedLen hValid
  have hConnR : H.Connected := (connected_chainGraph_chainRedLen_iff hValid).mpr hConn
  have hDegInl : ∀ b : B, 3 ≤ H.degree (Sum.inl b) := fun b ↦ by
    rw [degree_chainGraph_chainRedLen_inl hValid b]; exact hBranch b
  have hMinR : ∀ v, 2 ≤ H.degree v := by
    rintro (b | ⟨e, i⟩)
    · have := hDegInl b; omega
    · rw [degree_chainGraph_inr hVR e i]
  refine card_verts_le_eight_mul_maxLeafNum_of_no_three_deg_two hConnR hMinR ?_
  intro v₀ v₁ v₂ v₃ v₄ hnodup h01 h12 h23 h34
  by_contra hnot3; push Not at hnot3; obtain ⟨hd1, hd2, hd3⟩ := hnot3
  rcases v₁ with b₁ | ⟨e₁, i₁⟩; · have := hDegInl b₁; omega
  rcases v₂ with b₂ | ⟨e₂, i₂⟩; · have := hDegInl b₂; omega
  rcases v₃ with b₃ | ⟨e₃, i₃⟩; · have := hDegInl b₃; omega
  have h12' := (chainGraph_adj_inr_inr src dst lenR _ _).mp h12; dsimp only at h12'
  have h23' := (chainGraph_adj_inr_inr src dst lenR _ _).mp h23; dsimp only at h23'
  obtain ⟨rfl, h12_idx⟩ := h12'; obtain ⟨rfl, h23_idx⟩ := h23'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  obtain ⟨⟨-, hv02, -, hv04⟩, ⟨-, hv13, -⟩, ⟨-, hv24⟩, -, -⟩ := hnodup
  have hi13 : i₁.1 ≠ i₃.1 := fun h ↦ hv13 (inr_fin_eq h)
  have hlt1 := i₁.2; have hlt2 := i₂.2; have hlt3 := i₃.2
  have hge3 : 3 ≤ lenR e₁ - 1 := by omega
  have hloop : src e₁ = dst e₁ := by
    by_contra hne; have : lenR e₁ = min (len e₁) 3 := chainRedLen_of_ne len hne; omega
  have hlenR4 : lenR e₁ = 4 := by
    have : lenR e₁ = min (len e₁) 4 := chainRedLen_of_eq len hloop; omega
  have hcases : (i₁.1 = 0 ∧ i₂.1 = 1 ∧ i₃.1 = 2) ∨ (i₁.1 = 2 ∧ i₂.1 = 1 ∧ i₃.1 = 0) := by omega
  have hnbr : ∀ (x : B ⊕ Σ e : E, Fin (lenR e - 1)) (idx : Fin (lenR e₁ - 1)),
      (idx.1 = 0 ∨ idx.1 = 2) → H.Adj x (Sum.inr ⟨e₁, idx⟩) →
      x ≠ Sum.inr ⟨e₁, ⟨1, by omega⟩⟩ → x = Sum.inl (src e₁) := by
    rintro (u | ⟨e', j⟩) idx hidx hadj hne1
    · have h' := (chainGraph_adj_inl_inr src dst lenR u _).mp hadj; dsimp only at h'
      rcases h' with ⟨rfl, h0⟩ | ⟨rfl, h2⟩ <;> [rfl; exact congrArg Sum.inl hloop.symm]
    · have h' := (chainGraph_adj_inr_inr src dst lenR _ _).mp hadj; dsimp only at h'
      obtain ⟨rfl, hj⟩ := h'; have := j.2; exact (hne1 (inr_fin_eq (by dsimp only; omega))).elim
  have hv₂_eq : (Sum.inr ⟨e₁, i₂⟩ : B ⊕ Σ e : E, Fin (lenR e - 1)) =
      Sum.inr ⟨e₁, ⟨1, by omega⟩⟩ := inr_fin_eq (hcases.elim (·.2.1) (·.2.1))
  have hv42 : v₄ ≠ Sum.inr ⟨e₁, i₂⟩ := fun h ↦ hv24 h.symm
  rcases hcases with ⟨h10, -, h32⟩ | ⟨h12_0, -, h30⟩
  · exact hv04 ((hnbr v₀ i₁ (Or.inl h10) h01 (hv₂_eq ▸ hv02)).trans
      (hnbr v₄ i₃ (Or.inr h32) h34.symm (hv₂_eq ▸ hv42)).symm)
  · exact hv04 ((hnbr v₀ i₁ (Or.inr h12_0) h01 (hv₂_eq ▸ hv02)).trans
      (hnbr v₄ i₃ (Or.inl h30) h34.symm (hv₂_eq ▸ hv42)).symm)

/-- Combined chain-graph bound: the vertex count of `chainGraph src dst (chainRedLen src dst len)`
is at most `8 * (chainGraph src dst len).maxLeafNum`. -/
theorem card_chainGraph_chainRedLen_le_eight_mul_chainGraph_maxLeafNum
    {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len)
    (hConn : (chainGraph src dst len).Connected)
    (hBranch : ∀ b : B, 3 ≤ (chainGraph src dst len).degree (Sum.inl b)) :
    Fintype.card (B ⊕ Σ e : E, Fin (chainRedLen src dst len e - 1)) ≤
      8 * (chainGraph src dst len).maxLeafNum :=
  (card_chainGraph_chainRedLen_le_eight_mul_maxLeafNum hValid hConn hBranch).trans
    (Nat.mul_le_mul_left 8 (maxLeafNum_chainGraph_chainRedLen_le hValid))

end LeafySpanningTree

end SimpleGraph

end
