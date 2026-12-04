module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.ENat.Lattice

/-!
# Homeomorphically Irreducible Spanning Trees, `[2, k]`-Spanning Trees, and Ore Degree Sums

This module provides reusable, paper-independent infrastructure for spanning trees without degree-2
vertices (homeomorphically irreducible spanning trees, HISTs) and spanning trees avoiding small
stem degrees `[2, k]`, together with the Ore non-adjacent degree-sum invariant `σ₂`, forest
component-edge counting, and tree edge-swap and branch-rerooting surgery.

## Main declarations

- `SimpleGraph.IsDegreeAvoidTree`, `SimpleGraph.HasDegreeAvoidSpanningTree`,
  `SimpleGraph.IsHIST`, `SimpleGraph.HasHIST`, `SimpleGraph.IsTwoKST`, `SimpleGraph.HasTwoKST`
  and their isomorphism, monotonicity, and concrete witness APIs.
- `SimpleGraph.nonAdjMinDegreeSum` and its `⊤`-characterization, `≤`-characterization, minimum
  degree lower bound, and isomorphism invariance.
- `SimpleGraph.Connected.exists_spanningTree_ge_of_isAcyclic`,
  `SimpleGraph.IsAcyclic.card_edgeFinset_add_card_connectedComponent`,
  `SimpleGraph.swapEdge`, `SimpleGraph.IsTree.isTree_swapEdge`,
  `SimpleGraph.rerootBranch`, `SimpleGraph.IsTree.isTree_rerootBranch`, and their
  neighbor-set and degree formulas.
-/

public section

namespace SimpleGraph

/-! ### Degree-Avoiding Spanning Trees, HISTs, and `[2, k]`-STs -/

section DegreeAvoidTrees

variable {V W : Type*}

/-- A graph `T` is a *degree-avoiding tree* for `S : Set ℕ` if `T` is a tree and no vertex has
neighbor-set cardinality in `S`. -/
def IsDegreeAvoidTree (S : Set ℕ) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard ∉ S

/-- A graph `G` has a spanning tree avoiding degrees in `S`. -/
def HasDegreeAvoidSpanningTree (G : SimpleGraph V) (S : Set ℕ) : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsDegreeAvoidTree S

/-- A graph `T` is a *homeomorphically irreducible tree* (HIST) if `T` is a tree with no vertex
of degree `2`. -/
def IsHIST' (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard ≠ 2

/-- A graph `G` contains a homeomorphically irreducible spanning tree (HIST). -/
def HasHIST (G : SimpleGraph V) : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsHIST'

/-- A graph `T` is a *`[2, k]`-tree* if `T` is a tree with no vertex of degree in `{2, ..., k}`. -/
def IsTwoKST (k : ℕ) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ v : V, ¬(2 ≤ (T.neighborSet v).ncard ∧ (T.neighborSet v).ncard ≤ k)

/-- A graph `G` contains a `[2, k]`-spanning tree (`[2, k]`-ST). -/
def HasTwoKST (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTwoKST k

theorem isDegreeAvoidTree_def (S : Set ℕ) (T : SimpleGraph V) :
    T.IsDegreeAvoidTree S ↔ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard ∉ S := by rfl

theorem hasDegreeAvoidSpanningTree_def (G : SimpleGraph V) (S : Set ℕ) :
    G.HasDegreeAvoidSpanningTree S ↔ ∃ T : SimpleGraph V, T ≤ G ∧ T.IsDegreeAvoidTree S := by
  rfl

theorem isHIST_def' (T : SimpleGraph V) :
    T.IsHIST' ↔ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard ≠ 2 := by rfl

theorem hasHIST_def (G : SimpleGraph V) :
    G.HasHIST ↔ ∃ T : SimpleGraph V, T ≤ G ∧ T.IsHIST' := by rfl

theorem isTwoKST_def (k : ℕ) (T : SimpleGraph V) :
    T.IsTwoKST k ↔ T.IsTree ∧ ∀ v : V,
      ¬(2 ≤ (T.neighborSet v).ncard ∧ (T.neighborSet v).ncard ≤ k) := by rfl

theorem hasTwoKST_def (G : SimpleGraph V) (k : ℕ) :
    G.HasTwoKST k ↔ ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTwoKST k := by rfl

lemma IsDegreeAvoidTree.isTree {S : Set ℕ} {T : SimpleGraph V} (hT : T.IsDegreeAvoidTree S) :
    T.IsTree := hT.1

lemma IsHIST'.isTree {T : SimpleGraph V} (hT : T.IsHIST') : T.IsTree := hT.1

lemma IsTwoKST.isTree {k : ℕ} {T : SimpleGraph V} (hT : T.IsTwoKST k) : T.IsTree := hT.1

@[simp]
theorem isDegreeAvoidTree_singleton_two_iff (T : SimpleGraph V) :
    T.IsDegreeAvoidTree {2} ↔ T.IsHIST' := by
  simp [isDegreeAvoidTree_def, isHIST_def']

@[simp]
theorem hasDegreeAvoidSpanningTree_singleton_two_iff (G : SimpleGraph V) :
    G.HasDegreeAvoidSpanningTree {2} ↔ G.HasHIST := by
  simp [hasDegreeAvoidSpanningTree_def, hasHIST_def]

@[simp]
theorem isDegreeAvoidTree_Icc_two_iff (k : ℕ) (T : SimpleGraph V) :
    T.IsDegreeAvoidTree (Set.Icc 2 k) ↔ T.IsTwoKST k := by
  simp [isDegreeAvoidTree_def, isTwoKST_def]

@[simp]
theorem hasDegreeAvoidSpanningTree_Icc_two_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasDegreeAvoidSpanningTree (Set.Icc 2 k) ↔ G.HasTwoKST k := by
  simp [hasDegreeAvoidSpanningTree_def, hasTwoKST_def]

theorem isHIST_iff_degree_ne_two [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    T.IsHIST' ↔ T.IsTree ∧ ∀ v : V, T.degree v ≠ 2 := by
  simp [isHIST_def', T.ncard_neighborSet]

theorem isTwoKST_iff_degree_not_mem_Icc [Fintype V] (k : ℕ) (T : SimpleGraph V)
    [DecidableRel T.Adj] :
    T.IsTwoKST k ↔ T.IsTree ∧ ∀ v : V, ¬(2 ≤ T.degree v ∧ T.degree v ≤ k) := by
  simp [isTwoKST_def, T.ncard_neighborSet]

@[simp]
theorem isTwoKST_two_iff_isHIST (T : SimpleGraph V) : T.IsTwoKST 2 ↔ T.IsHIST' := by
  simp only [isTwoKST_def, isHIST_def']
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  omega

@[simp]
theorem hasTwoKST_two_iff_hasHIST (G : SimpleGraph V) : G.HasTwoKST 2 ↔ G.HasHIST := by
  simp [hasTwoKST_def, hasHIST_def]

lemma IsTwoKST.mono {k₁ k₂ : ℕ} {T : SimpleGraph V} (hk : k₁ ≤ k₂) (hT : T.IsTwoKST k₂) :
    T.IsTwoKST k₁ :=
  ⟨hT.1, fun v ⟨h2, h1⟩ ↦ hT.2 v ⟨h2, h1.trans hk⟩⟩

lemma HasTwoKST.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hG : G.HasTwoKST k₂) :
    G.HasTwoKST k₁ :=
  let ⟨T, hTG, hT⟩ := hG
  ⟨T, hTG, hT.mono hk⟩

lemma IsTwoKST.isHIST_of_two_le {k : ℕ} {T : SimpleGraph V} (hk : 2 ≤ k) (hT : T.IsTwoKST k) :
    T.IsHIST' :=
  (isTwoKST_two_iff_isHIST T).mp (hT.mono hk)

lemma HasTwoKST.hasHIST_of_two_le {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hG : G.HasTwoKST k) :
    G.HasHIST :=
  (hasTwoKST_two_iff_hasHIST G).mp (hG.mono hk)

lemma HasHIST.of_le {G H : SimpleGraph V} (hGH : G ≤ H) (hG : G.HasHIST) : H.HasHIST :=
  let ⟨T, hTG, hT⟩ := hG
  ⟨T, hTG.trans hGH, hT⟩

lemma HasTwoKST.of_le {G H : SimpleGraph V} {k : ℕ} (hGH : G ≤ H) (hG : G.HasTwoKST k) :
    H.HasTwoKST k :=
  let ⟨T, hTG, hT⟩ := hG
  ⟨T, hTG.trans hGH, hT⟩

private lemma iso_ncard_neighborSet_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  have heq : H.neighborSet (e v) = e '' G.neighborSet v := by
    ext w
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      change G.Adj v (e.symm w)
      rw [← e.map_rel_iff, e.apply_symm_apply]
      exact hw
    · rintro ⟨x, hx, rfl⟩
      exact (e.map_rel_iff).mpr hx
  rw [heq]
  exact Set.ncard_image_of_injective _ e.injective

theorem Iso.isDegreeAvoidTree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set ℕ) : G.IsDegreeAvoidTree S ↔ H.IsDegreeAvoidTree S := by
  simp only [isDegreeAvoidTree_def, e.isTree_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have := h (e.symm w)
    rwa [← iso_ncard_neighborSet_eq e (e.symm w), e.apply_symm_apply] at this
  · have := h (e v)
    rwa [iso_ncard_neighborSet_eq e] at this

theorem Iso.hasDegreeAvoidSpanningTree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set ℕ) : G.HasDegreeAvoidSpanningTree S ↔ H.HasDegreeAvoidSpanningTree S := by
  constructor
  · rintro ⟨T, hTG, hT⟩
    refine ⟨T.map e.toEquiv, ?_, (Iso.map e.toEquiv T |>.isDegreeAvoidTree_iff S).mp hT⟩
    rintro x y ⟨_, a, b, hab, rfl, rfl⟩
    exact (e.map_rel_iff).mpr (hTG hab)
  · rintro ⟨T, hTH, hT⟩
    refine ⟨T.map e.symm.toEquiv, ?_,
      (Iso.map e.symm.toEquiv T |>.isDegreeAvoidTree_iff S).mp hT⟩
    rintro x y ⟨_, a, b, hab, rfl, rfl⟩
    exact (e.symm.map_rel_iff).mpr (hTH hab)

theorem Iso.isHIST_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHIST' ↔ H.IsHIST' := by
  simpa using e.isDegreeAvoidTree_iff {2}

theorem Iso.hasHIST_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasHIST ↔ H.HasHIST := by
  simpa using e.hasDegreeAvoidSpanningTree_iff {2}

theorem Iso.isTwoKST_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.IsTwoKST k ↔ H.IsTwoKST k := by
  simpa using e.isDegreeAvoidTree_iff (Set.Icc 2 k)

theorem Iso.hasTwoKST_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.HasTwoKST k ↔ H.HasTwoKST k := by
  simpa using e.hasDegreeAvoidSpanningTree_iff (Set.Icc 2 k)

/-- A finite complete graph on `n ≥ 4` vertices contains a HIST (any spanning star). -/
theorem hasHIST_completeGraph [Fintype V] (hcard : 4 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).HasHIST := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let r : V := Classical.arbitrary V
  refine ⟨starGraph r, le_top, isTree_starGraph r, fun v ↦ ?_⟩
  rw [ncard_neighborSet]
  by_cases hv : v = r
  · have hdeg : (starGraph r).degree r = Fintype.card V - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : (starGraph r).neighborFinset r = Finset.univ.erase r := by
        ext w
        simp [starGraph_adj, ne_comm]
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    rw [hv, hdeg]
    omega
  · have hdeg : (starGraph r).degree v = 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : (starGraph r).neighborFinset v = {r} := by
        ext w
        simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩
          · exact (hv rfl).elim
          · rfl
        · rintro rfl
          exact ⟨hv, Or.inr rfl⟩
      rw [hsub, Finset.card_singleton]
    omega

/-- The triangle graph `K₃` has no HIST: every spanning tree on 3 vertices has a vertex of
degree `2`. -/
theorem not_hasHIST_completeGraph_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).HasHIST := by
  classical
  rintro ⟨T, _, hT, hdeg⟩
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hcard : T.edgeFinset.card + 1 = 3 := hT.card_edgeFinset
  have hpos : ∀ v : Fin 3, 0 < T.degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    rcases p with _ | ⟨hadj, _⟩
    · exact (hw rfl).elim
    · exact hadj.degree_pos_left
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have hn0 : T.degree 0 ≠ 2 := by simpa [T.ncard_neighborSet] using hdeg 0
  have hn1 : T.degree 1 ≠ 2 := by simpa [T.ncard_neighborSet] using hdeg 1
  have hn2 : T.degree 2 ≠ 2 := by simpa [T.ncard_neighborSet] using hdeg 2
  have hsum3 : T.degree 0 + T.degree 1 + T.degree 2 = 4 := by
    have hsplit : ∑ v : Fin 3, T.degree v = T.degree 0 + T.degree 1 + T.degree 2 := by
      rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
      simp [Finset.sum_insert, add_assoc]
    omega
  omega

/-- The 3-vertex path graph `P₃` has no HIST. -/
theorem not_hasHIST_pathGraph_three : ¬ (pathGraph 3).HasHIST := fun h ↦
  not_hasHIST_completeGraph_fin_three (h.of_le le_top)

end DegreeAvoidTrees

/-! ### Ore Non-Adjacent Degree-Sum Invariant `σ₂` -/

section NonAdjMinDegreeSum

variable {V W : Type*}

/-- The Ore non-adjacent degree-sum invariant `σ₂(G)`: the infimum in `ℕ∞` of
`G.degree u + G.degree v` over all pairs of distinct non-adjacent vertices `u ≠ v`, equal to `⊤`
when `G` is complete. -/
noncomputable def nonAdjMinDegreeSum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ℕ∞ :=
  sInf {d : ℕ∞ | ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ d = ((G.degree u + G.degree v : ℕ) : ℕ∞)}

theorem nonAdjMinDegreeSum_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.nonAdjMinDegreeSum =
      sInf {d : ℕ∞ | ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        d = ((G.degree u + G.degree v : ℕ) : ℕ∞)} := by rfl

theorem le_nonAdjMinDegreeSum_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {m : ℕ∞} :
    m ≤ G.nonAdjMinDegreeSum ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → m ≤ ((G.degree u + G.degree v : ℕ) : ℕ∞) := by
  rw [nonAdjMinDegreeSum_def, le_sInf_iff]
  constructor
  · intro h u v huv hn
    exact h _ ⟨u, v, huv, hn, rfl⟩
  · rintro h d ⟨u, v, huv, hn, rfl⟩
    exact h u v huv hn

theorem natCast_le_nonAdjMinDegreeSum_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} :
    (m : ℕ∞) ≤ G.nonAdjMinDegreeSum ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → m ≤ G.degree u + G.degree v := by
  rw [le_nonAdjMinDegreeSum_iff]
  simp only [Nat.cast_le]

theorem nonAdjMinDegreeSum_le_add {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    G.nonAdjMinDegreeSum ≤ ((G.degree u + G.degree v : ℕ) : ℕ∞) :=
  sInf_le ⟨u, v, huv, hn, rfl⟩

@[simp]
theorem nonAdjMinDegreeSum_eq_top_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.nonAdjMinDegreeSum = ⊤ ↔ G = ⊤ := by
  rw [eq_top_iff, le_nonAdjMinDegreeSum_iff]
  constructor
  · intro h
    ext u v
    refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
    by_contra hn
    have hle := h u v huv hn
    simp at hle
  · rintro rfl u v huv hn
    exact (hn huv).elim

@[simp]
theorem nonAdjMinDegreeSum_top [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).nonAdjMinDegreeSum = ⊤ :=
  nonAdjMinDegreeSum_eq_top_iff.mpr rfl

theorem two_mul_minDegree_le_nonAdjMinDegreeSum (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    ((2 * G.minDegree : ℕ) : ℕ∞) ≤ G.nonAdjMinDegreeSum := by
  rw [natCast_le_nonAdjMinDegreeSum_iff]
  intro u v _ _
  have hu : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
  have hv : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
  omega

theorem Iso.nonAdjMinDegreeSum_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.nonAdjMinDegreeSum = H.nonAdjMinDegreeSum := by
  rw [nonAdjMinDegreeSum_def, nonAdjMinDegreeSum_def]
  congr 1
  ext d
  constructor
  · rintro ⟨u, v, huv, hn, rfl⟩
    refine ⟨e u, e v, fun h ↦ huv (e.injective h), ?_, ?_⟩
    · simpa [e.map_rel_iff] using hn
    · simp [e.degree_eq]
  · rintro ⟨u, v, huv, hn, rfl⟩
    refine ⟨e.symm u, e.symm v, fun h ↦ huv (e.symm.injective h), ?_, ?_⟩
    · simpa [e.symm.map_rel_iff] using hn
    · simp [e.symm.degree_eq]

theorem nonAdjMinDegreeSum_cycleGraph_five :
    (cycleGraph 5).nonAdjMinDegreeSum = 4 := by
  apply le_antisymm
  · have hne : (0 : Fin 5) ≠ 2 := by decide
    have hn : ¬ (cycleGraph 5).Adj 0 2 := by decide
    have hle := nonAdjMinDegreeSum_le_add hne hn
    have h0 : (cycleGraph 5).degree 0 = 2 := by decide
    have h2 : (cycleGraph 5).degree 2 = 2 := by decide
    simpa [h0, h2] using hle
  · rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) by rfl, natCast_le_nonAdjMinDegreeSum_iff]
    decide

end NonAdjMinDegreeSum

/-! ### Forest Component-Edge Identity and Tree Surgery -/

section TreeSurgery

variable {V : Type*}

/-- Any acyclic subgraph `F ≤ G` of a connected graph `G` extends to a spanning tree of `G`. -/
theorem Connected.exists_spanningTree_ge_of_isAcyclic {G F : SimpleGraph V} (hG : G.Connected)
    (hFG : F ≤ G) (hF : F.IsAcyclic) :
    ∃ T : SimpleGraph V, F ≤ T ∧ T ≤ G ∧ T.IsTree := by
  obtain ⟨T, hFT, hTmax⟩ := exists_maximal_isAcyclic_of_le_isAcyclic hFG hF
  have hreach : T.Reachable = G.Reachable := reachable_eq_of_maximal_isAcyclic T hTmax
  have hTconn : T.Connected :=
    { preconnected := fun u v ↦ hreach ▸ hG.preconnected u v, nonempty := hG.nonempty }
  exact ⟨T, hFT, hTmax.prop.1, ⟨hTconn, hTmax.prop.2⟩⟩

/-- In a finite forest `F`, `|E(F)| + ω(F) = |V|`. -/
theorem IsAcyclic.card_edgeFinset_add_card_connectedComponent' [Fintype V] {F : SimpleGraph V}
    [Fintype F.edgeSet] (hF : F.IsAcyclic) :
    F.edgeFinset.card + Nat.card F.ConnectedComponent = Fintype.card V := by
  classical
  have : Fintype F.ConnectedComponent := inferInstance
  rw [Nat.card_eq_fintype_card]
  have hverts : Fintype.card V = ∑ c : F.ConnectedComponent, Fintype.card c := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv F.connectedComponentMk).symm
  have hedges : F.edgeFinset.card =
      ∑ c : F.ConnectedComponent, c.toSimpleGraph.edgeFinset.card := by
    rw [edgeFinset_card]
    have hsum : ∑ c : F.ConnectedComponent, c.toSimpleGraph.edgeFinset.card =
        Fintype.card (Σ c : F.ConnectedComponent, c.toSimpleGraph.edgeSet) := by
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [edgeFinset_card]
    rw [hsum]
    refine Eq.symm (Fintype.card_of_bijective
      (f := fun p : Σ c : F.ConnectedComponent, c.toSimpleGraph.edgeSet ↦
        (⟨Sym2.map Subtype.val p.2.1, by
          obtain ⟨c, e, he⟩ := p
          induction e using Sym2.ind with | _ x y =>
          have hxy : c.toSimpleGraph.Adj x y := by simpa [mem_edgeSet] using he
          exact (c.toSimpleGraph_adj x.2 y.2).mp hxy⟩ : F.edgeSet)) ?_)
    constructor
    · rintro ⟨c₁, e₁, he₁⟩ ⟨c₂, e₂, he₂⟩ h
      have h' : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ := congrArg Subtype.val h
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h'
      have hc : c₁ = c₂ := by
        rcases h' with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact ConnectedComponent.eq_of_common_vertex x₁.2 (hx ▸ x₂.2)
        · exact ConnectedComponent.eq_of_common_vertex x₁.2 (hx ▸ y₂.2)
      subst hc
      congr 1
      ext1
      exact Sym2.eq_iff.mpr (h'.elim (fun ⟨hx, hy⟩ ↦ Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩)
        fun ⟨hx, hy⟩ ↦ Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      have hadj : F.Adj u v := by simpa [mem_edgeSet] using he
      let c : F.ConnectedComponent := F.connectedComponentMk u
      have hu : u ∈ c := rfl
      have hv : v ∈ c :=
        (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hadj.reachable).symm
      refine ⟨⟨c, ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩⟩, ?_⟩
      · change c.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩
        exact (c.toSimpleGraph_adj hu hv).mpr hadj
      · ext1
        simp
  rw [hverts, hedges]
  have hsum_add :
      (∑ c : F.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) +
        Fintype.card F.ConnectedComponent =
      ∑ c : F.ConnectedComponent, (c.toSimpleGraph.edgeFinset.card + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [hsum_add]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact (hF.isTree_connectedComponent c).card_edgeFinset

/-- Single-edge swap of a graph `T`: deleting edge `s(a, b)` and adding edge `s(u, v)`. -/
def swapEdge (T : SimpleGraph V) (u v a b : V) : SimpleGraph V :=
  T.deleteEdges {s(a, b)} ⊔ edge u v

theorem swapEdge_def (T : SimpleGraph V) (u v a b : V) :
    T.swapEdge u v a b = T.deleteEdges {s(a, b)} ⊔ edge u v := by rfl

@[simp]
theorem swapEdge_adj (T : SimpleGraph V) (u v a b x y : V) :
    (T.swapEdge u v a b).Adj x y ↔
      (T.Adj x y ∧ s(x, y) ≠ s(a, b)) ∨ (u ≠ v ∧ s(x, y) = s(u, v)) := by
  rw [swapEdge_def, sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]
  constructor
  · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hne, rfl⟩
    · exact Or.inr ⟨hne.symm, Sym2.eq_swap⟩
  · rintro (h | ⟨hne, hxy⟩)
    · exact Or.inl h
    · rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩

lemma swapEdge_le {G T : SimpleGraph V} (hTG : T ≤ G) {u v a b : V} (huv : G.Adj u v) :
    T.swapEdge u v a b ≤ G := by
  rw [swapEdge_def]
  refine sup_le ((deleteEdges_le _).trans hTG) ?_
  rw [edge, fromEdgeSet_le]
  rintro e ⟨rfl, _⟩
  exact huv

private lemma reachable_deleteEdges_singleton_or_aux {G : SimpleGraph V} {x y : V} (a b : V)
    (hy : y = a) (p : G.Walk x y) :
    (G.deleteEdges {s(a, b)}).Reachable x a ∨ (G.deleteEdges {s(a, b)}).Reachable x b := by
  induction p with
  | nil => exact hy ▸ Or.inl Reachable.rfl
  | @cons u v w hadj _ ih =>
    by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1 ▸ Or.inl Reachable.rfl
      · exact h1 ▸ Or.inr Reachable.rfl
    · have hadj' : (G.deleteEdges {s(a, b)}).Adj u v :=
        deleteEdges_adj.mpr ⟨hadj, by simpa using he⟩
      rcases ih hy with ih | ih
      · exact Or.inl (hadj'.reachable.trans ih)
      · exact Or.inr (hadj'.reachable.trans ih)

private lemma reachable_deleteEdges_singleton_or {G : SimpleGraph V} (hG : G.Connected)
    (a b x : V) :
    (G.deleteEdges {s(a, b)}).Reachable x a ∨ (G.deleteEdges {s(a, b)}).Reachable x b := by
  obtain ⟨p⟩ := hG x a
  exact reachable_deleteEdges_singleton_or_aux a b rfl p

private lemma isPath_split_at_edge {G : SimpleGraph V} {x y a b : V} {p : G.Walk x y}
    (hp : p.IsPath) (he : s(a, b) ∈ p.edges) :
    ((G.deleteEdges {s(a, b)}).Reachable x a ∧ (G.deleteEdges {s(a, b)}).Reachable b y) ∨
    ((G.deleteEdges {s(a, b)}).Reachable x b ∧ (G.deleteEdges {s(a, b)}).Reachable a y) := by
  induction p with
  | nil => simp at he
  | @cons u v w hadj rest ih =>
    have hnodup : (Walk.cons hadj rest).edges.Nodup := hp.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he_eq | he_rest
    · have hrest_reach : (G.deleteEdges {s(a, b)}).Reachable v w := by
        refine ⟨rest.transfer (G.deleteEdges {s(a, b)}) ?_⟩
        intro e he_mem
        have hne : e ≠ s(a, b) := fun h ↦ hnodup.1 (he_eq.symm ▸ h.symm ▸ he_mem)
        have hed : e ∈ G.edgeSet := rest.edges_subset_edgeSet he_mem
        simpa [edgeSet_deleteEdges] using ⟨hed, hne⟩
      rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1], by rw [h2] at hrest_reach ⊢; exact hrest_reach⟩
      · exact Or.inr ⟨by rw [h2], by rw [h1] at hrest_reach ⊢; exact hrest_reach⟩
    · have hne : s(u, v) ≠ s(a, b) := fun h ↦ hnodup.1 (h ▸ he_rest)
      have hadj' : (G.deleteEdges {s(a, b)}).Adj u v :=
        deleteEdges_adj.mpr ⟨hadj, by simpa using hne⟩
      rcases ih hp.of_cons he_rest with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hadj'.reachable.trans h1, h2⟩
      · exact Or.inr ⟨hadj'.reachable.trans h1, h2⟩

theorem IsTree.snd_uniquePath_mem_edges_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : u ≠ v) : s(v, (hT.uniquePath v u).snd) ∈ (hT.uniquePath u v).edges := by
  cases hp : hT.uniquePath v u with
  | nil => exact (huv.symm rfl).elim
  | @cons _ w _ hadj q =>
    have hrev : (hT.uniquePath v u).reverse = hT.uniquePath u v := hT.uniquePath_reverse v u
    rw [← hrev, Walk.edges_reverse, List.mem_reverse, hp, Walk.edges_cons]
    simp [Walk.snd]

theorem IsTree.isTree_swapEdge {T : SimpleGraph V} (hT : T.IsTree) {u v a b : V}
    (huv_ne : u ≠ v) (hab : s(a, b) ∈ (hT.uniquePath u v).edges) :
    (T.swapEdge u v a b).IsTree := by
  classical
  let F := T.deleteEdges {s(a, b)}
  have hF_acyc : F.IsAcyclic := hT.isAcyclic.anti (deleteEdges_le _)
  have hnreach : ¬ F.Reachable u v := by
    rintro ⟨q⟩
    let p := q.toPath.1.mapLe (deleteEdges_le _)
    have hp : p.IsPath := q.toPath.2.mapLe (deleteEdges_le _)
    have heq : p = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hp
    have hmem : s(a, b) ∈ p.edges := heq ▸ hab
    rw [Walk.edges_map] at hmem
    simp only [Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hmem
    have hed : s(a, b) ∈ F.edgeSet := q.toPath.1.edges_subset_edgeSet hmem
    rw [edgeSet_deleteEdges] at hed
    exact hed.2 rfl
  have hT'_acyc : (T.swapEdge u v a b).IsAcyclic := by
    rw [swapEdge_def]
    exact hF_acyc.sup_edge_of_not_reachable hnreach
  have hsplit := isPath_split_at_edge (hT.uniquePath_isPath u v) hab
  have hadj_uv : (T.swapEdge u v a b).Adj u v :=
    (swapEdge_adj T u v a b u v).mpr (Or.inr ⟨huv_ne, rfl⟩)
  have hreach_ab : (T.swapEdge u v a b).Reachable a u ∧ (T.swapEdge u v a b).Reachable b u := by
    have hle : F ≤ T.swapEdge u v a b := le_sup_left
    rcases hsplit with ⟨hua, hbv⟩ | ⟨hub, hav⟩
    · exact ⟨(hua.mono hle).symm, (hbv.mono hle).trans hadj_uv.reachable.symm⟩
    · exact ⟨(hav.mono hle).trans hadj_uv.reachable.symm, (hub.mono hle).symm⟩
  have hconn : (T.swapEdge u v a b).Connected := by
    refine { preconnected := fun x y ↦ ?_, nonempty := hT.connected.nonempty }
    have hx : (T.swapEdge u v a b).Reachable x u := by
      rcases reachable_deleteEdges_singleton_or hT.connected a b x with hxa | hxb
      · exact (hxa.mono le_sup_left).trans hreach_ab.1
      · exact (hxb.mono le_sup_left).trans hreach_ab.2
    have hy : (T.swapEdge u v a b).Reachable y u := by
      rcases reachable_deleteEdges_singleton_or hT.connected a b y with hya | hyb
      · exact (hya.mono le_sup_left).trans hreach_ab.1
      · exact (hyb.mono le_sup_left).trans hreach_ab.2
    exact hx.trans hy.symm
  exact ⟨hconn, hT'_acyc⟩

theorem IsTree.neighborSet_swapEdge_left {T : SimpleGraph V} (hT : T.IsTree) {u v w : V}
    (huv_ne : u ≠ v) (hnuv : ¬ T.Adj u v) (hw : w = (hT.uniquePath v u).snd) :
    (T.swapEdge u v v w).neighborSet u = insert v (T.neighborSet u) := by
  have hadj_vw : T.Adj v w := hw ▸ (hT.uniquePath v u).adj_snd (Walk.not_nil_of_ne huv_ne.symm)
  have huw : u ≠ w := fun h ↦ hnuv (h ▸ hadj_vw.symm)
  ext x
  simp only [mem_neighborSet, swapEdge_adj, Set.mem_insert_iff]
  constructor
  · rintro (⟨hux, _⟩ | ⟨_, hmk⟩)
    · exact Or.inr hux
    · rcases Sym2.eq_iff.mp hmk with ⟨_, hxv⟩ | ⟨huv', _⟩
      · exact Or.inl hxv
      · exact (huv_ne huv').elim
  · rintro (rfl | hux)
    · exact Or.inr ⟨huv_ne, rfl⟩
    · refine Or.inl ⟨hux, fun hmk ↦ ?_⟩
      rcases Sym2.eq_iff.mp hmk with ⟨huv', _⟩ | ⟨huw', _⟩
      · exact huv_ne huv'
      · exact huw huw'

theorem IsTree.neighborSet_swapEdge_right {T : SimpleGraph V} (hT : T.IsTree) {u v w : V}
    (huv_ne : u ≠ v) (hnuv : ¬ T.Adj u v) (hw : w = (hT.uniquePath v u).snd) :
    (T.swapEdge u v v w).neighborSet w = T.neighborSet w \ {v} := by
  have hadj_vw : T.Adj v w := hw ▸ (hT.uniquePath v u).adj_snd (Walk.not_nil_of_ne huv_ne.symm)
  have huw : u ≠ w := fun h ↦ hnuv (h ▸ hadj_vw.symm)
  have hvw : v ≠ w := hadj_vw.ne
  ext x
  simp only [mem_neighborSet, swapEdge_adj, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hwx, hne⟩ | ⟨_, hmk⟩)
    · refine ⟨hwx, fun hxv ↦ hne ?_⟩
      rw [hxv, Sym2.eq_swap]
    · rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (huw h1.symm).elim
      · exact (hvw h1.symm).elim
  · rintro ⟨hwx, hxv⟩
    refine Or.inl ⟨hwx, fun hmk ↦ ?_⟩
    rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hvw h1.symm
    · exact hxv h2

theorem neighborSet_swapEdge_pivot {T : SimpleGraph V} {u v w : V} (huv_ne : u ≠ v) :
    (T.swapEdge u v v w).neighborSet v = insert u (T.neighborSet v \ {w}) := by
  ext x
  simp only [mem_neighborSet, swapEdge_adj, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨hvx, hne⟩ | ⟨_, hmk⟩)
    · exact Or.inr ⟨hvx, fun hxw ↦ hne (hxw ▸ rfl)⟩
    · rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (huv_ne h1.symm).elim
      · exact Or.inl h2
  · rintro (rfl | ⟨hvx, hxw⟩)
    · exact Or.inr ⟨huv_ne, Sym2.eq_swap⟩
    · refine Or.inl ⟨hvx, fun hmk ↦ ?_⟩
      rcases Sym2.eq_iff.mp hmk with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hxw h2
      · exact hvx.ne h2.symm

theorem neighborSet_swapEdge_of_ne {T : SimpleGraph V} {u v w y : V}
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w) :
    (T.swapEdge u v v w).neighborSet y = T.neighborSet y := by
  ext x
  simp only [mem_neighborSet, swapEdge_adj]
  constructor
  · rintro (⟨hyx, _⟩ | ⟨_, hmk⟩)
    · exact hyx
    · rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hyu h1).elim
      · exact (hyv h1).elim
  · intro hyx
    refine Or.inl ⟨hyx, fun hmk ↦ ?_⟩
    rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyv h1
    · exact hyw h1

theorem IsTree.degree_swapEdge_left [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [DecidableRel T.Adj] {u v w : V} (huv_ne : u ≠ v) (hnuv : ¬ T.Adj u v)
    (hw : w = (hT.uniquePath v u).snd) [DecidableRel (T.swapEdge u v v w).Adj] :
    (T.swapEdge u v v w).degree u = T.degree u + 1 := by
  rw [← ncard_neighborSet, hT.neighborSet_swapEdge_left huv_ne hnuv hw,
    Set.ncard_insert_of_notMem (by simpa [mem_neighborSet] using hnuv), ncard_neighborSet]

theorem IsTree.degree_swapEdge_right [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [DecidableRel T.Adj] {u v w : V} (huv_ne : u ≠ v) (hnuv : ¬ T.Adj u v)
    (hw : w = (hT.uniquePath v u).snd) [DecidableRel (T.swapEdge u v v w).Adj] :
    (T.swapEdge u v v w).degree w = T.degree w - 1 := by
  have hadj_vw : T.Adj v w := hw ▸ (hT.uniquePath v u).adj_snd (Walk.not_nil_of_ne huv_ne.symm)
  rw [← ncard_neighborSet, hT.neighborSet_swapEdge_right huv_ne hnuv hw,
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr ((mem_neighborSet _ _ _).mpr hadj_vw.symm))
      (Set.toFinite _),
    Set.ncard_singleton, ncard_neighborSet]

theorem IsTree.degree_swapEdge_of_ne [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [DecidableRel T.Adj] {u v w y : V} (huv_ne : u ≠ v) (hnuv : ¬ T.Adj u v)
    (hw : w = (hT.uniquePath v u).snd) (hyu : y ≠ u) (hyw : y ≠ w)
    [DecidableRel (T.swapEdge u v v w).Adj] :
    (T.swapEdge u v v w).degree y = T.degree y := by
  by_cases hyv : y = v
  · subst hyv
    have hadj_vw : T.Adj y w := hw ▸ (hT.uniquePath y u).adj_snd (Walk.not_nil_of_ne huv_ne.symm)
    have hnu : u ∉ T.neighborSet y \ {w} := fun h ↦ hnuv h.1.symm
    have hw_mem : w ∈ T.neighborSet y := hadj_vw
    rw [← ncard_neighborSet, neighborSet_swapEdge_pivot huv_ne,
      Set.ncard_insert_of_notMem hnu (Set.toFinite _),
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr hw_mem) (Set.toFinite _),
      Set.ncard_singleton, ncard_neighborSet]
    have hpos : 0 < T.degree y := hadj_vw.degree_pos_left
    omega
  · rw [← ncard_neighborSet, neighborSet_swapEdge_of_ne hyu hyv hyw, ncard_neighborSet]

/-- Reroot the non-`p` neighbors of `w` onto `u`: delete `{s(w, z) | z ∈ N_T(w) \ {p}}` and add
`{s(u, z) | z ∈ N_T(w) \ {p}}`. -/
def rerootBranch (T : SimpleGraph V) (u w p : V) : SimpleGraph V :=
  T.deleteEdges ((fun z ↦ s(w, z)) '' (T.neighborSet w \ {p})) ⊔
    fromEdgeSet ((fun z ↦ s(u, z)) '' (T.neighborSet w \ {p}))

theorem rerootBranch_def (T : SimpleGraph V) (u w p : V) :
    T.rerootBranch u w p =
      T.deleteEdges ((fun z ↦ s(w, z)) '' (T.neighborSet w \ {p})) ⊔
        fromEdgeSet ((fun z ↦ s(u, z)) '' (T.neighborSet w \ {p})) := by rfl

theorem rerootBranch_adj (T : SimpleGraph V) (u w p x y : V) :
    (T.rerootBranch u w p).Adj x y ↔
      (T.Adj x y ∧ ¬(x = w ∧ T.Adj w y ∧ y ≠ p) ∧ ¬(y = w ∧ T.Adj w x ∧ x ≠ p)) ∨
        (x = u ∧ y ≠ u ∧ T.Adj w y ∧ y ≠ p) ∨ (y = u ∧ x ≠ u ∧ T.Adj w x ∧ x ≠ p) := by
  rw [rerootBranch_def, sup_adj, deleteEdges_adj, fromEdgeSet_adj]
  constructor
  · rintro (⟨hadj, hnot⟩ | ⟨⟨z, hz, hmk⟩, hne⟩)
    · refine Or.inl ⟨hadj, ?_, ?_⟩
      · rintro ⟨rfl, hadj', hne⟩
        exact hnot ⟨y, ⟨(mem_neighborSet _ _ _).mpr hadj', hne⟩, rfl⟩
      · rintro ⟨rfl, hadj', hne⟩
        exact hnot ⟨x, ⟨(mem_neighborSet _ _ _).mpr hadj', hne⟩, Sym2.eq_swap⟩
    · rcases Sym2.eq_iff.mp hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, hne.symm, (mem_neighborSet _ _ _).mp hz.1, hz.2⟩)
      · exact Or.inr (Or.inr ⟨rfl, hne, (mem_neighborSet _ _ _).mp hz.1, hz.2⟩)
  · rintro (⟨hadj, h1, h2⟩ | ⟨rfl, hne, hadj, hnp⟩ | ⟨rfl, hne, hadj, hnp⟩)
    · refine Or.inl ⟨hadj, ?_⟩
      rintro ⟨z, ⟨_, hzp⟩, hmk⟩
      rcases Sym2.eq_iff.mp hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1 ⟨rfl, hadj, hzp⟩
      · exact h2 ⟨rfl, hadj.symm, hzp⟩
    · exact Or.inr ⟨⟨y, ⟨(mem_neighborSet _ _ _).mpr hadj, hnp⟩, rfl⟩, hne.symm⟩
    · exact Or.inr ⟨⟨x, ⟨(mem_neighborSet _ _ _).mpr hadj, hnp⟩, Sym2.eq_swap⟩, hne⟩

theorem rerootBranch_le {G T : SimpleGraph V} (hTG : T ≤ G) {u w p : V}
    (hadd : ∀ z ∈ T.neighborSet w \ {p}, G.Adj u z) :
    T.rerootBranch u w p ≤ G := by
  rw [rerootBranch_def]
  refine sup_le ((deleteEdges_le _).trans hTG) ?_
  rw [fromEdgeSet_le]
  rintro e ⟨⟨z, hz, rfl⟩, _⟩
  exact hadd z hz

private lemma adj_snd_uniquePath_of_ne {T : SimpleGraph V} (hT : T.IsTree) {w u : V}
    (hwu : w ≠ u) : T.Adj w (hT.uniquePath w u).snd :=
  (hT.uniquePath w u).adj_snd (Walk.not_nil_of_ne hwu)

private lemma notMem_uniquePath_tail_of_ne {T : SimpleGraph V} (hT : T.IsTree) {w x : V}
    (hwx : w ≠ x) : w ∉ (hT.uniquePath w x).tail.support := by
  have hp := (hT.uniquePath_isPath w x).support_nodup
  cases hq : hT.uniquePath w x with
  | nil => exact (hwx rfl).elim
  | cons hadj rest =>
    rw [hq, Walk.support_cons, List.nodup_cons] at hp
    simpa [hq, Walk.tail_cons] using hp.1

private lemma uniquePath_edges_of_ne {T : SimpleGraph V} (hT : T.IsTree) {w u : V} (hwu : w ≠ u) :
    (hT.uniquePath w u).edges =
      s(w, (hT.uniquePath w u).snd) :: (hT.uniquePath w u).tail.edges := by
  cases hq : hT.uniquePath w u with
  | nil => exact (hwu rfl).elim
  | cons hadj rest => simp [Walk.snd, Walk.tail_cons]

private lemma notMem_sdiff_snd_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {u w : V} :
    u ∉ T.neighborSet w \ {(hT.uniquePath w u).snd} := by
  rintro ⟨hadj, hnp⟩
  have heq : hT.uniquePath w u = Walk.cons hadj .nil :=
    Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path w u).elim
      ⟨_, hT.uniquePath_isPath w u⟩ (Path.singleton hadj))
  have hpu : (hT.uniquePath w u).snd = u := by
    rw [heq]
    rfl
  exact hnp hpu.symm

theorem IsTree.isTree_rerootBranch {T : SimpleGraph V} (hT : T.IsTree) {u w : V}
    (huw : u ≠ w) :
    (T.rerootBranch u w (hT.uniquePath w u).snd).IsTree := by
  classical
  let p := (hT.uniquePath w u).snd
  let Z := T.neighborSet w \ {p}
  let delSet := (fun z ↦ s(w, z)) '' Z
  let F := T.deleteEdges delSet
  have hF_reach_of_walk : ∀ {a b : V} (q : T.Walk a b),
      (∀ z ∈ Z, s(w, z) ∉ q.edges) → F.Reachable a b := fun q hq ↦
    ⟨q.transfer F fun e he ↦ by
      have hed : e ∈ T.edgeSet := q.edges_subset_edgeSet he
      refine (edgeSet_deleteEdges (G := T) delSet).symm ▸ ⟨hed, ?_⟩
      rintro ⟨z, hz, rfl⟩
      exact hq z hz he⟩
  have hF_wu : F.Reachable w u := by
    refine hF_reach_of_walk (hT.uniquePath w u) fun z hz hmem ↦ ?_
    rw [uniquePath_edges_of_ne hT huw.symm, List.mem_cons] at hmem
    rcases hmem with he | htail
    · rcases Sym2.eq_iff.mp he with ⟨_, hzp⟩ | ⟨_, hzw⟩
      · exact hz.2 hzp
      · exact hz.1.ne hzw.symm
    · exact notMem_uniquePath_tail_of_ne hT huw.symm (Walk.fst_mem_support_of_mem_edges _ htail)
  have hF_not_wz : ∀ z ∈ Z, ¬ F.Reachable w z := by
    rintro z hz ⟨q⟩
    have hadj_wz : T.Adj w z := hz.1
    let qp := q.toPath.1.mapLe (deleteEdges_le _)
    have hqp : qp.IsPath := q.toPath.2.mapLe (deleteEdges_le _)
    have hsing : qp = Walk.cons hadj_wz .nil := by
      have := hT.isAcyclic.subsingleton_path w z
      exact Subtype.ext_iff.mp (this.elim ⟨qp, hqp⟩ (Path.singleton hadj_wz))
    have hmem : s(w, z) ∈ qp.edges := by
      rw [hsing, Walk.edges_cons]
      exact List.mem_cons_self
    rw [Walk.edges_map] at hmem
    simp only [Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hmem
    have hed : s(w, z) ∈ F.edgeSet := q.toPath.1.edges_subset_edgeSet hmem
    rw [edgeSet_deleteEdges] at hed
    exact hed.2 ⟨z, hz, rfl⟩
  have hF_not_zz' : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ¬ F.Reachable z₁ z₂ := by
    rintro z₁ hz₁ z₂ hz₂ hne ⟨q⟩
    by_cases hw : w ∈ q.toPath.1.support
    · obtain ⟨q₁, _, _, _, _⟩ := q.toPath.2.mem_support_iff_exists_append.mp hw
      exact hF_not_wz z₁ hz₁ ⟨q₁.reverse⟩
    · let q' := q.toPath.1.mapLe (deleteEdges_le _)
      have hq' : q'.IsPath := q.toPath.2.mapLe (deleteEdges_le _)
      have hw' : w ∉ q'.support := by simpa [q'] using hw
      have hcons_isPath : (Walk.cons hz₁.1 q').IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hq', hw'⟩
      have hsing := hT.isAcyclic.subsingleton_path w z₂
      have heq' : Walk.cons hz₁.1 q' = Walk.cons hz₂.1 .nil :=
        Subtype.ext_iff.mp (hsing.elim ⟨_, hcons_isPath⟩ (Path.singleton hz₂.1))
      exact hne ((Walk.snd_cons q' hz₁.1).symm.trans
        ((congrArg Walk.snd heq').trans (Walk.snd_cons .nil hz₂.1)))
  have hu_notin_Z : u ∉ Z := notMem_sdiff_snd_uniquePath hT
  have hconn : (T.rerootBranch u w p).Connected := by
    refine { preconnected := fun x y ↦ ?_, nonempty := hT.connected.nonempty }
    have hreach_w : ∀ a : V, (T.rerootBranch u w p).Reachable w a := fun a ↦ by
      by_cases haw : a = w
      · exact haw ▸ Reachable.rfl
      · let q := hT.uniquePath w a
        have hnotnil := q.not_nil_of_ne (Ne.symm haw)
        have hadj_snd : T.Adj w q.snd := q.adj_snd hnotnil
        have htail_edges : ∀ z ∈ Z, s(w, z) ∉ q.tail.edges := fun z _ hmem ↦
          notMem_uniquePath_tail_of_ne hT (Ne.symm haw) (Walk.fst_mem_support_of_mem_edges _ hmem)
        have hF_tail : F.Reachable q.snd a := hF_reach_of_walk q.tail htail_edges
        by_cases hqp : q.snd = p
        · have hF_wa : F.Reachable w a :=
            (deleteEdges_adj.mpr ⟨hadj_snd, by
              rintro ⟨z, hz, hmk⟩
              rcases Sym2.eq_iff.mp hmk with ⟨_, hzq⟩ | ⟨_, hwz⟩
              · exact hz.2 (hzq.trans hqp)
              · exact hz.1.ne hwz.symm⟩).reachable.trans hF_tail
          exact hF_wa.mono le_sup_left
        · have hqZ : q.snd ∈ Z := ⟨hadj_snd, hqp⟩
          have hadj_uq : (T.rerootBranch u w p).Adj u q.snd :=
            (rerootBranch_adj T u w p u q.snd).mpr
              (Or.inr (Or.inl ⟨rfl, fun h ↦ hu_notin_Z (h ▸ hqZ), hqZ.1, hqZ.2⟩))
          exact ((hF_wu.mono le_sup_left).trans hadj_uq.reachable).trans
            (hF_tail.mono le_sup_left)
    exact (hreach_w x).symm.trans (hreach_w y)
  have hacyc : (T.rerootBranch u w p).IsAcyclic := by
    intro x₀ c hc
    have hF_acyc : F.IsAcyclic := hT.isAcyclic.anti (deleteEdges_le _)
    have hex_add : ∃ z ∈ Z, s(u, z) ∈ c.edges := by
      by_contra hnone
      push Not at hnone
      have hcF : ∀ e ∈ c.edges, e ∈ F.edgeSet := fun e he ↦ by
        have hed := c.edges_subset_edgeSet he
        rw [rerootBranch_def, edgeSet_sup, Set.mem_union] at hed
        rcases hed with hed | hed
        · exact hed
        · rw [edgeSet_fromEdgeSet] at hed
          obtain ⟨⟨z, hz, rfl⟩, _⟩ := hed
          exact (hnone z hz he).elim
      exact hF_acyc (c.transfer F hcF) (hc.transfer hcF)
    obtain ⟨z, hzZ, he_mem⟩ := hex_add
    have hnot_bridge : ¬ (T.rerootBranch u w p).IsBridge s(u, z) :=
      fun hbr ↦ hbr.notMem_edges_of_isCycle hc he_mem
    have hreach_del : ((T.rerootBranch u w p).deleteEdges {s(u, z)}).Reachable z u := by
      by_contra hn
      exact hnot_bridge (isBridge_iff.mpr (mt Reachable.symm hn))
    obtain ⟨r⟩ := hreach_del
    have hind : ∀ {a b : V} (q : ((T.rerootBranch u w p).deleteEdges {s(u, z)}).Walk a b),
        F.Reachable z a → b = u → False := by
      intro a b q
      induction q with
      | nil =>
        intro hza rfl
        exact hF_not_wz z hzZ (hF_wu.trans hza.symm)
      | @cons a₁ a₂ b₁ hadj_del rest ih =>
        intro hza hb
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
        rcases (rerootBranch_adj T u w p a₁ a₂).mp hadj_del.1 with
          ⟨hadj_T, h1, h2⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, hadj_w, hnp⟩
        · have hadj_F : F.Adj a₁ a₂ := by
            refine deleteEdges_adj.mpr ⟨hadj_T, ?_⟩
            rintro ⟨z', hz', hmk⟩
            rcases Sym2.eq_iff.mp hmk with ⟨h_a1, h_a2⟩ | ⟨h_a1, h_a2⟩
            · exact h1 ⟨h_a1.symm, h_a1 ▸ hadj_T, h_a2 ▸ hz'.2⟩
            · exact h2 ⟨h_a1.symm, h_a1 ▸ hadj_T.symm, h_a2 ▸ hz'.2⟩
          exact ih (hza.trans hadj_F.reachable) hb
        · exact hF_not_wz z hzZ (hF_wu.trans hza.symm)
        · have hne_za : z ≠ a₁ := fun h ↦ hadj_del.2 (h ▸ Sym2.eq_swap)
          exact hF_not_zz' z hzZ a₁ ⟨hadj_w, hnp⟩ hne_za hza
    exact hind r Reachable.rfl rfl
  exact ⟨hconn, hacyc⟩

private lemma disjoint_neighborSet_rerootBranch {T : SimpleGraph V} (hT : T.IsTree) {u w : V}
    (huw : u ≠ w) :
    Disjoint (T.neighborSet u) (T.neighborSet w \ {(hT.uniquePath w u).snd}) := by
  rw [Set.disjoint_left]
  intro z hzu ⟨hzw, hzp⟩
  have hne : w ≠ u := huw.symm
  have hadj_wz : T.Adj w z := (mem_neighborSet _ _ _).mp hzw
  have hadj_zu : T.Adj z u := ((mem_neighborSet _ _ _).mp hzu).symm
  have hpath : (Walk.cons hadj_wz (Walk.cons hadj_zu .nil)).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj_zu.ne]), ?_⟩
    simp [hadj_wz.ne, hne]
  have heq := hT.uniquePath_eq_of_isPath hpath
  have hsnd : (hT.uniquePath w u).snd = z := by
    rw [← heq]
    rfl
  exact hzp hsnd.symm

theorem IsTree.neighborSet_rerootBranch_left {T : SimpleGraph V} (hT : T.IsTree) {u w : V}
    (huw : u ≠ w) :
    (T.rerootBranch u w (hT.uniquePath w u).snd).neighborSet u =
      T.neighborSet u ∪ (T.neighborSet w \ {(hT.uniquePath w u).snd}) := by
  let p := (hT.uniquePath w u).snd
  have hu_notin_Z : u ∉ T.neighborSet w \ {p} := notMem_sdiff_snd_uniquePath hT
  ext x
  simp only [mem_neighborSet, rerootBranch_adj, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨hux, _, _⟩ | ⟨_, _, hwx, hxp⟩ | ⟨_, hne, _⟩)
    · exact Or.inl hux
    · exact Or.inr ⟨hwx, hxp⟩
    · exact (hne rfl).elim
  · rintro (hux | ⟨hwx, hxp⟩)
    · refine Or.inl ⟨hux, fun ⟨huw', _⟩ ↦ huw huw', fun ⟨hxw, _, hup⟩ ↦ ?_⟩
      exact hu_notin_Z ⟨hxw ▸ hux.symm, hup⟩
    · refine Or.inr (Or.inl ⟨trivial, fun h ↦ hu_notin_Z (h ▸ ⟨hwx, hxp⟩), hwx, hxp⟩)

theorem IsTree.neighborSet_rerootBranch_right {T : SimpleGraph V} (hT : T.IsTree) {u w : V}
    (huw : u ≠ w) :
    (T.rerootBranch u w (hT.uniquePath w u).snd).neighborSet w = {(hT.uniquePath w u).snd} := by
  have hp_adj : T.Adj w (hT.uniquePath w u).snd := adj_snd_uniquePath_of_ne hT huw.symm
  ext x
  simp only [mem_neighborSet, rerootBranch_adj, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hwx, h1, _⟩ | ⟨hwu, _⟩ | ⟨_, _, hww, _⟩)
    · by_contra hxp
      exact h1 ⟨trivial, hwx, hxp⟩
    · exact (huw hwu.symm).elim
    · exact (hww.ne rfl).elim
  · intro hxp
    refine Or.inl ⟨hxp ▸ hp_adj, fun ⟨_, _, h⟩ ↦ h hxp, fun ⟨h, _, _⟩ ↦ ?_⟩
    exact hp_adj.ne (h.symm.trans hxp)

theorem IsTree.neighborSet_rerootBranch_of_mem {T : SimpleGraph V} (hT : T.IsTree) {u w y : V}
    (huw : u ≠ w) (hy : y ∈ T.neighborSet w \ {(hT.uniquePath w u).snd}) :
    (T.rerootBranch u w (hT.uniquePath w u).snd).neighborSet y =
      insert u (T.neighborSet y \ {w}) := by
  have hyu : y ≠ u := fun h ↦ notMem_sdiff_snd_uniquePath hT (h ▸ hy)
  have hyw : y ≠ w := hy.1.ne.symm
  ext x
  simp only [mem_neighborSet, rerootBranch_adj, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨hyx, _, h2⟩ | ⟨hyu', _⟩ | ⟨hxu, _, _, _⟩)
    · exact Or.inr ⟨hyx, fun hxw ↦ h2 ⟨hxw, hy.1, hy.2⟩⟩
    · exact (hyu hyu').elim
    · exact Or.inl hxu
  · rintro (rfl | ⟨hyx, hxw⟩)
    · exact Or.inr (Or.inr ⟨rfl, hyu, hy.1, hy.2⟩)
    · exact Or.inl ⟨hyx, fun ⟨hyw', _⟩ ↦ hyw hyw', fun ⟨hxw', _⟩ ↦ hxw hxw'⟩

theorem neighborSet_rerootBranch_of_not_mem {T : SimpleGraph V} {u w p y : V}
    (hyu : y ≠ u) (hyw : y ≠ w) (hy : y ∉ T.neighborSet w \ {p}) :
    (T.rerootBranch u w p).neighborSet y = T.neighborSet y := by
  ext x
  simp only [mem_neighborSet, rerootBranch_adj]
  constructor
  · rintro (⟨hyx, _⟩ | ⟨hyu', _⟩ | ⟨_, _, hwy, hyp⟩)
    · exact hyx
    · exact (hyu hyu').elim
    · exact (hy ⟨hwy, hyp⟩).elim
  · intro hyx
    exact Or.inl ⟨hyx, fun ⟨hyw', _⟩ ↦ hyw hyw', fun ⟨_, hwy, hyp⟩ ↦ hy ⟨hwy, hyp⟩⟩

theorem IsTree.degree_rerootBranch_left [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [DecidableRel T.Adj] {u w : V} (huw : u ≠ w)
    [DecidableRel (T.rerootBranch u w (hT.uniquePath w u).snd).Adj] :
    (T.rerootBranch u w (hT.uniquePath w u).snd).degree u = T.degree u + (T.degree w - 1) := by
  have hp_adj : T.Adj w (hT.uniquePath w u).snd := adj_snd_uniquePath_of_ne hT huw.symm
  rw [← ncard_neighborSet, hT.neighborSet_rerootBranch_left huw,
    Set.ncard_union_eq (disjoint_neighborSet_rerootBranch hT huw) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr ((mem_neighborSet _ _ _).mpr hp_adj))
      (Set.toFinite _),
    Set.ncard_singleton, ncard_neighborSet, ncard_neighborSet]

theorem IsTree.degree_rerootBranch_right [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} (huw : u ≠ w)
    [DecidableRel (T.rerootBranch u w (hT.uniquePath w u).snd).Adj] :
    (T.rerootBranch u w (hT.uniquePath w u).snd).degree w = 1 := by
  rw [← ncard_neighborSet, hT.neighborSet_rerootBranch_right huw, Set.ncard_singleton]

theorem IsTree.degree_rerootBranch_of_ne [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [DecidableRel T.Adj] {u w y : V} (huw : u ≠ w) (hyu : y ≠ u) (hyw : y ≠ w)
    [DecidableRel (T.rerootBranch u w (hT.uniquePath w u).snd).Adj] :
    (T.rerootBranch u w (hT.uniquePath w u).snd).degree y = T.degree y := by
  by_cases hy : y ∈ T.neighborSet w \ {(hT.uniquePath w u).snd}
  · have hnu : u ∉ T.neighborSet y \ {w} := fun h ↦
      (Set.disjoint_left.mp (disjoint_neighborSet_rerootBranch hT huw)) h.1.symm hy
    rw [← ncard_neighborSet, hT.neighborSet_rerootBranch_of_mem huw hy,
      Set.ncard_insert_of_notMem hnu (Set.toFinite _),
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr hy.1.symm) (Set.toFinite _),
      Set.ncard_singleton, ncard_neighborSet]
    have hpos : 0 < T.degree y := hy.1.symm.degree_pos_left
    omega
  · rw [← ncard_neighborSet, neighborSet_rerootBranch_of_not_mem hyu hyw hy, ncard_neighborSet]

end TreeSurgery

end SimpleGraph

