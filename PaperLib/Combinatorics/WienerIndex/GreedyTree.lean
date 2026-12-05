module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.WienerIndex.BranchTransfer

/-!
# Rooted Tree Ancestry and Greedy Trees of Prescribed Degree Sequence

For a tree `T` rooted at `r`, we formalize vertex height (`SimpleGraph.treeRootHeight`), ancestry
(`SimpleGraph.IsTreeAncestor`, `SimpleGraph.IsTreeSuccessor`), parent/child/sibling relations
(`SimpleGraph.IsTreeParent`, `SimpleGraph.IsTreeChild`, `SimpleGraph.AreTreeSiblings`), and rooted
subtree vertex sets (`SimpleGraph.IsTree.rootedSubtreeFinset`).

We then formalize **greedy trees** (`SimpleGraph.IsGreedyTree`, `SimpleGraph.IsUnrootedGreedyTree`)
via breadth-first degree-antitone vertex enumerations (`SimpleGraph.IsGreedyBFSOrder`) and prove
**canonical uniqueness up to rooted graph isomorphism** for any two greedy trees sharing the same
`degreeMultiset` (hence having equal `wienerIndex`).

## Main declarations

* `SimpleGraph.treeRootHeight` (`treeRootHeight_def`), `IsTreeAncestor` (`isTreeAncestor_iff`),
  `IsTreeSuccessor`, `IsTreeParent` (`isTreeParent_iff`), `IsTreeChild`, `AreTreeSiblings`:
  metric rooted-tree hierarchy relations.
* `SimpleGraph.IsTree.treeParent` / `rootedSubtreeFinset` (`rootedSubtreeFinset_root`,
  `rootedSubtreeFinset_of_ne`): canonical parent map and rooted subtree vertex finset `T(v)`,
  characterized by `x ∈ hT.rootedSubtreeFinset r v ↔ T.IsTreeAncestor r v x`.
* `SimpleGraph.IsGreedyBFSOrder`, `IsGreedyTree`, `IsUnrootedGreedyTree`: greedy rooted and
  unrooted trees via FIFO parent-monotone, degree-antitone enumerations.
* `SimpleGraph.IsGreedyTree.nonempty_rooted_iso` and
  `SimpleGraph.IsGreedyTree.wienerIndex_eq_of_degreeMultiset_eq`: any two greedy trees with
  identical `degreeMultiset` are canonically isomorphic via a root-preserving `T₁ ≃g T₂` and
  therefore have equal `wienerIndex`.
* `SimpleGraph.isGreedyTree_starGraph_fin4`, `SimpleGraph.starGraph_fin4_hierarchy_witness`:
  concrete `[Nontrivial]` non-vacuity witnesses.
-/

public section

namespace SimpleGraph

section RootedTreeRelations

/-- Height `h_G(r, v) = d_G(r, v)` of a vertex `v` in a graph `G` rooted at `r`. -/
@[expose] noncomputable def treeRootHeight {V : Type*} (G : SimpleGraph V) (r v : V) : ℕ :=
  G.dist r v

/-- `u` is an ancestor of `v` (weakly: allowing `u = v`) in `(G, r)` if `u` lies on a shortest path
from `r` to `v`, i.e., `d(r, u) + d(u, v) = d(r, v)`. -/
@[expose] def IsTreeAncestor {V : Type*} (G : SimpleGraph V) (r u v : V) : Prop :=
  G.dist r u + G.dist u v = G.dist r v

/-- `v` is a strict successor (descendant) of `u` in `(G, r)`. -/
@[expose] def IsTreeSuccessor {V : Type*} (G : SimpleGraph V) (r v u : V) : Prop :=
  v ≠ u ∧ G.IsTreeAncestor r u v

/-- `p` is a parent of `v` in `(G, r)` if `G.Adj p v` and `d(r, p) + 1 = d(r, v)`. -/
@[expose] def IsTreeParent {V : Type*} (G : SimpleGraph V) (r p v : V) : Prop :=
  G.Adj p v ∧ G.dist r p + 1 = G.dist r v

/-- `c` is a child of `p` in `(G, r)` if `p` is a parent of `c`. -/
@[expose] def IsTreeChild {V : Type*} (G : SimpleGraph V) (r c p : V) : Prop :=
  G.IsTreeParent r p c

/-- Distinct vertices `u ≠ w` are siblings in `(G, r)` if they share a common parent. -/
@[expose] def AreTreeSiblings {V : Type*} (G : SimpleGraph V) (r u w : V) : Prop :=
  u ≠ w ∧ ∃ p : V, G.IsTreeParent r p u ∧ G.IsTreeParent r p w

/-- Definitional unfolding of `SimpleGraph.treeRootHeight` as `G.dist r v`. -/
theorem treeRootHeight_def {V : Type*} (G : SimpleGraph V) (r v : V) :
    G.treeRootHeight r v = G.dist r v := rfl

/-- Definitional unfolding of `SimpleGraph.IsTreeAncestor`. -/
theorem isTreeAncestor_iff {V : Type*} (G : SimpleGraph V) (r u v : V) :
    G.IsTreeAncestor r u v ↔ G.dist r u + G.dist u v = G.dist r v := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsTreeParent`. -/
theorem isTreeParent_iff {V : Type*} (G : SimpleGraph V) (r p v : V) :
    G.IsTreeParent r p v ↔ G.Adj p v ∧ G.dist r p + 1 = G.dist r v := Iff.rfl

@[simp]
theorem treeRootHeight_self {V : Type*} (G : SimpleGraph V) (r : V) :
    G.treeRootHeight r r = 0 := G.dist_self

/-- Every vertex is a `r`-rooted ancestor of itself. -/
theorem isTreeAncestor_refl {V : Type*} (G : SimpleGraph V) (r v : V) :
    G.IsTreeAncestor r v v := by
  simp [IsTreeAncestor]

/-- The root `r` is an `r`-rooted ancestor of every vertex. -/
theorem isTreeAncestor_root {V : Type*} (G : SimpleGraph V) (r v : V) :
    G.IsTreeAncestor r r v := by
  simp [IsTreeAncestor]

/-- Every `r`-rooted parent of `v` is an `r`-rooted ancestor of `v`. -/
theorem isTreeParent_imp_isTreeAncestor {V : Type*} {G : SimpleGraph V} {r p v : V}
    (hp : G.IsTreeParent r p v) : G.IsTreeAncestor r p v := by
  rw [IsTreeAncestor, G.dist_eq_one_iff_adj.mpr hp.1]
  exact hp.2

/-- In a connected graph, `0 < G.treeRootHeight r v` iff `v ≠ r`. -/
theorem Connected.treeRootHeight_pos_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {r v : V} : 0 < G.treeRootHeight r v ↔ v ≠ r := by
  rw [treeRootHeight, Nat.pos_iff_ne_zero, ne_eq, hG.dist_eq_zero_iff, ne_comm]

/-- Antisymmetry of `IsTreeAncestor` in a connected graph. -/
theorem Connected.isTreeAncestor_antisymm {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {r u v : V} (h1 : G.IsTreeAncestor r u v) (h2 : G.IsTreeAncestor r v u) : u = v := by
  rw [IsTreeAncestor] at h1 h2
  have h0 : G.dist u v = 0 := by omega
  exact (hG u v).dist_eq_zero_iff.mp h0

/-- Transitivity of `IsTreeAncestor` in any tree `T`. -/
theorem IsTree.isTreeAncestor_trans {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u v w : V} (huv : T.IsTreeAncestor r u v) (hvw : T.IsTreeAncestor r v w) :
    T.IsTreeAncestor r u w := by
  rw [IsTreeAncestor] at huv hvw ⊢
  obtain ⟨q₁, hq₁⟩ := (hT.connected r u).exists_walk_length_eq_dist
  obtain ⟨q₂, hq₂⟩ := (hT.connected u v).exists_walk_length_eq_dist
  obtain ⟨q₃, hq₃⟩ := (hT.connected v w).exists_walk_length_eq_dist
  let q := q₁.append (q₂.append q₃)
  have hq_len : q.length = T.dist r w := by
    simp only [q, Walk.length_append, hq₁, hq₂, hq₃]
    omega
  have hq_path : q.IsPath := Walk.isPath_of_length_eq_dist q hq_len
  have h23_path : (q₂.append q₃).IsPath := hq_path.of_append_right
  have h23_len : (q₂.append q₃).length = T.dist u w :=
    hT.isAcyclic.length_eq_dist_of_isPath h23_path
  rw [Walk.length_append, hq₂, hq₃] at h23_len
  omega

/-- Two ancestors of a common vertex `w` in a tree `T` are comparable under `IsTreeAncestor`; in
particular, at most one ancestor of `w` has a given height. -/
theorem IsTree.isTreeAncestor_of_isTreeAncestor_of_height_le {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r u₁ u₂ w : V} (h₁ : T.IsTreeAncestor r u₁ w)
    (h₂ : T.IsTreeAncestor r u₂ w) (hle : T.treeRootHeight r u₁ ≤ T.treeRootHeight r u₂) :
    T.IsTreeAncestor r u₁ u₂ := by
  classical
  rw [IsTreeAncestor] at h₁ h₂ ⊢
  rw [treeRootHeight, treeRootHeight] at hle
  obtain ⟨qa₁, hqa₁⟩ := (hT.connected r u₁).exists_walk_length_eq_dist
  obtain ⟨qb₁, hqb₁⟩ := (hT.connected u₁ w).exists_walk_length_eq_dist
  obtain ⟨qa₂, hqa₂⟩ := (hT.connected r u₂).exists_walk_length_eq_dist
  obtain ⟨qb₂, hqb₂⟩ := (hT.connected u₂ w).exists_walk_length_eq_dist
  have hp₁ : (qa₁.append qb₁).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_append, hqa₁, hqb₁, h₁])
  have hp₂ : (qa₂.append qb₂).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_append, hqa₂, hqb₂, h₂])
  have heq : qa₁.append qb₁ = qa₂.append qb₂ :=
    Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path r w).elim ⟨_, hp₁⟩ ⟨_, hp₂⟩)
  have hu₁_mem : u₁ ∈ (qa₂.append qb₂).support := by
    rw [← heq, Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support qa₁)
  rw [Walk.support_append] at hu₁_mem
  rcases List.mem_append.mp hu₁_mem with hu₁_a₂ | hu₁_b₂_tail
  · have hqa₂_p : qa₂.IsPath := Walk.isPath_of_length_eq_dist qa₂ hqa₂
    have hsum := congrArg Walk.length (qa₂.take_spec hu₁_a₂)
    rw [Walk.length_append] at hsum
    have ht : (qa₂.takeUntil u₁ hu₁_a₂).length = T.dist r u₁ :=
      hT.isAcyclic.length_eq_dist_of_isPath (hqa₂_p.takeUntil hu₁_a₂)
    have hd : (qa₂.dropUntil u₁ hu₁_a₂).length = T.dist u₁ u₂ :=
      hT.isAcyclic.length_eq_dist_of_isPath (hqa₂_p.dropUntil hu₁_a₂)
    omega
  · have hu₁_b₂ : u₁ ∈ qb₂.support := List.mem_of_mem_tail hu₁_b₂_tail
    have hqb₂_p : qb₂.IsPath := Walk.isPath_of_length_eq_dist qb₂ hqb₂
    have hsum := congrArg Walk.length (qb₂.take_spec hu₁_b₂)
    rw [Walk.length_append] at hsum
    have ht : (qb₂.takeUntil u₁ hu₁_b₂).length = T.dist u₂ u₁ :=
      hT.isAcyclic.length_eq_dist_of_isPath (hqb₂_p.takeUntil hu₁_b₂)
    have hd : (qb₂.dropUntil u₁ hu₁_b₂).length = T.dist u₁ w :=
      hT.isAcyclic.length_eq_dist_of_isPath (hqb₂_p.dropUntil hu₁_b₂)
    rw [T.dist_comm] at ht
    omega

/-- Two `r`-ancestors of the same vertex at equal root height are equal. -/
theorem IsTree.eq_of_isTreeAncestor_of_height_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u₁ u₂ w : V} (h₁ : T.IsTreeAncestor r u₁ w) (h₂ : T.IsTreeAncestor r u₂ w)
    (heq : T.treeRootHeight r u₁ = T.treeRootHeight r u₂) : u₁ = u₂ :=
  hT.connected.isTreeAncestor_antisymm
    (hT.isTreeAncestor_of_isTreeAncestor_of_height_le h₁ h₂ heq.le)
    (hT.isTreeAncestor_of_isTreeAncestor_of_height_le h₂ h₁ heq.ge)

/-- Every non-root vertex `v ≠ r` in a tree `T` has a unique parent toward `r`. -/
theorem IsTree.existsUnique_isTreeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {v : V} (hv : v ≠ r) : ∃! p : V, T.IsTreeParent r p v := by
  classical
  obtain ⟨q, hq_len⟩ := (hT.connected v r).exists_walk_length_eq_dist
  have hq_path : q.IsPath := Walk.isPath_of_length_eq_dist q hq_len
  cases q with
  | nil => exact (hv rfl).elim
  | @cons _ p _ hvp q' =>
    have hq'_path : q'.IsPath := ((Walk.cons_isPath_iff hvp q').mp hq_path).1
    have hq'_len : q'.length = T.dist p r := hT.isAcyclic.length_eq_dist_of_isPath hq'_path
    have hpar : T.IsTreeParent r p v := by
      refine ⟨hvp.symm, ?_⟩
      rw [T.dist_comm (u := r) (v := p), ← hq'_len, T.dist_comm (u := r) (v := v), ← hq_len]
      rfl
    refine ⟨p, hpar, fun p' hp' ↦ ?_⟩
    have hd_eq : T.treeRootHeight r p' = T.treeRootHeight r p := by
      rw [treeRootHeight, treeRootHeight]; have := hp'.2; have := hpar.2; omega
    exact hT.eq_of_isTreeAncestor_of_height_eq (isTreeParent_imp_isTreeAncestor hp')
      (isTreeParent_imp_isTreeAncestor hpar) hd_eq

/-- Canonical parent of `v` in a rooted tree `(T, r)` (mapping `r` to `r` itself). -/
@[expose] noncomputable def IsTree.treeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : V :=
  by classical exact if hv : v = r then r else (hT.existsUnique_isTreeParent r hv).choose

/-- Convention `hT.treeParent r r = r` at the root. -/
theorem IsTree.treeParent_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    hT.treeParent r r = r := by simp [IsTree.treeParent]

/-- For `v ≠ r`, `hT.treeParent r v` satisfies `T.IsTreeParent r (hT.treeParent r v) v`. -/
theorem IsTree.isTreeParent_treeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} (hv : v ≠ r) : T.IsTreeParent r (hT.treeParent r v) v := by
  simp only [IsTree.treeParent, hv, ↓reduceDIte]
  exact (hT.existsUnique_isTreeParent r hv).choose_spec.1

/-- Uniqueness of `hT.treeParent r v` from `T.IsTreeParent r p v`. -/
theorem IsTree.eq_treeParent_of_isTreeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r p v : V} (hp : T.IsTreeParent r p v) : p = hT.treeParent r v := by
  have hv : v ≠ r := fun h ↦ by subst h; rw [IsTreeParent, dist_self] at hp; omega
  simp only [IsTree.treeParent, hv, ↓reduceDIte]
  exact (hT.existsUnique_isTreeParent r hv).choose_spec.2 p hp

/-- Every edge `T.Adj u v` in a rooted tree `(T, r)` connects a parent and its child. -/
theorem IsTree.adj_iff_isTreeParent_or {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r u v : V) : T.Adj u v ↔ T.IsTreeParent r u v ∨ T.IsTreeParent r v u := by
  classical
  constructor
  · intro huv
    obtain ⟨qu, hqu⟩ := (hT.connected r u).exists_walk_length_eq_dist
    have hqu_p : qu.IsPath := Walk.isPath_of_length_eq_dist qu hqu
    by_cases hv_in : v ∈ qu.support
    · have hsum := congrArg Walk.length (qu.take_spec hv_in)
      rw [Walk.length_append] at hsum
      have h1 : (qu.takeUntil v hv_in).length = T.dist r v :=
        hT.isAcyclic.length_eq_dist_of_isPath (hqu_p.takeUntil hv_in)
      have h2 : (qu.dropUntil v hv_in).length = 1 := by
        rw [hT.isAcyclic.length_eq_dist_of_isPath (hqu_p.dropUntil hv_in),
          T.dist_eq_one_iff_adj.mpr huv.symm]
      exact Or.inr ⟨huv.symm, by omega⟩
    · have hcat_p : (qu.concat huv).IsPath :=
        (qu.isPath_concat huv).mpr ⟨hqu_p, hv_in⟩
      have hlen : (qu.concat huv).length = T.dist r v :=
        hT.isAcyclic.length_eq_dist_of_isPath hcat_p
      rw [Walk.length_concat, hqu] at hlen
      exact Or.inl ⟨huv, hlen⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h.symm

/-- Every vertex `w` in `(T, r)` has an ancestor at every height `k ≤ T.treeRootHeight r w`. -/
theorem IsTree.exists_isTreeAncestor_of_le {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r w : V) {k : ℕ} (hk : k ≤ T.treeRootHeight r w) :
    ∃ u : V, T.IsTreeAncestor r u w ∧ T.treeRootHeight r u = k := by
  classical
  have hdiff : ∃ d : ℕ, T.treeRootHeight r w = k + d := ⟨T.treeRootHeight r w - k, by omega⟩
  obtain ⟨d, hd⟩ := hdiff
  induction d generalizing w with
  | zero => exact ⟨w, isTreeAncestor_refl T r w, by omega⟩
  | succ d ih =>
    have hwr : w ≠ r := fun h ↦ by subst h; simp [treeRootHeight] at hd
    have hpar := hT.isTreeParent_treeParent hwr
    have hp_h : T.treeRootHeight r (hT.treeParent r w) = k + d := by
      rw [treeRootHeight] at hd ⊢
      have := hpar.2; omega
    obtain ⟨u, hu_p, huk⟩ := ih (hT.treeParent r w) (by omega) hp_h
    exact ⟨u, hT.isTreeAncestor_trans hu_p (isTreeParent_imp_isTreeAncestor hpar), huk⟩

/-- Rooted subtree vertex set `T(v)` in `(T, r)`: `Finset.univ` when `v = r`, and
`T.edgeSide v (parent v)` when `v ≠ r`. -/
@[expose] noncomputable def IsTree.rootedSubtreeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : Finset V :=
  if v = r then Finset.univ else T.edgeSide v (hT.treeParent r v)

/-- The rooted subtree at the root `r` is the entire vertex set `Finset.univ`. -/
@[simp]
theorem IsTree.rootedSubtreeFinset_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    hT.rootedSubtreeFinset r r = Finset.univ := by
  simp [IsTree.rootedSubtreeFinset]

/-- For any non-root vertex `v ≠ r`, `hT.rootedSubtreeFinset r v` is the bridge side
`T.edgeSide v (hT.treeParent r v)`. -/
theorem IsTree.rootedSubtreeFinset_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    hT.rootedSubtreeFinset r v = T.edgeSide v (hT.treeParent r v) := by
  simp [IsTree.rootedSubtreeFinset, hv]

/-- `x` belongs to `hT.rootedSubtreeFinset r v` if and only if `v` is an ancestor of `x` in
`(T, r)`. -/
theorem IsTree.mem_rootedSubtreeFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v x : V) :
    x ∈ hT.rootedSubtreeFinset r v ↔ T.IsTreeAncestor r v x := by
  rw [IsTree.rootedSubtreeFinset]
  split_ifs with hvr
  · subst hvr
    simp [isTreeAncestor_root]
  · obtain ⟨hpv, hp_dist⟩ := hT.isTreeParent_treeParent hvr
    let p := hT.treeParent r v
    have hr_in_pv : r ∈ T.edgeSide p v := by
      rw [hT.mem_edgeSide_iff_dist_lt hpv, T.dist_comm (u := p) (v := r),
        T.dist_comm (u := v) (v := r)]
      dsimp only [p]
      omega
    constructor
    · intro hx_vp
      have hx_not_pv : x ∉ T.edgeSide p v :=
        Finset.disjoint_right.mp (hT.disjoint_edgeSide hpv) hx_vp
      obtain ⟨q, hq_len⟩ := (hT.connected r x).exists_walk_length_eq_dist
      have hq_path : q.IsPath := Walk.isPath_of_length_eq_dist q hq_len
      have he_mem : s(p, v) ∈ q.edges :=
        (hq_path.mem_edges_iff_notMem_edgeSide hT.isAcyclic hr_in_pv).mpr hx_not_pv
      have hv_sup : v ∈ q.support := Walk.snd_mem_support_of_mem_edges q he_mem
      have hsum := congrArg Walk.length (q.take_spec hv_sup)
      rw [Walk.length_append] at hsum
      have h1 : (q.takeUntil v hv_sup).length = T.dist r v :=
        hT.isAcyclic.length_eq_dist_of_isPath (hq_path.takeUntil hv_sup)
      have h2 : (q.dropUntil v hv_sup).length = T.dist v x :=
        hT.isAcyclic.length_eq_dist_of_isPath (hq_path.dropUntil hv_sup)
      rw [IsTreeAncestor]
      omega
    · intro hanc
      rw [IsTreeAncestor] at hanc
      by_contra hx_not_vp
      have hx_pv : x ∈ T.edgeSide p v := by
        have hun := Finset.eq_univ_iff_forall.mp (hT.edgeSide_union_edgeSide p v) x
        exact (Finset.mem_union.mp hun).resolve_right hx_not_vp
      have hdvx : T.dist v x = T.dist p x + 1 :=
        hT.dist_eq_add_one_of_mem_edgeSide hpv hx_pv
      have htri : T.dist r x ≤ T.dist r p + T.dist p x := hT.connected.dist_triangle
      dsimp only [p] at hdvx htri
      omega

end RootedTreeRelations

section GreedyBFS

/-- `e : Fin (Fintype.card V) ≃ V` is a **greedy BFS-degree ordering** of `(T, r)` if `T` is a
tree, `e 0 = r`, every `i > 0` has parent at index `< i`, the parent-index map on `{i // 0 < i}` is
monotone (FIFO breadth-first queue order), and degrees `i ↦ T.degree (e i)` are antitone. -/
@[expose] def IsGreedyBFSOrder {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V)
    (e : Fin (Fintype.card V) ≃ V) : Prop :=
  by classical
  exact ∃ hT : T.IsTree,
    (∀ h0 : 0 < Fintype.card V, e ⟨0, h0⟩ = r) ∧
      (∀ i : Fin (Fintype.card V), 0 < i.val → e.symm (hT.treeParent r (e i)) < i) ∧
      (∀ i j : Fin (Fintype.card V), 0 < i.val → i ≤ j →
        e.symm (hT.treeParent r (e i)) ≤ e.symm (hT.treeParent r (e j))) ∧
      Antitone (fun i : Fin (Fintype.card V) ↦ T.degree (e i))

/-- A rooted graph `(T, r)` is a **greedy tree** if it admits a greedy BFS-degree ordering. -/
@[expose] def IsGreedyTree {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) : Prop :=
  ∃ e : Fin (Fintype.card V) ≃ V, T.IsGreedyBFSOrder r e

/-- An unrooted graph `T` is a **greedy tree** if `T.IsGreedyTree r` holds for some root `r : V`. -/
@[expose] def IsUnrootedGreedyTree {V : Type*} [Fintype V] (T : SimpleGraph V) : Prop :=
  ∃ r : V, T.IsGreedyTree r

/-- Every rooted greedy tree is a tree (`T.IsTree`). -/
theorem IsGreedyTree.isTree {V : Type*} [Fintype V] {T : SimpleGraph V} {r : V}
    (h : T.IsGreedyTree r) : T.IsTree := by
  obtain ⟨_, hT, _⟩ := h
  exact hT

/-- Every rooted greedy tree is an unrooted greedy tree (`T.IsUnrootedGreedyTree`). -/
theorem IsGreedyTree.isUnrootedGreedyTree {V : Type*} [Fintype V] {T : SimpleGraph V} {r : V}
    (h : T.IsGreedyTree r) : T.IsUnrootedGreedyTree :=
  ⟨r, h⟩

/-- Along any greedy BFS-degree ordering `e`, vertex heights `i ↦ T.treeRootHeight r (e i)` are
monotone non-decreasing. -/
theorem IsGreedyBFSOrder.monotone_treeRootHeight {V : Type*} [Fintype V] {T : SimpleGraph V}
    {r : V} {e : Fin (Fintype.card V) ≃ V} (he : T.IsGreedyBFSOrder r e) :
    Monotone (fun i : Fin (Fintype.card V) ↦ T.treeRootHeight r (e i)) := by
  obtain ⟨hT, he0, hpar_lt, hpar_mono, _⟩ := he
  intro i j hij
  suffices ∀ m : ℕ, ∀ (a b : Fin (Fintype.card V)), b.val ≤ m → a ≤ b →
      T.treeRootHeight r (e a) ≤ T.treeRootHeight r (e b) from this j.val i j le_rfl hij
  intro m
  induction m with
  | zero =>
    intro a b hb hab
    have hab_eq : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
    rw [hab_eq]
  | succ m ih =>
    intro a b hb hab
    by_cases ha0 : a.val = 0
    · have ha_eq : e a = r := by
        have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt a.isLt
        have : a = ⟨0, hpos⟩ := Fin.ext ha0
        rw [this, he0 hpos]
      rw [ha_eq, treeRootHeight_self]
      exact Nat.zero_le _
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      have hb_pos : 0 < b.val := lt_of_lt_of_le ha_pos (Fin.le_def.mp hab)
      have ha_ne_r : e a ≠ r := fun h ↦ by
        have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt a.isLt
        have hv := congrArg Fin.val (e.injective (h.trans (he0 hpos).symm))
        dsimp at hv; omega
      have hb_ne_r : e b ≠ r := fun h ↦ by
        have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt b.isLt
        have hv := congrArg Fin.val (e.injective (h.trans (he0 hpos).symm))
        dsimp at hv; omega
      let pa := e.symm (hT.treeParent r (e a))
      let pb := e.symm (hT.treeParent r (e b))
      have hpa_pb : pa ≤ pb := hpar_mono a b ha_pos hab
      have hpb_lt : pb.val < b.val := hpar_lt b hb_pos
      have h_ih := ih pa pb (by omega) hpa_pb
      simp only [pa, pb, Equiv.apply_symm_apply, treeRootHeight] at h_ih
      have hda := (hT.isTreeParent_treeParent ha_ne_r).2
      have hdb := (hT.isTreeParent_treeParent hb_ne_r).2
      rw [treeRootHeight, treeRootHeight]
      omega

private lemma antitone_eq_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : Antitone f) (hg : Antitone g)
    (hm : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have h0_f : ∀ i : Fin (n + 1), f i ≤ f 0 := fun i ↦ hf (Fin.zero_le i)
    have h0_g : ∀ i : Fin (n + 1), g i ≤ g 0 := fun i ↦ hg (Fin.zero_le i)
    have hmem_f0 : f 0 ∈ Finset.univ.val.map g := by
      rw [← hm]; exact Multiset.mem_map.mpr ⟨0, Finset.mem_univ_val 0, rfl⟩
    obtain ⟨j₁, _, hj₁⟩ := Multiset.mem_map.mp hmem_f0
    have hmem_g0 : g 0 ∈ Finset.univ.val.map f := by
      rw [hm]; exact Multiset.mem_map.mpr ⟨0, Finset.mem_univ_val 0, rfl⟩
    obtain ⟨j₂, _, hj₂⟩ := Multiset.mem_map.mp hmem_g0
    have hfg0 : f 0 = g 0 := le_antisymm (hj₁ ▸ h0_g j₁) (hj₂ ▸ h0_f j₂)
    have huniv_succ : (Finset.univ : Finset (Fin (n + 1))).val =
        0 ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ := by
      have hset : (Finset.univ : Finset (Fin (n + 1))) =
          insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
      have hnot : (0 : Fin (n + 1)) ∉ Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        simp
      have hval := congrArg Finset.val hset
      rw [Finset.insert_val_of_notMem hnot, Finset.map_val] at hval
      exact hval
    rw [huniv_succ, Multiset.map_cons, Multiset.map_cons, hfg0, Multiset.cons_inj_right,
      Multiset.map_map, Multiset.map_map] at hm
    have htail : (f ∘ Fin.succ) = (g ∘ Fin.succ) :=
      ih (fun a b hab ↦ hf (Fin.succ_le_succ_iff.mpr hab))
        (fun a b hab ↦ hg (Fin.succ_le_succ_iff.mpr hab)) hm
    funext x
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · exact hfg0
    · exact congrFun htail y

private lemma monotone_eq_of_fiber_card_eq {α β : Type*} [Fintype α] [LinearOrder α]
    [Finite β] [LinearOrder β] {f₁ f₂ : α → β} (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hfib : ∀ b : β,
      (Finset.univ.filter (fun a ↦ f₁ a = b)).card =
        (Finset.univ.filter (fun a ↦ f₂ a = b)).card) : f₁ = f₂ := by
  let _ : Fintype β := Fintype.ofFinite β
  have hle_card : ∀ b : β,
      (Finset.univ.filter (fun a ↦ f₁ a ≤ b)).card =
        (Finset.univ.filter (fun a ↦ f₂ a ≤ b)).card := fun b ↦ by
    have hdecomp : ∀ f : α → β,
        (Finset.univ.filter (fun a ↦ f a ≤ b)).card =
          ∑ c ∈ Finset.univ.filter (fun c ↦ c ≤ b),
            (Finset.univ.filter (fun a ↦ f a = c)).card := fun f ↦ by
      have hset : Finset.univ.filter (fun a ↦ f a ≤ b) =
          (Finset.univ.filter (fun c ↦ c ≤ b)).biUnion
            (fun c ↦ Finset.univ.filter (fun a ↦ f a = c)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h ↦ ⟨f a, h, rfl⟩, fun ⟨_, hcb, hac⟩ ↦ hac ▸ hcb⟩
      rw [hset, Finset.card_biUnion]
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
      exact ((Finset.mem_filter.mp ha₁).2).symm.trans (Finset.mem_filter.mp ha₂).2
    rw [hdecomp f₁, hdecomp f₂]
    exact Finset.sum_congr rfl fun c _ ↦ hfib c
  funext a
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Finset.univ.filter (fun x ↦ f₂ x ≤ f₁ a) ⊆
        Finset.univ.filter (fun x ↦ f₁ x ≤ f₁ a) := by
      intro x hx
      have hx₂ : f₂ x ≤ f₁ a := (Finset.mem_filter.mp hx).2
      have hxa : x < a := by
        by_contra hge
        have : f₂ a ≤ f₂ x := hf₂ (not_lt.mp hge)
        exact not_le_of_gt hlt (this.trans hx₂)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf₁ hxa.le⟩
    have ha_not : a ∉ Finset.univ.filter (fun x ↦ f₂ x ≤ f₁ a) := by
      simp [not_le_of_gt hlt]
    have ha_in : a ∈ Finset.univ.filter (fun x ↦ f₁ x ≤ f₁ a) := by simp
    have hlt_c : (Finset.univ.filter (fun x ↦ f₂ x ≤ f₁ a)).card <
        (Finset.univ.filter (fun x ↦ f₁ x ≤ f₁ a)).card :=
      Finset.card_lt_card ⟨hsub, fun hrev ↦ ha_not (hrev ha_in)⟩
    exact absurd (hle_card (f₁ a)) (ne_of_gt hlt_c)
  · have hsub : Finset.univ.filter (fun x ↦ f₁ x ≤ f₂ a) ⊆
        Finset.univ.filter (fun x ↦ f₂ x ≤ f₂ a) := by
      intro x hx
      have hx₁ : f₁ x ≤ f₂ a := (Finset.mem_filter.mp hx).2
      have hxa : x < a := by
        by_contra hge
        have : f₁ a ≤ f₁ x := hf₁ (not_lt.mp hge)
        exact not_le_of_gt hgt (this.trans hx₁)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf₂ hxa.le⟩
    have ha_not : a ∉ Finset.univ.filter (fun x ↦ f₁ x ≤ f₂ a) := by
      simp [not_le_of_gt hgt]
    have ha_in : a ∈ Finset.univ.filter (fun x ↦ f₂ x ≤ f₂ a) := by simp
    have hlt_c : (Finset.univ.filter (fun x ↦ f₁ x ≤ f₂ a)).card <
        (Finset.univ.filter (fun x ↦ f₂ x ≤ f₂ a)).card :=
      Finset.card_lt_card ⟨hsub, fun hrev ↦ ha_not (hrev ha_in)⟩
    exact absurd (hle_card (f₂ a)) (ne_of_lt hlt_c)

private lemma IsGreedyBFSOrder.child_fiber_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {r : V} {e : Fin (Fintype.card V) ≃ V} (he : T.IsGreedyBFSOrder r e)
    (k : Fin (Fintype.card V)) :
    (Finset.univ.filter (fun i : {i : Fin (Fintype.card V) // 0 < i.val} ↦
      let hT := he.choose
      e.symm (hT.treeParent r (e i.1)) = k)).card =
      if k.val = 0 then T.degree (e k) else T.degree (e k) - 1 := by
  classical
  let hT := he.choose
  obtain ⟨he0, hpar_lt, _, _⟩ := he.choose_spec
  let children : Finset V := (T.neighborFinset (e k)).filter (fun w ↦ T.IsTreeParent r (e k) w)
  have hbij : (Finset.univ.filter (fun i : {i : Fin (Fintype.card V) // 0 < i.val} ↦
      e.symm (hT.treeParent r (e i.1)) = k)).card = children.card := by
    refine Finset.card_bij (fun i _ ↦ e i.1) ?_ ?_ ?_
    · intro i hi
      have hpk : hT.treeParent r (e i.1) = e k := by
        have := congrArg e (Finset.mem_filter.mp hi).2
        simpa using this
      have hi_ne_r : e i.1 ≠ r := fun h ↦ by
        have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt i.1.isLt
        have : i.1 = ⟨0, hpos⟩ := e.injective (h.trans (he0 hpos).symm)
        exact Nat.ne_of_gt i.2 (congrArg Fin.val this)
      have hpar : T.IsTreeParent r (e k) (e i.1) := hpk ▸ hT.isTreeParent_treeParent hi_ne_r
      exact Finset.mem_filter.mpr ⟨(T.mem_neighborFinset _ _).mpr hpar.1, hpar⟩
    · intro i₁ _ i₂ _ heq
      exact Subtype.ext (e.injective heq)
    · intro w hw
      obtain ⟨_, hpar⟩ := Finset.mem_filter.mp hw
      have hwr : w ≠ r := fun h ↦ by subst h; rw [IsTreeParent, dist_self] at hpar; omega
      have hpos_idx : 0 < (e.symm w).val := by
        by_contra h0
        have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt (e.symm w).isLt
        have : e.symm w = ⟨0, hpos⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
        exact hwr ((e.apply_symm_apply w).symm.trans (congrArg e this |>.trans (he0 hpos)))
      refine ⟨⟨e.symm w, hpos_idx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        e.apply_symm_apply w⟩
      simp only [Equiv.apply_symm_apply]
      exact (congrArg e.symm (hT.eq_treeParent_of_isTreeParent hpar)).symm.trans
        (e.symm_apply_apply k)
  rw [hbij]
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte]
    have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt k.isLt
    have hkeq : e k = r := by
      have : k = ⟨0, hpos⟩ := Fin.ext hk0
      rw [this, he0 hpos]
    have hall : children = T.neighborFinset (e k) := by
      ext w
      simp only [children, Finset.mem_filter, T.mem_neighborFinset, and_iff_left_iff_imp]
      intro hadj
      rw [hkeq] at hadj ⊢
      exact ⟨hadj, by rw [dist_self, zero_add, T.dist_eq_one_iff_adj.mpr hadj]⟩
    rw [hall, T.card_neighborFinset_eq_degree]
  · simp only [hk0, ↓reduceIte]
    have hk_ne_r : e k ≠ r := fun h ↦ by
      have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt k.isLt
      have : k = ⟨0, hpos⟩ := e.injective (h.trans (he0 hpos).symm)
      exact hk0 (congrArg Fin.val this)
    let pk := hT.treeParent r (e k)
    have hpk_par : T.IsTreeParent r pk (e k) := hT.isTreeParent_treeParent hk_ne_r
    have hall : children = (T.neighborFinset (e k)).erase pk := by
      ext w
      simp only [children, Finset.mem_filter, Finset.mem_erase, T.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, hpar⟩
        refine ⟨fun hwpk ↦ ?_, hadj⟩
        rw [hwpk] at hpar
        have := hpk_par.2; have := hpar.2; omega
      · rintro ⟨hne_pk, hadj⟩
        refine ⟨hadj, ?_⟩
        rcases (hT.adj_iff_isTreeParent_or r (e k) w).mp hadj with h1 | h2
        · exact h1
        · exact (hne_pk (hT.eq_treeParent_of_isTreeParent h2)).elim
    have hpk_mem : pk ∈ T.neighborFinset (e k) := (T.mem_neighborFinset _ _).mpr hpk_par.1.symm
    have hcard_er := Finset.card_erase_add_one hpk_mem
    rw [hall, ← T.card_neighborFinset_eq_degree]
    omega

/-- **Canonical Uniqueness of Greedy Trees**: any two greedy trees `(T₁, r₁)` and `(T₂, r₂)` with
`T₁.degreeMultiset = T₂.degreeMultiset` admit a root-preserving graph isomorphism `φ : T₁ ≃g T₂`
with `φ r₁ = r₂` (and hence have identical Wiener index). -/
theorem IsGreedyTree.nonempty_rooted_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {r₁ : V₁} {r₂ : V₂}
    (h₁ : T₁.IsGreedyTree r₁) (h₂ : T₂.IsGreedyTree r₂)
    (hdm : T₁.degreeMultiset = T₂.degreeMultiset) :
    ∃ φ : T₁ ≃g T₂, φ r₁ = r₂ := by
  classical
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  let hT₁ := he₁.choose
  let hT₂ := he₂.choose
  obtain ⟨he₁_0, hpar₁_lt, hpar₁_mono, hdeg₁_anti⟩ := he₁.choose_spec
  obtain ⟨he₂_0, hpar₂_lt, hpar₂_mono, hdeg₂_anti⟩ := he₂.choose_spec
  have hcard : Fintype.card V₁ = Fintype.card V₂ := by
    rw [← T₁.card_degreeMultiset, ← T₂.card_degreeMultiset, hdm]
  let castE : Fin (Fintype.card V₁) ≃ Fin (Fintype.card V₂) := finCongr hcard
  have hdeg_eq : (fun i : Fin (Fintype.card V₁) ↦ T₁.degree (e₁ i)) =
      (fun i : Fin (Fintype.card V₁) ↦ T₂.degree (e₂ (castE i))) := by
    refine antitone_eq_of_multiset_map_eq hdeg₁_anti
      (fun a b hab ↦ hdeg₂_anti (by simpa [castE] using hab)) ?_
    have hm₁ : Finset.univ.val.map (fun i ↦ T₁.degree (e₁ i)) = T₁.degreeMultiset := by
      rw [T₁.degreeMultiset_eq_map]
      have huniv : (Finset.univ : Finset V₁).val = Finset.univ.val.map e₁ :=
        congrArg Finset.val (Finset.map_univ_equiv e₁).symm
      rw [huniv, Multiset.map_map]; rfl
    have hm₂ : Finset.univ.val.map (fun i ↦ T₂.degree (e₂ (castE i))) = T₂.degreeMultiset := by
      rw [T₂.degreeMultiset_eq_map]
      have huniv : (Finset.univ : Finset V₂).val = Finset.univ.val.map (castE.trans e₂) :=
        congrArg Finset.val (Finset.map_univ_equiv (castE.trans e₂)).symm
      rw [huniv, Multiset.map_map]; rfl
    rw [hm₁, hm₂, hdm]
  let P₁ : {i : Fin (Fintype.card V₁) // 0 < i.val} → Fin (Fintype.card V₁) :=
    fun i ↦ e₁.symm (hT₁.treeParent r₁ (e₁ i.1))
  let P₂ : {i : Fin (Fintype.card V₁) // 0 < i.val} → Fin (Fintype.card V₁) :=
    fun i ↦ castE.symm (e₂.symm (hT₂.treeParent r₂ (e₂ (castE i.1))))
  have hP_eq : P₁ = P₂ := by
    refine monotone_eq_of_fiber_card_eq
      (fun a b hab ↦ hpar₁_mono a.1 b.1 a.2 hab)
      (fun a b hab ↦ by
        have h := hpar₂_mono (castE a.1) (castE b.1) (by simpa [castE] using a.2)
          (by simpa [castE] using hab)
        simpa [P₂, castE] using h) fun k ↦ ?_
    have hf₁ := he₁.child_fiber_card k
    have hf₂ := he₂.child_fiber_card (castE k)
    have hbij₂ : (Finset.univ.filter (fun i : {i : Fin (Fintype.card V₁) // 0 < i.val} ↦
        P₂ i = k)).card =
        (Finset.univ.filter (fun j : {j : Fin (Fintype.card V₂) // 0 < j.val} ↦
          e₂.symm (hT₂.treeParent r₂ (e₂ j.1)) = castE k)).card := by
      refine Finset.card_bij (fun i _ ↦ ⟨castE i.1, by simpa [castE] using i.2⟩) ?_ ?_ ?_
      · intro i hi
        have hp := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := congrArg castE hp; simpa [P₂] using this⟩
      · intro i₁ _ i₂ _ heq
        exact Subtype.ext (castE.injective (congrArg Subtype.val heq))
      · intro j hj
        refine ⟨⟨castE.symm j.1, by simpa [castE] using j.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext (castE.apply_symm_apply j.1)⟩
        have hp := (Finset.mem_filter.mp hj).2
        simp [P₂, hp]
    rw [hf₁, hbij₂, hf₂]
    have hdk : T₁.degree (e₁ k) = T₂.degree (e₂ (castE k)) := congrFun hdeg_eq k
    have hk_val : (castE k).val = k.val := rfl
    rw [hk_val, hdk]
  let φ_eqv : V₁ ≃ V₂ := (e₁.symm.trans castE).trans e₂
  have hφ_root : φ_eqv r₁ = r₂ := by
    have hpos₁ : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨r₁⟩
    have hpos₂ : 0 < Fintype.card V₂ := hcard ▸ hpos₁
    have hr₁_idx : e₁.symm r₁ = ⟨0, hpos₁⟩ := e₁.symm_apply_eq.mpr (he₁_0 hpos₁).symm
    simp [φ_eqv, hr₁_idx, castE, he₂_0 hpos₂]
  have hpar_iff : ∀ u v : V₁, T₁.IsTreeParent r₁ u v ↔ T₂.IsTreeParent r₂ (φ_eqv u) (φ_eqv v) := by
    intro u v
    by_cases hvr : v = r₁
    · subst hvr
      rw [hφ_root]
      exact ⟨fun h ↦ by rw [IsTreeParent, dist_self] at h; omega,
        fun h ↦ by rw [IsTreeParent, dist_self] at h; omega⟩
    · have hv_pos : 0 < (e₁.symm v).val := by
        by_contra h0
        have hpos₁ : 0 < Fintype.card V₁ := Nat.zero_lt_of_lt (e₁.symm v).isLt
        have : e₁.symm v = ⟨0, hpos₁⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
        exact hvr ((e₁.apply_symm_apply v).symm.trans (congrArg e₁ this |>.trans (he₁_0 hpos₁)))
      have hφv_ne_r₂ : φ_eqv v ≠ r₂ := fun h ↦ hvr (φ_eqv.injective (h.trans hφ_root.symm))
      have hp_step := congrFun hP_eq ⟨e₁.symm v, hv_pos⟩
      dsimp only [P₁, P₂] at hp_step
      rw [e₁.apply_symm_apply] at hp_step
      have htree_p : φ_eqv (hT₁.treeParent r₁ v) = hT₂.treeParent r₂ (φ_eqv v) := by
        have := congrArg (fun idx ↦ e₂ (castE idx)) hp_step
        simpa [φ_eqv] using this
      constructor
      · intro hp₁
        have hu_eq : u = hT₁.treeParent r₁ v := hT₁.eq_treeParent_of_isTreeParent hp₁
        rw [hu_eq, htree_p]
        exact hT₂.isTreeParent_treeParent hφv_ne_r₂
      · intro hp₂
        have hu_eq₂ : φ_eqv u = hT₂.treeParent r₂ (φ_eqv v) :=
          hT₂.eq_treeParent_of_isTreeParent hp₂
        rw [← htree_p] at hu_eq₂
        rw [φ_eqv.injective hu_eq₂]
        exact hT₁.isTreeParent_treeParent hvr
  refine ⟨⟨φ_eqv, fun {u v} ↦ ?_⟩, hφ_root⟩
  rw [hT₁.adj_iff_isTreeParent_or r₁ u v, hT₂.adj_iff_isTreeParent_or r₂ (φ_eqv u) (φ_eqv v),
    hpar_iff u v, hpar_iff v u]

/-- Any two rooted greedy trees with the same `degreeMultiset` have equal `wienerIndex`. -/
theorem IsGreedyTree.wienerIndex_eq_of_degreeMultiset_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {r₁ : V₁} {r₂ : V₂}
    (h₁ : T₁.IsGreedyTree r₁) (h₂ : T₂.IsGreedyTree r₂)
    (hdm : T₁.degreeMultiset = T₂.degreeMultiset) :
    T₁.wienerIndex = T₂.wienerIndex := by
  obtain ⟨φ, _⟩ := h₁.nonempty_rooted_iso h₂ hdm
  exact φ.wienerIndex_eq

end GreedyBFS

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 4`: `starGraph (0 : Fin 4)` is a greedy
tree rooted at `0`. -/
theorem isGreedyTree_starGraph_fin4 : (starGraph (0 : Fin 4)).IsGreedyTree 0 := by
  classical
  let G := starGraph (0 : Fin 4)
  have hT : G.IsTree := isTree_starGraph 0
  let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  have hpar0 : ∀ x : Fin 4, x ≠ 0 → G.IsTreeParent 0 0 x := fun x hx ↦ by
    have hadj : G.Adj 0 x := ⟨hx.symm, Or.inl rfl⟩
    exact ⟨hadj, by rw [dist_self, zero_add, G.dist_eq_one_iff_adj.mpr hadj]⟩
  have hdeg_leaf : ∀ x : Fin 4, x ≠ 0 → G.degree x = 1 := fun x hx ↦ by
    have hset : G.neighborFinset x = {0} := by
      ext w
      simp only [G.mem_neighborFinset, Finset.mem_singleton, G, starGraph_adj]
      exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hx, fun hw ↦ by subst hw; exact ⟨hx, Or.inr rfl⟩⟩
    rw [← G.card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have hdeg0 : G.degree 0 = 3 := by
    have hset : G.neighborFinset 0 = {1, 2, 3} := by
      ext w; fin_cases w <;> simp [G.mem_neighborFinset, G, starGraph_adj]
    rw [← G.card_neighborFinset_eq_degree, hset]; decide
  refine ⟨e, hT, fun _ ↦ rfl, fun i hi ↦ ?_, fun i _ hi _ ↦ ?_, fun i j hij ↦ ?_⟩
  · have hi_ne : e i ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e] at hv; omega
    rw [(hT.eq_treeParent_of_isTreeParent (hpar0 (e i) hi_ne)).symm]
    exact hi
  · have hi_ne : e i ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e] at hv; omega
    rw [(hT.eq_treeParent_of_isTreeParent (hpar0 (e i) hi_ne)).symm]
    exact Fin.zero_le _
  · dsimp only
    suffices h : G.degree (e j) ≤ G.degree (e i) by convert h
    by_cases hi0 : i.val = 0
    · have hei : e i = 0 := Fin.ext hi0
      rw [hei, hdeg0]
      by_cases hj0 : (e j) = 0
      · rw [hj0, hdeg0]
      · rw [hdeg_leaf (e j) hj0]; omega
    · have hei : e i ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
      have hej : e j ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h; have := Fin.le_def.mp hij; dsimp [e] at hv; omega
      rw [hdeg_leaf (e j) hej, hdeg_leaf (e i) hei]

/-- Concrete `[Nontrivial]` witness exercising `IsTreeSuccessor`, `IsTreeChild`, and
`AreTreeSiblings` on `starGraph (0 : Fin 4)`. -/
theorem starGraph_fin4_hierarchy_witness :
    (starGraph (0 : Fin 4)).IsTreeSuccessor 0 1 0 ∧
      (starGraph (0 : Fin 4)).IsTreeChild 0 1 0 ∧
      (starGraph (0 : Fin 4)).AreTreeSiblings 0 1 2 := by
  have hadj01 : (starGraph (0 : Fin 4)).Adj 0 1 := by simp [starGraph_adj]
  have hadj02 : (starGraph (0 : Fin 4)).Adj 0 2 := by simp [starGraph_adj]
  have hp1 : (starGraph (0 : Fin 4)).IsTreeParent 0 0 1 :=
    ⟨hadj01, by rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr hadj01]⟩
  have hp2 : (starGraph (0 : Fin 4)).IsTreeParent 0 0 2 :=
    ⟨hadj02, by rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr hadj02]⟩
  exact ⟨⟨by decide, isTreeParent_imp_isTreeAncestor hp1⟩, hp1, ⟨by decide, 0, hp1, hp2⟩⟩

end SimpleGraph
