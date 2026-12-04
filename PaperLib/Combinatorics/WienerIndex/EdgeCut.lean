module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Wiener Index, Zelinka–Jordan Edge Differences, Tree Edge Cuts, and Centroids

This module develops the foundational distance-sum and Wiener-index theory of finite simple graphs
and trees on canonical `SimpleGraph V` carriers: vertex distance sums (`SimpleGraph.distSum`),
the Wiener index (`SimpleGraph.wienerIndex`), Zelinka–Jordan adjacent transmission differences,
Wiener's edge-cut product formula via `SimpleGraph.edgeSide`, the Jordan–Zelinka unicentroid /
adjacent-bicentroid theorem, and sharp star extremal bounds over all trees of a fixed order.

## Main declarations

* **Vertex distance sums and Wiener index**: `SimpleGraph.distSum`,
  `SimpleGraph.wienerDoubleSum`, `SimpleGraph.wienerIndex`,
  `SimpleGraph.even_wienerDoubleSum`, `SimpleGraph.two_mul_wienerIndex`,
  `SimpleGraph.wienerIndex_le_wienerIndex_iff`, `SimpleGraph.wienerIndex_lt_wienerIndex_iff`,
  `SimpleGraph.Iso.distSum_eq`, `SimpleGraph.Iso.wienerIndex_eq`, `SimpleGraph.wienerIndex_top`.
* **Tree bridge-side distances & Zelinka–Jordan formula**:
  `SimpleGraph.IsAcyclic.length_eq_dist_of_isPath`,
  `SimpleGraph.isTree_of_connected_of_card_edgeFinset`,
  `SimpleGraph.IsTree.disjoint_edgeSide`,
  `SimpleGraph.IsTree.edgeSide_union_edgeSide`,
  `SimpleGraph.IsTree.card_edgeSide_add_card_edgeSide`,
  `SimpleGraph.IsTree.dist_eq_add_one_of_mem_edgeSide`,
  `SimpleGraph.IsTree.mem_edgeSide_iff_dist_lt`,
  `SimpleGraph.IsTree.distSum_add_card_edgeSide`.
* **Wiener's edge-cut formula**: `SimpleGraph.edgeCutProd`, `SimpleGraph.edgeCutProd_mk`,
  `SimpleGraph.IsTree.wienerDoubleSum_eq_two_mul_sum_edgeFinset`,
  `SimpleGraph.IsTree.wienerIndex_eq_sum_edgeFinset`.
* **Tree centroids & star lower bound**: `SimpleGraph.IsTreeCentroid`,
  `SimpleGraph.exists_isTreeCentroid`,
  `SimpleGraph.IsTree.isTreeCentroid_iff_forall_adj_card_edgeSide_le`,
  `SimpleGraph.IsTree.adj_and_card_edgeSide_eq_of_isTreeCentroid_ne`,
  `SimpleGraph.IsTree.card_sub_one_sq_le_wienerIndex`,
  `SimpleGraph.wienerIndex_starGraph`, `SimpleGraph.wienerIndex_starGraph_lt_pathGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

section GeneralGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The vertex distance sum `g_G(v) = ∑ u, d_G(v, u)` of a vertex `v` in a finite simple graph
`G`. -/
noncomputable def distSum (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ u : V, G.dist v u

/-- Explicit unfolding of `SimpleGraph.distSum`. -/
theorem distSum_def (G : SimpleGraph V) (v : V) :
    G.distSum v = ∑ u : V, G.dist v u := rfl

/-- Twice the Wiener index of `G`, defined as the ordered-pair distance sum
`∑ v, ∑ u, d_G(v, u)`. -/
noncomputable def wienerDoubleSum (G : SimpleGraph V) : ℕ :=
  ∑ v : V, G.distSum v

/-- Explicit unfolding of `SimpleGraph.wienerDoubleSum`. -/
theorem wienerDoubleSum_def (G : SimpleGraph V) :
    G.wienerDoubleSum = ∑ v : V, G.distSum v := rfl

/-- The *Wiener index* `σ(G) = (1 / 2) ∑ v, g_G(v)` of a finite simple graph `G`, equal to the sum
of shortest-path distances over all unordered pairs of vertices. -/
noncomputable def wienerIndex (G : SimpleGraph V) : ℕ :=
  G.wienerDoubleSum / 2

/-- Explicit unfolding of `SimpleGraph.wienerIndex`. -/
theorem wienerIndex_def (G : SimpleGraph V) :
    G.wienerIndex = G.wienerDoubleSum / 2 := rfl

@[simp]
theorem distSum_bot (v : V) : (⊥ : SimpleGraph V).distSum v = 0 := by
  simp [distSum]

@[simp]
theorem wienerDoubleSum_bot : (⊥ : SimpleGraph V).wienerDoubleSum = 0 := by
  simp [wienerDoubleSum]

@[simp]
theorem wienerIndex_bot : (⊥ : SimpleGraph V).wienerIndex = 0 := by
  simp [wienerIndex]

private lemma sum_symm_zero_diag_fin (n : ℕ) (f : Fin n → Fin n → ℕ)
    (hdiag : ∀ i, f i i = 0) (hsymm : ∀ i j, f i j = f j i) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  have hrow : ∀ i : Fin n, ∑ j : Fin n, f i j =
      (∑ j ∈ Finset.univ.filter (· < i), f i j) +
        ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    intro i
    have huniv : (Finset.univ : Finset (Fin n)) =
        insert i (Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hi_not : i ∉ Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by simp
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert hi_not, hdiag i, zero_add, Finset.sum_union hdisj]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm j i]
  rw [hswap, two_mul]

/-- The ordered-pair distance sum `G.wienerDoubleSum` is always even. -/
theorem even_wienerDoubleSum (G : SimpleGraph V) : Even G.wienerDoubleSum := by
  let e := Fintype.equivFin V
  have hre : G.wienerDoubleSum =
      ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), G.dist (e.symm i) (e.symm j) := by
    simp only [wienerDoubleSum, distSum]
    refine Fintype.sum_equiv e _ _ fun v ↦ ?_
    exact Fintype.sum_equiv e _ _ fun u ↦ by simp
  rw [hre, sum_symm_zero_diag_fin _ _ (fun _ ↦ G.dist_self) (fun _ _ ↦ G.dist_comm)]
  exact even_two_mul _

/-- Twice `G.wienerIndex` equals `G.wienerDoubleSum` without truncation loss. -/
theorem two_mul_wienerIndex (G : SimpleGraph V) :
    2 * G.wienerIndex = G.wienerDoubleSum := by
  obtain ⟨k, hk⟩ := G.even_wienerDoubleSum
  rw [wienerIndex, hk]
  omega

/-- Non-strict comparison of Wiener indices is equivalent to comparison of ordered-pair distance
sums. -/
theorem wienerIndex_le_wienerIndex_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.wienerIndex ≤ H.wienerIndex ↔ G.wienerDoubleSum ≤ H.wienerDoubleSum := by
  rw [← G.two_mul_wienerIndex, ← H.two_mul_wienerIndex]
  omega

/-- Strict comparison of Wiener indices is equivalent to strict comparison of ordered-pair distance
sums. -/
theorem wienerIndex_lt_wienerIndex_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.wienerIndex < H.wienerIndex ↔ G.wienerDoubleSum < H.wienerDoubleSum := by
  rw [← G.two_mul_wienerIndex, ← H.two_mul_wienerIndex]
  omega

/-- Graph isomorphisms preserve vertex distance sums. -/
theorem Iso.distSum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    H.distSum (e v) = G.distSum v := by
  simp only [distSum]
  exact (Fintype.sum_equiv e (fun u ↦ G.dist v u) (fun w ↦ H.dist (e v) w)
    fun u ↦ (e.dist_eq v u).symm).symm

/-- Graph isomorphisms preserve `wienerDoubleSum`. -/
theorem Iso.wienerDoubleSum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.wienerDoubleSum = H.wienerDoubleSum := by
  simp only [wienerDoubleSum]
  exact Fintype.sum_equiv e (fun v ↦ G.distSum v) (fun w ↦ H.distSum w)
    fun v ↦ (e.distSum_eq v).symm

/-- Graph isomorphisms preserve the Wiener index. -/
theorem Iso.wienerIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.wienerIndex = H.wienerIndex := by
  rw [wienerIndex, wienerIndex, e.wienerDoubleSum_eq]

/-- Every vertex in the complete graph `⊤` has distance sum `Fintype.card V - 1`. -/
theorem distSum_top (v : V) : (⊤ : SimpleGraph V).distSum v = Fintype.card V - 1 := by
  classical
  have hsplit : (Finset.univ : Finset V) = insert v (Finset.univ.erase v) :=
    (Finset.insert_erase (Finset.mem_univ v)).symm
  rw [distSum, hsplit, Finset.sum_insert (Finset.notMem_erase v Finset.univ), dist_self, zero_add]
  have hon : ∀ u ∈ Finset.univ.erase v, (⊤ : SimpleGraph V).dist v u = 1 := fun u hu ↦
    dist_top_of_ne (Finset.ne_of_mem_erase hu).symm
  rw [Finset.sum_congr rfl hon, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- The Wiener index of the complete graph `⊤` on `V` is `|V| * (|V| - 1) / 2`. -/
theorem wienerIndex_top :
    (⊤ : SimpleGraph V).wienerIndex = Fintype.card V * (Fintype.card V - 1) / 2 := by
  simp [wienerIndex, wienerDoubleSum, distSum_top]

end GeneralGraph

section PathDistance

/-- In an acyclic graph, the length of any simple path equals the graph distance between its
endpoints. -/
theorem IsAcyclic.length_eq_dist_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq_path, hq_len⟩ := p.reachable.exists_path_of_dist
  have hpq : p = q := Subtype.ext_iff.mp ((hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq_path⟩)
  exact hpq ▸ hq_len

end PathDistance

section TreeEdgeCut

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- A finite connected simple graph `G` satisfying `G.edgeFinset.card + 1 = Fintype.card V` is a
tree. -/
theorem isTree_of_connected_of_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hedges : G.edgeFinset.card + 1 = Fintype.card V) : G.IsTree := by
  obtain ⟨F, -, hFmax⟩ := exists_maximal_isAcyclic_of_le_isAcyclic (G := G)
    (H := ⊥) bot_le isAcyclic_bot
  have hFG : F ≤ G := hFmax.prop.1
  have hFtree : F.IsTree := (hconn.maximal_le_isAcyclic_iff_isTree hFG).mp hFmax
  let _ : DecidableRel F.Adj := Classical.decRel F.Adj
  have hFcard : F.edgeFinset.card + 1 = Fintype.card V := hFtree.card_edgeFinset
  have heq_edges : F.edgeFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_mono hFG) (by omega)
  have hFG_eq : F = G := by
    ext u v
    have hmem : s(u, v) ∈ F.edgeFinset ↔ s(u, v) ∈ G.edgeFinset := by rw [heq_edges]
    simpa [mem_edgeFinset] using hmem
  exact hFG_eq ▸ hFtree

/-- Deleting an edge `s(u, v)` of a finite tree partitions `V` into the two disjoint sides
`T.edgeSide u v` and `T.edgeSide v u`. -/
theorem IsTree.disjoint_edgeSide (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    Disjoint (T.edgeSide u v) (T.edgeSide v u) :=
  (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj).disjoint_edgeSide

/-- In a finite tree, `T.edgeSide u v ∪ T.edgeSide v u = Finset.univ` for any pair `(u, v)`. -/
theorem IsTree.edgeSide_union_edgeSide [DecidableEq V] (hT : T.IsTree) (u v : V) :
    T.edgeSide u v ∪ T.edgeSide v u = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  exact (hT.connected.preconnected u x).mem_edgeSide_or_mem_edgeSide

/-- In a finite tree, the cardinalities of the two sides of an edge sum to `Fintype.card V`. -/
theorem IsTree.card_edgeSide_add_card_edgeSide (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (T.edgeSide u v).card + (T.edgeSide v u).card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (hT.disjoint_edgeSide hadj),
    hT.edgeSide_union_edgeSide u v, Finset.card_univ]

/-- If `x ∈ T.edgeSide u v` for an edge `u ~ v` of a tree `T`, then `T.dist v x = T.dist u x + 1`
because the unique geodesic from `v` to `x` begins with the step `v → u`. -/
theorem IsTree.dist_eq_add_one_of_mem_edgeSide (hT : T.IsTree) {u v x : V} (hadj : T.Adj u v)
    (hx : x ∈ T.edgeSide u v) : T.dist v x = T.dist u x + 1 := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist u x
  have hv_not_mem : v ∉ p.support := by
    intro hv
    have hsub : (p.takeUntil v hv).IsPath := hp_path.takeUntil hv
    have hstep : Walk.IsPath (Walk.cons hadj Walk.nil) := by
      simp [Walk.isPath_def, hadj.ne]
    have heq : p.takeUntil v hv = Walk.cons hadj Walk.nil :=
      Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path u v).elim ⟨_, hsub⟩ ⟨_, hstep⟩)
    have hedge : s(u, v) ∈ p.edges :=
      p.edges_takeUntil_subset_edges hv (by simp [heq])
    have hx_not : x ∉ T.edgeSide u v :=
      (hp_path.mem_edges_iff_notMem_edgeSide hT.isAcyclic (self_mem_edgeSide T u v)).mp hedge
    exact hx_not hx
  have hcons_path : (Walk.cons hadj.symm p).IsPath :=
    Walk.IsPath.cons hp_path hv_not_mem
  rw [← hT.isAcyclic.length_eq_dist_of_isPath hcons_path, Walk.length_cons, hp_len]

/-- In a tree `T` with edge `u ~ v`, a vertex `x` lies in `T.edgeSide u v` if and only if `x` is
strictly closer to `u` than to `v`. -/
theorem IsTree.mem_edgeSide_iff_dist_lt (hT : T.IsTree) {u v x : V} (hadj : T.Adj u v) :
    x ∈ T.edgeSide u v ↔ T.dist u x < T.dist v x := by
  refine ⟨fun hx ↦ ?_, fun hlt ↦ ?_⟩
  · rw [hT.dist_eq_add_one_of_mem_edgeSide hadj hx]
    omega
  · rcases (hT.connected.preconnected u x).mem_edgeSide_or_mem_edgeSide (v := v) with hx | hx
    · exact hx
    · have hrev := hT.dist_eq_add_one_of_mem_edgeSide hadj.symm hx
      omega

/-- **Zelinka–Jordan adjacent transmission identity**: for any adjacent vertices `u ~ v` in a
finite tree `T`, `g_T(u) + |V_u| = g_T(v) + |V_v|`. -/
theorem IsTree.distSum_add_card_edgeSide (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    T.distSum u + (T.edgeSide u v).card = T.distSum v + (T.edgeSide v u).card := by
  classical
  have huniv := (hT.edgeSide_union_edgeSide u v).symm
  have hdisj := hT.disjoint_edgeSide hadj
  have hsum_u : T.distSum u =
      (∑ x ∈ T.edgeSide u v, T.dist u x) + ∑ x ∈ T.edgeSide v u, (T.dist v x + 1) := by
    rw [distSum, huniv, Finset.sum_union hdisj]
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ hT.dist_eq_add_one_of_mem_edgeSide hadj.symm hx
  have hsum_v : T.distSum v =
      (∑ x ∈ T.edgeSide u v, (T.dist u x + 1)) + ∑ x ∈ T.edgeSide v u, T.dist v x := by
    rw [distSum, huniv, Finset.sum_union hdisj]
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ hT.dist_eq_add_one_of_mem_edgeSide hadj hx
  rw [hsum_u, hsum_v, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  omega

/-- Signed form of the Zelinka–Jordan adjacent transmission difference:
`g_T(v) - g_T(u) = |V_u| - |V_v|`. -/
theorem IsTree.distSum_sub_distSum_eq (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (T.distSum v : ℤ) - T.distSum u = (T.edgeSide u v).card - (T.edgeSide v u).card := by
  have h := hT.distSum_add_card_edgeSide hadj
  omega

/-- The product `|V_u| * |V_v|` of the cardinalities of the two sides of an unordered pair
`e = s(u, v)` in a finite simple graph `G`. -/
noncomputable def edgeCutProd (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ (G.edgeSide u v).card * (G.edgeSide v u).card,
    fun _ _ ↦ Nat.mul_comm _ _⟩ e

/-- Explicit evaluation of `SimpleGraph.edgeCutProd` on `s(u, v)`. -/
@[simp]
theorem edgeCutProd_mk (G : SimpleGraph V) (u v : V) :
    G.edgeCutProd s(u, v) = (G.edgeSide u v).card * (G.edgeSide v u).card := rfl

private lemma IsTree.dist_eq_sum_edgeFinset_ite [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) (x y : V) :
    T.dist x y =
      ∑ e ∈ T.edgeFinset,
        if e ∈ (hT.connected.exists_path_of_dist x y).choose.edges then 1 else 0 := by
  set p := (hT.connected.exists_path_of_dist x y).choose
  have hp_spec := (hT.connected.exists_path_of_dist x y).choose_spec
  have hp_path : p.IsPath := hp_spec.1
  have hp_len : p.length = T.dist x y := hp_spec.2
  rw [Finset.sum_boole, Nat.cast_id]
  have hfilt : T.edgeFinset.filter (fun e ↦ e ∈ p.edges) = p.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, mem_edgeFinset, List.mem_toFinset, and_iff_right_iff_imp]
    exact fun he ↦ p.edges_subset_edgeSet he
  rw [hfilt, List.toFinset_card_of_nodup hp_path.isTrail.edges_nodup, Walk.length_edges, hp_len]

private lemma IsTree.sum_pairs_mem_path_edges [DecidableEq V]
    (hT : T.IsTree) {a b : V} (hab : T.Adj a b) :
    (∑ x : V, ∑ y : V,
      if s(a, b) ∈ (hT.connected.exists_path_of_dist x y).choose.edges then 1 else 0) =
      2 * T.edgeCutProd s(a, b) := by
  have huniv := (hT.edgeSide_union_edgeSide a b).symm
  have hdisj := hT.disjoint_edgeSide hab
  have hrow_a : ∀ x ∈ T.edgeSide a b,
      (∑ y : V, if s(a, b) ∈ (hT.connected.exists_path_of_dist x y).choose.edges then 1 else 0) =
        (T.edgeSide b a).card := by
    intro x hx
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    have hp := ((hT.connected.exists_path_of_dist x y).choose_spec).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic hx]
    refine ⟨fun hnot ↦ ?_, fun hy hya ↦ Finset.disjoint_left.mp hdisj hya hy⟩
    exact ((hT.connected.preconnected a y).mem_edgeSide_or_mem_edgeSide).resolve_left hnot
  have hrow_b : ∀ x ∈ T.edgeSide b a,
      (∑ y : V, if s(a, b) ∈ (hT.connected.exists_path_of_dist x y).choose.edges then 1 else 0) =
        (T.edgeSide a b).card := by
    intro x hx
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    have hp := ((hT.connected.exists_path_of_dist x y).choose_spec).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Sym2.eq_swap, hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic hx]
    refine ⟨fun hnot ↦ ?_, fun hy hyb ↦ Finset.disjoint_left.mp hdisj hy hyb⟩
    exact ((hT.connected.preconnected b y).mem_edgeSide_or_mem_edgeSide).resolve_left hnot
  nth_rw 1 [huniv]
  rw [Finset.sum_union hdisj, Finset.sum_congr rfl hrow_a, Finset.sum_congr rfl hrow_b,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, edgeCutProd_mk]
  ring

/-- **Wiener's double-sum edge-cut identity**: for any finite tree `T`,
`∑ x, ∑ y, d_T(x, y) = 2 * ∑ e ∈ T.edgeFinset, T.edgeCutProd e`. -/
theorem IsTree.wienerDoubleSum_eq_two_mul_sum_edgeFinset [DecidableRel T.Adj] (hT : T.IsTree) :
    T.wienerDoubleSum = 2 * ∑ e ∈ T.edgeFinset, T.edgeCutProd e := by
  let _ : DecidableEq V := Classical.decEq V
  have hconv : T.wienerDoubleSum =
      ∑ e ∈ T.edgeFinset, ∑ x : V, ∑ y : V,
        if e ∈ (hT.connected.exists_path_of_dist x y).choose.edges then 1 else 0 := by
    have hstep1 : T.wienerDoubleSum =
        ∑ x : V, ∑ y : V, ∑ e ∈ T.edgeFinset,
          if e ∈ (hT.connected.exists_path_of_dist x y).choose.edges then 1 else 0 := by
      rw [wienerDoubleSum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [distSum]
      exact Finset.sum_congr rfl fun y _ ↦ hT.dist_eq_sum_edgeFinset_ite x y
    rw [hstep1]
    have hstep2 : ∀ x : V,
        (∑ y : V, ∑ e ∈ T.edgeFinset,
          if e ∈ (hT.connected.exists_path_of_dist x y).choose.edges then 1 else 0) =
        ∑ e ∈ T.edgeFinset, ∑ y : V,
          if e ∈ (hT.connected.exists_path_of_dist x y).choose.edges then 1 else 0 :=
      fun _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl fun x _ ↦ hstep2 x, Finset.sum_comm]
  rw [hconv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    exact hT.sum_pairs_mem_path_edges (mem_edgeFinset.mp he)

/-- **Wiener's edge-cut formula (1947)**: the Wiener index of any finite tree `T` equals the sum of
`|V_u| * |V_v|` over all edges `e = s(u, v) ∈ T.edgeFinset`. -/
theorem IsTree.wienerIndex_eq_sum_edgeFinset [DecidableRel T.Adj] (hT : T.IsTree) :
    T.wienerIndex = ∑ e ∈ T.edgeFinset, T.edgeCutProd e := by
  have h := hT.wienerDoubleSum_eq_two_mul_sum_edgeFinset
  have h2 := T.two_mul_wienerIndex
  omega

end TreeEdgeCut

section CentroidsAndStarBound

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- A vertex `c` is a *centroid* (or distance median) of a finite simple graph `G` if `c` minimizes
the vertex distance sum `G.distSum` over `V`. -/
def IsTreeCentroid (G : SimpleGraph V) (c : V) : Prop :=
  ∀ x : V, G.distSum c ≤ G.distSum x

/-- Explicit unfolding of `SimpleGraph.IsTreeCentroid`. -/
theorem isTreeCentroid_def (G : SimpleGraph V) (c : V) :
    G.IsTreeCentroid c ↔ ∀ x : V, G.distSum c ≤ G.distSum x := Iff.rfl

/-- Every nonempty finite simple graph admits at least one centroid vertex. -/
theorem exists_isTreeCentroid [Nonempty V] (G : SimpleGraph V) :
    ∃ c : V, G.IsTreeCentroid c :=
  Finset.exists_min_image Finset.univ G.distSum Finset.univ_nonempty |> fun ⟨c, _, hc⟩ ↦
    ⟨c, fun x ↦ hc x (Finset.mem_univ x)⟩

private lemma IsTree.card_edgeSide_strict_antitone_step (hT : T.IsTree) {a b c : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hac : a ≠ c) :
    T.edgeSide c b ⊂ T.edgeSide b a := by
  classical
  have hbr_cb : T.IsBridge s(c, b) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc.symm
  have hc_in : c ∈ T.edgeSide b a := by
    have hne : s(b, c) ≠ s(b, a) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨-, hca⟩ | ⟨hba, -⟩
      · exact hac hca.symm
      · exact hab.symm.ne hba
    exact (hbc.mem_edgeSide_iff hne).mp (self_mem_edgeSide T b a)
  have hsub : T.edgeSide c b ⊆ T.edgeSide b a := by
    intro x hx
    obtain ⟨q⟩ := mem_edgeSide.mp hx
    suffices hwalk : ∀ {u v : V} (w : (T.deleteEdges {s(c, b)}).Walk u v),
        u ∈ T.edgeSide c b → u ∈ T.edgeSide b a → v ∈ T.edgeSide b a from
      hwalk q (self_mem_edgeSide T c b) hc_in
    intro u v w
    induction w with
    | nil => exact fun _ huba ↦ huba
    | @cons u m v hum rest ih =>
      intro hucb huba
      have hmcb : m ∈ T.edgeSide c b :=
        mem_edgeSide.mpr ((mem_edgeSide.mp hucb).trans hum.reachable)
      obtain ⟨hadj, _⟩ := deleteEdges_adj.mp hum
      have hne_ba : s(u, m) ≠ s(b, a) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hbr_cb.notMem_edgeSide hucb
        · exact hbr_cb.notMem_edgeSide hmcb
      exact ih hmcb ((hadj.mem_edgeSide_iff hne_ba).mp huba)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  have hb_mem : b ∈ T.edgeSide b a := self_mem_edgeSide T b a
  rw [← heq] at hb_mem
  exact hbr_cb.notMem_edgeSide hb_mem

private lemma IsTree.distSum_mono_along_walk (hT : T.IsTree) {b x : V} (p : T.Walk b x) :
    ∀ (a : V), T.Adj a b → p.IsPath → a ∉ p.support →
      (T.edgeSide b a).card ≤ (T.edgeSide a b).card →
      T.distSum a ≤ T.distSum b ∧ (b ≠ x → T.distSum b < T.distSum x) := by
  induction p with
  | nil =>
    intro a hab _ _ hle
    have hdiff := hT.distSum_add_card_edgeSide hab
    exact ⟨by omega, fun hne ↦ (hne rfl).elim⟩
  | @cons b c x hbc q ih =>
    intro a hab hp ha_not hle
    have hdiff_ab := hT.distSum_add_card_edgeSide hab
    have hssub : T.edgeSide c b ⊂ T.edgeSide b a :=
      hT.card_edgeSide_strict_antitone_step hab hbc (fun h ↦ ha_not (by simp [h]))
    have hcard_lt : (T.edgeSide c b).card < (T.edgeSide b a).card := Finset.card_lt_card hssub
    have hsum_ab := hT.card_edgeSide_add_card_edgeSide hab
    have hsum_bc := hT.card_edgeSide_add_card_edgeSide hbc
    have hlt_bc : (T.edgeSide c b).card < (T.edgeSide b c).card := by omega
    have hdiff_bc := hT.distSum_add_card_edgeSide hbc
    have hlt_distSum : T.distSum b < T.distSum c := by omega
    have hq_path : q.IsPath := hp.of_cons
    have hb_not : b ∉ q.support := (Walk.cons_isPath_iff hbc q).mp hp |>.2
    obtain ⟨_, hqx⟩ := ih b hbc hq_path hb_not hlt_bc.le
    refine ⟨by omega, fun _ ↦ ?_⟩
    by_cases hcx : c = x
    · subst hcx
      exact hlt_distSum
    · exact hlt_distSum.trans (hqx hcx)

/-- **Zelinka–Jordan centroid criterion**: in a finite tree `T`, a vertex `c` minimizes `T.distSum`
if and only if every branch `T.edgeSide w c` (`c ~ w`) has size at most `(T.edgeSide c w).card`
(equivalently, `2 * (T.edgeSide w c).card ≤ Fintype.card V`). -/
theorem IsTree.isTreeCentroid_iff_forall_adj_card_edgeSide_le (hT : T.IsTree) {c : V} :
    T.IsTreeCentroid c ↔ ∀ w : V, T.Adj c w → (T.edgeSide w c).card ≤ (T.edgeSide c w).card := by
  refine ⟨fun hc w hcw ↦ ?_, fun h x ↦ ?_⟩
  · have hle := hc w
    have hdiff := hT.distSum_add_card_edgeSide hcw
    omega
  · by_cases hcx : x = c
    · subst hcx
      exact le_rfl
    · obtain ⟨p, hp_path, _⟩ := hT.connected.exists_path_of_dist c x
      cases p with
      | nil => exact (hcx rfl).elim
      | @cons _ w _ hcw q =>
        have hc_not : c ∉ q.support := (Walk.cons_isPath_iff hcw q).mp hp_path |>.2
        obtain ⟨hcw_le, hwx⟩ :=
          hT.distSum_mono_along_walk q c hcw hp_path.of_cons hc_not (h w hcw)
        by_cases hwx_eq : w = x
        · subst hwx_eq
          exact hcw_le
        · exact (hcw_le.trans_lt (hwx hwx_eq)).le

/-- **Jordan–Zelinka adjacent bicentroid theorem**: any two distinct centroids `c₁ ≠ c₂` of a finite
tree `T` are adjacent and split `V` into two equal halves
`(T.edgeSide c₁ c₂).card = (T.edgeSide c₂ c₁).card`, and every centroid of `T` equals `c₁` or
`c₂`. -/
theorem IsTree.adj_and_card_edgeSide_eq_of_isTreeCentroid_ne (hT : T.IsTree) {c₁ c₂ : V}
    (hc₁ : T.IsTreeCentroid c₁) (hc₂ : T.IsTreeCentroid c₂) (hne : c₁ ≠ c₂) :
    T.Adj c₁ c₂ ∧ (T.edgeSide c₁ c₂).card = (T.edgeSide c₂ c₁).card ∧
      ∀ c₃ : V, T.IsTreeCentroid c₃ → c₃ = c₁ ∨ c₃ = c₂ := by
  classical
  have heq_sum : T.distSum c₁ = T.distSum c₂ := le_antisymm (hc₁ c₂) (hc₂ c₁)
  obtain ⟨p, hp_path, _⟩ := hT.connected.exists_path_of_dist c₁ c₂
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hcw q =>
    have hc₁_not : c₁ ∉ q.support := (Walk.cons_isPath_iff hcw q).mp hp_path |>.2
    have hle_w := (hT.isTreeCentroid_iff_forall_adj_card_edgeSide_le.mp hc₁) w hcw
    obtain ⟨hcw_le, hwc₂⟩ :=
      hT.distSum_mono_along_walk q c₁ hcw hp_path.of_cons hc₁_not hle_w
    have hw_eq_c₂ : w = c₂ := by
      by_contra hne_w
      have hlt := hcw_le.trans_lt (hwc₂ hne_w)
      omega
    have hcw' : T.Adj c₁ c₂ := hw_eq_c₂ ▸ hcw
    have hle_c₁c₂ : (T.edgeSide c₂ c₁).card ≤ (T.edgeSide c₁ c₂).card := hw_eq_c₂ ▸ hle_w
    have hdiff := hT.distSum_add_card_edgeSide hcw'
    have hcards : (T.edgeSide c₁ c₂).card = (T.edgeSide c₂ c₁).card := by omega
    refine ⟨hcw', hcards, fun c₃ hc₃ ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have heq₃ : T.distSum c₃ = T.distSum c₁ := le_antisymm (hc₃ c₁) (hc₁ c₃)
    rcases (hT.connected.preconnected c₁ c₃).mem_edgeSide_or_mem_edgeSide (v := c₂) with
      hside | hside
    · obtain ⟨r', hr'_path, _⟩ := hT.connected.exists_path_of_dist c₁ c₃
      have hc₂_not' : c₂ ∉ r'.support := by
        intro hc₂_in
        have hsub : (r'.takeUntil c₂ hc₂_in).IsPath := hr'_path.takeUntil hc₂_in
        have hstep : Walk.IsPath (Walk.cons hcw' Walk.nil) := by simp [Walk.isPath_def, hcw'.ne]
        have heq_step : r'.takeUntil c₂ hc₂_in = Walk.cons hcw' Walk.nil :=
          Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path c₁ c₂).elim ⟨_, hsub⟩ ⟨_, hstep⟩)
        have hedge : s(c₁, c₂) ∈ r'.edges :=
          r'.edges_takeUntil_subset_edges hc₂_in (by simp [heq_step])
        exact ((hr'_path.mem_edges_iff_notMem_edgeSide hT.isAcyclic
          (self_mem_edgeSide T c₁ c₂)).mp hedge) hside
      have hle_c₂ := (hT.isTreeCentroid_iff_forall_adj_card_edgeSide_le.mp hc₂) c₁ hcw'.symm
      obtain ⟨_, hlt₃⟩ := hT.distSum_mono_along_walk r' c₂ hcw'.symm hr'_path hc₂_not' hle_c₂
      have := hlt₃ hnot.1.symm
      omega
    · obtain ⟨r', hr'_path, _⟩ := hT.connected.exists_path_of_dist c₂ c₃
      have hc₁_not' : c₁ ∉ r'.support := by
        intro hc₁_in
        have hsub : (r'.takeUntil c₁ hc₁_in).IsPath := hr'_path.takeUntil hc₁_in
        have hstep : Walk.IsPath (Walk.cons hcw'.symm Walk.nil) := by
          simp [Walk.isPath_def, hcw'.symm.ne]
        have heq_step : r'.takeUntil c₁ hc₁_in = Walk.cons hcw'.symm Walk.nil :=
          Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path c₂ c₁).elim ⟨_, hsub⟩ ⟨_, hstep⟩)
        have hedge : s(c₂, c₁) ∈ r'.edges :=
          r'.edges_takeUntil_subset_edges hc₁_in (by simp [heq_step])
        exact ((hr'_path.mem_edges_iff_notMem_edgeSide hT.isAcyclic
          (self_mem_edgeSide T c₂ c₁)).mp hedge) hside
      obtain ⟨_, hlt₃⟩ := hT.distSum_mono_along_walk r' c₁ hcw' hr'_path hc₁_not' hle_c₁c₂
      have := hlt₃ hnot.2.symm
      omega

private lemma mul_ge_sub_one_of_pos_add {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = n) :
    n - 1 ≤ a * b := by
  rcases a with _ | a'
  · omega
  rcases b with _ | b'
  · omega
  have hn : n - 1 = a' + b' + 1 := by omega
  rw [hn]
  nlinarith

/-- **Star lower bound on the Wiener index**: every tree `T` on a finite vertex set `V` satisfies
`(Fintype.card V - 1) ^ 2 ≤ T.wienerIndex`. -/
theorem IsTree.card_sub_one_sq_le_wienerIndex (hT : T.IsTree) :
    (Fintype.card V - 1) ^ 2 ≤ T.wienerIndex := by
  classical
  rw [hT.wienerIndex_eq_sum_edgeFinset]
  have hedges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hle : ∀ e ∈ T.edgeFinset, Fintype.card V - 1 ≤ T.edgeCutProd e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := mem_edgeFinset.mp he
      have hu : 1 ≤ (T.edgeSide u v).card := Finset.card_pos.mpr ⟨u, self_mem_edgeSide T u v⟩
      have hv : 1 ≤ (T.edgeSide v u).card := Finset.card_pos.mpr ⟨v, self_mem_edgeSide T v u⟩
      exact mul_ge_sub_one_of_pos_add hu hv (hT.card_edgeSide_add_card_edgeSide huv)
  calc
    (Fintype.card V - 1) ^ 2 = T.edgeFinset.card * (Fintype.card V - 1) := by
      have hcard : T.edgeFinset.card = Fintype.card V - 1 := by omega
      rw [hcard, sq]
    _ = ∑ _e ∈ T.edgeFinset, (Fintype.card V - 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ T.edgeFinset, T.edgeCutProd e := Finset.sum_le_sum hle

/-- The star graph `starGraph r` on `V` attains the lower bound `(Fintype.card V - 1) ^ 2` on the
Wiener index with equality. -/
theorem wienerIndex_starGraph (r : V) :
    (starGraph r).wienerIndex = (Fintype.card V - 1) ^ 2 := by
  classical
  have hT : (starGraph r).IsTree := isTree_starGraph r
  rw [hT.wienerIndex_eq_sum_edgeFinset]
  have hedges : (starGraph r).edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have heval : ∀ e ∈ (starGraph r).edgeFinset,
      (starGraph r).edgeCutProd e = Fintype.card V - 1 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (starGraph r).Adj u v := mem_edgeFinset.mp he
      rcases starGraph_adj.mp huv with ⟨hne, rfl | rfl⟩
      · have hleaf : (starGraph u).edgeSide v u = {v} :=
          edgeSide_eq_singleton fun y hy ↦ by
            rcases starGraph_adj.mp hy with ⟨hne', h | h⟩
            · exact (hne.symm h).elim
            · exact h
        have hsum := hT.card_edgeSide_add_card_edgeSide huv
        have hcv : ((starGraph u).edgeSide v u).card = 1 := by simp [hleaf]
        rw [edgeCutProd_mk, hcv, mul_one]
        omega
      · have hleaf : (starGraph v).edgeSide u v = {u} :=
          edgeSide_eq_singleton fun y hy ↦ by
            rcases starGraph_adj.mp hy with ⟨hne', h | h⟩
            · exact (hne h).elim
            · exact h
        have hsum := hT.card_edgeSide_add_card_edgeSide huv
        have hcu : ((starGraph v).edgeSide u v).card = 1 := by simp [hleaf]
        rw [edgeCutProd_mk, hcu, one_mul]
        omega
  rw [Finset.sum_congr rfl heval, Finset.sum_const, smul_eq_mul]
  have hcard : (starGraph r).edgeFinset.card = Fintype.card V - 1 := by omega
  rw [hcard, sq]

/-- Non-vacuity witness on `Fin 4` (`[Nontrivial (Fin 4)]`): `starGraph 0` has Wiener index `9`,
strictly smaller than `(pathGraph 4).wienerIndex = 10`. -/
theorem wienerIndex_starGraph_lt_pathGraph_four :
    (starGraph (0 : Fin 4)).wienerIndex = 9 ∧
      (pathGraph 4).wienerIndex = 10 ∧
      (starGraph (0 : Fin 4)).wienerIndex < (pathGraph 4).wienerIndex := by
  classical
  have hstar : (starGraph (0 : Fin 4)).wienerIndex = 9 := by
    rw [wienerIndex_starGraph]
    decide
  have h0 : ∀ i : Fin 4, (pathGraph 4).Reachable 0 i := fun i ↦ by
    fin_cases i
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp [pathGraph_adj])
    · exact (Adj.reachable (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)).trans
        (Adj.reachable (by simp [pathGraph_adj]))
    · exact ((Adj.reachable (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)).trans
        (Adj.reachable (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2))).trans
        (Adj.reachable (by simp [pathGraph_adj]))
  have hpath_conn : (pathGraph 4).Connected :=
    ⟨fun i j ↦ (h0 i).symm.trans (h0 j)⟩
  have hedges : (pathGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [mem_edgeFinset, pathGraph_adj]
  have hpath_tree : (pathGraph 4).IsTree :=
    isTree_of_connected_of_card_edgeFinset hpath_conn (by rw [hedges]; decide)
  have hs01 : (pathGraph 4).edgeSide 0 1 = {0} :=
    edgeSide_eq_singleton fun y hy ↦ by fin_cases y <;> simp_all [pathGraph_adj]
  have hs32 : (pathGraph 4).edgeSide 3 2 = {3} :=
    edgeSide_eq_singleton fun y hy ↦ by fin_cases y <;> simp_all [pathGraph_adj]
  have hs12 : (pathGraph 4).edgeSide 1 2 = {0, 1} := by
    refine edgeSide_eq_of_forall_adj hpath_tree.connected.preconnected (by decide) (by decide) ?_
    intro y z hyz hne
    fin_cases y <;> fin_cases z <;> simp_all [pathGraph_adj]
  have hpath : (pathGraph 4).wienerIndex = 10 := by
    rw [hpath_tree.wienerIndex_eq_sum_edgeFinset, hedges]
    have h01 := hpath_tree.card_edgeSide_add_card_edgeSide
      (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)
    have h12 := hpath_tree.card_edgeSide_add_card_edgeSide
      (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2)
    have h32 := hpath_tree.card_edgeSide_add_card_edgeSide
      (by simp [pathGraph_adj] : (pathGraph 4).Adj 3 2)
    have hc01 : ((pathGraph 4).edgeSide 0 1).card = 1 := by simp [hs01]
    have hc12 : ((pathGraph 4).edgeSide 1 2).card = 2 := by simp [hs12]
    have hc32 : ((pathGraph 4).edgeSide 3 2).card = 1 := by simp [hs32]
    simp only [Fintype.card_fin] at h01 h12 h32
    have hc10 : ((pathGraph 4).edgeSide 1 0).card = 3 := by omega
    have hc21 : ((pathGraph 4).edgeSide 2 1).card = 2 := by omega
    have hc23 : ((pathGraph 4).edgeSide 2 3).card = 3 := by omega
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Sym2.eq_swap (a := (2 : Fin 4)) (b := 3), edgeCutProd_mk, edgeCutProd_mk, edgeCutProd_mk,
      hc01, hc10, hc12, hc21, hc32, hc23]
    rfl
  exact ⟨hstar, hpath, by omega⟩

end CentroidsAndStarBound

end SimpleGraph
