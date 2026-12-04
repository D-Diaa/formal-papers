module

public import PaperLib.Combinatorics.MixedMetricDimension.Basic
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Characterization of Graphs with Mixed Metric Dimension Two

This module proves that for a finite connected simple graph `G` on `V` (`2 ≤ Fintype.card V`),
`G.mixedMetricDim = 2` holds if and only if `G` is isomorphic to the path graph
`SimpleGraph.pathGraph (Fintype.card V)`.

## Main declarations

* `SimpleGraph.pathEndpoints`: the two-element endpoint `Finset` `{0, n - 1}` of `pathGraph n` for
  `2 ≤ n`.
* `SimpleGraph.isMixedMetricGenerator_pathEndpoints`: `{0, n - 1}` is a mixed metric generator of
  `pathGraph n` for `2 ≤ n`.
* `SimpleGraph.mixedMetricDim_pathGraph`: `(pathGraph n).mixedMetricDim = 2` for `2 ≤ n`.
* `SimpleGraph.Connected.nonempty_iso_pathGraph_of_mixedMetricDim_eq_two`: every finite connected
  graph with `G.mixedMetricDim = 2` has `2 ≤ Fintype.card V` and is isomorphic to
  `pathGraph (Fintype.card V)`.
* `SimpleGraph.Connected.mixedMetricDim_eq_two_iff_nonempty_iso_pathGraph`: for any finite connected
  graph `G` with `2 ≤ Fintype.card V`, `G.mixedMetricDim = 2 ↔ Nonempty (G ≃g pathGraph |V|)`.
-/

public section

namespace SimpleGraph

/-! ### 1. Mixed metric dimension of path graphs -/

section PathGraphForward

/-- The two-element `Finset` `{0, n - 1}` of endpoints of `SimpleGraph.pathGraph n` (`2 ≤ n`). -/
def pathEndpoints (n : ℕ) (hn : 2 ≤ n) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨n - 1, by omega⟩}

/-- Unfolding identity for `SimpleGraph.pathEndpoints`. -/
theorem pathEndpoints_def (n : ℕ) (hn : 2 ≤ n) :
    pathEndpoints n hn = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by rfl

/-- For `2 ≤ n`, `pathEndpoints n hn` has cardinality `2`. -/
@[simp]
theorem card_pathEndpoints {n : ℕ} (hn : 2 ≤ n) : (pathEndpoints n hn).card = 2 := by
  rw [pathEndpoints_def, Finset.card_pair]
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

private lemma exists_edge_repr_pathGraph {n : ℕ} (e : (pathGraph n).edgeSet) :
    ∃ (i : ℕ) (hi : i + 1 < n), e.1 = s(⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, pathGraph_adj] at hs
    rcases hs with huv | hvu
    · refine ⟨u.val, by omega, ?_⟩
      have hv_eq : v = ⟨u.val + 1, by omega⟩ := Fin.ext huv.symm
      have hu_self : u = ⟨u.val, by omega⟩ := rfl
      exact congrArg₂ (fun x y ↦ s(x, y)) hu_self hv_eq
    · refine ⟨v.val, by omega, ?_⟩
      have hu_eq : u = ⟨v.val + 1, by omega⟩ := Fin.ext hvu.symm
      have hv_self : v = ⟨v.val, by omega⟩ := rfl
      exact Sym2.eq_swap.trans (congrArg₂ (fun x y ↦ s(x, y)) hv_self hu_eq)

private lemma edgeDist_pathGraph_endpoints {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    (pathGraph n).edgeDist ⟨0, by omega⟩ s(⟨i, by omega⟩, ⟨i + 1, hi⟩) = i ∧
      (pathGraph n).edgeDist ⟨n - 1, by omega⟩ s(⟨i, by omega⟩, ⟨i + 1, hi⟩) = n - 2 - i := by
  rw [edgeDist_mk, edgeDist_mk, dist_pathGraph, dist_pathGraph, dist_pathGraph, dist_pathGraph]
  dsimp
  omega

/-- For `2 ≤ n`, `{0, n - 1}` is a mixed metric generator of `SimpleGraph.pathGraph n`. -/
theorem isMixedMetricGenerator_pathEndpoints {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsMixedMetricGenerator (pathEndpoints n hn : Set (Fin n)) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [hconn.isMixedMetricGenerator_iff_dist]
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨n - 1, by omega⟩
  have ha₀ : a₀ ∈ (pathEndpoints n hn : Set (Fin n)) := by simp [a₀, pathEndpoints_def]
  have ha₁ : a₁ ∈ (pathEndpoints n hn : Set (Fin n)) := by simp [a₁, pathEndpoints_def]
  rintro (u | e₁) (v | e₂) hne
  · refine ⟨a₀, ha₀, ?_⟩
    simp only [elemDist_inl, dist_pathGraph, a₀]
    dsimp
    simp only [zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
    exact fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
  · obtain ⟨i, hi, he₂⟩ := exists_edge_repr_pathGraph e₂
    obtain ⟨hd₀, hd₁⟩ := edgeDist_pathGraph_endpoints hn hi
    by_contra hnot
    push Not at hnot
    have h0 := hnot a₀ ha₀
    have h1 := hnot a₁ ha₁
    simp only [elemDist_inl, elemDist_inr, he₂, a₀, a₁, hd₀, hd₁, dist_pathGraph] at h0 h1
    dsimp at h0 h1
    have := u.2
    omega
  · obtain ⟨i, hi, he₁⟩ := exists_edge_repr_pathGraph e₁
    obtain ⟨hd₀, hd₁⟩ := edgeDist_pathGraph_endpoints hn hi
    by_contra hnot
    push Not at hnot
    have h0 := hnot a₀ ha₀
    have h1 := hnot a₁ ha₁
    simp only [elemDist_inl, elemDist_inr, he₁, a₀, a₁, hd₀, hd₁, dist_pathGraph] at h0 h1
    dsimp at h0 h1
    have := v.2
    omega
  · obtain ⟨i₁, hi₁, he₁⟩ := exists_edge_repr_pathGraph e₁
    obtain ⟨i₂, hi₂, he₂⟩ := exists_edge_repr_pathGraph e₂
    refine ⟨a₀, ha₀, ?_⟩
    rw [elemDist_inr, elemDist_inr, he₁, he₂,
      (edgeDist_pathGraph_endpoints hn hi₁).1, (edgeDist_pathGraph_endpoints hn hi₂).1]
    intro h_eq
    apply hne
    congr 1
    apply Subtype.ext
    rw [he₁, he₂]
    subst h_eq
    rfl

/-- For `2 ≤ n`, the mixed metric dimension of `SimpleGraph.pathGraph n` equals `2`. -/
theorem mixedMetricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).mixedMetricDim = 2 := by
  apply le_antisymm
  · exact (mixedMetricDim_le_of_isMixedMetricGenerator
      (isMixedMetricGenerator_pathEndpoints hn)).trans_eq (card_pathEndpoints hn)
  · have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [pathGraph_adj]; left; rfl
    exact two_le_mixedMetricDim_of_exists_adj ⟨_, _, hadj⟩

end PathGraphForward

/-! ### 2. Converse: connected graphs with mixed metric dimension `2` are paths -/

section PathGraphConverse

variable {V : Type*}

private lemma dist_getVert_of_shortest_walk {G : SimpleGraph V} (hconn : G.Connected) :
    ∀ {u v : V} (p : G.Walk u v), p.length = G.dist u v →
      ∀ k ≤ p.length, G.dist u (p.getVert k) = k ∧ G.dist (p.getVert k) v = p.length - k
  | u, _, .nil, hp, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | u, v, @Walk.cons _ _ _ w _ huw q, hp, k, hk => by
    rw [Walk.length_cons] at hp hk
    have hq_le : G.dist w v ≤ q.length := dist_le q
    have htri := (hconn u w).dist_triangle_left v
    rw [dist_eq_one_iff_adj.mpr huw] at htri
    have hq_len : q.length = G.dist w v := by omega
    rcases k with _ | m
    · simp [← hp]
    · rw [Walk.getVert_cons_succ]
      obtain ⟨ih₁, ih₂⟩ := dist_getVert_of_shortest_walk hconn q hq_len m (by omega)
      have hub : G.dist u (q.getVert m) ≤ m + 1 := by
        have h1 := (hconn u w).dist_triangle_left (q.getVert m)
        rw [dist_eq_one_iff_adj.mpr huw, ih₁] at h1
        omega
      have hlb : m + 1 ≤ G.dist u (q.getVert m) := by
        have h2 := (hconn u (q.getVert m)).dist_triangle_left v
        omega
      rw [Walk.length_cons]
      exact ⟨by omega, by omega⟩

private lemma getVert_edge_mem_edges {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {k : ℕ}, k < p.length →
      s(p.getVert k, p.getVert (k + 1)) ∈ p.edges
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons huw q, 0, _ => by simp
  | _, _, .cons _ q, m + 1, hk => by
    simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hk
    simp [getVert_edge_mem_edges q hk]

private lemma eq_getVert_of_dist_sum_eq {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (hgen : G.IsMetricGenerator ({u, v} : Set V)) {p : G.Walk u v} (hp_len : p.length = G.dist u v)
    {x : V} (hsum : G.dist u x + G.dist x v = p.length) :
    x = p.getVert (G.dist u x) := by
  have hk_le : G.dist u x ≤ p.length := by omega
  obtain ⟨hd₁, hd₂⟩ := dist_getVert_of_shortest_walk hconn p hp_len (G.dist u x) hk_le
  by_contra hne
  obtain ⟨s, hs, hdiff⟩ := (hconn.isMetricGenerator_iff_dist _).mp hgen hne
  rcases Set.mem_insert_iff.mp hs with rfl | hsv
  · exact hdiff hd₁.symm
  · rw [Set.mem_singleton_iff.mp hsv] at hdiff
    have hvx : G.dist v x = p.length - G.dist u x := by rw [dist_comm]; omega
    have hvw : G.dist v (p.getVert (G.dist u x)) = p.length - G.dist u x := by
      rw [dist_comm]; exact hd₂
    exact hdiff (hvx.trans hvw.symm)

private lemma adj_getVert_mem_edges_of_pair_mixed {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (hS : G.IsMixedMetricGenerator ({u, v} : Set V)) {p : G.Walk u v}
    (hp_len : p.length = G.dist u v) {k : ℕ} (hk : k ≤ p.length) {z : V}
    (hadj : G.Adj (p.getVert k) z) :
    s(p.getVert k, z) ∈ p.edges := by
  obtain ⟨hd₁, hd₂⟩ := dist_getVert_of_shortest_walk hconn p hp_len k hk
  let e : G.edgeSet := ⟨s(p.getVert k, z), hadj⟩
  obtain ⟨s, hs, hdiff⟩ := (hconn.isMixedMetricGenerator_iff_dist _).mp hS
    (Sum.inl_ne_inr (a := p.getVert k) (b := e))
  simp only [elemDist_inl, elemDist_inr, e, edgeDist_mk] at hdiff
  rcases Set.mem_insert_iff.mp hs with hsu | hsv
  · subst s
    have hlt : G.dist u z < k := by
      by_contra hge
      rw [min_eq_left (by omega)] at hdiff
      exact hdiff rfl
    have hlb : k ≤ G.dist u z + 1 := by
      have h1 := (hconn u z).dist_triangle_left (p.getVert k)
      rw [dist_eq_one_iff_adj.mpr hadj.symm, hd₁] at h1
      omega
    have huz_eq : G.dist u z = k - 1 := by omega
    have hzv_le : G.dist z v ≤ p.length - (k - 1) := by
      have h2 := (hconn z (p.getVert k)).dist_triangle_left v
      rw [dist_eq_one_iff_adj.mpr hadj.symm, hd₂] at h2
      omega
    have htri := (hconn u z).dist_triangle_left v
    have hsum : G.dist u z + G.dist z v = p.length := by omega
    have hz_eq := eq_getVert_of_dist_sum_eq hconn hS.isMetricGenerator hp_len hsum
    rw [huz_eq] at hz_eq
    subst hz_eq
    have hsub1 : k - 1 + 1 = k := by omega
    have hedge := getVert_edge_mem_edges p (k := k - 1) (by omega)
    rw [hsub1, Sym2.eq_swap] at hedge
    exact hedge
  · rw [Set.mem_singleton_iff.mp hsv] at hdiff
    have hv_wk : G.dist v (p.getVert k) = p.length - k := by rw [dist_comm]; exact hd₂
    have hlt : G.dist v z < p.length - k := by
      by_contra hge
      rw [min_eq_left (by omega)] at hdiff
      exact hdiff rfl
    have hlb : p.length - k ≤ G.dist v z + 1 := by
      have h1 := (hconn v z).dist_triangle_left (p.getVert k)
      rw [dist_eq_one_iff_adj.mpr hadj.symm, hv_wk] at h1
      omega
    have hvz_eq : G.dist v z = p.length - (k + 1) := by omega
    have huz_le : G.dist u z ≤ k + 1 := by
      have h2 := (hconn u (p.getVert k)).dist_triangle_left z
      rw [dist_eq_one_iff_adj.mpr hadj, hd₁] at h2
      omega
    have htri := (hconn u z).dist_triangle_left v
    have hzv_eq : G.dist z v = p.length - (k + 1) := by rw [dist_comm]; exact hvz_eq
    have hsum : G.dist u z + G.dist z v = p.length := by omega
    have huz_exact : G.dist u z = k + 1 := by omega
    have hz_eq := eq_getVert_of_dist_sum_eq hconn hS.isMetricGenerator hp_len hsum
    rw [huz_exact] at hz_eq
    subst hz_eq
    exact getVert_edge_mem_edges p (k := k) (by omega)

/-- Every finite connected simple graph `G` with `G.mixedMetricDim = 2` has `2 ≤ Fintype.card V`
and is isomorphic to `SimpleGraph.pathGraph (Fintype.card V)`. -/
theorem Connected.nonempty_iso_pathGraph_of_mixedMetricDim_eq_two [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdim : G.mixedMetricDim = 2) :
    2 ≤ Fintype.card V ∧ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
  rw [hdim] at hcard
  have hV2 : 2 ≤ Fintype.card V := by
    have := S.card_le_univ
    rw [hcard] at this
    exact this
  obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [Finset.coe_insert, Finset.coe_singleton] at hS
  obtain ⟨p, hp, hp_len⟩ := hconn.exists_path_of_dist u v
  have hsupp : ∀ x : V, x ∈ p.support := by
    intro x
    by_contra hx
    obtain ⟨d, _, ha, hb⟩ := ((hconn u x).some).exists_boundary_dart
      {y : V | y ∈ p.support} (Walk.start_mem_support p) hx
    obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    have hed := adj_getVert_mem_edges_of_pair_mixed hconn hS hp_len hk_le (hk_eq ▸ d.adj)
    have hb_mem : d.snd ∈ p.support :=
      p.mem_verts_toSubgraph.mp
        (p.toSubgraph.edge_vert (Walk.adj_toSubgraph_iff_mem_edges.mpr hed).symm)
    exact hb hb_mem
  have htop : p.toSubgraph = ⊤ := by
    ext a b
    · simpa using hsupp a
    · rw [Subgraph.top_adj]
      refine ⟨fun h ↦ h.adj_sub, fun hab ↦ Walk.adj_toSubgraph_iff_mem_edges.mpr ?_⟩
      obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp a)
      exact hk_eq ▸ adj_getVert_mem_edges_of_pair_mixed hconn hS hp_len hk_le (hk_eq ▸ hab)
  have hcard_eq : p.length + 1 = Fintype.card V := by
    have hfin : p.support.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x ↦ List.mem_toFinset.mpr (hsupp x)
    have hnodup := List.toFinset_card_of_nodup hp.support_nodup
    rw [hfin, Finset.card_univ, Walk.length_support] at hnodup
    exact hnodup.symm
  have hiso : p.toSubgraph.coe ≃g G := by rw [htop]; exact Subgraph.topIso
  refine ⟨hV2, ?_⟩
  rw [← hcard_eq]
  exact ⟨(hp.pathGraphIsoToSubgraph.trans hiso).symm⟩

/-- **Characterization of mixed metric dimension `2`**: for any finite connected simple graph `G`
on `V` with `2 ≤ Fintype.card V`, `G.mixedMetricDim = 2` holds if and only if `G` is isomorphic to
`SimpleGraph.pathGraph (Fintype.card V)`. -/
theorem Connected.mixedMetricDim_eq_two_iff_nonempty_iso_pathGraph [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) :
    G.mixedMetricDim = 2 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun hdim ↦ (hconn.nonempty_iso_pathGraph_of_mixedMetricDim_eq_two hdim).2, ?_⟩
  rintro ⟨f⟩
  rw [f.mixedMetricDim_eq]
  exact mixedMetricDim_pathGraph hV

end PathGraphConverse

end SimpleGraph
