/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic

/-!
# Minimum Spanning Trees and Traveling Salesman Tours

This module develops minimum spanning trees (MST), traveling salesman tours (TSP), the tree
double-traversal identity, the two-sided MST–TSP `2`-approximation on finite connected weighted
graphs, metric MST and TSP invariants on finite pseudometric spaces, and the exact equivalence
between spanning-walk TSP weight and cyclic permutation tour length.

## Main declarations

- `SimpleGraph.SpanningTree.weight`, `SimpleGraph.connectedMstWeight`,
  `SimpleGraph.exists_spanningTree_weight_eq_connectedMstWeight`
- `SimpleGraph.Walk.IsSpanningTour`, `SimpleGraph.tspWeight`,
  `SimpleGraph.exists_isSpanningTour_length_le`,
  `SimpleGraph.exists_isSpanningTour_weight_eq_tspWeight`
- `SimpleGraph.IsTree.exists_isSpanningTour_weight_eq_two_mul`,
  `SimpleGraph.IsTree.tspWeight_eq_two_mul_connectedMstWeight`,
  `SimpleGraph.connectedMstWeight_le_tspWeight`,
  `SimpleGraph.tspWeight_le_two_mul_connectedMstWeight`,
  `SimpleGraph.connectedMstWeight_le_tspWeight_and_le_two_mul`
- `SimpleGraph.connectedMstWeight_top_fin_three_one`, `SimpleGraph.tspWeight_top_fin_three_one`,
  `SimpleGraph.tspWeight_pathGraph_three_one`
- `Metric.metricMstWeight`, `Metric.metricTspWeight`, `Metric.metricMstWeight_eq_of_isometryEquiv`,
  `Metric.metricTspWeight_eq_of_isometryEquiv`, `Metric.metricTspWeight_eq_euclideanTourLength`
-/

public section

namespace SimpleGraph

/-! ### 1. Spanning Tree Weight and Minimum Spanning Tree Weight -/

section SpanningTreeWeight

variable {V : Type*}

/-- Total edge weight of a spanning tree `T : G.SpanningTree` on a finite vertex type `V`, summed
over the unordered edges of `T.toSimpleGraph` via `SimpleGraph.sym2Weight`. -/
noncomputable def SpanningTree.weight [Fintype V] {G : SimpleGraph V}
    (T : G.SpanningTree) (w : V → V → ℝ) : ℝ :=
  ∑ e ∈ (Set.toFinite T.toSimpleGraph.edgeSet).toFinset, sym2Weight w e

/-- Definitional expansion of `SimpleGraph.SpanningTree.weight`. -/
theorem SpanningTree.weight_def [Fintype V] {G : SimpleGraph V}
    (T : G.SpanningTree) (w : V → V → ℝ) :
    T.weight w = ∑ e ∈ (Set.toFinite T.toSimpleGraph.edgeSet).toFinset, sym2Weight w e := by
  unfold SpanningTree.weight; rfl

/-- Agreement of `T.weight w` with the sum over `T.toSimpleGraph.edgeFinset`. -/
theorem SpanningTree.weight_eq_sum_edgeFinset [Fintype V] {G : SimpleGraph V}
    (T : G.SpanningTree) [Fintype T.toSimpleGraph.edgeSet] (w : V → V → ℝ) :
    T.weight w = ∑ e ∈ T.toSimpleGraph.edgeFinset, sym2Weight w e := by
  rw [SpanningTree.weight_def]; congr 1; ext e; simp

@[simp, grind =]
theorem SpanningTree.weight_zero [Fintype V] {G : SimpleGraph V} (T : G.SpanningTree) :
    T.weight (fun _ _ ↦ 0) = 0 := by simp [SpanningTree.weight_def, sym2Weight_def]

@[simp, grind =]
theorem SpanningTree.weight_of_subsingleton [Fintype V] [Subsingleton V] {G : SimpleGraph V}
    (T : G.SpanningTree) (w : V → V → ℝ) : T.weight w = 0 := by
  rw [SpanningTree.weight_def]
  exact Finset.sum_eq_zero fun e he ↦ Sym2.ind (fun a b h ↦
    False.elim (T.toSimpleGraph.ne_of_adj h (Subsingleton.elim a b))) e
    ((Set.Finite.mem_toFinset _).mp he)

private lemma sym2Weight_nonneg_of_mem_edgeSet {G H : SimpleGraph V} (hle : H ≤ G)
    {w : V → V → ℝ} (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) {e : Sym2 V}
    (he : e ∈ H.edgeSet) : 0 ≤ sym2Weight w e := by
  rw [sym2Weight_def]
  have hout : s(e.out.1, e.out.2) ∈ H.edgeSet := by rwa [Sym2.mk_fst_out_snd_out]
  exact hw_nonneg e.out.1 e.out.2 (hle (H.mem_edgeSet.mp hout))

/-- Nonnegativity of `T.weight w` when `w` is nonnegative on edges of `G`. -/
theorem SpanningTree.weight_nonneg [Fintype V] {G : SimpleGraph V} (T : G.SpanningTree)
    {w : V → V → ℝ} (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) : 0 ≤ T.weight w := by
  rw [SpanningTree.weight_def]
  exact Finset.sum_nonneg fun _ he ↦
    sym2Weight_nonneg_of_mem_edgeSet T.le hw_nonneg ((Set.Finite.mem_toFinset _).mp he)

/-- Minimum spanning tree weight of a finite connected simple graph `G` under `w : V → V → ℝ`. -/
noncomputable def connectedMstWeight [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (w : V → V → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty_spanningTree) (fun T ↦ T.weight w)

/-- Definitional expansion of `SimpleGraph.connectedMstWeight`. -/
theorem connectedMstWeight_def [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (w : V → V → ℝ) :
    G.connectedMstWeight hG w =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty_spanningTree)
      (fun T ↦ T.weight w) := by
  unfold connectedMstWeight; rfl

/-- `SimpleGraph.connectedMstWeight` is at most the weight of any spanning tree of `G`. -/
theorem connectedMstWeight_le_weight [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (w : V → V → ℝ) (T : G.SpanningTree) : G.connectedMstWeight hG w ≤ T.weight w := by
  rw [connectedMstWeight_def]; exact Finset.inf'_le _ (Finset.mem_univ T)

@[simp, grind =]
theorem le_connectedMstWeight_iff [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {a : ℝ} :
    a ≤ G.connectedMstWeight hG w ↔ ∀ T : G.SpanningTree, a ≤ T.weight w := by
      simp [connectedMstWeight_def]

/-- Every finite connected graph possesses a minimum-weight spanning tree. -/
theorem exists_spanningTree_weight_eq_connectedMstWeight [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (w : V → V → ℝ) :
    ∃ T : G.SpanningTree, T.weight w = G.connectedMstWeight hG w := by
  obtain ⟨T, -, hT⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr hG.nonempty_spanningTree) (fun T : G.SpanningTree ↦ T.weight w)
  exact ⟨T, by rw [connectedMstWeight_def]; exact hT.symm⟩

/-- `SimpleGraph.connectedMstWeight` agrees with `sInf` of spanning-tree weights. -/
theorem connectedMstWeight_eq_sInf [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (w : V → V →
    ℝ) :
    G.connectedMstWeight hG w = sInf {L : ℝ | ∃ T : G.SpanningTree, T.weight w = L} := by
  obtain ⟨T₀, hT₀⟩ := exists_spanningTree_weight_eq_connectedMstWeight hG w
  exact le_antisymm
    (le_csInf ⟨T₀.weight w, T₀, rfl⟩ fun _ ⟨T, hT⟩ ↦ hT ▸ connectedMstWeight_le_weight hG w T)
    (csInf_le ⟨G.connectedMstWeight hG w, fun _ ⟨T,
      hT⟩ ↦ hT ▸ connectedMstWeight_le_weight hG w T⟩ ⟨T₀, hT₀⟩)

/-- `SimpleGraph.connectedMstWeight` is nonnegative whenever `w` is nonnegative on edges of `G`. -/
theorem connectedMstWeight_nonneg [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {w : V → V → ℝ}
    (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) : 0 ≤ G.connectedMstWeight hG w :=
  (le_connectedMstWeight_iff hG).mpr fun T ↦ T.weight_nonneg hw_nonneg

@[simp, grind =]
theorem connectedMstWeight_of_subsingleton [Fintype V] [Subsingleton V] {G : SimpleGraph V}
    (hG : G.Connected) (w : V → V → ℝ) : G.connectedMstWeight hG w = 0 := by
  obtain ⟨T, hT⟩ := exists_spanningTree_weight_eq_connectedMstWeight hG w
  rw [← hT, SpanningTree.weight_of_subsingleton]

@[simp, grind =]
theorem connectedMstWeight_zero [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.connectedMstWeight hG (fun _ _ ↦ 0) = 0 := by
  obtain ⟨T, hT⟩ := exists_spanningTree_weight_eq_connectedMstWeight hG (fun _ _ ↦ 0)
  rw [← hT, SpanningTree.weight_zero]

/-- On a connected subgraph `H ≤ G`, `G.connectedMstWeight hG w` is at most the edge weight sum
of `H`. -/
theorem connectedMstWeight_le_sum_of_connected_le [Fintype V] {G H : SimpleGraph V}
    (hG : G.Connected) (hle : H ≤ G) (hH : H.Connected) {w : V → V → ℝ}
    (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) :
    G.connectedMstWeight hG w ≤ ∑ e ∈ (Set.toFinite H.edgeSet).toFinset, sym2Weight w e := by
  obtain ⟨T₀⟩ := hH.nonempty_spanningTree
  refine (connectedMstWeight_le_weight hG w ⟨T₀.toSimpleGraph, T₀.le.trans hle, T₀.isTree⟩).trans ?_
  rw [SpanningTree.weight_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e he _ ↦
    sym2Weight_nonneg_of_mem_edgeSet hle hw_nonneg ((Set.Finite.mem_toFinset _).mp he)
  exact (Set.Finite.mem_toFinset _).mpr (edgeSet_mono T₀.le ((Set.Finite.mem_toFinset _).mp he))

/-- If `G` is a tree, `G.connectedMstWeight` equals its edge sum. -/
theorem IsTree.connectedMstWeight_eq_sum [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (w : V →
    V → ℝ) :
    G.connectedMstWeight hG.connected w =
      ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, sym2Weight w e := by
  classical
  refine le_antisymm (connectedMstWeight_le_weight hG.connected w ⟨G, le_rfl, hG⟩) ?_
  rw [le_connectedMstWeight_iff]; intro T
  have hT_c := T.isTree.card_edgeFinset; have hG_c := hG.card_edgeFinset
  have heq : T.toSimpleGraph = G :=
    edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (edgeFinset_mono T.le) (by omega))
  simp [SpanningTree.weight_def, heq]

end SpanningTreeWeight

/-! ### 2. Spanning Tours, Tour Shortening, and Traveling Salesman Weight -/

section SpanningTour

variable {V : Type*}

/-- A closed walk `p : G.Walk u u` is a *spanning tour* of `G` if its support visits every vertex
of `V`. -/
def Walk.IsSpanningTour {G : SimpleGraph V} {u : V} (p : G.Walk u u) : Prop :=
  ∀ v : V, v ∈ p.support

/-- Definitional expansion of `SimpleGraph.Walk.IsSpanningTour`. -/
theorem Walk.isSpanningTour_def {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    p.IsSpanningTour = ∀ v : V, v ∈ p.support := by
  unfold Walk.IsSpanningTour; rfl

@[simp, grind =]
theorem Walk.isSpanningTour_iff {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    p.IsSpanningTour ↔ ∀ v : V, v ∈ p.support := by
  rw [Walk.isSpanningTour_def]

/-- Reversing a spanning tour yields a spanning tour. -/
theorem Walk.IsSpanningTour.reverse {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsSpanningTour) : p.reverse.IsSpanningTour := fun v ↦ by
  rw [Walk.support_reverse, List.mem_reverse]; exact hp v

/-- Rotating a spanning tour to a vertex in its support yields a spanning tour. -/
theorem Walk.IsSpanningTour.rotate [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u u} (hp : p.IsSpanningTour) (hv : v ∈ p.support) :
    (p.rotate v hv).IsSpanningTour := fun x ↦ (p.mem_support_rotate_iff v hv).mpr (hp x)

/-- Mapping a spanning tour along a subgraph inclusion `G ≤ H` yields a spanning tour in `H`. -/
theorem Walk.IsSpanningTour.mapLe {G H : SimpleGraph V} (hle : G ≤ H) {u : V}
    {p : G.Walk u u} (hp : p.IsSpanningTour) : (p.mapLe hle).IsSpanningTour := fun v ↦ by
  rw [Walk.mapLe, Walk.support_map]; exact List.mem_map_of_mem (hp v)

/-- Rotating a closed walk preserves its edge weight. -/
theorem Walk.weight_rotate [DecidableEq V] {G : SimpleGraph V} (w : V → V → ℝ) {u v : V}
    (p : G.Walk u u) (hv : v ∈ p.support) : (p.rotate v hv).weight w = p.weight w := by
  have hspec := congrArg (Walk.weight w) (p.take_spec hv)
  rw [Walk.rotate, Walk.weight_append]; rw [Walk.weight_append] at hspec; linarith

private lemma Walk.weight_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (w : W → W → ℝ) :
    ∀ {u v : V} (p : G.Walk u v), (p.map f).weight w = p.weight (fun x y ↦ w (f x) (f y))
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp only [Walk.map_cons, Walk.weight_cons, Walk.weight_map f w q]

private lemma Walk.weight_copy {G : SimpleGraph V} (w : V → V → ℝ) {a b a' b' : V}
    (p : G.Walk a b) (ha : a = a') (hb : b = b') : (p.copy ha hb).weight w = p.weight w := by
  subst ha hb; rfl

private lemma Walk.weight_eq_sum_edges {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) :
    ∀ {u v : V} (p : G.Walk u v), p.weight w = (p.edges.map (sym2Weight w)).sum
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    simp only [Walk.weight_cons, Walk.edges_cons, List.map_cons, List.sum_cons,
      sym2Weight_mk_of_symm hw_symm, Walk.weight_eq_sum_edges hw_symm q]

private lemma mem_support_append {G : SimpleGraph V} {a b c x : V} :
    ∀ (p : G.Walk a b) (q : G.Walk b c),
      x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support
  | .nil, q =>
    ⟨Or.inr, fun h ↦ h.elim (fun hxa ↦ (List.mem_singleton.mp hxa) ▸ q.start_mem_support) id⟩
  | .cons _ r, q => by
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons,
      mem_support_append r q, or_assoc]

private lemma exists_walk_subset_support_length_le [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → ∀ {a b : V} (p : G.Walk a b),
      (∀ x ∈ S, x ∈ p.support) →
      ∃ q : G.Walk a b, (∀ x ∈ S, x ∈ q.support) ∧ q.weight w ≤ p.weight w ∧
        q.length ≤ (S.card + 1) * Fintype.card V
  | 0, S, hS, _, _, p, _ => by
    classical
    rw [Finset.card_eq_zero] at hS; subst hS
    exact ⟨p.bypass, by simp, p.weight_bypass_le hw_nonneg,
      by simpa using p.bypass_isPath.length_lt.le⟩
  | n + 1, S, hS, a, b, p, hpS => by
    classical
    obtain ⟨x₀, hx₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxS, hxp, hfirst⟩ := p.exists_mem_support_forall_mem_support_imp_eq S
      ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hpS x₀ hx₀⟩⟩
    let p₁ : G.Walk a x := p.takeUntil x hxp
    let p₂ : G.Walk x b := p.dropUntil x hxp
    have hsplit : p₁.append p₂ = p := p.take_spec hxp
    have hp₂S : ∀ t ∈ S.erase x, t ∈ p₂.support := fun t ht ↦ by
      have htS := Finset.mem_of_mem_erase ht
      rcases (mem_support_append p₁ p₂).mp (hsplit.symm ▸ hpS t htS) with ht₁ | ht₂
      · exact False.elim ((Finset.ne_of_mem_erase ht) (hfirst t htS ht₁))
      · exact ht₂
    have hcard_er : (S.erase x).card = n := by have := Finset.card_erase_add_one hxS; omega
    obtain ⟨q₂, hq₂S, hq₂_wt, hq₂_len⟩ :=
      exists_walk_subset_support_length_le hw_nonneg n (S.erase x) hcard_er p₂ hp₂S
    refine ⟨p₁.bypass.append q₂, fun t ht ↦ ?_, ?_, ?_⟩
    · rw [mem_support_append]
      by_cases htx : t = x
      · exact Or.inl (htx ▸ p₁.bypass.end_mem_support)
      · exact Or.inr (hq₂S t (Finset.mem_erase.mpr ⟨htx, ht⟩))
    · have hp_wt : p.weight w = p₁.weight w + p₂.weight w := by rw [← hsplit, Walk.weight_append]
      rw [Walk.weight_append, hp_wt]
      exact add_le_add (p₁.weight_bypass_le hw_nonneg) hq₂_wt
    · have hq₁_len : p₁.bypass.length ≤ Fintype.card V := p₁.bypass_isPath.length_lt.le
      rw [Walk.length_append, hS]; rw [hcard_er] at hq₂_len
      calc p₁.bypass.length + q₂.length ≤ Fintype.card V + (n + 1) * Fintype.card V :=
            add_le_add hq₁_len hq₂_len
        _ = (n + 1 + 1) * Fintype.card V := by ring

/-- Every spanning tour `p : G.Walk u u` on a finite graph with nonnegative edge weights can be
shortened to a spanning tour `q : G.Walk u u` of length at most
`(Fintype.card V + 1) * Fintype.card V` with `q.weight w ≤ p.weight w`. -/
theorem exists_isSpanningTour_length_le [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) {u : V} (p : G.Walk u u)
    (hp : p.IsSpanningTour) :
    ∃ q : G.Walk u u, q.IsSpanningTour ∧ q.weight w ≤ p.weight w ∧
      q.length ≤ (Fintype.card V + 1) * Fintype.card V := by
  obtain ⟨q, hqS, hq_wt, hq_len⟩ :=
    exists_walk_subset_support_length_le hw_nonneg (Fintype.card V) Finset.univ Finset.card_univ p
      (fun x _ ↦ hp x)
  exact ⟨q, fun x ↦ hqS x (Finset.mem_univ x), hq_wt, by simpa using hq_len⟩

/-- Minimum walk weight of a spanning tour on a simple graph `G` with edge weight
`w : V → V → ℝ` (equal to `0` when no spanning tour exists). -/
noncomputable def tspWeight (G : SimpleGraph V) (w : V → V → ℝ) : ℝ :=
  sInf {L : ℝ | ∃ (u : V) (p : G.Walk u u), p.IsSpanningTour ∧ p.weight w = L}

/-- Definitional expansion of `SimpleGraph.tspWeight`. -/
theorem tspWeight_def (G : SimpleGraph V) (w : V → V → ℝ) :
    G.tspWeight w =
      sInf {L : ℝ | ∃ (u : V) (p : G.Walk u u), p.IsSpanningTour ∧ p.weight w = L} := by
  unfold tspWeight; rfl

@[simp, grind =]
theorem tspWeight_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (w : V → V → ℝ) : G.tspWeight w = 0 := by
  rw [tspWeight_def]
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hemp : {L : ℝ | ∃ (u : V) (p : G.Walk u u), p.IsSpanningTour ∧ p.weight w = L} = ∅ := by
      ext L; simp
    rw [hemp, Real.sInf_empty]
  · obtain ⟨u₀⟩ := hNE
    have hset : {L : ℝ | ∃ (u : V) (p : G.Walk u u), p.IsSpanningTour ∧ p.weight w = L} = {0} := by
      ext L; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, fun hL ↦ hL ▸ ⟨u₀, .nil, fun v ↦ by simp [Subsingleton.elim v u₀], rfl⟩⟩
      rintro ⟨_, p, -, rfl⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim (G.ne_of_adj hadj (Subsingleton.elim _ _))
    rw [hset, csInf_singleton]

/-- `SimpleGraph.tspWeight` vanishes on an empty vertex type. -/
theorem tspWeight_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (w : V → V → ℝ) :
    G.tspWeight w = 0 := tspWeight_of_subsingleton G w

/-- `SimpleGraph.tspWeight` is nonnegative whenever `w` is nonnegative on edges of `G`. -/
theorem tspWeight_nonneg (G : SimpleGraph V) {w : V → V → ℝ}
    (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) : 0 ≤ G.tspWeight w :=
  Real.sInf_nonneg fun _ ⟨_, p, _, hL⟩ ↦ hL ▸ p.weight_nonneg hw_nonneg

/-- `SimpleGraph.tspWeight` is at most the weight of any spanning tour when edge weights are
nonnegative. -/
theorem tspWeight_le_weight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) {u : V} {p : G.Walk u u}
    (hp : p.IsSpanningTour) : G.tspWeight w ≤ p.weight w :=
  csInf_le ⟨0, fun _ ⟨_, q, _, hL⟩ ↦ hL ▸ q.weight_nonneg hw_nonneg⟩ ⟨u, p, hp, rfl⟩

end SpanningTour

/-! ### 3. Tree Double-Traversal Identity and MST–TSP Two-Approximation -/

section TreeAndMstTsp

variable {V : Type*}

private lemma exists_tree_tour_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W], Fintype.card W = n → ∀ (T : SimpleGraph W)
      [Fintype T.edgeSet], T.IsTree → ∀ (w : W → W → ℝ), (∀ x y, w x y = w y x) →
      ∃ (u : W) (p : T.Walk u u), p.IsSpanningTour ∧
        p.weight w = 2 * ∑ e ∈ T.edgeFinset, sym2Weight w e
  | 0, W, _, hcard, _, _, hT, _, _ => by
    have hpos : 0 < Fintype.card W := @Fintype.card_pos W _ hT.connected.nonempty; omega
  | 1, W, _, hcard, T, _, hT, _, _ => by
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨u₀⟩ := hT.connected.nonempty
    have hemp : T.edgeFinset = ∅ := Finset.card_eq_zero.mp (by have := hT.card_edgeFinset; omega)
    exact ⟨u₀, .nil, fun v ↦ by simp [hsub.elim v u₀], by simp [hemp]⟩
  | n + 2, W, _, hcard, T, _, hT, w, hw_symm => by
    classical
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, hv_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hvu, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv_deg
    have huv : u ≠ v := T.ne_of_adj hvu.symm
    let W' := ({v}ᶜ : Set W)
    let T' : SimpleGraph W' := T.induce {v}ᶜ
    have hT'_tree : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv_deg, hT.isAcyclic.induce {v}ᶜ⟩
    have hcard' : Fintype.card W' = n + 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase v) fun x ↦ by simp [W'],
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]; rfl
    let w' : W' → W' → ℝ := fun x y ↦ w x.1 y.1
    obtain ⟨_, q', hq'_span, hq'_wt⟩ :=
      exists_tree_tour_aux (n + 1) hcard' T' hT'_tree w' (fun x y ↦ hw_symm x.1 y.1)
    let u' : W' := ⟨u, huv⟩
    let q₀ : T'.Walk u' u' := q'.rotate u' (hq'_span u')
    let emb : T' →g T := ⟨Subtype.val, fun h ↦ h⟩
    let q₁ : T.Walk u u := q₀.map emb
    let p : T.Walk u u := .cons hvu.symm (.cons hvu q₁)
    refine ⟨u, p, fun x ↦ ?_, ?_⟩
    · by_cases hxv : x = v
      · subst hxv; simp [p]
      · have hxq₁ : x ∈ q₁.support := by
          dsimp only [q₁]; rw [Walk.support_map]
          exact List.mem_map_of_mem (f := emb) ((hq'_span.rotate (hq'_span u')) ⟨x, hxv⟩)
        simp [p, hxq₁]
    · let φ : Sym2 W' ↪ Sym2 W := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
      have hnot_mem : s(u, v) ∉ T'.edgeFinset.map φ := by
        rw [Finset.mem_map]; exact not_exists.mpr (Sym2.ind fun a b ⟨_, heq⟩ ↦
          (Sym2.eq_iff.mp heq).elim (fun ⟨_, hb⟩ ↦ b.2 hb) (fun ⟨ha, _⟩ ↦ a.2 ha))
      have hedge_eq : T.edgeFinset = insert s(u, v) (T'.edgeFinset.map φ) := by
        ext e; rw [Finset.mem_insert, Finset.mem_map, mem_edgeFinset]
        refine Sym2.ind (fun a b ↦ ⟨fun hab ↦ ?_, ?_⟩) e
        · rw [T.mem_edgeSet] at hab
          by_cases hav : a = v
          · subst hav; exact Or.inl (by rw [hu_uniq b hab, Sym2.eq_swap])
          · by_cases hbv : b = v
            · subst hbv; exact Or.inl (by rw [hu_uniq a hab.symm])
            · exact Or.inr ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), mem_edgeFinset.mpr (T'.mem_edgeSet.mpr hab), rfl⟩
        · rintro (heq | h)
          · rw [heq]; exact T.mem_edgeSet.mpr hvu.symm
          · exact Exists.elim h (Sym2.ind fun x y ⟨he', heq⟩ ↦
              heq ▸ T.mem_edgeSet.mpr (T'.mem_edgeSet.mp (mem_edgeFinset.mp he')))
      have hsum_edge : ∑ e ∈ T.edgeFinset, sym2Weight w e =
          sym2Weight w s(u, v) + ∑ e' ∈ T'.edgeFinset, sym2Weight w' e' := by
        rw [hedge_eq, Finset.sum_insert hnot_mem, Finset.sum_map]
        exact congrArg (sym2Weight w s(u, v) + ·)
          (Finset.sum_congr rfl fun e' _ ↦ sym2Weight_map_of_symm Subtype.val hw_symm e')
      have hq₁_wt := (q₀.weight_map emb w).trans (q'.weight_rotate w' (hq'_span u'))
      calc p.weight w = w u v + (w v u + q₁.weight w) := rfl
        _ = 2 * sym2Weight w s(u, v) + 2 * ∑ e' ∈ T'.edgeFinset, sym2Weight w' e' := by
          rw [hq₁_wt, hq'_wt, sym2Weight_mk_of_symm hw_symm u v, hw_symm v u]; ring
        _ = 2 * ∑ e ∈ T.edgeFinset, sym2Weight w e := by rw [hsum_edge]; ring

/-- Every finite tree `T` with symmetric edge weights admits a spanning tour of weight equal to
twice the total edge weight of `T`. -/
theorem IsTree.exists_isSpanningTour_weight_eq_two_mul [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x) :
    ∃ (u : V) (p : T.Walk u u), p.IsSpanningTour ∧
      p.weight w = 2 * ∑ e ∈ (Set.toFinite T.edgeSet).toFinset, sym2Weight w e := by
  let _ := Fintype.ofFinite V; classical
  obtain ⟨u, p, hp, hwt⟩ := exists_tree_tour_aux (Fintype.card V) rfl T hT w hw_symm
  refine ⟨u, p, hp, hwt.trans ?_⟩; congr 2; ext e; simp

/-- Every finite connected graph admits at least one spanning tour. -/
theorem Connected.exists_isSpanningTour [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ (u : V) (p : G.Walk u u), p.IsSpanningTour := by
  let _ := Fintype.ofFinite V
  obtain ⟨T⟩ := hG.nonempty_spanningTree
  obtain ⟨u, p, hp, -⟩ :=
    T.isTree.exists_isSpanningTour_weight_eq_two_mul (w := fun _ _ ↦ 0) (fun _ _ ↦ rfl)
  exact ⟨u, p.mapLe T.le, hp.mapLe T.le⟩

/-- Attainment of `SimpleGraph.tspWeight`: every finite connected graph with nonnegative edge
weights possesses a spanning tour attaining `G.tspWeight w`. -/
theorem exists_isSpanningTour_weight_eq_tspWeight [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {w : V → V → ℝ} (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) :
    ∃ (u : V) (p : G.Walk u u), p.IsSpanningTour ∧ p.weight w = G.tspWeight w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let B : ℕ := (Fintype.card V + 1) * Fintype.card V + 1
  let Cand := Σ u : V, {p : G.Walk u u // p.length < B}
  let S : Finset Cand := Finset.univ.filter (fun c ↦ c.2.1.IsSpanningTour)
  obtain ⟨u₀, p₀, hp₀⟩ := hG.exists_isSpanningTour
  obtain ⟨q₀, hq₀_span, -, hq₀_len⟩ := exists_isSpanningTour_length_le hw_nonneg p₀ hp₀
  have hS_ne : S.Nonempty :=
    ⟨⟨u₀, ⟨q₀, Nat.lt_succ_of_le hq₀_len⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀_span⟩⟩
  obtain ⟨c_min, hc_mem, hc_le⟩ := S.exists_min_image (fun c ↦ c.2.1.weight w) hS_ne
  have hc_span : c_min.2.1.IsSpanningTour := (Finset.mem_filter.mp hc_mem).2
  refine ⟨c_min.1, c_min.2.1, hc_span, le_antisymm ?_ (tspWeight_le_weight hw_nonneg hc_span)⟩
  refine le_csInf ⟨q₀.weight w, u₀, q₀, hq₀_span, rfl⟩ fun _ ⟨u, p, hp, hL⟩ ↦ ?_
  obtain ⟨q, hq_span, hq_wt, hq_len⟩ := exists_isSpanningTour_length_le hw_nonneg p hp
  exact hL ▸ (hc_le ⟨u, ⟨q, Nat.lt_succ_of_le hq_len⟩⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_span⟩)).trans hq_wt

/-- Universal greatest-lower-bound characterization of `SimpleGraph.tspWeight` on a finite
connected graph with nonnegative edge weights. -/
theorem le_tspWeight_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) {a : ℝ} :
    a ≤ G.tspWeight w ↔ ∀ (u : V) (p : G.Walk u u), p.IsSpanningTour → a ≤ p.weight w := by
  refine ⟨fun ha _ _ hp ↦ ha.trans (tspWeight_le_weight hw_nonneg hp), fun hall ↦ ?_⟩
  obtain ⟨u, p, hp, hwt⟩ := exists_isSpanningTour_weight_eq_tspWeight hG hw_nonneg
  exact hwt ▸ hall u p hp

private lemma reachable_deleteEdges_of_notMem_edges {G : SimpleGraph V} {e : Sym2 V} :
    ∀ {a b : V} (p : G.Walk a b), e ∉ p.edges → (G.deleteEdges {e}).Reachable a b
  | _, _, .nil, _ => Reachable.rfl
  | _, _, .cons hadj q, hnot => by
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hadj' : (G.deleteEdges {e}).Adj _ _ :=
      deleteEdges_adj.mpr ⟨hadj, Set.notMem_singleton_iff.mpr (Ne.symm hnot.1)⟩
    exact hadj'.reachable.trans (reachable_deleteEdges_of_notMem_edges q hnot.2)

private lemma IsTree.two_le_count_edges_of_isSpanningTour [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {p : T.Walk u u} (hp : p.IsSpanningTour) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : 2 ≤ p.edges.count e := by
  refine Sym2.ind (fun a b hab ↦ ?_) e he
  have hbr : ¬ (T.deleteEdges {s(a, b)}).Reachable a b :=
    isBridge_iff.mp ((isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) hab)
  have hcross : ∀ {x y : V} (q : T.Walk x y),
      (T.deleteEdges {s(a, b)}).Reachable a x → ¬ (T.deleteEdges {s(a, b)}).Reachable a y →
      1 ≤ q.edges.count s(a, b) := fun q hx hy ↦ by
    by_contra hlt
    exact hy (hx.trans (reachable_deleteEdges_of_notMem_edges q (List.count_eq_zero.mp (by omega))))
  by_cases hu : (T.deleteEdges {s(a, b)}).Reachable a u
  · have hb_mem : b ∈ p.support := hp b
    have hcnt := congrArg (fun q ↦ q.edges.count s(a, b)) (p.take_spec hb_mem)
    rw [Walk.edges_append, List.count_append] at hcnt
    have h1 := hcross (p.takeUntil b hb_mem) hu hbr
    have h2 := hcross (p.dropUntil b hb_mem).reverse hu hbr
    rw [Walk.edges_reverse, List.count_reverse] at h2; omega
  · have ha_mem : a ∈ p.support := hp a
    have hcnt := congrArg (fun q ↦ q.edges.count s(a, b)) (p.take_spec ha_mem)
    rw [Walk.edges_append, List.count_append] at hcnt
    have h1 := hcross (p.takeUntil a ha_mem).reverse Reachable.rfl hu
    have h2 := hcross (p.dropUntil a ha_mem) Reachable.rfl hu
    rw [Walk.edges_reverse, List.count_reverse] at h1; omega

private lemma sum_count_mul_le_list_map_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → ∀ (S : Finset α),
      ∑ x ∈ S, (l.count x : ℝ) * f x ≤ (l.map f).sum
  | [], _, _ => by simp
  | a :: t, hpos, S => by
    have ha : 0 ≤ f a := hpos a List.mem_cons_self
    have ih := sum_count_mul_le_list_map_sum f t (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)) S
    simp only [List.map_cons, List.sum_cons]
    by_cases haS : a ∈ S
    · have hstep :
          ∑ x ∈ S, ((a :: t).count x : ℝ) * f x = f a + ∑ x ∈ S, (t.count x : ℝ) * f x := by
        rw [← Finset.add_sum_erase S _ haS, ← Finset.add_sum_erase S _ haS]
        simp only [List.count_cons_self, Nat.cast_add, Nat.cast_one]
        have her : ∑ x ∈ S.erase a, ((a :: t).count x : ℝ) * f x =
            ∑ x ∈ S.erase a, (t.count x : ℝ) * f x :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hx).symm]
        rw [her]; ring
      linarith
    · have heq : ∑ x ∈ S, ((a :: t).count x : ℝ) * f x = ∑ x ∈ S, (t.count x : ℝ) * f x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [List.count_cons_of_ne (fun h : a = x ↦ haS (h ▸ hx))]
      linarith

/-- **Tree Double-Traversal Identity**: on any finite tree `T` with symmetric nonnegative edge
weights, `T.tspWeight w = 2 * T.connectedMstWeight hT.connected w`. -/
theorem IsTree.tspWeight_eq_two_mul_connectedMstWeight [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree)
    {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, T.Adj x y → 0 ≤ w x y) :
    T.tspWeight w = 2 * T.connectedMstWeight hT.connected w := by
  classical
  rw [hT.connectedMstWeight_eq_sum w]
  refine le_antisymm ?_ ?_
  · obtain ⟨_, p, hp, hwt⟩ := hT.exists_isSpanningTour_weight_eq_two_mul hw_symm
    exact (tspWeight_le_weight hw_nonneg hp).trans_eq hwt
  · rw [le_tspWeight_iff hT.connected hw_nonneg]; intro _ p hp
    rw [Walk.weight_eq_sum_edges hw_symm p, Finset.mul_sum]
    have hpos : ∀ e ∈ p.edges, 0 ≤ sym2Weight w e := fun _ he ↦
      sym2Weight_nonneg_of_mem_edgeSet le_rfl hw_nonneg (p.edges_subset_edgeSet he)
    refine (Finset.sum_le_sum fun e he ↦ ?_).trans
      (sum_count_mul_le_list_map_sum (sym2Weight w) p.edges hpos _)
    have he' := (Set.Finite.mem_toFinset _).mp he
    have hcnt : (2 : ℝ) ≤ (p.edges.count e : ℝ) := by
      exact_mod_cast hT.two_le_count_edges_of_isSpanningTour hp he'
    exact mul_le_mul_of_nonneg_right hcnt (sym2Weight_nonneg_of_mem_edgeSet le_rfl hw_nonneg he')

private lemma reachable_fromEdgeSet_edges_of_mem_support {G : SimpleGraph V} :
    ∀ {a b : V} (q : G.Walk a b) {v : V},
      v ∈ q.support → (fromEdgeSet {e | e ∈ q.edges}).Reachable a v
  | _, _, .nil, _, hv => by simp only [Walk.support_nil, List.mem_singleton] at hv; subst hv; rfl
  | a, _, .cons (v := c) hadj r, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv_r
    · exact Reachable.rfl
    · have hadj_e : (fromEdgeSet {e | e ∈ (Walk.cons hadj r).edges}).Adj a c := by
        rw [fromEdgeSet_adj]; exact ⟨by simp, G.ne_of_adj hadj⟩
      exact hadj_e.reachable.trans ((reachable_fromEdgeSet_edges_of_mem_support r hv_r).mono
        (fromEdgeSet_mono fun _ he ↦ List.mem_cons_of_mem _ he))

private lemma sum_toFinset_le_list_map_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum
  | [], _ => by simp
  | a :: t, hpos => by
    have ha : 0 ≤ f a := hpos a List.mem_cons_self
    have ih := sum_toFinset_le_list_map_sum f t fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    rw [List.toFinset_cons]; simp only [List.map_cons, List.sum_cons]
    by_cases hat : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem hat]; linarith
    · rw [Finset.sum_insert hat]; linarith

/-- **Lower MST–TSP Inequality**: on any finite connected graph with symmetric nonnegative edge
weights, `G.connectedMstWeight hG w ≤ G.tspWeight w`. -/
theorem connectedMstWeight_le_tspWeight [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) : G.connectedMstWeight hG w ≤ G.tspWeight w := by
  classical
  rw [le_tspWeight_iff hG hw_nonneg]; intro u p hp
  let H : SimpleGraph V := fromEdgeSet {e | e ∈ p.edges}
  have hHG : H ≤ G := by rw [fromEdgeSet_le]; exact fun _ he ↦ p.edges_subset_edgeSet he.1
  have : Nonempty V := ⟨u⟩
  have hH_conn : H.Connected := Connected.mk fun x y ↦
    (reachable_fromEdgeSet_edges_of_mem_support p (hp x)).symm.trans
      (reachable_fromEdgeSet_edges_of_mem_support p (hp y))
  have hpos : ∀ e ∈ p.edges, 0 ≤ sym2Weight w e := fun _ he ↦
    sym2Weight_nonneg_of_mem_edgeSet le_rfl hw_nonneg (p.edges_subset_edgeSet he)
  calc G.connectedMstWeight hG w ≤ ∑ e ∈ (Set.toFinite H.edgeSet).toFinset, sym2Weight w e :=
        connectedMstWeight_le_sum_of_connected_le hG hHG hH_conn hw_nonneg
    _ ≤ ∑ e ∈ p.edges.toFinset, sym2Weight w e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_)
          fun e he _ ↦ hpos e (List.mem_toFinset.mp he)
        rw [Set.Finite.mem_toFinset, edgeSet_fromEdgeSet] at he
        exact List.mem_toFinset.mpr he.1
    _ ≤ (p.edges.map (sym2Weight w)).sum := sum_toFinset_le_list_map_sum _ p.edges hpos
    _ = p.weight w := (Walk.weight_eq_sum_edges hw_symm p).symm

/-- **Upper MST–TSP Inequality**: on any finite connected graph with symmetric nonnegative edge
weights, `G.tspWeight w ≤ 2 * G.connectedMstWeight hG w`. -/
theorem tspWeight_le_two_mul_connectedMstWeight [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) : G.tspWeight w ≤ 2 * G.connectedMstWeight hG w := by
  obtain ⟨T, hT_wt⟩ := exists_spanningTree_weight_eq_connectedMstWeight hG w
  obtain ⟨_, p, hp, hp_wt⟩ := T.isTree.exists_isSpanningTour_weight_eq_two_mul hw_symm
  have hmap_wt : (p.mapLe T.le).weight w = p.weight w := by
    simpa [Walk.mapLe] using p.weight_map (Hom.ofLE T.le) w
  calc G.tspWeight w ≤ (p.mapLe T.le).weight w := tspWeight_le_weight hw_nonneg (hp.mapLe T.le)
    _ = 2 * G.connectedMstWeight hG w := by rw [hmap_wt, hp_wt, ← SpanningTree.weight_def, hT_wt]

/-- **Two-Sided MST–TSP Approximation**: on any finite connected graph with symmetric nonnegative
edge weights, `G.connectedMstWeight hG w ≤ G.tspWeight w ∧
  G.tspWeight w ≤ 2 * G.connectedMstWeight hG w`. -/
theorem connectedMstWeight_le_tspWeight_and_le_two_mul [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, G.Adj x y → 0 ≤ w x y) :
    G.connectedMstWeight hG w ≤ G.tspWeight w ∧ G.tspWeight w ≤ 2 * G.connectedMstWeight hG w :=
  ⟨connectedMstWeight_le_tspWeight hG hw_symm hw_nonneg,
   tspWeight_le_two_mul_connectedMstWeight hG hw_symm hw_nonneg⟩

end TreeAndMstTsp

/-! ### 4. Explicit `[Nontrivial]` Graph Witnesses on `Fin 3` -/

section GraphWitnesses

/-- The directed triangle walk `0 → 1 → 2 → 0` in `⊤ : SimpleGraph (Fin 3)`. -/
def triangleWalkFinThree : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))

/-- Positive `[Nontrivial]` witness for `SimpleGraph.Walk.IsSpanningTour`: `triangleWalkFinThree`
visits every vertex of `Fin 3`. -/
theorem isSpanningTour_triangleWalkFinThree : triangleWalkFinThree.IsSpanningTour := by
  intro v; fin_cases v <;> decide

/-- Negative `[Nontrivial]` witness for `SimpleGraph.Walk.IsSpanningTour`: the backtracking walk
`0 → 1 → 0` in `⊤ : SimpleGraph (Fin 3)` misses vertex `2`. -/
theorem not_isSpanningTour_backtrack_fin_three :
    ¬ (Walk.cons (v := (1 : Fin 3)) (by decide)
        (Walk.cons (by decide) Walk.nil) : (⊤ : SimpleGraph (Fin 3)).Walk 0 0).IsSpanningTour := by
  intro h; have h2 := h 2; simp at h2

/-- On `⊤ : SimpleGraph (Fin 3)` with unit edge weights, `connectedMstWeight = 2`. -/
theorem connectedMstWeight_top_fin_three_one :
    (⊤ : SimpleGraph (Fin 3)).connectedMstWeight connected_top (fun _ _ ↦ (1 : ℝ)) = 2 := by
  classical
  obtain ⟨T, hT⟩ := exists_spanningTree_weight_eq_connectedMstWeight
    (G := (⊤ : SimpleGraph (Fin 3))) connected_top (fun _ _ ↦ (1 : ℝ))
  rw [← hT, T.weight_eq_sum_edgeFinset]
  have hcard : T.toSimpleGraph.edgeFinset.card + 1 = 3 := by simpa using T.isTree.card_edgeFinset
  have hcard2 : T.toSimpleGraph.edgeFinset.card = 2 := by omega
  simp [sym2Weight_def, hcard2]

/-- On `⊤ : SimpleGraph (Fin 3)` with unit edge weights, `tspWeight = 3`, witnessing strictness on
both sides of `connectedMstWeight ≤ tspWeight ≤ 2 * connectedMstWeight` (`2 < 3 < 4`). -/
theorem tspWeight_top_fin_three_one :
    (⊤ : SimpleGraph (Fin 3)).tspWeight (fun _ _ ↦ (1 : ℝ)) = 3 := by
  have hnn : ∀ x y : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj x y → 0 ≤ (1 : ℝ) :=
    fun _ _ _ ↦ zero_le_one
  refine le_antisymm ?_ ?_
  · have hwt : triangleWalkFinThree.weight (fun _ _ ↦ (1 : ℝ)) = 3 := by
      simp [triangleWalkFinThree]; norm_num
    exact (tspWeight_le_weight hnn isSpanningTour_triangleWalkFinThree).trans_eq hwt
  · rw [le_tspWeight_iff connected_top hnn]; intro u p hp
    have hwt_len : ∀ {a b : Fin 3} (q : (⊤ : SimpleGraph (Fin 3)).Walk a b),
        q.weight (fun _ _ ↦ (1 : ℝ)) = (q.length : ℝ) := by
      intro _ _ q; induction q with
      | nil => simp
      | cons _ _ ih => simp only [Walk.weight_cons, Walk.length_cons, ih]; push_cast; ring
    rw [hwt_len]
    have hcard_supp : 3 ≤ p.support.toFinset.card := by
      have huniv : p.support.toFinset = Finset.univ := by ext x; simp [hp x]
      simp [huniv]
    have hle_supp := List.toFinset_card_le p.support
    rw [Walk.length_support] at hle_supp
    have hlen3 : 3 ≤ p.length := by
      by_contra hlt; have hlen2 : p.length = 2 := by omega
      cases p with
      | nil => simp at hlen2
      | @cons _ v _ _ q1 =>
        cases q1 with
        | nil => simp at hlen2
        | cons _ q2 =>
          cases q2 with
          | nil =>
            have hpair : ({v, u} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
            simp only [Walk.support_cons, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
              Finset.insert_empty] at hcard_supp
            rw [Finset.insert_eq_of_mem (by simp)] at hcard_supp; omega
          | cons _ _ => simp at hlen2
    exact_mod_cast hlen3

/-- Sharpness witness on `SimpleGraph.pathGraph 3` with unit edge weights: `tspWeight = 4`,
attaining `2 * connectedMstWeight = 4`. -/
theorem tspWeight_pathGraph_three_one :
    (pathGraph 3).tspWeight (fun _ _ ↦ (1 : ℝ)) = 4 := by
  classical
  have htree : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  rw [htree.tspWeight_eq_two_mul_connectedMstWeight (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one),
    htree.connectedMstWeight_eq_sum]
  have hcard : (pathGraph 3).edgeFinset.card + 1 = 3 := by simpa using htree.card_edgeFinset
  have heq : (Set.toFinite (pathGraph 3).edgeSet).toFinset = (pathGraph 3).edgeFinset := by
    ext e; simp
  have hcard2 : (pathGraph 3).edgeFinset.card = 2 := by omega
  simp only [heq, sym2Weight_def, Finset.sum_const, nsmul_eq_mul, hcard2]; norm_num

end GraphWitnesses
end SimpleGraph

namespace Metric

/-! ### 5. Metric MST, Metric TSP, and Cyclic Permutation Tour Equivalence -/

section MetricMstTsp

/-- Minimum spanning tree weight of a finite pseudometric space `T`, defined on `⊤ : SimpleGraph T`
with edge weight `dist` (and equal to `0` when `T` is empty). -/
noncomputable def metricMstWeight (T : Type*) [PseudoMetricSpace T] [Fintype T] : ℝ :=
  if h : 0 < Fintype.card T then
    (⊤ : SimpleGraph T).connectedMstWeight
      (@SimpleGraph.connected_top T (Fintype.card_pos_iff.mp h)) dist
  else 0

/-- Definitional expansion of `Metric.metricMstWeight`. -/
theorem metricMstWeight_def (T : Type*) [PseudoMetricSpace T] [Fintype T] :
    metricMstWeight T =
      if h : 0 < Fintype.card T then
        (⊤ : SimpleGraph T).connectedMstWeight
          (@SimpleGraph.connected_top T (Fintype.card_pos_iff.mp h)) dist
      else 0 := by rfl

/-- On a nonempty finite pseudometric space `T`, `Metric.metricMstWeight T` agrees with
`(⊤ : SimpleGraph T).connectedMstWeight SimpleGraph.connected_top dist`. -/
theorem metricMstWeight_eq_connectedMstWeight (T : Type*) [PseudoMetricSpace T] [Fintype T]
    [Nonempty T] :
    metricMstWeight T = (⊤ : SimpleGraph T).connectedMstWeight SimpleGraph.connected_top dist := by
  rw [metricMstWeight_def]; split_ifs with h
  · rfl
  · exact False.elim (h Fintype.card_pos)

/-- Traveling salesman tour weight of a pseudometric space `T`, defined on the complete
graph `⊤ : SimpleGraph T` with edge weight `dist`. -/
noncomputable def metricTspWeight (T : Type*) [PseudoMetricSpace T] : ℝ :=
  (⊤ : SimpleGraph T).tspWeight dist

/-- Definitional expansion of `Metric.metricTspWeight`. -/
theorem metricTspWeight_def (T : Type*) [PseudoMetricSpace T] :
    metricTspWeight T = (⊤ : SimpleGraph T).tspWeight dist := by rfl

@[simp, grind =]
theorem metricMstWeight_of_subsingleton (T : Type*) [PseudoMetricSpace T] [Fintype T]
    [Subsingleton T] : metricMstWeight T = 0 := by
  rw [metricMstWeight_def]; split_ifs
  · exact SimpleGraph.connectedMstWeight_of_subsingleton _ _
  · rfl

/-- `Metric.metricMstWeight` vanishes on an empty pseudometric space. -/
theorem metricMstWeight_of_isEmpty (T : Type*) [PseudoMetricSpace T] [Fintype T] [IsEmpty T] :
    metricMstWeight T = 0 := metricMstWeight_of_subsingleton T

@[simp, grind =]
theorem metricTspWeight_of_subsingleton (T : Type*) [PseudoMetricSpace T]
    [Subsingleton T] : metricTspWeight T = 0 :=
  SimpleGraph.tspWeight_of_subsingleton (⊤ : SimpleGraph T) dist

/-- `Metric.metricTspWeight` vanishes on an empty pseudometric space. -/
theorem metricTspWeight_of_isEmpty (T : Type*) [PseudoMetricSpace T] [IsEmpty T] :
    metricTspWeight T = 0 := metricTspWeight_of_subsingleton T

/-- `Metric.metricMstWeight` is nonnegative on every finite pseudometric space. -/
theorem metricMstWeight_nonneg (T : Type*) [PseudoMetricSpace T] [Fintype T] :
    0 ≤ metricMstWeight T := by
  rw [metricMstWeight_def]; split_ifs
  · exact SimpleGraph.connectedMstWeight_nonneg _ (fun _ _ _ ↦ dist_nonneg)
  · exact le_rfl

/-- `Metric.metricTspWeight` is nonnegative on every pseudometric space. -/
theorem metricTspWeight_nonneg (T : Type*) [PseudoMetricSpace T] :
    0 ≤ metricTspWeight T :=
  SimpleGraph.tspWeight_nonneg (⊤ : SimpleGraph T) (fun _ _ _ ↦ dist_nonneg)

/-- For every finite pseudometric space `T`,
`Metric.metricMstWeight T ≤ Metric.metricTspWeight T`. -/
theorem metricMstWeight_le_metricTspWeight (T : Type*) [PseudoMetricSpace T] [Fintype T] :
    metricMstWeight T ≤ metricTspWeight T := by
  rcases isEmpty_or_nonempty T with _ | _
  · simp
  · rw [metricMstWeight_eq_connectedMstWeight, metricTspWeight_def]
    exact SimpleGraph.connectedMstWeight_le_tspWeight SimpleGraph.connected_top dist_comm
      (fun _ _ _ ↦ dist_nonneg)

/-- For every finite pseudometric space `T`,
`Metric.metricTspWeight T ≤ 2 * Metric.metricMstWeight T`. -/
theorem metricTspWeight_le_two_mul_metricMstWeight (T : Type*) [PseudoMetricSpace T] [Fintype T] :
    metricTspWeight T ≤ 2 * metricMstWeight T := by
  rcases isEmpty_or_nonempty T with _ | _
  · simp
  · rw [metricMstWeight_eq_connectedMstWeight, metricTspWeight_def]
    exact SimpleGraph.tspWeight_le_two_mul_connectedMstWeight SimpleGraph.connected_top dist_comm
      (fun _ _ _ ↦ dist_nonneg)

private lemma metricMstWeight_le_of_isometryEquiv {T T' : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace T'] [Fintype T] [Fintype T'] (e : T ≃ᵢ T') :
    metricMstWeight T' ≤ metricMstWeight T := by
  rcases isEmpty_or_nonempty T with _ | hNE
  · have : IsEmpty T' := e.toEquiv.symm.isEmpty; simp
  · have : Nonempty T' := hNE.map e
    rw [metricMstWeight_eq_connectedMstWeight T, metricMstWeight_eq_connectedMstWeight T',
      SimpleGraph.le_connectedMstWeight_iff]; intro S; classical
    let H' : SimpleGraph T' := S.toSimpleGraph.map e.toEquiv.toEmbedding
    have hIso : S.toSimpleGraph ≃g H' := SimpleGraph.Iso.map e.toEquiv S.toSimpleGraph
    let S' : (⊤ : SimpleGraph T').SpanningTree := ⟨H', le_top, hIso.isTree_iff.mp S.isTree⟩
    refine (SimpleGraph.connectedMstWeight_le_weight _ _ S').trans_eq ?_
    rw [S.weight_eq_sum_edgeFinset, S'.weight_eq_sum_edgeFinset]
    let φ : Sym2 T ↪ Sym2 T' := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
    have hedge : H'.edgeFinset = S.toSimpleGraph.edgeFinset.map φ := by
      ext x'; rw [SimpleGraph.mem_edgeFinset, Finset.mem_map]
      refine Sym2.ind (fun a' b' ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩) x'
      · rw [H'.mem_edgeSet, SimpleGraph.map_adj] at h
        obtain ⟨u, v, huv, ha, hb⟩ := h
        exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (S.toSimpleGraph.mem_edgeSet.mpr huv),
          Sym2.eq_iff.mpr (Or.inl ⟨ha, hb⟩)⟩
      · exact Exists.elim h (Sym2.ind fun u v ⟨hx, heq⟩ ↦ by
          have hmem := S.toSimpleGraph.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hx)
          rw [← heq]
          change s(e u, e v) ∈ H'.edgeSet
          rw [H'.mem_edgeSet, SimpleGraph.map_adj]
          exact ⟨u, v, hmem, rfl, rfl⟩)
    rw [hedge, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦
      (SimpleGraph.sym2Weight_map_of_symm (w := dist) e dist_comm x).trans
        (by simp [SimpleGraph.sym2Weight_def, e.dist_eq])

/-- Isometric bijections preserve `Metric.metricMstWeight`. -/
theorem metricMstWeight_eq_of_isometryEquiv {T T' : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace T'] [Fintype T] [Fintype T'] (e : T ≃ᵢ T') :
    metricMstWeight T = metricMstWeight T' :=
  le_antisymm (metricMstWeight_le_of_isometryEquiv e.symm)
    (metricMstWeight_le_of_isometryEquiv e)

end MetricMstTsp

section HamiltonianEquivalence

private def chainDist {T : Type*} [PseudoMetricSpace T] : List T → ℝ
  | [] | [_] => 0
  | a :: b :: rest => dist a b + chainDist (b :: rest)

private lemma chainDist_nonneg {T : Type*} [PseudoMetricSpace T] : ∀ l : List T, 0 ≤ chainDist l
  | [] | [_] => le_rfl
  | _ :: b :: rest => add_nonneg dist_nonneg (chainDist_nonneg (b :: rest))

private lemma chainDist_cons_le_of_sublist {T : Type*} [PseudoMetricSpace T] {l₁ l₂ : List T}
    (h : List.Sublist l₁ l₂) : ∀ a : T, chainDist (a :: l₁) ≤ chainDist (a :: l₂) := by
  induction h with
  | slnil => intro _; exact le_rfl
  | @cons l₁ l₂ b _ ih =>
    intro a; rcases l₁ with _ | ⟨c, t⟩
    · exact (rfl : chainDist [a] = 0).trans_le (add_nonneg dist_nonneg (chainDist_nonneg (b :: l₂)))
    · have ihb := ih b; have htri := dist_triangle a b c
      simp only [chainDist] at ihb ⊢; linarith
  | cons_cons b _ ih => intro a; have ihb := ih b; simp only [chainDist]; linarith

private lemma chainDist_cons_support {T : Type*} [PseudoMetricSpace T] {G : SimpleGraph T} :
    ∀ {c b : T} (r : G.Walk c b) (a : T),
      chainDist (a :: r.support) = dist a c + chainDist r.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _, _ => rfl

private lemma chainDist_support_eq_weight {T : Type*} [PseudoMetricSpace T] {G : SimpleGraph T} :
    ∀ {a b : T} (p : G.Walk a b), chainDist p.support = p.weight dist
  | _, _, .nil => rfl
  | a, _, .cons _ r => by
    rw [SimpleGraph.Walk.support_cons, chainDist_cons_support r a, SimpleGraph.Walk.weight_cons,
      chainDist_support_eq_weight r]

private lemma exists_support_eq_append_end {T : Type*} {G : SimpleGraph T} :
    ∀ {a b : T} (q : G.Walk a b), ∃ init : List T, q.support = init ++ [b]
  | _, _, .nil => ⟨[], rfl⟩
  | a, _, .cons _ s => by
    obtain ⟨init, hs⟩ := exists_support_eq_append_end s; exact ⟨a :: init, by simp [hs]⟩

private lemma chainDist_append_pair {T : Type*} [PseudoMetricSpace T] :
    ∀ (l : List T) (a b : T), chainDist (l ++ [a, b]) = chainDist (l ++ [a]) + dist a b
  | [], _, _ => by simp [chainDist]
  | [_], _, _ => by simp [chainDist]
  | _ :: y :: rest, a, b => by
    have ih := chainDist_append_pair (y :: rest) a b
    simp only [List.cons_append, chainDist] at ih ⊢; linarith

private lemma chainDist_map_range_succ {T : Type*} [PseudoMetricSpace T] (f : ℕ → T) :
    ∀ k : ℕ, chainDist ((List.range (k + 1)).map f) = ∑ j ∈ Finset.range k, dist (f j) (f (j + 1))
  | 0 => by simp [chainDist]
  | k + 1 => by
    rw [Finset.sum_range_succ, ← chainDist_map_range_succ f k]
    have hr : List.range (k + 1 + 1) = List.range k ++ [k, k + 1] := by
      rw [List.range_succ, List.range_succ, List.append_assoc]; rfl
    rw [hr, List.range_succ, List.map_append, List.map_append]
    exact chainDist_append_pair ((List.range k).map f) (f k) (f (k + 1))

private def prefixTopWalk {T : Type*} (f : ℕ → T) (hf : ∀ k, f k ≠ f (k + 1)) :
    ∀ k : ℕ, (⊤ : SimpleGraph T).Walk (f 0) (f k)
  | 0 => .nil
  | k + 1 => (prefixTopWalk f hf k).concat (hf k)

private lemma prefixTopWalk_mem_support {T : Type*} (f : ℕ → T) (hf : ∀ k, f k ≠ f (k + 1)) :
    ∀ {k j : ℕ}, j ≤ k → f j ∈ (prefixTopWalk f hf k).support
  | 0, j, hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; simp [prefixTopWalk]
  | k + 1, j, hj => by
    rcases Nat.of_le_succ hj with hjk | rfl
    · exact SimpleGraph.Walk.support_subset_support_concat _ _ (prefixTopWalk_mem_support f hf hjk)
    · exact (prefixTopWalk f hf (k + 1)).end_mem_support

private lemma prefixTopWalk_weight {T : Type*} [PseudoMetricSpace T] (f : ℕ → T)
    (hf : ∀ k, f k ≠ f (k + 1)) :
    ∀ k : ℕ, (prefixTopWalk f hf k).weight dist = ∑ j ∈ Finset.range k, dist (f j) (f (j + 1))
  | 0 => by simp [prefixTopWalk]
  | k + 1 => by
    rw [prefixTopWalk, SimpleGraph.Walk.weight_concat, prefixTopWalk_weight f hf k,
      Finset.sum_range_succ]

private lemma mod_succ_ne_mod {N : ℕ} (hN : 2 ≤ N) (k : ℕ) : (k + 1) % N ≠ k % N := by
  have hklt : k % N < N := Nat.mod_lt k (by omega)
  have hadd : (k + 1) % N = (k % N + 1 % N) % N := Nat.add_mod k 1 N
  rw [Nat.mod_eq_of_lt (by omega : 1 < N)] at hadd
  by_cases hk1 : k % N + 1 < N
  · rw [hadd, Nat.mod_eq_of_lt hk1]; omega
  · have hk_eq : k % N = N - 1 := by omega
    rw [hadd, hk_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega

/-- **Cyclic Permutation Tour Representation of Metric TSP**: for any finite pseudometric space
`T` and any equivalence `e : Fin n ≃ T`, `Metric.metricTspWeight T` equals
`ProbabilityTheory.euclideanTourLength e`. -/
theorem metricTspWeight_eq_euclideanTourLength {T : Type*} [PseudoMetricSpace T]
    {n : ℕ} (e : Fin n ≃ T) :
    metricTspWeight T = ProbabilityTheory.euclideanTourLength e := by
  have : Fintype T := Fintype.ofEquiv (Fin n) e
  rcases n with _ | _ | m
  · have : IsEmpty T := e.symm.isEmpty
    rw [metricTspWeight_of_isEmpty, ProbabilityTheory.euclideanTourLength_zero]
  · have : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_iff_le_one.mpr le_rfl
    have : Subsingleton T := e.symm.subsingleton
    rw [metricTspWeight_of_subsingleton, ProbabilityTheory.euclideanTourLength_one]
  · classical
    let N := m + 2
    have hN2 : 2 ≤ N := by omega
    have : Nonempty T := ⟨e 0⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨σ, hσ⟩ := ProbabilityTheory.exists_perm_euclideanTourLength_eq e
      let f : ℕ → T := fun k ↦ e (σ ⟨k % N, Nat.mod_lt k (by omega)⟩)
      have hf : ∀ k, f k ≠ f (k + 1) := fun k heq ↦
        mod_succ_ne_mod hN2 k (congrArg Fin.val (σ.injective (e.injective heq))).symm
      have hfN : f N = f 0 := by simp [f]
      let p : (⊤ : SimpleGraph T).Walk (f 0) (f 0) := (prefixTopWalk f hf N).copy rfl hfN
      have hp_span : p.IsSpanningTour := fun v ↦ by
        obtain ⟨i, rfl⟩ := e.surjective v
        obtain ⟨j, rfl⟩ := σ.surjective i
        have hfj : f j.1 = e (σ j) := by
          dsimp only [f]; congr 2; ext; exact Nat.mod_eq_of_lt j.2
        rw [SimpleGraph.Walk.support_copy, ← hfj]
        exact prefixTopWalk_mem_support f hf j.2.le
      have hp_wt : p.weight dist = ProbabilityTheory.cycleTourLength e σ := by
        rw [SimpleGraph.Walk.weight_copy dist _ rfl hfN, prefixTopWalk_weight,
          ProbabilityTheory.cycleTourLength_def]
        have hcongr : ∑ i : Fin N, dist (e (σ i)) (e (σ ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩)) =
            ∑ i : Fin N, dist (f i.1) (f (i.1 + 1)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [f]; congr 2; ext; simp [Nat.mod_eq_of_lt i.2]
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ dist (f k) (f (k + 1))) N]
      exact (SimpleGraph.tspWeight_le_weight (fun _ _ _ ↦ dist_nonneg) hp_span).trans_eq
        (hp_wt.trans hσ)
    · rw [metricTspWeight_def,
        SimpleGraph.le_tspWeight_iff SimpleGraph.connected_top (fun _ _ _ ↦ dist_nonneg)]
      intro u p hp
      rcases p with _ | ⟨hadj, r⟩
      · have hu0 : e 0 = u := by simpa using hp (e 0)
        have hu1 : e 1 = u := by simpa using hp (e 1)
        have h01 : (0 : Fin N) ≠ 1 := Fin.ne_of_val_ne (by simp [N])
        exact False.elim (h01 (e.injective (hu0.trans hu1.symm)))
      · obtain ⟨rev, hrev_eq⟩ := exists_support_eq_append_end r
        let mid : List T := (rev.filter (· ≠ u)).dedup
        have hmid_sub : List.Sublist mid rev :=
          List.Sublist.trans (List.dedup_sublist _) List.filter_sublist
        have hchain_le : chainDist (u :: (mid ++ [u])) ≤
            (SimpleGraph.Walk.cons hadj r).weight dist := by
          rw [← chainDist_support_eq_weight (SimpleGraph.Walk.cons hadj r),
            SimpleGraph.Walk.support_cons, hrev_eq]
          exact chainDist_cons_le_of_sublist (hmid_sub.append_right [u]) u
        let L : List T := u :: mid
        have hL_nodup : L.Nodup := List.nodup_cons.mpr ⟨by simp [mid], List.nodup_dedup _⟩
        have hL_mem : ∀ x : T, x ∈ L := fun x ↦ by
          by_cases hxu : x = u
          · exact hxu ▸ List.mem_cons_self
          · have hxp := hp x
            rw [SimpleGraph.Walk.support_cons, hrev_eq] at hxp
            rcases List.mem_cons.mp hxp with rfl | hxp'
            · exact False.elim (hxu rfl)
            · rcases List.mem_append.mp hxp' with hrev_x | hx_u
              · exact List.mem_cons_of_mem u
                  (List.mem_dedup.mpr (List.mem_filter.mpr ⟨hrev_x, decide_eq_true hxu⟩))
              · exact False.elim (hxu (List.mem_singleton.mp hx_u))
        have hcardT : Fintype.card T = N := (Fintype.card_congr e.symm).trans (Fintype.card_fin N)
        have hL_len : L.length = N := by
          have hfin : L.toFinset = Finset.univ := by ext x; simp [hL_mem x]
          rw [← List.toFinset_card_of_nodup hL_nodup, hfin, Finset.card_univ, hcardT]
        let g : Fin N → T := fun i ↦ L.get (finCongr hL_len.symm i)
        have hg_inj : Function.Injective g :=
          (List.nodup_iff_injective_get.mp hL_nodup).comp (finCongr hL_len.symm).injective
        have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, (Fintype.card_fin N).trans hcardT.symm⟩
        let σ : Equiv.Perm (Fin N) := (Equiv.ofBijective g hg_bij).trans e.symm
        have heσ : ∀ i : Fin N, e (σ i) = g i := fun i ↦ e.apply_symm_apply (g i)
        let f' : ℕ → T := fun k ↦ if hk : k < N then g ⟨k, hk⟩ else u
        have hlist_eq : L ++ [u] = (List.range (N + 1)).map f' := by
          refine List.ext_getElem (by simp [hL_len]) fun k hk₁ _ ↦ ?_
          simp only [List.getElem_map, List.getElem_range, f']
          split_ifs with hkN
          · rw [List.getElem_append_left (hL_len ▸ hkN)]; rfl
          · have hkeq : k = N := by simp [hL_len] at hk₁; omega
            subst hkeq; simp [hL_len]
        have hcyc_eq : ProbabilityTheory.cycleTourLength e σ = chainDist (L ++ [u]) := by
          rw [hlist_eq, chainDist_map_range_succ, ProbabilityTheory.cycleTourLength_def,
            ← Fin.sum_univ_eq_sum_range (fun k ↦ dist (f' k) (f' (k + 1))) N]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [f']
          split_ifs with hi hi1
          · rw [heσ i, heσ]; congr 1; congr 1; ext; exact Nat.mod_eq_of_lt hi1
          · have hieq : i.1 + 1 = m + 2 := by omega
            have hg0 : g 0 = u := rfl
            rw [heσ i, heσ, ← hg0]; congr 1; congr 1; ext; simp [hieq]
          · exact False.elim (hi i.2)
          · exact False.elim (hi i.2)
        exact (ProbabilityTheory.euclideanTourLength_le_cycleTourLength e σ).trans
          (hcyc_eq.trans_le hchain_le)

/-- Isometric bijections preserve `Metric.metricTspWeight`. -/
theorem metricTspWeight_eq_of_isometryEquiv {T T' : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace T'] [Finite T] (e : T ≃ᵢ T') :
    metricTspWeight T = metricTspWeight T' := by
  have : Fintype T := Fintype.ofFinite T
  let φ : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let φ' : Fin (Fintype.card T) ≃ T' := φ.trans e.toEquiv
  rw [metricTspWeight_eq_euclideanTourLength φ,
    metricTspWeight_eq_euclideanTourLength φ']
  have hcyc : ∀ σ : Equiv.Perm (Fin (Fintype.card T)),
      ProbabilityTheory.cycleTourLength φ σ = ProbabilityTheory.cycleTourLength φ' σ := fun σ ↦ by
    rw [ProbabilityTheory.cycleTourLength_def, ProbabilityTheory.cycleTourLength_def]
    exact Finset.sum_congr rfl fun i _ ↦
      (e.dist_eq (φ (σ i)) (φ (σ ⟨(i.1 + 1) % Fintype.card T, _⟩))).symm
  refine le_antisymm
    (ProbabilityTheory.le_euclideanTourLength_iff.mpr fun σ ↦
      hcyc σ ▸ ProbabilityTheory.euclideanTourLength_le_cycleTourLength φ σ)
    (ProbabilityTheory.le_euclideanTourLength_iff.mpr fun σ ↦
      (hcyc σ).symm ▸ ProbabilityTheory.euclideanTourLength_le_cycleTourLength φ' σ)

end HamiltonianEquivalence

end Metric
