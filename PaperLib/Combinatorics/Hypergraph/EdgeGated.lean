module

public import PaperLib.Combinatorics.Hypergraph.Metric

/-!
# Edge-Gated Hypergraphs, Closer-Vertex Partitions, and the Djoković–Winkler Relation $\Theta$

Metric theory of edge-gated hypergraphs, closer-vertex sets and edge partitions, and the
Djoković–Winkler relation $\Theta$ on set-based undirected hypergraphs (`Hypergraph V`):
unique vertex gates in hyperedges, linearity and isometric-subhypergraph permanence of edge-gated
hypergraphs, `2`-uniform bipartite equivalence, closer-vertex partitions and the
Burosch–Ceccherini edge-intersection dichotomy, and the Djoković–Winkler relation $\Theta$ with
its partition-equality characterization under block convexity.

## Main declarations

- `Hypergraph.IsGateInEdge`, `Hypergraph.IsGateInEdge.unique`,
  `Hypergraph.isGateInEdge_self_of_mem`, `Hypergraph.IsConnected.isGateInEdge_iff_dist`: unique
  vertex gates in hyperedges.
- `Hypergraph.IsEdgeGated`, `Hypergraph.IsEdgeGated.existsUnique_gate`,
  `Hypergraph.IsEdgeGated.hasNonemptyEdges`,
  `Hypergraph.IsEdgeGated.isConnected_of_edgeSet_nonempty`, `Hypergraph.IsEdgeGated.isLinear`,
  `Hypergraph.IsEdgeGated.of_isIsometricSubhypergraph`, `Hypergraph.Iso.isEdgeGated_iff`,
  `Hypergraph.IsConnected.isEdgeGated_iff_primalGraph_isBipartite`: edge-gated hypergraphs,
  permanence, and `2`-uniform bipartite equivalence.
- `Hypergraph.closerSet`, `Hypergraph.edgeCloserSet`, `Hypergraph.edgePartition`,
  `Hypergraph.IsEdgeGated.mem_edgeCloserSet_iff_isGateInEdge`,
  `Hypergraph.IsEdgeGated.isPartition_edgePartition`,
  `Hypergraph.IsEdgeGated.edge_inter_edgeCloserSet_dichotomy`,
  `Hypergraph.IsEdgeGated.edge_inter_edgeCloserSet_ncard_dichotomy`: closer-vertex sets,
  closer-vertex partitions, and the edge-intersection dichotomy.
- `Hypergraph.Theta`, `Hypergraph.Theta.refl`,
  `Hypergraph.IsEdgeGated.theta_iff_forall_existsUnique`, `Hypergraph.IsEdgeGated.theta_symm`,
  `Hypergraph.IsEdgeGated.theta_symm_of_isUniform`, `Hypergraph.Iso.theta_iff`,
  `Hypergraph.IsEdgeGated.theta_iff_edgePartition_eq`,
  `Hypergraph.IsEdgeGated.theta_iff_edgePartition_eq_of_isUniform`,
  `Hypergraph.IsEdgeGated.theta_trans_of_convex`,
  `Hypergraph.IsEdgeGated.theta_trans_of_convex_isUniform`: the Djoković–Winkler relation $\Theta$
  and partition-equality characterization under block convexity.
- `Hypergraph.exists_isEdgeGated_and_not_isEdgeGated`,
  `Hypergraph.exists_theta_ne_and_not_theta`: `[Nontrivial]` witnesses on `Fin 4` and `Fin 3`.
-/

@[expose] public section

namespace Hypergraph

section EdgeGated

variable {V W : Type*}

/-- A vertex `g` is a *gate* of `x` in `e` if `g ∈ e`, `x` and `g` are mutually reachable in `H`,
and `H.edist x a = H.edist x g + 1` for every `a ∈ e` with `a ≠ g`. -/
def IsGateInEdge (H : Hypergraph V) (x : V) (e : Set V) (g : V) : Prop :=
  g ∈ e ∧ H.VertReachable x g ∧ ∀ a ∈ e, a ≠ g → H.edist x a = H.edist x g + 1

/-- Definitional unfolding of `Hypergraph.IsGateInEdge`. -/
lemma isGateInEdge_def (H : Hypergraph V) (x : V) (e : Set V) (g : V) :
    H.IsGateInEdge x e g ↔
      g ∈ e ∧ H.VertReachable x g ∧ ∀ a ∈ e, a ≠ g → H.edist x a = H.edist x g + 1 := Iff.rfl

/-- A gate `g` of `x` in `e` belongs to `e`. -/
theorem IsGateInEdge.mem {H : Hypergraph V} {x : V} {e : Set V} {g : V}
    (hg : H.IsGateInEdge x e g) : g ∈ e := hg.1

/-- A vertex `x` is reachable from its gate `g` in `e`. -/
theorem IsGateInEdge.vertReachable {H : Hypergraph V} {x : V} {e : Set V} {g : V}
    (hg : H.IsGateInEdge x e g) : H.VertReachable x g := hg.2.1

/-- For any `a ∈ e` distinct from the gate `g` of `x` in `e`, `H.edist x a = H.edist x g + 1`. -/
theorem IsGateInEdge.edist_eq_add_one {H : Hypergraph V} {x : V} {e : Set V} {g : V}
    (hg : H.IsGateInEdge x e g) {a : V} (ha : a ∈ e) (hne : a ≠ g) :
    H.edist x a = H.edist x g + 1 := hg.2.2 a ha hne

/-- For any `a ∈ e` distinct from the gate `g` of `x` in `e`, `H.dist x a = H.dist x g + 1`. -/
theorem IsGateInEdge.dist_eq_add_one {H : Hypergraph V} {x : V} {e : Set V} {g : V}
    (hg : H.IsGateInEdge x e g) {a : V} (ha : a ∈ e) (hne : a ≠ g) :
    H.dist x a = H.dist x g + 1 := by
  have hed := hg.edist_eq_add_one ha hne
  rw [H.edist_eq_coe_dist hg.vertReachable, ← Nat.cast_one, ← Nat.cast_add] at hed
  rw [dist_def, hed, ENat.toNat_natCast]

/-- The gate of a vertex `x` in a set `e` is unique whenever it exists. -/
theorem IsGateInEdge.unique {H : Hypergraph V} {x : V} {e : Set V} {g₁ g₂ : V}
    (h₁ : H.IsGateInEdge x e g₁) (h₂ : H.IsGateInEdge x e g₂) : g₁ = g₂ := by
  by_contra hne
  have h12 := h₁.dist_eq_add_one h₂.mem (Ne.symm hne)
  have h21 := h₂.dist_eq_add_one h₁.mem hne
  omega

/-- Every vertex belonging to a hyperedge `e ∈ E(H)` is its own gate in `e`. -/
theorem isGateInEdge_self_of_mem {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) {x : V}
    (hx : x ∈ e) : H.IsGateInEdge x e x := by
  have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hx
  refine ⟨hx, VertReachable.refl hxV, fun a ha hne ↦ ?_⟩
  rw [H.edist_self_of_mem hxV, zero_add]
  exact edist_eq_one_iff.mpr ⟨hne.symm, e, he, hx, ha⟩

/-- In a connected hypergraph `H`, `g` is the gate of `x ∈ V(H)` in `e ∈ E(H)` iff `g ∈ e` and
`H.dist x a = H.dist x g + 1` for every `a ∈ e` with `a ≠ g`. -/
theorem IsConnected.isGateInEdge_iff_dist {H : Hypergraph V} (hc : H.IsConnected) {e : Set V}
    (he : e ∈ E(H)) {x g : V} (hx : x ∈ V(H)) :
    H.IsGateInEdge x e g ↔ g ∈ e ∧ ∀ a ∈ e, a ≠ g → H.dist x a = H.dist x g + 1 := by
  refine ⟨fun h ↦ ⟨h.mem, fun a ha hne ↦ h.dist_eq_add_one ha hne⟩, fun ⟨hg, hd⟩ ↦ ?_⟩
  have hgV : g ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hg
  refine ⟨hg, hc.2 hx hgV, fun a ha hne ↦ ?_⟩
  rw [hc.edist_eq_coe_dist hx (H.mem_vertexSet_of_mem_edgeSet he ha),
    hc.edist_eq_coe_dist hx hgV, hd a ha hne, Nat.cast_add, Nat.cast_one]

/-- A hypergraph `H` is *edge-gated* if every `x ∈ V(H)` admits a gate in every `e ∈ E(H)`. -/
def IsEdgeGated (H : Hypergraph V) : Prop :=
  ∀ e ∈ E(H), ∀ x ∈ V(H), ∃ g, H.IsGateInEdge x e g

/-- Definitional unfolding of `Hypergraph.IsEdgeGated`. -/
lemma isEdgeGated_def (H : Hypergraph V) :
    H.IsEdgeGated ↔ ∀ e ∈ E(H), ∀ x ∈ V(H), ∃ g, H.IsGateInEdge x e g := Iff.rfl

/-- In an edge-gated hypergraph, every `x ∈ V(H)` has a unique gate in every `e ∈ E(H)`. -/
theorem IsEdgeGated.existsUnique_gate {H : Hypergraph V} (hH : H.IsEdgeGated) {e : Set V}
    (he : e ∈ E(H)) {x : V} (hx : x ∈ V(H)) : ∃! g, H.IsGateInEdge x e g :=
  let ⟨g, hg⟩ := hH e he x hx; ⟨g, hg, fun _ hg' ↦ hg'.unique hg⟩

/-- An edge-gated hypergraph with nonempty vertex set has nonempty hyperedges. -/
theorem IsEdgeGated.hasNonemptyEdges {H : Hypergraph V} (hH : H.IsEdgeGated)
    (hV : V(H).Nonempty) : H.HasNonemptyEdges :=
  let ⟨x, hx⟩ := hV; fun e he ↦ let ⟨g, hg⟩ := hH e he x hx; ⟨g, hg.mem⟩

/-- An edge-gated hypergraph with nonempty vertex set and nonempty hyperedge set is connected. -/
theorem IsEdgeGated.isConnected_of_edgeSet_nonempty {H : Hypergraph V} (hH : H.IsEdgeGated)
    (hV : V(H).Nonempty) (hE : E(H).Nonempty) : H.IsConnected := by
  obtain ⟨e, he⟩ := hE
  refine ⟨hV, fun u hu v hv ↦ ?_⟩
  obtain ⟨gu, hgu⟩ := hH e he u hu; obtain ⟨gv, hgv⟩ := hH e he v hv
  exact hgu.vertReachable.trans
    ((VertReachable.of_mem_edgeSet he hgu.mem hgv.mem).trans hgv.vertReachable.symm)

private lemma eq_of_mem_inter_of_exists_sdiff {H : Hypergraph V} (hH : H.IsEdgeGated)
    {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) {w : V} (hw₁ : w ∈ e₁) (hw₂ : w ∉ e₂)
    {u v : V} (hu : u ∈ e₁ ∩ e₂) (hv : v ∈ e₁ ∩ e₂) : u = v := by
  by_contra huv
  obtain ⟨g, hg⟩ := hH e₂ he₂ w (H.mem_vertexSet_of_mem_edgeSet he₁ hw₁)
  have hdu : H.dist w u = 1 := dist_eq_one_iff.mpr ⟨fun h ↦ hw₂ (h ▸ hu.2), e₁, he₁, hw₁, hu.1⟩
  have hdv : H.dist w v = 1 := dist_eq_one_iff.mpr ⟨fun h ↦ hw₂ (h ▸ hv.2), e₁, he₁, hw₁, hv.1⟩
  have hdg0 : H.dist w g = 0 := by
    by_cases hug : u = g
    · have h1 := hg.dist_eq_add_one hv.2 (fun h ↦ huv (hug.trans h.symm)); omega
    · have h1 := hg.dist_eq_add_one hu.2 hug; omega
  exact hw₂ (((H.dist_eq_zero_iff_of_vertReachable hg.vertReachable).mp hdg0) ▸ hg.mem)

/-- Every edge-gated hypergraph is linear. -/
theorem IsEdgeGated.isLinear {H : Hypergraph V} (hH : H.IsEdgeGated) : H.IsLinear := by
  rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne u hu v hv
  by_cases h12 : e₁ ⊆ e₂
  · obtain ⟨w, hw₂, hw₁⟩ := Set.not_subset.mp fun h ↦ hne (Set.Subset.antisymm h12 h)
    exact eq_of_mem_inter_of_exists_sdiff hH he₂ he₁ hw₂ hw₁ ⟨hu.2, hu.1⟩ ⟨hv.2, hv.1⟩
  · obtain ⟨w, hw₁, hw₂⟩ := Set.not_subset.mp h12
    exact eq_of_mem_inter_of_exists_sdiff hH he₁ he₂ hw₁ hw₂ hu hv

/-- Every isometric subhypergraph of an edge-gated hypergraph is edge-gated. -/
theorem IsEdgeGated.of_isIsometricSubhypergraph {H' H : Hypergraph V}
    (hiso : H'.IsIsometricSubhypergraph H) (hH : H.IsEdgeGated) : H'.IsEdgeGated := by
  intro e he x hx
  obtain ⟨g, hg⟩ := hH e (hiso.1.2 he) x (hiso.1.1 hx)
  have hgV' : g ∈ V(H') := H'.mem_vertexSet_of_mem_edgeSet he hg.mem
  refine ⟨g, hg.mem, ?_, fun a ha hne ↦ ?_⟩
  · rw [← edist_ne_top_iff_vertReachable, hiso.2 x hx g hgV', edist_ne_top_iff_vertReachable]
    exact hg.vertReachable
  · rw [hiso.2 x hx a (H'.mem_vertexSet_of_mem_edgeSet he ha), hiso.2 x hx g hgV']
    exact hg.edist_eq_add_one ha hne

/-- Hypergraph isomorphisms preserve and reflect gates in subsets of `V(G)`. -/
theorem Iso.isGateInEdge_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {e : Set V} (he : e ⊆ V(G)) {x g : V(G)} :
    H.IsGateInEdge (φ.toEquiv x) (φ.mapSet e) (φ.toEquiv g) ↔ G.IsGateInEdge x e g := by
  simp only [isGateInEdge_def, φ.apply_mem_mapSet_iff, φ.vertReachable_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a ha hne ↦ ?_, fun h b hb hne ↦ ?_⟩
  · have hne' : (φ.toEquiv ⟨a, he ha⟩ : W) ≠ φ.toEquiv g :=
      fun heq ↦ hne (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext heq)))
    have hed := h (φ.toEquiv ⟨a, he ha⟩) (φ.apply_mem_mapSet_iff.mpr ha) hne'
    rwa [φ.edist_eq x ⟨a, he ha⟩, φ.edist_eq x g] at hed
  · obtain ⟨hbH, hbG⟩ := φ.mem_mapSet_iff.mp hb
    let a' : V(G) := φ.toEquiv.symm ⟨b, hbH⟩
    have hba : (φ.toEquiv a' : W) = b := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨b, hbH⟩)
    rw [← hba, φ.edist_eq x a', φ.edist_eq x g]
    exact h a'.1 hbG fun heq ↦ hne (hba ▸ congrArg (fun u ↦ (φ.toEquiv u : W)) (Subtype.ext heq))

private theorem iso_isEdgeGated_of {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : G.IsEdgeGated) : H.IsEdgeGated := by
  intro f hf y hy
  have hfV : f ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet hf
  let e : Set V := φ.symm.mapSet f
  have he : e ∈ E(G) := φ.symm_mapSet_mem_edgeSet hf
  have heV : e ⊆ V(G) := G.subset_vertexSet_of_mem_edgeSet he
  let x : V(G) := φ.toEquiv.symm ⟨y, hy⟩
  obtain ⟨g, hg⟩ := hG e he x.1 x.2
  have hyx : (φ.toEquiv x : W) = y := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y, hy⟩)
  refine ⟨φ.toEquiv ⟨g, heV hg.mem⟩, ?_⟩
  rw [← φ.mapSet_symm_mapSet hfV, ← hyx]
  exact (φ.isGateInEdge_iff heV (x := x) (g := ⟨g, heV hg.mem⟩)).mpr hg

/-- Hypergraph isomorphisms preserve `Hypergraph.IsEdgeGated`. -/
theorem Iso.isEdgeGated_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.IsEdgeGated ↔ H.IsEdgeGated := ⟨iso_isEdgeGated_of φ, iso_isEdgeGated_of φ.symm⟩

private lemma coloring_fin_two_walk_parity {α : Type*} {G : SimpleGraph α}
    (C : G.Coloring (Fin 2)) : ∀ {u v : α} (p : G.Walk u v),
      (C v).val = ((C u).val + p.length) % 2
  | _, _, .nil => by simp [Nat.mod_eq_of_lt (C _).isLt]
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ hadj p => by
    have ih := coloring_fin_two_walk_parity C p
    have hne : (C u).val ≠ (C w).val := fun h ↦ C.valid hadj (Fin.ext h)
    have hu := (C u).isLt; have hw := (C w).isLt
    simp only [SimpleGraph.Walk.length_cons]; omega

/-- A connected `2`-uniform hypergraph is edge-gated if and only if its induced primal graph
`H.primalGraph.induce V(H)` is bipartite. -/
theorem IsConnected.isEdgeGated_iff_primalGraph_isBipartite {H : Hypergraph V}
    (hc : H.IsConnected) (hu : H.IsUniform 2) :
    H.IsEdgeGated ↔ (H.primalGraph.induce V(H)).IsBipartite := by
  constructor
  · intro hH; obtain ⟨x₀, hx₀⟩ := hc.1
    refine ⟨SimpleGraph.Coloring.mk (fun v : V(H) ↦ ⟨H.dist x₀ v.1 % 2, Nat.mod_lt _ (by decide)⟩)
      fun {u v} hadj ↦ ?_⟩
    obtain ⟨huv, e, he, hu_e, hv_e⟩ := primalGraph_adj.mp (SimpleGraph.induce_adj.mp hadj)
    have heq : ({u.1, v.1} : Set V) = e := Set.eq_of_subset_of_ncard_le (Set.pair_subset hu_e hv_e)
      (by rw [hu.ncard_eq he, Set.ncard_pair huv]) (hu.finite_of_mem he)
    obtain ⟨g, hg⟩ := hH e he x₀ hx₀
    have hg_uv : g = u.1 ∨ g = v.1 := by simpa [← heq] using hg.mem
    intro hcol; have hmod : H.dist x₀ u.1 % 2 = H.dist x₀ v.1 % 2 := congrArg Fin.val hcol
    rcases hg_uv with rfl | rfl
    · have h1 := hg.dist_eq_add_one hv_e huv.symm; omega
    · have h1 := hg.dist_eq_add_one hu_e huv; omega
  · rintro ⟨C⟩ e he x hx
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp (hu.ncard_eq he)
    have haV : a ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
    have hbV : b ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
    have hadj_H : H.Adj a b := ⟨{a, b}, he, by simp, by simp⟩
    have hCne : (C ⟨a, haV⟩).val ≠ (C ⟨b, hbV⟩).val := fun h ↦
      C.valid (SimpleGraph.induce_adj.mpr (primalGraph_adj.mpr ⟨hab, hadj_H⟩)) (Fin.ext h)
    obtain ⟨wa, hwa⟩ := H.exists_walk_length_eq_dist (hc.2 hx haV)
    obtain ⟨wb, hwb⟩ := H.exists_walk_length_eq_dist (hc.2 hx hbV)
    have hpa := coloring_fin_two_walk_parity C wa.toPrimalInduceWalk
    have hpb := coloring_fin_two_walk_parity C wb.toPrimalInduceWalk
    rw [Walk.length_toPrimalInduceWalk, hwa] at hpa
    rw [Walk.length_toPrimalInduceWalk, hwb] at hpb
    have hdne : H.dist x a ≠ H.dist x b := fun h ↦ hCne (by rw [hpa, hpb, h])
    have hle1 : H.dist x b ≤ H.dist x a + 1 := H.dist_le_add_one_of_adj (hc.2 hx haV) hadj_H
    have hle2 : H.dist x a ≤ H.dist x b + 1 := H.dist_le_add_one_of_adj (hc.2 hx hbV) hadj_H.symm
    rcases lt_or_gt_of_ne hdne with hlt | hgt
    · refine ⟨a, (hc.isGateInEdge_iff_dist he hx).mpr ⟨by simp, fun c hc_e hca ↦ ?_⟩⟩
      rcases hc_e with rfl | rfl; exacts [(hca rfl).elim, by omega]
    · refine ⟨b, (hc.isGateInEdge_iff_dist he hx).mpr ⟨by simp, fun c hc_e hcb ↦ ?_⟩⟩
      rcases hc_e with rfl | rfl; exacts [by omega, (hcb rfl).elim]

end EdgeGated

section EdgePartitions

variable {V W : Type*}

/-- The *closer set* `H.closerSet x y` ($H(x, y)$): vertices `z ∈ V(H)` strictly closer in
`H.edist` to `x` than to `y`. -/
def closerSet (H : Hypergraph V) (x y : V) : Set V := {z ∈ V(H) | H.edist z x < H.edist z y}

/-- Definitional unfolding of `Hypergraph.closerSet`. -/
lemma closerSet_def (H : Hypergraph V) (x y : V) :
    H.closerSet x y = {z ∈ V(H) | H.edist z x < H.edist z y} := rfl

/-- Membership characterization for `Hypergraph.closerSet`. -/
@[simp, grind =]
theorem mem_closerSet_iff {H : Hypergraph V} {x y z : V} :
    z ∈ H.closerSet x y ↔ z ∈ V(H) ∧ H.edist z x < H.edist z y := Iff.rfl

/-- Every closer set `H.closerSet x y` is contained in `V(H)`. -/
theorem closerSet_subset_vertexSet (H : Hypergraph V) (x y : V) :
    H.closerSet x y ⊆ V(H) := fun _ hz ↦ hz.1

/-- In a connected hypergraph, `z ∈ H.closerSet x y` (for `x, y ∈ V(H)`) is equivalent to
`z ∈ V(H)` and `H.dist z x < H.dist z y`. -/
theorem IsConnected.mem_closerSet_iff_dist {H : Hypergraph V} (hc : H.IsConnected)
    {x y z : V} (hx : x ∈ V(H)) (hy : y ∈ V(H)) :
    z ∈ H.closerSet x y ↔ z ∈ V(H) ∧ H.dist z x < H.dist z y := by
  simp only [mem_closerSet_iff]
  exact and_congr_right fun hz ↦ by
    rw [hc.edist_eq_coe_dist hz hx, hc.edist_eq_coe_dist hz hy, Nat.cast_lt]

/-- The *edge-relative closer set* `H.edgeCloserSet a e` ($H(a, e)$): vertices `z ∈ V(H)`
strictly closer in `H.edist` to `a` than to every other vertex `b ∈ e`. -/
def edgeCloserSet (H : Hypergraph V) (a : V) (e : Set V) : Set V :=
  {z ∈ V(H) | ∀ b ∈ e, b ≠ a → H.edist z a < H.edist z b}

/-- Definitional unfolding of `Hypergraph.edgeCloserSet`. -/
lemma edgeCloserSet_def (H : Hypergraph V) (a : V) (e : Set V) :
    H.edgeCloserSet a e = {z ∈ V(H) | ∀ b ∈ e, b ≠ a → H.edist z a < H.edist z b} := rfl

/-- Membership characterization for `Hypergraph.edgeCloserSet`. -/
@[simp, grind =]
theorem mem_edgeCloserSet_iff {H : Hypergraph V} {a : V} {e : Set V} {z : V} :
    z ∈ H.edgeCloserSet a e ↔ z ∈ V(H) ∧ ∀ b ∈ e, b ≠ a → H.edist z a < H.edist z b := Iff.rfl

/-- Every edge-relative closer set `H.edgeCloserSet a e` is contained in `V(H)`. -/
theorem edgeCloserSet_subset_vertexSet (H : Hypergraph V) (a : V) (e : Set V) :
    H.edgeCloserSet a e ⊆ V(H) := fun _ hz ↦ hz.1

/-- Every vertex `a ∈ e` of a hyperedge `e ∈ E(H)` belongs to `H.edgeCloserSet a e`. -/
theorem mem_edgeCloserSet_self {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) {a : V}
    (ha : a ∈ e) : a ∈ H.edgeCloserSet a e := by
  have haV : a ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he ha
  refine ⟨haV, fun b hb hne ↦ ?_⟩
  rw [H.edist_self_of_mem haV, edist_eq_one_iff.mpr ⟨hne.symm, e, he, ha, hb⟩]; exact zero_lt_one

/-- In a connected hypergraph, `z ∈ H.edgeCloserSet a e` (`e ∈ E(H)`, `a ∈ e`) is equivalent to
`z ∈ V(H)` and `H.dist z a < H.dist z b` for all `b ∈ e` with `b ≠ a`. -/
theorem IsConnected.mem_edgeCloserSet_iff_dist {H : Hypergraph V} (hc : H.IsConnected)
    {e : Set V} (he : e ∈ E(H)) {a z : V} (ha : a ∈ e) :
    z ∈ H.edgeCloserSet a e ↔ z ∈ V(H) ∧ ∀ b ∈ e, b ≠ a → H.dist z a < H.dist z b := by
  have haV : a ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he ha
  simp only [mem_edgeCloserSet_iff]
  refine and_congr_right fun hz ↦ forall₂_congr fun b hb ↦ imp_congr_right fun _ ↦ ?_
  rw [hc.edist_eq_coe_dist hz haV, hc.edist_eq_coe_dist hz (H.mem_vertexSet_of_mem_edgeSet he hb),
    Nat.cast_lt]

/-- In an edge-gated hypergraph, for `e ∈ E(H)` and `a ∈ e`, `z ∈ H.edgeCloserSet a e` iff `a`
is the gate of `z` in `e`. -/
theorem IsEdgeGated.mem_edgeCloserSet_iff_isGateInEdge {H : Hypergraph V} (hH : H.IsEdgeGated)
    {e : Set V} (he : e ∈ E(H)) {a : V} (ha : a ∈ e) {z : V} :
    z ∈ H.edgeCloserSet a e ↔ H.IsGateInEdge z e a := by
  constructor
  · intro hz; obtain ⟨g, hg⟩ := hH e he z hz.1
    have hga : g = a := by
      by_contra hne; have hlt := hz.2 g hg.mem hne
      rw [hg.edist_eq_add_one ha (Ne.symm hne)] at hlt; exact not_lt_of_ge le_self_add hlt
    exact hga ▸ hg
  · intro hg; refine ⟨hg.vertReachable.mem_left, fun b hb hne ↦ ?_⟩
    rw [hg.edist_eq_add_one hb hne, H.edist_eq_coe_dist hg.vertReachable]
    exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)

/-- Distinct vertices `a ≠ b` of `e` have disjoint closer sets `H.edgeCloserSet a e` and
`H.edgeCloserSet b e`. -/
theorem edgeCloserSet_disjoint {H : Hypergraph V} {e : Set V} {a b : V}
    (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b) :
    Disjoint (H.edgeCloserSet a e) (H.edgeCloserSet b e) :=
  Set.disjoint_left.mpr fun _ hza hzb ↦ lt_asymm (hza.2 b hb hne.symm) (hzb.2 a ha hne)

/-- In an edge-gated hypergraph, `⋃ a ∈ e, H.edgeCloserSet a e = V(H)` for every `e ∈ E(H)`. -/
theorem IsEdgeGated.biUnion_edgeCloserSet_eq_vertexSet {H : Hypergraph V} (hH : H.IsEdgeGated)
    {e : Set V} (he : e ∈ E(H)) : (⋃ a ∈ e, H.edgeCloserSet a e) = V(H) := by
  ext z; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, _, hz⟩ ↦ hz.1, fun hz ↦ ?_⟩
  obtain ⟨g, hg⟩ := hH e he z hz
  exact ⟨g, hg.mem, (hH.mem_edgeCloserSet_iff_isGateInEdge he hg.mem).mpr hg⟩

/-- For any hyperedge `e ∈ E(H)`, the map `a ↦ H.edgeCloserSet a e` is injective on `e`. -/
theorem edgeCloserSet_injOn {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    Set.InjOn (fun a ↦ H.edgeCloserSet a e) e := by
  intro a ha b hb heq; by_contra hne
  have heq' : H.edgeCloserSet a e = H.edgeCloserSet b e := heq
  exact Set.disjoint_left.mp (H.edgeCloserSet_disjoint ha hb hne)
    (H.mem_edgeCloserSet_self he ha) (heq' ▸ H.mem_edgeCloserSet_self he ha)

/-- The *closer-vertex edge partition* `H.edgePartition e` ($H_e$):
`{H.edgeCloserSet a e | a ∈ e}`. -/
def edgePartition (H : Hypergraph V) (e : Set V) : Set (Set V) :=
  (fun a ↦ H.edgeCloserSet a e) '' e

/-- Definitional unfolding of `Hypergraph.edgePartition`. -/
lemma edgePartition_def (H : Hypergraph V) (e : Set V) :
    H.edgePartition e = (fun a ↦ H.edgeCloserSet a e) '' e := rfl

/-- Membership characterization for `Hypergraph.edgePartition`. -/
@[simp, grind =]
theorem mem_edgePartition_iff {H : Hypergraph V} {e A : Set V} :
    A ∈ H.edgePartition e ↔ ∃ a ∈ e, H.edgeCloserSet a e = A := Iff.rfl

/-- For every `a ∈ e`, `H.edgeCloserSet a e` belongs to `H.edgePartition e`. -/
theorem edgeCloserSet_mem_edgePartition {H : Hypergraph V} {e : Set V} {a : V} (ha : a ∈ e) :
    H.edgeCloserSet a e ∈ H.edgePartition e := ⟨a, ha, rfl⟩

/-- For every hyperedge `e ∈ E(H)`, `(H.edgePartition e).ncard = e.ncard`. -/
theorem edgePartition_ncard {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    (H.edgePartition e).ncard = e.ncard := (H.edgeCloserSet_injOn he).ncard_image

/-- Hypergraph isomorphisms transport `edgeCloserSet` via `Iso.mapSet`. -/
theorem Iso.mapSet_edgeCloserSet {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {e : Set V} (he : e ⊆ V(G)) {a : V} (ha : a ∈ e) :
    φ.mapSet (G.edgeCloserSet a e) = H.edgeCloserSet (φ.toEquiv ⟨a, he ha⟩) (φ.mapSet e) := by
  ext w; rw [Iso.mem_mapSet_iff, mem_edgeCloserSet_iff]
  constructor
  · rintro ⟨hwH, hwG⟩; rw [mem_edgeCloserSet_iff] at hwG
    refine ⟨hwH, fun b hb hne ↦ ?_⟩
    obtain ⟨hbH, hbG⟩ := φ.mem_mapSet_iff.mp hb
    let w' : V(G) := φ.toEquiv.symm ⟨w, hwH⟩; let b' : V(G) := φ.toEquiv.symm ⟨b, hbH⟩
    have hbw : (φ.toEquiv w' : W) = w := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨w, hwH⟩)
    have hbb : (φ.toEquiv b' : W) = b := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨b, hbH⟩)
    have hne' : (b' : V) ≠ a := fun h ↦
      hne (hbb ▸ congrArg (fun u ↦ (φ.toEquiv u : W)) (Subtype.ext h))
    rw [← hbw, ← hbb, φ.edist_eq w' ⟨a, he ha⟩, φ.edist_eq w' b']; exact hwG.2 b'.1 hbG hne'
  · rintro ⟨hwH, hclose⟩
    let w' : V(G) := φ.toEquiv.symm ⟨w, hwH⟩
    have hbw : (φ.toEquiv w' : W) = w := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨w, hwH⟩)
    refine ⟨hwH, mem_edgeCloserSet_iff.mpr ⟨w'.2, fun b hb hne ↦ ?_⟩⟩
    let b' : V(G) := ⟨b, he hb⟩
    have hne' : (φ.toEquiv b' : W) ≠ (φ.toEquiv ⟨a, he ha⟩ : W) :=
      fun h ↦ hne (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h)))
    have hlt := hclose (φ.toEquiv b') (φ.apply_mem_mapSet_iff (u := b') |>.mpr hb) hne'
    rwa [← hbw, φ.edist_eq w' ⟨a, he ha⟩, φ.edist_eq w' b'] at hlt

/-- Hypergraph isomorphisms transport `edgePartition` via `Iso.mapSet`. -/
theorem Iso.edgePartition_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {e : Set V} (he : e ⊆ V(G)) :
    H.edgePartition (φ.mapSet e) = φ.mapSet '' G.edgePartition e := by
  ext B; simp only [mem_edgePartition_iff, Set.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩; obtain ⟨hbH, hbG⟩ := φ.mem_mapSet_iff.mp hb
    let a : V(G) := φ.toEquiv.symm ⟨b, hbH⟩
    have hab : (φ.toEquiv a : W) = b := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨b, hbH⟩)
    refine ⟨G.edgeCloserSet a.1 e, ⟨a.1, hbG, rfl⟩, ?_⟩
    rw [φ.mapSet_edgeCloserSet he hbG]
    exact congrArg (fun x ↦ H.edgeCloserSet x (φ.mapSet e)) hab
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨φ.toEquiv ⟨a, he ha⟩, φ.apply_mem_mapSet_iff.mpr ha,
      (φ.mapSet_edgeCloserSet he ha).symm⟩

/-- Distinct blocks of `H.edgePartition e` are pairwise disjoint. -/
theorem pairwiseDisjoint_edgePartition (H : Hypergraph V) (e : Set V) :
    (H.edgePartition e).PairwiseDisjoint id := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  exact H.edgeCloserSet_disjoint ha hb fun hab ↦ hne (hab ▸ rfl)

/-- For every hyperedge `e ∈ E(H)`, every block in `H.edgePartition e` is nonempty. -/
theorem nonempty_of_mem_edgePartition {H : Hypergraph V} {e : Set V} (he : e ∈ E(H))
    {A : Set V} (hA : A ∈ H.edgePartition e) : A.Nonempty :=
  let ⟨a, ha, hEq⟩ := hA; ⟨a, hEq ▸ H.mem_edgeCloserSet_self he ha⟩

/-- In an edge-gated hypergraph, `⋃₀ H.edgePartition e = V(H)` for every `e ∈ E(H)`. -/
theorem IsEdgeGated.sUnion_edgePartition {H : Hypergraph V} (hH : H.IsEdgeGated)
    {e : Set V} (he : e ∈ E(H)) : ⋃₀ H.edgePartition e = V(H) := by
  rw [edgePartition_def, Set.sUnion_image, hH.biUnion_edgeCloserSet_eq_vertexSet he]

/-- In an edge-gated hypergraph, for every `e ∈ E(H)`, `H.edgePartition e` partitions `V(H)`
into pairwise disjoint nonempty blocks. -/
theorem IsEdgeGated.isPartition_edgePartition {H : Hypergraph V} (hH : H.IsEdgeGated)
    {e : Set V} (he : e ∈ E(H)) :
    (H.edgePartition e).PairwiseDisjoint id ∧
      (∀ A ∈ H.edgePartition e, A.Nonempty) ∧ ⋃₀ H.edgePartition e = V(H) :=
  ⟨H.pairwiseDisjoint_edgePartition e, fun _ hA ↦ H.nonempty_of_mem_edgePartition he hA,
    hH.sUnion_edgePartition he⟩

private lemma edge_inter_edgeCloserSet_bijection_of_two_parts {H : Hypergraph V}
    (hH : H.IsEdgeGated) {e e' : Set V} (he : e ∈ E(H)) (he' : e' ∈ E(H))
    {u₁ u₂ a₁ a₂ : V} (hu₁ : u₁ ∈ e') (hu₂ : u₂ ∈ e') (ha₁₂ : a₁ ≠ a₂)
    (hg₁ : H.IsGateInEdge u₁ e a₁) (hg₂ : H.IsGateInEdge u₂ e a₂) :
    ∃ d : ℕ,
      (∀ a ∈ e, ∀ g, H.IsGateInEdge a e' g → H.dist a g = d ∧ H.IsGateInEdge g e a) ∧
      (∀ a ∈ e, ∀ b ∈ e', H.IsGateInEdge b e a → H.IsGateInEdge a e' b) := by
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ ha₁₂ (hg₁.unique (h ▸ hg₂))
  have hadj_u : H.Adj u₁ u₂ := ⟨e', he', hu₁, hu₂⟩
  have hd_eq : H.dist u₁ a₁ = H.dist u₂ a₂ := by
    have h12 := hg₁.dist_eq_add_one hg₂.mem ha₁₂.symm
    have h21 := hg₂.dist_eq_add_one hg₁.mem ha₁₂
    have hle1 : H.dist a₁ u₂ ≤ H.dist a₁ u₁ + 1 :=
      H.dist_le_add_one_of_adj hg₁.vertReachable.symm hadj_u
    have hle2 : H.dist a₂ u₁ ≤ H.dist a₂ u₂ + 1 :=
      H.dist_le_add_one_of_adj hg₂.vertReachable.symm hadj_u.symm
    rw [H.dist_comm a₁ u₂, H.dist_comm a₁ u₁] at hle1
    rw [H.dist_comm a₂ u₁, H.dist_comm a₂ u₂] at hle2; omega
  set d := H.dist u₁ a₁
  have hdist_gate : ∀ a ∈ e, ∀ g, H.IsGateInEdge a e' g → H.dist a g = d := by
    intro a ha g hg
    by_cases ha1 : a = a₁
    · rw [ha1] at hg ⊢
      have hdu₁ : H.dist a₁ u₁ = d := H.dist_comm a₁ u₁
      have hdu₂ : H.dist a₁ u₂ = d + 1 := by
        rw [H.dist_comm, hg₂.dist_eq_add_one hg₁.mem ha₁₂, ← hd_eq]
      have hgu₁ : g = u₁ := by
        by_contra hne; have h1 := hg.dist_eq_add_one hu₁ (Ne.symm hne)
        by_cases hgu₂ : g = u₂
        · rw [hgu₂] at h1; omega
        · have h2 := hg.dist_eq_add_one hu₂ (Ne.symm hgu₂); omega
      rw [hgu₁, hdu₁]
    · have hdu₁ : H.dist a u₁ = d + 1 := by rw [H.dist_comm, hg₁.dist_eq_add_one ha ha1]
      have hdu₂ : H.dist a u₂ ≤ d + 1 := by
        rw [H.dist_comm]
        by_cases ha2 : a = a₂
        · rw [ha2]; omega
        · rw [hg₂.dist_eq_add_one ha ha2, ← hd_eq]
      have hgu₁ : g ≠ u₁ := fun hEq ↦ by
        have h2 := hg.dist_eq_add_one hu₂ (hEq ▸ hu₁₂.symm); rw [hEq] at h2; omega
      have h1 := hg.dist_eq_add_one hu₁ (Ne.symm hgu₁); omega
  have hbounds : ∀ a ∈ e, ∀ b ∈ e', d ≤ H.dist a b ∧ H.dist a b ≤ d + 1 := by
    intro a ha b hb; obtain ⟨g, hg⟩ := hH e' he' a (H.mem_vertexSet_of_mem_edgeSet he ha)
    have hdg := hdist_gate a ha g hg
    by_cases hbg : b = g
    · rw [hbg]; omega
    · have h1 := hg.dist_eq_add_one hb hbg; omega
  have hsym : ∀ a ∈ e, ∀ g, H.IsGateInEdge a e' g → H.IsGateInEdge g e a := by
    intro a ha g hg; have hdg := hdist_gate a ha g hg
    obtain ⟨a', ha'⟩ := hH e he g (H.mem_vertexSet_of_mem_edgeSet he' hg.mem)
    have ha'_eq : a' = a := by
      by_contra hne; have h1 := ha'.dist_eq_add_one ha (Ne.symm hne)
      have hge := (hbounds a' ha'.mem g hg.mem).1
      rw [H.dist_comm g a, H.dist_comm g a'] at h1; omega
    exact ha'_eq ▸ ha'
  refine ⟨d, fun a ha g hg ↦ ⟨hdist_gate a ha g hg, hsym a ha g hg⟩, fun a ha b hb hba ↦ ?_⟩
  obtain ⟨g, hg⟩ := hH e' he' a (H.mem_vertexSet_of_mem_edgeSet he ha)
  have hbg : b = g := by
    by_contra hne; have hdg := hdist_gate a ha g hg
    have hdab : H.dist a b = d + 1 := by rw [hg.dist_eq_add_one hb hne, hdg]
    have hex : ∃ c ∈ e, c ≠ a := by
      by_cases ha1 : a = a₁
      · exact ⟨a₂, hg₂.mem, fun h ↦ ha₁₂ (ha1.symm.trans h.symm)⟩
      · exact ⟨a₁, hg₁.mem, Ne.symm ha1⟩
    obtain ⟨c, hc, hca⟩ := hex
    have hdbc := hba.dist_eq_add_one hc hca; have hle := (hbounds c hc b hb).2
    rw [H.dist_comm c b] at hle; rw [H.dist_comm b a] at hdbc; omega
  exact hbg ▸ hg

/-- **Edge-intersection dichotomy (`∃!` form).** In an edge-gated hypergraph, for any `e, e'`,
either `e'` meets every closer-vertex block `H.edgeCloserSet a e` (`a ∈ e`) in a unique vertex,
or `e'` is contained in `H.edgeCloserSet a e` for some `a ∈ e`. -/
theorem IsEdgeGated.edge_inter_edgeCloserSet_dichotomy {H : Hypergraph V} (hH : H.IsEdgeGated)
    {e e' : Set V} (he : e ∈ E(H)) (he' : e' ∈ E(H)) :
    (∀ a ∈ e, ∃! b, b ∈ e' ∧ b ∈ H.edgeCloserSet a e) ∨ ∃ a ∈ e, e' ⊆ H.edgeCloserSet a e := by
  by_cases hsub : ∃ a ∈ e, e' ⊆ H.edgeCloserSet a e
  · exact Or.inr hsub
  · left
    rcases e.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · intro _ ha; exact ha.elim
    · have he'_ne : e'.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
        hsub ⟨a₀, ha₀, hemp ▸ Set.empty_subset _⟩
      obtain ⟨u₁, hu₁⟩ := he'_ne
      obtain ⟨a₁, hg₁⟩ := hH e he u₁ (H.mem_vertexSet_of_mem_edgeSet he' hu₁)
      obtain ⟨u₂, hu₂, hu₂_not⟩ := Set.not_subset.mp fun h ↦ hsub ⟨a₁, hg₁.mem, h⟩
      obtain ⟨a₂, hg₂⟩ := hH e he u₂ (H.mem_vertexSet_of_mem_edgeSet he' hu₂)
      have ha₁₂ : a₁ ≠ a₂ := fun h ↦
        hu₂_not ((hH.mem_edgeCloserSet_iff_isGateInEdge he hg₁.mem).mpr (h ▸ hg₂))
      obtain ⟨_, hfwd, hrev⟩ := edge_inter_edgeCloserSet_bijection_of_two_parts hH he he' hu₁ hu₂
        ha₁₂ hg₁ hg₂
      intro a ha; obtain ⟨g, hg⟩ := hH e' he' a (H.mem_vertexSet_of_mem_edgeSet he ha)
      refine ⟨g, ⟨hg.mem, (hH.mem_edgeCloserSet_iff_isGateInEdge he ha).mpr (hfwd a ha g hg).2⟩,
        fun b ⟨hb, hba⟩ ↦ ?_⟩
      exact (hrev a ha b hb ((hH.mem_edgeCloserSet_iff_isGateInEdge he ha).mp hba)).unique hg

/-- **Edge-intersection dichotomy (`ncard = 1` form).** In an edge-gated hypergraph, for any
`e, e' ∈ E(H)`, either `(e' ∩ H.edgeCloserSet a e).ncard = 1` for every `a ∈ e`, or
`e' ⊆ H.edgeCloserSet a e` for some `a ∈ e`. -/
theorem IsEdgeGated.edge_inter_edgeCloserSet_ncard_dichotomy {H : Hypergraph V}
    (hH : H.IsEdgeGated) {e e' : Set V} (he : e ∈ E(H)) (he' : e' ∈ E(H)) :
    (∀ a ∈ e, (e' ∩ H.edgeCloserSet a e).ncard = 1) ∨ ∃ a ∈ e, e' ⊆ H.edgeCloserSet a e := by
  refine (hH.edge_inter_edgeCloserSet_dichotomy he he').imp (fun h a ha ↦ ?_) id
  obtain ⟨b, hb, huniq⟩ := h a ha; rw [Set.ncard_eq_one]
  exact ⟨b, Set.Subset.antisymm (fun x hx ↦ huniq x hx) (Set.singleton_subset_iff.mpr hb)⟩

end EdgePartitions

section Theta

variable {V W : Type*}

/-- The *Djoković–Winkler relation* `H.Theta e e'` on hyperedges of `H`: both `e` and `e'`
belong to `E(H)` and `e'` intersects every block `A ∈ H.edgePartition e`. -/
def Theta (H : Hypergraph V) (e e' : Set V) : Prop :=
  e ∈ E(H) ∧ e' ∈ E(H) ∧ ∀ A ∈ H.edgePartition e, (e' ∩ A).Nonempty

/-- Definitional unfolding of `Hypergraph.Theta`. -/
lemma theta_def (H : Hypergraph V) (e e' : Set V) :
    H.Theta e e' ↔ e ∈ E(H) ∧ e' ∈ E(H) ∧ ∀ A ∈ H.edgePartition e, (e' ∩ A).Nonempty := Iff.rfl

/-- The left argument of `H.Theta e e'` belongs to `E(H)`. -/
theorem Theta.mem_left {H : Hypergraph V} {e e' : Set V} (h : H.Theta e e') : e ∈ E(H) := h.1

/-- The right argument of `H.Theta e e'` belongs to `E(H)`. -/
theorem Theta.mem_right {H : Hypergraph V} {e e' : Set V} (h : H.Theta e e') : e' ∈ E(H) := h.2.1

/-- Explicit vertex-indexed characterization of `Hypergraph.Theta`. -/
theorem theta_iff_forall_nonempty {H : Hypergraph V} {e e' : Set V} :
    H.Theta e e' ↔ e ∈ E(H) ∧ e' ∈ E(H) ∧ ∀ a ∈ e, (e' ∩ H.edgeCloserSet a e).Nonempty := by
  simp [theta_def, mem_edgePartition_iff]

/-- Every hyperedge `e ∈ E(H)` is $\Theta$-related to itself. -/
theorem Theta.refl {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) : H.Theta e e :=
  theta_iff_forall_nonempty.mpr ⟨he, he, fun a ha ↦ ⟨a, ha, H.mem_edgeCloserSet_self he ha⟩⟩

/-- In an edge-gated hypergraph, for nontrivial `e ∈ E(H)` and `e' ∈ E(H)`, `H.Theta e e'` holds
iff `e'` meets every closer-vertex block `H.edgeCloserSet a e` (`a ∈ e`) in a unique vertex. -/
theorem IsEdgeGated.theta_iff_forall_existsUnique {H : Hypergraph V} (hH : H.IsEdgeGated)
    {e e' : Set V} (he : e ∈ E(H)) (he' : e' ∈ E(H)) (hne : e.Nontrivial) :
    H.Theta e e' ↔ ∀ a ∈ e, ∃! b, b ∈ e' ∧ b ∈ H.edgeCloserSet a e := by
  rw [theta_iff_forall_nonempty]
  refine ⟨fun ⟨_, _, hmeet⟩ ↦ ?_, fun h ↦ ⟨he, he', fun a ha ↦ let ⟨b, hb, _⟩ := h a ha; ⟨b, hb⟩⟩⟩
  rcases hH.edge_inter_edgeCloserSet_dichotomy he he' with huniq | ⟨a, ha, hsub⟩
  · exact huniq
  · obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := hne
    have hex : ∃ c ∈ e, c ≠ a := by
      by_cases h1 : a₁ = a
      · exact ⟨a₂, ha₂, fun h ↦ ha₁₂ (h1.trans h.symm)⟩
      · exact ⟨a₁, ha₁, h1⟩
    obtain ⟨c, hc, hca⟩ := hex; obtain ⟨b, hb_e', hb_c⟩ := hmeet c hc
    exact (Set.disjoint_left.mp (H.edgeCloserSet_disjoint ha hc hca.symm) (hsub hb_e') hb_c).elim

private lemma nontrivial_of_isUniform_add_two {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform (k + 2)) {e : Set V} (he : e ∈ E(H)) : e.Nontrivial := by
  have : Finite e := (hu.finite_of_mem he).to_subtype
  exact Set.one_lt_ncard_iff_nontrivial.mp (by rw [hu.ncard_eq he]; omega)

/-- In a `k`-uniform edge-gated hypergraph, for any `e, e' ∈ E(H)`, `H.Theta e e'` holds iff `e'`
meets every closer-vertex block `H.edgeCloserSet a e` (`a ∈ e`) in a unique vertex. -/
theorem IsEdgeGated.theta_iff_forall_existsUnique_of_isUniform {H : Hypergraph V} {k : ℕ}
    (hH : H.IsEdgeGated) (hu : H.IsUniform k) {e e' : Set V} (he : e ∈ E(H)) (he' : e' ∈ E(H)) :
    H.Theta e e' ↔ ∀ a ∈ e, ∃! b, b ∈ e' ∧ b ∈ H.edgeCloserSet a e := by
  match k with
  | 0 =>
    have he0 : e = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem he)).mp (hu.ncard_eq he)
    subst he0; simp [theta_iff_forall_nonempty, he, he']
  | 1 =>
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (hu.ncard_eq he)
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (hu.ncard_eq he')
    have hbV : b ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he' rfl
    have hclose : H.edgeCloserSet a {a} = V(H) := by
      ext z; simp only [mem_edgeCloserSet_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun _ hne h' ↦ (h' hne).elim⟩⟩
    simp only [theta_iff_forall_nonempty, he, he', true_and, Set.mem_singleton_iff, forall_eq,
      hclose]
    exact ⟨fun _ ↦ ⟨b, ⟨rfl, hbV⟩, fun _ hy ↦ hy.1⟩, fun _ ↦ ⟨b, rfl, hbV⟩⟩
  | k + 2 =>
    exact hH.theta_iff_forall_existsUnique he he' (nontrivial_of_isUniform_add_two hu he)

/-- In an edge-gated hypergraph, if `e` is nontrivial and `H.Theta e e'`, then `H.Theta e' e`. -/
theorem IsEdgeGated.theta_symm {H : Hypergraph V} (hH : H.IsEdgeGated) {e e' : Set V}
    (hne : e.Nontrivial) (hθ : H.Theta e e') : H.Theta e' e := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := hne
  have hmeet := (theta_iff_forall_nonempty.mp hθ).2.2
  obtain ⟨u₁, hu₁, hu₁_c⟩ := hmeet a₁ ha₁; obtain ⟨u₂, hu₂, hu₂_c⟩ := hmeet a₂ ha₂
  have hg₁ := (hH.mem_edgeCloserSet_iff_isGateInEdge hθ.mem_left ha₁).mp hu₁_c
  have hg₂ := (hH.mem_edgeCloserSet_iff_isGateInEdge hθ.mem_left ha₂).mp hu₂_c
  obtain ⟨_, _, hrev⟩ := edge_inter_edgeCloserSet_bijection_of_two_parts hH hθ.mem_left hθ.mem_right
    hu₁ hu₂ ha₁₂ hg₁ hg₂
  refine theta_iff_forall_nonempty.mpr ⟨hθ.mem_right, hθ.mem_left, fun b hb ↦ ?_⟩
  obtain ⟨a, ha⟩ := hH e hθ.mem_left b (H.mem_vertexSet_of_mem_edgeSet hθ.mem_right hb)
  exact ⟨a, ha.mem, (hH.mem_edgeCloserSet_iff_isGateInEdge hθ.mem_right hb).mpr
    (hrev a ha.mem b hb ha)⟩

/-- In a `k`-uniform edge-gated hypergraph, `Hypergraph.Theta` is symmetric on all hyperedges. -/
theorem IsEdgeGated.theta_symm_of_isUniform {H : Hypergraph V} {k : ℕ} (hH : H.IsEdgeGated)
    (hu : H.IsUniform k) {e e' : Set V} (hθ : H.Theta e e') : H.Theta e' e := by
  match k with
  | 0 =>
    have he0 : e = ∅ :=
      (Set.ncard_eq_zero (hu.finite_of_mem hθ.mem_left)).mp (hu.ncard_eq hθ.mem_left)
    have he'0 : e' = ∅ :=
      (Set.ncard_eq_zero (hu.finite_of_mem hθ.mem_right)).mp (hu.ncard_eq hθ.mem_right)
    subst he0; subst he'0; exact hθ
  | 1 =>
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (hu.ncard_eq hθ.mem_left)
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (hu.ncard_eq hθ.mem_right)
    refine theta_iff_forall_nonempty.mpr ⟨hθ.mem_right, hθ.mem_left, fun x hx ↦ ?_⟩
    rcases hx with rfl
    exact ⟨a, rfl, H.mem_vertexSet_of_mem_edgeSet hθ.mem_left rfl, fun _ hy hne ↦ (hne hy).elim⟩
  | k + 2 =>
    exact hH.theta_symm (nontrivial_of_isUniform_add_two hu hθ.mem_left) hθ

/-- Hypergraph isomorphisms preserve and reflect `Hypergraph.Theta`. -/
theorem Iso.theta_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {e e' : Set V} (he : e ⊆ V(G)) (he' : e' ⊆ V(G)) :
    H.Theta (φ.mapSet e) (φ.mapSet e') ↔ G.Theta e e' := by
  simp only [theta_def, φ.mapSet_mem_edgeSet_iff' he, φ.mapSet_mem_edgeSet_iff' he',
    φ.edgePartition_eq he]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h A hA
    obtain ⟨w, hw1, hw2⟩ := h (φ.mapSet A) ⟨A, hA, rfl⟩
    obtain ⟨hwH, hw1'⟩ := φ.mem_mapSet_iff.mp hw1; obtain ⟨_, hw2'⟩ := φ.mem_mapSet_iff.mp hw2
    exact ⟨(φ.toEquiv.symm ⟨w, hwH⟩ : V), hw1', hw2'⟩
  · rintro h _ ⟨A, hA, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := h A hA
    exact ⟨φ.toEquiv ⟨x, he' hx1⟩, φ.apply_mem_mapSet_iff.mpr hx1, φ.apply_mem_mapSet_iff.mpr hx2⟩

/-- If `f, f' ∈ E(H)` satisfy `H.edgePartition f = H.edgePartition f'`, then `H.Theta f f'`. -/
theorem theta_of_edgePartition_eq {H : Hypergraph V} {f f' : Set V} (hf : f ∈ E(H))
    (hf' : f' ∈ E(H)) (hpart : H.edgePartition f = H.edgePartition f') : H.Theta f f' := by
  refine ⟨hf, hf', fun A hA ↦ ?_⟩
  rw [hpart] at hA; obtain ⟨b, hb, rfl⟩ := hA; exact ⟨b, hb, H.mem_edgeCloserSet_self hf' hb⟩

private lemma edgeCloserSet_subset_of_theta_convex {H : Hypergraph V} (hH : H.IsEdgeGated)
    (hconv : ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A)
    {f f' : Set V} (hnt : f.Nontrivial) (hθ : H.Theta f f')
    {a b : V} (ha : a ∈ f) (hb : b ∈ f') (hba : b ∈ H.edgeCloserSet a f) :
    H.edgeCloserSet a f ⊆ H.edgeCloserSet b f' := by
  have huniq := (hH.theta_iff_forall_existsUnique hθ.mem_left hθ.mem_right hnt).mp hθ a ha
  intro x hx; obtain ⟨b', hb'⟩ := hH f' hθ.mem_right x hx.1
  have hbb' : b' = b := by
    by_contra hne
    have hsum : H.edist x b' + H.edist b' b = H.edist x b := by
      rw [hb'.edist_eq_add_one hb (Ne.symm hne),
        edist_eq_one_iff.mpr ⟨hne, f', hθ.mem_right, hb'.mem, hb⟩]
    have hreach : H.VertReachable x b :=
      hb'.vertReachable.trans (VertReachable.of_mem_edgeSet hθ.mem_right hb'.mem hb)
    have hb'_in : b' ∈ H.edgeCloserSet a f :=
      (hconv f hθ.mem_left _ (H.edgeCloserSet_mem_edgePartition ha)).2
        x hx b hba hreach b' (H.mem_vertexSet_of_mem_edgeSet hθ.mem_right hb'.mem) hsum
    exact hne (huniq.unique ⟨hb'.mem, hb'_in⟩ ⟨hb, hba⟩)
  exact (hH.mem_edgeCloserSet_iff_isGateInEdge hθ.mem_right hb).mpr (hbb' ▸ hb')

/-- In an edge-gated hypergraph whose closer-vertex partition blocks are all metrically convex,
a nontrivial hyperedge `f ∈ E(H)` satisfies `H.Theta f f'` (for `f' ∈ E(H)`) iff
`H.edgePartition f = H.edgePartition f'`. -/
theorem IsEdgeGated.theta_iff_edgePartition_eq {H : Hypergraph V} (hH : H.IsEdgeGated)
    (hconv : ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A)
    {f f' : Set V} (hf : f ∈ E(H)) (hf' : f' ∈ E(H)) (hnt : f.Nontrivial) :
    H.Theta f f' ↔ H.edgePartition f = H.edgePartition f' := by
  refine ⟨fun hθ ↦ ?_, H.theta_of_edgePartition_eq hf hf'⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := hnt
  have hmeet := (theta_iff_forall_nonempty.mp hθ).2.2
  obtain ⟨u₁, hu₁, hu₁_c⟩ := hmeet a₁ ha₁; obtain ⟨u₂, hu₂, hu₂_c⟩ := hmeet a₂ ha₂
  have hg₁ := (hH.mem_edgeCloserSet_iff_isGateInEdge hf ha₁).mp hu₁_c
  have hg₂ := (hH.mem_edgeCloserSet_iff_isGateInEdge hf ha₂).mp hu₂_c
  have hnt' : f'.Nontrivial := ⟨u₁, hu₁, u₂, hu₂, fun h ↦ ha₁₂ (hg₁.unique (h ▸ hg₂))⟩
  have hθ' : H.Theta f' f := hH.theta_symm ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ hθ
  obtain ⟨_, _, hrev⟩ := edge_inter_edgeCloserSet_bijection_of_two_parts hH hf hf' hu₁ hu₂
    ha₁₂ hg₁ hg₂
  have hpair_eq : ∀ a ∈ f, ∀ b ∈ f', b ∈ H.edgeCloserSet a f →
      H.edgeCloserSet a f = H.edgeCloserSet b f' := fun a ha b hb hba ↦
    Set.Subset.antisymm
      (edgeCloserSet_subset_of_theta_convex hH hconv ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ hθ ha hb hba)
      (edgeCloserSet_subset_of_theta_convex hH hconv hnt' hθ' hb ha
        ((hH.mem_edgeCloserSet_iff_isGateInEdge hf' hb).mpr
          (hrev a ha b hb ((hH.mem_edgeCloserSet_iff_isGateInEdge hf ha).mp hba))))
  ext A; simp only [mem_edgePartition_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩; obtain ⟨b, hb, hba⟩ := hmeet a ha
    exact ⟨b, hb, (hpair_eq a ha b hb hba).symm⟩
  · rintro ⟨b, hb, rfl⟩; obtain ⟨a, ha⟩ := hH f hf b (H.mem_vertexSet_of_mem_edgeSet hf' hb)
    exact ⟨a, ha.mem, hpair_eq a ha.mem b hb
      ((hH.mem_edgeCloserSet_iff_isGateInEdge hf ha.mem).mpr ha)⟩

/-- In a `k`-uniform edge-gated hypergraph whose closer-vertex partition blocks are all metrically
convex, `H.Theta f f'` iff `H.edgePartition f = H.edgePartition f'` for all `f, f' ∈ E(H)`. -/
theorem IsEdgeGated.theta_iff_edgePartition_eq_of_isUniform {H : Hypergraph V} {k : ℕ}
    (hH : H.IsEdgeGated) (hu : H.IsUniform k)
    (hconv : ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A)
    {f f' : Set V} (hf : f ∈ E(H)) (hf' : f' ∈ E(H)) :
    H.Theta f f' ↔ H.edgePartition f = H.edgePartition f' := by
  match k with
  | 0 =>
    have hf0 : f = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem hf)).mp (hu.ncard_eq hf)
    have hf'0 : f' = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem hf')).mp (hu.ncard_eq hf')
    subst hf0; subst hf'0; simp [theta_iff_forall_nonempty, hf]
  | 1 =>
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (hu.ncard_eq hf)
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (hu.ncard_eq hf')
    have hsing : ∀ x : V, H.edgePartition {x} = {V(H)} := fun x ↦ by
      rw [edgePartition_def, Set.image_singleton]
      congr 1; ext z; simp only [mem_edgeCloserSet_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun _ h1 h2 ↦ (h2 h1).elim⟩⟩
    rw [hsing a, hsing b]
    exact ⟨fun _ ↦ rfl, fun _ ↦ H.theta_of_edgePartition_eq hf hf' (by rw [hsing a, hsing b])⟩
  | k + 2 =>
    exact hH.theta_iff_edgePartition_eq hconv hf hf' (nontrivial_of_isUniform_add_two hu hf)

/-- In an edge-gated hypergraph whose closer-vertex partition blocks are all metrically convex,
`Hypergraph.Theta` is transitive whenever the first hyperedge is nontrivial. -/
theorem IsEdgeGated.theta_trans_of_convex {H : Hypergraph V} (hH : H.IsEdgeGated)
    (hconv : ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A)
    {e₁ e₂ e₃ : Set V} (hnt₁ : e₁.Nontrivial) (h₁₂ : H.Theta e₁ e₂) (h₂₃ : H.Theta e₂ e₃) :
    H.Theta e₁ e₃ := by
  have hp₁₂ := (hH.theta_iff_edgePartition_eq hconv h₁₂.mem_left h₁₂.mem_right hnt₁).mp h₁₂
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := hnt₁
  have hmeet := (theta_iff_forall_nonempty.mp h₁₂).2.2
  obtain ⟨u₁, hu₁, hu₁_c⟩ := hmeet a₁ ha₁; obtain ⟨u₂, hu₂, hu₂_c⟩ := hmeet a₂ ha₂
  have hnt₂ : e₂.Nontrivial := ⟨u₁, hu₁, u₂, hu₂, fun h ↦
    Set.disjoint_left.mp (H.edgeCloserSet_disjoint ha₁ ha₂ ha₁₂) hu₁_c (h ▸ hu₂_c)⟩
  have hp₂₃ := (hH.theta_iff_edgePartition_eq hconv h₂₃.mem_left h₂₃.mem_right hnt₂).mp h₂₃
  exact H.theta_of_edgePartition_eq h₁₂.mem_left h₂₃.mem_right (hp₁₂.trans hp₂₃)

/-- In a `k`-uniform edge-gated hypergraph whose closer-vertex partition blocks are all metrically
convex, `Hypergraph.Theta` is transitive on all hyperedges. -/
theorem IsEdgeGated.theta_trans_of_convex_isUniform {H : Hypergraph V} {k : ℕ}
    (hH : H.IsEdgeGated) (hu : H.IsUniform k)
    (hconv : ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A)
    {e₁ e₂ e₃ : Set V} (h₁₂ : H.Theta e₁ e₂) (h₂₃ : H.Theta e₂ e₃) : H.Theta e₁ e₃ :=
  H.theta_of_edgePartition_eq h₁₂.mem_left h₂₃.mem_right
    (((hH.theta_iff_edgePartition_eq_of_isUniform hu hconv h₁₂.mem_left h₁₂.mem_right).mp h₁₂).trans
      ((hH.theta_iff_edgePartition_eq_of_isUniform hu hconv h₂₃.mem_left h₂₃.mem_right).mp h₂₃))

end Theta

section Witnesses

private def cycleFin4 : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private def triangleFin3 : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma cycleFin4_isUniform : cycleFin4.IsUniform 2 := by
  rintro e (rfl | rfl | rfl | rfl) <;> exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩

private lemma cycleFin4_isConnected : cycleFin4.IsConnected := by
  refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
  have h01 : cycleFin4.VertReachable 0 1 :=
    VertReachable.of_mem_edgeSet (H := cycleFin4) (Or.inl rfl) (by simp) (by simp)
  have h12 : cycleFin4.VertReachable 1 2 :=
    VertReachable.of_mem_edgeSet (H := cycleFin4) (Or.inr (Or.inl rfl)) (by simp) (by simp)
  have h23 : cycleFin4.VertReachable 2 3 :=
    VertReachable.of_mem_edgeSet (H := cycleFin4) (Or.inr (Or.inr (Or.inl rfl))) (by simp) (by simp)
  have h0x : ∀ x : Fin 4, cycleFin4.VertReachable 0 x := fun x ↦ by
    fin_cases x
    exacts [VertReachable.refl (Set.mem_univ 0), h01, h01.trans h12, (h01.trans h12).trans h23]
  exact (h0x u).symm.trans (h0x v)

private lemma cycleFin4_isEdgeGated : cycleFin4.IsEdgeGated := by
  rw [cycleFin4_isConnected.isEdgeGated_iff_primalGraph_isBipartite cycleFin4_isUniform]
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨v.1.val % 2, Nat.mod_lt _ (by decide)⟩)
    fun {u v} hadj ↦ ?_⟩
  obtain ⟨hne, e, he, hu, hv⟩ := primalGraph_adj.mp (SimpleGraph.induce_adj.mp hadj)
  rcases he with rfl | rfl | rfl | rfl <;>
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all

private lemma cycleFin4_edist_eq_two {u v w : Fin 4} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (he₁ : ({u, v} : Set (Fin 4)) ∈ E(cycleFin4)) (he₂ : ({v, w} : Set (Fin 4)) ∈ E(cycleFin4))
    (hnot : ∀ e ∈ E(cycleFin4), ¬ (u ∈ e ∧ w ∈ e)) : cycleFin4.edist u w = 2 := by
  have hd1 : cycleFin4.edist u v = 1 :=
    edist_eq_one_iff.mpr ⟨huv, {u, v}, he₁, by simp, by simp⟩
  have hd2 : cycleFin4.edist v w = 1 :=
    edist_eq_one_iff.mpr ⟨hvw, {v, w}, he₂, by simp, by simp⟩
  refine le_antisymm ((cycleFin4.edist_triangle u v w).trans_eq (by rw [hd1, hd2]; rfl)) ?_
  by_contra hlt; push Not at hlt
  have hr := cycleFin4_isConnected.2 (Set.mem_univ u) (Set.mem_univ w)
  rw [cycleFin4.edist_eq_coe_dist hr] at hlt
  have hlt' : cycleFin4.dist u w < 2 := by exact_mod_cast hlt
  have h0 : cycleFin4.dist u w ≠ 0 := (cycleFin4.dist_eq_zero_iff_of_vertReachable hr).not.mpr huw
  have h1 : cycleFin4.dist u w ≠ 1 :=
    dist_eq_one_iff.not.mpr fun ⟨_, e, he, hu', hw'⟩ ↦ hnot e he ⟨hu', hw'⟩
  omega

/-- `[Nontrivial]` positive and negative witnesses for `Hypergraph.IsEdgeGated`: the `4`-cycle
on `Fin 4` is connected, `2`-uniform, and edge-gated, whereas the triangle on `Fin 3` is
connected, `2`-uniform, and not edge-gated. -/
theorem exists_isEdgeGated_and_not_isEdgeGated :
    (∃ H : Hypergraph (Fin 4), H.IsConnected ∧ H.IsUniform 2 ∧ H.IsEdgeGated) ∧
      ∃ H : Hypergraph (Fin 3), H.IsConnected ∧ H.IsUniform 2 ∧ ¬ H.IsEdgeGated := by
  refine ⟨⟨cycleFin4, cycleFin4_isConnected, cycleFin4_isUniform, cycleFin4_isEdgeGated⟩,
    ⟨triangleFin3, ?_, ?_, ?_⟩⟩
  · refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    have h01 : triangleFin3.VertReachable 0 1 :=
      VertReachable.of_mem_edgeSet (H := triangleFin3) (Or.inl rfl) (by simp) (by simp)
    have h02 : triangleFin3.VertReachable 0 2 :=
      VertReachable.of_mem_edgeSet (H := triangleFin3) (Or.inr (Or.inr rfl)) (by simp) (by simp)
    have h0x : ∀ x : Fin 3, triangleFin3.VertReachable 0 x := fun x ↦ by
      fin_cases x; exacts [VertReachable.refl (Set.mem_univ 0), h01, h02]
    exact (h0x u).symm.trans (h0x v)
  · rintro e (rfl | rfl | rfl) <;> exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
  · intro hEG; obtain ⟨g, hg⟩ := hEG {0, 1} (Or.inl rfl) 2 (Set.mem_univ 2)
    have hd20 : triangleFin3.dist 2 0 = 1 :=
      dist_eq_one_iff.mpr ⟨by decide, {0, 2}, Or.inr (Or.inr rfl), by simp, by simp⟩
    have hd21 : triangleFin3.dist 2 1 = 1 :=
      dist_eq_one_iff.mpr ⟨by decide, {1, 2}, Or.inr (Or.inl rfl), by simp, by simp⟩
    rcases hg.mem with rfl | rfl
    · have h1 := hg.dist_eq_add_one (a := 1) (by simp) (by decide); omega
    · have h1 := hg.dist_eq_add_one (a := 0) (by simp) (by decide); omega

/-- `[Nontrivial]` positive and negative separation witnesses for `Hypergraph.Theta`: in the
`4`-cycle on `Fin 4`, opposite edges `{0, 1}` and `{2, 3}` are distinct and $\Theta$-related,
whereas adjacent edges `{0, 1}` and `{1, 2}` are not $\Theta$-related. -/
theorem exists_theta_ne_and_not_theta :
    ∃ (H : Hypergraph (Fin 4)) (e₁ e₂ e₃ : Set (Fin 4)),
      H.IsEdgeGated ∧ e₁ ≠ e₂ ∧ H.Theta e₁ e₂ ∧ e₃ ∈ E(H) ∧ ¬ H.Theta e₁ e₃ := by
  have hed02 : cycleFin4.edist 0 2 = 2 := cycleFin4_edist_eq_two (v := 1) (by decide) (by decide)
    (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) fun e he ⟨h0, h2⟩ ↦ by
      rcases he with rfl | rfl | rfl | rfl <;> simp at h0 h2
  have hed13 : cycleFin4.edist 1 3 = 2 := cycleFin4_edist_eq_two (v := 2) (by decide) (by decide)
    (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) fun e he ⟨h1, h3⟩ ↦ by
      rcases he with rfl | rfl | rfl | rfl <;> simp at h1 h3
  refine ⟨cycleFin4, {0, 1}, {2, 3}, {1, 2}, cycleFin4_isEdgeGated, ?_, ?_,
    Or.inr (Or.inl rfl), ?_⟩
  · intro h
    have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ (by simp : (0 : Fin 4) ∈ ({0, 1} : Set _))
    simp at h0
  · refine theta_iff_forall_nonempty.mpr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), fun a ha ↦ ?_⟩
    rcases ha with rfl | rfl
    · refine ⟨3, by simp, Set.mem_univ 3, fun b hb hne ↦ ?_⟩
      rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · have h30 : cycleFin4.edist 3 0 = 1 :=
          edist_eq_one_iff.mpr ⟨by decide, {3, 0}, Or.inr (Or.inr (Or.inr rfl)), by simp, by simp⟩
        rw [h30, cycleFin4.edist_comm 3 1, hed13]; decide
    · refine ⟨2, by simp, Set.mem_univ 2, fun b hb hne ↦ ?_⟩
      rcases hb with rfl | rfl
      · have h21 : cycleFin4.edist 2 1 = 1 :=
          edist_eq_one_iff.mpr ⟨by decide, {1, 2}, Or.inr (Or.inl rfl), by simp, by simp⟩
        rw [h21, cycleFin4.edist_comm 2 0, hed02]; decide
      · exact (hne rfl).elim
  · intro hθ
    obtain ⟨x, hx12, hx0⟩ := (theta_iff_forall_nonempty.mp hθ).2.2 0 (by simp)
    have hlt := hx0.2 1 (by simp) (by decide)
    rcases hx12 with rfl | rfl
    · rw [cycleFin4.edist_self_of_mem (Set.mem_univ 1)] at hlt; exact not_lt_bot hlt
    · have h21 : cycleFin4.edist 2 1 = 1 :=
        edist_eq_one_iff.mpr ⟨by decide, {1, 2}, Or.inr (Or.inl rfl), by simp, by simp⟩
      rw [cycleFin4.edist_comm 2 0, hed02, h21] at hlt; exact absurd hlt (by decide)

end Witnesses

end Hypergraph
