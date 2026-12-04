module

public import PaperLib.Combinatorics.GeneralPosition.Basic
public import PaperLib.Combinatorics.SimpleGraph.ConvexSubgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Geodesic Convexity in Cartesian Products and $P_4$-Inner Isometric Edges

This module develops subgraph Cartesian products, the characterization of geodesically convex
subgraphs in binary and finite-indexed Cartesian product graphs (Hammack–Imrich–Klavžar 2011,
Lemma 6.5), $P_4$-inner isometric edges, and vanishing dual general position numbers:

1. **Subgraph Cartesian products and geodesic convexity**:
   - Binary subgraph Cartesian product `SimpleGraph.Subgraph.boxProd`, membership and adjacency
     API, monotonicity, bottom/top identities, inducedness preservation
     `SimpleGraph.Subgraph.boxProd_isInduced_of_isInduced`, and the product characterization
     `SimpleGraph.Subgraph.isConvex_boxProd_iff` of geodesically convex subgraphs of `G □ H`
     for connected factors `G` and `H`.
   - Finite-indexed subgraph Cartesian product `SimpleGraph.Subgraph.piBoxProd`, membership and
     adjacency API, inducedness preservation, and the product characterization
     `SimpleGraph.Subgraph.isConvex_piBoxProd_iff` for nonempty finite families of connected
     graphs.
2. **$P_4$-inner isometric edges**:
   - `SimpleGraph.IsP4InnerIsometricEdge`, characterizing edges `s(x, y)` arising as the middle
     edge of an isometrically embedded 4-vertex path `pathGraph 4 ↪g G`.
   - Distance-3 endpoint characterization
     `SimpleGraph.isP4InnerIsometricEdge_iff_exists_edist_eq_three` and graph isomorphism
     invariance `SimpleGraph.Iso.isP4InnerIsometricEdge_iff`.
3. **Vanishing dual general position numbers via $P_4$-inner isometric edges**:
   - Endpoint-pair exclusion
     `SimpleGraph.IsP4InnerIsometricEdge.not_both_mem_of_isDualGeneralPositionSet` and local vertex
     exclusion `SimpleGraph.not_mem_of_isDualGeneralPositionSet_of_isP4InnerIsometricEdge`.
   - Vanishing dual general position sets and `dualGeneralPositionNumber = 0` when every edge
     is $P_4$-inner isometric
     (`SimpleGraph.eq_empty_of_isDualGeneralPositionSet_of_forall_isP4InnerIsometricEdge`,
     `SimpleGraph.dualGeneralPositionNumber_eq_zero_of_forall_isP4InnerIsometricEdge`).
   - Girth-`6` and minimum-degree-`2` sufficient condition for $P_4$-inner isometric edges
     (`SimpleGraph.isP4InnerIsometricEdge_of_six_le_egirth_of_two_le_degree`,
     `SimpleGraph.isP4InnerIsometricEdge_of_six_le_egirth`) and the exact equivalence
     `SimpleGraph.dualGeneralPositionNumber_eq_zero_iff_two_le_minDegree_of_six_le_girth`
     for finite connected graphs of girth at least `6`.
4. **Concrete non-vacuity witnesses**:
   - Positive and negative $P_4$-inner isometric edge witnesses on `pathGraph 4`
     (`SimpleGraph.isP4InnerIsometricEdge_pathGraph_four_middle`,
     `SimpleGraph.not_isP4InnerIsometricEdge_pathGraph_four_end`).
   - Positive and negative subgraph convexity witnesses on `pathGraph 3 □ pathGraph 3`
     (`SimpleGraph.isConvex_boxProd_witness`, `SimpleGraph.isConvex_boxProd_bot_witness`,
     `SimpleGraph.not_isConvex_boxProd_lShape_witness`).
   - Vanishing dual general position witness on `cycleGraph 6`
     (`SimpleGraph.dualGeneralPositionNumber_cycleGraph_six`) and girth-`5` sharpness witness on
     `cycleGraph 5` (`SimpleGraph.two_le_dualGeneralPositionNumber_cycleGraph_five`).

## Main declarations

- **Binary subgraph Cartesian products**: `SimpleGraph.Subgraph.boxProd`,
  `SimpleGraph.Subgraph.boxProd_def`, `SimpleGraph.Subgraph.mem_verts_boxProd`,
  `SimpleGraph.Subgraph.boxProd_adj`, `SimpleGraph.Subgraph.boxProd_adj_left`,
  `SimpleGraph.Subgraph.boxProd_adj_right`, `SimpleGraph.Subgraph.boxProd_bot_left`,
  `SimpleGraph.Subgraph.boxProd_bot_right`, `SimpleGraph.Subgraph.boxProd_top_top`,
  `SimpleGraph.Subgraph.boxProd_mono`,
  `SimpleGraph.Subgraph.boxProd_isInduced_of_isInduced`,
  `SimpleGraph.Subgraph.isConvex_top_induce_iff`,
  `SimpleGraph.Subgraph.IsInduced.eq_of_verts_eq`, `SimpleGraph.Subgraph.IsConvex.boxProd`,
  `SimpleGraph.Subgraph.isConvex_boxProd_iff`.
- **Indexed subgraph Cartesian products**: `SimpleGraph.Subgraph.piBoxProd`,
  `SimpleGraph.Subgraph.piBoxProd_def`, `SimpleGraph.Subgraph.mem_verts_piBoxProd`,
  `SimpleGraph.Subgraph.piBoxProd_adj`,
  `SimpleGraph.Subgraph.piBoxProd_eq_bot_of_exists_eq_bot`,
  `SimpleGraph.Subgraph.piBoxProd_top`, `SimpleGraph.Subgraph.piBoxProd_mono`,
  `SimpleGraph.Subgraph.piBoxProd_isInduced_of_isInduced`,
  `SimpleGraph.Subgraph.IsConvex.piBoxProd`, `SimpleGraph.Subgraph.isConvex_piBoxProd_iff`.
- **$P_4$-inner isometric edges**: `SimpleGraph.IsP4InnerIsometricEdge`,
  `SimpleGraph.isP4InnerIsometricEdge_def`, `SimpleGraph.isP4InnerIsometricEdge_iff`,
  `SimpleGraph.IsP4InnerIsometricEdge.mem_edgeSet`,
  `SimpleGraph.isP4InnerIsometricEdge_iff_exists_edist_eq_three`,
  `SimpleGraph.Iso.isP4InnerIsometricEdge_iff`.
- **Vanishing dual general position numbers**:
  `SimpleGraph.IsP4InnerIsometricEdge.not_both_mem_of_isDualGeneralPositionSet`,
  `SimpleGraph.not_mem_of_isDualGeneralPositionSet_of_isP4InnerIsometricEdge`,
  `SimpleGraph.eq_empty_of_isDualGeneralPositionSet_of_forall_isP4InnerIsometricEdge`,
  `SimpleGraph.dualGeneralPositionNumber_eq_zero_of_forall_isP4InnerIsometricEdge`,
  `SimpleGraph.isP4InnerIsometricEdge_of_six_le_egirth_of_two_le_degree`,
  `SimpleGraph.isP4InnerIsometricEdge_of_six_le_egirth`,
  `SimpleGraph.dualGeneralPositionNumber_eq_zero_iff_two_le_minDegree_of_six_le_girth`.
- **Concrete witnesses**: `SimpleGraph.isP4InnerIsometricEdge_pathGraph_four_middle`,
  `SimpleGraph.not_isP4InnerIsometricEdge_pathGraph_four_end`,
  `SimpleGraph.isConvex_boxProd_witness`, `SimpleGraph.isConvex_boxProd_bot_witness`,
  `SimpleGraph.not_isConvex_boxProd_lShape_witness`,
  `SimpleGraph.dualGeneralPositionNumber_cycleGraph_six`,
  `SimpleGraph.two_le_dualGeneralPositionNumber_cycleGraph_five`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Subgraph Cartesian Products and Geodesic Convexity -/

section SubgraphBoxProduct

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The Cartesian box product `U₁.boxProd U₂` of subgraphs `U₁ : G.Subgraph` and
`U₂ : H.Subgraph`, viewed as a subgraph of `G □ H` with vertex set `U₁.verts ×ˢ U₂.verts`. -/
def Subgraph.boxProd (U₁ : G.Subgraph) (U₂ : H.Subgraph) : (G □ H).Subgraph where
  verts := U₁.verts ×ˢ U₂.verts
  Adj x y :=
    (U₁.Adj x.1 y.1 ∧ x.2 = y.2 ∧ x.2 ∈ U₂.verts) ∨
      (x.1 = y.1 ∧ U₂.Adj x.2 y.2 ∧ x.1 ∈ U₁.verts)
  adj_sub := by
    rintro x y (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact Or.inl ⟨U₁.adj_sub h1, h2⟩
    · exact Or.inr ⟨U₂.adj_sub h2, h1⟩
  edge_vert := by
    rintro x y (⟨h1, _, hx2⟩ | ⟨_, h2, hx1⟩)
    · exact ⟨U₁.edge_vert h1, hx2⟩
    · exact ⟨hx1, U₂.edge_vert h2⟩
  symm.symm := by
    rintro x y (⟨h1, h2, hx2⟩ | ⟨h1, h2, hx1⟩)
    · exact Or.inl ⟨h1.symm, h2.symm, h2 ▸ hx2⟩
    · exact Or.inr ⟨h1.symm, h2.symm, h1 ▸ hx1⟩

/-- Definitional characterization of the vertex set of `SimpleGraph.Subgraph.boxProd`. -/
lemma Subgraph.boxProd_def (U₁ : G.Subgraph) (U₂ : H.Subgraph) :
    (U₁.boxProd U₂).verts = U₁.verts ×ˢ U₂.verts ∧
      ∀ x y : V × W, (U₁.boxProd U₂).Adj x y ↔
        (U₁.Adj x.1 y.1 ∧ x.2 = y.2 ∧ x.2 ∈ U₂.verts) ∨
          (x.1 = y.1 ∧ U₂.Adj x.2 y.2 ∧ x.1 ∈ U₁.verts) :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

/-- Membership characterization for the vertex set of `SimpleGraph.Subgraph.boxProd`. -/
@[simp, grind =]
theorem Subgraph.mem_verts_boxProd {U₁ : G.Subgraph} {U₂ : H.Subgraph} {x : V × W} :
    x ∈ (U₁.boxProd U₂).verts ↔ x.1 ∈ U₁.verts ∧ x.2 ∈ U₂.verts :=
  Set.mem_prod

/-- Adjacency characterization for `SimpleGraph.Subgraph.boxProd`. -/
@[simp, grind =]
theorem Subgraph.boxProd_adj {U₁ : G.Subgraph} {U₂ : H.Subgraph} {x y : V × W} :
    (U₁.boxProd U₂).Adj x y ↔
      (U₁.Adj x.1 y.1 ∧ x.2 = y.2 ∧ x.2 ∈ U₂.verts) ∨
        (x.1 = y.1 ∧ U₂.Adj x.2 y.2 ∧ x.1 ∈ U₁.verts) :=
  Iff.rfl

/-- Horizontal fiber adjacency in `SimpleGraph.Subgraph.boxProd`. -/
theorem Subgraph.boxProd_adj_left {U₁ : G.Subgraph} {U₂ : H.Subgraph} {a₁ a₂ : V} {b : W}
    (hb : b ∈ U₂.verts) :
    (U₁.boxProd U₂).Adj (a₁, b) (a₂, b) ↔ U₁.Adj a₁ a₂ := by
  simp [hb, U₂.loopless.irrefl b]

/-- Vertical fiber adjacency in `SimpleGraph.Subgraph.boxProd`. -/
theorem Subgraph.boxProd_adj_right {U₁ : G.Subgraph} {U₂ : H.Subgraph} {a : V} {b₁ b₂ : W}
    (ha : a ∈ U₁.verts) :
    (U₁.boxProd U₂).Adj (a, b₁) (a, b₂) ↔ U₂.Adj b₁ b₂ := by
  simp [ha, U₁.loopless.irrefl a]

/-- Left bottom absorption for `SimpleGraph.Subgraph.boxProd`. -/
@[simp]
theorem Subgraph.boxProd_bot_left (U₂ : H.Subgraph) :
    (⊥ : G.Subgraph).boxProd U₂ = ⊥ := by
  ext x y <;> simp

/-- Right bottom absorption for `SimpleGraph.Subgraph.boxProd`. -/
@[simp]
theorem Subgraph.boxProd_bot_right (U₁ : G.Subgraph) :
    U₁.boxProd (⊥ : H.Subgraph) = ⊥ := by
  ext x y <;> simp

/-- Top preservation for `SimpleGraph.Subgraph.boxProd`. -/
@[simp]
theorem Subgraph.boxProd_top_top :
    (⊤ : G.Subgraph).boxProd (⊤ : H.Subgraph) = ⊤ := by
  ext x y
  · simp
  · simp [SimpleGraph.boxProd_adj, and_comm]

/-- Monotonicity of `SimpleGraph.Subgraph.boxProd` in both factors. -/
@[gcongr, mono]
theorem Subgraph.boxProd_mono {U₁ U₁' : G.Subgraph} {U₂ U₂' : H.Subgraph}
    (h₁ : U₁ ≤ U₁') (h₂ : U₂ ≤ U₂') :
    U₁.boxProd U₂ ≤ U₁'.boxProd U₂' := by
  refine ⟨Set.prod_mono h₁.1 h₂.1, fun x y hxy ↦ ?_⟩
  rcases Subgraph.boxProd_adj.mp hxy with ⟨hadj, heq, hx2⟩ | ⟨heq, hadj, hx1⟩
  · exact Subgraph.boxProd_adj.mpr (Or.inl ⟨h₁.2 hadj, heq, h₂.1 hx2⟩)
  · exact Subgraph.boxProd_adj.mpr (Or.inr ⟨heq, h₂.2 hadj, h₁.1 hx1⟩)

/-- The Cartesian product of two induced subgraphs is an induced subgraph of `G □ H`. -/
theorem Subgraph.boxProd_isInduced_of_isInduced {U₁ : G.Subgraph} {U₂ : H.Subgraph}
    (h₁ : U₁.IsInduced) (h₂ : U₂.IsInduced) :
    (U₁.boxProd U₂).IsInduced := by
  rintro x hx y hy hxy
  rw [Subgraph.mem_verts_boxProd] at hx hy
  rw [Subgraph.boxProd_adj]
  rcases SimpleGraph.boxProd_adj.mp hxy with ⟨hadj, heq⟩ | ⟨hadj, heq⟩
  · exact Or.inl ⟨h₁ hx.1 hy.1 hadj, heq, hx.2⟩
  · exact Or.inr ⟨heq, h₂ hx.2 hy.2 hadj, hx.1⟩

/-- The subgraph of `G` induced by `S` is geodesically convex iff `S` is a convex vertex set. -/
theorem Subgraph.isConvex_top_induce_iff (G : SimpleGraph V) (S : Set V) :
    Subgraph.IsConvex ((⊤ : G.Subgraph).induce S) ↔ IsConvexSet G S := by
  rw [PaperLib.SimpleGraph.Subgraph.isConvex_iff_isInduced_and_isConvexSet]
  have hind : ((⊤ : G.Subgraph).induce S).IsInduced :=
    fun _ hu _ hv hadj ↦ ⟨hu, hv, hadj⟩
  have hverts : ((⊤ : G.Subgraph).induce S).verts = S := rfl
  rw [hverts]
  exact and_iff_right hind

/-- Two induced subgraphs with equal vertex sets are equal. -/
theorem Subgraph.IsInduced.eq_of_verts_eq {H₁ H₂ : G.Subgraph}
    (h₁ : H₁.IsInduced) (h₂ : H₂.IsInduced) (hv : H₁.verts = H₂.verts) :
    H₁ = H₂ := by
  rw [← h₁.induce_top_verts, ← h₂.induce_top_verts, hv]

/-- The Cartesian product of two geodesically convex subgraphs is geodesically convex in
`G □ H`. -/
theorem Subgraph.IsConvex.boxProd {U₁ : G.Subgraph} {U₂ : H.Subgraph}
    (h₁ : Subgraph.IsConvex U₁) (h₂ : Subgraph.IsConvex U₂) :
    Subgraph.IsConvex (U₁.boxProd U₂) := by
  rw [PaperLib.SimpleGraph.Subgraph.isConvex_iff_isInduced_and_isConvexSet]
  exact ⟨Subgraph.boxProd_isInduced_of_isInduced h₁.isInduced h₂.isInduced,
    h₁.isConvexSet_verts.boxProd h₂.isConvexSet_verts⟩

private lemma length_walk_boxProdLeft {V₁ V₂ : Type*} {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    {a₁ a₂ : V₁} (b : V₂) (p : G.Walk a₁ a₂) :
    (p.boxProdLeft H b).length = p.length :=
  Walk.length_map _ p

private lemma length_walk_boxProdRight {V₁ V₂ : Type*} (G : SimpleGraph V₁) {H : SimpleGraph V₂}
    (a : V₁) {b₁ b₂ : V₂} (p : H.Walk b₁ b₂) :
    (p.boxProdRight G a).length = p.length :=
  Walk.length_map _ p

private lemma support_walk_boxProdLeft {V₁ V₂ : Type*} {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    {a₁ a₂ : V₁} (b : V₂) (p : G.Walk a₁ a₂) :
    (p.boxProdLeft H b).support = p.support.map (G.boxProdLeft H b) :=
  Walk.support_map _ p

private lemma support_walk_boxProdRight {V₁ V₂ : Type*} (G : SimpleGraph V₁) {H : SimpleGraph V₂}
    (a : V₁) {b₁ b₂ : V₂} (p : H.Walk b₁ b₂) :
    (p.boxProdRight G a).support = p.support.map (G.boxProdRight H a) :=
  Walk.support_map _ p

/-- Characterization of geodesically convex subgraphs in Cartesian products of connected graphs
(Hammack–Imrich–Klavžar 2011, Lemma 6.5): a subgraph `W` of `G □ H` is geodesically convex if
and only if `W = U₁.boxProd U₂` for geodesically convex subgraphs `U₁` of `G` and `U₂` of `H`. -/
theorem Subgraph.isConvex_boxProd_iff {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected) (W : (G □ H).Subgraph) :
    Subgraph.IsConvex W ↔ ∃ (U₁ : G.Subgraph) (U₂ : H.Subgraph),
      Subgraph.IsConvex U₁ ∧ Subgraph.IsConvex U₂ ∧ W = U₁.boxProd U₂ := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · rcases W.verts.eq_empty_or_nonempty with h_empty | h_ne
    · refine ⟨⊥, ⊥, Subgraph.isConvex_bot G, Subgraph.isConvex_bot H, ?_⟩
      rw [Subgraph.boxProd_bot_left]
      exact (Subgraph.eq_bot_iff_verts_eq_empty W).mpr h_empty
    · let S₁ : Set V₁ := Prod.fst '' W.verts
      let S₂ : Set V₂ := Prod.snd '' W.verts
      let U₁ : G.Subgraph := (⊤ : G.Subgraph).induce S₁
      let U₂ : H.Subgraph := (⊤ : H.Subgraph).induce S₂
      have hverts : W.verts = S₁ ×ˢ S₂ := by
        ext x
        refine ⟨fun hx ↦ ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, ?_⟩
        rintro ⟨⟨p₁, hp₁, hp₁_eq⟩, ⟨p₂, hp₂, hp₂_eq⟩⟩
        obtain ⟨q₁, hq₁⟩ := hG.exists_walk_length_eq_edist x.1 p₂.1
        obtain ⟨q₂, hq₂⟩ := hH.exists_walk_length_eq_edist p₁.2 x.2
        have hp₁' : (x.1, p₁.2) ∈ W.verts := by
          have heq : (x.1, p₁.2) = p₁ := Prod.ext hp₁_eq.symm rfl
          exact heq ▸ hp₁
        have hp₂' : (p₂.1, x.2) ∈ W.verts := by
          have heq : (p₂.1, x.2) = p₂ := Prod.ext rfl hp₂_eq.symm
          exact heq ▸ hp₂
        let q : (G □ H).Walk (x.1, p₁.2) (p₂.1, x.2) :=
          (q₂.boxProdRight G x.1).append (q₁.boxProdLeft H x.2)
        have hq_len : (q.length : ℕ∞) = (G □ H).edist (x.1, p₁.2) (p₂.1, x.2) := by
          rw [Walk.length_append, length_walk_boxProdRight, length_walk_boxProdLeft, Nat.cast_add,
            hq₂, hq₁, add_comm, edist_boxProd]
        have hx_supp : x ∈ q.support := by
          have hmem : (x.1, x.2) ∈ q.support :=
            (Walk.mem_support_append_iff _ _).mpr (Or.inr (Walk.start_mem_support _))
          simpa using hmem
        exact hW.isConvexSet_verts hp₁' hp₂' q hq_len x hx_supp
      have hS₁ : IsConvexSet G S₁ := by
        intro g₁ g₂ hg₁ hg₂ p hp z hz
        obtain ⟨⟨g₀, h₀⟩, hmem₀⟩ := h_ne
        have hh₀ : h₀ ∈ S₂ := ⟨(g₀, h₀), hmem₀, rfl⟩
        have hg₁' : (g₁, h₀) ∈ W.verts := hverts ▸ ⟨hg₁, hh₀⟩
        have hg₂' : (g₂, h₀) ∈ W.verts := hverts ▸ ⟨hg₂, hh₀⟩
        let q : (G □ H).Walk (g₁, h₀) (g₂, h₀) := p.boxProdLeft H h₀
        have hq_len : (q.length : ℕ∞) = (G □ H).edist (g₁, h₀) (g₂, h₀) := by
          rw [length_walk_boxProdLeft, hp, edist_boxProd, edist_self, add_zero]
        have hz_supp : (z, h₀) ∈ q.support := by
          rw [support_walk_boxProdLeft]
          exact List.mem_map_of_mem hz
        exact ⟨(z, h₀), hW.isConvexSet_verts hg₁' hg₂' q hq_len (z, h₀) hz_supp, rfl⟩
      have hS₂ : IsConvexSet H S₂ := by
        intro h₁ h₂ hh₁ hh₂ p hp z hz
        obtain ⟨⟨g₀, h₀⟩, hmem₀⟩ := h_ne
        have hg₀ : g₀ ∈ S₁ := ⟨(g₀, h₀), hmem₀, rfl⟩
        have hh₁' : (g₀, h₁) ∈ W.verts := hverts ▸ ⟨hg₀, hh₁⟩
        have hh₂' : (g₀, h₂) ∈ W.verts := hverts ▸ ⟨hg₀, hh₂⟩
        let q : (G □ H).Walk (g₀, h₁) (g₀, h₂) := p.boxProdRight G g₀
        have hq_len : (q.length : ℕ∞) = (G □ H).edist (g₀, h₁) (g₀, h₂) := by
          rw [length_walk_boxProdRight, hp, edist_boxProd, edist_self, zero_add]
        have hz_supp : (g₀, z) ∈ q.support := by
          rw [support_walk_boxProdRight]
          exact List.mem_map_of_mem hz
        exact ⟨(g₀, z), hW.isConvexSet_verts hh₁' hh₂' q hq_len (g₀, z) hz_supp, rfl⟩
      refine ⟨U₁, U₂, (Subgraph.isConvex_top_induce_iff G S₁).mpr hS₁,
        (Subgraph.isConvex_top_induce_iff H S₂).mpr hS₂, ?_⟩
      exact hW.isInduced.eq_of_verts_eq
        (Subgraph.boxProd_isInduced_of_isInduced
          (fun _ ha _ hb hab ↦ ⟨ha, hb, hab⟩) (fun _ ha _ hb hab ↦ ⟨ha, hb, hab⟩))
        hverts
  · rintro ⟨U₁, U₂, h₁, h₂, rfl⟩
    exact Subgraph.IsConvex.boxProd h₁ h₂

/-- The indexed Cartesian box product `Subgraph.piBoxProd U` of a family of subgraphs
`U : ∀ i, (G i).Subgraph`, viewed as a subgraph of `piBoxProd G`. -/
def Subgraph.piBoxProd {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    (U : ∀ i, (G i).Subgraph) : (piBoxProd G).Subgraph where
  verts := Set.pi Set.univ fun i ↦ (U i).verts
  Adj x y :=
    ∃ i, (U i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j ∧ x j ∈ (U j).verts
  adj_sub := by
    rintro x y ⟨i, hadj, hrest⟩
    exact piBoxProd_adj.mpr ⟨i, (U i).adj_sub hadj, fun j hj ↦ (hrest j hj).1⟩
  edge_vert := by
    rintro x y ⟨i, hadj, hrest⟩ j _
    by_cases hji : j = i
    · subst hji; exact (U j).edge_vert hadj
    · exact (hrest j hji).2
  symm.symm := by
    rintro x y ⟨i, hadj, hrest⟩
    exact ⟨i, hadj.symm, fun j hj ↦ ⟨(hrest j hj).1.symm, (hrest j hj).1 ▸ (hrest j hj).2⟩⟩

/-- Definitional characterization of `SimpleGraph.Subgraph.piBoxProd`. -/
lemma Subgraph.piBoxProd_def {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    (U : ∀ i, (G i).Subgraph) :
    (Subgraph.piBoxProd U).verts = (Set.pi Set.univ fun i ↦ (U i).verts) ∧
      ∀ x y : ∀ i, V i, (Subgraph.piBoxProd U).Adj x y ↔
        ∃ i, (U i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j ∧ x j ∈ (U j).verts :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

/-- Membership characterization for the vertex set of `SimpleGraph.Subgraph.piBoxProd`. -/
@[simp, grind =]
theorem Subgraph.mem_verts_piBoxProd {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {U : ∀ i, (G i).Subgraph} {x : ∀ i, V i} :
    x ∈ (Subgraph.piBoxProd U).verts ↔ ∀ i, x i ∈ (U i).verts := by
  simp only [Subgraph.piBoxProd, Set.mem_pi, Set.mem_univ, true_implies]

/-- Adjacency characterization for `SimpleGraph.Subgraph.piBoxProd`. -/
@[simp, grind =]
theorem Subgraph.piBoxProd_adj {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {U : ∀ i, (G i).Subgraph} {x y : ∀ i, V i} :
    (Subgraph.piBoxProd U).Adj x y ↔
      ∃ i, (U i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j ∧ x j ∈ (U j).verts :=
  Iff.rfl

/-- If any factor subgraph `U i` is `⊥`, then `Subgraph.piBoxProd U = ⊥`. -/
theorem Subgraph.piBoxProd_eq_bot_of_exists_eq_bot {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {U : ∀ i, (G i).Subgraph} {i : ι} (hi : U i = ⊥) :
    Subgraph.piBoxProd U = ⊥ := by
  rw [Subgraph.eq_bot_iff_verts_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxi := (Subgraph.mem_verts_piBoxProd.mp hx) i
  rw [hi, Subgraph.verts_bot] at hxi
  exact hxi

/-- Top preservation for `SimpleGraph.Subgraph.piBoxProd`. -/
@[simp]
theorem Subgraph.piBoxProd_top {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} :
    Subgraph.piBoxProd (fun i ↦ (⊤ : (G i).Subgraph)) = ⊤ := by
  ext x y
  · simp
  · simp [SimpleGraph.piBoxProd_adj]

/-- Monotonicity of `SimpleGraph.Subgraph.piBoxProd` in all factors. -/
@[gcongr, mono]
theorem Subgraph.piBoxProd_mono {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {U U' : ∀ i, (G i).Subgraph}
    (hU : ∀ i, U i ≤ U' i) :
    Subgraph.piBoxProd U ≤ Subgraph.piBoxProd U' := by
  refine ⟨fun x hx i _ ↦ (hU i).1 (hx i (Set.mem_univ i)), fun x y hxy ↦ ?_⟩
  rcases Subgraph.piBoxProd_adj.mp hxy with ⟨i, hadj, hrest⟩
  exact Subgraph.piBoxProd_adj.mpr
    ⟨i, (hU i).2 hadj, fun j hj ↦ ⟨(hrest j hj).1, (hU j).1 (hrest j hj).2⟩⟩

/-- An indexed Cartesian product of induced subgraphs is an induced subgraph of `piBoxProd G`. -/
theorem Subgraph.piBoxProd_isInduced_of_isInduced {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {U : ∀ i, (G i).Subgraph}
    (hU : ∀ i, (U i).IsInduced) :
    (Subgraph.piBoxProd U).IsInduced := by
  rintro x hx y hy hxy
  rw [Subgraph.mem_verts_piBoxProd] at hx hy
  rw [Subgraph.piBoxProd_adj]
  rcases SimpleGraph.piBoxProd_adj.mp hxy with ⟨i, hadj, heq⟩
  exact ⟨i, hU i (hx i) (hy i) hadj, fun j hj ↦ ⟨heq j hj, hx j⟩⟩

/-- A finite Cartesian product of geodesically convex subgraphs is geodesically convex in
`piBoxProd G`. -/
theorem Subgraph.IsConvex.piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {U : ∀ i, (G i).Subgraph}
    (hU : ∀ i, Subgraph.IsConvex (U i)) :
    Subgraph.IsConvex (Subgraph.piBoxProd U) := by
  rw [PaperLib.SimpleGraph.Subgraph.isConvex_iff_isInduced_and_isConvexSet]
  refine ⟨Subgraph.piBoxProd_isInduced_of_isInduced fun i ↦ (hU i).isInduced, ?_⟩
  have hverts : (Subgraph.piBoxProd U).verts = Set.pi Set.univ fun i ↦ (U i).verts := rfl
  rw [hverts]
  exact IsConvexSet.piBoxProd fun i ↦ (hU i).isConvexSet_verts

private lemma exists_walk_piBoxProd_of_finset {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (s : Finset ι) {x y : ∀ i, V i}
    (hagree : ∀ j, j ∉ s → x j = y j) (q : ∀ i, (G i).Walk (x i) (y i)) :
    ∃ p : (piBoxProd G).Walk x y, p.length = ∑ i ∈ s, (q i).length := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hxy : x = y := funext fun j ↦ hagree j (Finset.notMem_empty j)
    subst hxy
    exact ⟨.nil, by simp⟩
  | @insert i s hi ih =>
    let z : ∀ k, V k := Function.update x i (y i)
    let f : G i →g piBoxProd G :=
      { toFun := Function.update x i
        map_rel' := fun {a b} hab ↦ ⟨i, by simpa using hab, fun j hj ↦ by simp [hj]⟩ }
    have hfx : f (x i) = x := Function.update_eq_self i x
    have hfy : f (y i) = z := rfl
    let p₁ : (piBoxProd G).Walk x z := ((q i).map f).copy hfx hfy
    have hp₁_len : p₁.length = (q i).length := by simp [p₁]
    have hz_agree : ∀ j, j ∉ s → z j = y j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; simp [z]
      · simpa [z, hji] using hagree j (by simp [hji, hj])
    let q' : ∀ j, (G j).Walk (z j) (y j) := fun j ↦
      if hji : j = i then
        Walk.nil.copy (by subst hji; simp [z]) rfl
      else
        (q j).copy (by simp [z, hji]) rfl
    have hq'_len : ∀ j ∈ s, (q' j).length = (q j).length := by
      intro j hj
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [q', hji]
    obtain ⟨p₂, hp₂_len⟩ := ih hz_agree q'
    refine ⟨p₁.append p₂, ?_⟩
    rw [Walk.length_append, hp₁_len, hp₂_len, Finset.sum_insert hi,
      Finset.sum_congr rfl hq'_len]

private lemma exists_shortest_walk_piBoxProd_through_update {ι : Type*} [Finite ι]
    {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected)
    (b y b' : ∀ i, V i) (i : ι) (hb'i : b' i = y i) (hb'ne : ∀ j, j ≠ i → b' j = b j) :
    ∃ p : (piBoxProd G).Walk b y,
      (p.length : ℕ∞) = (piBoxProd G).edist b y ∧ b' ∈ p.support := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  choose r hr using fun k ↦ (hG k).exists_walk_length_eq_edist (b k) (y k)
  let f : G i →g piBoxProd G :=
    { toFun := Function.update b i
      map_rel' := fun {a c} hac ↦ ⟨i, by simpa using hac, fun j hj ↦ by simp [hj]⟩ }
  have hfb : f (b i) = b := Function.update_eq_self i b
  have hfy : f (y i) = b' := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji
      change Function.update b j (y j) j = b' j
      rw [Function.update_self, hb'i]
    · change Function.update b i (y i) j = b' j
      rw [Function.update_of_ne hji, hb'ne j hji]
  let p₁ : (piBoxProd G).Walk b b' := ((r i).map f).copy hfb hfy
  have hp₁_len : p₁.length = (r i).length := by simp [p₁]
  let q' : ∀ k, (G k).Walk (b' k) (y k) := fun k ↦
    if hki : k = i then
      Walk.nil.copy (by subst hki; exact hb'i.symm) rfl
    else
      (r k).copy (hb'ne k hki).symm rfl
  have hq'_len : ∀ k ∈ Finset.univ.filter (· ≠ i), (q' k).length = (r k).length := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_filter.mp hk).2
    simp [q', hki]
  have hagree : ∀ j, j ∉ Finset.univ.filter (· ≠ i) → b' j = y j := by
    intro j hj
    have hji : j = i := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    subst hji
    exact hb'i
  obtain ⟨p₂, hp₂_len⟩ :=
    exists_walk_piBoxProd_of_finset (Finset.univ.filter (· ≠ i)) hagree q'
  refine ⟨p₁.append p₂, ?_, ?_⟩
  · have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset ι) (fun k ↦ k = i) (fun k ↦ (r k).length)
    have hfilter_eq : (Finset.univ.filter (fun k : ι ↦ k = i)) = {i} := by
      ext k
      simp
    have hfilter_ne : (Finset.univ.filter (fun k : ι ↦ ¬ k = i)) =
        Finset.univ.filter (· ≠ i) := rfl
    rw [hfilter_eq, Finset.sum_singleton, hfilter_ne] at hpart
    have hsum_nat : (p₁.append p₂).length = ∑ k : ι, (r k).length := by
      rw [Walk.length_append, hp₁_len, hp₂_len, Finset.sum_congr rfl hq'_len, hpart]
    rw [hsum_nat, Nat.cast_sum, edist_piBoxProd]
    exact Finset.sum_congr rfl fun k _ ↦ hr k
  · exact (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inr p₂.start_mem_support)

/-- Characterization of geodesically convex subgraphs in finite-indexed Cartesian products of
connected graphs: for a nonempty finite family `G` of connected graphs, a subgraph `W` of
`piBoxProd G` is geodesically convex iff `W = Subgraph.piBoxProd U` for geodesically convex
subgraphs `U i` of `G i`. -/
theorem Subgraph.isConvex_piBoxProd_iff {ι : Type*} [Finite ι] [Nonempty ι]
    {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected)
    (W : (SimpleGraph.piBoxProd G).Subgraph) :
    Subgraph.IsConvex W ↔ ∃ U : ∀ i, (G i).Subgraph,
      (∀ i, Subgraph.IsConvex (U i)) ∧ W = Subgraph.piBoxProd U := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun hW ↦ ?_, ?_⟩
  · rcases W.verts.eq_empty_or_nonempty with h_empty | h_ne
    · refine ⟨fun _ ↦ ⊥, fun i ↦ Subgraph.isConvex_bot (G i), ?_⟩
      rw [Subgraph.piBoxProd_eq_bot_of_exists_eq_bot (i := Classical.arbitrary ι) rfl]
      exact (Subgraph.eq_bot_iff_verts_eq_empty W).mpr h_empty
    · let S : ∀ i, Set (V i) := fun i ↦ (fun x : ∀ j, V j ↦ x i) '' W.verts
      let U : ∀ i, (G i).Subgraph := fun i ↦ (⊤ : (G i).Subgraph).induce (S i)
      have hverts : W.verts = Set.pi Set.univ S := by
        ext x
        refine ⟨fun hx i _ ↦ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
        have hind : ∀ (s : Finset ι) (b : ∀ j, V j),
            b ∈ W.verts → (∀ j, j ∉ s → b j = x j) →
              (∀ k ∈ s, x k ∈ S k) → x ∈ W.verts := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro b hb hagree _
            have hbx : b = x := funext fun j ↦ hagree j (Finset.notMem_empty j)
            exact hbx ▸ hb
          | @insert i s hi ih =>
            intro b hb hagree hSmem
            obtain ⟨y, hyW, hyi⟩ := hSmem i (Finset.mem_insert_self i s)
            let b' : ∀ k, V k := Function.update b i (x i)
            obtain ⟨p, hp_len, hp_supp⟩ :=
              exists_shortest_walk_piBoxProd_through_update hG b y b' i
                (by simp [b', hyi]) (fun j hj ↦ by simp [b', hj])
            have hb'W : b' ∈ W.verts :=
              hW.isConvexSet_verts hb hyW p hp_len b' hp_supp
            refine ih b' hb'W (fun j hj ↦ ?_) (fun k hk ↦ hSmem k (Finset.mem_insert_of_mem hk))
            by_cases hji : j = i
            · subst hji; simp [b']
            · simpa [b', hji] using hagree j (by simp [hji, hj])
        obtain ⟨b, hb⟩ := h_ne
        exact hind Finset.univ b hb (fun _ h ↦ False.elim (h (Finset.mem_univ _)))
          (fun k _ ↦ hx k (Set.mem_univ k))
      have hS : ∀ i, IsConvexSet (G i) (S i) := by
        intro i u v hu hv p hp z hz
        obtain ⟨b, hb⟩ := h_ne
        have hbu : Function.update b i u ∈ W.verts := by
          rw [hverts]
          intro j _
          by_cases hji : j = i
          · subst hji; simpa using hu
          · simpa [hji] using (hverts ▸ hb) j (Set.mem_univ j)
        have hbv : Function.update b i v ∈ W.verts := by
          rw [hverts]
          intro j _
          by_cases hji : j = i
          · subst hji; simpa using hv
          · simpa [hji] using (hverts ▸ hb) j (Set.mem_univ j)
        let f : G i →g SimpleGraph.piBoxProd G :=
          { toFun := Function.update b i
            map_rel' := fun {a c} hac ↦ ⟨i, by simpa using hac, fun j hj ↦ by simp [hj]⟩ }
        let q : (SimpleGraph.piBoxProd G).Walk (Function.update b i u)
            (Function.update b i v) := p.map f
        have hq_len : (q.length : ℕ∞) =
            (SimpleGraph.piBoxProd G).edist (Function.update b i u) (Function.update b i v) := by
          rw [Walk.length_map, hp, edist_piBoxProd,
            Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
          · simp
          · intro j _ hji
            rw [Function.update_of_ne hji, Function.update_of_ne hji, edist_self]
        have hz_supp : Function.update b i z ∈ q.support := by
          rw [Walk.support_map]
          exact List.mem_map_of_mem hz
        exact ⟨Function.update b i z, hW.isConvexSet_verts hbu hbv q hq_len _ hz_supp, by simp⟩
      refine ⟨U, fun i ↦ (Subgraph.isConvex_top_induce_iff (G i) (S i)).mpr (hS i), ?_⟩
      exact hW.isInduced.eq_of_verts_eq
        (Subgraph.piBoxProd_isInduced_of_isInduced fun i _ ha _ hb hab ↦ ⟨ha, hb, hab⟩)
        hverts
  · rintro ⟨U, hU, rfl⟩
    exact Subgraph.IsConvex.piBoxProd hU

end SubgraphBoxProduct

/-! ### 2. $P_4$-Inner Isometric Edges -/

section P4InnerIsometricEdge

/-- An unordered pair of vertices `e : Sym2 V` is a *$P_4$-inner isometric edge* of `G` if
there exists an isometric graph embedding `f : pathGraph 4 ↪g G` (preserving `SimpleGraph.edist` on
all pairs of vertices of `pathGraph 4`) such that `e = s(f 1, f 2)`. -/
def IsP4InnerIsometricEdge {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ f : pathGraph 4 ↪g G,
    (∀ i j : Fin 4, G.edist (f i) (f j) = (pathGraph 4).edist i j) ∧ e = s(f 1, f 2)

/-- Definitional unfolding of `SimpleGraph.IsP4InnerIsometricEdge`. -/
lemma isP4InnerIsometricEdge_def {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    G.IsP4InnerIsometricEdge e ↔
      ∃ f : pathGraph 4 ↪g G,
        (∀ i j : Fin 4, G.edist (f i) (f j) = (pathGraph 4).edist i j) ∧ e = s(f 1, f 2) :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsP4InnerIsometricEdge`. -/
@[simp, grind =]
theorem isP4InnerIsometricEdge_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} :
    G.IsP4InnerIsometricEdge e ↔
      ∃ f : pathGraph 4 ↪g G,
        (∀ i j : Fin 4, G.edist (f i) (f j) = (pathGraph 4).edist i j) ∧ e = s(f 1, f 2) :=
  Iff.rfl

/-- Every $P_4$-inner isometric edge of `G` belongs to `G.edgeSet`. -/
theorem IsP4InnerIsometricEdge.mem_edgeSet {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsP4InnerIsometricEdge e) : e ∈ G.edgeSet := by
  obtain ⟨f, _, rfl⟩ := h
  exact f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2)

private lemma natAbs_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep := pathGraph_adj.mp hadj
    rw [Walk.length_cons]
    omega

private lemma exists_walk_length_eq_sub_pathGraph {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val → ∃ w : (pathGraph n).Walk u v, w.length = d
  | 0, u, v, huv => by obtain rfl : u = v := Fin.ext (by omega); exact ⟨.nil, rfl⟩
  | d + 1, u, v, huv => by
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj u u' := pathGraph_adj.mpr (.inl rfl)
    obtain ⟨w', hw'⟩ := exists_walk_length_eq_sub_pathGraph d u' v (by dsimp [u']; omega)
    exact ⟨.cons hadj w', by simp [hw']⟩

private lemma exists_walk_length_eq_natAbs_pathGraph {n : ℕ} (u v : Fin n) :
    ∃ w : (pathGraph n).Walk u v, w.length = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  rcases le_total u.val v.val with huv | hvu
  · obtain ⟨w, hw⟩ := exists_walk_length_eq_sub_pathGraph (v.val - u.val) u v (by omega)
    exact ⟨w, hw.trans (by omega)⟩
  · obtain ⟨w, hw⟩ := exists_walk_length_eq_sub_pathGraph (u.val - v.val) v u (by omega)
    exact ⟨w.reverse, by rw [Walk.length_reverse, hw]; omega⟩

private lemma edist_pathGraph_eq {n : ℕ} (u v : Fin n) :
    (pathGraph n).edist u v = (Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_walk_length_eq_natAbs_pathGraph u v
    exact (edist_le w).trans_eq (by exact_mod_cast hw)
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (natAbs_le_walk_length_pathGraph w)

private lemma edist_eq_two_of_adj_adj_edist_three {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (had : G.edist a d = 3) :
    G.edist a c = 2 := by
  have hle : G.edist a c ≤ 2 :=
    (Walk.cons hab (Walk.cons hbc Walk.nil)).edist_le
  cases h : G.edist a c with
  | top => simp [h] at hle
  | coe n =>
    rw [h] at hle
    have hle' : n ≤ 2 := by exact_mod_cast hle
    have htri : G.edist a d ≤ G.edist a c + G.edist c d := G.edist_triangle
    rw [had, h, edist_eq_one_iff_adj.mpr hcd] at htri
    have htri' : 3 ≤ n + 1 := by exact_mod_cast htri
    have hn : n = 2 := by omega
    subst hn
    rfl

/-- Endpoint distance-3 characterization of $P_4$-inner isometric edges: `e` is a $P_4$-inner
isometric edge of `G` if and only if `e = s(x, y)` for some path `x' - x - y - y'` of length 3 in
`G` whose endpoints `x'` and `y'` satisfy `G.edist x' y' = 3`. -/
theorem isP4InnerIsometricEdge_iff_exists_edist_eq_three {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} :
    G.IsP4InnerIsometricEdge e ↔
      ∃ x' x y y' : V,
        e = s(x, y) ∧ G.Adj x' x ∧ G.Adj x y ∧ G.Adj y y' ∧ G.edist x' y' = 3 := by
  refine ⟨fun ⟨f, hf_edist, he⟩ ↦ ?_, ?_⟩
  · refine ⟨f 0, f 1, f 2, f 3, he, f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 0 1),
      f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2),
      f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 2 3), ?_⟩
    rw [hf_edist 0 3, edist_pathGraph_eq]
    decide
  · rintro ⟨x', x, y, y', rfl, h01, h12, h23, h03⟩
    have h02 : G.edist x' y = 2 := edist_eq_two_of_adj_adj_edist_three h01 h12 h23 h03
    have h13 : G.edist x y' = 2 := by
      rw [edist_comm]
      exact edist_eq_two_of_adj_adj_edist_three h23.symm h12.symm h01.symm
        (edist_comm.trans h03)
    have hne01 : x' ≠ x := h01.ne
    have hne02 : x' ≠ y := edist_eq_zero_iff.not.mp (by rw [h02]; decide)
    have hne03 : x' ≠ y' := edist_eq_zero_iff.not.mp (by rw [h03]; decide)
    have hne12 : x ≠ y := h12.ne
    have hne13 : x ≠ y' := edist_eq_zero_iff.not.mp (by rw [h13]; decide)
    have hne23 : y ≠ y' := h23.ne
    have hn02 : ¬ G.Adj x' y := edist_eq_one_iff_adj.not.mp (by rw [h02]; decide)
    have hn03 : ¬ G.Adj x' y' := edist_eq_one_iff_adj.not.mp (by rw [h03]; decide)
    have hn13 : ¬ G.Adj x y' := edist_eq_one_iff_adj.not.mp (by rw [h13]; decide)
    let g : Fin 4 → V := ![x', x, y, y']
    have hinj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij hne01 | exact absurd hij.symm hne01
        | exact absurd hij hne02 | exact absurd hij.symm hne02
        | exact absurd hij hne03 | exact absurd hij.symm hne03
        | exact absurd hij hne12 | exact absurd hij.symm hne12
        | exact absurd hij hne13 | exact absurd hij.symm hne13
        | exact absurd hij hne23 | exact absurd hij.symm hne23
    let f : pathGraph 4 ↪g G :=
      { toFun := g
        inj' := hinj
        map_rel_iff' := by
          intro i j
          fin_cases i <;> fin_cases j <;> rw [pathGraph_adj] <;> first
            | exact iff_of_false (G.loopless.irrefl _) (by decide)
            | exact iff_of_true h01 (by decide) | exact iff_of_true h01.symm (by decide)
            | exact iff_of_true h12 (by decide) | exact iff_of_true h12.symm (by decide)
            | exact iff_of_true h23 (by decide) | exact iff_of_true h23.symm (by decide)
            | exact iff_of_false hn02 (by decide)
            | exact iff_of_false (fun h ↦ hn02 h.symm) (by decide)
            | exact iff_of_false hn03 (by decide)
            | exact iff_of_false (fun h ↦ hn03 h.symm) (by decide)
            | exact iff_of_false hn13 (by decide)
            | exact iff_of_false (fun h ↦ hn13 h.symm) (by decide) }
    refine ⟨f, fun i j ↦ ?_, rfl⟩
    have e01 : G.edist x' x = 1 := edist_eq_one_iff_adj.mpr h01
    have e12 : G.edist x y = 1 := edist_eq_one_iff_adj.mpr h12
    have e23 : G.edist y y' = 1 := edist_eq_one_iff_adj.mpr h23
    fin_cases i <;> fin_cases j <;> rw [edist_pathGraph_eq] <;> first
      | (rw [edist_self]; decide)
      | exact e01 | exact edist_comm.trans e01
      | exact h02 | exact edist_comm.trans h02
      | exact h03 | exact edist_comm.trans h03
      | exact e12 | exact edist_comm.trans e12
      | exact h13 | exact edist_comm.trans h13
      | exact e23 | exact edist_comm.trans e23

/-- Graph isomorphisms preserve and reflect $P_4$-inner isometric edges. -/
theorem Iso.isP4InnerIsometricEdge_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Sym2 V) :
    H.IsP4InnerIsometricEdge (s.map e) ↔ G.IsP4InnerIsometricEdge s := by
  refine ⟨fun ⟨f, hf, hmap⟩ ↦ ?_, fun ⟨f, hf, hs⟩ ↦ ?_⟩
  · refine ⟨e.symm.toEmbedding.comp f, fun i j ↦ ?_, ?_⟩
    · change G.edist (e.symm (f i)) (e.symm (f j)) = (pathGraph 4).edist i j
      rw [e.symm.edist_eq]
      exact hf i j
    · have h1 := congrArg (Sym2.map e.symm) hmap
      simpa [Sym2.map_map] using h1
  · refine ⟨e.toEmbedding.comp f, fun i j ↦ ?_, ?_⟩
    · change H.edist (e (f i)) (e (f j)) = (pathGraph 4).edist i j
      rw [e.edist_eq]
      exact hf i j
    · rw [hs]
      simp

end P4InnerIsometricEdge

/-! ### 3. Vanishing Dual General Position via $P_4$-Inner Isometric Edges -/

section VanishingDualGeneralPosition

private lemma exists_adj_edist_eq_two_of_isP4InnerIsometricEdge {V : Type*} {G : SimpleGraph V}
    {x y : V} (he : G.IsP4InnerIsometricEdge s(x, y)) :
    ∃ z : V, G.Adj x z ∧ G.edist z y = 2 := by
  obtain ⟨x', u, v, y', heq, hx'u, huv, hvy', hx'y'⟩ :=
    isP4InnerIsometricEdge_iff_exists_edist_eq_three.mp he
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x', hx'u.symm, edist_eq_two_of_adj_adj_edist_three hx'u huv hvy' hx'y'⟩
  · exact ⟨y', hvy', edist_eq_two_of_adj_adj_edist_three hvy'.symm huv.symm hx'u.symm
      (edist_comm.trans hx'y')⟩

/-- No $P_4$-inner isometric edge of `G` has both endpoints in a dual general position set `X`. -/
theorem IsP4InnerIsometricEdge.not_both_mem_of_isDualGeneralPositionSet
    {V : Type*} {G : SimpleGraph V} {X : Set V} (hX : G.IsDualGeneralPositionSet X)
    {x y : V} (he : G.IsP4InnerIsometricEdge s(x, y)) :
    ¬ (x ∈ X ∧ y ∈ X) := by
  rintro ⟨hxX, hyX⟩
  obtain ⟨x', u, v, y', heq, hx'u, huv, hvy', hx'y'⟩ :=
    isP4InnerIsometricEdge_iff_exists_edist_eq_three.mp he
  have huvX : u ∈ X ∧ v ∈ X := by
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hxX, hyX⟩
    · exact ⟨hyX, hxX⟩
  rcases huvX with ⟨huX, hvX⟩
  have hx'v : G.edist x' v = 2 :=
    edist_eq_two_of_adj_adj_edist_three hx'u huv hvy' hx'y'
  have huy' : G.edist u y' = 2 :=
    edist_comm.trans
      (edist_eq_two_of_adj_adj_edist_three hvy'.symm huv.symm hx'u.symm (edist_comm.trans hx'y'))
  have hx'nX : x' ∉ X := by
    intro hx'X
    let p₁ : G.Walk x' v := Walk.cons hx'u (Walk.cons huv Walk.nil)
    have hlen₁ : (p₁.length : ℕ∞) = G.edist x' v := by simp [p₁, hx'v]
    exact (isPositionable_iff_internalVertices.mp (hX.1 hx'X hvX)) p₁ hlen₁ u
      (by simp [p₁, Walk.internalVertices_def]) huX
  have hy'nX : y' ∉ X := by
    intro hy'X
    let p₂ : G.Walk u y' := Walk.cons huv (Walk.cons hvy' Walk.nil)
    have hlen₂ : (p₂.length : ℕ∞) = G.edist u y' := by simp [p₂, huy']
    exact (isPositionable_iff_internalVertices.mp (hX.1 huX hy'X)) p₂ hlen₂ v
      (by simp [p₂, Walk.internalVertices_def]) hvX
  let p : G.Walk x' y' := Walk.cons hx'u (Walk.cons huv (Walk.cons hvy' Walk.nil))
  have hlen : (p.length : ℕ∞) = G.edist x' y' := by simp [p, hx'y']
  exact (isPositionable_iff_internalVertices.mp (hX.2 hx'nX hy'nX)) p hlen u
    (by simp [p, Walk.internalVertices_def]) huX

/-- Local exclusion lemma for dual general position sets: if `x` is incident to two
$P_4$-inner isometric edges `s(x, y₁)` and `s(x, y₂)` whose opposite endpoints satisfy
`G.edist y₁ y₂ = 2`, then `x` cannot belong to any dual general position set `X`. -/
theorem not_mem_of_isDualGeneralPositionSet_of_isP4InnerIsometricEdge
    {V : Type*} {G : SimpleGraph V} {X : Set V} (hX : G.IsDualGeneralPositionSet X)
    {x y₁ y₂ : V} (hy₁ : G.IsP4InnerIsometricEdge s(x, y₁))
    (hy₂ : G.IsP4InnerIsometricEdge s(x, y₂)) (hdist : G.edist y₁ y₂ = 2) :
    x ∉ X := by
  intro hxX
  have hy₁nX : y₁ ∉ X := fun hy₁X ↦ hy₁.not_both_mem_of_isDualGeneralPositionSet hX ⟨hxX, hy₁X⟩
  have hy₂nX : y₂ ∉ X := fun hy₂X ↦ hy₂.not_both_mem_of_isDualGeneralPositionSet hX ⟨hxX, hy₂X⟩
  have hxy₁ : G.Adj x y₁ := hy₁.mem_edgeSet
  have hxy₂ : G.Adj x y₂ := hy₂.mem_edgeSet
  let p : G.Walk y₁ y₂ := Walk.cons hxy₁.symm (Walk.cons hxy₂ Walk.nil)
  have hlen : (p.length : ℕ∞) = G.edist y₁ y₂ := by simp [p, hdist]
  exact (isPositionable_iff_internalVertices.mp (hX.2 hy₁nX hy₂nX)) p hlen x
    (by simp [p, Walk.internalVertices_def]) hxX

/-- In a nontrivial connected graph whose edges are all $P_4$-inner isometric, the only dual
general position set is `∅`. -/
theorem eq_empty_of_isDualGeneralPositionSet_of_forall_isP4InnerIsometricEdge
    {V : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (hedge : ∀ e ∈ G.edgeSet, G.IsP4InnerIsometricEdge e)
    {X : Set V} (hX : G.IsDualGeneralPositionSet X) :
    X = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x
  obtain ⟨w, hwx⟩ := exists_ne x
  obtain ⟨p⟩ := hG x w
  cases p with
  | nil => exact absurd rfl hwx
  | @cons _ y _ hxy _ =>
    have hy : G.IsP4InnerIsometricEdge s(x, y) := hedge s(x, y) hxy
    obtain ⟨z, hxz, hzy⟩ := exists_adj_edist_eq_two_of_isP4InnerIsometricEdge hy
    have hz : G.IsP4InnerIsometricEdge s(x, z) := hedge s(x, z) hxz
    exact not_mem_of_isDualGeneralPositionSet_of_isP4InnerIsometricEdge hX hz hy hzy

/-- If `G` is a nontrivial connected graph whose edges are all $P_4$-inner isometric, then
`G.dualGeneralPositionNumber = 0`. -/
theorem dualGeneralPositionNumber_eq_zero_of_forall_isP4InnerIsometricEdge
    {V : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (hedge : ∀ e ∈ G.edgeSet, G.IsP4InnerIsometricEdge e) :
    G.dualGeneralPositionNumber = 0 := by
  rw [dualGeneralPositionNumber_def]
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro n ⟨S, rfl, hS⟩
  have hcoe : (S : Set V) = ∅ :=
    eq_empty_of_isDualGeneralPositionSet_of_forall_isP4InnerIsometricEdge hG hedge hS
  simp [Finset.coe_eq_empty.mp hcoe]

private lemma false_of_six_le_egirth_of_isCycle {V : Type*} {G : SimpleGraph V}
    (hg : 6 ≤ G.egirth) {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length < 6) :
    False := by
  have hle : 6 ≤ c.length := by
    exact_mod_cast hg.trans hc.egirth_le_length
  omega

private lemma isP4InnerIsometricEdge_of_six_le_egirth_aux {V : Type*} {G : SimpleGraph V}
    (hg : 6 ≤ G.egirth) {x y : V} (hxy : G.Adj x y)
    (hx : ∃ x', x' ≠ y ∧ G.Adj x x') (hy : ∃ y', y' ≠ x ∧ G.Adj y y') :
    G.IsP4InnerIsometricEdge s(x, y) := by
  obtain ⟨x', hx'y, hxx'⟩ := hx
  obtain ⟨y', hy'x, hyy'⟩ := hy
  refine isP4InnerIsometricEdge_iff_exists_edist_eq_three.mpr
    ⟨x', x, y, y', rfl, hxx'.symm, hxy, hyy', ?_⟩
  let p : G.Walk x' y' := Walk.cons hxx'.symm (Walk.cons hxy (Walk.cons hyy' Walk.nil))
  have hle : G.edist x' y' ≤ 3 := by simpa [p] using p.edist_le
  refine le_antisymm hle ?_
  by_contra! hlt
  cases h : G.edist x' y' with
  | top => simp [h] at hlt
  | coe d =>
    rw [h] at hlt
    have hd : d < 3 := by exact_mod_cast hlt
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · obtain rfl : x' = y' := G.edist_eq_zero_iff.mp (by simpa using h)
      let c : G.Walk x x := Walk.cons hxy (Walk.cons hyy' (Walk.cons hxx'.symm Walk.nil))
      refine false_of_six_le_egirth_of_isCycle hg (c := c)
        (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩) (by simp [c])
      simp [c, hx'y.symm, hxy.ne.symm, hxx'.ne.symm]
    · have hx'y' : G.Adj x' y' := G.edist_eq_one_iff_adj.mp (by simpa using h)
      let c : G.Walk x x :=
        Walk.cons hxy (Walk.cons hyy' (Walk.cons hx'y'.symm (Walk.cons hxx'.symm Walk.nil)))
      refine false_of_six_le_egirth_of_isCycle hg (c := c)
        (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩) (by simp [c])
      simp [c, hyy'.ne, hx'y.symm, hxy.ne.symm, hx'y'.ne.symm, hy'x, hxx'.ne.symm]
    · obtain ⟨hx'y'_ne, -, z, hx'z, hy'z⟩ := G.edist_eq_two_iff.mp (by simpa using h)
      rw [mem_neighborSet] at hx'z hy'z
      have hzx : z ≠ x := by
        intro hzx
        rw [hzx] at hy'z
        let c : G.Walk x x := Walk.cons hxy (Walk.cons hyy' (Walk.cons hy'z Walk.nil))
        refine false_of_six_le_egirth_of_isCycle hg (c := c)
          (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩) (by simp [c])
        simp [c, hyy'.ne, hxy.ne.symm, hy'x]
      have hzy : z ≠ y := by
        intro hzy
        rw [hzy] at hx'z
        let c : G.Walk x x := Walk.cons hxy (Walk.cons hx'z.symm (Walk.cons hxx'.symm Walk.nil))
        refine false_of_six_le_egirth_of_isCycle hg (c := c)
          (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩) (by simp [c])
        simp [c, hx'y.symm, hxy.ne.symm, hxx'.ne.symm]
      let c : G.Walk x x := Walk.cons hxy
        (Walk.cons hyy' (Walk.cons hy'z (Walk.cons hx'z.symm (Walk.cons hxx'.symm Walk.nil))))
      refine false_of_six_le_egirth_of_isCycle hg (c := c)
        (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩) (by simp [c])
      simp [c, hyy'.ne, hzy.symm, hx'y.symm, hxy.ne.symm, hy'z.ne, hx'y'_ne.symm, hy'x,
        hx'z.ne.symm, hzx, hxx'.ne.symm]

/-- In any locally finite graph `G` with `6 ≤ G.egirth` and every vertex of degree at least `2`,
every edge of `G` is a $P_4$-inner isometric edge. -/
theorem isP4InnerIsometricEdge_of_six_le_egirth_of_two_le_degree
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hg : 6 ≤ G.egirth) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsP4InnerIsometricEdge e := by
  classical
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : G.Adj x y := he
    have hex : ∀ u w : V, ∃ u', u' ≠ w ∧ G.Adj u u' := fun u w ↦ by
      have hcard : 0 < ((G.neighborFinset u).erase w).card := by
        have hpred := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := w)
        rw [card_neighborFinset_eq_degree] at hpred
        have hu := hdeg u
        omega
      obtain ⟨u', hu'⟩ := Finset.card_pos.mp hcard
      rw [Finset.mem_erase, mem_neighborFinset] at hu'
      exact ⟨u', hu'.1, hu'.2⟩
    exact isP4InnerIsometricEdge_of_six_le_egirth_aux hg hxy (hex x y) (hex y x)

/-- In any finite graph `G` with `6 ≤ G.egirth` and `2 ≤ G.minDegree`, every edge of `G` is a
$P_4$-inner isometric edge. -/
theorem isP4InnerIsometricEdge_of_six_le_egirth
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : 6 ≤ G.egirth) (hdeg : 2 ≤ G.minDegree)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsP4InnerIsometricEdge e :=
  isP4InnerIsometricEdge_of_six_le_egirth_of_two_le_degree hg
    (fun v ↦ hdeg.trans (G.minDegree_le_degree v)) he

/-- In any finite connected graph `G` of girth at least `6`, `G.dualGeneralPositionNumber = 0`
if and only if `2 ≤ G.minDegree`. -/
theorem dualGeneralPositionNumber_eq_zero_iff_two_le_minDegree_of_six_le_girth
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hg : 6 ≤ G.girth) :
    G.dualGeneralPositionNumber = 0 ↔ 2 ≤ G.minDegree := by
  refine ⟨fun hzero ↦ ?_, fun hdeg ↦ ?_⟩
  · by_contra! hlt
    have _ : Nonempty V := hG.nonempty
    obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
    have hle_one : (G.neighborFinset u).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree, ← hu]
      omega
    have husimp : G.IsSimplicial u := fun a ha b hb hab ↦
      absurd (Finset.card_le_one.mp hle_one a ((mem_neighborFinset G u a).mpr ha)
        b ((mem_neighborFinset G u b).mpr hb)) hab
    have hdual : G.IsDualGeneralPositionSet ({u} : Set V) :=
      isDualGeneralPositionSet_of_subset_simplicialVerts (Set.singleton_subset_iff.mpr husimp)
    have hle : ({u} : Set V).ncard ≤ G.dualGeneralPositionNumber :=
      hdual.ncard_le_dualGeneralPositionNumber
    rw [Set.ncard_singleton, hzero] at hle
    omega
  · have _ : Nonempty V := hG.nonempty
    obtain ⟨v⟩ := ‹Nonempty V›
    have hcard : 1 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]
      exact lt_of_lt_of_le (by decide) (hdeg.trans (G.minDegree_le_degree v))
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hcard
    have _ : Nontrivial V := ⟨⟨a, b, hab⟩⟩
    have heg : (6 : ℕ∞) ≤ G.egirth :=
      (by exact_mod_cast hg : (6 : ℕ∞) ≤ (G.girth : ℕ∞)).trans natCast_girth_le_egirth
    exact dualGeneralPositionNumber_eq_zero_of_forall_isP4InnerIsometricEdge hG
      fun e he ↦ isP4InnerIsometricEdge_of_six_le_egirth heg hdeg he

end VanishingDualGeneralPosition

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Positive $P_4$-inner isometric edge witness: the middle edge `s(1, 2)` of `pathGraph 4` is a
$P_4$-inner isometric edge. -/
theorem isP4InnerIsometricEdge_pathGraph_four_middle :
    (pathGraph 4).IsP4InnerIsometricEdge s(1, 2) :=
  ⟨Embedding.refl, fun _ _ ↦ rfl, rfl⟩

/-- Negative $P_4$-inner isometric edge witness: the end edge `s(0, 1)` of `pathGraph 4` is not
a $P_4$-inner isometric edge. -/
theorem not_isP4InnerIsometricEdge_pathGraph_four_end :
    ¬ (pathGraph 4).IsP4InnerIsometricEdge s(0, 1) := by
  intro h
  obtain ⟨x', x, y, y', heq, hx'x, _, hyy', hx'y'⟩ :=
    isP4InnerIsometricEdge_iff_exists_edist_eq_three.mp h
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hx' : x' = 1 := by
      fin_cases x' <;> simp [pathGraph_adj] at hx'x ⊢
    subst hx'
    rw [edist_pathGraph_eq] at hx'y'
    fin_cases y' <;> simp at hx'y'
  · have hy' : y' = 1 := by
      fin_cases y' <;> simp [pathGraph_adj] at hyy' ⊢
    subst hy'
    rw [edist_pathGraph_eq] at hx'y'
    fin_cases x' <;> simp at hx'y'

/-- Positive nontrivial convex box-product subgraph witness: the $2 \times 2$ square subgraph
induced by `{0, 1} ×ˢ {0, 1}` is geodesically convex in `pathGraph 3 □ pathGraph 3`. -/
theorem isConvex_boxProd_witness :
    Subgraph.IsConvex
      (((⊤ : (pathGraph 3).Subgraph).induce ({0, 1} : Set (Fin 3))).boxProd
        ((⊤ : (pathGraph 3).Subgraph).induce ({0, 1} : Set (Fin 3)))) := by
  refine Subgraph.IsConvex.boxProd ?_ ?_ <;>
    exact (Subgraph.isConvex_top_induce_iff (pathGraph 3) _).mpr
      (isConvexSet_pair_of_adj (by decide : (pathGraph 3).Adj 0 1))

/-- Positive empty-factor convex box-product subgraph witness: `⊤.boxProd ⊥` is geodesically
convex in `pathGraph 3 □ pathGraph 3`. -/
theorem isConvex_boxProd_bot_witness :
    Subgraph.IsConvex ((⊤ : (pathGraph 3).Subgraph).boxProd (⊥ : (pathGraph 3).Subgraph)) := by
  rw [Subgraph.boxProd_bot_right]
  exact Subgraph.isConvex_bot _

/-- Negative convexity witness: the $3$-vertex L-shaped induced subgraph on
`{(0, 0), (1, 0), (1, 1)}` is not geodesically convex in `pathGraph 3 □ pathGraph 3`. -/
theorem not_isConvex_boxProd_lShape_witness :
    ¬ Subgraph.IsConvex ((⊤ : (pathGraph 3 □ pathGraph 3).Subgraph).induce
      ({(0, 0), (1, 0), (1, 1)} : Set (Fin 3 × Fin 3))) := by
  intro hconv
  have h01 : (pathGraph 3 □ pathGraph 3).Adj (0, 0) (0, 1) := by
    simp [SimpleGraph.boxProd_adj, pathGraph_adj]
  have h12 : (pathGraph 3 □ pathGraph 3).Adj (0, 1) (1, 1) := by
    simp [SimpleGraph.boxProd_adj, pathGraph_adj]
  let p : (pathGraph 3 □ pathGraph 3).Walk (0, 0) (1, 1) :=
    Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hed : (pathGraph 3 □ pathGraph 3).edist (0, 0) (1, 1) = 2 := by
    simp only [edist_boxProd, edist_pathGraph_eq]
    decide
  have hmem : ((0 : Fin 3), (1 : Fin 3)) ∈
      ({(0, 0), (1, 0), (1, 1)} : Set (Fin 3 × Fin 3)) :=
    hconv.isConvexSet_verts (by simp) (by simp) p (by simp [p, hed]) (0, 1) (by simp [p])
  revert hmem
  decide

private lemma cycleGraph_six_adj_parity {u v : Fin 6} (h : (cycleGraph 6).Adj u v) :
    (u.val + v.val) % 2 = 1 := by
  revert u v h
  decide

private lemma cycleGraph_six_walk_length_parity {a b : Fin 6} (w : (cycleGraph 6).Walk a b) :
    (a.val + b.val + w.length) % 2 = 0 := by
  induction w with
  | nil =>
    simp only [Walk.length_nil, add_zero]
    omega
  | @cons _ _ _ huv _ ih =>
    have hp := cycleGraph_six_adj_parity huv
    rw [Walk.length_cons]
    omega

private lemma cycleGraph_six_no_four_cycle :
    ∀ a b x y : Fin 6, (cycleGraph 6).Adj a x → (cycleGraph 6).Adj x b →
      (cycleGraph 6).Adj b y → (cycleGraph 6).Adj y a → x ≠ y → a = b := by
  decide

private lemma six_le_length_cycleGraph_six_of_isCycle {a : Fin 6}
    {w : (cycleGraph 6).Walk a a} (hw : w.IsCycle) :
    6 ≤ w.length := by
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hpar : w.length % 2 = 0 := by
    have := cycleGraph_six_walk_length_parity w
    omega
  by_contra! hlt
  have hlen : w.length = 4 := by omega
  let x := w.getVert 1
  let b := w.getVert 2
  let y := w.getVert 3
  have hax : (cycleGraph 6).Adj a x := by
    simpa using w.adj_getVert_succ (by omega : 0 < w.length)
  have hxb : (cycleGraph 6).Adj x b := w.adj_getVert_succ (by omega : 1 < w.length)
  have hby : (cycleGraph 6).Adj b y := w.adj_getVert_succ (by omega : 2 < w.length)
  have hya' := w.adj_getVert_succ (by omega : 3 < w.length)
  have hya : (cycleGraph 6).Adj y a := by
    rw [show 3 + 1 = w.length by omega, w.getVert_length] at hya'
    exact hya'
  have hxy : x ≠ y := fun heq ↦ by
    have h13 : w.getVert 1 = w.getVert 3 := heq
    have := hw.getVert_injOn' (by simp; omega) (by simp; omega) h13
    omega
  have hab : a = b := cycleGraph_six_no_four_cycle a b x y hax hxb hby hya hxy
  have hne : a ≠ b := fun heq ↦ by
    have h02 : w.getVert 0 = w.getVert 2 := by simpa [b] using heq
    have := hw.getVert_injOn' (by simp) (by simp; omega) h02
    omega
  exact hne hab

/-- The $6$-cycle `cycleGraph 6` has dual general position number `0` (witnessing vanishing dual
general position number for connected graphs of girth at least `6` and minimum degree at least
`2`). -/
theorem dualGeneralPositionNumber_cycleGraph_six :
    (cycleGraph 6).dualGeneralPositionNumber = 0 := by
  have hconn : (cycleGraph 6).Connected := connected_cycleGraph_add_one
  have hgirth : 6 ≤ (cycleGraph 6).girth := by
    obtain ⟨a, w, hw, hlen⟩ := exists_girth_eq_length.mpr
      fun hacyc ↦ hacyc _ (cycleGraph.isCycle_cycle (n := 3))
    exact hlen ▸ six_le_length_cycleGraph_six_of_isCycle hw
  have hdeg : 2 ≤ (cycleGraph 6).minDegree :=
    le_minDegree_of_forall_le_degree _ _ fun v ↦ by rw [cycleGraph_degree_three_le]
  exact (dualGeneralPositionNumber_eq_zero_iff_two_le_minDegree_of_six_le_girth
    hconn hgirth).mpr hdeg

/-- The $5$-cycle `cycleGraph 5` has dual general position number at least `2` (witnessing
sharpness of the girth-`6` threshold in
`SimpleGraph.dualGeneralPositionNumber_eq_zero_iff_two_le_minDegree_of_six_le_girth`). -/
theorem two_le_dualGeneralPositionNumber_cycleGraph_five :
    2 ≤ (cycleGraph 5).dualGeneralPositionNumber := by
  simpa [Set.ncard_pair (by decide : (0 : Fin 5) ≠ 1)] using
    isDualGeneralPositionSet_cycleGraph_five_pair.ncard_le_dualGeneralPositionNumber

end ConcreteWitnesses

end SimpleGraph
