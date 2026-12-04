module

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex

/-!
# Graph Routings, Vertex and Edge Forwarding Indices, and Classical Bounds

This module formalizes all-pairs elementary-path routings on simple graphs, minimal and symmetric
routings, vertex and edge loads, the vertex-forwarding indices
`PaperLib.SimpleGraph.vertexForwardingIndex` ($\xi(G)$) and
`PaperLib.SimpleGraph.minVertexForwardingIndex` ($\xi_m(G)$) of Chung, Coffman, Reiman, and Simon
(1987), and the edge-forwarding indices `PaperLib.SimpleGraph.edgeForwardingIndex` ($\pi(G)$) and
`PaperLib.SimpleGraph.minEdgeForwardingIndex` ($\pi_m(G)$) of Heydemann, Meyer, and Sotteau
(1989), proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.Routing`, `PaperLib.SimpleGraph.Routing.IsMinimal`,
  `PaperLib.SimpleGraph.Routing.IsSymmetric`, `PaperLib.SimpleGraph.Routing.vertexLoad`,
  `PaperLib.SimpleGraph.Routing.vertexForwardingIndex`,
  `PaperLib.SimpleGraph.vertexForwardingIndex`,
  `PaperLib.SimpleGraph.minVertexForwardingIndex`, `PaperLib.SimpleGraph.Routing.edgeLoad`,
  `PaperLib.SimpleGraph.Routing.edgeForwardingIndex`,
  `PaperLib.SimpleGraph.edgeForwardingIndex`, `PaperLib.SimpleGraph.minEdgeForwardingIndex`,
  `PaperLib.SimpleGraph.Routing.ofSubsingleton`, `PaperLib.SimpleGraph.Reachable.shortestPath`,
  `PaperLib.SimpleGraph.Connected.shortestPath`, `PaperLib.SimpleGraph.Iso.routingEquiv`,
  `PaperLib.SimpleGraph.Routing.top`: routings, loads, forwarding indices, canonical shortest
  paths, isomorphism pushforwards, and standard routings.

## Main results

* `PaperLib.SimpleGraph.nonempty_routing_iff`,
  `PaperLib.SimpleGraph.nonempty_isMinimal_routing_iff`,
  `PaperLib.SimpleGraph.exists_isMinimal_isSymmetric_routing_iff`,
  `PaperLib.SimpleGraph.Iso.vertexForwardingIndex_eq`,
  `PaperLib.SimpleGraph.Iso.minVertexForwardingIndex_eq`,
  `PaperLib.SimpleGraph.Iso.edgeForwardingIndex_eq`,
  `PaperLib.SimpleGraph.Iso.minEdgeForwardingIndex_eq`,
  `PaperLib.SimpleGraph.vertexForwardingIndex_le_minVertexForwardingIndex`,
  `PaperLib.SimpleGraph.edgeForwardingIndex_le_minEdgeForwardingIndex`: routing existence,
  isomorphism invariance, and minimal-routing upper bounds.
* `PaperLib.SimpleGraph.Routing.one_le_length_path`, `PaperLib.SimpleGraph.Routing.sum_vertexLoad`,
  `PaperLib.SimpleGraph.Routing.sum_vertexLoad_eq_sum_subtype`,
  `PaperLib.SimpleGraph.Routing.sum_edgeLoad`,
  `PaperLib.SimpleGraph.Routing.sum_edgeLoad_edgeFinset`,
  `PaperLib.SimpleGraph.Connected.card_mul_pred_le_sum_transmission`,
  `PaperLib.SimpleGraph.Routing.IsMinimal.sum_vertexLoad`,
  `PaperLib.SimpleGraph.Routing.IsMinimal.sum_edgeLoad`,
  `PaperLib.SimpleGraph.Routing.IsMinimal.sum_edgeLoad_eq_two_mul_wienerIndex`,
  `PaperLib.SimpleGraph.Connected.sum_transmission_sub_le_card_mul_vertexForwardingIndex`,
  `PaperLib.SimpleGraph.Connected.two_mul_sum_transmission_le_card_mul_edgeForwardingIndex`: load
  double-counting identities and Chung--Coffman--Reiman--Simon lower bounds.
* `PaperLib.SimpleGraph.IsRegularOfDegree.one_le_of_adj`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.lt_card`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.lt_card_of_edgeSet_nonempty`,
  `PaperLib.SimpleGraph.Routing.IsMinimal.edgeLoad_le_two_mul_sub_add_vertexLoad`,
  `PaperLib.SimpleGraph.minEdgeForwardingIndex_le_two_mul_sub_add_minVertexForwardingIndex`,
  `PaperLib.SimpleGraph.vertexForwardingIndex_top`,
  `PaperLib.SimpleGraph.minVertexForwardingIndex_top`,
  `PaperLib.SimpleGraph.edgeForwardingIndex_top`,
  `PaperLib.SimpleGraph.minEdgeForwardingIndex_top`: Heydemann--Meyer--Sotteau bounds and
  complete-graph evaluations.

## References

* M.-C. Heydemann, J.-C. Meyer, and D. Sotteau,
  *On forwarding indices of networks*,
  Discrete Applied Mathematics (1989),
  DOI `10.1016/0166-218x(89)90022-x`.
* P. Solé,
  *The edge-forwarding index of orbital regular graphs*,
  Discrete Mathematics (1994),
  DOI `10.1016/0012-365x(92)00528-y`.
* G. Gauyacq,
  *Edge-forwarding index of star graphs and other Cayley graphs*,
  Discrete Applied Mathematics (1997),
  DOI `10.1016/s0166-218x(97)00052-8`.
* J. A. Bondy and U. S. R. Murty,
  *Graph Theory*,
  Springer, London, 2007,
  DOI `10.1007/978-1-84628-970-5`.
* R. Hammack, W. Imrich, and S. Klavžar,
  *Handbook of Product Graphs*,
  CRC Press, Boca Raton, FL, 2011,
  DOI `10.1201/b10959`.
* B. Bollobás,
  *Modern Graph Theory*,
  Springer, New York, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Routings, Minimal and Symmetric Routings, Loads, and Forwarding Indices -/

section RoutingDefs

variable {V : Type*} {G : SimpleGraph V}

/-- An all-pairs *routing* on a simple graph `G`, assigning to every ordered pair of distinct
vertices `(u, v)` an elementary path `G.Path u v` from `u` to `v`. -/
@[ext]
structure Routing (G : SimpleGraph V) where
  /-- The routed elementary path from `u` to `v` for distinct vertices `u ≠ v`. -/
  path : ∀ ⦃u v : V⦄, u ≠ v → G.Path u v

/-- Two routings on `G` are equal if their underlying walks agree on all distinct vertex pairs. -/
theorem Routing.ext_walk {R₁ R₂ : Routing G}
    (h : ∀ ⦃u v : V⦄ (huv : u ≠ v), (R₁.path huv).1 = (R₂.path huv).1) : R₁ = R₂ := by
  ext u v huv
  exact h huv

private lemma Routing.path_congr (R : Routing G) {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    (R.path h₁).1 = (R.path h₂).1.copy hu.symm hv.symm := by
  subst hu hv; rfl

/-- A routing `R` on `G` is *minimal* if every routed path has length `G.dist u v`. -/
@[expose]
def Routing.IsMinimal (R : Routing G) : Prop :=
  ∀ ⦃u v : V⦄ (h : u ≠ v), (R.path h).1.length = G.dist u v

/-- Definitional unfolding of `PaperLib.SimpleGraph.Routing.IsMinimal`. -/
theorem Routing.isMinimal_def (R : Routing G) :
    R.IsMinimal = ∀ ⦃u v : V⦄ (h : u ≠ v), (R.path h).1.length = G.dist u v := rfl

/-- Equivalence characterization of `PaperLib.SimpleGraph.Routing.IsMinimal`. -/
@[grind =]
theorem Routing.isMinimal_iff (R : Routing G) :
    R.IsMinimal ↔ ∀ ⦃u v : V⦄ (h : u ≠ v), (R.path h).1.length = G.dist u v := Iff.rfl

/-- Every path in a minimal routing achieves `G.dist u v`. -/
theorem Routing.IsMinimal.length_eq {R : Routing G} (hR : R.IsMinimal) {u v : V} (h : u ≠ v) :
    (R.path h).1.length = G.dist u v := hR h

/-- A routing `R` on `G` is *symmetric* if reversing the endpoints reverses the routed walk. -/
@[expose]
def Routing.IsSymmetric (R : Routing G) : Prop :=
  ∀ ⦃u v : V⦄ (h : u ≠ v), (R.path h.symm).1 = (R.path h).1.reverse

/-- Definitional unfolding of `PaperLib.SimpleGraph.Routing.IsSymmetric`. -/
theorem Routing.isSymmetric_def (R : Routing G) :
    R.IsSymmetric = ∀ ⦃u v : V⦄ (h : u ≠ v), (R.path h.symm).1 = (R.path h).1.reverse := rfl

/-- Equivalence characterization of `PaperLib.SimpleGraph.Routing.IsSymmetric`. -/
@[grind =]
theorem Routing.isSymmetric_iff (R : Routing G) :
    R.IsSymmetric ↔ ∀ ⦃u v : V⦄ (h : u ≠ v), (R.path h.symm).1 = (R.path h).1.reverse := Iff.rfl

/-- Under a symmetric routing, `R.path h.symm` equals `(R.path h).reverse`. -/
theorem Routing.IsSymmetric.path_symm {R : Routing G} (hR : R.IsSymmetric) {u v : V} (h : u ≠ v) :
    R.path h.symm = (R.path h).reverse :=
  Subtype.ext (hR h)

/-- Every routed path between distinct vertices has length at least `1`. -/
theorem Routing.one_le_length_path (R : Routing G) {u v : V} (h : u ≠ v) :
    1 ≤ (R.path h).1.length :=
  Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne h)

/-- Every routed path between distinct vertices has length at least `G.dist u v`. -/
theorem Routing.dist_le_length_path (R : Routing G) {u v : V} (h : u ≠ v) :
    G.dist u v ≤ (R.path h).1.length :=
  G.dist_le (R.path h).1

/-- If `G` admits a routing, then any two vertices of `G` are mutually reachable. -/
theorem Routing.reachable (R : Routing G) (u v : V) : G.Reachable u v := by
  classical
  exact if h : u = v then h ▸ Reachable.rfl else (R.path h).1.reachable

/-- If `G` admits a routing, then `1 ≤ G.dist u v` for all distinct `u ≠ v`. -/
theorem Routing.one_le_dist (R : Routing G) {u v : V} (h : u ≠ v) : 1 ≤ G.dist u v :=
  (R.reachable u v).pos_dist_of_ne h

end RoutingDefs

section LoadsAndForwardingIndices

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The *vertex load* $\xi_x(G, R)$ of `x` under `R`: the number of ordered pairs `p` of distinct
vertices such that `x` is an internal vertex of `R.path p.2`. -/
noncomputable def Routing.vertexLoad (R : Routing G) (x : V) : ℕ :=
  (Set.toFinite {p : {p : V × V // p.1 ≠ p.2} |
    x ∈ (R.path p.2).1.support ∧ x ≠ p.1.1 ∧ x ≠ p.1.2}).toFinset.card

/-- Definitional unfolding of `PaperLib.SimpleGraph.Routing.vertexLoad`. -/
theorem Routing.vertexLoad_def (R : Routing G) (x : V) :
    R.vertexLoad x =
      (Set.toFinite {p : {p : V × V // p.1 ≠ p.2} |
        x ∈ (R.path p.2).1.support ∧ x ≠ p.1.1 ∧ x ≠ p.1.2}).toFinset.card := by rfl

/-- Characterization of `PaperLib.SimpleGraph.Routing.vertexLoad` via `Finset.univ.offDiag`. -/
theorem Routing.vertexLoad_eq_card_offDiag_filter [DecidableEq V] (R : Routing G) (x : V) :
    R.vertexLoad x =
      #(Finset.univ.offDiag.attach.filter fun p ↦
        x ∈ (R.path (Finset.mem_offDiag.mp p.2).2.2).1.support ∧ x ≠ p.1.1 ∧ x ≠ p.1.2) := by
  rw [Routing.vertexLoad_def]
  refine Finset.card_bij
    (fun p _ ↦ ⟨p.1, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, p.2⟩⟩)
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ Subtype.ext (Subtype.mk.inj h)) (fun q hq ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩
  · refine ⟨⟨q.1, (Finset.mem_offDiag.mp q.2).2.2⟩, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hq).2

/-- The *vertex-forwarding index* $\xi(G, R)$ of `G` with respect to `R`, defined as the maximum
vertex load over `V` (and `0` when `V` is empty). -/
noncomputable def Routing.vertexForwardingIndex (R : Routing G) : ℕ :=
  Finset.univ.sup R.vertexLoad

/-- Definitional unfolding of `PaperLib.SimpleGraph.Routing.vertexForwardingIndex`. -/
theorem Routing.vertexForwardingIndex_def (R : Routing G) :
    R.vertexForwardingIndex = Finset.univ.sup R.vertexLoad := by rfl

/-- Every vertex has vertex load at most `R.vertexForwardingIndex`. -/
theorem Routing.vertexLoad_le_vertexForwardingIndex (R : Routing G) (x : V) :
    R.vertexLoad x ≤ R.vertexForwardingIndex :=
  Finset.le_sup (f := R.vertexLoad) (Finset.mem_univ x)

/-- Upper-bound characterization for `R.vertexForwardingIndex`. -/
@[grind =]
theorem Routing.vertexForwardingIndex_le_iff (R : Routing G) {k : ℕ} :
    R.vertexForwardingIndex ≤ k ↔ ∀ x : V, R.vertexLoad x ≤ k := by
  simp [Routing.vertexForwardingIndex_def]

/-- On a nonempty finite vertex type, `R.vertexForwardingIndex` is attained at some vertex. -/
theorem Routing.exists_vertexLoad_eq_vertexForwardingIndex [Nonempty V] (R : Routing G) :
    ∃ x : V, R.vertexLoad x = R.vertexForwardingIndex := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty R.vertexLoad
  exact ⟨x, hx.symm⟩

variable (G) in
/-- The *vertex-forwarding index* $\xi(G)$ of a finite simple graph `G`, minimizing
`R.vertexForwardingIndex` over all `R : Routing G` (and `0` when `Routing G` is empty). -/
noncomputable def vertexForwardingIndex : ℕ :=
  sInf (Set.range (Routing.vertexForwardingIndex (G := G)))

/-- Definitional unfolding of `PaperLib.SimpleGraph.vertexForwardingIndex`. -/
theorem vertexForwardingIndex_def (G : SimpleGraph V) :
    vertexForwardingIndex G = sInf (Set.range (Routing.vertexForwardingIndex (G := G))) := by rfl

/-- `vertexForwardingIndex G ≤ R.vertexForwardingIndex` for every routing `R` on `G`. -/
theorem vertexForwardingIndex_le (R : Routing G) :
    vertexForwardingIndex G ≤ R.vertexForwardingIndex :=
  Nat.sInf_le ⟨R, rfl⟩

/-- When `G` admits a routing, some routing attains `vertexForwardingIndex G`. -/
theorem exists_routing_vertexForwardingIndex_eq (_h : Nonempty (Routing G)) :
    ∃ R : Routing G, R.vertexForwardingIndex = vertexForwardingIndex G :=
  Nat.sInf_mem (Set.range_nonempty _)

/-- When `G` admits no routings, `vertexForwardingIndex G = 0`. -/
theorem vertexForwardingIndex_eq_zero_of_isEmpty_routing (h : IsEmpty (Routing G)) :
    vertexForwardingIndex G = 0 := by
  rw [vertexForwardingIndex_def, Set.range_eq_empty_iff.mpr h, Nat.sInf_empty]

variable (G) in
/-- The *minimal vertex-forwarding index* $\xi_m(G)$ of `G`, minimizing `R.vertexForwardingIndex`
over all minimal routings `R` on `G` (and `0` when no minimal routing exists). -/
noncomputable def minVertexForwardingIndex : ℕ :=
  sInf (Routing.vertexForwardingIndex '' {R : Routing G | R.IsMinimal})

/-- Definitional unfolding of `PaperLib.SimpleGraph.minVertexForwardingIndex`. -/
theorem minVertexForwardingIndex_def (G : SimpleGraph V) :
    minVertexForwardingIndex G =
      sInf (Routing.vertexForwardingIndex '' {R : Routing G | R.IsMinimal}) := by rfl

/-- For every minimal routing `R` on `G`,
`minVertexForwardingIndex G ≤ R.vertexForwardingIndex`. -/
theorem minVertexForwardingIndex_le {R : Routing G} (hR : R.IsMinimal) :
    minVertexForwardingIndex G ≤ R.vertexForwardingIndex :=
  Nat.sInf_le ⟨R, hR, rfl⟩

/-- When `G` admits a minimal routing, some minimal routing attains
`minVertexForwardingIndex G`. -/
theorem exists_isMinimal_routing_vertexForwardingIndex_eq
    (h : {R : Routing G | R.IsMinimal}.Nonempty) :
    ∃ R : Routing G, R.IsMinimal ∧ R.vertexForwardingIndex = minVertexForwardingIndex G :=
  Nat.sInf_mem (h.image Routing.vertexForwardingIndex)

/-- When `G` admits no minimal routing, `minVertexForwardingIndex G = 0`. -/
theorem minVertexForwardingIndex_eq_zero_of_not_exists_isMinimal
    (h : ¬ ∃ R : Routing G, R.IsMinimal) : minVertexForwardingIndex G = 0 := by
  have hempty : {R : Routing G | R.IsMinimal} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun R hR ↦ h ⟨R, hR⟩
  rw [minVertexForwardingIndex_def, hempty, Set.image_empty, Nat.sInf_empty]

/-- The *edge load* $\pi_e(G, R)$ of `e : Sym2 V` under `R`: the number of ordered pairs `p` of
distinct vertices whose routed path `R.path p.2` traverses `e`. -/
noncomputable def Routing.edgeLoad (R : Routing G) (e : Sym2 V) : ℕ :=
  (Set.toFinite {p : {p : V × V // p.1 ≠ p.2} | e ∈ (R.path p.2).1.edges}).toFinset.card

/-- Definitional unfolding of `PaperLib.SimpleGraph.Routing.edgeLoad`. -/
theorem Routing.edgeLoad_def (R : Routing G) (e : Sym2 V) :
    R.edgeLoad e =
      (Set.toFinite {p : {p : V × V // p.1 ≠ p.2} | e ∈ (R.path p.2).1.edges}).toFinset.card := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.Routing.edgeLoad` via `Finset.univ.offDiag`. -/
theorem Routing.edgeLoad_eq_card_offDiag_filter [DecidableEq V] (R : Routing G) (e : Sym2 V) :
    R.edgeLoad e =
      #(Finset.univ.offDiag.attach.filter fun p ↦
        e ∈ (R.path (Finset.mem_offDiag.mp p.2).2.2).1.edges) := by
  rw [Routing.edgeLoad_def]
  refine Finset.card_bij
    (fun p _ ↦ ⟨p.1, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, p.2⟩⟩)
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ Subtype.ext (Subtype.mk.inj h)) (fun q hq ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩
  · refine ⟨⟨q.1, (Finset.mem_offDiag.mp q.2).2.2⟩, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hq).2

/-- Any `e : Sym2 V` outside `G.edgeSet` has edge load `0`. -/
theorem Routing.edgeLoad_eq_zero_of_not_mem_edgeSet (R : Routing G) {e : Sym2 V}
    (he : e ∉ G.edgeSet) : R.edgeLoad e = 0 := by
  rw [Routing.edgeLoad_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun p hp ↦ he (Walk.edges_subset_edgeSet (R.path p.2).1 ((Set.Finite.mem_toFinset _).mp hp))

/-- The *edge-forwarding index* $\pi(G, R)$ of `G` with respect to `R`, defined as the maximum edge
load over `G.edgeSet` (and `0` when `G.edgeSet` is empty). -/
noncomputable def Routing.edgeForwardingIndex (R : Routing G) : ℕ :=
  (Set.toFinite G.edgeSet).toFinset.sup R.edgeLoad

/-- Definitional unfolding of `PaperLib.SimpleGraph.Routing.edgeForwardingIndex`. -/
theorem Routing.edgeForwardingIndex_def (R : Routing G) :
    R.edgeForwardingIndex = (Set.toFinite G.edgeSet).toFinset.sup R.edgeLoad := by rfl

/-- Agreement of `R.edgeForwardingIndex` with `G.edgeFinset.sup R.edgeLoad`. -/
theorem Routing.edgeForwardingIndex_eq_sup_edgeFinset [Fintype G.edgeSet] (R : Routing G) :
    R.edgeForwardingIndex = G.edgeFinset.sup R.edgeLoad := by
  rw [Routing.edgeForwardingIndex_def]; congr 1; ext e; simp

/-- Every edge `e ∈ G.edgeSet` has edge load at most `R.edgeForwardingIndex`. -/
theorem Routing.edgeLoad_le_edgeForwardingIndex (R : Routing G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    R.edgeLoad e ≤ R.edgeForwardingIndex :=
  Finset.le_sup (f := R.edgeLoad) ((Set.Finite.mem_toFinset _).mpr he)

/-- Upper-bound characterization for `R.edgeForwardingIndex`. -/
@[grind =]
theorem Routing.edgeForwardingIndex_le_iff (R : Routing G) {k : ℕ} :
    R.edgeForwardingIndex ≤ k ↔ ∀ e ∈ G.edgeSet, R.edgeLoad e ≤ k := by
  simp [Routing.edgeForwardingIndex_def]

/-- When `G` has at least one edge, `R.edgeForwardingIndex` is attained on some edge of `G`. -/
theorem Routing.exists_edgeLoad_eq_edgeForwardingIndex (R : Routing G) (he : G.edgeSet.Nonempty) :
    ∃ e ∈ G.edgeSet, R.edgeLoad e = R.edgeForwardingIndex := by
  obtain ⟨e₀, he₀⟩ := he
  obtain ⟨e, he_mem, hmax⟩ :=
    Finset.exists_mem_eq_sup _ ⟨e₀, (Set.Finite.mem_toFinset _).mpr he₀⟩ R.edgeLoad
  exact ⟨e, (Set.Finite.mem_toFinset _).mp he_mem, hmax.symm⟩

variable (G) in
/-- The *edge-forwarding index* $\pi(G)$ of a finite simple graph `G`, minimizing
`R.edgeForwardingIndex` over all `R : Routing G` (and `0` when `Routing G` is empty). -/
noncomputable def edgeForwardingIndex : ℕ :=
  sInf (Set.range (Routing.edgeForwardingIndex (G := G)))

/-- Definitional unfolding of `PaperLib.SimpleGraph.edgeForwardingIndex`. -/
theorem edgeForwardingIndex_def (G : SimpleGraph V) :
    edgeForwardingIndex G = sInf (Set.range (Routing.edgeForwardingIndex (G := G))) := by rfl

/-- `edgeForwardingIndex G ≤ R.edgeForwardingIndex` for every routing `R` on `G`. -/
theorem edgeForwardingIndex_le (R : Routing G) :
    edgeForwardingIndex G ≤ R.edgeForwardingIndex :=
  Nat.sInf_le ⟨R, rfl⟩

/-- When `G` admits a routing, some routing attains `edgeForwardingIndex G`. -/
theorem exists_routing_edgeForwardingIndex_eq (_h : Nonempty (Routing G)) :
    ∃ R : Routing G, R.edgeForwardingIndex = edgeForwardingIndex G :=
  Nat.sInf_mem (Set.range_nonempty _)

/-- When `G` admits no routings, `edgeForwardingIndex G = 0`. -/
theorem edgeForwardingIndex_eq_zero_of_isEmpty_routing (h : IsEmpty (Routing G)) :
    edgeForwardingIndex G = 0 := by
  rw [edgeForwardingIndex_def, Set.range_eq_empty_iff.mpr h, Nat.sInf_empty]

variable (G) in
/-- The *minimal edge-forwarding index* $\pi_m(G)$ of `G`, minimizing `R.edgeForwardingIndex` over
all minimal routings `R` on `G` (and `0` when no minimal routing exists). -/
noncomputable def minEdgeForwardingIndex : ℕ :=
  sInf (Routing.edgeForwardingIndex '' {R : Routing G | R.IsMinimal})

/-- Definitional unfolding of `PaperLib.SimpleGraph.minEdgeForwardingIndex`. -/
theorem minEdgeForwardingIndex_def (G : SimpleGraph V) :
    minEdgeForwardingIndex G =
      sInf (Routing.edgeForwardingIndex '' {R : Routing G | R.IsMinimal}) := by rfl

/-- For every minimal routing `R` on `G`,
`minEdgeForwardingIndex G ≤ R.edgeForwardingIndex`. -/
theorem minEdgeForwardingIndex_le {R : Routing G} (hR : R.IsMinimal) :
    minEdgeForwardingIndex G ≤ R.edgeForwardingIndex :=
  Nat.sInf_le ⟨R, hR, rfl⟩

/-- When `G` admits a minimal routing, some minimal routing attains `minEdgeForwardingIndex G`. -/
theorem exists_isMinimal_routing_edgeForwardingIndex_eq
    (h : {R : Routing G | R.IsMinimal}.Nonempty) :
    ∃ R : Routing G, R.IsMinimal ∧ R.edgeForwardingIndex = minEdgeForwardingIndex G :=
  Nat.sInf_mem (h.image Routing.edgeForwardingIndex)

/-- When `G` admits no minimal routing, `minEdgeForwardingIndex G = 0`. -/
theorem minEdgeForwardingIndex_eq_zero_of_not_exists_isMinimal
    (h : ¬ ∃ R : Routing G, R.IsMinimal) : minEdgeForwardingIndex G = 0 := by
  have hempty : {R : Routing G | R.IsMinimal} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun R hR ↦ h ⟨R, hR⟩
  rw [minEdgeForwardingIndex_def, hempty, Set.image_empty, Nat.sInf_empty]

end LoadsAndForwardingIndices

section SubsingletonAndBot

variable {V : Type*}

/-- The unique empty routing on any simple graph over a subsingleton vertex type. -/
@[expose]
def Routing.ofSubsingleton [Subsingleton V] (G : SimpleGraph V) : Routing G where
  path _ _ h := False.elim (h (Subsingleton.elim _ _))

/-- `Routing.ofSubsingleton` is minimal. -/
theorem Routing.isMinimal_ofSubsingleton [Subsingleton V] (G : SimpleGraph V) :
    (Routing.ofSubsingleton G).IsMinimal :=
  fun _ _ h ↦ False.elim (h (Subsingleton.elim _ _))

/-- `Routing.ofSubsingleton` is symmetric. -/
theorem Routing.isSymmetric_ofSubsingleton [Subsingleton V] (G : SimpleGraph V) :
    (Routing.ofSubsingleton G).IsSymmetric :=
  fun _ _ h ↦ False.elim (h (Subsingleton.elim _ _))

/-- On a subsingleton vertex type, every routing has vertex load `0`. -/
@[simp, grind =]
theorem Routing.vertexLoad_of_subsingleton [Fintype V] [Subsingleton V] {G : SimpleGraph V}
    (R : Routing G) (x : V) : R.vertexLoad x = 0 := by
  rw [Routing.vertexLoad_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun p _ ↦ p.2 (Subsingleton.elim p.1.1 p.1.2)

/-- On a subsingleton vertex type, every routing has vertex-forwarding index `0`. -/
@[simp, grind =]
theorem Routing.vertexForwardingIndex_of_subsingleton [Fintype V] [Subsingleton V]
    {G : SimpleGraph V} (R : Routing G) : R.vertexForwardingIndex = 0 := by
  simp [Routing.vertexForwardingIndex_def]

/-- On a subsingleton vertex type, every routing has edge load `0`. -/
@[simp, grind =]
theorem Routing.edgeLoad_of_subsingleton [Fintype V] [Subsingleton V] {G : SimpleGraph V}
    (R : Routing G) (e : Sym2 V) : R.edgeLoad e = 0 := by
  rw [Routing.edgeLoad_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun p _ ↦ p.2 (Subsingleton.elim p.1.1 p.1.2)

/-- On a subsingleton vertex type, every routing has edge-forwarding index `0`. -/
@[simp, grind =]
theorem Routing.edgeForwardingIndex_of_subsingleton [Fintype V] [Subsingleton V]
    {G : SimpleGraph V} (R : Routing G) : R.edgeForwardingIndex = 0 := by
  simp [Routing.edgeForwardingIndex_def]

/-- Every simple graph on a subsingleton vertex type has `vertexForwardingIndex = 0`. -/
@[simp, grind =]
theorem vertexForwardingIndex_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    vertexForwardingIndex G = 0 :=
  Nat.eq_zero_of_le_zero ((vertexForwardingIndex_le (.ofSubsingleton G)).trans_eq
    (Routing.vertexForwardingIndex_of_subsingleton _))

/-- Every simple graph on a subsingleton vertex type has `minVertexForwardingIndex = 0`. -/
@[simp, grind =]
theorem minVertexForwardingIndex_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    minVertexForwardingIndex G = 0 :=
  Nat.eq_zero_of_le_zero
    ((minVertexForwardingIndex_le (Routing.isMinimal_ofSubsingleton G)).trans_eq
      (Routing.vertexForwardingIndex_of_subsingleton _))

/-- Every simple graph on a subsingleton vertex type has `edgeForwardingIndex = 0`. -/
@[simp, grind =]
theorem edgeForwardingIndex_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    edgeForwardingIndex G = 0 :=
  Nat.eq_zero_of_le_zero ((edgeForwardingIndex_le (.ofSubsingleton G)).trans_eq
    (Routing.edgeForwardingIndex_of_subsingleton _))

/-- Every simple graph on a subsingleton vertex type has `minEdgeForwardingIndex = 0`. -/
@[simp, grind =]
theorem minEdgeForwardingIndex_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    minEdgeForwardingIndex G = 0 :=
  Nat.eq_zero_of_le_zero
    ((minEdgeForwardingIndex_le (Routing.isMinimal_ofSubsingleton G)).trans_eq
      (Routing.edgeForwardingIndex_of_subsingleton _))

private lemma isEmpty_routing_bot [Nontrivial V] : IsEmpty (Routing (⊥ : SimpleGraph V)) :=
  ⟨fun R ↦ by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    cases (R.path huv).1 with
    | nil => exact huv rfl
    | cons hadj _ => exact hadj⟩

/-- The edgeless graph `⊥` has `vertexForwardingIndex = 0`. -/
@[simp, grind =]
theorem vertexForwardingIndex_bot [Fintype V] :
    vertexForwardingIndex (⊥ : SimpleGraph V) = 0 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact vertexForwardingIndex_of_subsingleton ⊥
  · exact vertexForwardingIndex_eq_zero_of_isEmpty_routing isEmpty_routing_bot

/-- The edgeless graph `⊥` has `minVertexForwardingIndex = 0`. -/
@[simp, grind =]
theorem minVertexForwardingIndex_bot [Fintype V] :
    minVertexForwardingIndex (⊥ : SimpleGraph V) = 0 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact minVertexForwardingIndex_of_subsingleton ⊥
  · exact minVertexForwardingIndex_eq_zero_of_not_exists_isMinimal fun ⟨R, _⟩ ↦
      isEmpty_routing_bot.false R

/-- The edgeless graph `⊥` has `edgeForwardingIndex = 0`. -/
@[simp, grind =]
theorem edgeForwardingIndex_bot [Fintype V] :
    edgeForwardingIndex (⊥ : SimpleGraph V) = 0 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact edgeForwardingIndex_of_subsingleton ⊥
  · exact edgeForwardingIndex_eq_zero_of_isEmpty_routing isEmpty_routing_bot

/-- The edgeless graph `⊥` has `minEdgeForwardingIndex = 0`. -/
@[simp, grind =]
theorem minEdgeForwardingIndex_bot [Fintype V] :
    minEdgeForwardingIndex (⊥ : SimpleGraph V) = 0 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact minEdgeForwardingIndex_of_subsingleton ⊥
  · exact minEdgeForwardingIndex_eq_zero_of_not_exists_isMinimal fun ⟨R, _⟩ ↦
      isEmpty_routing_bot.false R

end SubsingletonAndBot

/-! ### 2. Shortest Walks, Existence of Minimal Routings, Isomorphism Invariance, Monotonicity -/

section BasicProperties

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Chosen shortest elementary path `G.Path u v` between reachable vertices `u` and `v`. -/
noncomputable def Reachable.shortestPath {u v : V} (hr : G.Reachable u v) : G.Path u v :=
  ⟨hr.exists_walk_length_eq_dist.choose,
    hr.exists_walk_length_eq_dist.choose.isPath_of_length_eq_dist
      hr.exists_walk_length_eq_dist.choose_spec⟩

/-- The chosen shortest path between reachable vertices has length `G.dist u v`. -/
@[simp, grind =]
theorem Reachable.length_shortestPath {u v : V} (hr : G.Reachable u v) :
    (Reachable.shortestPath hr : G.Walk u v).length = G.dist u v :=
  hr.exists_walk_length_eq_dist.choose_spec

/-- Chosen shortest elementary path `G.Path u v` between any two vertices of a connected graph. -/
noncomputable def Connected.shortestPath (hG : G.Connected) (u v : V) : G.Path u v :=
  Reachable.shortestPath (hG u v)

/-- The chosen shortest path in a connected graph has length `G.dist u v`. -/
@[simp, grind =]
theorem Connected.length_shortestPath (hG : G.Connected) (u v : V) :
    (Connected.shortestPath hG u v : G.Walk u v).length = G.dist u v :=
  Reachable.length_shortestPath (hG u v)

private lemma Connected.exists_isMinimal_isSymmetric_routing (hG : G.Connected) :
    ∃ R : Routing G, R.IsMinimal ∧ R.IsSymmetric := by
  classical
  refine ⟨⟨fun u v _ ↦ if WellOrderingRel u v then Connected.shortestPath hG u v
      else (Connected.shortestPath hG v u).reverse⟩, fun u v h ↦ ?_, fun u v h ↦ ?_⟩
  · dsimp only
    split_ifs with huv
    · exact Connected.length_shortestPath hG u v
    · simp [Path.reverse, G.dist_comm]
  · dsimp only
    by_cases huv : WellOrderingRel u v
    · have hvu : ¬ WellOrderingRel v u := asymm huv
      simp [huv, hvu, Path.reverse]
    · have hvu : WellOrderingRel v u :=
        (trichotomous_of WellOrderingRel u v).resolve_left huv |>.resolve_left h
      simp [huv, hvu, Path.reverse]

/-- `G` admits a minimal symmetric routing iff either `G` is connected or `V` is empty. -/
theorem exists_isMinimal_isSymmetric_routing_iff :
    (∃ R : Routing G, R.IsMinimal ∧ R.IsSymmetric) ↔ G.Connected ∨ IsEmpty V := by
  refine ⟨fun ⟨R, _, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hV : IsEmpty V
    · exact Or.inr hV
    · have : Nonempty V := not_isEmpty_iff.mp hV
      exact Or.inl ⟨R.reachable⟩
  · rcases h with hG | hV
    · exact Connected.exists_isMinimal_isSymmetric_routing hG
    · have : Subsingleton V := inferInstance
      exact ⟨.ofSubsingleton G, Routing.isMinimal_ofSubsingleton G,
        Routing.isSymmetric_ofSubsingleton G⟩

/-- `G` admits a minimal routing iff either `G` is connected or `V` is empty. -/
theorem nonempty_isMinimal_routing_iff :
    (∃ R : Routing G, R.IsMinimal) ↔ G.Connected ∨ IsEmpty V :=
  ⟨fun ⟨R, _⟩ ↦ by
    by_cases hV : IsEmpty V
    · exact Or.inr hV
    · have : Nonempty V := not_isEmpty_iff.mp hV; exact Or.inl ⟨R.reachable⟩,
    fun h ↦ let ⟨R, hmin, _⟩ := exists_isMinimal_isSymmetric_routing_iff.mpr h; ⟨R, hmin⟩⟩

/-- `G` admits a routing iff either `G` is connected or `V` is empty. -/
theorem nonempty_routing_iff : Nonempty (Routing G) ↔ G.Connected ∨ IsEmpty V :=
  ⟨fun ⟨R⟩ ↦ by
    by_cases hV : IsEmpty V
    · exact Or.inr hV
    · have : Nonempty V := not_isEmpty_iff.mp hV; exact Or.inl ⟨R.reachable⟩,
    fun h ↦ let ⟨R, _⟩ := nonempty_isMinimal_routing_iff.mpr h; ⟨R⟩⟩

/-- For every finite simple graph `G`,
`vertexForwardingIndex G ≤ minVertexForwardingIndex G`. -/
theorem vertexForwardingIndex_le_minVertexForwardingIndex [Fintype V] (G : SimpleGraph V) :
    vertexForwardingIndex G ≤ minVertexForwardingIndex G := by
  by_cases hmin : ∃ R : Routing G, R.IsMinimal
  · obtain ⟨R, -, hR_eq⟩ := exists_isMinimal_routing_vertexForwardingIndex_eq
      ⟨hmin.choose, hmin.choose_spec⟩
    exact (vertexForwardingIndex_le R).trans_eq hR_eq
  · have hempty : IsEmpty (Routing G) :=
      not_nonempty_iff.mp
        (nonempty_routing_iff.not.mpr (nonempty_isMinimal_routing_iff.not.mp hmin))
    rw [vertexForwardingIndex_eq_zero_of_isEmpty_routing hempty,
      minVertexForwardingIndex_eq_zero_of_not_exists_isMinimal hmin]

/-- For every finite simple graph `G`,
`edgeForwardingIndex G ≤ minEdgeForwardingIndex G`. -/
theorem edgeForwardingIndex_le_minEdgeForwardingIndex [Fintype V] (G : SimpleGraph V) :
    edgeForwardingIndex G ≤ minEdgeForwardingIndex G := by
  by_cases hmin : ∃ R : Routing G, R.IsMinimal
  · obtain ⟨R, -, hR_eq⟩ := exists_isMinimal_routing_edgeForwardingIndex_eq
      ⟨hmin.choose, hmin.choose_spec⟩
    exact (edgeForwardingIndex_le R).trans_eq hR_eq
  · have hempty : IsEmpty (Routing G) :=
      not_nonempty_iff.mp
        (nonempty_routing_iff.not.mpr (nonempty_isMinimal_routing_iff.not.mp hmin))
    rw [edgeForwardingIndex_eq_zero_of_isEmpty_routing hempty,
      minEdgeForwardingIndex_eq_zero_of_not_exists_isMinimal hmin]

private lemma Walk.map_symm_map_copy (φ : G ≃g H) {u v : V} (p : G.Walk u v) :
    ((p.map φ.toHom).map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v) = p := by
  apply Walk.ext_support
  rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
  simp [Function.comp_def]

/-- Pushforward equivalence `Routing G ≃ Routing H` induced by a graph isomorphism
`φ : G ≃g H`. -/
@[expose]
def Iso.routingEquiv (φ : G ≃g H) : Routing G ≃ Routing H where
  toFun R :=
    { path := fun u' v' h' ↦
        ⟨((R.path (φ.symm.injective.ne h')).1.map φ.toHom).copy
            (φ.apply_symm_apply u') (φ.apply_symm_apply v'),
          (Walk.isPath_copy _ _ _).mpr ((R.path (φ.symm.injective.ne h')).2.map φ.injective)⟩ }
  invFun R' :=
    { path := fun u v h ↦
        ⟨((R'.path (φ.injective.ne h)).1.map φ.symm.toHom).copy
            (φ.symm_apply_apply u) (φ.symm_apply_apply v),
          (Walk.isPath_copy _ _ _).mpr ((R'.path (φ.injective.ne h)).2.map φ.symm.injective)⟩ }
  left_inv R := Routing.ext_walk fun u v h ↦ by
    have hcongr := R.path_congr (φ.symm_apply_apply u) (φ.symm_apply_apply v)
      (φ.symm.injective.ne (φ.injective.ne h)) h
    simp only [hcongr, Walk.map_copy, Walk.copy_copy]
    exact Walk.map_symm_map_copy φ (R.path h).1
  right_inv R' := Routing.ext_walk fun u' v' h' ↦ by
    have hcongr := R'.path_congr (φ.apply_symm_apply u') (φ.apply_symm_apply v')
      (φ.injective.ne (φ.symm.injective.ne h')) h'
    simp only [hcongr, Walk.map_copy, Walk.copy_copy]
    exact Walk.map_symm_map_copy φ.symm (R'.path h').1

/-- Underlying walk of `Iso.routingEquiv φ R` at distinct target vertices `u' ≠ v'`. -/
@[simp]
theorem Iso.routingEquiv_apply_path_val (φ : G ≃g H) (R : Routing G) {u' v' : W} (h' : u' ≠ v') :
    ((Iso.routingEquiv φ R).path h').1 =
      ((R.path (φ.symm.injective.ne h')).1.map φ.toHom).copy
        (φ.apply_symm_apply u') (φ.apply_symm_apply v') := rfl

/-- The inverse of `Iso.routingEquiv φ` is `Iso.routingEquiv φ.symm`. -/
@[simp]
theorem Iso.routingEquiv_symm (φ : G ≃g H) :
    (Iso.routingEquiv φ).symm = Iso.routingEquiv φ.symm := rfl

/-- Pointwise form of `PaperLib.SimpleGraph.Iso.routingEquiv_symm`. -/
@[simp]
theorem Iso.routingEquiv_symm_apply (φ : G ≃g H) (R' : Routing H) :
    (Iso.routingEquiv φ).symm R' = Iso.routingEquiv φ.symm R' := rfl

/-- `Iso.routingEquiv` of the identity graph isomorphism is the identity equivalence. -/
@[simp]
theorem Iso.routingEquiv_refl :
    Iso.routingEquiv (Iso.refl : G ≃g G) = Equiv.refl (Routing G) := by
  ext R : 1
  exact Routing.ext_walk fun _ _ h ↦ Walk.map_id (R.path h).1

/-- Evaluating `Iso.routingEquiv φ R` at `(φ u, φ v)` maps `(R.path h).1` vertexwise by
`φ.toHom`. -/
@[grind =]
theorem Iso.routingEquiv_path_map (φ : G ≃g H) (R : Routing G) {u v : V} (h : u ≠ v)
    (h' : φ u ≠ φ v) : ((Iso.routingEquiv φ R).path h').1 = (R.path h).1.map φ.toHom := by
  rw [Iso.routingEquiv_apply_path_val,
    R.path_congr (φ.symm_apply_apply u) (φ.symm_apply_apply v) (φ.symm.injective.ne h') h]
  simp [Walk.map_copy, Walk.copy_copy]

/-- `Iso.routingEquiv` preserves `Routing.IsMinimal`. -/
@[grind =]
theorem Iso.isMinimal_routingEquiv_iff (φ : G ≃g H) (R : Routing G) :
    (Iso.routingEquiv φ R).IsMinimal ↔ R.IsMinimal := by
  refine ⟨fun hmin u v h ↦ ?_, fun hmin u' v' h' ↦ ?_⟩
  · have hlen := hmin (φ.injective.ne h)
    rwa [Iso.routingEquiv_path_map φ R h (φ.injective.ne h), Walk.length_map, φ.dist_eq] at hlen
  · rw [Iso.routingEquiv_apply_path_val, Walk.length_copy, Walk.length_map,
      hmin (φ.symm.injective.ne h')]
    simp

/-- `Iso.routingEquiv` preserves `Routing.IsSymmetric`. -/
@[grind =]
theorem Iso.isSymmetric_routingEquiv_iff (φ : G ≃g H) (R : Routing G) :
    (Iso.routingEquiv φ R).IsSymmetric ↔ R.IsSymmetric := by
  refine ⟨fun hsymm u v h ↦ ?_, fun hsymm u' v' h' ↦ ?_⟩
  · have heq := hsymm (φ.injective.ne h)
    rw [Iso.routingEquiv_path_map φ R h.symm (φ.injective.ne h).symm,
      Iso.routingEquiv_path_map φ R h (φ.injective.ne h), Walk.reverse_map] at heq
    exact Walk.map_injective_of_injective φ.injective v u heq
  · rw [Iso.routingEquiv_apply_path_val, Iso.routingEquiv_apply_path_val, Walk.reverse_copy,
      Walk.reverse_map, hsymm (φ.symm.injective.ne h')]

/-- `Iso.routingEquiv` preserves vertex loads along `φ`. -/
@[simp, grind =]
theorem Iso.vertexLoad_routingEquiv [Fintype V] [Fintype W] (φ : G ≃g H) (R : Routing G)
    (x : V) :
    (Iso.routingEquiv φ R).vertexLoad (φ x) = R.vertexLoad x := by
  rw [Routing.vertexLoad_def, Routing.vertexLoad_def]
  refine Finset.card_bij
    (fun q _ ↦ ⟨(φ.symm q.1.1, φ.symm q.1.2), φ.symm.injective.ne q.2⟩)
    (fun q hq ↦ ?_)
    (fun q₁ _ q₂ _ h ↦ Subtype.ext (Prod.ext
      (φ.symm.injective (congrArg (Prod.fst ∘ Subtype.val) h))
      (φ.symm.injective (congrArg (Prod.snd ∘ Subtype.val) h))))
    (fun p hp ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at hq ⊢
    rcases hq with ⟨hq_sup, hx1, hx2⟩
    rw [Iso.routingEquiv_apply_path_val, Walk.support_copy, Walk.support_map,
      List.mem_map] at hq_sup
    obtain ⟨y, hy, hyx⟩ := hq_sup
    obtain rfl : y = x := φ.injective hyx
    refine ⟨hy, fun h1 ↦ hx1 ?_, fun h2 ↦ hx2 ?_⟩
    · simpa [φ.apply_symm_apply] using congrArg φ h1
    · simpa [φ.apply_symm_apply] using congrArg φ h2
  · rw [Set.Finite.mem_toFinset] at hp
    refine ⟨⟨(φ p.1.1, φ p.1.2), φ.injective.ne p.2⟩, ?_,
      Subtype.ext (Prod.ext (φ.symm_apply_apply _) (φ.symm_apply_apply _))⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, φ.injective.ne hp.2.1, φ.injective.ne hp.2.2⟩
    change φ x ∈ (((Iso.routingEquiv φ R).path (φ.injective.ne p.2)).1).support
    rw [Iso.routingEquiv_path_map φ R p.2 (φ.injective.ne p.2), Walk.support_map]
    exact List.mem_map_of_mem hp.1

/-- `Iso.routingEquiv` preserves edge loads along `Sym2.map φ`. -/
@[simp, grind =]
theorem Iso.edgeLoad_routingEquiv [Fintype V] [Fintype W] (φ : G ≃g H) (R : Routing G)
    (e : Sym2 V) : (Iso.routingEquiv φ R).edgeLoad (Sym2.map φ e) = R.edgeLoad e := by
  rw [Routing.edgeLoad_def, Routing.edgeLoad_def]
  refine Finset.card_bij
    (fun q _ ↦ ⟨(φ.symm q.1.1, φ.symm q.1.2), φ.symm.injective.ne q.2⟩)
    (fun q hq ↦ ?_)
    (fun q₁ _ q₂ _ h ↦ Subtype.ext (Prod.ext
      (φ.symm.injective (congrArg (Prod.fst ∘ Subtype.val) h))
      (φ.symm.injective (congrArg (Prod.snd ∘ Subtype.val) h))))
    (fun p hp ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at hq ⊢
    change Sym2.map φ e ∈ (((Iso.routingEquiv φ R).path q.2).1).edges at hq
    rw [Iso.routingEquiv_apply_path_val, Walk.edges_copy, Walk.edges_map, List.mem_map] at hq
    obtain ⟨e', he', he_eq⟩ := hq
    obtain rfl : e' = e := Sym2.map.injective φ.injective he_eq
    exact he'
  · rw [Set.Finite.mem_toFinset] at hp
    refine ⟨⟨(φ p.1.1, φ p.1.2), φ.injective.ne p.2⟩, ?_,
      Subtype.ext (Prod.ext (φ.symm_apply_apply _) (φ.symm_apply_apply _))⟩
    rw [Set.Finite.mem_toFinset]
    change Sym2.map φ e ∈ (((Iso.routingEquiv φ R).path (φ.injective.ne p.2)).1).edges
    rw [Iso.routingEquiv_path_map φ R p.2 (φ.injective.ne p.2), Walk.edges_map]
    exact List.mem_map_of_mem hp

/-- `Iso.routingEquiv` preserves `Routing.vertexForwardingIndex`. -/
@[simp, grind =]
theorem Iso.routingVertexForwardingIndex_eq [Fintype V] [Fintype W] (φ : G ≃g H)
    (R : Routing G) :
    (Iso.routingEquiv φ R).vertexForwardingIndex = R.vertexForwardingIndex := by
  refine le_antisymm (Routing.vertexForwardingIndex_le_iff _ |>.mpr fun y ↦ ?_)
    (Routing.vertexForwardingIndex_le_iff _ |>.mpr fun x ↦ ?_)
  · rw [← φ.apply_symm_apply y, Iso.vertexLoad_routingEquiv φ R (φ.symm y)]
    exact R.vertexLoad_le_vertexForwardingIndex _
  · rw [← Iso.vertexLoad_routingEquiv φ R x]
    exact (Iso.routingEquiv φ R).vertexLoad_le_vertexForwardingIndex _

/-- `Iso.routingEquiv` preserves `Routing.edgeForwardingIndex`. -/
@[simp, grind =]
theorem Iso.routingEdgeForwardingIndex_eq [Fintype V] [Fintype W] (φ : G ≃g H) (R : Routing G) :
    (Iso.routingEquiv φ R).edgeForwardingIndex = R.edgeForwardingIndex := by
  refine le_antisymm (Routing.edgeForwardingIndex_le_iff _ |>.mpr fun e' he' ↦ ?_)
    (Routing.edgeForwardingIndex_le_iff _ |>.mpr fun e he ↦ ?_)
  · have he_eq : e' = Sym2.map φ (Sym2.map φ.symm e') := by simp [Sym2.map_map]
    have he_mem : Sym2.map φ.symm e' ∈ G.edgeSet := by
      obtain ⟨u', v'⟩ := e'; exact φ.symm.map_adj_iff.mpr he'
    rw [he_eq, Iso.edgeLoad_routingEquiv φ R]
    exact R.edgeLoad_le_edgeForwardingIndex he_mem
  · have he_mem : Sym2.map φ e ∈ H.edgeSet := by
      obtain ⟨u, v⟩ := e; exact φ.map_adj_iff.mpr he
    rw [← Iso.edgeLoad_routingEquiv φ R e]
    exact (Iso.routingEquiv φ R).edgeLoad_le_edgeForwardingIndex he_mem

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.vertexForwardingIndex`. -/
theorem Iso.vertexForwardingIndex_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    vertexForwardingIndex G = vertexForwardingIndex H := by
  rw [vertexForwardingIndex_def, vertexForwardingIndex_def]; congr 1; ext k
  exact ⟨fun ⟨R, hR⟩ ↦
      ⟨Iso.routingEquiv φ R, by rw [Iso.routingVertexForwardingIndex_eq, hR]⟩,
    fun ⟨R', hR'⟩ ↦
      ⟨Iso.routingEquiv φ.symm R', by rw [Iso.routingVertexForwardingIndex_eq, hR']⟩⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.minVertexForwardingIndex`. -/
theorem Iso.minVertexForwardingIndex_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    minVertexForwardingIndex G = minVertexForwardingIndex H := by
  rw [minVertexForwardingIndex_def, minVertexForwardingIndex_def]; congr 1; ext k
  exact ⟨fun ⟨R, hmin, hR⟩ ↦
      ⟨Iso.routingEquiv φ R, (Iso.isMinimal_routingEquiv_iff φ R).mpr hmin,
        by rw [Iso.routingVertexForwardingIndex_eq, hR]⟩,
    fun ⟨R', hmin', hR'⟩ ↦
      ⟨Iso.routingEquiv φ.symm R', (Iso.isMinimal_routingEquiv_iff φ.symm R').mpr hmin',
        by rw [Iso.routingVertexForwardingIndex_eq, hR']⟩⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.edgeForwardingIndex`. -/
theorem Iso.edgeForwardingIndex_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    edgeForwardingIndex G = edgeForwardingIndex H := by
  rw [edgeForwardingIndex_def, edgeForwardingIndex_def]; congr 1; ext k
  exact ⟨fun ⟨R, hR⟩ ↦
      ⟨Iso.routingEquiv φ R, by rw [Iso.routingEdgeForwardingIndex_eq, hR]⟩,
    fun ⟨R', hR'⟩ ↦
      ⟨Iso.routingEquiv φ.symm R', by rw [Iso.routingEdgeForwardingIndex_eq, hR']⟩⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.minEdgeForwardingIndex`. -/
theorem Iso.minEdgeForwardingIndex_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    minEdgeForwardingIndex G = minEdgeForwardingIndex H := by
  rw [minEdgeForwardingIndex_def, minEdgeForwardingIndex_def]; congr 1; ext k
  exact ⟨fun ⟨R, hmin, hR⟩ ↦
      ⟨Iso.routingEquiv φ R, (Iso.isMinimal_routingEquiv_iff φ R).mpr hmin,
        by rw [Iso.routingEdgeForwardingIndex_eq, hR]⟩,
    fun ⟨R', hmin', hR'⟩ ↦
      ⟨Iso.routingEquiv φ.symm R', (Iso.isMinimal_routingEquiv_iff φ.symm R').mpr hmin',
        by rw [Iso.routingEdgeForwardingIndex_eq, hR']⟩⟩

end BasicProperties

/-! ### 3. Load Double-Counting Identities and Transmission Lower Bounds -/

section DoubleCountingAndLowerBounds

private lemma card_filter_edges_of_isPath {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    #((Set.toFinite G.edgeSet).toFinset.filter fun e ↦ e ∈ p.edges) = p.length := by
  have hfilter : ((Set.toFinite G.edgeSet).toFinset.filter fun e ↦ e ∈ p.edges) =
      p.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, List.mem_toFinset, and_iff_right_iff_imp]
    exact fun he ↦ Walk.edges_subset_edgeSet p he
  rw [hfilter, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma card_internal_support_of_isPath [DecidableEq V] {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (huv : u ≠ v) :
    #(Finset.univ.filter fun x : V ↦ x ∈ p.support ∧ x ≠ u ∧ x ≠ v) = p.length - 1 := by
  have hfilter : (Finset.univ.filter fun x : V ↦ x ∈ p.support ∧ x ≠ u ∧ x ≠ v) =
      (p.support.toFinset.erase u).erase v := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, List.mem_toFinset]
    tauto
  have hu : u ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hv : v ∈ p.support.toFinset.erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, List.mem_toFinset.mpr p.end_mem_support⟩
  rw [hfilter, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu,
    List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  omega

private lemma sum_offDiag_subtype_eq_nested [DecidableEq V] (g : ∀ u v : V, u ≠ v → ℕ) :
    (∑ p : {p : V × V // p.1 ≠ p.2}, g p.1.1 p.1.2 p.2) =
      ∑ u : V, ∑ v : {v : V // u ≠ v}, g u v.1 v.2 := by
  let eqv : {p : V × V // p.1 ≠ p.2} ≃ Σ u : V, {v : V // u ≠ v} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc (∑ p : {p : V × V // p.1 ≠ p.2}, g p.1.1 p.1.2 p.2)
      = ∑ s : Σ u : V, {v : V // u ≠ v}, g s.1 s.2.1 s.2.2 :=
        Fintype.sum_equiv eqv _ (fun s ↦ g s.1 s.2.1 s.2.2) (fun _ ↦ rfl)
    _ = ∑ u : V, ∑ v : {v : V // u ≠ v}, g u v.1 v.2 :=
        Fintype.sum_sigma (fun s : Σ u : V, {v : V // u ≠ v} ↦ g s.1 s.2.1 s.2.2)

private lemma sum_offDiag_subtype_dist [DecidableEq V] :
    (∑ p : {p : V × V // p.1 ≠ p.2}, G.dist p.1.1 p.1.2) = ∑ u : V, G.transmission u := by
  rw [sum_offDiag_subtype_eq_nested (fun u v _ ↦ G.dist u v)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [transmission_def, ← Finset.add_sum_erase Finset.univ (G.dist u) (Finset.mem_univ u),
    dist_self, zero_add]
  refine Finset.sum_bij (fun v _ ↦ v.1)
    (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2.symm, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1.symm⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma card_offDiag_subtype [DecidableEq V] :
    Fintype.card {p : V × V // p.1 ≠ p.2} = Fintype.card V * (Fintype.card V - 1) := by
  have h1 : Fintype.card {p : V × V // p.1 ≠ p.2} =
      ∑ _p : {p : V × V // p.1 ≠ p.2}, 1 := by simp
  rw [h1, sum_offDiag_subtype_eq_nested (fun _ _ _ ↦ 1)]
  have hinner : ∀ u : V, (∑ _v : {v : V // u ≠ v}, 1) = Fintype.card V - 1 := fun u ↦ by
    have heq : (Finset.univ.filter fun v : V ↦ u ≠ v) = Finset.univ.erase u := by
      ext v; simp [ne_comm]
    simp [Fintype.card_subtype, heq]
  simp [hinner]

/-- **Vertex-load double-counting identity**: summing `R.vertexLoad x` over `x : V` equals the sum
of `(R.path p.2).1.length - 1` over all ordered pairs `p` of distinct vertices. -/
theorem Routing.sum_vertexLoad (R : Routing G) :
    ∑ x : V, R.vertexLoad x =
      ∑ p ∈ (Set.toFinite (Set.univ : Set {p : V × V // p.1 ≠ p.2})).toFinset,
        ((R.path p.2).1.length - 1) := by
  classical
  have huniv : (Set.toFinite (Set.univ : Set {p : V × V // p.1 ≠ p.2})).toFinset = Finset.univ := by
    ext p; simp
  have hload : ∀ x : V, R.vertexLoad x =
      ∑ p : {p : V × V // p.1 ≠ p.2},
        if x ∈ (R.path p.2).1.support ∧ x ≠ p.1.1 ∧ x ≠ p.1.2 then 1 else 0 := fun x ↦ by
    rw [Routing.vertexLoad_def, ← Finset.card_filter]; congr 1; ext p; simp
  simp_rw [huniv, hload]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.card_filter]
  exact card_internal_support_of_isPath (R.path p.2).2 p.2

/-- Nested-sum form of `PaperLib.SimpleGraph.Routing.sum_vertexLoad` over `u : V` and `v ≠ u`. -/
theorem Routing.sum_vertexLoad_eq_sum_subtype [DecidableEq V] (R : Routing G) :
    ∑ x : V, R.vertexLoad x =
      ∑ u : V, ∑ v : {v : V // u ≠ v}, ((R.path v.2).1.length - 1) := by
  rw [R.sum_vertexLoad, ← sum_offDiag_subtype_eq_nested (fun u v h ↦ (R.path h).1.length - 1)]
  congr 1; ext p; simp

/-- **Edge-load double-counting identity**: summing `R.edgeLoad e` over `e ∈ G.edgeSet` equals the
sum of `(R.path p.2).1.length` over all ordered pairs `p` of distinct vertices. -/
theorem Routing.sum_edgeLoad (R : Routing G) :
    ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, R.edgeLoad e =
      ∑ p ∈ (Set.toFinite (Set.univ : Set {p : V × V // p.1 ≠ p.2})).toFinset,
        (R.path p.2).1.length := by
  classical
  have huniv : (Set.toFinite (Set.univ : Set {p : V × V // p.1 ≠ p.2})).toFinset = Finset.univ := by
    ext p; simp
  have hload : ∀ e : Sym2 V, R.edgeLoad e =
      ∑ p : {p : V × V // p.1 ≠ p.2}, if e ∈ (R.path p.2).1.edges then 1 else 0 := fun e ↦ by
    rw [Routing.edgeLoad_def, ← Finset.card_filter]; congr 1; ext p; simp
  simp_rw [huniv, hload]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.card_filter]
  exact card_filter_edges_of_isPath (R.path p.2).2

/-- `SimpleGraph.edgeFinset` form of `PaperLib.SimpleGraph.Routing.sum_edgeLoad`. -/
theorem Routing.sum_edgeLoad_edgeFinset [Fintype G.edgeSet] (R : Routing G) :
    ∑ e ∈ G.edgeFinset, R.edgeLoad e =
      ∑ p ∈ (Set.toFinite (Set.univ : Set {p : V × V // p.1 ≠ p.2})).toFinset,
        (R.path p.2).1.length := by
  rw [← R.sum_edgeLoad]; congr 1; ext e; simp

/-- Nested-sum `SimpleGraph.edgeFinset` form of `PaperLib.SimpleGraph.Routing.sum_edgeLoad`. -/
theorem Routing.sum_edgeLoad_edgeFinset_eq_sum_subtype [DecidableEq V] [Fintype G.edgeSet]
    (R : Routing G) :
    ∑ e ∈ G.edgeFinset, R.edgeLoad e =
      ∑ u : V, ∑ v : {v : V // u ≠ v}, (R.path v.2).1.length := by
  rw [R.sum_edgeLoad_edgeFinset, ← sum_offDiag_subtype_eq_nested (fun u v h ↦ (R.path h).1.length)]
  congr 1; ext p; simp

/-- In any connected finite simple graph, `|V| * (|V| - 1) ≤ ∑ u : V, G.transmission u` (guarding
the natural-number subtraction in `PaperLib.SimpleGraph.Routing.IsMinimal.sum_vertexLoad`). -/
theorem Connected.card_mul_pred_le_sum_transmission (hG : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) ≤ ∑ u : V, G.transmission u := by
  classical
  rw [← card_offDiag_subtype, ← sum_offDiag_subtype_dist (G := G), ← Finset.card_univ]
  have h1 : #(Finset.univ : Finset {p : V × V // p.1 ≠ p.2}) =
      ∑ _p : {p : V × V // p.1 ≠ p.2}, 1 := by simp
  rw [h1]
  exact Finset.sum_le_sum fun p _ ↦ (hG p.1.1 p.1.2).pos_dist_of_ne p.2

/-- Additive minimal-routing vertex-load identity:
`(∑ x : V, R.vertexLoad x) + |V| * (|V| - 1) = ∑ u : V, G.transmission u`. -/
theorem Routing.IsMinimal.sum_vertexLoad_add_card_mul_pred {R : Routing G} (hR : R.IsMinimal) :
    (∑ x : V, R.vertexLoad x) + Fintype.card V * (Fintype.card V - 1) =
      ∑ u : V, G.transmission u := by
  classical
  rw [R.sum_vertexLoad_eq_sum_subtype, ← sum_offDiag_subtype_eq_nested
      (fun u v h ↦ (R.path h).1.length - 1), ← card_offDiag_subtype, ← sum_offDiag_subtype_dist]
  have hcard : Fintype.card {p : V × V // p.1 ≠ p.2} = ∑ _p : {p : V × V // p.1 ≠ p.2}, 1 := by
    simp
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hlen := hR p.2
  have hpos := R.one_le_dist p.2
  omega

/-- For any minimal routing `R` on `G`,
`∑ x : V, R.vertexLoad x = (∑ u : V, G.transmission u) - |V| * (|V| - 1)`. -/
theorem Routing.IsMinimal.sum_vertexLoad {R : Routing G} (hR : R.IsMinimal) :
    ∑ x : V, R.vertexLoad x =
      (∑ u : V, G.transmission u) - Fintype.card V * (Fintype.card V - 1) := by
  have hadd := hR.sum_vertexLoad_add_card_mul_pred
  omega

/-- For any minimal routing `R` on `G`, summing `R.edgeLoad e` over `e ∈ G.edgeSet` equals
`∑ u : V, G.transmission u`. -/
theorem Routing.IsMinimal.sum_edgeLoad {R : Routing G} (hR : R.IsMinimal) :
    ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, R.edgeLoad e = ∑ u : V, G.transmission u := by
  classical
  have huniv : (Set.toFinite (Set.univ : Set {p : V × V // p.1 ≠ p.2})).toFinset = Finset.univ := by
    ext p; simp
  rw [R.sum_edgeLoad, huniv, ← sum_offDiag_subtype_dist]
  exact Finset.sum_congr rfl fun p _ ↦ hR p.2

/-- For any minimal routing `R` on `G`, summing `R.edgeLoad e` over `e ∈ G.edgeSet` equals
`2 * G.wienerIndex`. -/
theorem Routing.IsMinimal.sum_edgeLoad_eq_two_mul_wienerIndex {R : Routing G} (hR : R.IsMinimal) :
    ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, R.edgeLoad e = 2 * G.wienerIndex :=
  hR.sum_edgeLoad.trans G.two_mul_wienerIndex.symm

/-- `SimpleGraph.edgeFinset` form of `PaperLib.SimpleGraph.Routing.IsMinimal.sum_edgeLoad`. -/
theorem Routing.IsMinimal.sum_edgeLoad_edgeFinset [Fintype G.edgeSet] {R : Routing G}
    (hR : R.IsMinimal) :
    ∑ e ∈ G.edgeFinset, R.edgeLoad e = ∑ u : V, G.transmission u := by
  rw [R.sum_edgeLoad_edgeFinset, ← R.sum_edgeLoad, hR.sum_edgeLoad]

/-- `SimpleGraph.edgeFinset` form of
`PaperLib.SimpleGraph.Routing.IsMinimal.sum_edgeLoad_eq_two_mul_wienerIndex`. -/
theorem Routing.IsMinimal.sum_edgeLoad_edgeFinset_eq_two_mul_wienerIndex [Fintype G.edgeSet]
    {R : Routing G} (hR : R.IsMinimal) :
    ∑ e ∈ G.edgeFinset, R.edgeLoad e = 2 * G.wienerIndex :=
  hR.sum_edgeLoad_edgeFinset.trans G.two_mul_wienerIndex.symm

/-- **Chung--Coffman--Reiman--Simon vertex-forwarding lower bound**: in any connected finite simple
graph `G`, `(∑ u : V, G.transmission u) - |V| * (|V| - 1) ≤ |V| * vertexForwardingIndex G`. -/
theorem Connected.sum_transmission_sub_le_card_mul_vertexForwardingIndex (hG : G.Connected) :
    (∑ u : V, G.transmission u) - Fintype.card V * (Fintype.card V - 1) ≤
      Fintype.card V * vertexForwardingIndex G := by
  classical
  obtain ⟨R, hR⟩ := exists_routing_vertexForwardingIndex_eq
    (nonempty_routing_iff.mpr (Or.inl hG))
  obtain ⟨R₀, hR₀⟩ := nonempty_isMinimal_routing_iff.mpr (Or.inl hG)
  calc (∑ u : V, G.transmission u) - Fintype.card V * (Fintype.card V - 1)
      = ∑ x : V, R₀.vertexLoad x := hR₀.sum_vertexLoad.symm
    _ = ∑ u : V, ∑ v : {v : V // u ≠ v}, ((R₀.path v.2).1.length - 1) :=
        R₀.sum_vertexLoad_eq_sum_subtype
    _ ≤ ∑ u : V, ∑ v : {v : V // u ≠ v}, ((R.path v.2).1.length - 1) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun v _ ↦
          hR₀ v.2 ▸ Nat.sub_le_sub_right (R.dist_le_length_path v.2) 1
    _ = ∑ x : V, R.vertexLoad x := R.sum_vertexLoad_eq_sum_subtype.symm
    _ ≤ ∑ _x : V, R.vertexForwardingIndex :=
        Finset.sum_le_sum fun x _ ↦ R.vertexLoad_le_vertexForwardingIndex x
    _ = Fintype.card V * vertexForwardingIndex G := by simp [hR]

/-- **Chung--Coffman--Reiman--Simon / Heydemann--Meyer--Sotteau edge-forwarding lower bound**: in
any connected `r`-regular finite simple graph `G`,
`2 * ∑ u : V, G.transmission u ≤ |V| * r * edgeForwardingIndex G`. -/
theorem Connected.two_mul_sum_transmission_le_card_mul_edgeForwardingIndex [G.LocallyFinite]
    {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r) :
    2 * ∑ u : V, G.transmission u ≤ Fintype.card V * r * edgeForwardingIndex G := by
  classical
  obtain ⟨R, hR⟩ := exists_routing_edgeForwardingIndex_eq
    (nonempty_routing_iff.mpr (Or.inl hG))
  obtain ⟨R₀, hR₀⟩ := nonempty_isMinimal_routing_iff.mpr (Or.inl hG)
  have hsum_le : ∑ u : V, G.transmission u ≤ #G.edgeFinset * edgeForwardingIndex G := by
    calc ∑ u : V, G.transmission u
        = ∑ e ∈ G.edgeFinset, R₀.edgeLoad e := hR₀.sum_edgeLoad_edgeFinset.symm
      _ = ∑ u : V, ∑ v : {v : V // u ≠ v}, (R₀.path v.2).1.length :=
          R₀.sum_edgeLoad_edgeFinset_eq_sum_subtype
      _ ≤ ∑ u : V, ∑ v : {v : V // u ≠ v}, (R.path v.2).1.length :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun v _ ↦
            hR₀ v.2 ▸ R.dist_le_length_path v.2
      _ = ∑ e ∈ G.edgeFinset, R.edgeLoad e := R.sum_edgeLoad_edgeFinset_eq_sum_subtype.symm
      _ ≤ ∑ _e ∈ G.edgeFinset, R.edgeForwardingIndex :=
          Finset.sum_le_sum fun _ he ↦ R.edgeLoad_le_edgeForwardingIndex (mem_edgeFinset.mp he)
      _ = #G.edgeFinset * edgeForwardingIndex G := by simp [hR]
  have hhandshake : 2 * #G.edgeFinset = Fintype.card V * r := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have hcongr : (∑ v : V, @_root_.SimpleGraph.degree V G v (Subtype.fintype _)) =
        ∑ _v : V, r := Finset.sum_congr rfl fun v _ ↦ by
      rw [Subsingleton.elim (Subtype.fintype _) (‹G.LocallyFinite› v)]
      exact hreg v
    rw [hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc 2 * ∑ u : V, G.transmission u
      ≤ 2 * (#G.edgeFinset * edgeForwardingIndex G) := Nat.mul_le_mul_left 2 hsum_le
    _ = (2 * #G.edgeFinset) * edgeForwardingIndex G := (mul_assoc _ _ _).symm
    _ = Fintype.card V * r * edgeForwardingIndex G := by rw [hhandshake]

end DoubleCountingAndLowerBounds

/-! ### 4. Heydemann--Meyer--Sotteau Edge--Vertex Bound and Complete-Graph Evaluations -/

section HMSBoundAndCompleteGraphs

variable {V : Type*}

/-- Any `r`-regular locally finite simple graph containing an edge `G.Adj x y` satisfies `1 ≤ r`. -/
theorem IsRegularOfDegree.one_le_of_adj {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {x y : V} (hadj : G.Adj x y) : 1 ≤ r := by
  rw [← hreg x, ← card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨y, (G.mem_neighborFinset x y).mpr hadj⟩

/-- Any `r`-regular finite simple graph on a nonempty vertex type satisfies `r < Fintype.card V`. -/
theorem IsRegularOfDegree.lt_card [Fintype V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) : r < Fintype.card V := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← hreg x]
  convert G.degree_lt_card_verts x

/-- Any `r`-regular finite simple graph with `G.edgeSet.Nonempty` satisfies `r < Fintype.card V`. -/
theorem IsRegularOfDegree.lt_card_of_edgeSet_nonempty [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) (he : G.edgeSet.Nonempty) :
    r < Fintype.card V := by
  obtain ⟨e, -⟩ := he
  obtain ⟨x, _⟩ := e
  have : Nonempty V := ⟨x⟩
  exact IsRegularOfDegree.lt_card hreg

private lemma Walk.edges_eq_singleton_of_length_eq_one {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.length = 1) : w.edges = [s(u, v)] := by
  cases w with
  | nil => simp at hw
  | cons _ w' =>
    cases w' with
    | nil => rfl
    | cons _ _ => simp at hw

/-- **Heydemann--Meyer--Sotteau local edge--vertex load bound**: for any minimal routing `R` on an
`r`-regular finite simple graph `G` and any adjacent vertices `G.Adj x y`,
`R.edgeLoad s(x, y) ≤ 2 * (Fintype.card V - r) + R.vertexLoad x`. -/
theorem Routing.IsMinimal.edgeLoad_le_two_mul_sub_add_vertexLoad [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {R : Routing G} (hR : R.IsMinimal) {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {x y : V} (hadj : G.Adj x y) :
    R.edgeLoad s(x, y) ≤ 2 * (Fintype.card V - r) + R.vertexLoad x := by
  classical
  let T : Finset {p : V × V // p.1 ≠ p.2} :=
    Finset.univ.filter fun p ↦ s(x, y) ∈ (R.path p.2).1.edges
  let A₁ := T.filter fun p ↦ p.1.1 = x
  let A₂ := T.filter fun p ↦ p.1.2 = x
  let A₃ := T.filter fun p ↦ p.1.1 ≠ x ∧ p.1.2 ≠ x
  have hT_card : R.edgeLoad s(x, y) = #T := by
    rw [Routing.edgeLoad_def]; congr 1; ext p; simp [T]
  have hT_sub : T ⊆ A₁ ∪ (A₂ ∪ A₃) := fun p hp ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, A₁, A₂, A₃]
    by_cases h1 : p.1.1 = x
    · exact Or.inl ⟨hp, h1⟩
    · exact if h2 : p.1.2 = x then Or.inr (Or.inl ⟨hp, h2⟩) else Or.inr (Or.inr ⟨hp, h1, h2⟩)
  have hA₃_le : #A₃ ≤ R.vertexLoad x := by
    have hload : R.vertexLoad x =
        #(Finset.univ.filter fun p : {p : V × V // p.1 ≠ p.2} ↦
          x ∈ (R.path p.2).1.support ∧ x ≠ p.1.1 ∧ x ≠ p.1.2) := by
      rw [Routing.vertexLoad_def]; congr 1; ext p; simp
    rw [hload]
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₃, T] at hp ⊢
    exact ⟨Walk.fst_mem_support_of_mem_edges (R.path p.2).1 hp.1, hp.2.1.symm, hp.2.2.symm⟩
  let S : Finset V := insert x ((G.neighborFinset x).erase y)
  have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hadj
  have hx_not_mem : x ∉ (G.neighborFinset x).erase y := fun hx ↦
    G.notMem_neighborFinset_self x (Finset.mem_of_mem_erase hx)
  have hS_card : #S = r := by
    have hr1 : 1 ≤ r := IsRegularOfDegree.one_le_of_adj hreg hadj
    rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_erase_of_mem hy_mem,
      card_neighborFinset_eq_degree, hreg x]
    omega
  have hcompl_card : #(Finset.univ \ S) = Fintype.card V - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS_card]
  have hA₁_le : #A₁ ≤ Fintype.card V - r := by
    rw [← hcompl_card]
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A₁, T] at hp
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, S,
        Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
      rintro (rfl | ⟨hne_y, hadj_v⟩)
      · exact p.2 hp.2
      · have hxv : x ≠ p.1.2 := hp.2 ▸ p.2
        have hmem_edge : s(x, y) ∈ (R.path hxv).1.edges := by
          simpa [R.path_congr hp.2 rfl p.2 hxv] using hp.1
        have hlen1 : (R.path hxv).1.length = 1 :=
          (hR hxv).trans (dist_eq_one_iff_adj.mpr hadj_v)
        rw [Walk.edges_eq_singleton_of_length_eq_one hlen1, List.mem_singleton,
          Sym2.eq_iff] at hmem_edge
        rcases hmem_edge with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_y rfl
        · exact hxv rfl
    · simp only [Finset.mem_coe, Finset.mem_filter, A₁] at hp₁ hp₂
      exact Subtype.ext (Prod.ext (hp₁.2.trans hp₂.2.symm) h)
  have hA₂_le : #A₂ ≤ Fintype.card V - r := by
    rw [← hcompl_card]
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A₂, T] at hp
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, S,
        Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
      rintro (rfl | ⟨hne_y, hadj_u⟩)
      · exact p.2 hp.2.symm
      · have hux : p.1.1 ≠ x := hp.2 ▸ p.2
        have hmem_edge : s(x, y) ∈ (R.path hux).1.edges := by
          simpa [R.path_congr rfl hp.2 p.2 hux] using hp.1
        have hlen1 : (R.path hux).1.length = 1 :=
          (hR hux).trans (dist_eq_one_iff_adj.mpr hadj_u.symm)
        rw [Walk.edges_eq_singleton_of_length_eq_one hlen1, List.mem_singleton,
          Sym2.eq_iff] at hmem_edge
        rcases hmem_edge with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
        · exact hux rfl
        · exact hne_y rfl
    · simp only [Finset.mem_coe, Finset.mem_filter, A₂] at hp₁ hp₂
      exact Subtype.ext (Prod.ext h (hp₁.2.trans hp₂.2.symm))
  have h1 := Finset.card_le_card hT_sub
  have h2 := Finset.card_union_le A₁ (A₂ ∪ A₃)
  have h3 := Finset.card_union_le A₂ A₃
  omega

/-- **Heydemann--Meyer--Sotteau global minimal edge--vertex bound**: for any `r`-regular finite
simple graph `G` with `G.edgeSet.Nonempty`,
`minEdgeForwardingIndex G ≤ 2 * (Fintype.card V - r) + minVertexForwardingIndex G`. -/
theorem minEdgeForwardingIndex_le_two_mul_sub_add_minVertexForwardingIndex [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (he : G.edgeSet.Nonempty) :
    minEdgeForwardingIndex G ≤ 2 * (Fintype.card V - r) + minVertexForwardingIndex G := by
  by_cases hmin : ∃ R : Routing G, R.IsMinimal
  · obtain ⟨R, hR, hR_eq⟩ := exists_isMinimal_routing_vertexForwardingIndex_eq
      ⟨hmin.choose, hmin.choose_spec⟩
    obtain ⟨e, he_mem, he_load⟩ := R.exists_edgeLoad_eq_edgeForwardingIndex he
    obtain ⟨x, y⟩ := e
    calc minEdgeForwardingIndex G
        ≤ R.edgeForwardingIndex := minEdgeForwardingIndex_le hR
      _ = R.edgeLoad s(x, y) := he_load.symm
      _ ≤ 2 * (Fintype.card V - r) + R.vertexLoad x :=
          hR.edgeLoad_le_two_mul_sub_add_vertexLoad hreg he_mem
      _ ≤ 2 * (Fintype.card V - r) + R.vertexForwardingIndex :=
          Nat.add_le_add_left (R.vertexLoad_le_vertexForwardingIndex x) _
      _ = 2 * (Fintype.card V - r) + minVertexForwardingIndex G := by rw [hR_eq]
  · rw [minEdgeForwardingIndex_eq_zero_of_not_exists_isMinimal hmin]
    exact Nat.zero_le _

/-- Corollary of
`PaperLib.SimpleGraph.minEdgeForwardingIndex_le_two_mul_sub_add_minVertexForwardingIndex`:
`edgeForwardingIndex G ≤ 2 * (Fintype.card V - r) + minVertexForwardingIndex G`. -/
theorem edgeForwardingIndex_le_two_mul_sub_add_minVertexForwardingIndex [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (he : G.edgeSet.Nonempty) :
    edgeForwardingIndex G ≤ 2 * (Fintype.card V - r) + minVertexForwardingIndex G :=
  (edgeForwardingIndex_le_minEdgeForwardingIndex G).trans
    (minEdgeForwardingIndex_le_two_mul_sub_add_minVertexForwardingIndex hreg he)

/-- Canonical direct-edge routing on the complete graph `⊤ : SimpleGraph V`. -/
@[expose]
def Routing.top : Routing (⊤ : SimpleGraph V) where
  path u v h := Path.singleton ((top_adj u v).mpr h)

/-- `PaperLib.SimpleGraph.Routing.top` is minimal. -/
theorem Routing.isMinimal_top : (Routing.top (V := V)).IsMinimal :=
  fun _ _ h ↦ (dist_top_of_ne h).symm

/-- `PaperLib.SimpleGraph.Routing.top` is symmetric. -/
theorem Routing.isSymmetric_top : (Routing.top (V := V)).IsSymmetric :=
  fun _ _ _ ↦ rfl

/-- On the complete graph `⊤`, `Routing.top` gives every vertex load `0`. -/
@[simp, grind =]
theorem Routing.vertexLoad_top [Fintype V] (x : V) :
    (Routing.top (V := V)).vertexLoad x = 0 := by
  rw [Routing.vertexLoad_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Set.Finite.mem_toFinset] at hp
  rcases hp with ⟨hx_sup, hx1, hx2⟩
  simp [Routing.top, Path.singleton, hx1, hx2] at hx_sup

/-- On the complete graph `⊤`, `Routing.top` has vertex-forwarding index `0`. -/
@[simp, grind =]
theorem Routing.vertexForwardingIndex_top [Fintype V] :
    (Routing.top (V := V)).vertexForwardingIndex = 0 := by
  simp [Routing.vertexForwardingIndex_def]

/-- Every complete graph `⊤` on a finite vertex type has `minVertexForwardingIndex = 0`. -/
@[simp, grind =]
theorem minVertexForwardingIndex_top [Fintype V] :
    minVertexForwardingIndex (⊤ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero
    ((minVertexForwardingIndex_le (Routing.isMinimal_top (V := V))).trans_eq
      Routing.vertexForwardingIndex_top)

/-- Every complete graph `⊤` on a finite vertex type has `vertexForwardingIndex = 0`. -/
@[simp, grind =]
theorem vertexForwardingIndex_top [Fintype V] :
    vertexForwardingIndex (⊤ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero
    ((vertexForwardingIndex_le_minVertexForwardingIndex ⊤).trans_eq minVertexForwardingIndex_top)

private lemma minEdgeForwardingIndex_top_le_two [Fintype V] [Nontrivial V] :
    minEdgeForwardingIndex (⊤ : SimpleGraph V) ≤ 2 := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have he : (⊤ : SimpleGraph V).edgeSet.Nonempty := ⟨s(x, y), (top_adj x y).mpr hxy⟩
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hbound := minEdgeForwardingIndex_le_two_mul_sub_add_minVertexForwardingIndex
    (IsRegularOfDegree.top (V := V)) he
  rw [minVertexForwardingIndex_top] at hbound
  omega

/-- On any nontrivial finite vertex type, `edgeForwardingIndex (⊤ : SimpleGraph V) = 2`. -/
@[simp, grind =]
theorem edgeForwardingIndex_top [Fintype V] [Nontrivial V] :
    edgeForwardingIndex (⊤ : SimpleGraph V) = 2 := by
  classical
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hpos : 0 < Fintype.card V * (Fintype.card V - 1) := Nat.mul_pos (by omega) (by omega)
  have hsum : ∑ u : V, (⊤ : SimpleGraph V).transmission u =
      Fintype.card V * (Fintype.card V - 1) := by simp [transmission_top]
  have hlow := Connected.two_mul_sum_transmission_le_card_mul_edgeForwardingIndex
    (connected_top (V := V)) (IsRegularOfDegree.top (V := V))
  rw [hsum] at hlow
  have hge2 : 2 ≤ edgeForwardingIndex (⊤ : SimpleGraph V) :=
    Nat.le_of_mul_le_mul_left (by linarith) hpos
  exact le_antisymm
    ((edgeForwardingIndex_le_minEdgeForwardingIndex ⊤).trans
      minEdgeForwardingIndex_top_le_two) hge2

/-- On any nontrivial finite vertex type, `minEdgeForwardingIndex (⊤ : SimpleGraph V) = 2`. -/
@[simp, grind =]
theorem minEdgeForwardingIndex_top [Fintype V] [Nontrivial V] :
    minEdgeForwardingIndex (⊤ : SimpleGraph V) = 2 :=
  le_antisymm minEdgeForwardingIndex_top_le_two
    (edgeForwardingIndex_top (V := V) ▸ edgeForwardingIndex_le_minEdgeForwardingIndex ⊤)

private theorem completeGraph_fin_four_forwardingIndex_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    Nontrivial (Fin 4) ∧
      G.Connected ∧
      G.IsRegularOfDegree 3 ∧
      G.edgeSet.Nonempty ∧
      G.wienerIndex = 6 ∧
      vertexForwardingIndex G = 0 ∧
      minVertexForwardingIndex G = 0 ∧
      edgeForwardingIndex G = 2 ∧
      minEdgeForwardingIndex G = 2 ∧
      (∑ u : Fin 4, G.transmission u) - 4 * 3 = 4 * vertexForwardingIndex G ∧
      2 * ∑ u : Fin 4, G.transmission u = 4 * 3 * edgeForwardingIndex G ∧
      minEdgeForwardingIndex G = 2 * (4 - 3) + minVertexForwardingIndex G := by
  intro G
  have hconn : G.Connected := connected_top
  have hreg : G.IsRegularOfDegree 3 := IsRegularOfDegree.top
  have he : G.edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hw : G.wienerIndex = 6 := by rw [wienerIndex_top]; decide
  have htr : ∑ u : Fin 4, G.transmission u = 12 := by rw [← G.two_mul_wienerIndex, hw]
  have hvfi : vertexForwardingIndex G = 0 := vertexForwardingIndex_top
  have hmvfi : minVertexForwardingIndex G = 0 := minVertexForwardingIndex_top
  have hefi : edgeForwardingIndex G = 2 := edgeForwardingIndex_top
  have hmefi : minEdgeForwardingIndex G = 2 := minEdgeForwardingIndex_top
  refine ⟨inferInstance, hconn, hreg, he, hw, hvfi, hmvfi, hefi, hmefi, ?_, ?_, ?_⟩ <;> omega

private theorem cycleGraph_four_forwardingIndex_witness :
    let G := cycleGraph 4
    G.Connected ∧
      G.IsRegularOfDegree 2 ∧
      (∑ u : Fin 4, G.transmission u) = 16 ∧
      1 ≤ vertexForwardingIndex G ∧
      4 ≤ edgeForwardingIndex G := by
  intro G
  have hconn : G.Connected := connected_cycleGraph (by decide)
  have hreg : G.IsRegularOfDegree 2 := by
    intro v
    have hsub : G.degree v = #(Finset.univ.filter fun w : Fin 4 ↦ G.Adj v w) := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rw [hsub]; fin_cases v <;> decide
  have htr : (∑ u : Fin 4, G.transmission u) = 16 := by
    dsimp only [G]; simp_rw [transmission_def, dist_cycleGraph]; decide
  have hvlow := Connected.sum_transmission_sub_le_card_mul_vertexForwardingIndex hconn
  have helow := Connected.two_mul_sum_transmission_le_card_mul_edgeForwardingIndex hconn hreg
  have hcard : Fintype.card (Fin 4) = 4 := by decide
  rw [htr, hcard] at hvlow helow
  refine ⟨hconn, hreg, htr, ?_, ?_⟩ <;> omega

end HMSBoundAndCompleteGraphs

end PaperLib.SimpleGraph
