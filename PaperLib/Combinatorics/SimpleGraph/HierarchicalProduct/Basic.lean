module

public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Hierarchical, Link, and Bridge-Path Products and Their Shortest-Walk Metrics

Develops the hierarchical product $G(U) \sqcap H$, the link product $(G \sim H)(a; b)$, the
bridge-path graph $\mathrm{BP}(G_0, \dots, G_{d-1}; r_0, \dots, r_{d-1})$, the constrained
distance through a root subset $U$, and exact extended and finite shortest-walk distance formulas
and connectedness criteria for hierarchical, splice (`SimpleGraph.onePointUnionPair`), and link
products under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.hierarchicalProd`,
  `PaperLib.SimpleGraph.instDecidableRelHierarchicalProdAdj`,
  `PaperLib.SimpleGraph.hierarchicalProdLeft`, `PaperLib.SimpleGraph.hierarchicalProdRight`,
  `PaperLib.SimpleGraph.hierarchicalProdGLayerIso`,
  `PaperLib.SimpleGraph.hierarchicalProdHLayerIso`,
  `PaperLib.SimpleGraph.Iso.hierarchicalProdCongr`,
  `PaperLib.SimpleGraph.hierarchicalProdUniqueRightIso`: hierarchical product, layer embeddings and
  isomorphisms, congruence, and decidable adjacency.
* `PaperLib.SimpleGraph.edistThrough`, `PaperLib.SimpleGraph.distThrough`: extended and finite
  shortest-walk distances constrained through a root subset `U`.
* `PaperLib.SimpleGraph.linkProd`, `PaperLib.SimpleGraph.instDecidableRelLinkProdAdj`,
  `PaperLib.SimpleGraph.linkProdInlEmb`, `PaperLib.SimpleGraph.linkProdInrEmb`,
  `PaperLib.SimpleGraph.linkProdComm`, `PaperLib.SimpleGraph.bridgePathGraph`,
  `PaperLib.SimpleGraph.bridgePathGraphHomogeneousIso`: link product and bridge-path graph.

## Main results

* **Hierarchical product**: `PaperLib.SimpleGraph.hierarchicalProd_mono_set`,
  `PaperLib.SimpleGraph.hierarchicalProd_univ_eq_boxProd`,
  `PaperLib.SimpleGraph.hierarchicalProd_empty_eq_boxProd_bot`,
  `PaperLib.SimpleGraph.induce_hierarchicalProd_notMem_eq_bot`.
* **Constrained & hierarchical metrics**: `PaperLib.SimpleGraph.edistThrough_eq_sInf_walk`,
  `PaperLib.SimpleGraph.edist_hierarchicalProd`,
  `PaperLib.SimpleGraph.dist_hierarchicalProd`,
  `PaperLib.SimpleGraph.Connected.dist_hierarchicalProd`,
  `PaperLib.SimpleGraph.connected_hierarchicalProd_iff`,
  `PaperLib.SimpleGraph.Connected.hierarchicalProd`.
* **Link & splice metrics**: `PaperLib.SimpleGraph.connected_linkProd_iff`,
  `PaperLib.SimpleGraph.edist_linkProd_inl_inl`, `PaperLib.SimpleGraph.edist_linkProd_inr_inr`,
  `PaperLib.SimpleGraph.edist_linkProd_inl_inr`, `PaperLib.SimpleGraph.edist_linkProd_inr_inl`,
  `PaperLib.SimpleGraph.dist_linkProd_inl_inl`, `PaperLib.SimpleGraph.dist_linkProd_inr_inr`,
  `PaperLib.SimpleGraph.dist_linkProd_inl_inr`, `PaperLib.SimpleGraph.dist_linkProd_inr_inl`,
  `PaperLib.SimpleGraph.edist_onePointUnionPair_inl_inl`,
  `PaperLib.SimpleGraph.edist_onePointUnionPair_inr_inr`,
  `PaperLib.SimpleGraph.edist_onePointUnionPair_inl_inr`,
  `PaperLib.SimpleGraph.edist_onePointUnionPair_inr_inl`,
  `PaperLib.SimpleGraph.connected_onePointUnionPair_iff`,
  `PaperLib.SimpleGraph.dist_onePointUnionPair_inl_inl`,
  `PaperLib.SimpleGraph.dist_onePointUnionPair_inr_inr`,
  `PaperLib.SimpleGraph.dist_onePointUnionPair_inl_inr`,
  `PaperLib.SimpleGraph.dist_onePointUnionPair_inr_inl`.
* **Concrete benchmarks**: `PaperLib.SimpleGraph.dist_pathGraph_three_hierarchicalProd_two`,
  `PaperLib.SimpleGraph.dist_pathGraph_three_hierarchicalProd_same_snd`,
  `PaperLib.SimpleGraph.dist_pathGraph_three_linkProd_two`,
  `PaperLib.SimpleGraph.dist_pathGraph_three_onePointUnionPair_two`.

## References

* L. Barrière, F. Comellas, C. Dalfó, and M. À. Fiol, *The hierarchical product of graphs*,
  Discrete Appl. Math. (2009), doi:10.1016/j.dam.2008.04.018.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  doi:10.1201/b10959.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer, Berlin, 2017,
  doi:10.1007/978-3-662-53622-3.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Hierarchical Product and Structural Isomorphisms -/

section HierarchicalProduct

variable {V V₁ V₂ W W₁ W₂ : Type*}

/-- The **hierarchical product** `hierarchicalProd G U H` of `G : SimpleGraph V` and
`H : SimpleGraph W` with root subset `U : Set V`: two vertices `p` and `q` in `V × W` are
adjacent iff either `p.1 = q.1 ∈ U` and `H.Adj p.2 q.2`, or `G.Adj p.1 q.1` and `p.2 = q.2`. -/
@[expose] def hierarchicalProd (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ p.1 ∈ U ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)
  symm := ⟨by
    rintro p q (⟨h1, hU, hH⟩ | ⟨hG, h2⟩)
    · exact Or.inl ⟨h1.symm, h1 ▸ hU, hH.symm⟩
    · exact Or.inr ⟨hG.symm, h2.symm⟩⟩
  loopless := ⟨by
    rintro p (⟨_, _, hH⟩ | ⟨hG, _⟩)
    · exact hH.ne rfl
    · exact hG.ne rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.hierarchicalProd`. -/
lemma hierarchicalProd_def (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W) (p q : V × W) :
    (hierarchicalProd G U H).Adj p q =
      ((p.1 = q.1 ∧ p.1 ∈ U ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)) := rfl

@[simp, grind =]
lemma hierarchicalProd_adj (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W) (p q : V × W) :
    (hierarchicalProd G U H).Adj p q ↔
      (p.1 = q.1 ∧ p.1 ∈ U ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2) := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.hierarchicalProd`. -/
instance instDecidableRelHierarchicalProdAdj (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W)
    [DecidableEq V] [DecidablePred (· ∈ U)] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (hierarchicalProd G U H).Adj := fun p q ↦
  inferInstanceAs <|
    Decidable ((p.1 = q.1 ∧ p.1 ∈ U ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2))

lemma hierarchicalProd_adj_same_snd (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W)
    (g g' : V) (h : W) : (hierarchicalProd G U H).Adj (g, h) (g', h) ↔ G.Adj g g' := by simp

lemma hierarchicalProd_adj_same_fst (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W)
    (g : V) (h h' : W) :
    (hierarchicalProd G U H).Adj (g, h) (g, h') ↔ g ∈ U ∧ H.Adj h h' := by simp

/-- Monotonicity of `PaperLib.SimpleGraph.hierarchicalProd` in the root subset `U`. -/
theorem hierarchicalProd_mono_set (G : SimpleGraph V) (H : SimpleGraph W) {U₁ U₂ : Set V}
    (hU : U₁ ⊆ U₂) : hierarchicalProd G U₁ H ≤ hierarchicalProd G U₂ H := by
  rintro p q (⟨h1, hpU, hH⟩ | ⟨hG, h2⟩)
  · exact Or.inl ⟨h1, hU hpU, hH⟩
  · exact Or.inr ⟨hG, h2⟩

/-- When `U = Set.univ`, `hierarchicalProd G Set.univ H` equals the Cartesian product `G □ H`. -/
@[simp] theorem hierarchicalProd_univ_eq_boxProd (G : SimpleGraph V) (H : SimpleGraph W) :
    hierarchicalProd G Set.univ H = G □ H := by
  ext p q; simp only [hierarchicalProd_adj, Set.mem_univ, true_and, boxProd_adj]
  rw [or_comm, and_comm (a := p.1 = q.1)]

/-- When `U = ∅`, `hierarchicalProd G ∅ H` equals `G □ (⊥ : SimpleGraph W)`. -/
@[simp] theorem hierarchicalProd_empty_eq_boxProd_bot (G : SimpleGraph V) (H : SimpleGraph W) :
    hierarchicalProd G ∅ H = G □ (⊥ : SimpleGraph W) := by
  ext p q; simp [hierarchicalProd_adj, boxProd_adj]

/-- Canonical graph embedding `G ↪g hierarchicalProd G U H` onto the `G`-layer at `h : W`. -/
@[expose] def hierarchicalProdLeft (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W) (h : W) :
    G ↪g hierarchicalProd G U H where
  toFun g := (g, h); inj' := Prod.mk_left_injective h
  map_rel_iff' {_ _} := hierarchicalProd_adj_same_snd G U H _ _ h

@[simp, grind =] lemma hierarchicalProdLeft_apply (G : SimpleGraph V) (U : Set V)
    (H : SimpleGraph W) (h : W) (g : V) : hierarchicalProdLeft G U H h g = (g, h) := rfl

/-- Canonical graph embedding `H ↪g hierarchicalProd G U H` onto the `H`-layer at `u ∈ U`. -/
@[expose] def hierarchicalProdRight (G : SimpleGraph V) {U : Set V} (H : SimpleGraph W) {u : V}
    (hu : u ∈ U) : H ↪g hierarchicalProd G U H where
  toFun h := (u, h); inj' := Prod.mk_right_injective u
  map_rel_iff' {_ _} := by simp [hu]

@[simp, grind =] lemma hierarchicalProdRight_apply (G : SimpleGraph V) {U : Set V}
    (H : SimpleGraph W) {u : V} (hu : u ∈ U) (h : W) :
    hierarchicalProdRight G H hu h = (u, h) := rfl

/-- Canonical isomorphism from `G` onto the induced `G`-layer `Set.univ ×ˢ {h}`. -/
@[expose] def hierarchicalProdGLayerIso (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W)
    (h : W) :
    G ≃g (hierarchicalProd G U H).induce (Set.univ ×ˢ {h}) where
  toFun g := ⟨(g, h), by simp⟩; invFun p := p.1.1
  left_inv _ := rfl; right_inv p := Subtype.ext (Prod.ext rfl p.2.2.symm)
  map_rel_iff' {_ _} := by simp

@[simp, grind =] lemma hierarchicalProdGLayerIso_apply (G : SimpleGraph V) (U : Set V)
    (H : SimpleGraph W) (h : W) (g : V) :
    (hierarchicalProdGLayerIso G U H h g).1 = (g, h) := rfl

@[simp, grind =] lemma hierarchicalProdGLayerIso_symm_apply (G : SimpleGraph V) (U : Set V)
    (H : SimpleGraph W) (h : W) (p : (Set.univ ×ˢ {h} : Set (V × W))) :
    (hierarchicalProdGLayerIso G U H h).symm p = p.1.1 := rfl

/-- Canonical isomorphism from `H` onto the induced `H`-layer `{u} ×ˢ Set.univ` when `u ∈ U`. -/
@[expose] def hierarchicalProdHLayerIso (G : SimpleGraph V) {U : Set V} (H : SimpleGraph W) {u : V}
    (hu : u ∈ U) : H ≃g (hierarchicalProd G U H).induce ({u} ×ˢ Set.univ) where
  toFun h := ⟨(u, h), by simp⟩; invFun p := p.1.2
  left_inv _ := rfl; right_inv p := Subtype.ext (Prod.ext p.2.1.symm rfl)
  map_rel_iff' {_ _} := by simp [hu]

@[simp, grind =] lemma hierarchicalProdHLayerIso_apply (G : SimpleGraph V) {U : Set V}
    (H : SimpleGraph W) {u : V} (hu : u ∈ U) (h : W) :
    (hierarchicalProdHLayerIso G H hu h).1 = (u, h) := rfl

@[simp, grind =] lemma hierarchicalProdHLayerIso_symm_apply (G : SimpleGraph V) {U : Set V}
    (H : SimpleGraph W) {u : V} (hu : u ∈ U) (p : ({u} ×ˢ Set.univ : Set (V × W))) :
    (hierarchicalProdHLayerIso G H hu).symm p = p.1.2 := rfl

/-- When `g ∉ U`, the induced subgraph on `{g} ×ˢ Set.univ` in `hierarchicalProd G U H` is
edgeless. -/
theorem induce_hierarchicalProd_notMem_eq_bot (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W)
    {g : V} (hg : g ∉ U) : (hierarchicalProd G U H).induce ({g} ×ˢ Set.univ) = ⊥ := by
  ext ⟨⟨x₁, y₁⟩, hx₁⟩ ⟨⟨x₂, y₂⟩, hx₂⟩
  have h1 : x₁ = g := hx₁.1; have h2 : x₂ = g := hx₂.1
  subst h1; subst h2; simp [hg]

/-- Congruence isomorphism `hierarchicalProd G₁ U H₁ ≃g hierarchicalProd G₂ (φ '' U) H₂`
induced by graph isomorphisms `φ : G₁ ≃g G₂` and `ψ : H₁ ≃g H₂`. -/
@[expose] def Iso.hierarchicalProdCongr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂) (ψ : H₁ ≃g H₂)
    (U : Set V₁) : hierarchicalProd G₁ U H₁ ≃g hierarchicalProd G₂ (φ '' U) H₂ where
  toEquiv := φ.toEquiv.prodCongr ψ.toEquiv
  map_rel_iff' {p q} := by
    rcases p with ⟨g₁, h₁⟩; rcases q with ⟨g₂, h₂⟩
    simp [φ.injective.eq_iff, ψ.injective.eq_iff, φ.map_adj_iff, ψ.map_adj_iff,
      φ.injective.mem_set_image]

@[simp, grind =] lemma Iso.hierarchicalProdCongr_apply {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂)
    (ψ : H₁ ≃g H₂) (U : Set V₁) (p : V₁ × W₁) :
    Iso.hierarchicalProdCongr φ ψ U p = (φ p.1, ψ p.2) := rfl

@[simp, grind =] lemma Iso.hierarchicalProdCongr_symm_apply {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂)
    (ψ : H₁ ≃g H₂) (U : Set V₁) (q : V₂ × W₂) :
    (Iso.hierarchicalProdCongr φ ψ U).symm q = (φ.symm q.1, ψ.symm q.2) := rfl

/-- When the right factor has a unique vertex, `hierarchicalProd G U H` is isomorphic to `G`. -/
@[expose] def hierarchicalProdUniqueRightIso (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W)
    [Unique W] : hierarchicalProd G U H ≃g G where
  toEquiv := Equiv.prodUnique V W
  map_rel_iff' {p q} := by
    have hp : p.2 = default := Subsingleton.elim _ _
    have hq : q.2 = default := Subsingleton.elim _ _
    simp [hp, hq]

@[simp, grind =] lemma hierarchicalProdUniqueRightIso_apply (G : SimpleGraph V) (U : Set V)
    (H : SimpleGraph W) [Unique W] (p : V × W) :
    hierarchicalProdUniqueRightIso G U H p = p.1 := rfl

@[simp, grind =] lemma hierarchicalProdUniqueRightIso_symm_apply (G : SimpleGraph V) (U : Set V)
    (H : SimpleGraph W) [Unique W] (g : V) :
    (hierarchicalProdUniqueRightIso G U H).symm g = (g, default) := rfl

end HierarchicalProduct

/-! ### 2. Walks Through `U`, Constrained Distance, and Hierarchical Product Metrics -/

section HierarchicalMetric

variable {V W : Type*}

/-- The **extended constrained distance** `edistThrough G U g g'` between `g` and `g'` through
`U : Set V`, defined as `⨅ u ∈ U, (G.edist g u + G.edist u g')`. -/
noncomputable def edistThrough (G : SimpleGraph V) (U : Set V) (g g' : V) : ℕ∞ :=
  ⨅ u ∈ U, (G.edist g u + G.edist u g')

/-- The natural-number **constrained distance** `distThrough G U g g'` (returning `0` when
`edistThrough G U g g' = ⊤`). -/
noncomputable def distThrough (G : SimpleGraph V) (U : Set V) (g g' : V) : ℕ :=
  (edistThrough G U g g').toNat

lemma edistThrough_def (G : SimpleGraph V) (U : Set V) (g g' : V) :
    edistThrough G U g g' = ⨅ u ∈ U, (G.edist g u + G.edist u g') := by rfl

lemma distThrough_def (G : SimpleGraph V) (U : Set V) (g g' : V) :
    distThrough G U g g' = (edistThrough G U g g').toNat := by rfl

/-- Symmetry of `edistThrough` in its endpoints. -/
theorem edistThrough_comm (G : SimpleGraph V) (U : Set V) (g g' : V) :
    edistThrough G U g g' = edistThrough G U g' g := by
  simp only [edistThrough_def]; congr 1; funext u; congr 1; funext _
  rw [add_comm, edist_comm (u := g) (v := u), edist_comm (u := u) (v := g')]

/-- Symmetry of `distThrough` in its endpoints. -/
theorem distThrough_comm (G : SimpleGraph V) (U : Set V) (g g' : V) :
    distThrough G U g g' = distThrough G U g' g := by
  rw [distThrough_def, distThrough_def, edistThrough_comm]

/-- Unconstrained extended distance is bounded above by constrained distance through `U`. -/
theorem edist_le_edistThrough (G : SimpleGraph V) (U : Set V) (g g' : V) :
    G.edist g g' ≤ edistThrough G U g g' := le_iInf₂ fun _ _ ↦ G.edist_triangle

/-- If `g ∈ U`, then `edistThrough G U g g' = G.edist g g'`. -/
theorem edistThrough_of_mem_left (G : SimpleGraph V) {U : Set V} {g : V} (hg : g ∈ U) (g' : V) :
    edistThrough G U g g' = G.edist g g' := by
  refine le_antisymm ?_ (edist_le_edistThrough G U g g')
  calc edistThrough G U g g'
      ≤ G.edist g g + G.edist g g' := biInf_le (fun u ↦ G.edist g u + G.edist u g') hg
    _ = G.edist g g' := by simp

/-- If `g' ∈ U`, then `edistThrough G U g g' = G.edist g g'`. -/
theorem edistThrough_of_mem_right (G : SimpleGraph V) {U : Set V} (g : V) {g' : V}
    (hg' : g' ∈ U) : edistThrough G U g g' = G.edist g g' := by
  rw [edistThrough_comm, edistThrough_of_mem_left G hg', edist_comm]

@[simp, grind =] theorem edistThrough_singleton (G : SimpleGraph V) (u g g' : V) :
    edistThrough G {u} g g' = G.edist g u + G.edist u g' := by simp [edistThrough_def]

@[simp] theorem edistThrough_empty (G : SimpleGraph V) (g g' : V) :
    edistThrough G ∅ g g' = ⊤ := by simp [edistThrough_def]

@[simp] theorem edistThrough_univ (G : SimpleGraph V) (g g' : V) :
    edistThrough G Set.univ g g' = G.edist g g' := edistThrough_of_mem_left G (Set.mem_univ g) g'

/-- `edistThrough G U g g'` equals the infimum of the lengths of walks from `g` to `g'` whose
vertex support meets `U`. -/
theorem edistThrough_eq_sInf_walk (G : SimpleGraph V) (U : Set V) (g g' : V) :
    edistThrough G U g g' =
      sInf {d : ℕ∞ | ∃ w : G.Walk g g', (∃ u ∈ U, u ∈ w.support) ∧ (w.length : ℕ∞) = d} := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro d ⟨w, ⟨u, huU, huw⟩, rfl⟩
    have hsplit : w.length = (w.takeUntil u huw).length + (w.dropUntil u huw).length := by
      rw [← Walk.length_append, w.take_spec huw]
    calc edistThrough G U g g'
        ≤ G.edist g u + G.edist u g' := biInf_le (fun x ↦ G.edist g x + G.edist x g') huU
      _ ≤ (w.takeUntil u huw).length + (w.dropUntil u huw).length :=
          add_le_add (edist_le _) (edist_le _)
      _ = (w.length : ℕ∞) := by rw [← Nat.cast_add, hsplit]
  · refine le_iInf₂ fun u huU ↦ ?_
    by_cases h1 : G.edist g u = ⊤
    · simp [h1]
    by_cases h2 : G.edist u g' = ⊤
    · simp [h2]
    obtain ⟨w₁, hw₁⟩ := exists_walk_of_edist_ne_top h1
    obtain ⟨w₂, hw₂⟩ := exists_walk_of_edist_ne_top h2
    have hmem : u ∈ (w₁.append w₂).support := by
      rw [Walk.mem_support_append_iff]
      exact Or.inr w₂.start_mem_support
    calc sInf {d : ℕ∞ | ∃ w : G.Walk g g', (∃ u ∈ U, u ∈ w.support) ∧ (w.length : ℕ∞) = d}
        ≤ ((w₁.append w₂).length : ℕ∞) := sInf_le ⟨w₁.append w₂, ⟨u, huU, hmem⟩, rfl⟩
      _ = G.edist g u + G.edist u g' := by rw [Walk.length_append, Nat.cast_add, hw₁, hw₂]

/-- If `G` is connected and `U` is nonempty, then `edistThrough G U g g' < ⊤`. -/
theorem Connected.edistThrough_lt_top {G : SimpleGraph V} (hG : G.Connected)
    {U : Set V} (hU : U.Nonempty) (g g' : V) : edistThrough G U g g' < ⊤ := by
  obtain ⟨u, huU⟩ := hU
  have hle : edistThrough G U g g' ≤ G.edist g u + G.edist u g' :=
    biInf_le (fun x ↦ G.edist g x + G.edist x g') huU
  have hfin : G.edist g u + G.edist u g' < ⊤ :=
    WithTop.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hG g u)),
      lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hG u g'))⟩
  exact lt_of_le_of_lt hle hfin

/-- If `G` is connected and `U` is nonempty, casting `distThrough G U g g'` to `ℕ∞` recovers
`edistThrough G U g g'`. -/
theorem Connected.coe_distThrough_eq_edistThrough {G : SimpleGraph V} (hG : G.Connected)
    {U : Set V} (hU : U.Nonempty) (g g' : V) :
    (distThrough G U g g' : ℕ∞) = edistThrough G U g g' :=
  ENat.natCast_toNat (Connected.edistThrough_lt_top hG hU g g').ne

/-- Finite distance inequality `G.dist g g' ≤ distThrough G U g g'` for connected `G` and nonempty
`U`. -/
theorem Connected.dist_le_distThrough {G : SimpleGraph V} (hG : G.Connected)
    {U : Set V} (hU : U.Nonempty) (g g' : V) : G.dist g g' ≤ distThrough G U g g' := by
  rw [← Nat.cast_le (α := ℕ∞), (hG g g').coe_dist_eq_edist,
    Connected.coe_distThrough_eq_edistThrough hG hU g g']
  exact edist_le_edistThrough G U g g'

/-- If `G` is connected and `g ∈ U`, then `distThrough G U g g' = G.dist g g'`. -/
theorem Connected.distThrough_of_mem_left {G : SimpleGraph V} (hG : G.Connected)
    {U : Set V} {g : V} (hg : g ∈ U) (g' : V) : distThrough G U g g' = G.dist g g' := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [Connected.coe_distThrough_eq_edistThrough hG ⟨g, hg⟩ g g', edistThrough_of_mem_left G hg g',
    (hG g g').coe_dist_eq_edist]

/-- If `G` is connected and `g' ∈ U`, then `distThrough G U g g' = G.dist g g'`. -/
theorem Connected.distThrough_of_mem_right {G : SimpleGraph V} (hG : G.Connected)
    {U : Set V} (g : V) {g' : V} (hg' : g' ∈ U) : distThrough G U g g' = G.dist g g' := by
  rw [distThrough_comm, Connected.distThrough_of_mem_left hG hg', dist_comm]

@[simp, grind =] theorem Connected.distThrough_singleton {G : SimpleGraph V} (hG : G.Connected)
    (u g g' : V) : distThrough G {u} g g' = G.dist g u + G.dist u g' := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [Connected.coe_distThrough_eq_edistThrough hG ⟨u, rfl⟩, edistThrough_singleton, Nat.cast_add,
    (hG g u).coe_dist_eq_edist, (hG u g').coe_dist_eq_edist]

private noncomputable def walkProjLeft {G : SimpleGraph V} {U : Set V} {H : SimpleGraph W}
    {p q : V × W} : (hierarchicalProd G U H).Walk p q → G.Walk p.1 q.1
  | .nil => .nil
  | .cons (u := a) (v := b) h w => by
    classical
    by_cases hH : a.1 = b.1
    · exact (walkProjLeft w).copy hH.symm rfl
    · exact (walkProjLeft w).cons
        (((hierarchicalProd_adj G U H a b).mp h).resolve_left (fun hx ↦ hH hx.1) |>.1)

private noncomputable def walkProjRight {G : SimpleGraph V} {U : Set V} {H : SimpleGraph W}
    {p q : V × W} : (hierarchicalProd G U H).Walk p q → H.Walk p.2 q.2
  | .nil => .nil
  | .cons (u := a) (v := b) h w => by
    classical
    by_cases hG : a.2 = b.2
    · exact (walkProjRight w).copy hG.symm rfl
    · exact (walkProjRight w).cons
        (((hierarchicalProd_adj G U H a b).mp h).resolve_right (fun hx ↦ hG hx.2) |>.2.2)

private lemma length_walkProj_add {G : SimpleGraph V} {U : Set V} {H : SimpleGraph W}
    {p q : V × W} (w : (hierarchicalProd G U H).Walk p q) :
    w.length = (walkProjLeft w).length + (walkProjRight w).length := by
  classical
  induction w with
  | nil => rfl
  | @cons a b c hab w ih =>
    rcases (hierarchicalProd_adj G U H a b).mp hab with ⟨h1, _, hH⟩ | ⟨hG, h2⟩
    · simp only [walkProjLeft, walkProjRight, h1, ↓reduceDIte, hH.ne, Walk.length_cons,
        Walk.length_copy]; omega
    · simp only [walkProjLeft, walkProjRight, hG.ne, ↓reduceDIte, h2, Walk.length_cons,
        Walk.length_copy]; omega

private lemma exists_mem_U_of_snd_ne {G : SimpleGraph V} {U : Set V} {H : SimpleGraph W}
    {p q : V × W} (w : (hierarchicalProd G U H).Walk p q) (hne : p.2 ≠ q.2) :
    ∃ u ∈ U, u ∈ (walkProjLeft w).support := by
  classical
  induction w with
  | nil => exact (hne rfl).elim
  | @cons a b c hab w ih =>
    rcases (hierarchicalProd_adj G U H a b).mp hab with ⟨h1, haU, _⟩ | ⟨hG, h2⟩
    · refine ⟨a.1, haU, ?_⟩
      simp only [walkProjLeft, h1, ↓reduceDIte, Walk.support_copy]
      exact Walk.start_mem_support _
    · obtain ⟨u, huU, huw⟩ := ih (h2 ▸ hne)
      refine ⟨u, huU, ?_⟩
      simp only [walkProjLeft, hG.ne, ↓reduceDIte]
      exact List.mem_cons_of_mem _ huw

/-- Exact unconditional extended shortest-walk distance formula on the hierarchical product
`hierarchicalProd G U H`. -/
theorem edist_hierarchicalProd (G : SimpleGraph V) (U : Set V) (H : SimpleGraph W)
    (p q : V × W) :
    (hierarchicalProd G U H).edist p q =
      let _ := Classical.dec (p.2 = q.2)
      if p.2 = q.2 then G.edist p.1 q.1 else edistThrough G U p.1 q.1 + H.edist p.2 q.2 := by
  classical
  rcases p with ⟨g, h⟩; rcases q with ⟨g', h'⟩; dsimp only
  split_ifs with hhh
  · subst hhh; refine le_antisymm ((hierarchicalProdLeft G U H h).toHom.edist_le g g') ?_
    rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
    calc G.edist g g' ≤ ((walkProjLeft w).length : ℕ∞) := edist_le _
      _ ≤ (w.length : ℕ∞) := by
          rw [Nat.cast_le, length_walkProj_add w]; exact Nat.le_add_right _ _
  · refine le_antisymm ?_ ?_
    · rw [edistThrough_def, ENat.iInf₂_add]
      refine le_iInf₂ fun u huU ↦ ?_
      calc (hierarchicalProd G U H).edist (g, h) (g', h')
          ≤ (hierarchicalProd G U H).edist (g, h) (u, h) +
              (hierarchicalProd G U H).edist (u, h) (g', h') := SimpleGraph.edist_triangle
        _ ≤ (hierarchicalProd G U H).edist (g, h) (u, h) +
              ((hierarchicalProd G U H).edist (u, h) (u, h') +
              (hierarchicalProd G U H).edist (u, h') (g', h')) :=
            add_le_add le_rfl SimpleGraph.edist_triangle
        _ ≤ G.edist g u + (H.edist h h' + G.edist u g') :=
            add_le_add ((hierarchicalProdLeft G U H h).toHom.edist_le g u)
              (add_le_add ((hierarchicalProdRight G H huU).toHom.edist_le h h')
                ((hierarchicalProdLeft G U H h').toHom.edist_le u g'))
        _ = G.edist g u + G.edist u g' + H.edist h h' := by ac_rfl
    · rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
      obtain ⟨u, huU, huw⟩ := exists_mem_U_of_snd_ne w hhh
      have hG_le : edistThrough G U g g' ≤ (walkProjLeft w).length := by
        rw [edistThrough_eq_sInf_walk]; exact sInf_le ⟨walkProjLeft w, ⟨u, huU, huw⟩, rfl⟩
      calc edistThrough G U g g' + H.edist h h'
          ≤ (walkProjLeft w).length + (walkProjRight w).length := add_le_add hG_le (edist_le _)
        _ = (w.length : ℕ∞) := by rw [← Nat.cast_add, length_walkProj_add w]

/-- If `G` and `H` are connected and `U` is nonempty (or `W` is subsingleton), then
`hierarchicalProd G U H` is connected. -/
theorem Connected.hierarchicalProd {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V}
    (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty ∨ Subsingleton W) :
    (hierarchicalProd G U H).Connected := by
  classical
  have : Nonempty (V × W) := ⟨⟨hG.nonempty.some, hH.nonempty.some⟩⟩
  refine ⟨fun p q ↦ ?_⟩
  rw [← edist_ne_top_iff_reachable, edist_hierarchicalProd]; dsimp only
  split_ifs with hpq
  · exact edist_ne_top_iff_reachable.mpr (hG p.1 q.1)
  · rcases hU with hne | _
    · exact ne_of_lt (WithTop.add_lt_top.mpr ⟨Connected.edistThrough_lt_top hG hne p.1 q.1,
        lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hH p.2 q.2))⟩)
    · exact (hpq (Subsingleton.elim p.2 q.2)).elim

/-- Exact connectedness characterization for `hierarchicalProd G U H` when `[Nontrivial W]`. -/
theorem connected_hierarchicalProd_iff {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V}
    [Nontrivial W] :
    (hierarchicalProd G U H).Connected ↔ G.Connected ∧ H.Connected ∧ U.Nonempty := by
  classical
  refine ⟨fun hX ↦ ?_, fun ⟨hG, hH, hU⟩ ↦ Connected.hierarchicalProd hG hH (Or.inl hU)⟩
  obtain ⟨g₀, h₀⟩ := hX.nonempty; obtain ⟨h₁, h₂, hh⟩ := exists_pair_ne W
  have : Nonempty V := ⟨g₀⟩; have : Nonempty W := ⟨h₀⟩
  have hG : G.Connected := ⟨fun g g' ↦ by
    rw [← edist_ne_top_iff_reachable]
    have hed : (hierarchicalProd G U H).edist (g, h₀) (g', h₀) ≠ ⊤ :=
      edist_ne_top_iff_reachable.mpr (hX (g, h₀) (g', h₀))
    simpa [edist_hierarchicalProd] using hed⟩
  have hX12 : (hierarchicalProd G U H).edist (g₀, h₁) (g₀, h₂) < ⊤ :=
    lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hX (g₀, h₁) (g₀, h₂)))
  rw [edist_hierarchicalProd] at hX12; dsimp only at hX12
  rw [ite_eq_right_iff.mpr (fun h ↦ (hh h).elim), ENat.add_lt_top] at hX12
  have hU : U.Nonempty := by
    by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE; simp [hE] at hX12
  have hH : H.Connected := ⟨fun h h' ↦ by
    by_cases heq : h = h'
    · subst heq; exact Reachable.refl _
    · rw [← edist_ne_top_iff_reachable]
      have hed : (hierarchicalProd G U H).edist (g₀, h) (g₀, h') < ⊤ :=
        lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hX (g₀, h) (g₀, h')))
      rw [edist_hierarchicalProd] at hed; dsimp only at hed
      rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim), ENat.add_lt_top] at hed
      exact hed.2.ne⟩
  exact ⟨hG, hH, hU⟩

/-- Exact natural-number shortest-walk distance formula on `hierarchicalProd G U H` when
`hierarchicalProd G U H` is connected. -/
theorem Connected.dist_hierarchicalProd {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V}
    (hX : (PaperLib.SimpleGraph.hierarchicalProd G U H).Connected) (p q : V × W) :
    (PaperLib.SimpleGraph.hierarchicalProd G U H).dist p q =
      let _ := Classical.dec (p.2 = q.2)
      if p.2 = q.2 then G.dist p.1 q.1 else distThrough G U p.1 q.1 + H.dist p.2 q.2 := by
  classical
  apply Nat.cast_injective (R := ℕ∞)
  rw [(hX p q).coe_dist_eq_edist, edist_hierarchicalProd]; dsimp only
  split_ifs with hpq
  · have hG : G.edist p.1 q.1 ≠ ⊤ := by
      have hed : (PaperLib.SimpleGraph.hierarchicalProd G U H).edist p q ≠ ⊤ :=
        edist_ne_top_iff_reachable.mpr (hX p q)
      simpa [edist_hierarchicalProd, hpq] using hed
    exact ((reachable_of_edist_ne_top hG).coe_dist_eq_edist).symm
  · have hlt : edistThrough G U p.1 q.1 + H.edist p.2 q.2 < ⊤ := by
      have hed : (PaperLib.SimpleGraph.hierarchicalProd G U H).edist p q ≠ ⊤ :=
        edist_ne_top_iff_reachable.mpr (hX p q)
      rw [← lt_top_iff_ne_top] at hed; simpa [edist_hierarchicalProd, hpq] using hed
    rw [ENat.add_lt_top] at hlt
    rw [Nat.cast_add, distThrough_def, ENat.natCast_toNat hlt.1.ne,
      (reachable_of_edist_ne_top hlt.2.ne).coe_dist_eq_edist]

/-- Exact natural-number shortest-walk distance formula on `hierarchicalProd G U H` for connected
`G`, `H` and nonempty `U`. -/
theorem dist_hierarchicalProd {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V}
    (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty) (p q : V × W) :
    (hierarchicalProd G U H).dist p q =
      let _ := Classical.dec (p.2 = q.2)
      if p.2 = q.2 then G.dist p.1 q.1 else distThrough G U p.1 q.1 + H.dist p.2 q.2 :=
  Connected.dist_hierarchicalProd (Connected.hierarchicalProd hG hH (Or.inl hU)) p q

end HierarchicalMetric

/-! ### 3. Link Product, Splice Product Metrics, and Bridge-Path Graph -/

section LinkSpliceBridge

variable {V W : Type*}

/-- The **link product** `linkProd G H a b` on `V ⊕ W`, formed from the disjoint union of `G` and
`H` by adding a single bridge edge between `Sum.inl a` and `Sum.inr b`. -/
@[expose] def linkProd (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl x' => G.Adj x x'
    | .inr y, .inr y' => H.Adj y y'
    | .inl x, .inr y => x = a ∧ y = b
    | .inr y, .inl x => x = a ∧ y = b
  symm := ⟨by
    rintro (x | y) (x' | y') h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact H.adj_symm h⟩
  loopless := ⟨by
    rintro (x | y) h
    · exact G.loopless.irrefl x h
    · exact H.loopless.irrefl y h⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.linkProd`. -/
lemma linkProd_def (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    (linkProd G H a b).Adj = fun
      | .inl x, .inl x' => G.Adj x x'
      | .inr y, .inr y' => H.Adj y y'
      | .inl x, .inr y => x = a ∧ y = b
      | .inr y, .inl x => x = a ∧ y = b := rfl

@[simp, grind =] lemma linkProd_adj_inl_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (x x' : V) : (linkProd G H a b).Adj (.inl x) (.inl x') ↔ G.Adj x x' := Iff.rfl

@[simp, grind =] lemma linkProd_adj_inr_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (y y' : W) : (linkProd G H a b).Adj (.inr y) (.inr y') ↔ H.Adj y y' := Iff.rfl

@[simp, grind =] lemma linkProd_adj_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (x : V) (y : W) :
    (linkProd G H a b).Adj (.inl x) (.inr y) ↔ x = a ∧ y = b := Iff.rfl

@[simp, grind =] lemma linkProd_adj_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (y : W) (x : V) :
    (linkProd G H a b).Adj (.inr y) (.inl x) ↔ x = a ∧ y = b := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.linkProd`. -/
instance instDecidableRelLinkProdAdj (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (linkProd G H a b).Adj
  | .inl x, .inl x' => ‹DecidableRel G.Adj› x x'
  | .inr y, .inr y' => ‹DecidableRel H.Adj› y y'
  | .inl x, .inr y => inferInstanceAs (Decidable (x = a ∧ y = b))
  | .inr y, .inl x => inferInstanceAs (Decidable (x = a ∧ y = b))

/-- Canonical induced graph embedding `G ↪g linkProd G H a b`. -/
@[expose] def linkProdInlEmb (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    G ↪g linkProd G H a b where
  toFun := Sum.inl; inj' := Sum.inl_injective; map_rel_iff' := Iff.rfl

@[simp, grind =] lemma linkProdInlEmb_apply (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (x : V) : linkProdInlEmb G H a b x = .inl x := rfl

/-- Canonical induced graph embedding `H ↪g linkProd G H a b`. -/
@[expose] def linkProdInrEmb (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    H ↪g linkProd G H a b where
  toFun := Sum.inr; inj' := Sum.inr_injective; map_rel_iff' := Iff.rfl

@[simp, grind =] lemma linkProdInrEmb_apply (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (y : W) : linkProdInrEmb G H a b y = .inr y := rfl

/-- Commutativity isomorphism `linkProd G H a b ≃g linkProd H G b a`. -/
@[expose] def linkProdComm (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    linkProd G H a b ≃g linkProd H G b a where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {p q} := by rcases p with x | y <;> rcases q with x' | y' <;> simp [and_comm]

@[simp, grind =] lemma linkProdComm_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (x : V) : linkProdComm G H a b (.inl x) = .inr x := rfl

@[simp, grind =] lemma linkProdComm_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (y : W) : linkProdComm G H a b (.inr y) = .inl y := rfl

@[simp, grind =] lemma linkProdComm_symm_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (y : W) : (linkProdComm G H a b).symm (.inl y) = .inr y := rfl

@[simp, grind =] lemma linkProdComm_symm_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (x : V) : (linkProdComm G H a b).symm (.inr x) = .inl x := rfl

private lemma edist_map_le_length_of_adj_or_eq {α β : Type*} {K : SimpleGraph α}
    {G : SimpleGraph β} (f : α → β) (hf : ∀ {u v}, K.Adj u v → G.Adj (f u) (f v) ∨ f u = f v)
    {u v : α} (w : K.Walk u v) : G.edist (f u) (f v) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x y z hxy _ ih =>
    rcases hf hxy with hadj | heq
    · calc G.edist (f x) (f z)
          ≤ G.edist (f x) (f y) + G.edist (f y) (f z) := SimpleGraph.edist_triangle
        _ ≤ 1 + _ := add_le_add (edist_eq_one_iff_adj.mpr hadj).le ih
        _ = _ := by rw [add_comm]; simp
    · rw [heq]; exact ih.trans (by simp)

private lemma linkProd_adj_or_eq_left (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    ∀ {u v : V ⊕ W}, (linkProd G H a b).Adj u v →
      G.Adj (u.elim id fun _ ↦ a) (v.elim id fun _ ↦ a) ∨
        (u.elim id fun _ ↦ a) = (v.elim id fun _ ↦ a) := by
  rintro (u | u) (v | v) h
  · exact Or.inl h
  · rcases h with ⟨rfl, _⟩; exact Or.inr rfl
  · rcases h with ⟨rfl, _⟩; exact Or.inr rfl
  · exact Or.inr rfl

private lemma linkProd_adj_or_eq_right (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    ∀ {u v : V ⊕ W}, (linkProd G H a b).Adj u v →
      H.Adj (u.elim (fun _ ↦ b) id) (v.elim (fun _ ↦ b) id) ∨
        (u.elim (fun _ ↦ b) id) = (v.elim (fun _ ↦ b) id) := by
  rintro (u | u) (v | v) h
  · exact Or.inr rfl
  · rcases h with ⟨_, rfl⟩; exact Or.inr rfl
  · rcases h with ⟨_, rfl⟩; exact Or.inr rfl
  · exact Or.inl h

/-- Exact unconditional extended distance between left vertices in `linkProd G H a b`. -/
@[simp, grind =] theorem edist_linkProd_inl_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (x x' : V) : (linkProd G H a b).edist (.inl x) (.inl x') = G.edist x x' := by
  refine le_antisymm ((linkProdInlEmb G H a b).toHom.edist_le x x') ?_
  rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
  exact edist_map_le_length_of_adj_or_eq (Sum.elim id fun _ ↦ a)
    (linkProd_adj_or_eq_left G H a b) w

/-- Exact unconditional extended distance between right vertices in `linkProd G H a b`. -/
@[simp, grind =] theorem edist_linkProd_inr_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) (y y' : W) : (linkProd G H a b).edist (.inr y) (.inr y') = H.edist y y' := by
  rw [← (linkProdComm G H a b).edist_eq (.inr y) (.inr y'), linkProdComm_inr, linkProdComm_inr,
    edist_linkProd_inl_inl]

private lemma linkProd_edist_add_le_length {G : SimpleGraph V} {H : SimpleGraph W} {a : V} {b : W}
    {u v : V ⊕ W} (w : (linkProd G H a b).Walk u v) :
    ∀ x : V, ∀ y : W, u = .inl x → v = .inr y → G.edist x a + 1 + H.edist b y ≤ w.length := by
  induction w with
  | nil => intro x y hx hy; exact (Sum.inl_ne_inr (hx.symm.trans hy)).elim
  | @cons u z v' huz w' ih =>
    intro x y hx hy; subst hx; subst hy
    rcases z with x' | y'
    · have hadj : G.Adj x x' := huz
      have htri : G.edist x a ≤ 1 + G.edist x' a := by
        calc G.edist x a ≤ G.edist x x' + G.edist x' a := SimpleGraph.edist_triangle
          _ = 1 + G.edist x' a := by rw [edist_eq_one_iff_adj.mpr hadj]
      calc G.edist x a + 1 + H.edist b y
          ≤ (1 + G.edist x' a) + 1 + H.edist b y := add_le_add_left (add_le_add_left htri 1) _
        _ = 1 + (G.edist x' a + 1 + H.edist b y) := by ac_rfl
        _ ≤ 1 + (w'.length : ℕ∞) := add_le_add_right (ih x' y rfl rfl) 1
        _ = ((Walk.cons huz w').length : ℕ∞) := by rw [Walk.length_cons, Nat.cast_add_one, add_comm]
    · have hxa : x = a := (linkProd_adj_inl_inr G H a b x y').mp huz |>.1
      have hyb : y' = b := (linkProd_adj_inl_inr G H a b x y').mp huz |>.2
      have hR : H.edist b y ≤ w'.length := by
        simpa [hyb] using edist_map_le_length_of_adj_or_eq (Sum.elim (fun _ ↦ b) id)
          (linkProd_adj_or_eq_right G H a b) w'
      rw [Walk.length_cons, Nat.cast_add_one]
      calc G.edist x a + 1 + H.edist b y
          = 1 + H.edist b y := by simp [hxa]
        _ ≤ 1 + (w'.length : ℕ∞) := add_le_add_right hR 1
        _ = (w'.length : ℕ∞) + 1 := add_comm _ _

/-- Exact unconditional extended distance from `.inl x` to `.inr y` in `linkProd G H a b`. -/
theorem edist_linkProd_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (x : V) (y : W) :
    (linkProd G H a b).edist (.inl x) (.inr y) = G.edist x a + 1 + H.edist b y := by
  refine le_antisymm ?_ ?_
  · calc (linkProd G H a b).edist (.inl x) (.inr y)
        ≤ (linkProd G H a b).edist (.inl x) (.inl a) +
            ((linkProd G H a b).edist (.inl a) (.inr b) +
            (linkProd G H a b).edist (.inr b) (.inr y)) :=
          SimpleGraph.edist_triangle.trans (add_le_add_right SimpleGraph.edist_triangle _)
      _ = G.edist x a + (1 + H.edist b y) := by
          rw [edist_linkProd_inl_inl, edist_linkProd_inr_inr,
            edist_eq_one_iff_adj.mpr (by simp : (linkProd G H a b).Adj (.inl a) (.inr b))]
      _ = G.edist x a + 1 + H.edist b y := by ac_rfl
  · rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
    exact linkProd_edist_add_le_length w x y rfl rfl

/-- Exact unconditional extended distance from `.inr y` to `.inl x` in `linkProd G H a b`. -/
theorem edist_linkProd_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (y : W) (x : V) :
    (linkProd G H a b).edist (.inr y) (.inl x) = H.edist y b + 1 + G.edist a x := by
  rw [edist_comm, edist_linkProd_inl_inr, edist_comm (u := x), edist_comm (u := b)]; ac_rfl

/-- Exact connectedness characterization for `linkProd G H a b`. -/
theorem connected_linkProd_iff (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    (linkProd G H a b).Connected ↔ G.Connected ∧ H.Connected := by
  refine ⟨fun hX ↦ ?_, fun ⟨hG, hH⟩ ↦ ?_⟩
  · have : Nonempty V := ⟨a⟩; have : Nonempty W := ⟨b⟩
    refine ⟨⟨fun x x' ↦ ?_⟩, ⟨fun y y' ↦ ?_⟩⟩
    · rw [← edist_ne_top_iff_reachable, ← edist_linkProd_inl_inl G H a b]
      exact edist_ne_top_iff_reachable.mpr (hX (.inl x) (.inl x'))
    · rw [← edist_ne_top_iff_reachable, ← edist_linkProd_inr_inr G H a b]
      exact edist_ne_top_iff_reachable.mpr (hX (.inr y) (.inr y'))
  · have : Nonempty (V ⊕ W) := ⟨.inl a⟩
    refine ⟨?_⟩; rintro (x | y) (x' | y')
    · exact ((hG x x').map (linkProdInlEmb G H a b).toHom)
    · exact ((hG x a).map (linkProdInlEmb G H a b).toHom).trans <| .trans
        (Adj.reachable (by simp)) ((hH b y').map (linkProdInrEmb G H a b).toHom)
    · exact (((hG x' a).map (linkProdInlEmb G H a b).toHom).trans <| .trans
        (Adj.reachable (by simp)) ((hH b y).map (linkProdInrEmb G H a b).toHom)).symm
    · exact ((hH y y').map (linkProdInrEmb G H a b).toHom)

/-- Exact finite distance between left vertices in `linkProd G H a b`. -/
theorem dist_linkProd_inl_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (x x' : V) : (linkProd G H a b).dist (.inl x) (.inl x') = G.dist x x' := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_linkProd_inl_inl]

/-- Exact finite distance between right vertices in `linkProd G H a b`. -/
theorem dist_linkProd_inr_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (y y' : W) : (linkProd G H a b).dist (.inr y) (.inr y') = H.dist y y' := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_linkProd_inr_inr]

/-- Exact finite distance from `.inl x` to `.inr y` in `linkProd G H a b` for connected
factors. -/
theorem dist_linkProd_inl_inr {G : SimpleGraph V} {H : SimpleGraph W} {a : V} {b : W}
    (hG : G.Connected) (hH : H.Connected) (x : V) (y : W) :
    (linkProd G H a b).dist (.inl x) (.inr y) = G.dist x a + 1 + H.dist b y := by
  have hX : (linkProd G H a b).Connected := (connected_linkProd_iff G H a b).mpr ⟨hG, hH⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [(hX (.inl x) (.inr y)).coe_dist_eq_edist, edist_linkProd_inl_inr, Nat.cast_add,
    Nat.cast_add, Nat.cast_one, (hG x a).coe_dist_eq_edist, (hH b y).coe_dist_eq_edist]

/-- Exact finite distance from `.inr y` to `.inl x` in `linkProd G H a b` for connected
factors. -/
theorem dist_linkProd_inr_inl {G : SimpleGraph V} {H : SimpleGraph W} {a : V} {b : W}
    (hG : G.Connected) (hH : H.Connected) (y : W) (x : V) :
    (linkProd G H a b).dist (.inr y) (.inl x) = H.dist y b + 1 + G.dist a x := by
  rw [dist_comm, dist_linkProd_inl_inr hG hH x y, dist_comm (u := x), dist_comm (u := b)]; omega

private lemma onePointUnionPair_adj_or_eq_left (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) :
    ∀ {u v : GluingVertex (onePointUnionPairIso G H a b)},
      (onePointUnionPair G H a b).Adj u v →
        G.Adj (onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) id (fun _ ↦ a) rfl u)
          (onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) id (fun _ ↦ a) rfl v) ∨
        onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) id (fun _ ↦ a) rfl u =
          onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) id (fun _ ↦ a) rfl v := by
  intro u v h; rw [glue_adj_def] at h
  rcases h with ⟨x₁, x₂, rfl, rfl, hadj⟩ | ⟨y₁, y₂, rfl, rfl, _⟩
  · exact Or.inl hadj
  · exact Or.inr rfl

private lemma onePointUnionPair_adj_or_eq_right (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) :
    ∀ {u v : GluingVertex (onePointUnionPairIso G H a b)},
      (onePointUnionPair G H a b).Adj u v →
        H.Adj (onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) (fun _ ↦ b) id rfl u)
          (onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) (fun _ ↦ b) id rfl v) ∨
        onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) (fun _ ↦ b) id rfl u =
          onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) (fun _ ↦ b) id rfl v := by
  intro u v h; rw [glue_adj_def] at h
  rcases h with ⟨x₁, x₂, rfl, rfl, _⟩ | ⟨y₁, y₂, rfl, rfl, hadj⟩
  · exact Or.inr rfl
  · exact Or.inl hadj

/-- Exact unconditional extended distance between left vertices in
`onePointUnionPair G H a b`. -/
@[simp, grind =] theorem edist_onePointUnionPair_inl_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (x x' : V) :
    (onePointUnionPair G H a b).edist
      (gluingInl (onePointUnionPairIso G H a b) x)
      (gluingInl (onePointUnionPairIso G H a b) x') = G.edist x x' := by
  refine le_antisymm ((gluingInlEmb (onePointUnionPairIso G H a b)).toHom.edist_le x x') ?_
  rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
  exact edist_map_le_length_of_adj_or_eq
    (onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) id (fun _ ↦ a) rfl)
    (onePointUnionPair_adj_or_eq_left G H a b) w

/-- Exact unconditional extended distance between right vertices in
`onePointUnionPair G H a b`. -/
@[simp, grind =] theorem edist_onePointUnionPair_inr_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (y y' : W) :
    (onePointUnionPair G H a b).edist
      (gluingInr (onePointUnionPairIso G H a b) y)
      (gluingInr (onePointUnionPairIso G H a b) y') = H.edist y y' := by
  refine le_antisymm ((gluingInrEmb (onePointUnionPairIso G H a b)).toHom.edist_le y y') ?_
  rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
  exact edist_map_le_length_of_adj_or_eq
    (onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) (fun _ ↦ b) id rfl)
    (onePointUnionPair_adj_or_eq_right G H a b) w

private lemma onePointUnionPair_edist_add_le_length {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V} {b : W} {u v : GluingVertex (onePointUnionPairIso G H a b)}
    (w : (onePointUnionPair G H a b).Walk u v) :
    ∀ x : V, ∀ y : W, u = gluingInl (onePointUnionPairIso G H a b) x →
      v = gluingInr (onePointUnionPairIso G H a b) y → G.edist x a + H.edist b y ≤ w.length := by
  let φ := onePointUnionPairIso G H a b
  induction w with
  | nil =>
    intro x y hx hy
    obtain ⟨rfl, rfl⟩ := (gluingInl_onePointUnionPair_eq_gluingInr_iff G H a b x y).mp
      (hx.symm.trans hy)
    simp
  | @cons u z v' huz w' ih =>
    intro x y hx hy; subst hx; subst hy
    obtain ⟨x', rfl⟩ | ⟨y', rfl⟩ := gluingVertex_eq_inl_or_inr φ z
    · have htri : G.edist x a ≤ 1 + G.edist x' a := by
        calc G.edist x a ≤ G.edist x x' + G.edist x' a := SimpleGraph.edist_triangle
          _ = 1 + G.edist x' a := by
            rw [edist_eq_one_iff_adj.mpr ((glue_adj_inl_inl φ x x').mp huz)]
      calc G.edist x a + H.edist b y
          ≤ (1 + G.edist x' a) + H.edist b y := add_le_add_left htri _
        _ = 1 + (G.edist x' a + H.edist b y) := add_assoc _ _ _
        _ ≤ 1 + (w'.length : ℕ∞) := add_le_add_right (ih x' y rfl rfl) 1
        _ = ((Walk.cons huz w').length : ℕ∞) := by rw [Walk.length_cons, Nat.cast_add_one, add_comm]
    · have hR : H.edist y' y ≤ w'.length := edist_map_le_length_of_adj_or_eq
        (onePointUnionPairLift (G₁ := G) (G₂ := H) (x₁ := a) (x₂ := b) (fun _ ↦ b) id rfl)
        (onePointUnionPair_adj_or_eq_right G H a b) w'
      rcases (onePointUnionPair_adj_inl_inr_iff G H a b x y').mp huz with
          ⟨hxa, hadj⟩ | ⟨hyb, hadj⟩
      · have htri : H.edist b y ≤ 1 + H.edist y' y := by
          calc H.edist b y ≤ H.edist b y' + H.edist y' y := SimpleGraph.edist_triangle
            _ = 1 + H.edist y' y := by rw [edist_eq_one_iff_adj.mpr hadj]
        rw [Walk.length_cons, Nat.cast_add_one]
        calc G.edist x a + H.edist b y
            = H.edist b y := by simp [hxa]
          _ ≤ 1 + H.edist y' y := htri
          _ ≤ 1 + (w'.length : ℕ∞) := add_le_add_right hR 1
          _ = (w'.length : ℕ∞) + 1 := add_comm _ _
      · have hR' : H.edist b y ≤ w'.length := by simpa [hyb] using hR
        rw [Walk.length_cons, Nat.cast_add_one]
        calc G.edist x a + H.edist b y
            ≤ 1 + (w'.length : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hadj).le hR'
          _ = (w'.length : ℕ∞) + 1 := add_comm _ _

/-- Exact unconditional extended distance from a left vertex to a right vertex in
`onePointUnionPair G H a b`. -/
theorem edist_onePointUnionPair_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (x : V) (y : W) :
    (onePointUnionPair G H a b).edist
      (gluingInl (onePointUnionPairIso G H a b) x)
      (gluingInr (onePointUnionPairIso G H a b) y) = G.edist x a + H.edist b y := by
  let φ := onePointUnionPairIso G H a b
  refine le_antisymm ?_ ?_
  · calc (onePointUnionPair G H a b).edist (gluingInl φ x) (gluingInr φ y)
        ≤ (onePointUnionPair G H a b).edist (gluingInl φ x) (gluingInl φ a) +
            (onePointUnionPair G H a b).edist (gluingInl φ a) (gluingInr φ y) :=
          SimpleGraph.edist_triangle
      _ = G.edist x a + H.edist b y := by
          rw [edist_onePointUnionPair_inl_inl, gluingInl_onePointUnionPair_basepoint,
            edist_onePointUnionPair_inr_inr]
  · rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
    exact onePointUnionPair_edist_add_le_length w x y rfl rfl

/-- Exact unconditional extended distance from a right vertex to a left vertex in
`onePointUnionPair G H a b`. -/
theorem edist_onePointUnionPair_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (y : W) (x : V) :
    (onePointUnionPair G H a b).edist
      (gluingInr (onePointUnionPairIso G H a b) y)
      (gluingInl (onePointUnionPairIso G H a b) x) = H.edist y b + G.edist a x := by
  rw [edist_comm, edist_onePointUnionPair_inl_inr, add_comm, edist_comm (u := x),
    edist_comm (u := b)]

/-- Exact connectedness characterization for `onePointUnionPair G H a b`. -/
theorem connected_onePointUnionPair_iff (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    (onePointUnionPair G H a b).Connected ↔ G.Connected ∧ H.Connected := by
  let φ := onePointUnionPairIso G H a b
  refine ⟨fun hX ↦ ?_, fun ⟨hG, hH⟩ ↦ ?_⟩
  · have : Nonempty V := ⟨a⟩; have : Nonempty W := ⟨b⟩
    refine ⟨⟨fun x x' ↦ ?_⟩, ⟨fun y y' ↦ ?_⟩⟩
    · rw [← edist_ne_top_iff_reachable, ← edist_onePointUnionPair_inl_inl G H a b]
      exact edist_ne_top_iff_reachable.mpr (hX (gluingInl φ x) (gluingInl φ x'))
    · rw [← edist_ne_top_iff_reachable, ← edist_onePointUnionPair_inr_inr G H a b]
      exact edist_ne_top_iff_reachable.mpr (hX (gluingInr φ y) (gluingInr φ y'))
  · have : Nonempty (GluingVertex φ) := ⟨gluingInl φ a⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := gluingVertex_eq_inl_or_inr φ u <;>
      obtain ⟨x', rfl⟩ | ⟨y', rfl⟩ := gluingVertex_eq_inl_or_inr φ v
    · exact (hG x x').map (gluingInlEmb φ).toHom
    · have h2 : (onePointUnionPair G H a b).Reachable (gluingInl φ a) (gluingInr φ y') := by
        rw [gluingInl_onePointUnionPair_basepoint]; exact (hH b y').map (gluingInrEmb φ).toHom
      exact ((hG x a).map (gluingInlEmb φ).toHom).trans h2
    · have h1 : (onePointUnionPair G H a b).Reachable (gluingInr φ y) (gluingInl φ a) := by
        rw [gluingInl_onePointUnionPair_basepoint]; exact (hH y b).map (gluingInrEmb φ).toHom
      exact h1.trans ((hG a x').map (gluingInlEmb φ).toHom)
    · exact (hH y y').map (gluingInrEmb φ).toHom

/-- Exact finite distance between left vertices in `onePointUnionPair G H a b`. -/
theorem dist_onePointUnionPair_inl_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (x x' : V) :
    (onePointUnionPair G H a b).dist
      (gluingInl (onePointUnionPairIso G H a b) x)
      (gluingInl (onePointUnionPairIso G H a b) x') = G.dist x x' := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_onePointUnionPair_inl_inl]

/-- Exact finite distance between right vertices in `onePointUnionPair G H a b`. -/
theorem dist_onePointUnionPair_inr_inr (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)
    (y y' : W) :
    (onePointUnionPair G H a b).dist
      (gluingInr (onePointUnionPairIso G H a b) y)
      (gluingInr (onePointUnionPairIso G H a b) y') = H.dist y y' := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_onePointUnionPair_inr_inr]

/-- Exact finite distance from a left vertex to a right vertex in `onePointUnionPair G H a b` for
connected factors. -/
theorem dist_onePointUnionPair_inl_inr {G : SimpleGraph V} {H : SimpleGraph W} {a : V} {b : W}
    (hG : G.Connected) (hH : H.Connected) (x : V) (y : W) :
    (onePointUnionPair G H a b).dist
      (gluingInl (onePointUnionPairIso G H a b) x)
      (gluingInr (onePointUnionPairIso G H a b) y) = G.dist x a + H.dist b y := by
  have hX : (onePointUnionPair G H a b).Connected :=
    (connected_onePointUnionPair_iff G H a b).mpr ⟨hG, hH⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [(hX _ _).coe_dist_eq_edist, edist_onePointUnionPair_inl_inr, Nat.cast_add,
    (hG x a).coe_dist_eq_edist, (hH b y).coe_dist_eq_edist]

/-- Exact finite distance from a right vertex to a left vertex in `onePointUnionPair G H a b` for
connected factors. -/
theorem dist_onePointUnionPair_inr_inl {G : SimpleGraph V} {H : SimpleGraph W} {a : V} {b : W}
    (hG : G.Connected) (hH : H.Connected) (y : W) (x : V) :
    (onePointUnionPair G H a b).dist
      (gluingInr (onePointUnionPairIso G H a b) y)
      (gluingInl (onePointUnionPairIso G H a b) x) = H.dist y b + G.dist a x := by
  rw [dist_comm, dist_onePointUnionPair_inl_inr hG hH x y, add_comm, dist_comm (u := x),
    dist_comm (u := b)]

/-- The **bridge-path graph** `bridgePathGraph G r` on `Σ i : Fin d, V i`, obtained by taking the
disjoint union of `G i` and adding bridge edges between `⟨i, r i⟩` and `⟨j, r j⟩` whenever
`|i - j| = 1`. -/
@[expose] def bridgePathGraph {d : ℕ} {V : Fin d → Type*} (G : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) :
    SimpleGraph (Σ i, V i) where
  Adj p q :=
    (∃ h : p.1 = q.1, (G q.1).Adj (h ▸ p.2) q.2) ∨
      (((p.1 : ℕ) + 1 = (q.1 : ℕ) ∨ (q.1 : ℕ) + 1 = (p.1 : ℕ)) ∧ p.2 = r p.1 ∧ q.2 = r q.1)
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ (⟨h, hadj⟩ | ⟨hstep, hx, hy⟩)
    · dsimp at h; subst h; exact Or.inl ⟨rfl, hadj.symm⟩
    · exact Or.inr ⟨hstep.symm, hy, hx⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ (⟨_, hadj⟩ | ⟨hstep, _, _⟩)
    · exact (G i).loopless.irrefl x hadj
    · dsimp at hstep; omega⟩

@[simp, grind =] lemma bridgePathGraph_adj_mk_same {d : ℕ} {V : Fin d → Type*}
    (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) (i : Fin d) (x y : V i) :
    (bridgePathGraph G r).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (G i).Adj x y := by
  refine ⟨?_, fun hadj ↦ Or.inl ⟨rfl, hadj⟩⟩
  rintro (⟨_, hadj⟩ | ⟨hstep, _, _⟩)
  · exact hadj
  · dsimp at hstep; omega

@[simp, grind =] lemma bridgePathGraph_adj_mk_of_ne {d : ℕ} {V : Fin d → Type*}
    (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) {i j : Fin d} (hij : i ≠ j)
    (x : V i) (y : V j) : (bridgePathGraph G r).Adj ⟨i, x⟩ ⟨j, y⟩ ↔
      ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) ∧ x = r i ∧ y = r j := by
  refine ⟨?_, fun h ↦ Or.inr h⟩
  rintro (⟨h, _⟩ | h)
  · exact absurd h hij
  · exact h

/-- Homogeneous identification
`bridgePathGraph (fun _ ↦ G) (fun _ ↦ u) ≃g hierarchicalProd G {u} (pathGraph d)`
sending `⟨i, x⟩` to `(x, i)`. -/
@[expose] def bridgePathGraphHomogeneousIso {d : ℕ} (G : SimpleGraph V) (u : V) :
    bridgePathGraph (fun _ : Fin d ↦ G) (fun _ ↦ u) ≃g hierarchicalProd G {u} (pathGraph d) where
  toFun p := (p.2, p.1); invFun q := ⟨q.2, q.1⟩; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {p q} := by
    obtain ⟨i, x⟩ := p; obtain ⟨j, y⟩ := q
    by_cases hij : i = j
    · subst hij; simp
    · change (hierarchicalProd G {u} (pathGraph d)).Adj (x, i) (y, j) ↔
        (bridgePathGraph (fun _ : Fin d ↦ G) (fun _ ↦ u)).Adj ⟨i, x⟩ ⟨j, y⟩
      simp only [bridgePathGraph_adj_mk_of_ne _ _ hij, hierarchicalProd_adj, hij, and_false,
        or_false, Set.mem_singleton_iff,
        _root_.SimpleGraph.Iso.adj_iff_of_pathGraph _root_.SimpleGraph.Iso.refl,
        _root_.SimpleGraph.Iso.refl]
      exact ⟨fun ⟨hx, hu, hstep⟩ ↦ ⟨hstep, hu, hx ▸ hu⟩,
        fun ⟨hstep, hx, hy⟩ ↦ ⟨hx.trans hy.symm, hx, hstep⟩⟩

@[simp, grind =] lemma bridgePathGraphHomogeneousIso_apply {d : ℕ} (G : SimpleGraph V) (u : V)
    (p : Σ _ : Fin d, V) : bridgePathGraphHomogeneousIso G u p = (p.2, p.1) := rfl

@[simp, grind =] lemma bridgePathGraphHomogeneousIso_symm_apply {d : ℕ} (G : SimpleGraph V)
    (u : V) (q : V × Fin d) : (bridgePathGraphHomogeneousIso G u).symm q = ⟨q.2, q.1⟩ := rfl

end LinkSpliceBridge

/-! ### 4. Concrete Benchmarks -/

section Benchmarks

private lemma pathGraph3_dist_one_zero : (pathGraph 3).dist 1 0 = 1 :=
  dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inr rfl))

private lemma pathGraph3_dist_zero_two : (pathGraph 3).dist 0 2 = 2 := by
  have hed : (pathGraph 3).edist 0 2 = 2 := by
    refine edist_eq_two_iff.mpr ⟨by decide, ?_, ⟨1, ?_⟩⟩
    · simp [pathGraph_adj]
    · simp [mem_commonNeighbors, pathGraph_adj]
  simp [SimpleGraph.dist, hed]

private lemma pathGraph3_dist_one_two : (pathGraph 3).dist 1 2 = 1 :=
  dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl rfl))

private lemma pathGraph2_dist_zero_one : (pathGraph 2).dist 0 1 = 1 :=
  dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl rfl))

/-- Cross-layer distance benchmark on `hierarchicalProd (pathGraph 3) {0} (pathGraph 2)`:
reaching `(2, 1)` from `(1, 0)` requires passing through root `0`, giving distance `4`. -/
theorem dist_pathGraph_three_hierarchicalProd_two :
    (hierarchicalProd (pathGraph 3) ({0} : Set (Fin 3)) (pathGraph 2)).dist (1, 0) (2, 1) = 4 := by
  rw [dist_hierarchicalProd (connected_pathGraph_add_one 2) (connected_pathGraph_add_one 1)
    ⟨0, rfl⟩]
  simp [Connected.distThrough_singleton, pathGraph3_dist_one_zero,
    pathGraph3_dist_zero_two, pathGraph2_dist_zero_one]

/-- Same-layer distance benchmark on `hierarchicalProd (pathGraph 3) {0} (pathGraph 2)`:
within layer `0`, `(1, 0)` and `(2, 0)` are adjacent, giving distance `1`. -/
theorem dist_pathGraph_three_hierarchicalProd_same_snd :
    (hierarchicalProd (pathGraph 3) ({0} : Set (Fin 3)) (pathGraph 2)).dist (1, 0) (2, 0) = 1 := by
  rw [dist_hierarchicalProd (connected_pathGraph_add_one 2) (connected_pathGraph_add_one 1)
    ⟨0, rfl⟩]
  simp [pathGraph3_dist_one_two]

/-- Link-product distance benchmark between `pathGraph 3` (at `2`) and `pathGraph 2` (at `0`):
`(0, inl)` to `(1, inr)` has distance `dist 0 2 + 1 + dist 0 1 = 4`. -/
theorem dist_pathGraph_three_linkProd_two :
    (linkProd (pathGraph 3) (pathGraph 2) 2 0).dist (.inl 0) (.inr 1) = 4 := by
  rw [dist_linkProd_inl_inr (connected_pathGraph_add_one 2) (connected_pathGraph_add_one 1),
    pathGraph3_dist_zero_two, pathGraph2_dist_zero_one]

/-- Splice (`onePointUnionPair`) distance benchmark between `pathGraph 3` (at `2`) and
`pathGraph 2` (at `0`): `(0, inl)` to `(1, inr)` has distance `dist 0 2 + dist 0 1 = 3`. -/
theorem dist_pathGraph_three_onePointUnionPair_two :
    ((pathGraph 3).onePointUnionPair (pathGraph 2) 2 0).dist
      (gluingInl ((pathGraph 3).onePointUnionPairIso (pathGraph 2) 2 0) 0)
      (gluingInr ((pathGraph 3).onePointUnionPairIso (pathGraph 2) 2 0) 1) = 3 := by
  rw [dist_onePointUnionPair_inl_inr (connected_pathGraph_add_one 2)
    (connected_pathGraph_add_one 1), pathGraph3_dist_zero_two, pathGraph2_dist_zero_one]

end Benchmarks

end PaperLib.SimpleGraph
