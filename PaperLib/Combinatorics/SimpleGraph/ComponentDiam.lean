module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Component Diameter of Simple Graphs

This module defines the extended component diameter `SimpleGraph.componentEdiam` (`ℕ∞`-valued) and
the integer-valued component diameter `SimpleGraph.componentDiam` (`ℕ`-valued) of an arbitrary
simple graph `G : SimpleGraph V` as the supremum of the diameters of the induced graphs on the
connected components of `G`.

Whereas `SimpleGraph.ediam` takes the value `⊤` (and `SimpleGraph.diam` collapses to the junk value
`0`) whenever `G` has at least two connected components, `G.componentEdiam` measures the worst-case
shortest-walk distance among all pairs of vertices in the same connected component, remaining
finite on every graph over a finite vertex type.

## Main declarations

* `ConnectedComponent.toSimpleGraph_edist_eq`, `ConnectedComponent.toSimpleGraph_dist_eq`:
  shortest-path distances in `c.toSimpleGraph` agree with those in `G`.
* `SimpleGraph.componentEdiam`, `SimpleGraph.componentEdiam_def`,
  `ConnectedComponent.ediam_toSimpleGraph_le_componentEdiam`: extended component diameter in `ℕ∞`.
* `SimpleGraph.componentEdiam_le_iff`, `SimpleGraph.edist_le_componentEdiam_of_reachable`,
  `SimpleGraph.componentEdiam_le_ediam`: characterization via reachable vertex pairs and comparison
  with `SimpleGraph.ediam`.
* `SimpleGraph.componentEdiam_eq_ediam_of_preconnected`,
  `SimpleGraph.componentEdiam_eq_ediam_of_connected`,
  `SimpleGraph.componentDiam_eq_diam_of_preconnected`,
  `SimpleGraph.componentDiam_eq_diam_of_connected`: agreement with `ediam` and `diam` on
  preconnected and connected graphs.
* `SimpleGraph.componentEdiam_eq_zero_iff`, `SimpleGraph.componentEdiam_bot`,
  `SimpleGraph.componentEdiam_top`, `SimpleGraph.componentEdiam_le_one_iff`: exact evaluations on
  edgeless and complete graphs and the cluster-graph characterization of `componentEdiam ≤ 1`.
* `SimpleGraph.componentDiam`, `SimpleGraph.componentDiam_def`,
  `SimpleGraph.natCast_componentDiam_eq_componentEdiam_iff`, `SimpleGraph.componentDiam_bot`,
  `SimpleGraph.componentDiam_top`: `ℕ`-valued component diameter and basic evaluations.
* `SimpleGraph.componentEdiam_ne_top_of_finite`,
  `SimpleGraph.natCast_componentDiam_eq_componentEdiam_of_finite`,
  `SimpleGraph.componentDiam_le_iff_of_finite`,
  `SimpleGraph.componentDiam_le_iff_dist_of_finite`,
  `SimpleGraph.dist_le_componentDiam_of_finite`,
  `SimpleGraph.le_componentDiam_of_reachable_edist_of_finite`,
  `SimpleGraph.componentDiam_eq_zero_iff_of_finite`,
  `SimpleGraph.exists_reachable_dist_eq_componentDiam_of_finite`: finiteness, order
  characterizations, lower-bound criteria, and attainment on finite vertex types.
* `SimpleGraph.Iso.componentEdiam_eq`, `SimpleGraph.Iso.componentDiam_eq`: graph isomorphism
  invariance.
* `SimpleGraph.reachable_sum_inl_iff`, `SimpleGraph.reachable_sum_inr_iff`,
  `SimpleGraph.edist_sum_inl`, `SimpleGraph.edist_sum_inr`, `SimpleGraph.edist_sum_inl_inr`,
  `SimpleGraph.edist_sum_inr_inl`, `SimpleGraph.componentEdiam_sum`,
  `SimpleGraph.componentDiam_sum`: metric and component-diameter formulas on disjoint graph sums
  `G ⊕g H`.
* `SimpleGraph.exists_connected_nat_componentEdiam_eq_top`: infinite-domain sharpness witness
  showing that finiteness cannot be omitted from the finite-domain results.
-/

public section

namespace SimpleGraph

/-! ### 1. Induced Metric on Connected Components -/

section ComponentMetric

variable {V : Type*}

private lemma walk_toSimpleGraph_edist_le {G : SimpleGraph V} (c : G.ConnectedComponent)
    {x y : V} (p : G.Walk x y) (hx : x ∈ c) (hy : y ∈ c) :
    c.toSimpleGraph.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x w y hadj q ih =>
    have hw : w ∈ c := c.mem_supp_of_adj_mem_supp hx hadj
    have hadj' : c.toSimpleGraph.Adj ⟨x, hx⟩ ⟨w, hw⟩ := (c.toSimpleGraph_adj hx hw).mpr hadj
    calc c.toSimpleGraph.edist ⟨x, hx⟩ ⟨y, hy⟩
        ≤ c.toSimpleGraph.edist ⟨x, hx⟩ ⟨w, hw⟩ + c.toSimpleGraph.edist ⟨w, hw⟩ ⟨y, hy⟩ :=
          c.toSimpleGraph.edist_triangle
      _ ≤ 1 + q.length := add_le_add (edist_eq_one_iff_adj.mpr hadj').le (ih hw hy)
      _ = (Walk.cons hadj q).length := by simp [add_comm]

/-- Extended shortest-path distance in the induced graph `c.toSimpleGraph` on a connected component
`c` of `G` agrees with extended shortest-path distance in `G`. -/
theorem ConnectedComponent.toSimpleGraph_edist_eq {G : SimpleGraph V}
    (c : G.ConnectedComponent) (u v : c) :
    c.toSimpleGraph.edist u v = G.edist u.1 v.1 := by
  refine le_antisymm ?_ (c.toSimpleGraph_hom.edist_le u v)
  obtain ⟨p, hp⟩ := (c.reachable_of_mem_supp u.2 v.2).exists_walk_length_eq_edist
  exact hp ▸ walk_toSimpleGraph_edist_le c p u.2 v.2

/-- Integer-valued shortest-path distance in the induced graph `c.toSimpleGraph` on a connected
component `c` of `G` agrees with shortest-path distance in `G`. -/
theorem ConnectedComponent.toSimpleGraph_dist_eq {G : SimpleGraph V}
    (c : G.ConnectedComponent) (u v : c) :
    c.toSimpleGraph.dist u v = G.dist u.1 v.1 := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [(c.reachable_toSimpleGraph u.2 v.2).coe_dist_eq_edist, c.toSimpleGraph_edist_eq,
    (c.reachable_of_mem_supp u.2 v.2).coe_dist_eq_edist]

end ComponentMetric

/-! ### 2. Component Extended Diameter and Component Diameter -/

section ComponentDiam

variable {V : Type*}

/-- The **component extended diameter** of a simple graph `G` is the supremum in `ℕ∞` of the
extended diameters of the induced graphs `c.toSimpleGraph` across all connected components `c` of
`G`. -/
noncomputable def componentEdiam (G : SimpleGraph V) : ℕ∞ :=
  ⨆ c : G.ConnectedComponent, c.toSimpleGraph.ediam

/-- The **component diameter** of a simple graph `G` is the `ℕ`-valued truncation
`G.componentEdiam.toNat` of `G.componentEdiam` (taking value `0` when `G.componentEdiam = ⊤` or
when `G` has no edges). -/
noncomputable def componentDiam (G : SimpleGraph V) : ℕ :=
  G.componentEdiam.toNat

/-- Definitional expansion of `SimpleGraph.componentEdiam`. -/
theorem componentEdiam_def (G : SimpleGraph V) :
    G.componentEdiam = ⨆ c : G.ConnectedComponent, c.toSimpleGraph.ediam := by
  rfl

/-- Definitional expansion of `SimpleGraph.componentDiam`. -/
theorem componentDiam_def (G : SimpleGraph V) :
    G.componentDiam = G.componentEdiam.toNat := by
  rfl

/-- Every connected component `c` of `G` has induced extended diameter at most
`G.componentEdiam`. -/
theorem ConnectedComponent.ediam_toSimpleGraph_le_componentEdiam {G : SimpleGraph V}
    (c : G.ConnectedComponent) :
    c.toSimpleGraph.ediam ≤ G.componentEdiam :=
  le_iSup (fun d : G.ConnectedComponent ↦ d.toSimpleGraph.ediam) c

/-- `G.componentEdiam ≤ k` holds if and only if every pair of mutually reachable vertices in `G`
has extended distance at most `k`. -/
theorem componentEdiam_le_iff {G : SimpleGraph V} {k : ℕ∞} :
    G.componentEdiam ≤ k ↔ ∀ u v, G.Reachable u v → G.edist u v ≤ k := by
  rw [componentEdiam_def, iSup_le_iff]
  simp_rw [ediam_le_iff, ConnectedComponent.toSimpleGraph_edist_eq]
  constructor
  · intro h u v hreach
    let c := G.connectedComponentMk u
    have hu : u ∈ c := ConnectedComponent.connectedComponentMk_mem
    have hv : v ∈ c := ConnectedComponent.eq.mpr hreach.symm
    exact h c ⟨u, hu⟩ ⟨v, hv⟩
  · intro h c u v
    exact h u.1 v.1 (c.reachable_of_mem_supp u.2 v.2)

/-- Any two vertices connected by a walk in `G` have extended distance at most
`G.componentEdiam`. -/
theorem edist_le_componentEdiam_of_reachable {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) :
    G.edist u v ≤ G.componentEdiam :=
  componentEdiam_le_iff.mp le_rfl u v h

/-- For every simple graph `G`, `G.componentEdiam` is at most `G.ediam`. -/
theorem componentEdiam_le_ediam (G : SimpleGraph V) :
    G.componentEdiam ≤ G.ediam :=
  componentEdiam_le_iff.mpr fun _ _ _ ↦ edist_le_ediam

/-- On a preconnected graph, `componentEdiam` agrees with `ediam`. -/
theorem componentEdiam_eq_ediam_of_preconnected {G : SimpleGraph V} (hG : G.Preconnected) :
    G.componentEdiam = G.ediam :=
  le_antisymm G.componentEdiam_le_ediam
    (ediam_le_of_edist_le fun u v ↦ edist_le_componentEdiam_of_reachable (hG u v))

/-- On a connected graph, `componentEdiam` agrees with `ediam`. -/
theorem componentEdiam_eq_ediam_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    G.componentEdiam = G.ediam :=
  componentEdiam_eq_ediam_of_preconnected hG.preconnected

/-- `(G.componentDiam : ℕ∞) = G.componentEdiam` holds if and only if `G.componentEdiam ≠ ⊤`. -/
theorem natCast_componentDiam_eq_componentEdiam_iff {G : SimpleGraph V} :
    (G.componentDiam : ℕ∞) = G.componentEdiam ↔ G.componentEdiam ≠ ⊤ :=
  ENat.natCast_toNat_eq_self

/-- On a preconnected graph, `componentDiam` agrees with `diam`. -/
theorem componentDiam_eq_diam_of_preconnected {G : SimpleGraph V} (hG : G.Preconnected) :
    G.componentDiam = G.diam := by
  rw [componentDiam_def, componentEdiam_eq_ediam_of_preconnected hG, G.diam_def, ← G.ediam_def]

/-- On a connected graph, `componentDiam` agrees with `diam`. -/
theorem componentDiam_eq_diam_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    G.componentDiam = G.diam :=
  componentDiam_eq_diam_of_preconnected hG.preconnected

/-- A simple graph has component extended diameter `0` if and only if it is edgeless (`G = ⊥`). -/
@[simp, grind =]
theorem componentEdiam_eq_zero_iff {G : SimpleGraph V} :
    G.componentEdiam = 0 ↔ G = ⊥ := by
  rw [← nonpos_iff_eq_zero, componentEdiam_le_iff]
  constructor
  · intro h
    ext u v
    simp only [bot_adj]
    exact ⟨fun huv ↦ huv.ne (edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (h u v huv.reachable))),
      False.elim⟩
  · rintro rfl u v hr
    rcases reachable_bot.mp hr with rfl
    simp

/-- The edgeless graph `⊥` on any vertex type has component extended diameter `0`. -/
@[simp, grind =]
theorem componentEdiam_bot : (⊥ : SimpleGraph V).componentEdiam = 0 :=
  componentEdiam_eq_zero_iff.mpr rfl

/-- The edgeless graph `⊥` on any vertex type has component diameter `0`. -/
@[simp, grind =]
theorem componentDiam_bot : (⊥ : SimpleGraph V).componentDiam = 0 := by
  rw [componentDiam_def, componentEdiam_bot, ENat.toNat_zero]

/-- On a nontrivial vertex type, the complete graph `⊤` has component extended diameter `1`. -/
@[simp, grind =]
theorem componentEdiam_top [Nontrivial V] : (⊤ : SimpleGraph V).componentEdiam = 1 := by
  rw [componentEdiam_eq_ediam_of_connected connected_top, ediam_top]

/-- On a nontrivial vertex type, the complete graph `⊤` has component diameter `1`. -/
@[simp, grind =]
theorem componentDiam_top [Nontrivial V] : (⊤ : SimpleGraph V).componentDiam = 1 := by
  rw [componentDiam_def, componentEdiam_top, ENat.toNat_one]

private lemma adj_or_eq_of_walk_trans {G : SimpleGraph V}
    (htrans : ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z)
    {u v : V} (p : G.Walk u v) : G.Adj u v ∨ u = v := by
  induction p with
  | nil => exact Or.inr rfl
  | @cons u w v hadj q ih =>
    rcases ih with hwv | rfl
    · rcases eq_or_ne u v with rfl | hne
      · exact Or.inr rfl
      · exact Or.inl (htrans hadj hwv hne)
    · exact Or.inl hadj

/-- A simple graph satisfies `G.componentEdiam ≤ 1` if and only if every `2`-walk between distinct
vertices is closed by an edge (that is, `G` is a cluster graph / disjoint union of cliques). -/
theorem componentEdiam_le_one_iff {G : SimpleGraph V} :
    G.componentEdiam ≤ 1 ↔ ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
  rw [componentEdiam_le_iff]
  constructor
  · intro h u v w huv hvw huw
    have hle : G.edist u w ≤ 1 := h u w (huv.reachable.trans hvw.reachable)
    exact (edist_le_one_iff_adj_or_eq.mp hle).resolve_right huw
  · intro htrans u v ⟨p⟩
    exact edist_le_one_iff_adj_or_eq.mpr (adj_or_eq_of_walk_trans htrans p)

end ComponentDiam

/-! ### 3. Finiteness and Order Characterizations on Finite Vertex Types -/

section FiniteComponentDiam

variable {V : Type*}

/-- On a finite vertex type, `G.componentEdiam` is always finite (`≠ ⊤`), even when `G` is
disconnected or empty. -/
theorem componentEdiam_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    G.componentEdiam ≠ ⊤ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [componentEdiam_def]
  · obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
      (f := fun c : G.ConnectedComponent ↦ c.toSimpleGraph.ediam)
    have hconn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
    have : Nonempty c := hconn.nonempty
    rw [componentEdiam_def, ← hc]
    exact connected_iff_ediam_ne_top.mp hconn

/-- On a finite vertex type, `(G.componentDiam : ℕ∞)` equals `G.componentEdiam`. -/
@[simp, grind =]
theorem natCast_componentDiam_eq_componentEdiam_of_finite [Finite V] (G : SimpleGraph V) :
    (G.componentDiam : ℕ∞) = G.componentEdiam :=
  ENat.natCast_toNat G.componentEdiam_ne_top_of_finite

/-- On a finite vertex type, `G.componentDiam ≤ k` holds if and only if every pair of mutually
reachable vertices in `G` has extended distance at most `k`. -/
theorem componentDiam_le_iff_of_finite [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.componentDiam ≤ k ↔ ∀ u v, G.Reachable u v → G.edist u v ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), G.natCast_componentDiam_eq_componentEdiam_of_finite,
    componentEdiam_le_iff]

/-- On a finite vertex type, every pair of vertices satisfies `G.dist u v ≤ G.componentDiam`. -/
theorem dist_le_componentDiam_of_finite [Finite V] {G : SimpleGraph V} (u v : V) :
    G.dist u v ≤ G.componentDiam := by
  by_cases hr : G.Reachable u v
  · rw [← Nat.cast_le (α := ℕ∞), hr.coe_dist_eq_edist,
      G.natCast_componentDiam_eq_componentEdiam_of_finite]
    exact edist_le_componentEdiam_of_reachable hr
  · rw [dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr)]
    exact Nat.zero_le _

/-- On a finite vertex type, `G.componentDiam ≤ k` holds if and only if `G.dist u v ≤ k` for all
vertices `u, v : V`. -/
theorem componentDiam_le_iff_dist_of_finite [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.componentDiam ≤ k ↔ ∀ u v, G.dist u v ≤ k := by
  rw [componentDiam_le_iff_of_finite]
  refine ⟨fun h u v ↦ ?_, fun h u v hr ↦ ?_⟩
  · by_cases hr : G.Reachable u v
    · exact (Nat.cast_le (α := ℕ∞)).mp (hr.coe_dist_eq_edist.trans_le (h u v hr))
    · rw [dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr)]
      exact Nat.zero_le _
  · rw [← hr.coe_dist_eq_edist]
    exact Nat.cast_le.mpr (h u v)

/-- Lower-bound criterion for `componentDiam` on a finite vertex type: if `u` and `v` are mutually
reachable in `G` and `(k : ℕ∞) ≤ G.edist u v`, then `k ≤ G.componentDiam`. -/
theorem le_componentDiam_of_reachable_edist_of_finite [Finite V] {G : SimpleGraph V}
    {u v : V} {k : ℕ} (hr : G.Reachable u v) (hk : (k : ℕ∞) ≤ G.edist u v) :
    k ≤ G.componentDiam := by
  rw [← Nat.cast_le (α := ℕ∞), G.natCast_componentDiam_eq_componentEdiam_of_finite]
  exact hk.trans (edist_le_componentEdiam_of_reachable hr)

/-- On a finite vertex type, `G.componentDiam = 0` holds if and only if `G` is edgeless
(`G = ⊥`). -/
@[simp, grind =]
theorem componentDiam_eq_zero_iff_of_finite [Finite V] {G : SimpleGraph V} :
    G.componentDiam = 0 ↔ G = ⊥ := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), G.natCast_componentDiam_eq_componentEdiam_of_finite,
    componentEdiam_eq_zero_iff]

/-- On a nonempty finite vertex type, `G.componentDiam` is attained as `G.dist u v` for some pair
of mutually reachable vertices `u, v : V`. -/
theorem exists_reachable_dist_eq_componentDiam_of_finite [Nonempty V] [Finite V]
    (G : SimpleGraph V) :
    ∃ u v : V, G.Reachable u v ∧ G.dist u v = G.componentDiam := by
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : G.ConnectedComponent ↦ c.toSimpleGraph.ediam)
  have : Nonempty c := c.connected_toSimpleGraph.nonempty
  obtain ⟨u, v, huv⟩ := c.toSimpleGraph.exists_edist_eq_ediam_of_finite
  have hr : G.Reachable u.1 v.1 := c.reachable_of_mem_supp u.2 v.2
  refine ⟨u.1, v.1, hr, Nat.cast_injective (R := ℕ∞) ?_⟩
  rw [hr.coe_dist_eq_edist, G.natCast_componentDiam_eq_componentEdiam_of_finite,
    componentEdiam_def, ← hc, ← huv, c.toSimpleGraph_edist_eq]

end FiniteComponentDiam

/-! ### 4. Graph Isomorphism Invariance and Disjoint Sums -/

section IsoAndSum

variable {V W : Type*}

/-- Graph isomorphisms preserve `SimpleGraph.componentEdiam`. -/
theorem Iso.componentEdiam_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.componentEdiam = H.componentEdiam := by
  refine le_antisymm ?_ ?_
  · refine componentEdiam_le_iff.mpr fun u v hr ↦ ?_
    rw [← φ.edist_eq u v]
    exact edist_le_componentEdiam_of_reachable (φ.reachable_iff.mpr hr)
  · refine componentEdiam_le_iff.mpr fun u v hr ↦ ?_
    rw [← φ.symm.edist_eq u v]
    exact edist_le_componentEdiam_of_reachable (φ.symm.reachable_iff.mpr hr)

/-- Graph isomorphisms preserve `SimpleGraph.componentDiam`. -/
theorem Iso.componentDiam_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.componentDiam = H.componentDiam := by
  rw [componentDiam_def, componentDiam_def, φ.componentEdiam_eq]

private lemma exists_walk_of_walk_sum_inl {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ W} (p : (G ⊕g H).Walk x y) :
    ∀ {u₁ u₂ : V}, x = .inl u₁ → y = .inl u₂ → ∃ q : G.Walk u₁ u₂, q.length = p.length := by
  induction p with
  | nil =>
    intro u₁ u₂ hx hy
    cases hx.symm.trans hy
    exact ⟨Walk.nil, rfl⟩
  | @cons x z y hadj p' ih =>
    intro u₁ u₂ hx hy
    subst hx
    rcases z with u' | w'
    · obtain ⟨q', hq'⟩ := ih rfl hy
      exact ⟨Walk.cons (sum_adj_inl.mp hadj) q', by simp [hq']⟩
    · exact (not_adj_sum_inl_inr u₁ w' hadj).elim

/-- Two left-summand vertices are reachable in `G ⊕g H` if and only if they are reachable in `G`. -/
theorem reachable_sum_inl_iff {G : SimpleGraph V} {H : SimpleGraph W} {u₁ u₂ : V} :
    (G ⊕g H).Reachable (.inl u₁) (.inl u₂) ↔ G.Reachable u₁ u₂ :=
  ⟨fun ⟨p⟩ ↦ let ⟨q, _⟩ := exists_walk_of_walk_sum_inl p rfl rfl; ⟨q⟩,
    fun hr ↦ hr.map Embedding.sumInl.toHom⟩

/-- Two right-summand vertices are reachable in `G ⊕g H` if and only if they are reachable in
`H`. -/
theorem reachable_sum_inr_iff {G : SimpleGraph V} {H : SimpleGraph W} {w₁ w₂ : W} :
    (G ⊕g H).Reachable (.inr w₁) (.inr w₂) ↔ H.Reachable w₁ w₂ := by
  rw [← (Iso.sumComm (G := G) (H := H)).reachable_iff]
  exact reachable_sum_inl_iff

/-- Extended distance in `G ⊕g H` between left-summand vertices agrees with extended distance in
`G`. -/
theorem edist_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (u₁ u₂ : V) :
    (G ⊕g H).edist (.inl u₁) (.inl u₂) = G.edist u₁ u₂ := by
  refine le_antisymm (Embedding.sumInl.toHom.edist_le u₁ u₂) ?_
  by_cases hr : (G ⊕g H).Reachable (.inl u₁) (.inl u₂)
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    obtain ⟨q, hq⟩ := exists_walk_of_walk_sum_inl p rfl rfl
    exact hp ▸ hq ▸ q.edist_le
  · rw [edist_eq_top_of_not_reachable hr]
    exact le_top

/-- Extended distance in `G ⊕g H` between right-summand vertices agrees with extended distance in
`H`. -/
theorem edist_sum_inr (G : SimpleGraph V) (H : SimpleGraph W) (w₁ w₂ : W) :
    (G ⊕g H).edist (.inr w₁) (.inr w₂) = H.edist w₁ w₂ := by
  rw [← (Iso.sumComm (G := G) (H := H)).edist_eq (.inr w₁) (.inr w₂)]
  exact edist_sum_inl H G w₁ w₂

/-- Extended distance in `G ⊕g H` between a left vertex and a right vertex is `⊤`. -/
theorem edist_sum_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :
    (G ⊕g H).edist (.inl u) (.inr w) = ⊤ :=
  edist_eq_top_of_not_reachable (not_reachable_sum_inl_inr u w)

/-- Extended distance in `G ⊕g H` between a right vertex and a left vertex is `⊤`. -/
theorem edist_sum_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (w : W) (u : V) :
    (G ⊕g H).edist (.inr w) (.inl u) = ⊤ := by
  rw [edist_comm, edist_sum_inl_inr]

/-- The component extended diameter of a disjoint sum `G ⊕g H` is the supremum of the component
extended diameters of `G` and `H`. -/
@[simp, grind =]
theorem componentEdiam_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).componentEdiam = G.componentEdiam ⊔ H.componentEdiam := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · refine componentEdiam_le_iff.mpr fun x y hr ↦ ?_
    rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · rw [edist_sum_inl]
      exact (edist_le_componentEdiam_of_reachable (reachable_sum_inl_iff.mp hr)).trans le_sup_left
    · exact (not_reachable_sum_inl_inr u₁ w₂ hr).elim
    · exact (not_reachable_sum_inl_inr u₂ w₁ hr.symm).elim
    · rw [edist_sum_inr]
      exact (edist_le_componentEdiam_of_reachable (reachable_sum_inr_iff.mp hr)).trans le_sup_right
  · refine componentEdiam_le_iff.mpr fun u₁ u₂ hr ↦ ?_
    rw [← edist_sum_inl G H]
    exact edist_le_componentEdiam_of_reachable (reachable_sum_inl_iff.mpr hr)
  · refine componentEdiam_le_iff.mpr fun w₁ w₂ hr ↦ ?_
    rw [← edist_sum_inr G H]
    exact edist_le_componentEdiam_of_reachable (reachable_sum_inr_iff.mpr hr)

/-- On finite vertex types, the component diameter of a disjoint sum `G ⊕g H` is the maximum of the
component diameters of `G` and `H`. -/
@[simp, grind =]
theorem componentDiam_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).componentDiam = max G.componentDiam H.componentDiam := by
  rw [componentDiam_def, componentEdiam_sum,
    ← G.natCast_componentDiam_eq_componentEdiam_of_finite,
    ← H.natCast_componentDiam_eq_componentEdiam_of_finite]
  rcases le_total G.componentDiam H.componentDiam with h | h
  · rw [sup_of_le_right (Nat.cast_le.mpr h), max_eq_right h, ENat.toNat_natCast]
  · rw [sup_of_le_left (Nat.cast_le.mpr h), max_eq_left h, ENat.toNat_natCast]

end IsoAndSum

/-! ### 5. Infinite-Domain Sharpness Witness -/

section Witnesses

private lemma walk_fromRel_succ_le {x y : ℕ}
    (p : (SimpleGraph.fromRel fun m n : ℕ ↦ m + 1 = n).Walk x y) :
    y ≤ x + p.length := by
  induction p with
  | nil => omega
  | @cons x z y hadj q ih =>
    have hxz : z ≤ x + 1 := by
      rcases (fromRel_adj _ _ _).mp hadj with ⟨-, h1 | h2⟩ <;> omega
    have hzy : y ≤ z + q.length := ih
    simp only [Walk.length_cons]
    omega

/-- Infinite-domain sharpness witness: there exists a connected graph `G : SimpleGraph ℕ` with
`G.componentEdiam = ⊤` and `G.componentDiam = 0` such that
`(G ⊕g (⊤ : SimpleGraph (Fin 2))).componentDiam ≠ max G.componentDiam (⊤ : ...).componentDiam`,
showing that finiteness cannot be omitted in `componentEdiam_ne_top_of_finite`,
`natCast_componentDiam_eq_componentEdiam_of_finite`, or `componentDiam_sum`. -/
theorem exists_connected_nat_componentEdiam_eq_top :
    ∃ G : SimpleGraph ℕ, G.Connected ∧ G.componentEdiam = ⊤ ∧ G.componentDiam = 0 ∧
      (G ⊕g (⊤ : SimpleGraph (Fin 2))).componentDiam ≠
        max G.componentDiam (⊤ : SimpleGraph (Fin 2)).componentDiam := by
  let G : SimpleGraph ℕ := SimpleGraph.fromRel fun m n : ℕ ↦ m + 1 = n
  have hadj_succ : ∀ n : ℕ, G.Adj n (n + 1) := fun n ↦
    (fromRel_adj _ _ _).mpr ⟨by omega, Or.inl rfl⟩
  have hreach : ∀ n : ℕ, G.Reachable 0 n := by
    intro n
    induction n with
    | zero => exact Reachable.rfl
    | succ n ih => exact ih.trans (hadj_succ n).reachable
  have hconn : G.Connected := (G.connected_iff_exists_forall_reachable).mpr ⟨0, hreach⟩
  have hediam_top : G.ediam = ⊤ := by
    rw [ediam_eq_top]
    intro b hb
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb.ne
    refine ⟨0, n + 1, ?_⟩
    obtain ⟨p, hp⟩ := (hreach (n + 1)).exists_walk_length_eq_edist
    have hlen : n + 1 ≤ p.length := by
      have := walk_fromRel_succ_le p
      omega
    rw [← hp]
    exact Nat.cast_lt.mpr (by omega)
  have hcediam : G.componentEdiam = ⊤ := by
    rw [componentEdiam_eq_ediam_of_connected hconn, hediam_top]
  have hcdiam : G.componentDiam = 0 := by
    rw [componentDiam_def, hcediam, ENat.toNat_top]
  have hsum_cdiam : (G ⊕g (⊤ : SimpleGraph (Fin 2))).componentDiam = 0 := by
    rw [componentDiam_def, componentEdiam_sum, hcediam, top_sup_eq, ENat.toNat_top]
  refine ⟨G, hconn, hcediam, hcdiam, ?_⟩
  rw [hsum_cdiam, hcdiam, componentDiam_top]
  decide

end Witnesses

end SimpleGraph
