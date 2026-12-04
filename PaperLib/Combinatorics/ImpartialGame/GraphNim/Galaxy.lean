module

public import PaperLib.Combinatorics.ImpartialGame.GraphNim.Basic
public import PaperLib.Combinatorics.ImpartialGame.GraphNim.Nim
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.BigOperators.Fin

/-!
# Galaxy Graphs and the Galaxy Reduction Theorem for Graph Nim

This module formalizes **galaxy graphs** on Mathlib's `SimpleGraph V` and proves the **Galaxy
Reduction Theorem** reducing Graph Nim on any finite galaxy graph to classical multi-pile Nim
on its connected components:

1. **Galaxy graphs (`SimpleGraph.IsGalaxy`)**:
   A simple graph is a galaxy graph if every connected component `c : G.ConnectedComponent` induces
   a star graph (`∃ u : c, c.toSimpleGraph = SimpleGraph.starGraph u`). We establish the
   center-incidence characterization (`SimpleGraph.isGalaxy_iff_forall_center`,
   `SimpleGraph.isGalaxy_iff_exists_center_adj_iff`), the local degree-1-endpoint equivalence
   (`SimpleGraph.isGalaxy_iff_forall_adj`), isomorphism invariance (`SimpleGraph.Iso.isGalaxy_iff`),
   and closure under star graphs, empty graphs, and maximum-degree-1 graphs.
2. **Component weights and Galaxy Reduction (`SimpleGraph.componentWeight`)**:
   Grouping edges by `SimpleGraph.edgeComponent` defines the component-sum pile configuration
   `G.componentWeight w : G.ConnectedComponent → ℕ`. Using
   `Digraph.isPPosition_iff_of_bisimulation`, we prove
   `SimpleGraph.IsGalaxy.isGraphNimLosing_iff_nim`, its nim-sum and binary-balance
   equivalences, reduction to an injective family of edge-covering components, and the
   three-component `Fin 3` winning criterion
   (`SimpleGraph.IsGalaxy.isGraphNimWinning_of_three_components_sum_lt`).
3. **Concrete benchmarks**:
   `SimpleGraph.isGalaxy_starGraph_fin_three`, `SimpleGraph.not_isGalaxy_top_fin_three`, and
   Graph Nim witnesses on stars and disjoint-edge galaxies (`Fin 4`).

## Main declarations

- `SimpleGraph.IsGalaxy`, `SimpleGraph.isGalaxy_def`, `SimpleGraph.isGalaxy_iff`,
  `SimpleGraph.isGalaxy_iff_forall_center`, `SimpleGraph.isGalaxy_iff_exists_center_adj_iff`,
  `SimpleGraph.isGalaxy_iff_forall_adj`, `SimpleGraph.Iso.isGalaxy_iff`,
  `SimpleGraph.isGalaxy_starGraph`, `SimpleGraph.isGalaxy_bot`, `SimpleGraph.isGalaxy_of_adj_unique`
- `SimpleGraph.not_reachable_of_closed`, `SimpleGraph.edgeComponent`,
  `SimpleGraph.edgeComponent_def`, `SimpleGraph.edgeComponent_mk`, `SimpleGraph.mem_edgeComponent`,
  `SimpleGraph.componentWeight`, `SimpleGraph.componentWeight_def`,
  `SimpleGraph.componentWeight_eq_sum_filter`, `SimpleGraph.componentWeight_eq_zero_of_forall_ne`,
  `SimpleGraph.componentWeight_eq_sum_of_mem`
- `SimpleGraph.IsGalaxy.isGraphNimLosing_iff_nim`,
  `SimpleGraph.IsGalaxy.isGraphNimWinning_iff_nim`,
  `SimpleGraph.IsGalaxy.isGraphNimLosing_iff_nimSum_eq_zero`,
  `SimpleGraph.IsGalaxy.isGraphNimWinning_iff_nimSum_ne_zero`,
  `SimpleGraph.IsGalaxy.isGraphNimLosing_iff_isBalanced`,
  `SimpleGraph.IsGalaxy.isGraphNimLosing_iff_nimSum_eq_zero_of_inj`,
  `SimpleGraph.IsGalaxy.isGraphNimWinning_iff_nimSum_ne_zero_of_inj`,
  `SimpleGraph.IsGalaxy.isGraphNimWinning_of_three_components_sum_lt`
- `SimpleGraph.isGalaxy_starGraph_fin_three`, `SimpleGraph.not_isGalaxy_top_fin_three`,
  `SimpleGraph.exists_starGraph_fin_four_graphNim_witness`,
  `SimpleGraph.exists_twoEdge_galaxy_fin_four_graphNim_witness`
-/

@[expose] public section

namespace SimpleGraph

section GalaxyDef

variable {V : Type*}

/-- A simple graph `G` is a **galaxy graph** if every connected component of `G` induces a star
graph `SimpleGraph.starGraph u`. -/
def IsGalaxy (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, ∃ u : c, c.toSimpleGraph = starGraph u

/-- Definitional unfolding of `SimpleGraph.IsGalaxy`. -/
lemma isGalaxy_def (G : SimpleGraph V) :
    G.IsGalaxy = ∀ c : G.ConnectedComponent, ∃ u : c, c.toSimpleGraph = starGraph u := rfl

/-- Characterization of `SimpleGraph.IsGalaxy`. -/
@[simp, grind =] theorem isGalaxy_iff {G : SimpleGraph V} :
    G.IsGalaxy ↔ ∀ c : G.ConnectedComponent, ∃ u : c, c.toSimpleGraph = starGraph u := .rfl

/-- A simple graph is a galaxy graph if and only if each connected component `c` has a center vertex
`u ∈ c` incident to every edge touching `c`. -/
theorem isGalaxy_iff_forall_center {G : SimpleGraph V} :
    G.IsGalaxy ↔
      ∀ c : G.ConnectedComponent, ∃ u ∈ c, ∀ ⦃x y : V⦄, x ∈ c → G.Adj x y → x = u ∨ y = u := by
  constructor
  · intro hG c
    obtain ⟨⟨u, hu⟩, hstar⟩ := hG c
    refine ⟨u, hu, fun x y hx hadj ↦ ?_⟩
    have hy : y ∈ c := c.mem_supp_of_adj_mem_supp hx hadj
    have hadj_c : c.toSimpleGraph.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
    rw [hstar, starGraph_adj] at hadj_c
    rcases hadj_c.2 with h1 | h2
    · exact Or.inl (congr_arg Subtype.val h1)
    · exact Or.inr (congr_arg Subtype.val h2)
  · intro hG c
    obtain ⟨u, hu, hc⟩ := hG c
    refine ⟨⟨u, hu⟩, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [c.toSimpleGraph_adj hx hy, starGraph_adj]
    constructor
    · intro hadj
      refine ⟨fun hxy ↦ hadj.ne (congr_arg Subtype.val hxy), ?_⟩
      rcases hc hx hadj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨hne, hxy⟩
      have hne' : x ≠ y := fun h ↦ hne (Subtype.ext h)
      rcases hxy with hxu | hyu
      · obtain rfl : x = u := congr_arg Subtype.val hxu
        obtain ⟨w⟩ := c.reachable_of_mem_supp hy hu
        cases w with
        | nil => exact absurd rfl hne'.symm
        | @cons _ z _ hyz _ =>
          rcases hc hy hyz with hyu | rfl
          · exact absurd hyu hne'.symm
          · exact hyz.symm
      · obtain rfl : y = u := congr_arg Subtype.val hyu
        obtain ⟨w⟩ := c.reachable_of_mem_supp hx hu
        cases w with
        | nil => exact absurd rfl hne'
        | @cons _ z _ hxz _ =>
          rcases hc hx hxz with hxu | rfl
          · exact absurd hxu hne'
          · exact hxz

/-- A simple graph is a galaxy graph if and only if every connected component `c` has a center `u`
such that edges inside `c` are precisely pairs `{u, x}` with `x ≠ u`. -/
theorem isGalaxy_iff_exists_center_adj_iff {G : SimpleGraph V} :
    G.IsGalaxy ↔
      ∀ c : G.ConnectedComponent,
        ∃ u ∈ c, ∀ x ∈ c, ∀ y ∈ c, G.Adj x y ↔ x ≠ y ∧ (x = u ∨ y = u) := by
  constructor
  · intro hG c
    obtain ⟨⟨u, hu⟩, hstar⟩ := hG c
    refine ⟨u, hu, fun x hx y hy ↦ ?_⟩
    have hadj := congr_arg (fun H : SimpleGraph c ↦ H.Adj ⟨x, hx⟩ ⟨y, hy⟩) hstar
    rw [c.toSimpleGraph_adj hx hy, starGraph_adj] at hadj
    simpa [Subtype.ext_iff] using hadj
  · intro hG
    rw [isGalaxy_iff_forall_center]
    intro c
    obtain ⟨u, hu, hc⟩ := hG c
    refine ⟨u, hu, fun x y hx hadj ↦ ?_⟩
    have hy : y ∈ c := c.mem_supp_of_adj_mem_supp hx hadj
    exact ((hc x hx y hy).mp hadj).2

private lemma walk_eq_or_adj_of_center {G : SimpleGraph V}
    (u : V) (hu : ∀ ⦃a b : V⦄, G.Adj u a → G.Adj a b → b = u) :
    ∀ {x : V}, G.Walk x u → x = u ∨ G.Adj u x
  | _, .nil => Or.inl rfl
  | _, .cons hab p =>
    match walk_eq_or_adj_of_center u hu p with
    | Or.inl hbu => Or.inr (hbu ▸ hab.symm)
    | Or.inr hub => Or.inl (hu hub hab.symm)

private lemma reachable_pair_eq_or_eq {G : SimpleGraph V} {u v : V}
    (hu : ∀ t : V, G.Adj u t → t = v) (hv : ∀ t : V, G.Adj v t → t = u)
    {x : V} (hux : G.Reachable u x) : x = u ∨ x = v := by
  obtain ⟨p⟩ := hux
  have hind : ∀ {a b : V}, G.Walk a b → (a = u ∨ a = v) → (b = u ∨ b = v) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x₁ y₁ _ hxy₁ _ ih =>
      apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (hu y₁ hxy₁)
      · exact Or.inl (hv y₁ hxy₁)
  exact hind p (Or.inl rfl)

/-- **Local leaf-endpoint characterization of galaxy graphs**: a simple graph `G` is a galaxy graph
if and only if every edge of `G` has at least one endpoint of degree `1`. -/
theorem isGalaxy_iff_forall_adj {G : SimpleGraph V} :
    G.IsGalaxy ↔
      ∀ ⦃x y : V⦄, G.Adj x y →
        (∀ z : V, G.Adj x z → z = y) ∨ (∀ z : V, G.Adj y z → z = x) := by
  constructor
  · intro hG x y hxy
    rw [isGalaxy_iff_forall_center] at hG
    obtain ⟨u, _, hc⟩ := hG (G.connectedComponentMk x)
    have hx_mem : x ∈ G.connectedComponentMk x := ConnectedComponent.connectedComponentMk_mem
    rcases hc hx_mem hxy with rfl | rfl
    · refine Or.inr fun z hyz ↦ ?_
      have hy_mem : y ∈ G.connectedComponentMk x :=
        (G.connectedComponentMk x).mem_supp_of_adj_mem_supp hx_mem hxy
      rcases hc hy_mem hyz with h1 | h2
      · exact absurd h1 hxy.ne.symm
      · exact h2
    · refine Or.inl fun z hxz ↦ ?_
      rcases hc hx_mem hxz with h1 | h2
      · exact absurd h1 hxy.ne
      · exact h2
  · intro h
    rw [isGalaxy_iff_forall_center]
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    by_cases hex : ∃ w : V, G.Adj v w
    · obtain ⟨w, hvw⟩ := hex
      by_cases hdeg2 : ∃ z : V, z ≠ w ∧ G.Adj v z
      · obtain ⟨z, hzw, hvz⟩ := hdeg2
        have hcenter : ∀ ⦃a b : V⦄, G.Adj v a → G.Adj a b → b = v := by
          intro a b hva hab
          have hnot : ¬ ∀ t : V, G.Adj v t → t = a := fun hall ↦ by
            by_cases haw : a = w
            · exact hzw (hall z hvz |>.trans haw)
            · exact haw (hall w hvw).symm
          exact ((h hva).resolve_left hnot) b hab
        refine ⟨v, ConnectedComponent.connectedComponentMk_mem, fun x y hx hxy ↦ ?_⟩
        have hrx : G.Reachable x v :=
          ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx)
        obtain ⟨p⟩ := hrx
        rcases walk_eq_or_adj_of_center v hcenter p with rfl | hvx
        · exact Or.inl rfl
        · exact Or.inr (hcenter hvx hxy)
      · push Not at hdeg2
        have hv_leaf : ∀ t : V, G.Adj v t → t = w := fun t hvt ↦ by
          by_contra htw
          exact hdeg2 t htw hvt
        by_cases hwdeg2 : ∃ z : V, z ≠ v ∧ G.Adj w z
        · obtain ⟨z, hzv, hwz⟩ := hwdeg2
          have hcenter : ∀ ⦃a b : V⦄, G.Adj w a → G.Adj a b → b = w := by
            intro a b hwa hab
            have hnot : ¬ ∀ t : V, G.Adj w t → t = a := fun hall ↦ by
              by_cases hav : a = v
              · exact hzv (hall z hwz |>.trans hav)
              · exact hav (hall v hvw.symm).symm
            exact ((h hwa).resolve_left hnot) b hab
          have hwc : w ∈ G.connectedComponentMk v :=
            (ConnectedComponent.mem_supp_iff _ _).mpr
              (ConnectedComponent.connectedComponentMk_eq_of_adj hvw).symm
          refine ⟨w, hwc, fun x y hx hxy ↦ ?_⟩
          have hrx : G.Reachable x w :=
            ((G.connectedComponentMk v).reachable_of_mem_supp hwc hx).symm
          obtain ⟨p⟩ := hrx
          rcases walk_eq_or_adj_of_center w hcenter p with rfl | hwx
          · exact Or.inl rfl
          · exact Or.inr (hcenter hwx hxy)
        · push Not at hwdeg2
          have hw_leaf : ∀ t : V, G.Adj w t → t = v := fun t hwt ↦ by
            by_contra htv
            exact hwdeg2 t htv hwt
          have hwc : w ∈ G.connectedComponentMk v :=
            (ConnectedComponent.mem_supp_iff _ _).mpr
              (ConnectedComponent.connectedComponentMk_eq_of_adj hvw).symm
          refine ⟨w, hwc, fun x y hx hxy ↦ ?_⟩
          have hrx : G.Reachable v x :=
            ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm
          rcases reachable_pair_eq_or_eq hv_leaf hw_leaf hrx with rfl | rfl
          · exact Or.inr (hv_leaf y hxy)
          · exact Or.inl rfl
    · push Not at hex
      refine ⟨v, ConnectedComponent.connectedComponentMk_mem, fun x y hx hxy ↦ ?_⟩
      have hrx : G.Reachable v x :=
        ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm
      obtain ⟨wx⟩ := hrx
      cases wx with
      | nil => exact absurd hxy (hex y)
      | @cons _ _ _ hvb _ => exact absurd hvb (hex _)

/-- Graph isomorphisms preserve and reflect the galaxy graph property. -/
theorem Iso.isGalaxy_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.IsGalaxy ↔ G.IsGalaxy := by
  rw [isGalaxy_iff_forall_adj, isGalaxy_iff_forall_adj]
  constructor
  · intro hH x y hxy
    rcases hH (e.map_rel_iff.mpr hxy) with h1 | h2
    · exact Or.inl fun z hxz ↦ e.injective (h1 (e z) (e.map_rel_iff.mpr hxz))
    · exact Or.inr fun z hyz ↦ e.injective (h2 (e z) (e.map_rel_iff.mpr hyz))
  · intro hG x y hxy
    have hxy' : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hxy
    rcases hG hxy' with h1 | h2
    · refine Or.inl fun z hxz ↦ ?_
      have := h1 (e.symm z) (e.symm.map_rel_iff.mpr hxz)
      exact e.symm.injective this
    · refine Or.inr fun z hyz ↦ ?_
      have := h2 (e.symm z) (e.symm.map_rel_iff.mpr hyz)
      exact e.symm.injective this

/-- Every star graph `SimpleGraph.starGraph r` is a galaxy graph. -/
theorem isGalaxy_starGraph (r : V) : (starGraph r).IsGalaxy := by
  rw [isGalaxy_iff_forall_adj]
  intro x y hxy
  rw [starGraph_adj] at hxy
  rcases hxy.2 with rfl | rfl
  · refine Or.inr fun z hyz ↦ ?_
    rw [starGraph_adj] at hyz
    rcases hyz.2 with rfl | rfl
    · exact False.elim (hxy.1 rfl)
    · rfl
  · refine Or.inl fun z hxz ↦ ?_
    rw [starGraph_adj] at hxz
    rcases hxz.2 with rfl | rfl
    · exact False.elim (hxy.1 rfl)
    · rfl

/-- The edgeless graph `⊥` is a galaxy graph. -/
theorem isGalaxy_bot : (⊥ : SimpleGraph V).IsGalaxy := by
  rw [isGalaxy_iff_forall_adj]
  intro x y hxy
  exact (hxy).elim

/-- Any graph in which every vertex has at most one neighbor is a galaxy graph. -/
theorem isGalaxy_of_adj_unique {G : SimpleGraph V}
    (h : ∀ ⦃v u₁ u₂ : V⦄, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂) : G.IsGalaxy := by
  rw [isGalaxy_iff_forall_adj]
  intro x y hxy
  exact Or.inl fun z hxz ↦ h hxz hxy

end GalaxyDef

section ComponentReduction

variable {V : Type*}

/-- Vertices `u` and `v` cannot be reachable if `u` lies in an adjacency-closed predicate `P`
and `v` does not. -/
theorem not_reachable_of_closed {G : SimpleGraph V} (P : V → Prop)
    (hclosed : ∀ ⦃a b : V⦄, G.Adj a b → P a → P b) {u v : V} (hu : P u) (hv : ¬ P v) :
    ¬ G.Reachable u v := by
  rintro ⟨w⟩
  have hind : ∀ {a b : V}, G.Walk a b → P a → P b := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed hadj ha)
  exact hv (hind w hu)

/-- The connected component containing both endpoints of an edge `e : G.edgeSet`. -/
def edgeComponent (G : SimpleGraph V) (e : G.edgeSet) : G.ConnectedComponent :=
  (G.edgeSetEquivSigmaConnectedComponent e).1

/-- Definitional unfolding of `SimpleGraph.edgeComponent`. -/
lemma edgeComponent_def (G : SimpleGraph V) (e : G.edgeSet) :
    G.edgeComponent e = (G.edgeSetEquivSigmaConnectedComponent e).1 := rfl

/-- The connected component of edge `s(u, v)` is `G.connectedComponentMk u`. -/
@[simp] theorem edgeComponent_mk (G : SimpleGraph V) {u v : V} (huv : s(u, v) ∈ G.edgeSet) :
    G.edgeComponent ⟨s(u, v), huv⟩ = G.connectedComponentMk u := rfl

/-- Both endpoints of an edge `e : G.edgeSet` belong to `G.edgeComponent e`. -/
theorem mem_edgeComponent {G : SimpleGraph V} {e : G.edgeSet} {u : V} (hu : u ∈ (e : Sym2 V)) :
    u ∈ G.edgeComponent e := by
  rcases e with ⟨e, hab⟩
  induction e using Sym2.ind with | _ a b =>
  rw [edgeComponent_mk]
  simp only [Sym2.mem_iff] at hu
  rcases hu with rfl | rfl
  · exact ConnectedComponent.connectedComponentMk_mem
  · exact (ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.connectedComponentMk_eq_of_adj hab.symm)

/-- Total weight of all edges lying in connected component `c`. -/
noncomputable def componentWeight (G : SimpleGraph V) [Finite G.edgeSet] (w : G.edgeSet → ℕ)
    (c : G.ConnectedComponent) : ℕ :=
  let _ := Fintype.ofFinite G.edgeSet
  ∑ e ∈ @Finset.filter G.edgeSet (fun e : G.edgeSet ↦ G.edgeComponent e = c)
      (Classical.decPred _) Finset.univ, w e

/-- Definitional unfolding of `SimpleGraph.componentWeight`. -/
lemma componentWeight_def (G : SimpleGraph V) [Finite G.edgeSet] (w : G.edgeSet → ℕ)
    (c : G.ConnectedComponent) :
    G.componentWeight w c =
      let _ := Fintype.ofFinite G.edgeSet
      ∑ e ∈ @Finset.filter G.edgeSet (fun e : G.edgeSet ↦ G.edgeComponent e = c)
          (Classical.decPred _) Finset.univ, w e := rfl

/-- Evaluating `SimpleGraph.componentWeight` with an explicit `Fintype` and `DecidableEq`. -/
theorem componentWeight_eq_sum_filter {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq G.ConnectedComponent] (w : G.edgeSet → ℕ) (c : G.ConnectedComponent) :
    G.componentWeight w c =
      ∑ e ∈ Finset.univ.filter fun e : G.edgeSet ↦ G.edgeComponent e = c, w e := by
  rw [componentWeight_def]
  convert rfl

/-- If no edge of `G` belongs to component `c`, its `componentWeight` is `0`. -/
theorem componentWeight_eq_zero_of_forall_ne {G : SimpleGraph V} [Finite G.edgeSet]
    (w : G.edgeSet → ℕ) {c : G.ConnectedComponent} (hc : ∀ e : G.edgeSet, G.edgeComponent e ≠ c) :
    G.componentWeight w c = 0 := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  rw [componentWeight_eq_sum_filter]
  have hemp : (Finset.univ.filter fun e : G.edgeSet ↦ G.edgeComponent e = c) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun e _ ↦ hc e
  rw [hemp, Finset.sum_empty]

/-- Expressing `G.componentWeight w c` as a sum over an explicit finset of edges in `c`. -/
theorem componentWeight_eq_sum_of_mem {G : SimpleGraph V} [Finite G.edgeSet] (w : G.edgeSet → ℕ)
    (c : G.ConnectedComponent) (s : Finset G.edgeSet)
    (hs : ∀ e : G.edgeSet, e ∈ s ↔ G.edgeComponent e = c) :
    G.componentWeight w c = ∑ e ∈ s, w e := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  rw [componentWeight_eq_sum_filter]
  congr 1
  ext e
  simp [hs e]

private lemma exists_le_sum_eq {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∀ k : ℕ, k ≤ ∑ x ∈ s, f x →
      ∃ g : α → ℕ, (∀ x, g x ≤ f x) ∧ (∀ x ∉ s, g x = f x) ∧ (∑ x ∈ s, g x = k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [Finset.sum_empty, Nat.le_zero] at hk
    subst hk
    exact ⟨f, fun _ ↦ le_rfl, fun _ _ ↦ rfl, rfl⟩
  | insert a s ha ih =>
    intro k hk
    rw [Finset.sum_insert ha] at hk
    by_cases hka : k ≤ f a
    · refine ⟨fun x ↦ if x = a then k else if x ∈ s then 0 else f x, ?_, ?_, ?_⟩
      · intro x
        dsimp only
        split_ifs with h1 h2
        · subst h1; exact hka
        · exact Nat.zero_le _
        · exact le_rfl
      · intro x hx
        have hxa : x ≠ a := fun h ↦ hx (by simp [h])
        have hxs : x ∉ s := fun h ↦ hx (Finset.mem_insert_of_mem h)
        simp [hxa, hxs]
      · have hself : (if a = a then k else if a ∈ s then 0 else f a) = k := by simp
        rw [Finset.sum_insert ha, hself]
        have hs0 : (∑ x ∈ s, if x = a then k else if x ∈ s then 0 else f x) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          simp [hxa, hx]
        simp [hs0]
    · have hlt : f a < k := Nat.lt_of_not_le hka
      obtain ⟨g, hle, hout, hsum⟩ := ih (k - f a) (by omega)
      refine ⟨fun x ↦ if x = a then f a else g x, ?_, ?_, ?_⟩
      · intro x
        dsimp only
        split_ifs with hx
        · subst hx; exact le_rfl
        · exact hle x
      · intro x hx
        have hxa : x ≠ a := fun h ↦ hx (by simp [h])
        have hxs : x ∉ s := fun h ↦ hx (Finset.mem_insert_of_mem h)
        simp [hxa, hout x hxs]
      · have hself : (if a = a then f a else g a) = f a := by simp
        rw [Finset.sum_insert ha, hself]
        have hsg : (∑ x ∈ s, if x = a then f a else g x) = ∑ x ∈ s, g x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          simp [hxa]
        rw [hsg, hsum]
        omega

private lemma isGalaxy_fwd_nimAdj {G : SimpleGraph V} [Finite G.edgeSet] (w w' : G.edgeSet → ℕ)
    (h : G.graphNimAdj w w') :
    Nim.nimAdj (G.componentWeight w) (G.componentWeight w') := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  obtain ⟨u, hle, hinc, e₀, he₀⟩ := h
  let c₀ : G.ConnectedComponent := G.connectedComponentMk u
  have he₀_comp : G.edgeComponent e₀ = c₀ := by
    have hu_mem : u ∈ G.edgeComponent e₀ := mem_edgeComponent (hinc e₀ he₀)
    exact ((ConnectedComponent.mem_supp_iff _ _).mp hu_mem).symm
  refine ⟨c₀, ?_, ?_⟩
  · rw [componentWeight_eq_sum_filter, componentWeight_eq_sum_filter]
    exact Finset.sum_lt_sum (fun e _ ↦ hle e)
      ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀_comp⟩, he₀⟩
  · intro c hc
    rw [componentWeight_eq_sum_filter, componentWeight_eq_sum_filter]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hec : G.edgeComponent e = c := (Finset.mem_filter.mp he).2
    have hnotlt : ¬ w' e < w e := fun hlt ↦ by
      have hu_mem : u ∈ G.edgeComponent e := mem_edgeComponent (hinc e hlt)
      have hec₀ : G.edgeComponent e = c₀ := ((ConnectedComponent.mem_supp_iff _ _).mp hu_mem).symm
      exact hc (hec.symm.trans hec₀)
    exact le_antisymm (hle e) (Nat.le_of_not_lt hnotlt)

private lemma isGalaxy_bwd_nimAdj {G : SimpleGraph V} [Finite G.edgeSet] (hG : G.IsGalaxy)
    (w : G.edgeSet → ℕ) {p' : G.ConnectedComponent → ℕ}
    (hp : Nim.nimAdj (G.componentWeight w) p') :
    ∃ w' : G.edgeSet → ℕ, G.graphNimAdj w w' ∧ G.componentWeight w' = p' := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  obtain ⟨c₀, hlt, hne⟩ := hp
  obtain ⟨u, _, hcenter⟩ := isGalaxy_iff_forall_center.mp hG c₀
  let s₀ : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ G.edgeComponent e = c₀
  have hs₀ : ∀ e : G.edgeSet, e ∈ s₀ ↔ G.edgeComponent e = c₀ := fun e ↦ by simp [s₀]
  have hle_sum : p' c₀ ≤ ∑ e ∈ s₀, w e := by
    rw [← componentWeight_eq_sum_of_mem w c₀ s₀ hs₀]
    exact hlt.le
  obtain ⟨w', hw'_le, hw'_out, hw'_sum⟩ := exists_le_sum_eq s₀ w (p' c₀) hle_sum
  refine ⟨w', ⟨u, hw'_le, ?_, ?_⟩, ?_⟩
  · intro e he
    by_cases hes₀ : e ∈ s₀
    · have he_comp : G.edgeComponent e = c₀ := (Finset.mem_filter.mp hes₀).2
      rcases e with ⟨e, hab⟩
      induction e using Sym2.ind with | _ a b =>
      have ha_mem : a ∈ c₀ := by
        rw [← he_comp]
        exact mem_edgeComponent (by simp)
      rcases hcenter ha_mem hab with rfl | rfl <;> simp
    · rw [hw'_out e hes₀] at he
      exact (lt_irrefl _ he).elim
  · by_contra hno
    push Not at hno
    have heq_on : ∀ e ∈ s₀, w' e = w e := fun e _ ↦ le_antisymm (hw'_le e) (hno e)
    have hsum_eq : ∑ e ∈ s₀, w' e = ∑ e ∈ s₀, w e := Finset.sum_congr rfl heq_on
    rw [hw'_sum, ← componentWeight_eq_sum_of_mem w c₀ s₀ hs₀] at hsum_eq
    omega
  · ext c
    by_cases hc : c = c₀
    · rw [hc, componentWeight_eq_sum_of_mem w' c₀ s₀ hs₀]
      exact hw'_sum
    · rw [componentWeight_eq_sum_filter, hne c hc, componentWeight_eq_sum_filter]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hec : G.edgeComponent e = c := (Finset.mem_filter.mp he).2
      have hnot : e ∉ s₀ := fun hs ↦ hc (hec.symm.trans (Finset.mem_filter.mp hs).2)
      exact hw'_out e hnot

/-- **Galaxy Reduction Theorem**: on any finite galaxy graph `G`, a configuration `w` is Graph Nim
losing if and only if the induced component-weight Nim configuration `G.componentWeight w` is
losing in classical Nim. -/
theorem IsGalaxy.isGraphNimLosing_iff_nim [Finite V] {G : SimpleGraph V} (hG : G.IsGalaxy)
    (w : G.edgeSet → ℕ) :
    G.IsGraphNimLosing w ↔ Nim.IsLosing (G.componentWeight w) := by
  exact (Digraph.isPPosition_iff_of_bisimulation
    G.wellFounded_flip_graphNimDigraph
    Nim.wellFounded_flip_nimDigraph
    G.componentWeight
    (fun w₁ w₂ h ↦ isGalaxy_fwd_nimAdj w₁ w₂ h)
    (fun w₁ _ h ↦ isGalaxy_bwd_nimAdj hG w₁ h)
    w).symm

/-- On any finite galaxy graph `G`, `w` is Graph Nim winning if and only if `G.componentWeight w`
is winning in classical Nim. -/
theorem IsGalaxy.isGraphNimWinning_iff_nim [Finite V] {G : SimpleGraph V} (hG : G.IsGalaxy)
    (w : G.edgeSet → ℕ) :
    G.IsGraphNimWinning w ↔ Nim.IsWinning (G.componentWeight w) := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing, Nim.isWinning_iff_not_isLosing,
    hG.isGraphNimLosing_iff_nim w]

/-- On any finite galaxy graph `G`, `w` is Graph Nim losing if and only if the nim-sum of
`G.componentWeight w` equals `0`. -/
theorem IsGalaxy.isGraphNimLosing_iff_nimSum_eq_zero [Finite V] {G : SimpleGraph V}
    (hG : G.IsGalaxy) (w : G.edgeSet → ℕ) :
    G.IsGraphNimLosing w ↔ Nim.nimSum (G.componentWeight w) = 0 :=
  (hG.isGraphNimLosing_iff_nim w).trans Nim.isLosing_iff_nimSum_eq_zero

/-- On any finite galaxy graph `G`, `w` is Graph Nim winning if and only if the nim-sum of
`G.componentWeight w` is nonzero. -/
theorem IsGalaxy.isGraphNimWinning_iff_nimSum_ne_zero [Finite V] {G : SimpleGraph V}
    (hG : G.IsGalaxy) (w : G.edgeSet → ℕ) :
    G.IsGraphNimWinning w ↔ Nim.nimSum (G.componentWeight w) ≠ 0 :=
  (hG.isGraphNimWinning_iff_nim w).trans Nim.isWinning_iff_nimSum_ne_zero

/-- On any finite galaxy graph `G`, `w` is Graph Nim losing if and only if `G.componentWeight w`
is binary-balanced. -/
theorem IsGalaxy.isGraphNimLosing_iff_isBalanced [Finite V] {G : SimpleGraph V}
    (hG : G.IsGalaxy) (w : G.edgeSet → ℕ) :
    G.IsGraphNimLosing w ↔ Nim.IsBalanced (G.componentWeight w) :=
  (hG.isGraphNimLosing_iff_nim w).trans Nim.isLosing_iff_isBalanced

private lemma fold_xor_filter_of_eq_zero {α : Type*} (s : Finset α) (g : α → ℕ)
    (p : α → Prop) [DecidablePred p] (hzero : ∀ x ∈ s, ¬ p x → g x = 0) :
    s.fold XorOp.xor 0 g = (s.filter p).fold XorOp.xor 0 g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_sub : ∀ y ∈ s, ¬ p y → g y = 0 := fun y hy ↦ hzero y (Finset.mem_insert_of_mem hy)
    rw [Finset.fold_insert hx]
    by_cases hpx : p x
    · have hxs : x ∉ s.filter p := fun h ↦ hx (Finset.mem_filter.mp h).1
      have hfilt : (insert x s).filter p = insert x (s.filter p) := by
        ext y
        by_cases hyx : y = x <;> simp [Finset.mem_filter, hyx, hpx]
      rw [hfilt, Finset.fold_insert hxs, ih hx_sub]
    · have hgx : g x = 0 := hzero x (Finset.mem_insert_self x s) hpx
      have hfilt : (insert x s).filter p = s.filter p := by
        ext y
        by_cases hyx : y = x <;> simp [Finset.mem_filter, hyx, hpx]
      rw [hfilt, hgx]
      change 0 ^^^ s.fold XorOp.xor 0 g = (s.filter p).fold XorOp.xor 0 g
      rw [Nat.zero_xor, ih hx_sub]

/-- Any injective family `f : ι → G.ConnectedComponent` covering every edge of a finite galaxy
graph `G` preserves `nimSum` and characterizes Graph Nim losing positions. -/
theorem IsGalaxy.isGraphNimLosing_iff_nimSum_eq_zero_of_inj [Finite V] {G : SimpleGraph V}
    (hG : G.IsGalaxy) {ι : Type*} [Finite ι] (f : ι → G.ConnectedComponent)
    (hf : Function.Injective f) (hcov : ∀ e : G.edgeSet, ∃ i : ι, G.edgeComponent e = f i)
    (w : G.edgeSet → ℕ) :
    G.IsGraphNimLosing w ↔ Nim.nimSum (fun i : ι ↦ G.componentWeight w (f i)) = 0 := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite ι
  rw [hG.isGraphNimLosing_iff_nimSum_eq_zero w]
  suffices hsum : Nim.nimSum (G.componentWeight w) =
      Nim.nimSum (fun i : ι ↦ G.componentWeight w (f i)) by
    rw [hsum]
  let img : Finset G.ConnectedComponent := Finset.univ.image f
  have hzero : ∀ c ∈ (Finset.univ : Finset G.ConnectedComponent),
      c ∉ img → G.componentWeight w c = 0 := by
    intro c _ hc_not
    refine componentWeight_eq_zero_of_forall_ne w fun e he ↦ hc_not ?_
    obtain ⟨i, hi⟩ := hcov e
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [← hi, he]⟩
  have hfilt : (Finset.univ.filter fun c : G.ConnectedComponent ↦ c ∈ img) = img := by
    ext c
    simp
  change (Finset.univ.fold XorOp.xor 0 (G.componentWeight w)) =
      Finset.univ.fold XorOp.xor 0 (fun i : ι ↦ G.componentWeight w (f i))
  rw [fold_xor_filter_of_eq_zero Finset.univ (G.componentWeight w) (fun c ↦ c ∈ img) hzero, hfilt]
  rw [Finset.fold_image (fun x _ y _ h ↦ hf h)]
  rfl

/-- Any injective family `f : ι → G.ConnectedComponent` covering every edge of a finite galaxy
graph `G` characterizes Graph Nim winning positions via nonzero component nim-sum. -/
theorem IsGalaxy.isGraphNimWinning_iff_nimSum_ne_zero_of_inj [Finite V] {G : SimpleGraph V}
    (hG : G.IsGalaxy) {ι : Type*} [Finite ι] (f : ι → G.ConnectedComponent)
    (hf : Function.Injective f) (hcov : ∀ e : G.edgeSet, ∃ i : ι, G.edgeComponent e = f i)
    (w : G.edgeSet → ℕ) :
    G.IsGraphNimWinning w ↔ Nim.nimSum (fun i : ι ↦ G.componentWeight w (f i)) ≠ 0 := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing,
    hG.isGraphNimLosing_iff_nimSum_eq_zero_of_inj f hf hcov w]

/-- Three-component galaxy winning criterion: if a finite galaxy graph `G` has three distinct
connected components `c₀, c₁, c₂` containing all edges of `G` with component weights
`2 ^ (r + 1) * m + ℓ₁`, `2 ^ (r + 1) * m + ℓ₂`, and `k` where `ℓ₁, ℓ₂ < 2 ^ (r + 1)` and
`ℓ₁ + ℓ₂ < k`, then `w` is a winning Graph Nim configuration. -/
theorem IsGalaxy.isGraphNimWinning_of_three_components_sum_lt [Finite V] {G : SimpleGraph V}
    (hG : G.IsGalaxy) {c₀ c₁ c₂ : G.ConnectedComponent}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hcov : ∀ e : G.edgeSet,
      G.edgeComponent e = c₀ ∨ G.edgeComponent e = c₁ ∨ G.edgeComponent e = c₂)
    {w : G.edgeSet → ℕ} {r m ℓ₁ ℓ₂ k : ℕ}
    (hw0 : G.componentWeight w c₀ = 2 ^ (r + 1) * m + ℓ₁)
    (hw1 : G.componentWeight w c₁ = 2 ^ (r + 1) * m + ℓ₂)
    (hw2 : G.componentWeight w c₂ = k)
    (h1 : ℓ₁ < 2 ^ (r + 1)) (h2 : ℓ₂ < 2 ^ (r + 1)) (hsum : ℓ₁ + ℓ₂ < k) :
    G.IsGraphNimWinning w := by
  let f : Fin 3 → G.ConnectedComponent := ![c₀, c₁, c₂]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij h12
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
    · rfl
  have hcov' : ∀ e : G.edgeSet, ∃ i : Fin 3, G.edgeComponent e = f i := by
    intro e
    rcases hcov e with h | h | h
    · exact ⟨0, by simpa [f] using h⟩
    · exact ⟨1, by simpa [f] using h⟩
    · exact ⟨2, by simpa [f] using h⟩
  rw [hG.isGraphNimWinning_iff_nimSum_ne_zero_of_inj f hf hcov' w]
  have hfun : (fun i : Fin 3 ↦ G.componentWeight w (f i)) =
      ![2 ^ (r + 1) * m + ℓ₁, 2 ^ (r + 1) * m + ℓ₂, k] := by
    ext i
    fin_cases i
    · simpa [f] using hw0
    · simpa [f] using hw1
    · simpa [f] using hw2
  rw [hfun, ← Nim.isWinning_iff_nimSum_ne_zero]
  exact Nim.isWinning_fin_three_of_sum_lt h1 h2 hsum

end ComponentReduction

section Witnesses

/-- `SimpleGraph.starGraph 0` on `Fin 3` is a galaxy graph. -/
theorem isGalaxy_starGraph_fin_three : (starGraph (0 : Fin 3)).IsGalaxy :=
  isGalaxy_starGraph 0

/-- The complete triangle `⊤ : SimpleGraph (Fin 3)` is not a galaxy graph. -/
theorem not_isGalaxy_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsGalaxy := by
  rw [isGalaxy_iff_forall_adj]
  push Not
  refine ⟨0, 1, by decide, ⟨2, by decide, by decide⟩, ⟨2, by decide, by decide⟩⟩

/-- On the 3-ray star `starGraph 0 : SimpleGraph (Fin 4)`, edge weights `(1, 2, 3)` form a
winning Graph Nim configuration since the single star component has total weight `6 ≠ 0`. -/
theorem exists_starGraph_fin_four_graphNim_witness :
    let S : SimpleGraph (Fin 4) := starGraph 0
    S.IsGalaxy ∧ S.IsGraphNimWinning
      (fun e ↦ e.1.lift ⟨fun a b ↦ a.1 + b.1, fun _ _ ↦ add_comm _ _⟩) := by
  intro S
  refine ⟨isGalaxy_starGraph 0, ?_⟩
  have hcov : ∀ e : S.edgeSet, S.edgeComponent e = S.connectedComponentMk 0 := by
    rintro ⟨e, hab⟩
    induction e using Sym2.ind with | _ a b =>
    rw [edgeComponent_mk]
    have hadj : S.Adj a b := hab
    rcases (starGraph_adj.mp hadj).2 with rfl | rfl
    · rfl
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  rw [(isGalaxy_starGraph 0).isGraphNimWinning_iff_nimSum_ne_zero_of_inj
    (ι := Fin 1) (fun _ ↦ S.connectedComponentMk 0) (fun i j _ ↦ Subsingleton.elim i j)
    (fun e ↦ ⟨0, hcov e⟩) _]
  rw [Nim.nimSum_fin_succ]
  have h0 : Nim.nimSum (fun _ : Fin 0 ↦ S.componentWeight
      (fun e ↦ e.1.lift ⟨fun a b ↦ a.1 + b.1, fun _ _ ↦ add_comm _ _⟩)
        (S.connectedComponentMk 0)) = 0 := by
    convert Nim.nimSum_zero (ι := Fin 0)
  rw [h0, Nat.xor_zero]
  rw [componentWeight_eq_sum_of_mem _ _ Finset.univ (fun e ↦ by
    simp only [Finset.mem_univ, true_iff]
    exact hcov e)]
  have h01 : S.Adj 0 1 := by simp [S]
  have hpos : 0 < ∑ e : S.edgeSet,
      e.1.lift ⟨fun a b ↦ a.1 + b.1, fun _ _ ↦ add_comm _ _⟩ := by
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨⟨s(0, 1), h01⟩, Finset.mem_univ _, by simp⟩
  exact ne_of_gt hpos

/-- On the matching graph on `Fin 4` with disjoint edges `s(0, 1)` and `s(2, 3)`, equal weights
`3` on both edges form a losing position while weights `(3, 4)` form a winning position. -/
theorem exists_twoEdge_galaxy_fin_four_graphNim_witness :
    let M : SimpleGraph (Fin 4) :=
      SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}
    M.IsGalaxy ∧
      M.IsGraphNimLosing (fun _ ↦ 3) ∧
      M.IsGraphNimWinning (fun e ↦ if (e : Sym2 (Fin 4)) = s(0, 1) then 3 else 4) := by
  intro M
  let c0 : M.ConnectedComponent := M.connectedComponentMk 0
  let c2 : M.ConnectedComponent := M.connectedComponentMk 2
  have hM_adj : ∀ a b : Fin 4, M.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [M, SimpleGraph.fromEdgeSet_adj]
  have hM : M.IsGalaxy := by
    refine isGalaxy_of_adj_unique fun v u₁ u₂ h₁ h₂ ↦ ?_
    rw [hM_adj] at h₁ h₂
    fin_cases v <;> fin_cases u₁ <;> fin_cases u₂ <;> simp_all
  have h02 : c0 ≠ c2 := by
    intro heq
    have hreach : M.Reachable 0 2 := ConnectedComponent.exact heq
    refine not_reachable_of_closed (G := M) (fun x : Fin 4 ↦ x = 0 ∨ x = 1)
      (fun a b hab ha ↦ ?_) (Or.inl rfl) (by decide) hreach
    rw [hM_adj] at hab
    omega
  have hc1 : M.connectedComponentMk 1 = c0 :=
    ConnectedComponent.connectedComponentMk_eq_of_adj
      ((hM_adj 1 0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hc3 : M.connectedComponentMk 3 = c2 :=
    ConnectedComponent.connectedComponentMk_eq_of_adj
      ((hM_adj 3 2).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hcov : ∀ e : M.edgeSet, ∃ i : Fin 2, M.edgeComponent e = ![c0, c2] i := by
    rintro ⟨e, hab⟩
    induction e using Sym2.ind with | _ a b =>
    rw [edgeComponent_mk]
    rcases (hM_adj a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨0, hc1⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, hc3⟩
  have hfinj : Function.Injective (![c0, c2] : Fin 2 → M.ConnectedComponent) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij
    · rfl
    · exact absurd hij h02
    · exact absurd hij.symm h02
    · rfl
  let e01 : M.edgeSet := ⟨s(0, 1), (hM_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let e23 : M.edgeSet := ⟨s(2, 3), (hM_adj 2 3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hc0_edges : ∀ e : M.edgeSet, e ∈ ({e01} : Finset M.edgeSet) ↔ M.edgeComponent e = c0 := by
    rintro ⟨e, hab⟩
    induction e using Sym2.ind with | _ a b =>
    rw [Finset.mem_singleton, Subtype.ext_iff, edgeComponent_mk]
    rcases (hM_adj a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [e01, c0]
    · exact ⟨fun _ ↦ hc1, fun _ ↦ Sym2.eq_swap⟩
    · simp [e01, c0, c2, h02.symm]
    · simp [e01, hc3, h02.symm]
  have hc2_edges : ∀ e : M.edgeSet, e ∈ ({e23} : Finset M.edgeSet) ↔ M.edgeComponent e = c2 := by
    rintro ⟨e, hab⟩
    induction e using Sym2.ind with | _ a b =>
    rw [Finset.mem_singleton, Subtype.ext_iff, edgeComponent_mk]
    rcases (hM_adj a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [e23, c0, c2, h02]
    · simp [e23, hc1, h02]
    · simp [e23, c2]
    · exact ⟨fun _ ↦ hc3, fun _ ↦ Sym2.eq_swap⟩
  refine ⟨hM, ?_, ?_⟩
  · rw [hM.isGraphNimLosing_iff_nimSum_eq_zero_of_inj ![c0, c2] hfinj hcov]
    rw [Nim.nimSum_fin_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [componentWeight_eq_sum_of_mem _ c0 _ hc0_edges,
      componentWeight_eq_sum_of_mem _ c2 _ hc2_edges]
    simp
  · rw [hM.isGraphNimWinning_iff_nimSum_ne_zero_of_inj ![c0, c2] hfinj hcov]
    rw [Nim.nimSum_fin_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [componentWeight_eq_sum_of_mem _ c0 _ hc0_edges,
      componentWeight_eq_sum_of_mem _ c2 _ hc2_edges]
    simp [e01, e23]

end Witnesses

end SimpleGraph
