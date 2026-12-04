/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Chinese Postman Problem with Load-Dependent Costs: Core Definitions

Core definitions, weighted shortest-path distances, first-traversal-is-service walk semantics,
and `m`-segment tour structures for the Chinese Postman Problem with load-dependent costs (CPP-LC),
proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.CppLcInstance`: CPP-LC instance on a simple graph `G` consisting of a depot
  vertex, nonnegative edge lengths `len`, nonnegative edge demands `demand`, and nonnegative
  vehicle curb weight `curbWeight`.
- `PaperLib.SimpleGraph.CppLcInstance.deadheadCost`,
  `PaperLib.SimpleGraph.CppLcInstance.serviceCost`, `PaperLib.SimpleGraph.CppLcInstance.adjLen`,
  `PaperLib.SimpleGraph.CppLcInstance.totalDemand`,
  `PaperLib.SimpleGraph.CppLcInstance.shortestDist`: deadheading and service traversal costs,
  symmetric nonnegative edge-length weight, total demand, and shortest-path walk distance.
- `PaperLib.SimpleGraph.IsCoveringTour`, `PaperLib.SimpleGraph.walkTraversalAux`,
  `PaperLib.SimpleGraph.CppLcInstance.walkTraversal`,
  `PaperLib.SimpleGraph.CppLcInstance.walkCost`,
  `PaperLib.SimpleGraph.CppLcInstance.walkFinalServed`,
  `PaperLib.SimpleGraph.CppLcInstance.walkFinalLoad`: covering closed walks and
  first-traversal-is-service state transitions along oriented dart lists.
- `PaperLib.SimpleGraph.SegmentedTour`, `PaperLib.SimpleGraph.SegmentedTour.nextStart`,
  `PaperLib.SimpleGraph.SegmentedTour.loadBefore`, `PaperLib.SimpleGraph.SegmentedTour.loadAfter`,
  `PaperLib.SimpleGraph.SegmentedTour.segmentedTourCost`: precedence-respecting `m`-segment tour
  representation, segment payload profiles, and total segmented tour cost.

## Main results

- `PaperLib.SimpleGraph.CppLcInstance.deadheadCost_nonneg`,
  `PaperLib.SimpleGraph.CppLcInstance.deadheadCost_mono`,
  `PaperLib.SimpleGraph.CppLcInstance.serviceCost_nonneg`,
  `PaperLib.SimpleGraph.CppLcInstance.serviceCost_mono`,
  `PaperLib.SimpleGraph.CppLcInstance.serviceCost_le_deadheadCost`,
  `PaperLib.SimpleGraph.CppLcInstance.adjLen_symm`,
  `PaperLib.SimpleGraph.CppLcInstance.adjLen_nonneg`,
  `PaperLib.SimpleGraph.CppLcInstance.totalDemand_nonneg`: nonnegativity, monotonicity, and
  symmetry of edge cost functions and vertex-pair weights.
- `PaperLib.SimpleGraph.CppLcInstance.shortestDist_nonneg`,
  `PaperLib.SimpleGraph.CppLcInstance.shortestDist_self`,
  `PaperLib.SimpleGraph.CppLcInstance.shortestDist_symm`,
  `PaperLib.SimpleGraph.CppLcInstance.shortestDist_triangle`,
  `PaperLib.SimpleGraph.CppLcInstance.shortestDist_le_walk_weight`,
  `PaperLib.SimpleGraph.CppLcInstance.exists_isPath_weight_eq_shortestDist`: metric inequalities and
  geodesic simple-path attainment on finite connected graphs.
- `PaperLib.SimpleGraph.walkTraversalAux_append`, `PaperLib.SimpleGraph.walkTraversalAux_served`,
  `PaperLib.SimpleGraph.walkTraversalAux_of_forall_mem`,
  `PaperLib.SimpleGraph.CppLcInstance.walkTraversal_remLoad_add_sum_served`,
  `PaperLib.SimpleGraph.CppLcInstance.walkFinalServed_eq_edgeFinset_of_isCoveringTour`,
  `PaperLib.SimpleGraph.CppLcInstance.walkFinalLoad_eq_zero_of_isCoveringTour`,
  `PaperLib.SimpleGraph.CppLcInstance.walkCost_nonneg`,
  `PaperLib.SimpleGraph.exists_isCoveringTour`: walk traversal invariants, load conservation,
  cost nonnegativity, and covering tour existence.
- `PaperLib.SimpleGraph.SegmentedTour.image_serviceDart_edge_eq`,
  `PaperLib.SimpleGraph.SegmentedTour.mem_image_serviceDart_edge`,
  `PaperLib.SimpleGraph.SegmentedTour.sum_demand_serviceDart`,
  `PaperLib.SimpleGraph.SegmentedTour.loadBefore_zero`,
  `PaperLib.SimpleGraph.SegmentedTour.loadAfter_eq_loadBefore_sub`,
  `PaperLib.SimpleGraph.SegmentedTour.loadBefore_succ`,
  `PaperLib.SimpleGraph.SegmentedTour.loadAfter_nonneg`,
  `PaperLib.SimpleGraph.SegmentedTour.loadBefore_nonneg`,
  `PaperLib.SimpleGraph.SegmentedTour.demand_le_loadBefore`,
  `PaperLib.SimpleGraph.SegmentedTour.loadAfter_last`,
  `PaperLib.SimpleGraph.SegmentedTour.segmentedTourCost_nonneg`: service bijection, payload
  recurrences, payload bounds, and cost nonnegativity on segmented tours.

## References

- Á. Corberán and G. Laporte (eds.), *Arc Routing: Problems, Methods, and Applications*,
  MOS-SIAM Series on Optimization 20, SIAM, 2014.
- [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, doi:10.1007/978-3-662-70107-2.

## Tags

Chinese postman problem, load-dependent cost, arc routing, simple graph, covering walk,
segmented tour
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section Instance

variable {V : Type*} (G : SimpleGraph V)

/-- An instance of the Chinese Postman Problem with load-dependent costs (CPP-LC) on a simple
graph `G`: a depot vertex, nonnegative edge lengths `len`, nonnegative edge demands `demand`, and
nonnegative vehicle curb weight `curbWeight`. -/
@[ext]
structure CppLcInstance where
  /-- Depot vertex where every tour starts and ends. -/
  depot : V
  /-- Edge length function `d_e` on unordered vertex pairs. -/
  len : Sym2 V → ℝ
  /-- Edge demand function `q_e` on unordered vertex pairs. -/
  demand : Sym2 V → ℝ
  /-- Empty vehicle curb weight `W`. -/
  curbWeight : ℝ
  /-- Edge lengths are nonnegative on edges of `G`. -/
  len_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ len e
  /-- Edge demands are nonnegative on edges of `G`. -/
  demand_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ demand e
  /-- Vehicle curb weight is nonnegative. -/
  curbWeight_nonneg : 0 ≤ curbWeight

/-- Default CPP-LC instance on a simple graph over an inhabited vertex type, with zero lengths,
zero demands, and zero curb weight. -/
instance instInhabitedCppLcInstance {G : SimpleGraph V} [Inhabited V] :
    Inhabited (CppLcInstance G) where
  default :=
    { depot := default
      len := 0
      demand := 0
      curbWeight := 0
      len_nonneg := fun _ _ ↦ le_rfl
      demand_nonneg := fun _ _ ↦ le_rfl
      curbWeight_nonneg := le_rfl }

end Instance

namespace CppLcInstance

section BasicAPI

variable {V : Type*} {G : SimpleGraph V} (I : CppLcInstance G)

/-- Nonnegativity of `I.len s(u, v)` along an edge `G.Adj u v`. -/
lemma len_adj_nonneg {u v : V} (h : G.Adj u v) : 0 ≤ I.len s(u, v) := I.len_nonneg s(u, v) h

/-- Nonnegativity of `I.demand s(u, v)` along an edge `G.Adj u v`. -/
lemma demand_adj_nonneg {u v : V} (h : G.Adj u v) : 0 ≤ I.demand s(u, v) :=
  I.demand_nonneg s(u, v) h

/-- Deadheading cost `d_e (W + f)` for traversing edge `e` without servicing at remaining load
`remLoad`. -/
noncomputable def deadheadCost (e : Sym2 V) (remLoad : ℝ) : ℝ :=
  I.len e * (I.curbWeight + remLoad)

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.deadheadCost`. -/
lemma deadheadCost_def (e : Sym2 V) (remLoad : ℝ) :
    I.deadheadCost e remLoad = I.len e * (I.curbWeight + remLoad) := by
  rfl

/-- Deadheading cost is nonnegative when `e ∈ G.edgeSet` and `0 ≤ remLoad`. -/
lemma deadheadCost_nonneg {e : Sym2 V} (he : e ∈ G.edgeSet) {remLoad : ℝ} (hl : 0 ≤ remLoad) :
    0 ≤ I.deadheadCost e remLoad :=
  mul_nonneg (I.len_nonneg e he) (add_nonneg I.curbWeight_nonneg hl)

/-- Deadheading cost is monotone in the remaining payload along any edge of `G`. -/
@[gcongr]
theorem deadheadCost_mono {e : Sym2 V} (he : e ∈ G.edgeSet) {f₁ f₂ : ℝ} (hf : f₁ ≤ f₂) :
    I.deadheadCost e f₁ ≤ I.deadheadCost e f₂ := by
  rw [deadheadCost_def, deadheadCost_def]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hf _) (I.len_nonneg e he)

/-- Service cost `d_e (W + f - q_e / 2)` for servicing edge `e` at pre-traversal load
`remLoad`. -/
noncomputable def serviceCost (e : Sym2 V) (remLoad : ℝ) : ℝ :=
  I.len e * (I.curbWeight + remLoad - I.demand e / 2)

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.serviceCost`. -/
lemma serviceCost_def (e : Sym2 V) (remLoad : ℝ) :
    I.serviceCost e remLoad = I.len e * (I.curbWeight + remLoad - I.demand e / 2) := by
  rfl

/-- Service cost is nonnegative when `e ∈ G.edgeSet` and `I.demand e ≤ remLoad`. -/
lemma serviceCost_nonneg {e : Sym2 V} (he : e ∈ G.edgeSet) {remLoad : ℝ}
    (hl : I.demand e ≤ remLoad) : 0 ≤ I.serviceCost e remLoad := by
  have hd : 0 ≤ I.demand e := I.demand_nonneg e he
  exact mul_nonneg (I.len_nonneg e he) (by linarith [I.curbWeight_nonneg])

/-- Service cost is monotone in the remaining payload along any edge of `G`. -/
@[gcongr]
theorem serviceCost_mono {e : Sym2 V} (he : e ∈ G.edgeSet) {f₁ f₂ : ℝ} (hf : f₁ ≤ f₂) :
    I.serviceCost e f₁ ≤ I.serviceCost e f₂ := by
  rw [serviceCost_def, serviceCost_def]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (add_le_add_right hf _) _) (I.len_nonneg e he)

/-- Service cost at pre-traversal load `remLoad` is at most deadheading cost at `remLoad` on
every edge of `G`. -/
theorem serviceCost_le_deadheadCost {e : Sym2 V} (he : e ∈ G.edgeSet) (remLoad : ℝ) :
    I.serviceCost e remLoad ≤ I.deadheadCost e remLoad := by
  rw [serviceCost_def, deadheadCost_def]
  have hd : 0 ≤ I.demand e := I.demand_nonneg e he
  exact mul_le_mul_of_nonneg_left (by linarith) (I.len_nonneg e he)

/-- Symmetric nonnegative vertex-pair edge length weight on `G`, equal to `I.len s(u, v)` on
adjacent vertices and `0` otherwise. -/
noncomputable def adjLen [DecidableRel G.Adj] (u v : V) : ℝ :=
  if G.Adj u v then I.len s(u, v) else 0

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.adjLen`. -/
lemma adjLen_def [DecidableRel G.Adj] (u v : V) :
    I.adjLen u v = if G.Adj u v then I.len s(u, v) else 0 := by
  rfl

/-- On adjacent vertices `G.Adj u v`, `I.adjLen u v` equals `I.len s(u, v)`. -/
@[simp, grind =]
lemma adjLen_of_adj [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    I.adjLen u v = I.len s(u, v) := by
  simp only [adjLen_def, h, ↓reduceIte]

/-- On non-adjacent vertices `¬G.Adj u v`, `I.adjLen u v` equals `0`. -/
@[simp, grind =]
lemma adjLen_of_not_adj [DecidableRel G.Adj] {u v : V} (h : ¬G.Adj u v) :
    I.adjLen u v = 0 := by
  simp only [adjLen_def, h, ↓reduceIte]

/-- On any vertex `u`, the diagonal weight `I.adjLen u u` is `0`. -/
@[grind =]
lemma adjLen_self [DecidableRel G.Adj] (u : V) : I.adjLen u u = 0 :=
  I.adjLen_of_not_adj (G.loopless.irrefl u)

/-- `I.adjLen` is symmetric in its vertex arguments. -/
theorem adjLen_symm [DecidableRel G.Adj] (u v : V) : I.adjLen u v = I.adjLen v u := by
  by_cases h : G.Adj u v
  · rw [I.adjLen_of_adj h, I.adjLen_of_adj h.symm, Sym2.eq_swap]
  · rw [I.adjLen_of_not_adj h, I.adjLen_of_not_adj (fun h' ↦ h h'.symm)]

/-- `I.adjLen` is everywhere nonnegative. -/
theorem adjLen_nonneg [DecidableRel G.Adj] (u v : V) : 0 ≤ I.adjLen u v := by
  by_cases h : G.Adj u v
  · rw [I.adjLen_of_adj h]; exact I.len_adj_nonneg h
  · rw [I.adjLen_of_not_adj h]

/-- Total edge demand `Q = ∑_{e ∈ E} q_e` of a finite CPP-LC instance. -/
noncomputable def totalDemand [Fintype V] [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, I.demand e

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.totalDemand`. -/
lemma totalDemand_def [Fintype V] [DecidableRel G.Adj] :
    I.totalDemand = ∑ e ∈ G.edgeFinset, I.demand e := by
  rfl

/-- Total demand is nonnegative. -/
theorem totalDemand_nonneg [Fintype V] [DecidableRel G.Adj] : 0 ≤ I.totalDemand :=
  Finset.sum_nonneg fun e he ↦ I.demand_nonneg e (mem_edgeFinset.mp he)

end BasicAPI

section ShortestDist

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (I : CppLcInstance G)

/-- Shortest-path walk distance between two vertices under edge lengths `I.adjLen`. -/
noncomputable def shortestDist (u v : V) : ℝ := G.weightedDist I.adjLen u v

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.shortestDist`. -/
lemma shortestDist_def (u v : V) : I.shortestDist u v = G.weightedDist I.adjLen u v := by
  rfl

/-- Shortest-path distance is nonnegative. -/
theorem shortestDist_nonneg (u v : V) : 0 ≤ I.shortestDist u v :=
  weightedDist_nonneg (fun _ _ _ ↦ I.adjLen_nonneg _ _) u v

/-- Shortest-path distance from any vertex to itself is `0`. -/
@[simp, grind =]
theorem shortestDist_self (u : V) : I.shortestDist u u = 0 :=
  weightedDist_self (fun _ _ _ ↦ I.adjLen_nonneg _ _) u

/-- Shortest-path distance is symmetric. -/
theorem shortestDist_symm (u v : V) : I.shortestDist u v = I.shortestDist v u :=
  weightedDist_symm I.adjLen_symm u v

/-- Triangle inequality for `shortestDist` on a connected graph. -/
theorem shortestDist_triangle (hG : G.Connected) (u v z : V) :
    I.shortestDist u z ≤ I.shortestDist u v + I.shortestDist v z :=
  weightedDist_triangle hG (fun _ _ _ ↦ I.adjLen_nonneg _ _) u v z

/-- Shortest-path distance between walk endpoints is at most the walk weight under `I.adjLen`. -/
theorem shortestDist_le_walk_weight {u v : V} (p : G.Walk u v) :
    I.shortestDist u v ≤ p.weight I.adjLen :=
  weightedDist_le_weight (fun _ _ _ ↦ I.adjLen_nonneg _ _) p

/-- On a finite connected graph with nonnegative (possibly zero) edge lengths, every pair of
vertices is joined by a simple path whose weight attains `I.shortestDist u v`. -/
theorem exists_isPath_weight_eq_shortestDist [Finite V] (hG : G.Connected) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.weight I.adjLen = I.shortestDist u v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne : (Finset.univ : Finset (G.Path u v)).Nonempty := by
    obtain ⟨w⟩ := hG u v
    exact ⟨w.toPath, Finset.mem_univ _⟩
  obtain ⟨p, -, hp_min⟩ := Finset.exists_min_image (Finset.univ : Finset (G.Path u v))
    (fun q ↦ (q : G.Walk u v).weight I.adjLen) hne
  refine ⟨(p : G.Walk u v), p.property,
    le_antisymm ?_ (I.shortestDist_le_walk_weight (p : G.Walk u v))⟩
  refine le_csInf ⟨(p : G.Walk u v).weight I.adjLen, (p : G.Walk u v), rfl⟩ fun _ ⟨q, hq⟩ ↦
    hq ▸ (hp_min q.toPath (Finset.mem_univ _)).trans
      (q.weight_bypass_le fun _ _ _ ↦ I.adjLen_nonneg _ _)

end ShortestDist

end CppLcInstance

section CoveringWalks

variable {V : Type*} {G : SimpleGraph V}

/-- A closed walk `w : G.Walk v₀ v₀` is a covering tour on `G` if every edge of `G` appears in
`w.edges`. -/
def IsCoveringTour (G : SimpleGraph V) (v₀ : V) (w : G.Walk v₀ v₀) : Prop :=
  ∀ e ∈ G.edgeSet, e ∈ w.edges

/-- Definitional equality for `PaperLib.SimpleGraph.IsCoveringTour`. -/
lemma isCoveringTour_def (G : SimpleGraph V) (v₀ : V) (w : G.Walk v₀ v₀) :
    IsCoveringTour G v₀ w = ∀ e ∈ G.edgeSet, e ∈ w.edges := by
  rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsCoveringTour`. -/
lemma isCoveringTour_iff (G : SimpleGraph V) (v₀ : V) (w : G.Walk v₀ v₀) :
    IsCoveringTour G v₀ w ↔ ∀ e ∈ G.edgeSet, e ∈ w.edges := by
  rfl

/-- Every edge of `G` appears in the edge list of a covering tour. -/
lemma IsCoveringTour.mem_edges {v₀ : V} {w : G.Walk v₀ v₀} (hw : IsCoveringTour G v₀ w)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : e ∈ w.edges :=
  hw e he

/-- Every closed walk on the edgeless graph is a covering tour. -/
@[simp]
theorem isCoveringTour_bot (v₀ : V) (w : (⊥ : SimpleGraph V).Walk v₀ v₀) :
    IsCoveringTour (⊥ : SimpleGraph V) v₀ w := by
  intro e he
  simp only [edgeSet_bot, Set.mem_empty_iff_false] at he

/-- Reversing a closed walk preserves the covering tour property. -/
@[simp]
theorem isCoveringTour_reverse {v₀ : V} (w : G.Walk v₀ v₀) :
    IsCoveringTour G v₀ w.reverse ↔ IsCoveringTour G v₀ w := by
  simp only [isCoveringTour_iff, Walk.edges_reverse, List.mem_reverse]

/-- Auxiliary state transition for traversing a list of darts under the first-traversal-is-service
semantics, tracking `(cost, served, remLoad)`. -/
@[expose]
noncomputable def walkTraversalAux [DecidableEq V] (I : CppLcInstance G) :
    ℝ × Finset (Sym2 V) × ℝ → List G.Dart → ℝ × Finset (Sym2 V) × ℝ
  | st, [] => st
  | (cost, served, remLoad), d :: ds =>
    if d.edge ∈ served then
      walkTraversalAux I (cost + I.deadheadCost d.edge remLoad, served, remLoad) ds
    else
      walkTraversalAux I
        (cost + I.serviceCost d.edge remLoad, insert d.edge served, remLoad - I.demand d.edge) ds

/-- Empty-list base equation for `PaperLib.SimpleGraph.walkTraversalAux`. -/
@[simp, grind =]
lemma walkTraversalAux_nil [DecidableEq V] (I : CppLcInstance G)
    (st : ℝ × Finset (Sym2 V) × ℝ) : walkTraversalAux I st [] = st := by
  rfl

/-- Step equation for `walkTraversalAux` when the current dart edge is already in `served`. -/
@[simp]
lemma walkTraversalAux_cons_mem [DecidableEq V] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) {d : G.Dart}
    (hd : d.edge ∈ served) (ds : List G.Dart) :
    walkTraversalAux I (cost, served, remLoad) (d :: ds) =
      walkTraversalAux I (cost + I.deadheadCost d.edge remLoad, served, remLoad) ds := by
  simp only [walkTraversalAux, hd, ↓reduceIte]

/-- Step equation for `walkTraversalAux` when the current dart edge is not yet in `served`. -/
@[simp]
lemma walkTraversalAux_cons_notMem [DecidableEq V] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) {d : G.Dart}
    (hd : d.edge ∉ served) (ds : List G.Dart) :
    walkTraversalAux I (cost, served, remLoad) (d :: ds) =
      walkTraversalAux I
        (cost + I.serviceCost d.edge remLoad, insert d.edge served, remLoad - I.demand d.edge)
        ds := by
  simp only [walkTraversalAux, hd, ↓reduceIte]

/-- Compatibility of `walkTraversalAux` with dart-list concatenation. -/
lemma walkTraversalAux_append [DecidableEq V] (I : CppLcInstance G)
    (st : ℝ × Finset (Sym2 V) × ℝ) (ds₁ ds₂ : List G.Dart) :
    walkTraversalAux I st (ds₁ ++ ds₂) =
      walkTraversalAux I (walkTraversalAux I st ds₁) ds₂ := by
  induction ds₁ generalizing st with
  | nil => rfl
  | cons d ds₁ ih =>
    rcases st with ⟨c, s, l⟩
    by_cases hd : d.edge ∈ s
    · rw [List.cons_append, walkTraversalAux_cons_mem I c s l hd,
        walkTraversalAux_cons_mem I c s l hd, ih]
    · rw [List.cons_append, walkTraversalAux_cons_notMem I c s l hd,
        walkTraversalAux_cons_notMem I c s l hd, ih]

/-- Edges serviced during `walkTraversalAux` equal `served` united with the traversed dart edges. -/
lemma walkTraversalAux_served [DecidableEq V] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) (ds : List G.Dart) :
    (walkTraversalAux I (cost, served, remLoad) ds).2.1 =
      served ∪ (ds.map Dart.edge).toFinset := by
  induction ds generalizing cost served remLoad with
  | nil => simp only [walkTraversalAux_nil, List.map_nil, List.toFinset_nil, Finset.union_empty]
  | cons d ds ih =>
    by_cases hd : d.edge ∈ served
    · rw [walkTraversalAux_cons_mem I cost served remLoad hd ds, ih]
      ext e
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h ↦ h.imp_right Or.inr,
        fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (· ▸ Or.inl hd) Or.inr⟩
    · rw [walkTraversalAux_cons_notMem I cost served remLoad hd ds, ih]
      ext e
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto

private lemma walkTraversalAux_remLoad_add_sum_served [DecidableEq V] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) (ds : List G.Dart) :
    (walkTraversalAux I (cost, served, remLoad) ds).2.2 +
        ∑ e ∈ (walkTraversalAux I (cost, served, remLoad) ds).2.1, I.demand e =
      remLoad + ∑ e ∈ served, I.demand e := by
  induction ds generalizing cost served remLoad with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d.edge ∈ served
    · rw [walkTraversalAux_cons_mem I cost served remLoad hd ds]
      exact ih _ _ _
    · rw [walkTraversalAux_cons_notMem I cost served remLoad hd ds, ih, Finset.sum_insert hd]
      ring

private lemma walkTraversalAux_cost_nonneg_of_eq [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (I : CppLcInstance G)
    (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ) (ds : List G.Dart)
    (hc : 0 ≤ cost) (hs : served ⊆ G.edgeFinset)
    (hl : remLoad + ∑ e ∈ served, I.demand e = I.totalDemand) :
    0 ≤ (walkTraversalAux I (cost, served, remLoad) ds).1 := by
  induction ds generalizing cost served remLoad with
  | nil => exact hc
  | cons d ds ih =>
    have hrem_eq : remLoad = ∑ e ∈ G.edgeFinset \ served, I.demand e := by
      have hsplit := Finset.sum_sdiff hs (f := I.demand)
      rw [← I.totalDemand_def] at hsplit
      linarith
    have hrem_nonneg : 0 ≤ remLoad := by
      rw [hrem_eq]
      exact Finset.sum_nonneg fun e he ↦
        I.demand_nonneg e (mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
    by_cases hd : d.edge ∈ served
    · rw [walkTraversalAux_cons_mem I cost served remLoad hd ds]
      exact ih _ served remLoad
        (add_nonneg hc (I.deadheadCost_nonneg d.edge_mem hrem_nonneg)) hs hl
    · have hd_sdiff : d.edge ∈ G.edgeFinset \ served :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr d.edge_mem, hd⟩
      have hd_le : I.demand d.edge ≤ remLoad := by
        rw [hrem_eq]
        exact Finset.single_le_sum (fun e he ↦
          I.demand_nonneg e (mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)) hd_sdiff
      rw [walkTraversalAux_cons_notMem I cost served remLoad hd ds]
      refine ih _ (insert d.edge served) (remLoad - I.demand d.edge)
        (add_nonneg hc (I.serviceCost_nonneg d.edge_mem hd_le))
        (Finset.insert_subset (mem_edgeFinset.mpr d.edge_mem) hs) ?_
      rw [Finset.sum_insert hd]
      linarith

/-- Traversing a walk whose edges all lie in `served` incurs pure deadheading cost at fixed load
`remLoad`. -/
lemma walkTraversalAux_of_forall_mem [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (cost : ℝ) (served : Finset (Sym2 V)) (remLoad : ℝ)
    {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ served) :
    walkTraversalAux I (cost, served, remLoad) p.darts =
      (cost + p.weight I.adjLen * (I.curbWeight + remLoad), served, remLoad) := by
  induction p generalizing cost with
  | nil => simp only [Walk.darts_nil, walkTraversalAux_nil, Walk.weight_nil, zero_mul, add_zero]
  | @cons a b c hadj p ih =>
    have hmem : s(a, b) ∈ served := hp s(a, b) (by simp only [Walk.edges_cons, List.mem_cons,
      true_or])
    have hd_edge : (⟨(a, b), hadj⟩ : G.Dart).edge = s(a, b) := rfl
    rw [Walk.darts_cons, walkTraversalAux_cons_mem I cost served remLoad (hd_edge ▸ hmem),
      ih _ (fun e he ↦ hp e (by simp only [Walk.edges_cons, List.mem_cons, he, or_true])),
      Walk.weight_cons, I.adjLen_of_adj hadj, hd_edge, I.deadheadCost_def]
    have hcost :
        cost + I.len s(a, b) * (I.curbWeight + remLoad) +
            p.weight I.adjLen * (I.curbWeight + remLoad) =
          cost + (I.len s(a, b) + p.weight I.adjLen) * (I.curbWeight + remLoad) := by
      ring
    rw [hcost]

/-- Final traversal state `(cost, served, remLoad)` along `w.darts` starting from
`(0, ∅, I.totalDemand)`. -/
noncomputable def CppLcInstance.walkTraversal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : ℝ × Finset (Sym2 V) × ℝ :=
  walkTraversalAux I (0, ∅, I.totalDemand) w.darts

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.walkTraversal`. -/
lemma CppLcInstance.walkTraversal_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkTraversal w = walkTraversalAux I (0, ∅, I.totalDemand) w.darts := by
  rfl

/-- Traversal state of the trivial empty walk `Walk.nil`. -/
@[simp]
lemma CppLcInstance.walkTraversal_nil [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (u : V) :
    I.walkTraversal (Walk.nil : G.Walk u u) = (0, ∅, I.totalDemand) := by
  rw [CppLcInstance.walkTraversal_def, Walk.darts_nil, walkTraversalAux_nil]

/-- Total load-dependent traversal cost of walk `w` under first-traversal-is-service semantics. -/
noncomputable def CppLcInstance.walkCost [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : ℝ := (I.walkTraversal w).1

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.walkCost`. -/
lemma CppLcInstance.walkCost_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkCost w = (I.walkTraversal w).1 := by
  rfl

/-- The traversal cost of the empty walk `Walk.nil` is `0`. -/
@[simp]
lemma CppLcInstance.walkCost_nil [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (u : V) :
    I.walkCost (Walk.nil : G.Walk u u) = 0 := by
  rw [CppLcInstance.walkCost_def, CppLcInstance.walkTraversal_nil]

/-- Set of edges serviced during the traversal of walk `w`. -/
noncomputable def CppLcInstance.walkFinalServed [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : Finset (Sym2 V) :=
  (I.walkTraversal w).2.1

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.walkFinalServed`. -/
lemma CppLcInstance.walkFinalServed_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkFinalServed w = (I.walkTraversal w).2.1 := by
  rfl

/-- The serviced edge set of the empty walk `Walk.nil` is `∅`. -/
@[simp]
lemma CppLcInstance.walkFinalServed_nil [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (u : V) :
    I.walkFinalServed (Walk.nil : G.Walk u u) = ∅ := by
  rw [CppLcInstance.walkFinalServed_def, CppLcInstance.walkTraversal_nil]

/-- Vehicle payload remaining at the end of walk `w`. -/
noncomputable def CppLcInstance.walkFinalLoad [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : ℝ := (I.walkTraversal w).2.2

/-- Definitional formula for `PaperLib.SimpleGraph.CppLcInstance.walkFinalLoad`. -/
lemma CppLcInstance.walkFinalLoad_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkFinalLoad w = (I.walkTraversal w).2.2 := by
  rfl

/-- The remaining payload after the empty walk `Walk.nil` equals `I.totalDemand`. -/
@[simp]
lemma CppLcInstance.walkFinalLoad_nil [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (u : V) :
    I.walkFinalLoad (Walk.nil : G.Walk u u) = I.totalDemand := by
  rw [CppLcInstance.walkFinalLoad_def, CppLcInstance.walkTraversal_nil]

/-- Load conservation along any walk: remaining load plus serviced edge demands equals
`I.totalDemand`. -/
theorem CppLcInstance.walkTraversal_remLoad_add_sum_served [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (I : CppLcInstance G) {u v : V} (w : G.Walk u v) :
    I.walkFinalLoad w + ∑ e ∈ I.walkFinalServed w, I.demand e = I.totalDemand := by
  rw [CppLcInstance.walkFinalLoad_def, CppLcInstance.walkFinalServed_def,
    CppLcInstance.walkTraversal_def]
  have hcons := walkTraversalAux_remLoad_add_sum_served I 0 ∅ I.totalDemand w.darts
  simpa only [Finset.sum_empty, add_zero] using hcons

/-- A covering closed walk services every edge of `G`. -/
theorem CppLcInstance.walkFinalServed_eq_edgeFinset_of_isCoveringTour [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (I : CppLcInstance G) {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : IsCoveringTour G v₀ w) : I.walkFinalServed w = G.edgeFinset := by
  rw [CppLcInstance.walkFinalServed_def, CppLcInstance.walkTraversal_def, walkTraversalAux_served]
  ext e
  simp only [Finset.empty_union, List.mem_toFinset, List.mem_map, mem_edgeFinset]
  exact ⟨fun ⟨d, _, hd⟩ ↦ hd ▸ d.edge_mem, fun he ↦ by
    have hed := hw e he
    rwa [Walk.edges_eq_map_darts, List.mem_map] at hed⟩

/-- A covering closed walk finishes with zero remaining vehicle load. -/
theorem CppLcInstance.walkFinalLoad_eq_zero_of_isCoveringTour [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (I : CppLcInstance G) {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : IsCoveringTour G v₀ w) : I.walkFinalLoad w = 0 := by
  have hcons := I.walkTraversal_remLoad_add_sum_served w
  rw [I.walkFinalServed_eq_edgeFinset_of_isCoveringTour hw, ← I.totalDemand_def] at hcons
  linarith

/-- The traversal cost of any walk is nonnegative. -/
theorem CppLcInstance.walkCost_nonneg [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {u v : V} (w : G.Walk u v) : 0 ≤ I.walkCost w := by
  rw [CppLcInstance.walkCost_def, CppLcInstance.walkTraversal_def]
  exact walkTraversalAux_cost_nonneg_of_eq I 0 ∅ I.totalDemand w.darts le_rfl
    (Finset.empty_subset _) (by simp only [Finset.sum_empty, add_zero])

/-- Every finite connected graph admits a covering closed walk starting and ending at any given
vertex `v₀`. -/
theorem exists_isCoveringTour [Finite V] (hG : G.Connected) (v₀ : V) :
    ∃ w : G.Walk v₀ v₀, IsCoveringTour G v₀ w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsub : ∀ s : Finset (Sym2 V),
      (↑s : Set (Sym2 V)) ⊆ G.edgeSet → ∃ w : G.Walk v₀ v₀, ∀ e ∈ s, e ∈ w.edges := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      exact ⟨Walk.nil, fun _ he ↦ by simp only [Finset.notMem_empty] at he⟩
    | @insert e s _ ih =>
      intro hsub
      obtain ⟨w₁, hw₁⟩ := ih (Set.Subset.trans
        (Finset.coe_subset.mpr (Finset.subset_insert e s)) hsub)
      have heG : e ∈ G.edgeSet := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self e s))
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := heG
        obtain ⟨p⟩ := hG v₀ u
        let loop : G.Walk v₀ v₀ := p.append (Walk.cons hadj (Walk.cons hadj.symm p.reverse))
        refine ⟨w₁.append loop, fun e' he' ↦ ?_⟩
        rw [Walk.edges_append, List.mem_append]
        rcases Finset.mem_insert.mp he' with rfl | he_s
        · exact Or.inr (by
            simp only [loop, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons,
              true_or, or_true])
        · exact Or.inl (hw₁ e' he_s)
  obtain ⟨w, hw⟩ := hsub G.edgeFinset (by simp only [coe_edgeFinset, Set.Subset.rfl])
  exact ⟨w, fun e he ↦ hw e (mem_edgeFinset.mpr he)⟩

end CoveringWalks

section SegmentedTours

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- A segmented tour representation of a covering route on a nonempty-edge finite graph `G`:
an injective enumeration `serviceDart` of all `m = G.edgeFinset.card` edges as oriented darts
(starting at `I.depot`), together with a deadheading walk after each serviced edge whose edges have
already been serviced in the same or an earlier segment. -/
structure SegmentedTour (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card) where
  /-- Oriented service darts for each segment `0, ..., m - 1`. -/
  serviceDart : Fin G.edgeFinset.card → G.Dart
  /-- Distinct segments service distinct edges of `G`. -/
  edge_injective : Function.Injective (fun k ↦ (serviceDart k).edge)
  /-- The first serviced edge begins at the depot. -/
  fst_zero : (serviceDart ⟨0, hm⟩).fst = I.depot
  /-- Deadheading walk from the end of segment `k` to the start of segment `k + 1` (or back to
  the depot when `k + 1 = m`). -/
  deadheadWalk : ∀ k : Fin G.edgeFinset.card,
    G.Walk (serviceDart k).snd
      (if h : k.val + 1 < G.edgeFinset.card then
        (serviceDart ⟨k.val + 1, h⟩).fst
      else I.depot)
  /-- Precedence constraint: every edge deadheaded in segment `k` was serviced in segment
  `l ≤ k`. -/
  deadhead_mem_prefix : ∀ (k : Fin G.edgeFinset.card) {e : Sym2 V},
    e ∈ (deadheadWalk k).edges → ∃ l ≤ k, e = (serviceDart l).edge

namespace SegmentedTour

variable {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}

/-- Target start vertex following the deadheading walk of segment `k`. -/
@[expose]
def nextStart (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) : V :=
  if h : k.val + 1 < G.edgeFinset.card then
    (S.serviceDart ⟨k.val + 1, h⟩).fst
  else I.depot

/-- Definitional formula for `PaperLib.SimpleGraph.SegmentedTour.nextStart`. -/
lemma nextStart_def (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.nextStart k =
      if h : k.val + 1 < G.edgeFinset.card then (S.serviceDart ⟨k.val + 1, h⟩).fst
      else I.depot := by
  rfl

/-- When `k + 1 < m`, the next start vertex after segment `k` is `(S.serviceDart ⟨k + 1, h⟩).fst`.
-/
lemma nextStart_of_lt (S : SegmentedTour I hm) {k : Fin G.edgeFinset.card}
    (h : k.val + 1 < G.edgeFinset.card) :
    S.nextStart k = (S.serviceDart ⟨k.val + 1, h⟩).fst := by
  simp only [nextStart_def, h, ↓reduceDIte]

/-- When `¬ k + 1 < m` (the final segment), the next start vertex returns to `I.depot`. -/
lemma nextStart_of_not_lt (S : SegmentedTour I hm) {k : Fin G.edgeFinset.card}
    (h : ¬k.val + 1 < G.edgeFinset.card) : S.nextStart k = I.depot := by
  simp only [nextStart_def, h, ↓reduceDIte]

/-- The `serviceDart` edges biject onto `G.edgeFinset`. -/
theorem image_serviceDart_edge_eq [DecidableEq V] (S : SegmentedTour I hm) :
    Finset.univ.image (fun k ↦ (S.serviceDart k).edge) = G.edgeFinset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rintro _ he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact mem_edgeFinset.mpr (S.serviceDart k).edge_mem
  · rw [Finset.card_image_of_injective _ S.edge_injective, Finset.card_fin]

/-- Every edge of `G` is serviced at a unique segment index. -/
theorem mem_image_serviceDart_edge (S : SegmentedTour I hm) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ k : Fin G.edgeFinset.card, (S.serviceDart k).edge = e := by
  classical
  have he' : e ∈ Finset.univ.image (fun k ↦ (S.serviceDart k).edge) := by
    rw [S.image_serviceDart_edge_eq]
    exact mem_edgeFinset.mpr he
  rcases Finset.mem_image.mp he' with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- Sum of demands over all serviced darts equals `I.totalDemand`. -/
theorem sum_demand_serviceDart (S : SegmentedTour I hm) :
    ∑ k : Fin G.edgeFinset.card, I.demand (S.serviceDart k).edge = I.totalDemand := by
  classical
  rw [I.totalDemand_def]
  conv_rhs => rw [← S.image_serviceDart_edge_eq]
  symm
  rw [Finset.sum_image]
  exact fun _ _ _ _ hab ↦ S.edge_injective hab

/-- Vehicle payload immediately before servicing segment `k`. -/
noncomputable def loadBefore (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) : ℝ :=
  I.totalDemand - ∑ l ∈ Finset.univ.filter (· < k), I.demand (S.serviceDart l).edge

/-- Definitional formula for `PaperLib.SimpleGraph.SegmentedTour.loadBefore`. -/
lemma loadBefore_def (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.loadBefore k =
      I.totalDemand - ∑ l ∈ Finset.univ.filter (· < k), I.demand (S.serviceDart l).edge := by
  rfl

/-- Vehicle payload immediately after servicing segment `k` (during `S.deadheadWalk k`). -/
noncomputable def loadAfter (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) : ℝ :=
  I.totalDemand - ∑ l ∈ Finset.univ.filter (· ≤ k), I.demand (S.serviceDart l).edge

/-- Definitional formula for `PaperLib.SimpleGraph.SegmentedTour.loadAfter`. -/
lemma loadAfter_def (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.loadAfter k =
      I.totalDemand - ∑ l ∈ Finset.univ.filter (· ≤ k), I.demand (S.serviceDart l).edge := by
  rfl

/-- Before servicing segment `0`, the vehicle carries the full total demand `I.totalDemand`. -/
lemma loadBefore_zero (S : SegmentedTour I hm) :
    S.loadBefore ⟨0, hm⟩ = I.totalDemand := by
  have hempty : Finset.univ.filter (· < (⟨0, hm⟩ : Fin G.edgeFinset.card)) = ∅ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.notMem_empty,
      iff_false, not_lt]
    exact Nat.zero_le l.val
  rw [loadBefore_def, hempty, Finset.sum_empty, sub_zero]

/-- Servicing segment `k` reduces the remaining vehicle payload by
`I.demand (S.serviceDart k).edge`. -/
lemma loadAfter_eq_loadBefore_sub (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    S.loadAfter k = S.loadBefore k - I.demand (S.serviceDart k).edge := by
  have hfilt : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt,
      eq_comm]
  have hnot : k ∉ Finset.univ.filter (· < k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, and_false, not_false_eq_true]
  rw [loadAfter_def, loadBefore_def, hfilt, Finset.sum_insert hnot]
  ring

/-- For `k + 1 < m`, the payload before segment `k + 1` equals the payload after segment `k`. -/
lemma loadBefore_succ (S : SegmentedTour I hm) {k : Fin G.edgeFinset.card}
    (h : k.val + 1 < G.edgeFinset.card) : S.loadBefore ⟨k.val + 1, h⟩ = S.loadAfter k := by
  have hfilt :
      Finset.univ.filter (· < (⟨k.val + 1, h⟩ : Fin G.edgeFinset.card)) =
        Finset.univ.filter (· ≤ k) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.lt_def, Fin.le_def]
    exact Nat.lt_succ_iff
  rw [loadBefore_def, loadAfter_def, hfilt]

/-- After servicing the final segment `m - 1`, the remaining vehicle payload is `0`. -/
theorem loadAfter_last (S : SegmentedTour I hm) :
    S.loadAfter ⟨G.edgeFinset.card - 1, Nat.sub_lt hm zero_lt_one⟩ = 0 := by
  have huniv :
      Finset.univ.filter (· ≤ (⟨G.edgeFinset.card - 1, Nat.sub_lt hm zero_lt_one⟩ :
          Fin G.edgeFinset.card)) = Finset.univ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    omega
  rw [loadAfter_def, huniv, S.sum_demand_serviceDart, sub_self]

/-- Vehicle payload immediately after servicing segment `k` is nonnegative. -/
lemma loadAfter_nonneg (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    0 ≤ S.loadAfter k := by
  rw [loadAfter_def, ← S.sum_demand_serviceDart]
  have hle :
      ∑ l ∈ Finset.univ.filter (· ≤ k), I.demand (S.serviceDart l).edge ≤
        ∑ l : Fin G.edgeFinset.card, I.demand (S.serviceDart l).edge :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ ↦ I.demand_nonneg _ (S.serviceDart l).edge_mem
  linarith

/-- Vehicle payload immediately before servicing segment `k` is nonnegative. -/
lemma loadBefore_nonneg (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    0 ≤ S.loadBefore k := by
  have hle := S.loadAfter_nonneg k
  rw [S.loadAfter_eq_loadBefore_sub] at hle
  linarith [I.demand_nonneg _ (S.serviceDart k).edge_mem]

/-- Pre-traversal payload before segment `k` is at least the demand of `(S.serviceDart k).edge`.
-/
lemma demand_le_loadBefore (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    I.demand (S.serviceDart k).edge ≤ S.loadBefore k := by
  have hle := S.loadAfter_nonneg k
  rw [S.loadAfter_eq_loadBefore_sub] at hle
  linarith

/-- Total cost of a segmented tour, summing service and deadheading costs across all `m`
segments. -/
noncomputable def segmentedTourCost (S : SegmentedTour I hm) : ℝ :=
  ∑ k : Fin G.edgeFinset.card,
    (I.serviceCost (S.serviceDart k).edge (S.loadBefore k) +
      (S.deadheadWalk k).weight I.adjLen * (I.curbWeight + S.loadAfter k))

/-- Definitional formula for `PaperLib.SimpleGraph.SegmentedTour.segmentedTourCost`. -/
lemma segmentedTourCost_def (S : SegmentedTour I hm) :
    S.segmentedTourCost =
      ∑ k : Fin G.edgeFinset.card,
        (I.serviceCost (S.serviceDart k).edge (S.loadBefore k) +
          (S.deadheadWalk k).weight I.adjLen * (I.curbWeight + S.loadAfter k)) := by
  rfl

/-- Total segmented tour cost is nonnegative. -/
theorem segmentedTourCost_nonneg (S : SegmentedTour I hm) : 0 ≤ S.segmentedTourCost := by
  rw [segmentedTourCost_def]
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · exact I.serviceCost_nonneg (S.serviceDart k).edge_mem (S.demand_le_loadBefore k)
  · exact mul_nonneg (Walk.weight_nonneg (fun _ _ _ ↦ I.adjLen_nonneg _ _) _)
      (add_nonneg I.curbWeight_nonneg (S.loadAfter_nonneg k))

end SegmentedTour

end SegmentedTours

section Examples

private def twoVertexInstance : CppLcInstance (⊤ : SimpleGraph (Fin 2)) where
  depot := 0
  len _ := 3
  demand _ := 2
  curbWeight := 1
  len_nonneg _ _ := by norm_num
  demand_nonneg _ _ := by norm_num
  curbWeight_nonneg := by norm_num

private lemma twoVertex_edgeFinset_card_pos :
    0 < (⊤ : SimpleGraph (Fin 2)).edgeFinset.card := by
  rw [Finset.card_pos]
  exact ⟨s(0, 1), mem_edgeFinset.mpr (by decide)⟩

private def twoVertexTour :
    SegmentedTour twoVertexInstance twoVertex_edgeFinset_card_pos where
  serviceDart _ := ⟨(0, 1), by decide⟩
  edge_injective a b _ := by
    have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    exact Fin.ext (by omega)
  fst_zero := rfl
  deadheadWalk k :=
    if h : k.val + 1 < (⊤ : SimpleGraph (Fin 2)).edgeFinset.card then
      absurd h (by
        have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
        omega)
    else
      Walk.cons (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 1 0) Walk.nil
  deadhead_mem_prefix k e he := by
    have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    split_ifs at he with h
    · omega
    · change e ∈ [s(1, 0)] at he
      rw [List.mem_singleton] at he
      exact ⟨k, le_rfl, he.trans Sym2.eq_swap⟩

private def twoVertexCoveringWalk : (⊤ : SimpleGraph (Fin 2)).Walk 0 0 :=
  Walk.cons (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 1 0) Walk.nil)

private lemma isCoveringTour_twoVertexCoveringWalk :
    IsCoveringTour (⊤ : SimpleGraph (Fin 2)) 0 twoVertexCoveringWalk := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := he
    have hu : u = 0 ∨ u = 1 := by
      rcases u with ⟨u, hu⟩
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    have hv : v = 0 ∨ v = 1 := by
      rcases v with ⟨v, hv⟩
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rw [twoVertexCoveringWalk, Walk.edges_cons, List.mem_cons]
      exact Or.inl rfl
    · rw [twoVertexCoveringWalk, Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons]
      exact Or.inr (Or.inl rfl)
    · exact absurd rfl huv

example :
    ∃ (I : CppLcInstance (⊤ : SimpleGraph (Fin 2)))
      (w : (⊤ : SimpleGraph (Fin 2)).Walk I.depot I.depot)
      (hm : 0 < (⊤ : SimpleGraph (Fin 2)).edgeFinset.card)
      (S : SegmentedTour I hm),
      IsCoveringTour (⊤ : SimpleGraph (Fin 2)) I.depot w ∧
        I.walkFinalLoad w = 0 ∧ 0 ≤ I.walkCost w ∧ 0 ≤ S.segmentedTourCost := by
  have hdep : twoVertexInstance.depot = 0 := rfl
  refine ⟨twoVertexInstance, hdep ▸ twoVertexCoveringWalk, twoVertex_edgeFinset_card_pos,
    twoVertexTour, ?_, ?_, twoVertexInstance.walkCost_nonneg _,
    twoVertexTour.segmentedTourCost_nonneg⟩
  · dsimp only [twoVertexInstance]
    exact isCoveringTour_twoVertexCoveringWalk
  · exact twoVertexInstance.walkFinalLoad_eq_zero_of_isCoveringTour
      (by dsimp only [twoVertexInstance]; exact isCoveringTour_twoVertexCoveringWalk)

end Examples

end PaperLib.SimpleGraph
