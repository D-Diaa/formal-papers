module

public import PaperLib.Analysis.MetricGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic.Linarith

/-!
# Continuous Graphs: Extended Path Metric, Combinatorial Correspondence, and Subtrees

This module develops the metric, combinatorial, and subgraph foundations for unit-length continuous
graphs and general metric multigraphs under standard Lean axioms on top of
`PaperLib.Analysis.MetricGraph.Metric` and `Mathlib.Combinatorics.SimpleGraph.Metric`:

1. **Extended shortest-path metric and connectivity components** (`PaperLib.MetricGraph.pathEDist`,
   `PaperLib.MetricGraph.AreConnected`, `PaperLib.MetricGraph.connectedComponent`,
   `PaperLib.MetricGraph.closedBall`): defines `pathEDist G x y : ℝ≥0∞` as the infimum of
   `ENNReal.ofReal γ.length` over all piecewise segment walks `γ` from `x` to `y` (taking the
   value `⊤` when no walk exists), establishes the extended metric axioms and agreement with
   `edist` on preconnected metric multigraphs, and defines connectivity components and closed metric
   balls.
2. **Combinatorial--continuous graph correspondence** (`PaperLib.MetricGraph.IsUnitGraph`,
   `PaperLib.MetricGraph.IsSimpleUnitGraph`, `PaperLib.SimpleGraph.toMetricGraph`,
   `PaperLib.SimpleGraph.toMetricGraphEdge`, `PaperLib.MetricGraph.toSimpleGraph`): associates to
   every simple graph `G : SimpleGraph V` its unit-length continuous realization
   `PaperLib.SimpleGraph.toMetricGraph G` ($\Gamma(G)$) and to every rayless unit-length metric
   graph $\Gamma$ its underlying simple graph `PaperLib.MetricGraph.toSimpleGraph Γ` ($G(\Gamma)$),
   proving isometric vertex embedding (`PaperLib.SimpleGraph.pathEDist_toMetricGraph_vertex`), exact
   point-to-point distance formulas, and round-trip isomorphism equivalence.
3. **Continuous paths, subgraphs, cycles, and subtrees** (`PaperLib.MetricGraph.IsContinuousPath`,
   `PaperLib.MetricGraph.IsContinuousSubgraph`, `PaperLib.MetricGraph.IsContinuousCycle`,
   `PaperLib.MetricGraph.IsContinuousSubtree`): defines continuous path segments, finite-union
   subgraphs, cycles, and cycle-free connected subtrees, and proves that closed subintervals along
   non-loop bounded edges are continuous subtrees.

## Main definitions

- `PaperLib.MetricGraph.pathEDist`, `PaperLib.MetricGraph.AreConnected`,
  `PaperLib.MetricGraph.connectedComponent`, `PaperLib.MetricGraph.IsConnectedSubset`,
  `PaperLib.MetricGraph.closedBall`
- `PaperLib.MetricGraph.IsUnitGraph`, `PaperLib.MetricGraph.IsSimpleUnitGraph`,
  `PaperLib.MetricGraph.toSimpleGraph`, `PaperLib.SimpleGraph.toMetricGraph`,
  `PaperLib.SimpleGraph.toMetricGraphEdge`, `PaperLib.SimpleGraph.Walk.toMetricGraphWalk`,
  `PaperLib.SimpleGraph.Walk.toSegWalk`, `PaperLib.MetricGraph.combIsoToMetricGraph`
- `PaperLib.MetricGraph.IsContinuousCurveOn`, `PaperLib.MetricGraph.IsPathConnectedSubset`,
  `PaperLib.MetricGraph.IsContinuousPath`, `PaperLib.MetricGraph.IsContinuousSubgraph`,
  `PaperLib.MetricGraph.IsContinuousCycle`, `PaperLib.MetricGraph.IsContinuousSubtree`

## Main results

- `PaperLib.MetricGraph.pathEDist_def`, `PaperLib.MetricGraph.pathEDist_self`,
  `PaperLib.MetricGraph.pathEDist_comm`, `PaperLib.MetricGraph.pathEDist_triangle`,
  `PaperLib.MetricGraph.pathEDist_eq_top_iff`, `PaperLib.MetricGraph.pathEDist_eq_edist`,
  `PaperLib.MetricGraph.pathEDist_edgeMap_le`
- `PaperLib.MetricGraph.mem_closedBall_iff`, `PaperLib.MetricGraph.closedBall_eq_metric_closedBall`
- `PaperLib.MetricGraph.IsUnitGraph.hasPosInfEdgeLen`,
  `PaperLib.SimpleGraph.instIsSimpleUnitGraphToMetricGraph`,
  `PaperLib.SimpleGraph.Walk.toSegWalk_def`, `PaperLib.SimpleGraph.pathEDist_toMetricGraph_vertex`,
  `PaperLib.SimpleGraph.pathEDist_toMetricGraph_vertex_edge`,
  `PaperLib.SimpleGraph.pathEDist_toMetricGraphEdge_self`,
  `PaperLib.SimpleGraph.pathEDist_toMetricGraph_edge_edge`,
  `PaperLib.SimpleGraph.isPreconnected_toMetricGraph_iff`,
  `PaperLib.SimpleGraph.isConnected_toMetricGraph_iff`,
  `PaperLib.SimpleGraph.toSimpleGraph_toMetricGraph`,
  `PaperLib.MetricGraph.combIsoToMetricGraph_vEquiv`,
  `PaperLib.MetricGraph.combIsoToMetricGraph_rayEquiv`,
  `PaperLib.MetricGraph.combIsoToMetricGraph_pointEquiv_vertex`
- `PaperLib.MetricGraph.isContinuousSubtree_edgeMap_Icc`

## References

- G. Berkolaiko and P. Kuchment, *Introduction to Quantum Graphs*, AMS, 2012,
  DOI `10.1090/surv/186`.
- Yu. V. Pokornyi and A. V. Borovskikh, *Differential Equations on Networks (Geometric Graphs)*,
  J. Math. Sci. **119**(6) (2004), 691–718, DOI `10.1023/b:joth.0000012752.77290.fa`.
- R. Diestel, *Graph Theory*, Springer, 2017, DOI `10.1007/978-3-662-53622-3`.
-/

public section

namespace PaperLib

open _root_.ENNReal _root_.Set

namespace MetricGraph

section ExtendedMetricAndBalls

variable {V BEdge Ray : Type*}

/-- Extended shortest-path distance `pathEDist G x y : ℝ≥0∞` between two points `x` and `y` of a
metric multigraph `G`, defined as the infimum of `ENNReal.ofReal γ.length` over all piecewise
segment walks `γ` from `x` to `y`, and equal to `⊤` when no walk connects `x` and `y`. -/
noncomputable def pathEDist (G : _root_.MetricGraph V BEdge Ray) (x y : G.Point) : ℝ≥0∞ :=
  ⨅ γ : G.SegWalk x y, ENNReal.ofReal γ.length

/-- Definitional expansion of `PaperLib.MetricGraph.pathEDist`. -/
lemma pathEDist_def (G : _root_.MetricGraph V BEdge Ray) (x y : G.Point) :
    pathEDist G x y = ⨅ γ : G.SegWalk x y, ENNReal.ofReal γ.length := by
  unfold pathEDist; rfl

/-- The extended shortest-path distance is bounded above by the length of any segment walk. -/
theorem pathEDist_le_ofReal_segWalk_length (G : _root_.MetricGraph V BEdge Ray) {x y : G.Point}
    (γ : G.SegWalk x y) : pathEDist G x y ≤ ENNReal.ofReal γ.length :=
  iInf_le (fun γ : G.SegWalk x y ↦ ENNReal.ofReal γ.length) γ

/-- Lower bound characterization for `PaperLib.MetricGraph.pathEDist`. -/
theorem le_pathEDist_iff_segWalk (G : _root_.MetricGraph V BEdge Ray) {x y : G.Point} {c : ℝ≥0∞} :
    c ≤ pathEDist G x y ↔ ∀ γ : G.SegWalk x y, c ≤ ENNReal.ofReal γ.length :=
  le_iInf_iff

/-- Reflexivity of `PaperLib.MetricGraph.pathEDist`. -/
@[simp, grind =]
theorem pathEDist_self (G : _root_.MetricGraph V BEdge Ray) (x : G.Point) :
    pathEDist G x x = 0 :=
  le_antisymm (by simpa using pathEDist_le_ofReal_segWalk_length G (.nil x)) bot_le

/-- Symmetry of `PaperLib.MetricGraph.pathEDist`. -/
theorem pathEDist_comm (G : _root_.MetricGraph V BEdge Ray) (x y : G.Point) :
    pathEDist G x y = pathEDist G y x := by
  refine le_antisymm ?_ ?_
  · rw [pathEDist_def G y x, le_iInf_iff]
    intro γ
    simpa using pathEDist_le_ofReal_segWalk_length G γ.reverse
  · rw [pathEDist_def G x y, le_iInf_iff]
    intro γ
    simpa using pathEDist_le_ofReal_segWalk_length G γ.reverse

/-- Triangle inequality for `PaperLib.MetricGraph.pathEDist`. -/
theorem pathEDist_triangle (G : _root_.MetricGraph V BEdge Ray) (x y z : G.Point) :
    pathEDist G x z ≤ pathEDist G x y + pathEDist G y z := by
  have h1 : ∀ γ₁ : G.SegWalk x y,
      pathEDist G x z ≤ ENNReal.ofReal γ₁.length + pathEDist G y z := by
    intro γ₁
    rw [← tsub_le_iff_left, pathEDist_def G y z, le_iInf_iff]
    intro γ₂
    rw [tsub_le_iff_left]
    calc pathEDist G x z
        ≤ ENNReal.ofReal (γ₁.append γ₂).length := pathEDist_le_ofReal_segWalk_length G _
      _ = ENNReal.ofReal γ₁.length + ENNReal.ofReal γ₂.length := by
          rw [_root_.MetricGraph.SegWalk.length_append,
            ENNReal.ofReal_add γ₁.length_nonneg γ₂.length_nonneg]
  rw [← tsub_le_iff_right, pathEDist_def G x y, le_iInf_iff]
  intro γ₁
  rw [tsub_le_iff_right]
  exact h1 γ₁

/-- `pathEDist G x y = ⊤` if and only if no piecewise segment walk joins `x` and `y`. -/
theorem pathEDist_eq_top_iff (G : _root_.MetricGraph V BEdge Ray) (x y : G.Point) :
    pathEDist G x y = ⊤ ↔ IsEmpty (G.SegWalk x y) := by
  simp [pathEDist_def, iInf_eq_top, isEmpty_iff]

/-- `pathEDist G x y < ⊤` if and only if some piecewise segment walk joins `x` and `y`. -/
theorem pathEDist_lt_top_iff (G : _root_.MetricGraph V BEdge Ray) (x y : G.Point) :
    pathEDist G x y < ⊤ ↔ Nonempty (G.SegWalk x y) := by
  rw [lt_top_iff_ne_top, ne_eq, pathEDist_eq_top_iff G, not_isEmpty_iff]

/-- Along any bounded edge `e`,
`pathEDist G (G.edgeMap e s) (G.edgeMap e t) ≤ ENNReal.ofReal |t - s|`. -/
theorem pathEDist_edgeMap_le (G : _root_.MetricGraph V BEdge Ray) (e : BEdge) (s t : ℝ) :
    pathEDist G (G.edgeMap e s) (G.edgeMap e t) ≤ ENNReal.ofReal |t - s| := by
  let s' := max 0 (min (G.edgeLen e) s)
  let t' := max 0 (min (G.edgeLen e) t)
  have hs' : s' ∈ Set.Icc 0 (G.edgeLen e) :=
    ⟨le_max_left _ _, max_le (G.edgeLen_nonneg e) (min_le_left _ _)⟩
  have ht' : t' ∈ Set.Icc 0 (G.edgeLen e) :=
    ⟨le_max_left _ _, max_le (G.edgeLen_nonneg e) (min_le_left _ _)⟩
  have hseg : pathEDist G (G.edgeMap e s') (G.edgeMap e t') ≤ ENNReal.ofReal |t' - s'| := by
    simpa using pathEDist_le_ofReal_segWalk_length G (.edgeSeg e s' t' hs' ht' (.nil _))
  rw [← G.edgeMap_clamp e s, ← G.edgeMap_clamp e t]
  refine hseg.trans (ENNReal.ofReal_le_ofReal ?_)
  exact ((abs_max_sub_max_le_max 0 _ 0 _).trans (by simp [abs_nonneg])).trans
    ((abs_min_sub_min_le_max (G.edgeLen e) t (G.edgeLen e) s).trans (by simp [abs_nonneg]))

/-- On a walk-preconnected metric multigraph, `pathEDist G x y` agrees with
`ENNReal.ofReal (dist x y)`. -/
theorem pathEDist_eq_ofReal_dist (G : _root_.MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (x y : G.Point) : pathEDist G x y = ENNReal.ofReal (dist x y) := by
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_ofReal_iff_toReal_le ((pathEDist_lt_top_iff G x y).mpr
      (_root_.MetricGraph.exists_segWalk (Fact.out : G.IsPreconnected) x y)).ne dist_nonneg]
    rw [G.dist_eq_sInf_walkLengths]
    refine le_csInf (G.walkLengths_nonempty x y) ?_
    rintro _ ⟨γ, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal γ.length_nonneg (pathEDist_le_ofReal_segWalk_length G γ)
  · rw [le_pathEDist_iff_segWalk]
    intro γ
    exact ENNReal.ofReal_le_ofReal (G.dist_le_segWalk_length γ)

/-- On a walk-preconnected metric multigraph with uniformly positive edge lengths,
`pathEDist G x y` agrees with `edist x y`. -/
@[simp, grind =]
theorem pathEDist_eq_edist (G : _root_.MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    [Fact G.HasPosInfEdgeLen] (x y : G.Point) : pathEDist G x y = edist x y := by
  rw [pathEDist_eq_ofReal_dist G x y, edist_dist]

/-- Two points `x` and `y` in `G.Point` lie in the same connectivity component if their extended
shortest-path distance is finite (`pathEDist G x y < ⊤`). -/
def AreConnected (G : _root_.MetricGraph V BEdge Ray) (x y : G.Point) : Prop :=
  pathEDist G x y < ⊤

/-- Definitional expansion of `PaperLib.MetricGraph.AreConnected`. -/
lemma areConnected_def (G : _root_.MetricGraph V BEdge Ray) (x y : G.Point) :
    AreConnected G x y = (pathEDist G x y < ⊤) := by
  unfold AreConnected; rfl

/-- Characterization of `PaperLib.MetricGraph.AreConnected` via existence of a segment walk. -/
@[simp, grind =]
lemma areConnected_iff (G : _root_.MetricGraph V BEdge Ray) (x y : G.Point) :
    AreConnected G x y ↔ Nonempty (G.SegWalk x y) :=
  pathEDist_lt_top_iff G x y

/-- Reflexivity of `PaperLib.MetricGraph.AreConnected`. -/
theorem AreConnected.refl (G : _root_.MetricGraph V BEdge Ray) (x : G.Point) :
    AreConnected G x x :=
  (areConnected_iff G x x).mpr ⟨.nil x⟩

/-- Symmetry of `PaperLib.MetricGraph.AreConnected`. -/
theorem AreConnected.symm {G : _root_.MetricGraph V BEdge Ray} {x y : G.Point}
    (h : AreConnected G x y) : AreConnected G y x := by
  rw [areConnected_def, pathEDist_comm]; exact h

/-- Transitivity of `PaperLib.MetricGraph.AreConnected`. -/
theorem AreConnected.trans {G : _root_.MetricGraph V BEdge Ray} {x y z : G.Point}
    (hxy : AreConnected G x y) (hyz : AreConnected G y z) : AreConnected G x z :=
  lt_of_le_of_lt (pathEDist_triangle G x y z) (ENNReal.add_lt_top.mpr ⟨hxy, hyz⟩)

/-- The connectivity component of a point `x : G.Point` in `G`. -/
def connectedComponent (G : _root_.MetricGraph V BEdge Ray) (x : G.Point) : Set G.Point :=
  {y | AreConnected G x y}

/-- Definitional expansion of `PaperLib.MetricGraph.connectedComponent`. -/
lemma connectedComponent_def (G : _root_.MetricGraph V BEdge Ray) (x : G.Point) :
    connectedComponent G x = {y | AreConnected G x y} := by
  unfold connectedComponent; rfl

/-- Membership characterization for `PaperLib.MetricGraph.connectedComponent`. -/
@[simp, grind =]
lemma mem_connectedComponent_iff (G : _root_.MetricGraph V BEdge Ray) {x y : G.Point} :
    y ∈ connectedComponent G x ↔ AreConnected G x y := by
  rw [connectedComponent_def]; rfl

/-- A subset `S : Set G.Point` is connected if all pairs of points in `S` have finite distance. -/
def IsConnectedSubset (G : _root_.MetricGraph V BEdge Ray) (S : Set G.Point) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, AreConnected G x y

/-- Definitional expansion of `PaperLib.MetricGraph.IsConnectedSubset`. -/
lemma isConnectedSubset_def (G : _root_.MetricGraph V BEdge Ray) (S : Set G.Point) :
    IsConnectedSubset G S = ∀ x ∈ S, ∀ y ∈ S, AreConnected G x y := by
  unfold IsConnectedSubset; rfl

/-- Every connectivity component `connectedComponent G x` is connected. -/
theorem isConnectedSubset_connectedComponent (G : _root_.MetricGraph V BEdge Ray) (x : G.Point) :
    IsConnectedSubset G (connectedComponent G x) :=
  fun _ hy _ hz ↦ hy.symm.trans hz

/-- Maximality of `connectedComponent G x`: any connected subset `S` containing `x` is contained
in `connectedComponent G x`. -/
theorem subset_connectedComponent_of_isConnectedSubset {G : _root_.MetricGraph V BEdge Ray}
    {S : Set G.Point} (hS : IsConnectedSubset G S) {x : G.Point} (hx : x ∈ S) :
    S ⊆ connectedComponent G x :=
  fun y hy ↦ hS x hx y hy

/-- Closed metric ball $B(p, r) = \{q \in G.\mathrm{Point} \mid \mathrm{pathEDist}(p, q) \le r\}$
centered at `p` of radius `r : ℝ`. -/
def closedBall (G : _root_.MetricGraph V BEdge Ray) (p : G.Point) (r : ℝ) : Set G.Point :=
  {q | pathEDist G p q ≤ ENNReal.ofReal r}

/-- Definitional expansion of `PaperLib.MetricGraph.closedBall`. -/
lemma closedBall_def (G : _root_.MetricGraph V BEdge Ray) (p : G.Point) (r : ℝ) :
    closedBall G p r = {q | pathEDist G p q ≤ ENNReal.ofReal r} := by
  unfold closedBall; rfl

/-- Membership characterization for `PaperLib.MetricGraph.closedBall`. -/
@[simp, grind =]
lemma mem_closedBall_iff (G : _root_.MetricGraph V BEdge Ray) {p q : G.Point} {r : ℝ} :
    q ∈ closedBall G p r ↔ pathEDist G p q ≤ ENNReal.ofReal r := by
  rw [closedBall_def]; rfl

/-- For `0 ≤ r`, every center `p` lies in `closedBall G p r`. -/
theorem mem_closedBall_self (G : _root_.MetricGraph V BEdge Ray) (p : G.Point) {r : ℝ}
    (_hr : 0 ≤ r) : p ∈ closedBall G p r := by
  simp

/-- Monotonicity of `PaperLib.MetricGraph.closedBall` in the radius `r`. -/
theorem closedBall_subset_closedBall (G : _root_.MetricGraph V BEdge Ray) (p : G.Point) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : closedBall G p r₁ ⊆ closedBall G p r₂ :=
  fun _ hq ↦ hq.trans (ENNReal.ofReal_le_ofReal hr)

/-- On a preconnected metric multigraph, `closedBall G p r` for `0 ≤ r` coincides with
`Metric.closedBall p r`. -/
theorem closedBall_eq_metric_closedBall (G : _root_.MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (p : G.Point) {r : ℝ} (hr : 0 ≤ r) :
    closedBall G p r = Metric.closedBall p r := by
  ext q
  rw [mem_closedBall_iff G, pathEDist_eq_ofReal_dist G p q, ENNReal.ofReal_le_ofReal_iff hr,
    Metric.mem_closedBall, dist_comm]

end ExtendedMetricAndBalls

section UnitGraphAndCorrespondence

variable {V BEdge : Type*}

/-- Typeclass asserting that a rayless metric multigraph `G` is a *unit-length continuous graph*,
i.e., every bounded edge `e` has length `G.edgeLen e = 1`. -/
class IsUnitGraph (G : _root_.MetricGraph V BEdge Empty) : Prop where
  /-- Every bounded edge has unit length `1`. -/
  edgeLen_eq_one : ∀ e : BEdge, G.edgeLen e = 1

/-- Every unit-length metric multigraph has uniformly positive edge lengths (`HasPosInfEdgeLen`). -/
theorem IsUnitGraph.hasPosInfEdgeLen (G : _root_.MetricGraph V BEdge Empty) [IsUnitGraph G] :
    G.HasPosInfEdgeLen :=
  ⟨1, one_pos, fun e ↦ (IsUnitGraph.edgeLen_eq_one (G := G) e).ge⟩

/-- Typeclass asserting that a rayless unit-length metric multigraph `G` is *simple* (has no
self-loops and no parallel edges between the same unordered pair of vertices). -/
class IsSimpleUnitGraph (G : _root_.MetricGraph V BEdge Empty) : Prop extends IsUnitGraph G where
  /-- No edge is a self-loop. -/
  loopless : ∀ e : BEdge, G.src e ≠ G.tgt e
  /-- At most one edge joins any unordered pair of vertices. -/
  simple : ∀ e₁ e₂ : BEdge, s(G.src e₁, G.tgt e₁) = s(G.src e₂, G.tgt e₂) → e₁ = e₂

/-- The underlying combinatorial simple graph $G(\Gamma)$ of a rayless metric graph $\Gamma$,
having vertex set `V` and an edge between distinct `u, v : V` iff $\Gamma$ has an edge with
endpoints `{u, v}`. -/
def toSimpleGraph (G : _root_.MetricGraph V BEdge Empty) : _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : BEdge, s(G.src e, G.tgt e) = s(u, v)
  symm := ⟨fun _ _ ⟨hne, e, he⟩ ↦ ⟨hne.symm, e, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Characterization of adjacency in `toSimpleGraph G`. -/
@[simp, grind =]
lemma toSimpleGraph_adj (G : _root_.MetricGraph V BEdge Empty) (u v : V) :
    (toSimpleGraph G).Adj u v ↔ u ≠ v ∧ ∃ e : BEdge, s(G.src e, G.tgt e) = s(u, v) := by
  unfold toSimpleGraph; rfl

end UnitGraphAndCorrespondence

end MetricGraph

namespace SimpleGraph

variable {V : Type*}

/-- The continuous realization $\Gamma(G)$ of a simple graph `G : SimpleGraph V`, defined as the
rayless unit-length metric graph on vertex set `V` with one edge of length `1` for each unordered
edge `e ∈ G.edgeSet`. -/
@[expose] noncomputable def toMetricGraph (G : _root_.SimpleGraph V) :
    _root_.MetricGraph V G.edgeSet Empty :=
  _root_.MetricGraph.ofEdgeLen (fun e ↦ e.1.out.1) (fun e ↦ e.1.out.2) (fun _ ↦ 1)
    (fun _ ↦ one_pos) Empty.elim

/-- Definitional expansion of `PaperLib.SimpleGraph.toMetricGraph`. -/
lemma toMetricGraph_def (G : _root_.SimpleGraph V) :
    toMetricGraph G = _root_.MetricGraph.ofEdgeLen (fun e ↦ e.1.out.1) (fun e ↦ e.1.out.2)
      (fun _ ↦ 1) (fun _ ↦ one_pos) Empty.elim := rfl

/-- Every bounded edge of `toMetricGraph G` has length `1`. -/
@[simp, grind =]
lemma toMetricGraph_edgeLen (G : _root_.SimpleGraph V) (e : G.edgeSet) :
    (toMetricGraph G).edgeLen e = 1 := rfl

/-- Unordered endpoints of edge `e` in `toMetricGraph G` coincide with `e.1`. -/
@[simp, grind =]
lemma toMetricGraph_endpoints (G : _root_.SimpleGraph V) (e : G.edgeSet) :
    s((toMetricGraph G).src e, (toMetricGraph G).tgt e) = e.1 :=
  Quot.out_eq e.1

private lemma toMetricGraph_adj_endpoints (G : _root_.SimpleGraph V) (e : G.edgeSet) :
    G.Adj ((toMetricGraph G).src e) ((toMetricGraph G).tgt e) := by
  rw [← G.mem_edgeSet, toMetricGraph_endpoints]
  exact e.2

/-- `toMetricGraph G` is a simple unit-length continuous graph. -/
instance instIsSimpleUnitGraphToMetricGraph (G : _root_.SimpleGraph V) :
    MetricGraph.IsSimpleUnitGraph (toMetricGraph G) where
  edgeLen_eq_one _ := rfl
  loopless e h := (toMetricGraph_adj_endpoints G e).ne h
  simple _ _ h := Subtype.ext <| by simpa [toMetricGraph_endpoints] using h

/-- Applying `PaperLib.MetricGraph.toSimpleGraph` to `toMetricGraph G` recovers `G`. -/
@[simp, grind =]
theorem toSimpleGraph_toMetricGraph (G : _root_.SimpleGraph V) :
    MetricGraph.toSimpleGraph (toMetricGraph G) = G := by
  ext u v
  simp only [MetricGraph.toSimpleGraph_adj, toMetricGraph_endpoints]
  refine ⟨fun ⟨_, e, he⟩ ↦ ?_, fun hadj ↦ ⟨hadj.ne, ⟨s(u, v), hadj⟩, rfl⟩⟩
  rw [← G.mem_edgeSet, ← he]; exact e.2

/-- Oriented continuous edge parameterization
`toMetricGraphEdge G h : ℝ → (toMetricGraph G).Point` associated with an adjacency
`h : G.Adj u v`, mapping `0 ↦ .vertex u` and `1 ↦ .vertex v`. -/
noncomputable def toMetricGraphEdge (G : _root_.SimpleGraph V) {u v : V} (h : G.Adj u v)
    (t : ℝ) : (toMetricGraph G).Point := by
  classical
  let e : G.edgeSet := ⟨s(u, v), h⟩
  exact if (toMetricGraph G).src e = u then (toMetricGraph G).edgeMap e t
    else (toMetricGraph G).edgeMap e (1 - t)

private lemma toMetricGraphEdge_endpoints_cases (G : _root_.SimpleGraph V) {u v : V}
    (h : G.Adj u v) :
    let e : G.edgeSet := ⟨s(u, v), h⟩
    ((toMetricGraph G).src e = u ∧ (toMetricGraph G).tgt e = v) ∨
      ((toMetricGraph G).src e = v ∧ (toMetricGraph G).tgt e = u ∧ u ≠ v) := by
  intro e
  have hs : s((toMetricGraph G).src e, (toMetricGraph G).tgt e) = s(u, v) :=
    toMetricGraph_endpoints G e
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2, h.ne⟩

/-- At `t = 0`, `toMetricGraphEdge G h 0` equals `.vertex u`. -/
@[simp, grind =]
theorem toMetricGraphEdge_zero (G : _root_.SimpleGraph V) {u v : V} (h : G.Adj u v) :
    toMetricGraphEdge G h 0 = .vertex u := by
  classical
  dsimp only [toMetricGraphEdge]
  rcases toMetricGraphEdge_endpoints_cases G h with ⟨hs, _⟩ | ⟨hs, ht, hne⟩
  · simp only [hs, ↓reduceIte, (toMetricGraph G).edgeMap_zero]
  · have hns : (toMetricGraph G).src ⟨s(u, v), h⟩ ≠ u := by rw [hs]; exact hne.symm
    simp only [hns, ↓reduceIte, sub_zero, ← toMetricGraph_edgeLen G ⟨s(u, v), h⟩,
      (toMetricGraph G).edgeMap_edgeLen, ht]

/-- At `t = 1`, `toMetricGraphEdge G h 1` equals `.vertex v`. -/
@[simp, grind =]
theorem toMetricGraphEdge_one (G : _root_.SimpleGraph V) {u v : V} (h : G.Adj u v) :
    toMetricGraphEdge G h 1 = .vertex v := by
  classical
  dsimp only [toMetricGraphEdge]
  rcases toMetricGraphEdge_endpoints_cases G h with ⟨hs, ht⟩ | ⟨hs, _, hne⟩
  · simp only [hs, ↓reduceIte, ← toMetricGraph_edgeLen G ⟨s(u, v), h⟩,
      (toMetricGraph G).edgeMap_edgeLen, ht]
  · split_ifs with h'
    · exact False.elim (hne (h'.symm.trans hs))
    · simp only [sub_self, (toMetricGraph G).edgeMap_zero, hs]

/-- Reversing orientation of an adjacency replaces coordinate `t` with `1 - t`. -/
theorem toMetricGraphEdge_symm (G : _root_.SimpleGraph V) {u v : V} (h : G.Adj u v) (t : ℝ) :
    toMetricGraphEdge G h.symm t = toMetricGraphEdge G h (1 - t) := by
  classical
  have he : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
  dsimp only [toMetricGraphEdge]
  rw [he]
  rcases toMetricGraphEdge_endpoints_cases G h with ⟨hs, _⟩ | ⟨hs, _, hne⟩
  · rw [hs]
    simp only [h.ne, ↓reduceIte]
  · rw [hs]
    simp only [hne.symm, ↓reduceIte, _root_.sub_sub_cancel]

/-- Shortest-path distance bound along `toMetricGraphEdge G h`. -/
theorem pathEDist_toMetricGraphEdge_le (G : _root_.SimpleGraph V) {u v : V} (h : G.Adj u v)
    (s t : ℝ) :
    MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h s) (toMetricGraphEdge G h t) ≤
      ENNReal.ofReal |t - s| := by
  classical
  dsimp only [toMetricGraphEdge]
  split_ifs
  · exact MetricGraph.pathEDist_edgeMap_le (toMetricGraph G) _ s t
  · simpa [abs_sub_comm] using
      MetricGraph.pathEDist_edgeMap_le (toMetricGraph G) _ (1 - s) (1 - t)

/-- For `t ∈ (0, 1)`, `toMetricGraphEdge G h t` is an interior point of edge `⟨s(u, v), h⟩`. -/
theorem toMetricGraphEdge_mem_openEdgeSet (G : _root_.SimpleGraph V) {u v : V} (h : G.Adj u v)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    toMetricGraphEdge G h t ∈ (toMetricGraph G).openEdgeSet ⟨s(u, v), h⟩ := by
  classical
  dsimp only [toMetricGraphEdge]
  split_ifs
  · rw [(toMetricGraph G).edgeMap_of_mem_Ioo _ (by simpa using ht)]
    exact (toMetricGraph G).edge_mem_openEdgeSet _ _
  · have ht' : 1 - t ∈ Set.Ioo 0 ((toMetricGraph G).edgeLen ⟨s(u, v), h⟩) := by
      simp only [toMetricGraph_edgeLen, Set.mem_Ioo]
      exact ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
    rw [(toMetricGraph G).edgeMap_of_mem_Ioo _ ht']
    exact (toMetricGraph G).edge_mem_openEdgeSet _ _

/-- Interior injectivity and reversal characterization for `toMetricGraphEdge G`. -/
theorem toMetricGraphEdge_eq_iff_of_mem_Ioo (G : _root_.SimpleGraph V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo 0 1) (ht₂ : t₂ ∈ Set.Ioo 0 1) :
    toMetricGraphEdge G h₁ t₁ = toMetricGraphEdge G h₂ t₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂ ∧ t₁ = t₂) ∨ (u₁ = v₂ ∧ v₁ = u₂ ∧ t₁ = 1 - t₂) := by
  classical
  have hinj_same : ∀ {u v : V} (h : G.Adj u v) {s₁ s₂ : ℝ},
      s₁ ∈ Set.Ioo 0 1 → s₂ ∈ Set.Ioo 0 1 →
      toMetricGraphEdge G h s₁ = toMetricGraphEdge G h s₂ → s₁ = s₂ := by
    intro u v h s₁ s₂ hs₁ hs₂ heq
    dsimp only [toMetricGraphEdge] at heq
    split_ifs at heq
    · exact ((toMetricGraph G).injOn_edgeMap_Icc_iff _).mpr
        ((instIsSimpleUnitGraphToMetricGraph G).loopless _)
        ⟨hs₁.1.le, by simpa using hs₁.2.le⟩ ⟨hs₂.1.le, by simpa using hs₂.2.le⟩ heq
    · have h1 : 1 - s₁ = 1 - s₂ := ((toMetricGraph G).injOn_edgeMap_Icc_iff _).mpr
        ((instIsSimpleUnitGraphToMetricGraph G).loopless _)
        ⟨by linarith [hs₁.2], by simp only [toMetricGraph_edgeLen]; linarith [hs₁.1]⟩
        ⟨by linarith [hs₂.2], by simp only [toMetricGraph_edgeLen]; linarith [hs₂.1]⟩ heq
      linarith
  let e₁ : G.edgeSet := ⟨s(u₁, v₁), h₁⟩
  let e₂ : G.edgeSet := ⟨s(u₂, v₂), h₂⟩
  have hmem₁ := toMetricGraphEdge_mem_openEdgeSet G h₁ ht₁
  have hmem₂ := toMetricGraphEdge_mem_openEdgeSet G h₂ ht₂
  constructor
  · intro heq
    have he12 : e₁ = e₂ := by
      by_contra hne
      have hdisj := (toMetricGraph G).disjoint_openEdgeSet hne
      exact Set.disjoint_left.mp hdisj hmem₁ (heq ▸ hmem₂)
    have hs12 : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val he12
    rcases Sym2.eq_iff.mp hs12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, hinj_same h₁ ht₁ ht₂ heq⟩
    · refine Or.inr ⟨rfl, rfl, ?_⟩
      have h2' : h₂ = h₁.symm := rfl
      rw [h2', toMetricGraphEdge_symm G h₁ t₂] at heq
      exact hinj_same h₁ ht₁ ⟨sub_pos.mpr ht₂.2, sub_lt_self 1 ht₂.1⟩ heq
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · have h2' : h₂ = h₁.symm := rfl
      rw [h2', toMetricGraphEdge_symm G h₁ t₂]

/-- Every point of `toMetricGraph G` is either a vertex `.vertex v` or an interior point
`toMetricGraphEdge G h t` with `t ∈ Set.Ioo 0 1`. -/
theorem toMetricGraph_point_cases (G : _root_.SimpleGraph V) (x : (toMetricGraph G).Point) :
    (∃ v : V, x = .vertex v) ∨
      ∃ (u v : V) (h : G.Adj u v) (t : ℝ),
        t ∈ Set.Ioo 0 1 ∧ x = toMetricGraphEdge G h t := by
  classical
  cases x with
  | vertex v => exact Or.inl ⟨v, rfl⟩
  | edge e t =>
    have ht : t.1 ∈ Set.Ioo 0 1 := by simpa using t.2
    have hadj := toMetricGraph_adj_endpoints G e
    refine Or.inr ⟨(toMetricGraph G).src e, (toMetricGraph G).tgt e, hadj, t.1, ht, ?_⟩
    have he :
        (⟨s((toMetricGraph G).src e, (toMetricGraph G).tgt e), hadj⟩ : G.edgeSet) = e :=
      Subtype.ext (toMetricGraph_endpoints G e)
    dsimp only [toMetricGraphEdge]
    rw [he]
    simp
  | ray r _ => exact Empty.elim r

/-- Lifting a combinatorial walk `p : G.Walk u v` to a combinatorial walk in `toMetricGraph G`
of the same length. -/
noncomputable def Walk.toMetricGraphWalk (G : _root_.SimpleGraph V) :
    ∀ {u v : V}, G.Walk u v → (toMetricGraph G).Walk u v
  | u, _, .nil => .nil u
  | u, _, .cons (v := v) hadj p => by
    classical
    let e : G.edgeSet := ⟨s(u, v), hadj⟩
    exact if hsrc : (toMetricGraph G).src e = u then
      have htgt : (toMetricGraph G).tgt e = v := by
        rcases toMetricGraphEdge_endpoints_cases G hadj with ⟨_, ht⟩ | ⟨hs, _, hne⟩
        · exact ht
        · exact False.elim (hne (hsrc.symm.trans hs))
      .consFwd e hsrc htgt (Walk.toMetricGraphWalk G p)
    else
      have hpair : (toMetricGraph G).src e = v ∧ (toMetricGraph G).tgt e = u := by
        rcases toMetricGraphEdge_endpoints_cases G hadj with ⟨hs, _⟩ | ⟨hs, ht, _⟩
        · exact False.elim (hsrc hs)
        · exact ⟨hs, ht⟩
      .consBwd e hpair.2 hpair.1 (Walk.toMetricGraphWalk G p)

/-- Lifting a combinatorial walk `p : G.Walk u v` to a piecewise segment walk in `toMetricGraph G`
of the same length. -/
noncomputable def Walk.toSegWalk (G : _root_.SimpleGraph V) {u v : V} (p : G.Walk u v) :
    (toMetricGraph G).SegWalk (.vertex u) (.vertex v) :=
  (Walk.toMetricGraphWalk G p).toSegWalk

/-- Definitional expansion of `PaperLib.SimpleGraph.Walk.toSegWalk`. -/
theorem Walk.toSegWalk_def (G : _root_.SimpleGraph V) {u v : V} (p : G.Walk u v) :
    Walk.toSegWalk G p = (Walk.toMetricGraphWalk G p).toSegWalk := by unfold Walk.toSegWalk; rfl

/-- The lifted segment walk `Walk.toSegWalk G p` has length `(p.length : ℝ)`. -/
@[simp, grind =]
theorem Walk.length_toSegWalk (G : _root_.SimpleGraph V) {u v : V} (p : G.Walk u v) :
    (Walk.toSegWalk G p).length = (p.length : ℝ) := by
  classical
  rw [Walk.toSegWalk, _root_.MetricGraph.Walk.length_toSegWalk]
  induction p with
  | nil =>
    simp [Walk.toMetricGraphWalk]
  | @cons u v w hadj p ih =>
    dsimp only [Walk.toMetricGraphWalk]
    split_ifs <;> simp [ih, add_comm]

private lemma abs_dist_sub_le_one_of_adj (G : _root_.SimpleGraph V) (u : V)
    [DecidablePred (G.Reachable u)] {x y : V} (hadj : G.Adj x y) :
    |(if G.Reachable u y then (G.dist u y : ℝ) else 0) -
      (if G.Reachable u x then (G.dist u x : ℝ) else 0)| ≤ 1 := by
  by_cases hx : G.Reachable u x
  · have hy : G.Reachable u y := hx.trans (_root_.SimpleGraph.Adj.reachable hadj)
    simp only [hx, ↓reduceIte, hy]
    have h1 : G.dist u y ≤ G.dist u x + 1 := by
      have htri := G.edist_triangle (u := u) (v := x) (w := y)
      rw [← hx.coe_dist_eq_edist, ← hy.coe_dist_eq_edist,
        G.edist_eq_one_iff_adj.mpr hadj] at htri
      exact_mod_cast htri
    have h2 : G.dist u x ≤ G.dist u y + 1 := by
      have htri := G.edist_triangle (u := u) (v := y) (w := x)
      rw [← hx.coe_dist_eq_edist, ← hy.coe_dist_eq_edist,
        G.edist_eq_one_iff_adj.mpr hadj.symm] at htri
      exact_mod_cast htri
    rw [abs_sub_le_iff]
    constructor <;> linarith [show (G.dist u y : ℝ) ≤ (G.dist u x : ℝ) + 1 by exact_mod_cast h1,
      show (G.dist u x : ℝ) ≤ (G.dist u y : ℝ) + 1 by exact_mod_cast h2]
  · have hy : ¬ G.Reachable u y :=
      fun hy ↦ hx (hy.trans (_root_.SimpleGraph.Adj.symm hadj).reachable)
    simp only [hx, ↓reduceIte, hy, sub_self, abs_zero, zero_le_one]

private lemma reachable_anchor_of_segWalk (G : _root_.SimpleGraph V) :
    ∀ {x y : (toMetricGraph G).Point}, (toMetricGraph G).SegWalk x y →
      G.Reachable x.anchorVertex y.anchorVertex
  | _, _, .nil x => _root_.SimpleGraph.Reachable.refl x.anchorVertex
  | _, _, .edgeSeg e s t _ _ p => by
    have hadj := toMetricGraph_adj_endpoints G e
    have hanchor : ∀ u : ℝ, G.Reachable ((toMetricGraph G).edgeMap e u).anchorVertex
        ((toMetricGraph G).src e) := by
      intro u
      by_cases hu0 : u ≤ 0
      · rw [(toMetricGraph G).edgeMap_of_le_zero e hu0]
        exact _root_.SimpleGraph.Reachable.refl _
      · by_cases hu1 : (toMetricGraph G).edgeLen e ≤ u
        · rw [(toMetricGraph G).edgeMap_of_ge_edgeLen e hu1]
          exact hadj.symm.reachable
        · rw [(toMetricGraph G).edgeMap_of_mem_Ioo e ⟨not_le.mp hu0, not_le.mp hu1⟩]
          exact _root_.SimpleGraph.Reachable.refl _
    exact (hanchor s).trans ((hanchor t).symm.trans (reachable_anchor_of_segWalk G p))
  | _, _, .raySeg r _ _ _ _ _ => Empty.elim r

/-- Exact isometric vertex embedding: for all `u, v : V`, the extended shortest-path distance in
`toMetricGraph G` between `.vertex u` and `.vertex v` equals `(G.edist u v : ℝ≥0∞)`. -/
@[simp, grind =]
theorem pathEDist_toMetricGraph_vertex (G : _root_.SimpleGraph V) (u v : V) :
    MetricGraph.pathEDist (toMetricGraph G) (.vertex u) (.vertex v) = (G.edist u v : ℝ≥0∞) := by
  classical
  refine le_antisymm ?_ ?_
  · by_cases huv : G.Reachable u v
    · obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_edist
      calc MetricGraph.pathEDist (toMetricGraph G) (.vertex u) (.vertex v)
          ≤ ENNReal.ofReal (Walk.toSegWalk G p).length :=
            MetricGraph.pathEDist_le_ofReal_segWalk_length (toMetricGraph G) (Walk.toSegWalk G p)
        _ = (p.length : ℝ≥0∞) := by simp
        _ = (G.edist u v : ℝ≥0∞) := congrArg ENat.toENNReal hp
    · rw [_root_.SimpleGraph.edist_eq_top_of_not_reachable huv]; simp
  · rw [MetricGraph.le_pathEDist_iff_segWalk]
    intro γ
    by_cases huv : G.Reachable u v
    · rw [← huv.coe_dist_eq_edist, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      let fV : V → ℝ := fun w ↦ if G.Reachable u w then (G.dist u w : ℝ) else 0
      let fE : G.edgeSet → ℝ → ℝ := fun e t ↦
        fV ((toMetricGraph G).src e) +
          t * (fV ((toMetricGraph G).tgt e) - fV ((toMetricGraph G).src e))
      let f : (toMetricGraph G).Point → ℝ :=
        (toMetricGraph G).mkFun fV fE (fun r _ ↦ Empty.elim r)
      have hedge : ∀ e : G.edgeSet, ∀ s ∈ Set.Icc 0 ((toMetricGraph G).edgeLen e),
          ∀ t ∈ Set.Icc 0 ((toMetricGraph G).edgeLen e),
          |f ((toMetricGraph G).edgeMap e t) - f ((toMetricGraph G).edgeMap e s)| ≤ |t - s| := by
        intro e s hs t ht
        have he0 : fE e 0 = fV ((toMetricGraph G).src e) := by simp [fE]
        have hel : fE e ((toMetricGraph G).edgeLen e) = fV ((toMetricGraph G).tgt e) := by
          simp [fE]
        dsimp only [f]
        rw [(toMetricGraph G).mkFun_edgeMap fV fE _ e he0 hel ht,
          (toMetricGraph G).mkFun_edgeMap fV fE _ e he0 hel hs]
        have hslope := abs_dist_sub_le_one_of_adj G u (toMetricGraph_adj_endpoints G e)
        have hsub : fE e t - fE e s =
            (t - s) * (fV ((toMetricGraph G).tgt e) - fV ((toMetricGraph G).src e)) := by
          dsimp only [fE]; ring
        rw [hsub, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hslope
      have hray : ∀ r : Empty, ∀ s ≥ 0, ∀ t ≥ 0,
          |f ((toMetricGraph G).rayMap r t) - f ((toMetricGraph G).rayMap r s)| ≤ |t - s| :=
        fun r ↦ Empty.elim r
      have hbound := _root_.MetricGraph.abs_sub_le_segWalk_length hedge hray γ
      have hfu : f (.vertex u) = 0 := by simp [f, fV]
      have hfv : f (.vertex v) = (G.dist u v : ℝ) := by simp [f, fV, huv]
      rw [hfu, hfv, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hbound
      exact hbound
    · exact False.elim (huv (by simpa using reachable_anchor_of_segWalk G γ))

private lemma abs_min_affine_sub_le (a b τ₁ τ₂ : ℝ) :
    |min (a + τ₂) (b + (1 - τ₂)) - min (a + τ₁) (b + (1 - τ₁))| ≤ |τ₂ - τ₁| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp [add_sub_add_left_eq_sub]
  · have hsub : b + (1 - τ₂) - (b + (1 - τ₁)) = -(τ₂ - τ₁) := by ring
    rw [hsub, abs_neg]

private lemma abs_min_dist_sub_le_one_of_adj (G : _root_.SimpleGraph V) (u v : V)
    [DecidablePred (G.Reachable u)]
    (hreach_uv : G.Reachable u v) (s : ℝ) {x y : V} (hadj : G.Adj x y) :
    |(if G.Reachable u y then min (s + (G.dist u y : ℝ)) ((1 - s) + (G.dist v y : ℝ)) else 0) -
      (if G.Reachable u x then
        min (s + (G.dist u x : ℝ)) ((1 - s) + (G.dist v x : ℝ)) else 0)| ≤ 1 := by
  classical
  by_cases ha : G.Reachable u x
  · have hb : G.Reachable u y := ha.trans hadj.reachable
    simp only [ha, ↓reduceIte, hb]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa [add_sub_add_left_eq_sub, ha, hb] using abs_dist_sub_le_one_of_adj G u hadj
    · simpa [add_sub_add_left_eq_sub, hreach_uv.symm.trans ha,
        hreach_uv.symm.trans hb] using abs_dist_sub_le_one_of_adj G v hadj
  · have hb : ¬ G.Reachable u y := fun hb ↦ ha (hb.trans hadj.symm.reachable)
    simp only [ha, ↓reduceIte, hb, sub_self, abs_zero, zero_le_one]

private noncomputable def patchEdgePotential (G : _root_.SimpleGraph V) [DecidableEq G.edgeSet]
    (fV : V → ℝ) (e₀ : G.edgeSet) (g₀ : ℝ → ℝ) : (toMetricGraph G).Point → ℝ :=
  let fE : G.edgeSet → ℝ → ℝ := fun e τ ↦
    if e = e₀ then g₀ τ
    else min (fV ((toMetricGraph G).src e) + τ) (fV ((toMetricGraph G).tgt e) + (1 - τ))
  (toMetricGraph G).mkFun fV fE (fun r _ ↦ Empty.elim r)

private lemma patchEdgePotential_vertex (G : _root_.SimpleGraph V) [DecidableEq G.edgeSet]
    (fV : V → ℝ) (e₀ : G.edgeSet) (g₀ : ℝ → ℝ) (w : V) :
    patchEdgePotential G fV e₀ g₀ (.vertex w) = fV w := rfl

private lemma patchEdgePotential_edgeMap_of_eq (G : _root_.SimpleGraph V) [DecidableEq G.edgeSet]
    (fV : V → ℝ)
    (e₀ : G.edgeSet) (g₀ : ℝ → ℝ)
    (hg0 : g₀ 0 = fV ((toMetricGraph G).src e₀))
    (hg1 : g₀ 1 = fV ((toMetricGraph G).tgt e₀))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    patchEdgePotential G fV e₀ g₀ ((toMetricGraph G).edgeMap e₀ τ) = g₀ τ := by
  have hf0 : (if e₀ = e₀ then g₀ 0 else
      min (fV ((toMetricGraph G).src e₀) + 0) (fV ((toMetricGraph G).tgt e₀) + (1 - 0))) =
      fV ((toMetricGraph G).src e₀) := by simp [hg0]
  have hf1 : (if e₀ = e₀ then g₀ ((toMetricGraph G).edgeLen e₀) else
      min (fV ((toMetricGraph G).src e₀) + (toMetricGraph G).edgeLen e₀)
        (fV ((toMetricGraph G).tgt e₀) + (1 - (toMetricGraph G).edgeLen e₀))) =
      fV ((toMetricGraph G).tgt e₀) := by simp [hg1]
  dsimp only [patchEdgePotential]
  rw [(toMetricGraph G).mkFun_edgeMap _ _ _ e₀ hf0 hf1 ⟨hτ.1, by simpa using hτ.2⟩]
  simp

private lemma patchEdgePotential_edgeMap_of_ne (G : _root_.SimpleGraph V) [DecidableEq G.edgeSet]
    (fV : V → ℝ)
    (hadj_diff : ∀ e : G.edgeSet,
      |fV ((toMetricGraph G).tgt e) - fV ((toMetricGraph G).src e)| ≤ 1)
    (e₀ : G.edgeSet) (g₀ : ℝ → ℝ)
    {e : G.edgeSet} (hne : e ≠ e₀) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    patchEdgePotential G fV e₀ g₀ ((toMetricGraph G).edgeMap e τ) =
      min (fV ((toMetricGraph G).src e) + τ) (fV ((toMetricGraph G).tgt e) + (1 - τ)) := by
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hadj_diff e)
  have hf0 : (if e = e₀ then g₀ 0 else
      min (fV ((toMetricGraph G).src e) + 0) (fV ((toMetricGraph G).tgt e) + (1 - 0))) =
      fV ((toMetricGraph G).src e) := by
    simp only [hne, ↓reduceIte, add_zero, sub_zero, min_eq_left_iff]; linarith
  have hf1 : (if e = e₀ then g₀ ((toMetricGraph G).edgeLen e) else
      min (fV ((toMetricGraph G).src e) + (toMetricGraph G).edgeLen e)
        (fV ((toMetricGraph G).tgt e) + (1 - (toMetricGraph G).edgeLen e))) =
      fV ((toMetricGraph G).tgt e) := by
    simp only [hne, ↓reduceIte, toMetricGraph_edgeLen, sub_self, add_zero, min_eq_right_iff]
    linarith
  dsimp only [patchEdgePotential]
  rw [(toMetricGraph G).mkFun_edgeMap _ _ _ e hf0 hf1 ⟨hτ.1, by simpa using hτ.2⟩]
  simp only [hne, ↓reduceIte]

private lemma abs_sub_patchEdgePotential_le (G : _root_.SimpleGraph V) [DecidableEq G.edgeSet]
    (fV : V → ℝ)
    (hadj_diff : ∀ e : G.edgeSet,
      |fV ((toMetricGraph G).tgt e) - fV ((toMetricGraph G).src e)| ≤ 1)
    (e₀ : G.edgeSet) (g₀ : ℝ → ℝ)
    (hg0 : g₀ 0 = fV ((toMetricGraph G).src e₀))
    (hg1 : g₀ 1 = fV ((toMetricGraph G).tgt e₀))
    (hglip : ∀ τ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ τ₂ ∈ Set.Icc (0 : ℝ) 1, |g₀ τ₂ - g₀ τ₁| ≤ |τ₂ - τ₁|)
    {x y : (toMetricGraph G).Point} (γ : (toMetricGraph G).SegWalk x y) :
    |patchEdgePotential G fV e₀ g₀ y - patchEdgePotential G fV e₀ g₀ x| ≤ γ.length := by
  refine _root_.MetricGraph.abs_sub_le_segWalk_length (fun e τ₁ hτ₁ τ₂ hτ₂ ↦ ?_)
    (fun r ↦ Empty.elim r) γ
  have hτ₁' : τ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ₁.1, by simpa using hτ₁.2⟩
  have hτ₂' : τ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ₂.1, by simpa using hτ₂.2⟩
  by_cases he : e = e₀
  · subst he
    rw [patchEdgePotential_edgeMap_of_eq G fV e g₀ hg0 hg1 hτ₂',
      patchEdgePotential_edgeMap_of_eq G fV e g₀ hg0 hg1 hτ₁']
    exact hglip τ₁ hτ₁' τ₂ hτ₂'
  · rw [patchEdgePotential_edgeMap_of_ne G fV hadj_diff e₀ g₀ he hτ₂',
      patchEdgePotential_edgeMap_of_ne G fV hadj_diff e₀ g₀ he hτ₁']
    exact abs_min_affine_sub_le _ _ τ₁ τ₂

/-- Exact shortest-path distance in `toMetricGraph G` between a vertex `.vertex w` and a point
`toMetricGraphEdge G h t` (`t ∈ [0, 1]`) when `G.Reachable w u`. -/
theorem pathEDist_toMetricGraph_vertex_edge (G : _root_.SimpleGraph V) (w : V) {u v : V}
    (h : G.Adj u v) (hwu : G.Reachable w u) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (toMetricGraphEdge G h t) =
      ENNReal.ofReal (min ((G.dist w u : ℝ) + t) ((G.dist w v : ℝ) + (1 - t))) := by
  classical
  have hwv : G.Reachable w v := hwu.trans h.reachable
  refine le_antisymm ?_ ?_
  · have h_u : MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (toMetricGraphEdge G h t) ≤
        ENNReal.ofReal ((G.dist w u : ℝ) + t) := by
      calc MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (toMetricGraphEdge G h t)
          ≤ MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (.vertex u) +
              MetricGraph.pathEDist (toMetricGraph G) (.vertex u) (toMetricGraphEdge G h t) :=
            MetricGraph.pathEDist_triangle (toMetricGraph G) _ (.vertex u) _
        _ ≤ (G.edist w u : ℝ≥0∞) + ENNReal.ofReal |t - 0| := by
            rw [pathEDist_toMetricGraph_vertex]
            exact add_le_add le_rfl
              (by simpa [toMetricGraphEdge_zero G h] using
                pathEDist_toMetricGraphEdge_le G h 0 t)
        _ = ENNReal.ofReal ((G.dist w u : ℝ) + t) := by
            rw [← hwu.coe_dist_eq_edist, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
              sub_zero, abs_of_nonneg ht.1,
              ← ENNReal.ofReal_add (Nat.cast_nonneg _) ht.1]
    have h_v : MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (toMetricGraphEdge G h t) ≤
        ENNReal.ofReal ((G.dist w v : ℝ) + (1 - t)) := by
      calc MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (toMetricGraphEdge G h t)
          ≤ MetricGraph.pathEDist (toMetricGraph G) (.vertex w) (.vertex v) +
              MetricGraph.pathEDist (toMetricGraph G) (.vertex v) (toMetricGraphEdge G h t) :=
            MetricGraph.pathEDist_triangle (toMetricGraph G) _ (.vertex v) _
        _ ≤ (G.edist w v : ℝ≥0∞) + ENNReal.ofReal |t - 1| := by
            rw [pathEDist_toMetricGraph_vertex]
            exact add_le_add le_rfl
              (by simpa [toMetricGraphEdge_one G h] using
                pathEDist_toMetricGraphEdge_le G h 1 t)
        _ = ENNReal.ofReal ((G.dist w v : ℝ) + (1 - t)) := by
            rw [← hwv.coe_dist_eq_edist, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
              abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2),
              ← ENNReal.ofReal_add (Nat.cast_nonneg _) (sub_nonneg.mpr ht.2)]
    rcases min_cases ((G.dist w u : ℝ) + t) ((G.dist w v : ℝ) + (1 - t)) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · exact h_u
    · exact h_v
  · rw [MetricGraph.le_pathEDist_iff_segWalk]
    intro γ
    refine ENNReal.ofReal_le_ofReal ?_
    let fV : V → ℝ := fun z ↦ if G.Reachable w z then (G.dist w z : ℝ) else 0
    have hadj_diff : ∀ e : G.edgeSet,
        |fV ((toMetricGraph G).tgt e) - fV ((toMetricGraph G).src e)| ≤ 1 := fun e ↦
      abs_dist_sub_le_one_of_adj G w
        (by rw [← G.mem_edgeSet, toMetricGraph_endpoints G e]; exact e.2)
    let e₀ : G.edgeSet := ⟨s(u, v), h⟩
    let g₀ : ℝ → ℝ := fun τ ↦
      min (fV ((toMetricGraph G).src e₀) + τ) (fV ((toMetricGraph G).tgt e₀) + (1 - τ))
    have hg0 : g₀ 0 = fV ((toMetricGraph G).src e₀) := by
      simp only [g₀, add_zero, sub_zero, min_eq_left_iff]
      linarith [(abs_sub_le_iff.mp (hadj_diff e₀)).2]
    have hg1 : g₀ 1 = fV ((toMetricGraph G).tgt e₀) := by
      simp only [g₀, sub_self, add_zero, min_eq_right_iff]
      linarith [(abs_sub_le_iff.mp (hadj_diff e₀)).1]
    have hbound := abs_sub_patchEdgePotential_le G fV hadj_diff e₀ g₀ hg0 hg1
      (fun τ₁ _ τ₂ _ ↦ abs_min_affine_sub_le _ _ τ₁ τ₂) γ
    have hfw : patchEdgePotential G fV e₀ g₀ (.vertex w) = 0 := by
      simp [patchEdgePotential_vertex, fV]
    have hft : patchEdgePotential G fV e₀ g₀ (toMetricGraphEdge G h t) =
        min ((G.dist w u : ℝ) + t) ((G.dist w v : ℝ) + (1 - t)) := by
      have he0_eq : (⟨s(u, v), h⟩ : G.edgeSet) = e₀ := rfl
      dsimp only [toMetricGraphEdge]
      rw [he0_eq]
      rcases Sym2.eq_iff.mp (toMetricGraph_endpoints G e₀) with ⟨hs, htgt⟩ | ⟨hs, htgt⟩
      · simp only [hs, ↓reduceIte]
        rw [patchEdgePotential_edgeMap_of_eq G fV e₀ g₀ hg0 hg1 ht]
        simp [g₀, hs, htgt, fV, hwu, hwv]
      · have hns : (toMetricGraph G).src e₀ ≠ u := by rw [hs]; exact h.ne.symm
        simp only [hns, ↓reduceIte]
        have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
        rw [patchEdgePotential_edgeMap_of_eq G fV e₀ g₀ hg0 hg1 ht']
        simp only [g₀, hs, htgt, fV, hwu, ↓reduceIte, hwv, _root_.sub_sub_cancel]
        exact min_comm _ _
    rw [hfw, hft, sub_zero] at hbound
    exact (le_abs_self _).trans hbound

/-- Exact shortest-path distance along a single edge `toMetricGraphEdge G h` for
`s, t ∈ [0, 1]`. -/
theorem pathEDist_toMetricGraphEdge_self (G : _root_.SimpleGraph V) {u v : V} (h : G.Adj u v)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h s) (toMetricGraphEdge G h t) =
      ENNReal.ofReal |t - s| := by
  classical
  refine le_antisymm (pathEDist_toMetricGraphEdge_le G h s t) ?_
  rw [MetricGraph.le_pathEDist_iff_segWalk]
  intro γ
  refine ENNReal.ofReal_le_ofReal ?_
  let fV : V → ℝ := fun z ↦
    if G.Reachable u z then min (s + (G.dist u z : ℝ)) ((1 - s) + (G.dist v z : ℝ)) else 0
  let e₀ : G.edgeSet := ⟨s(u, v), h⟩
  let g₀ : ℝ → ℝ := fun τ ↦
    if (toMetricGraph G).src e₀ = u then |τ - s| else |τ - (1 - s)|
  have hduv : G.dist u v = 1 := by
    have hcoe : ((G.dist u v : ℕ) : ℕ∞) = 1 := by
      rw [h.reachable.coe_dist_eq_edist, G.edist_eq_one_iff_adj.mpr h]
    exact Nat.cast_injective hcoe
  have hdvu : G.dist v u = 1 := by rw [G.dist_comm, hduv]
  have hfVu : fV u = s := by
    simp only [fV, _root_.SimpleGraph.Reachable.refl, ↓reduceIte, G.dist_self,
      CharP.cast_eq_zero, add_zero, hdvu, Nat.cast_one, min_eq_left_iff]
    linarith [hs.2]
  have hfVv : fV v = 1 - s := by
    simp only [fV, h.reachable, ↓reduceIte, hduv, Nat.cast_one, G.dist_self, CharP.cast_eq_zero,
      add_zero, min_eq_right_iff]
    linarith [hs.1]
  have hadj_diff : ∀ e : G.edgeSet,
      |fV ((toMetricGraph G).tgt e) - fV ((toMetricGraph G).src e)| ≤ 1 := fun e ↦
    abs_min_dist_sub_le_one_of_adj G u v h.reachable s
      (by rw [← G.mem_edgeSet, toMetricGraph_endpoints G e]; exact e.2)
  have hg0 : g₀ 0 = fV ((toMetricGraph G).src e₀) := by
    dsimp only [g₀]
    rcases Sym2.eq_iff.mp (toMetricGraph_endpoints G e₀) with ⟨hsrc, _⟩ | ⟨hsrc, _⟩
    · simp only [hsrc, ↓reduceIte, hfVu, zero_sub, abs_neg, abs_of_nonneg hs.1]
    · rw [hsrc]
      simp only [h.ne.symm, ↓reduceIte, hfVv, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have hg1 : g₀ 1 = fV ((toMetricGraph G).tgt e₀) := by
    dsimp only [g₀]
    rcases Sym2.eq_iff.mp (toMetricGraph_endpoints G e₀) with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
    · simp only [hsrc, ↓reduceIte, htgt, hfVv, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    · have hns : (toMetricGraph G).src e₀ ≠ u := by rw [hsrc]; exact h.ne.symm
      simp only [hns, ↓reduceIte, htgt, hfVu, _root_.sub_sub_cancel, abs_of_nonneg hs.1]
  have hglip : ∀ τ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ τ₂ ∈ Set.Icc (0 : ℝ) 1,
      |g₀ τ₂ - g₀ τ₁| ≤ |τ₂ - τ₁| := by
    intro τ₁ _ τ₂ _
    dsimp only [g₀]
    split_ifs
    · exact (abs_abs_sub_abs_le_abs_sub (τ₂ - s) (τ₁ - s)).trans_eq (by ring_nf)
    · exact (abs_abs_sub_abs_le_abs_sub (τ₂ - (1 - s)) (τ₁ - (1 - s))).trans_eq (by ring_nf)
  have hbound := abs_sub_patchEdgePotential_le G fV hadj_diff e₀ g₀ hg0 hg1 hglip γ
  have hval : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      patchEdgePotential G fV e₀ g₀ (toMetricGraphEdge G h τ) = |τ - s| := by
    intro τ hτ
    have he0_eq : (⟨s(u, v), h⟩ : G.edgeSet) = e₀ := rfl
    dsimp only [toMetricGraphEdge]
    rw [he0_eq]
    rcases Sym2.eq_iff.mp (toMetricGraph_endpoints G e₀) with ⟨hsrc, _⟩ | ⟨hsrc, _⟩
    · simp only [hsrc, ↓reduceIte]
      rw [patchEdgePotential_edgeMap_of_eq G fV e₀ g₀ hg0 hg1 hτ]
      simp [g₀, hsrc]
    · have hns : (toMetricGraph G).src e₀ ≠ u := by rw [hsrc]; exact h.ne.symm
      simp only [hns, ↓reduceIte]
      have hτ' : 1 - τ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩
      rw [patchEdgePotential_edgeMap_of_eq G fV e₀ g₀ hg0 hg1 hτ']
      simp only [g₀, hns, ↓reduceIte]
      rw [show 1 - τ - (1 - s) = -(τ - s) by ring, abs_neg]
  rw [hval s hs, hval t ht, sub_self, abs_zero, sub_zero, abs_abs] at hbound
  exact hbound

/-- Exact shortest-path distance in `toMetricGraph G` between interior/endpoint coordinates on two
distinct edges `s(u₁, v₁) ≠ s(u₂, v₂)` in the same connected component (`G.Reachable u₁ u₂`). -/
theorem pathEDist_toMetricGraph_edge_edge (G : _root_.SimpleGraph V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hreach : G.Reachable u₁ u₂) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s)
        (toMetricGraphEdge G h₂ t) =
      ENNReal.ofReal (min
        (min (s + (G.dist u₁ u₂ : ℝ) + t) ((1 - s) + (G.dist v₁ u₂ : ℝ) + t))
        (min (s + (G.dist u₁ v₂ : ℝ) + (1 - t)) ((1 - s) + (G.dist v₁ v₂ : ℝ) + (1 - t)))) := by
  classical
  have hr_v1u2 : G.Reachable v₁ u₂ := h₁.symm.reachable.trans hreach
  have hr_u1v2 : G.Reachable u₁ v₂ := hreach.trans h₂.reachable
  have hr_v1v2 : G.Reachable v₁ v₂ := h₁.symm.reachable.trans hr_u1v2
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h_via : ∀ (a b : V), (a = u₁ ∨ a = v₁) → (b = u₂ ∨ b = v₂) →
      MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s)
          (toMetricGraphEdge G h₂ t) ≤
        ENNReal.ofReal ((if a = u₁ then s else 1 - s) + (G.dist a b : ℝ) +
          (if b = u₂ then t else 1 - t)) := by
    intro a b ha hb
    have hreach_ab : G.Reachable a b := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
    have hsa : MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s) (.vertex a) ≤
        ENNReal.ofReal (if a = u₁ then s else 1 - s) := by
      rcases ha with rfl | rfl
      · simpa [toMetricGraphEdge_zero G h₁, abs_of_nonneg hs0] using
          pathEDist_toMetricGraphEdge_le G h₁ s 0
      · simpa [h₁.ne.symm, toMetricGraphEdge_one G h₁, abs_of_nonneg hs1] using
          pathEDist_toMetricGraphEdge_le G h₁ s 1
    have hbt : MetricGraph.pathEDist (toMetricGraph G) (.vertex b) (toMetricGraphEdge G h₂ t) ≤
        ENNReal.ofReal (if b = u₂ then t else 1 - t) := by
      rcases hb with rfl | rfl
      · simpa [toMetricGraphEdge_zero G h₂, abs_of_nonneg ht0] using
          pathEDist_toMetricGraphEdge_le G h₂ 0 t
      · have hle := pathEDist_toMetricGraphEdge_le G h₂ 1 t
        rw [toMetricGraphEdge_one G h₂, abs_sub_comm, abs_of_nonneg ht1] at hle
        simpa [h₂.ne.symm] using hle
    calc MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s)
          (toMetricGraphEdge G h₂ t)
        ≤ MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s) (.vertex a) +
            (MetricGraph.pathEDist (toMetricGraph G) (.vertex a) (.vertex b) +
              MetricGraph.pathEDist (toMetricGraph G) (.vertex b) (toMetricGraphEdge G h₂ t)) :=
          (MetricGraph.pathEDist_triangle (toMetricGraph G) _ (.vertex a) _).trans
            (add_le_add le_rfl
              (MetricGraph.pathEDist_triangle (toMetricGraph G) (.vertex a) (.vertex b)
                (toMetricGraphEdge G h₂ t)))
      _ ≤ ENNReal.ofReal (if a = u₁ then s else 1 - s) +
            ((G.edist a b : ℝ≥0∞) + ENNReal.ofReal (if b = u₂ then t else 1 - t)) := by
          rw [pathEDist_toMetricGraph_vertex]
          exact add_le_add hsa (add_le_add le_rfl hbt)
      _ = ENNReal.ofReal ((if a = u₁ then s else 1 - s) + (G.dist a b : ℝ) +
            (if b = u₂ then t else 1 - t)) := by
          have hs_nn : 0 ≤ (if a = u₁ then s else 1 - s) := by split_ifs <;> assumption
          have ht_nn : 0 ≤ (if b = u₂ then t else 1 - t) := by split_ifs <;> assumption
          rw [← hreach_ab.coe_dist_eq_edist, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_add (Nat.cast_nonneg _) ht_nn,
            ← ENNReal.ofReal_add hs_nn (by positivity), add_assoc]
  refine le_antisymm ?_ ?_
  · have h11 : MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s)
        (toMetricGraphEdge G h₂ t) ≤ ENNReal.ofReal (s + (G.dist u₁ u₂ : ℝ) + t) := by
      simpa using h_via u₁ u₂ (Or.inl rfl) (Or.inl rfl)
    have h21 : MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s)
        (toMetricGraphEdge G h₂ t) ≤ ENNReal.ofReal ((1 - s) + (G.dist v₁ u₂ : ℝ) + t) := by
      simpa [h₁.ne.symm] using h_via v₁ u₂ (Or.inr rfl) (Or.inl rfl)
    have h12 : MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s)
        (toMetricGraphEdge G h₂ t) ≤ ENNReal.ofReal (s + (G.dist u₁ v₂ : ℝ) + (1 - t)) := by
      simpa [h₂.ne.symm] using h_via u₁ v₂ (Or.inl rfl) (Or.inr rfl)
    have h22 : MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s)
        (toMetricGraphEdge G h₂ t) ≤ ENNReal.ofReal ((1 - s) + (G.dist v₁ v₂ : ℝ) + (1 - t)) := by
      simpa [h₁.ne.symm, h₂.ne.symm] using h_via v₁ v₂ (Or.inr rfl) (Or.inr rfl)
    rcases min_cases
        (min (s + (G.dist u₁ u₂ : ℝ) + t) ((1 - s) + (G.dist v₁ u₂ : ℝ) + t))
        (min (s + (G.dist u₁ v₂ : ℝ) + (1 - t)) ((1 - s) + (G.dist v₁ v₂ : ℝ) + (1 - t))) with
      ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · rcases min_cases (s + (G.dist u₁ u₂ : ℝ) + t) ((1 - s) + (G.dist v₁ u₂ : ℝ) + t) with
        ⟨hm', _⟩ | ⟨hm', _⟩ <;> rw [hm']
      · exact h11
      · exact h21
    · rcases min_cases (s + (G.dist u₁ v₂ : ℝ) + (1 - t))
          ((1 - s) + (G.dist v₁ v₂ : ℝ) + (1 - t)) with
        ⟨hm', _⟩ | ⟨hm', _⟩ <;> rw [hm']
      · exact h12
      · exact h22
  · rw [MetricGraph.le_pathEDist_iff_segWalk]
    intro γ
    refine ENNReal.ofReal_le_ofReal ?_
    let fV : V → ℝ := fun z ↦
      if G.Reachable u₁ z then min (s + (G.dist u₁ z : ℝ)) ((1 - s) + (G.dist v₁ z : ℝ)) else 0
    let e₁ : G.edgeSet := ⟨s(u₁, v₁), h₁⟩
    let e₂ : G.edgeSet := ⟨s(u₂, v₂), h₂⟩
    have he12 : e₂ ≠ e₁ := fun h ↦ hne (congrArg Subtype.val h).symm
    let g₀ : ℝ → ℝ := fun τ ↦
      if (toMetricGraph G).src e₁ = u₁ then |τ - s| else |τ - (1 - s)|
    have hduv : G.dist u₁ v₁ = 1 := by
      have hcoe : ((G.dist u₁ v₁ : ℕ) : ℕ∞) = 1 := by
        rw [h₁.reachable.coe_dist_eq_edist, G.edist_eq_one_iff_adj.mpr h₁]
      exact Nat.cast_injective hcoe
    have hdvu : G.dist v₁ u₁ = 1 := by rw [G.dist_comm, hduv]
    have hfVu : fV u₁ = s := by
      simp only [fV, _root_.SimpleGraph.Reachable.refl, ↓reduceIte, G.dist_self,
        CharP.cast_eq_zero, add_zero, hdvu, Nat.cast_one, min_eq_left_iff]
      linarith [hs.2]
    have hfVv : fV v₁ = 1 - s := by
      simp only [fV, h₁.reachable, ↓reduceIte, hduv, Nat.cast_one, G.dist_self, CharP.cast_eq_zero,
        add_zero, min_eq_right_iff]
      linarith [hs.1]
    have hadj_diff : ∀ e : G.edgeSet,
        |fV ((toMetricGraph G).tgt e) - fV ((toMetricGraph G).src e)| ≤ 1 := fun e ↦
      abs_min_dist_sub_le_one_of_adj G u₁ v₁ h₁.reachable s
        (by rw [← G.mem_edgeSet, toMetricGraph_endpoints G e]; exact e.2)
    have hg0 : g₀ 0 = fV ((toMetricGraph G).src e₁) := by
      dsimp only [g₀]
      rcases Sym2.eq_iff.mp (toMetricGraph_endpoints G e₁) with ⟨hsrc, _⟩ | ⟨hsrc, _⟩
      · simp only [hsrc, ↓reduceIte, hfVu, zero_sub, abs_neg, abs_of_nonneg hs0]
      · rw [hsrc]
        simp only [h₁.ne.symm, ↓reduceIte, hfVv, zero_sub, abs_neg, abs_of_nonneg hs1]
    have hg1 : g₀ 1 = fV ((toMetricGraph G).tgt e₁) := by
      dsimp only [g₀]
      rcases Sym2.eq_iff.mp (toMetricGraph_endpoints G e₁) with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
      · simp only [hsrc, ↓reduceIte, htgt, hfVv, abs_of_nonneg hs1]
      · have hns : (toMetricGraph G).src e₁ ≠ u₁ := by rw [hsrc]; exact h₁.ne.symm
        simp only [hns, ↓reduceIte, htgt, hfVu, _root_.sub_sub_cancel, abs_of_nonneg hs0]
    have hglip : ∀ τ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ τ₂ ∈ Set.Icc (0 : ℝ) 1,
        |g₀ τ₂ - g₀ τ₁| ≤ |τ₂ - τ₁| := by
      intro τ₁ _ τ₂ _
      dsimp only [g₀]
      split_ifs
      · exact (abs_abs_sub_abs_le_abs_sub (τ₂ - s) (τ₁ - s)).trans_eq (by ring_nf)
      · exact (abs_abs_sub_abs_le_abs_sub (τ₂ - (1 - s)) (τ₁ - (1 - s))).trans_eq (by ring_nf)
    have hbound := abs_sub_patchEdgePotential_le G fV hadj_diff e₁ g₀ hg0 hg1 hglip γ
    have hf1_val : patchEdgePotential G fV e₁ g₀ (toMetricGraphEdge G h₁ s) = 0 := by
      have he1_eq : (⟨s(u₁, v₁), h₁⟩ : G.edgeSet) = e₁ := rfl
      dsimp only [toMetricGraphEdge]
      rw [he1_eq]
      rcases Sym2.eq_iff.mp (toMetricGraph_endpoints G e₁) with ⟨hsrc, _⟩ | ⟨hsrc, _⟩
      · simp only [hsrc, ↓reduceIte]
        rw [patchEdgePotential_edgeMap_of_eq G fV e₁ g₀ hg0 hg1 hs]
        simp [g₀, hsrc]
      · have hns : (toMetricGraph G).src e₁ ≠ u₁ := by rw [hsrc]; exact h₁.ne.symm
        simp only [hns, ↓reduceIte]
        have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs1, sub_le_self 1 hs0⟩
        rw [patchEdgePotential_edgeMap_of_eq G fV e₁ g₀ hg0 hg1 hs']
        simp [g₀, hns]
    have hf2_val : patchEdgePotential G fV e₁ g₀ (toMetricGraphEdge G h₂ t) =
        min (min (s + (G.dist u₁ u₂ : ℝ) + t) ((1 - s) + (G.dist v₁ u₂ : ℝ) + t))
          (min (s + (G.dist u₁ v₂ : ℝ) + (1 - t)) ((1 - s) + (G.dist v₁ v₂ : ℝ) + (1 - t))) := by
      have hmin_eq :
          min (fV u₂ + t) (fV v₂ + (1 - t)) =
            min (min (s + (G.dist u₁ u₂ : ℝ) + t) ((1 - s) + (G.dist v₁ u₂ : ℝ) + t))
              (min (s + (G.dist u₁ v₂ : ℝ) + (1 - t))
                ((1 - s) + (G.dist v₁ v₂ : ℝ) + (1 - t))) := by
        simp only [fV, hreach, ↓reduceIte, hr_u1v2, min_add]
      rw [← hmin_eq]
      have he2_eq : (⟨s(u₂, v₂), h₂⟩ : G.edgeSet) = e₂ := rfl
      dsimp only [toMetricGraphEdge]
      rw [he2_eq]
      rcases Sym2.eq_iff.mp (toMetricGraph_endpoints G e₂) with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
      · simp only [hsrc, ↓reduceIte]
        rw [patchEdgePotential_edgeMap_of_ne G fV hadj_diff e₁ g₀ he12 ht, hsrc, htgt]
      · have hns : (toMetricGraph G).src e₂ ≠ u₂ := by rw [hsrc]; exact h₂.ne.symm
        simp only [hns, ↓reduceIte]
        have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht1, sub_le_self 1 ht0⟩
        rw [patchEdgePotential_edgeMap_of_ne G fV hadj_diff e₁ g₀ he12 ht',
          hsrc, htgt, _root_.sub_sub_cancel]
        exact min_comm _ _
    rw [hf1_val, hf2_val, sub_zero] at hbound
    exact (le_abs_self _).trans hbound

/-- `(toMetricGraph G).IsPreconnected` holds if and only if `G.Preconnected`. -/
theorem isPreconnected_toMetricGraph_iff (G : _root_.SimpleGraph V) :
    (toMetricGraph G).IsPreconnected ↔ G.Preconnected := by
  constructor
  · intro hpre u v
    have hconn : MetricGraph.AreConnected (toMetricGraph G) (.vertex u) (.vertex v) :=
      (MetricGraph.areConnected_iff (toMetricGraph G) _ _).mpr
        (_root_.MetricGraph.exists_segWalk hpre _ _)
    rw [MetricGraph.areConnected_def, pathEDist_toMetricGraph_vertex] at hconn
    exact G.reachable_of_edist_ne_top (by simpa using hconn.ne)
  · intro hpre u v
    obtain ⟨p⟩ := hpre u v
    exact ⟨Walk.toMetricGraphWalk G p⟩

/-- `(toMetricGraph G).IsConnected` holds if and only if `G.Connected`. -/
theorem isConnected_toMetricGraph_iff (G : _root_.SimpleGraph V) :
    (toMetricGraph G).IsConnected ↔ G.Connected :=
  ⟨fun h ↦ { nonempty := h.1, preconnected := (isPreconnected_toMetricGraph_iff G).mp h.2 },
   fun h ↦ ⟨h.nonempty, (isPreconnected_toMetricGraph_iff G).mpr h.preconnected⟩⟩

end SimpleGraph

namespace MetricGraph

section CombIsoCorrespondenceAndSubtrees

variable {V BEdge : Type*}

/-- Every simple unit-length continuous graph `G` is combinatorially isomorphic to the continuous
realization `SimpleGraph.toMetricGraph (toSimpleGraph G)` of its underlying simple graph. -/
@[expose] noncomputable def combIsoToMetricGraph (G : _root_.MetricGraph V BEdge Empty)
    [hG : IsSimpleUnitGraph G] : G.CombIso (SimpleGraph.toMetricGraph (toSimpleGraph G)) :=
  have hex :
      ∀ e : (toSimpleGraph G).edgeSet, ∃ e' : BEdge, s(G.src e', G.tgt e') = e.1 := by
    rintro ⟨⟨u, v⟩, he⟩
    exact ((toSimpleGraph_adj G u v).mp ((toSimpleGraph G).mem_edgeSet.mp he)).2
  { vEquiv := Equiv.refl V
    bEdgeEquiv :=
      { toFun := fun e ↦
          ⟨s(G.src e, G.tgt e), (toSimpleGraph_adj G _ _).mpr ⟨hG.loopless e, e, rfl⟩⟩
        invFun := fun e ↦ Classical.choose (hex e)
        left_inv := fun e ↦ hG.simple _ _ (Classical.choose_spec (hex _))
        right_inv := fun e ↦ Subtype.ext (Classical.choose_spec (hex e)) }
    rayEquiv := Equiv.refl Empty
    edgeLen_eq := fun e ↦ by simp [hG.edgeLen_eq_one e]
    endpoints_eq := fun e ↦ by simp
    rayOrigin_eq := fun r ↦ Empty.elim r }

/-- The vertex equivalence of `combIsoToMetricGraph G` is the identity on `V`. -/
@[simp] theorem combIsoToMetricGraph_vEquiv (G : _root_.MetricGraph V BEdge Empty)
    [IsSimpleUnitGraph G] : (combIsoToMetricGraph G).vEquiv = Equiv.refl V := rfl

/-- The ray equivalence of `combIsoToMetricGraph G` is the identity on `Empty`. -/
@[simp] theorem combIsoToMetricGraph_rayEquiv (G : _root_.MetricGraph V BEdge Empty)
    [IsSimpleUnitGraph G] : (combIsoToMetricGraph G).rayEquiv = Equiv.refl Empty := rfl

/-- The point equivalence of `combIsoToMetricGraph G` fixes every vertex `.vertex v`. -/
@[simp] theorem combIsoToMetricGraph_pointEquiv_vertex (G : _root_.MetricGraph V BEdge Empty)
    [IsSimpleUnitGraph G] (v : V) :
    (combIsoToMetricGraph G).pointEquiv (.vertex v) = .vertex v := by
  rw [_root_.MetricGraph.CombIso.pointEquiv_vertex]; rfl

/-- Every point of a rayless metric graph is either a vertex or an open-edge point `G.edgeMap e t`
with `t ∈ Set.Ioo 0 (G.edgeLen e)`. -/
theorem eq_vertex_or_edgeMap_of_ray_empty (G : _root_.MetricGraph V BEdge Empty) (x : G.Point) :
    (∃ v : V, x = .vertex v) ∨
      ∃ (e : BEdge) (t : ℝ), t ∈ Set.Ioo 0 (G.edgeLen e) ∧ x = G.edgeMap e t := by
  cases x with
  | vertex v => exact Or.inl ⟨v, rfl⟩
  | edge e t => exact Or.inr ⟨e, t.1, t.2, (G.edgeMap_coe_Ioo e t).symm⟩
  | ray r _ => exact Empty.elim r

variable {Ray : Type*}

/-- Continuity of a curve `γ : ℝ → G.Point` on a real subset `s` with respect to `pathEDist G`. -/
def IsContinuousCurveOn (G : _root_.MetricGraph V BEdge Ray) (γ : ℝ → G.Point) (s : Set ℝ) :
    Prop :=
  ∀ t₀ ∈ s, ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ t ∈ s, |t - t₀| < δ →
    pathEDist G (γ t₀) (γ t) < ENNReal.ofReal ε

/-- Definitional expansion of `PaperLib.MetricGraph.IsContinuousCurveOn`. -/
lemma isContinuousCurveOn_def (G : _root_.MetricGraph V BEdge Ray) (γ : ℝ → G.Point) (s : Set ℝ) :
    IsContinuousCurveOn G γ s =
      ∀ t₀ ∈ s, ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ t ∈ s, |t - t₀| < δ →
        pathEDist G (γ t₀) (γ t) < ENNReal.ofReal ε := by
  unfold IsContinuousCurveOn; rfl

/-- A subset `S : Set G.Point` is path-connected inside `S` if every two points `x, y ∈ S`
can be joined by a continuous curve `γ : [0, L] → G.Point` whose image lies in `S`. -/
def IsPathConnectedSubset (G : _root_.MetricGraph V BEdge Ray) (S : Set G.Point) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ (L : ℝ) (γ : ℝ → G.Point), 0 ≤ L ∧
    IsContinuousCurveOn G γ (Set.Icc 0 L) ∧ γ 0 = x ∧ γ L = y ∧ γ '' Set.Icc 0 L ⊆ S

/-- Definitional expansion of `PaperLib.MetricGraph.IsPathConnectedSubset`. -/
lemma isPathConnectedSubset_def (G : _root_.MetricGraph V BEdge Ray) (S : Set G.Point) :
    IsPathConnectedSubset G S =
      ∀ x ∈ S, ∀ y ∈ S, ∃ (L : ℝ) (γ : ℝ → G.Point), 0 ≤ L ∧
        IsContinuousCurveOn G γ (Set.Icc 0 L) ∧ γ 0 = x ∧ γ L = y ∧ γ '' Set.Icc 0 L ⊆ S := by
  unfold IsPathConnectedSubset; rfl

/-- A continuous path segment between `p` and `q` in `G` is the image of an injective continuous
curve `γ : [0, L] → G.Point` with `0 ≤ L`, `γ 0 = p`, and `γ L = q`. -/
def IsContinuousPath (G : _root_.MetricGraph V BEdge Ray) (p q : G.Point) (P : Set G.Point) :
    Prop :=
  ∃ (L : ℝ) (γ : ℝ → G.Point), 0 ≤ L ∧ IsContinuousCurveOn G γ (Set.Icc 0 L) ∧
    Set.InjOn γ (Set.Icc 0 L) ∧ γ 0 = p ∧ γ L = q ∧ P = γ '' Set.Icc 0 L

/-- Definitional expansion of `PaperLib.MetricGraph.IsContinuousPath`. -/
lemma isContinuousPath_def (G : _root_.MetricGraph V BEdge Ray) (p q : G.Point) (P : Set G.Point) :
    IsContinuousPath G p q P =
      ∃ (L : ℝ) (γ : ℝ → G.Point), 0 ≤ L ∧ IsContinuousCurveOn G γ (Set.Icc 0 L) ∧
        Set.InjOn γ (Set.Icc 0 L) ∧ γ 0 = p ∧ γ L = q ∧ P = γ '' Set.Icc 0 L := by
  unfold IsContinuousPath; rfl

/-- A continuous subgraph of `G` is a union of points in a finite family of continuous path
segments in `G`. -/
def IsContinuousSubgraph (G : _root_.MetricGraph V BEdge Ray) (H : Set G.Point) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Set G.Point),
    (∀ i : Fin k, ∃ p q : G.Point, IsContinuousPath G p q (P i)) ∧ H = ⋃ i : Fin k, P i

/-- Definitional expansion of `PaperLib.MetricGraph.IsContinuousSubgraph`. -/
lemma isContinuousSubgraph_def (G : _root_.MetricGraph V BEdge Ray) (H : Set G.Point) :
    IsContinuousSubgraph G H =
      ∃ (k : ℕ) (P : Fin k → Set G.Point),
        (∀ i : Fin k, ∃ p q : G.Point, IsContinuousPath G p q (P i)) ∧ H = ⋃ i : Fin k, P i := by
  unfold IsContinuousSubgraph; rfl

/-- A continuous cycle in `G` is a union of two continuous path segments sharing endpoints `p, q`
whose interiors are nonempty and disjoint. -/
def IsContinuousCycle (G : _root_.MetricGraph V BEdge Ray) (C : Set G.Point) : Prop :=
  ∃ (p q : G.Point) (P₁ P₂ : Set G.Point),
    IsContinuousPath G p q P₁ ∧ IsContinuousPath G p q P₂ ∧
      (P₁ \ {p, q}).Nonempty ∧ (P₂ \ {p, q}).Nonempty ∧
      Disjoint (P₁ \ {p, q}) (P₂ \ {p, q}) ∧ C = P₁ ∪ P₂

/-- Definitional expansion of `PaperLib.MetricGraph.IsContinuousCycle`. -/
lemma isContinuousCycle_def (G : _root_.MetricGraph V BEdge Ray) (C : Set G.Point) :
    IsContinuousCycle G C =
      ∃ (p q : G.Point) (P₁ P₂ : Set G.Point),
        IsContinuousPath G p q P₁ ∧ IsContinuousPath G p q P₂ ∧
          (P₁ \ {p, q}).Nonempty ∧ (P₂ \ {p, q}).Nonempty ∧
          Disjoint (P₁ \ {p, q}) (P₂ \ {p, q}) ∧ C = P₁ ∪ P₂ := by
  unfold IsContinuousCycle; rfl

/-- A continuous subtree of `G` is a nonempty path-connected continuous subgraph containing no
continuous cycle. -/
def IsContinuousSubtree (G : _root_.MetricGraph V BEdge Ray) (T : Set G.Point) : Prop :=
  T.Nonempty ∧ IsContinuousSubgraph G T ∧ IsPathConnectedSubset G T ∧
    ¬ ∃ C ⊆ T, IsContinuousCycle G C

/-- Definitional expansion of `PaperLib.MetricGraph.IsContinuousSubtree`. -/
lemma isContinuousSubtree_def (G : _root_.MetricGraph V BEdge Ray) (T : Set G.Point) :
    IsContinuousSubtree G T =
      (T.Nonempty ∧ IsContinuousSubgraph G T ∧ IsPathConnectedSubset G T ∧
        ¬ ∃ C ⊆ T, IsContinuousCycle G C) := by
  unfold IsContinuousSubtree; rfl

private lemma le_segWalk_length_edgeMap_of_pos (G : _root_.MetricGraph V BEdge Ray)
    (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀) (hle_ℓ₀ : ∀ e, ℓ₀ ≤ G.edgeLen e)
    (e₀ : BEdge) (hnot : G.src e₀ ≠ G.tgt e₀)
    {u v : ℝ} (hu : u ∈ Set.Icc 0 (G.edgeLen e₀)) (hv : v ∈ Set.Icc 0 (G.edgeLen e₀))
    (γ : G.SegWalk (G.edgeMap e₀ u) (G.edgeMap e₀ v)) :
    min |v - u| (ℓ₀ / 2) ≤ γ.length := by
  classical
  let d := min |v - u| (ℓ₀ / 2)
  rcases le_total d 0 with hd0 | hd0
  · exact hd0.trans γ.length_nonneg
  · let fV : V → ℝ := fun w ↦
      if w = G.src e₀ then max 0 (d - u)
      else if w = G.tgt e₀ then max 0 (d - (G.edgeLen e₀ - u))
      else 0
    let fE : BEdge → ℝ → ℝ := fun e t ↦
      if e = e₀ then max 0 (d - |t - u|)
      else fV (G.src e) + (t / G.edgeLen e) * (fV (G.tgt e) - fV (G.src e))
    let f : G.Point → ℝ := G.mkFun fV fE (fun r _ ↦ fV (G.rayOrigin r))
    have hf0 : fE e₀ 0 = fV (G.src e₀) := by
      simp [fE, fV, abs_of_nonneg hu.1]
    have hfl : fE e₀ (G.edgeLen e₀) = fV (G.tgt e₀) := by
      simp [fE, fV, hnot.symm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have hfV_nonneg : ∀ w, 0 ≤ fV w := fun w ↦ by
      dsimp only [fV]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_left _ _
      · exact le_rfl
    have hfV_le_d : ∀ w, fV w ≤ d := fun w ↦ by
      dsimp only [fV]
      split_ifs
      · exact max_le hd0 (sub_le_self d hu.1)
      · exact max_le hd0 (sub_le_self d (sub_nonneg.mpr hu.2))
      · exact hd0
    have hedge : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
        |f (G.edgeMap e t) - f (G.edgeMap e s)| ≤ |t - s| := by
      intro e s hs t ht
      dsimp only [f]
      by_cases he : e = e₀
      · subst he
        rw [G.mkFun_edgeMap fV fE _ e hf0 hfl ht, G.mkFun_edgeMap fV fE _ e hf0 hfl hs]
        simp only [fE, ↓reduceIte]
        refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
        rw [sub_zero, abs_zero, max_eq_right (abs_nonneg _)]
        have hsub : d - |t - u| - (d - |s - u|) = -(|t - u| - |s - u|) := by ring
        rw [hsub, abs_neg]
        exact (abs_abs_sub_abs_le_abs_sub (t - u) (s - u)).trans_eq (by ring_nf)
      · have he0 : fE e 0 = fV (G.src e) := by simp [fE, he]
        have hel : fE e (G.edgeLen e) = fV (G.tgt e) := by
          simp [fE, he, div_self (G.edgeLen_ne_zero e)]
        rw [G.mkFun_edgeMap fV fE _ e he0 hel ht, G.mkFun_edgeMap fV fE _ e he0 hel hs]
        simp only [fE, he, ↓reduceIte]
        have hsub :
            fV (G.src e) + t / G.edgeLen e * (fV (G.tgt e) - fV (G.src e)) -
              (fV (G.src e) + s / G.edgeLen e * (fV (G.tgt e) - fV (G.src e))) =
            (t - s) * ((fV (G.tgt e) - fV (G.src e)) / G.edgeLen e) := by ring
        rw [hsub, abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        rw [abs_div, abs_of_pos (G.edgeLen_pos e), div_le_one (G.edgeLen_pos e)]
        have hdiff : |fV (G.tgt e) - fV (G.src e)| ≤ d := by
          rw [abs_sub_le_iff]
          constructor <;> linarith [hfV_nonneg (G.src e), hfV_nonneg (G.tgt e),
            hfV_le_d (G.src e), hfV_le_d (G.tgt e)]
        exact hdiff.trans ((min_le_right _ _).trans (by linarith [hle_ℓ₀ e]))
    have hray : ∀ r : Ray, ∀ s ≥ 0, ∀ t ≥ 0,
        |f (G.rayMap r t) - f (G.rayMap r s)| ≤ |t - s| := by
      intro r s hs t ht
      dsimp only [f]
      rw [G.mkFun_rayMap fV fE _ r rfl ht, G.mkFun_rayMap fV fE _ r rfl hs]
      simp
    have hbound := G.abs_sub_le_segWalk_length hedge hray γ
    have hfu : f (G.edgeMap e₀ u) = d := by
      dsimp only [f]
      rw [G.mkFun_edgeMap fV fE _ e₀ hf0 hfl hu]
      simp [fE, hd0]
    have hfv : f (G.edgeMap e₀ v) = 0 := by
      dsimp only [f]
      rw [G.mkFun_edgeMap fV fE _ e₀ hf0 hfl hv]
      simp only [fE, ↓reduceIte, max_eq_left_iff, sub_nonpos]
      exact min_le_left _ _
    rw [hfu, hfv, zero_sub, abs_neg, abs_of_nonneg hd0] at hbound
    exact hbound

private lemma continuousOn_of_isContinuousCurveOn_Icc (G : _root_.MetricGraph V BEdge Ray)
    [Fact G.HasPosInfEdgeLen] {γ : ℝ → G.Point} {L : ℝ}
    (hγ : IsContinuousCurveOn G γ (Set.Icc 0 L)) (e₀ : BEdge) (hnot : G.src e₀ ≠ G.tgt e₀)
    (hsub0 : γ '' Set.Icc 0 L ⊆ G.closedEdgeSet e₀) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 L) ∧
      ∀ t ∈ Set.Icc 0 L, f t ∈ Set.Icc 0 (G.edgeLen e₀) ∧ γ t = G.edgeMap e₀ (f t) := by
  classical
  have hmem : ∀ t ∈ Set.Icc 0 L, ∃ u ∈ Set.Icc 0 (G.edgeLen e₀), γ t = G.edgeMap e₀ u := by
    intro t ht
    obtain ⟨u, hu, hgu⟩ := hsub0 ⟨t, ht, rfl⟩
    exact ⟨u, hu, hgu.symm⟩
  choose g hg_mem hg_eq using hmem
  let f : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc 0 L then g t ht else 0
  have hf_mem : ∀ t ∈ Set.Icc 0 L, f t ∈ Set.Icc 0 (G.edgeLen e₀) := fun t ht ↦ by
    simp only [f, ht, ↓reduceDIte]; exact hg_mem t ht
  have hf_eq : ∀ t ∈ Set.Icc 0 L, γ t = G.edgeMap e₀ (f t) := fun t ht ↦ by
    simp only [f, ht, ↓reduceDIte]; exact hg_eq t ht
  refine ⟨f, fun t₀ ht₀ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_,
    fun t ht ↦ ⟨hf_mem t ht, hf_eq t ht⟩⟩
  obtain ⟨ℓ₀, hℓ₀, hle_ℓ₀⟩ := (Fact.out : G.HasPosInfEdgeLen)
  let ε' := min ε (ℓ₀ / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos hℓ₀)
  obtain ⟨δ, hδ, hdist⟩ := hγ t₀ ht₀ ε' hε'
  refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
  have hd := hdist t ht (by simpa [Real.dist_eq] using htd)
  rw [hf_eq t₀ ht₀, hf_eq t ht] at hd
  have hlow : ENNReal.ofReal (min |f t - f t₀| (ℓ₀ / 2)) ≤
      pathEDist G (G.edgeMap e₀ (f t₀)) (G.edgeMap e₀ (f t)) := by
    rw [le_pathEDist_iff_segWalk]
    intro seg
    exact ENNReal.ofReal_le_ofReal
      (le_segWalk_length_edgeMap_of_pos G ℓ₀ hℓ₀ hle_ℓ₀ e₀ hnot
        (hf_mem t₀ ht₀) (hf_mem t ht) seg)
  have hlt_min : min |f t - f t₀| (ℓ₀ / 2) < ε' :=
    (ENNReal.ofReal_lt_ofReal_iff hε').mp (lt_of_le_of_lt hlow hd)
  have habs : |f t - f t₀| < ε' := by
    rcases min_lt_iff.mp hlt_min with h1 | h2
    · exact h1
    · exact False.elim (h2.not_ge (min_le_right _ _))
  rw [Real.dist_eq]
  exact lt_of_lt_of_le habs (min_le_left _ _)

/-- Every closed subinterval `G.edgeMap e '' Set.Icc a b` along a non-loop bounded edge `e`
(with `0 ≤ a ≤ b ≤ G.edgeLen e`) is a continuous subtree of `G`. -/
theorem isContinuousSubtree_edgeMap_Icc (G : _root_.MetricGraph V BEdge Ray)
    [Fact G.HasPosInfEdgeLen] (e : BEdge) (hnot : G.src e ≠ G.tgt e)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ G.edgeLen e) :
    IsContinuousSubtree G (G.edgeMap e '' Set.Icc a b) := by
  refine ⟨⟨G.edgeMap e a, a, ⟨le_rfl, hab⟩, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨1, fun _ ↦ G.edgeMap e '' Set.Icc a b, fun _ ↦ ?_, by ext; simp⟩
    refine ⟨G.edgeMap e a, G.edgeMap e b, b - a, fun t ↦ G.edgeMap e (a + t), sub_nonneg.mpr hab,
      ?_, ?_, by simp, by simp [add_sub_cancel], ?_⟩
    · intro t₀ _ ε hε
      refine ⟨ε, hε, fun t _ ht ↦ ?_⟩
      refine lt_of_le_of_lt (pathEDist_edgeMap_le G e (a + t₀) (a + t)) ?_
      rw [ENNReal.ofReal_lt_ofReal_iff hε]
      simpa [add_sub_add_left_eq_sub] using ht
    · intro s hs t ht hst
      have hs' : a + s ∈ Set.Icc 0 (G.edgeLen e) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht' : a + t ∈ Set.Icc 0 (G.edgeLen e) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hinj := (G.injOn_edgeMap_Icc_iff e).mpr hnot hs' ht' hst
      linarith
    · ext x
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact ⟨u - a, ⟨by linarith [hu1], by linarith [hu2]⟩, by ring_nf⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨a + t, ⟨by linarith [ht1], by linarith [ht2]⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    refine ⟨|t - s|, fun u ↦ G.edgeMap e (if s ≤ t then s + u else s - u), abs_nonneg _,
      ?_, ?_, ?_, ?_⟩
    · intro u₀ _ ε hε
      refine ⟨ε, hε, fun u _ hu ↦ ?_⟩
      refine lt_of_le_of_lt (pathEDist_edgeMap_le G e _ _) ?_
      rw [ENNReal.ofReal_lt_ofReal_iff hε]
      split_ifs
      · simpa [add_sub_add_left_eq_sub] using hu
      · simpa [sub_sub_sub_cancel_left, abs_sub_comm] using hu
    · split_ifs <;> simp
    · split_ifs with hst
      · simp [abs_of_nonneg (sub_nonneg.mpr hst)]
      · have hts : t ≤ s := le_of_not_ge hst
        simp [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    · rintro _ ⟨u, ⟨hu0, huL⟩, rfl⟩
      split_ifs with hst
      · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at huL
        exact ⟨s + u, ⟨hs.1.trans (le_add_of_nonneg_right hu0), by linarith [ht.2]⟩, rfl⟩
      · have hts : t ≤ s := le_of_not_ge hst
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] at huL
        exact ⟨s - u, ⟨by linarith [ht.1], (sub_le_self s hu0).trans hs.2⟩, rfl⟩
  · rintro ⟨C, hCT, p, q, P₁, P₂, hp₁, hp₂, ⟨z, hzP₁, hzn⟩, _, hdisj, rfl⟩
    obtain ⟨L₁, γ₁, hL₁, hγ₁, hinj₁, hγ₁0, hγ₁L, rfl⟩ := hp₁
    obtain ⟨L₂, γ₂, hL₂, hγ₂, _, hγ₂0, hγ₂L, rfl⟩ := hp₂
    have hsub₁ : γ₁ '' Set.Icc 0 L₁ ⊆ G.closedEdgeSet e :=
      (Set.Subset.trans Set.subset_union_left hCT).trans
        (Set.image_mono (fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩))
    have hsub₂ : γ₂ '' Set.Icc 0 L₂ ⊆ G.closedEdgeSet e :=
      (Set.Subset.trans Set.subset_union_right hCT).trans
        (Set.image_mono (fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩))
    obtain ⟨f₁, hf₁_cont, hf₁_eq⟩ := continuousOn_of_isContinuousCurveOn_Icc G hγ₁ e hnot hsub₁
    obtain ⟨f₂, hf₂_cont, hf₂_eq⟩ := continuousOn_of_isContinuousCurveOn_Icc G hγ₂ e hnot hsub₂
    have hinj_e := (G.injOn_edgeMap_Icc_iff e).mpr hnot
    have h0_mem₁ : (0 : ℝ) ∈ Set.Icc 0 L₁ := ⟨le_rfl, hL₁⟩
    have hL_mem₁ : L₁ ∈ Set.Icc 0 L₁ := ⟨hL₁, le_rfl⟩
    have h0_mem₂ : (0 : ℝ) ∈ Set.Icc 0 L₂ := ⟨le_rfl, hL₂⟩
    have hL_mem₂ : L₂ ∈ Set.Icc 0 L₂ := ⟨hL₂, le_rfl⟩
    have hf12_0 : f₁ 0 = f₂ 0 := hinj_e (hf₁_eq 0 h0_mem₁).1 (hf₂_eq 0 h0_mem₂).1
      ((hf₁_eq 0 h0_mem₁).2.symm.trans (hγ₁0.trans (hγ₂0.symm.trans (hf₂_eq 0 h0_mem₂).2)))
    have hf12_L : f₁ L₁ = f₂ L₂ := hinj_e (hf₁_eq L₁ hL_mem₁).1 (hf₂_eq L₂ hL_mem₂).1
      ((hf₁_eq L₁ hL_mem₁).2.symm.trans (hγ₁L.trans (hγ₂L.symm.trans (hf₂_eq L₂ hL_mem₂).2)))
    obtain ⟨t₁, ht₁, rfl⟩ := hzP₁
    have hmem_uIcc : f₁ t₁ ∈ Set.uIcc (f₁ 0) (f₁ L₁) := by
      have hiv : ∀ {a b c : ℝ}, a ∈ Set.Icc 0 L₁ → b ∈ Set.Icc 0 L₁ → c ∈ Set.Icc 0 L₁ →
          f₁ c ∈ Set.uIcc (f₁ a) (f₁ b) → c ∈ Set.uIcc a b := by
        intro a b c ha hb hc hfc
        obtain ⟨t', ht', ht'eq⟩ := intermediate_value_uIcc
          (hf₁_cont.mono <| Set.uIcc_subset_Icc ha hb) hfc
        have ht'm := Set.uIcc_subset_Icc ha hb ht'
        exact (hinj₁ ht'm hc <| (hf₁_eq t' ht'm).2.trans <|
          (congrArg (G.edgeMap e) ht'eq).trans (hf₁_eq c hc).2.symm) ▸ ht'
      by_contra hnot
      rcases (by simp only [Set.mem_uIcc] at hnot ⊢; grind :
          f₁ 0 ∈ Set.uIcc (f₁ t₁) (f₁ L₁) ∨ f₁ L₁ ∈ Set.uIcc (f₁ 0) (f₁ t₁)) with h | h
      · exact hzn (by simp [le_antisymm
          ((Set.uIcc_of_le ht₁.2 ▸ hiv ht₁ hL_mem₁ h0_mem₁ h).1) ht₁.1, hγ₁0])
      · exact hzn (by simp [le_antisymm ht₁.2
          ((Set.uIcc_of_le ht₁.1 ▸ hiv h0_mem₁ ht₁ hL_mem₁ h).2), hγ₁L])
    rw [hf12_0, hf12_L] at hmem_uIcc
    obtain ⟨t₂, ht₂, ht₂eq⟩ := intermediate_value_uIcc (Set.uIcc_of_le hL₂ ▸ hf₂_cont) hmem_uIcc
    rw [Set.uIcc_of_le hL₂] at ht₂
    have hzP₂ : γ₁ t₁ ∈ γ₂ '' Set.Icc 0 L₂ :=
      ⟨t₂, ht₂, (hf₂_eq t₂ ht₂).2.trans
        ((congrArg (G.edgeMap e) ht₂eq).trans (hf₁_eq t₁ ht₁).2.symm)⟩
    exact Set.disjoint_left.mp hdisj ⟨⟨t₁, ht₁, rfl⟩, hzn⟩ ⟨hzP₂, hzn⟩

end CombIsoCorrespondenceAndSubtrees

end MetricGraph

end PaperLib
