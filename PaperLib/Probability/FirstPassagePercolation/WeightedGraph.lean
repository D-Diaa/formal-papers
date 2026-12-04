module

public import PaperLib.Analysis.MetricGraph.Geodesic
public import PaperLib.Probability.FirstPassagePercolation.Basic
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Metric Graphs and First-Passage Realizations

Develops weighted metric-graph realizations of simple graphs (`SimpleGraph.toWeightedMetricGraph`),
exact vertex and edge distance formulas (`SimpleGraph.dist_toWeightedMetricGraph_vertex_vertex`),
locally finite `MetricSpace` structures without uniform lower edge-length bounds
(`MetricGraph.metricSpaceOfIsLocallyFinite`), and geodesic and properness criteria
(`SimpleGraph.isGeodesicSpace_toWeightedMetricGraph`,
`SimpleGraph.properSpace_toWeightedMetricGraph`).

## Main declarations

* `ProbabilityTheory.fppEdgeWeight`: symmetric vertex-pair weight assignment induced by edge
  weights `ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ`.
* `SimpleGraph.toWeightedMetricGraph`: metric multigraph realization of a simple graph `G` whose
  edges have lengths given by `ω`.
* `SimpleGraph.dist_toWeightedMetricGraph_vertex_vertex`: agreement between intrinsic metric-graph
  distance and discrete first-passage time `PaperLib.ProbabilityTheory.fppDist` on vertices.
* `MetricGraph.metricSpaceOfIsLocallyFinite`: `MetricSpace` structure on any walk-preconnected
  locally finite metric multigraph without requiring a global positive infimum of edge lengths.
* `SimpleGraph.isGeodesicSpace_toWeightedMetricGraph`,
  `SimpleGraph.properSpace_toWeightedMetricGraph`: geodesic and properness criteria for weighted
  locally finite graphs satisfying a linear self-avoiding path lower bound.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

/-! ### 1. Weighted Edge Assignments and Metric Realizations -/

namespace ProbabilityTheory

variable {V : Type*} (G : SimpleGraph V)

/-- Symmetric vertex-pair edge weight induced by `ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ`
(`ω e` on adjacent pairs and `0` otherwise). -/
noncomputable def fppEdgeWeight (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (u v : V) : ℝ := by
  classical
  exact if h : G.Adj u v then ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ else 0

lemma fppEdgeWeight_def (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) [DecidableRel G.Adj]
    (u v : V) :
    fppEdgeWeight G ω u v =
      if h : G.Adj u v then ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ else 0 := by
  simp only [fppEdgeWeight]; split_ifs <;> rfl

@[simp, grind =]
lemma fppEdgeWeight_adj (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) {u v : V}
    (h : G.Adj u v) :
    fppEdgeWeight G ω u v = ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := by
  classical simp [fppEdgeWeight, h]

@[simp]
lemma fppEdgeWeight_not_adj (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) {u v : V}
    (h : ¬ G.Adj u v) : fppEdgeWeight G ω u v = 0 := by
  classical simp [fppEdgeWeight, h]

lemma fppEdgeWeight_symm (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) {u v : V} :
    fppEdgeWeight G ω u v = fppEdgeWeight G ω v u := by
  classical
  by_cases h : G.Adj u v
  · rw [fppEdgeWeight_adj G ω h, fppEdgeWeight_adj G ω h.symm]
    congr 1; exact Subtype.ext Sym2.eq_swap
  · rw [fppEdgeWeight_not_adj G ω h, fppEdgeWeight_not_adj G ω (fun h' ↦ h h'.symm)]

lemma fppEdgeWeight_nonneg {ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ}
    (hnn : ∀ e, 0 ≤ ω e) {u v : V} (h : G.Adj u v) :
    0 ≤ fppEdgeWeight G ω u v := by
  rw [fppEdgeWeight_adj G ω h]; exact hnn _

lemma fppEdgeWeight_pos {ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ}
    (hpos : ∀ e, 0 < ω e) {u v : V} (h : G.Adj u v) :
    0 < fppEdgeWeight G ω u v := by
  rw [fppEdgeWeight_adj G ω h]; exact hpos _

end ProbabilityTheory

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Weighted metric graph realization of a simple graph `G` with edge lengths `ω e > 0`
for each unordered edge `e : { p : Sym2 V // p ∈ G.edgeSet }` and no unbounded rays. -/
noncomputable def toWeightedMetricGraph (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) :
    MetricGraph V { p : Sym2 V // p ∈ G.edgeSet } Empty where
  src e := (Quot.out e.1).1
  tgt e := (Quot.out e.1).2
  edgeLenPos e := ⟨ω e, hpos e⟩
  rayOrigin := Empty.elim

lemma toWeightedMetricGraph_def (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) :
    G.toWeightedMetricGraph ω hpos =
      ⟨fun e ↦ (Quot.out e.1).1, fun e ↦ (Quot.out e.1).2, fun e ↦ ⟨ω e, hpos e⟩,
        Empty.elim⟩ := rfl

@[simp, grind =]
lemma toWeightedMetricGraph_edgeLen (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) (e : { p : Sym2 V // p ∈ G.edgeSet }) :
    (G.toWeightedMetricGraph ω hpos).edgeLen e = ω e := rfl

@[simp, grind =]
lemma toWeightedMetricGraph_endpoints (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) (e : { p : Sym2 V // p ∈ G.edgeSet }) :
    s((G.toWeightedMetricGraph ω hpos).src e, (G.toWeightedMetricGraph ω hpos).tgt e) = e.1 :=
  Quot.out_eq e.1

/-- Every bounded edge of `G.toWeightedMetricGraph ω hpos` joins adjacent vertices of `G`. -/
theorem toWeightedMetricGraph_adj (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) (e : { p : Sym2 V // p ∈ G.edgeSet }) :
    G.Adj ((G.toWeightedMetricGraph ω hpos).src e) ((G.toWeightedMetricGraph ω hpos).tgt e) :=
  G.mem_edgeSet.mp ((G.toWeightedMetricGraph_endpoints ω hpos e).symm ▸ e.2)

/-- Convert a combinatorial walk in `G` to a `MetricGraph.Walk` in `G.toWeightedMetricGraph ω hpos`.
-/
noncomputable def Walk.toWeightedMetricGraphWalk {G : SimpleGraph V}
    (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hpos : ∀ e, 0 < ω e) :
    ∀ {u v : V}, G.Walk u v → (G.toWeightedMetricGraph ω hpos).Walk u v
  | u, _, .nil => .nil u
  | u, _, .cons (v := w) h p => by
    classical
    let e : { q : Sym2 V // q ∈ G.edgeSet } := ⟨s(u, w), G.mem_edgeSet.mpr h⟩
    have hor := Sym2.eq_iff.mp (G.toWeightedMetricGraph_endpoints ω hpos e)
    exact if hc : (G.toWeightedMetricGraph ω hpos).src e = u ∧
        (G.toWeightedMetricGraph ω hpos).tgt e = w then
      .consFwd e hc.1 hc.2 (p.toWeightedMetricGraphWalk ω hpos)
    else
      let hc' := hor.resolve_left hc
      .consBwd e hc'.2 hc'.1 (p.toWeightedMetricGraphWalk ω hpos)

@[simp, grind =]
theorem length_toWeightedMetricGraphWalk {G : SimpleGraph V}
    (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hpos : ∀ e, 0 < ω e) {u v : V} (p : G.Walk u v) :
    (p.toWeightedMetricGraphWalk ω hpos).length =
      PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) p := by
  induction p with
  | nil => simp [Walk.toWeightedMetricGraphWalk]
  | @cons u w _ h p ih =>
    classical
    simp only [Walk.toWeightedMetricGraphWalk, PaperLib.ProbabilityTheory.fppWalkTime_cons,
      ProbabilityTheory.fppEdgeWeight_adj G ω h]
    split_ifs <;> simp [ih, add_comm]

/-- Convert a `MetricGraph.Walk` in `G.toWeightedMetricGraph ω hpos` to a walk in `G`. -/
noncomputable def ofWeightedMetricGraphWalk {G : SimpleGraph V}
    {ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ} {hpos : ∀ e, 0 < ω e} :
    ∀ {u v : V}, (G.toWeightedMetricGraph ω hpos).Walk u v → G.Walk u v
  | _, _, .nil _ => .nil
  | _, _, .consFwd e hs ht p =>
    .cons (hs ▸ ht ▸ G.toWeightedMetricGraph_adj ω hpos e) (ofWeightedMetricGraphWalk p)
  | _, _, .consBwd e ht hs p =>
    .cons (ht ▸ hs ▸ (G.toWeightedMetricGraph_adj ω hpos e).symm) (ofWeightedMetricGraphWalk p)

@[simp, grind =]
theorem length_ofWeightedMetricGraphWalk {G : SimpleGraph V}
    {ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ} {hpos : ∀ e, 0 < ω e} {u v : V}
    (p : (G.toWeightedMetricGraph ω hpos).Walk u v) :
    PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω)
      (ofWeightedMetricGraphWalk p) = p.length := by
  induction p with
  | nil _ => simp [ofWeightedMetricGraphWalk]
  | consFwd e hs ht _ ih =>
    have hadj := G.toWeightedMetricGraph_adj ω hpos e
    subst hs; subst ht
    simp [ofWeightedMetricGraphWalk, ih, hadj]
  | consBwd e ht hs _ ih =>
    have hadj := (G.toWeightedMetricGraph_adj ω hpos e).symm
    subst hs; subst ht
    have hsub : (⟨s((G.toWeightedMetricGraph ω hpos).tgt e,
        (G.toWeightedMetricGraph ω hpos).src e), G.mem_edgeSet.mpr hadj⟩ :
        { p : Sym2 V // p ∈ G.edgeSet }) = e :=
      Subtype.ext (Sym2.eq_swap.trans (G.toWeightedMetricGraph_endpoints ω hpos e))
    simp [ofWeightedMetricGraphWalk, ih, hadj, hsub]

theorem isPreconnected_toWeightedMetricGraph_iff
    (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hpos : ∀ e, 0 < ω e) :
    (G.toWeightedMetricGraph ω hpos).IsPreconnected ↔ G.Preconnected :=
  ⟨fun h u v ↦ let ⟨p⟩ := h u v; ⟨ofWeightedMetricGraphWalk p⟩,
   fun h u v ↦ let ⟨w⟩ := h u v; ⟨w.toWeightedMetricGraphWalk ω hpos⟩⟩

theorem isConnected_toWeightedMetricGraph_iff
    (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hpos : ∀ e, 0 < ω e) :
    (G.toWeightedMetricGraph ω hpos).IsConnected ↔ G.Connected := by
  rw [MetricGraph.isConnected_iff, G.isPreconnected_toWeightedMetricGraph_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ { preconnected := h2, nonempty := h1 },
    fun h ↦ ⟨h.nonempty, h.preconnected⟩⟩

instance instFactIsPreconnectedToWeightedMetricGraph [hconn : Fact G.Connected]
    (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hpos : ∀ e, 0 < ω e) :
    Fact (G.toWeightedMetricGraph ω hpos).IsPreconnected :=
  ⟨(G.isPreconnected_toWeightedMetricGraph_iff ω hpos).mpr hconn.out.preconnected⟩

/-- Exact agreement between vertex distance in `G.toWeightedMetricGraph ω hpos` and discrete
first-passage distance `PaperLib.ProbabilityTheory.fppDist G (ProbabilityTheory.fppEdgeWeight G ω)`.
-/
@[simp, grind =]
theorem dist_toWeightedMetricGraph_vertex_vertex [hconn : Fact G.Connected]
    (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hpos : ∀ e, 0 < ω e) (u v : V) :
    Dist.dist (MetricGraph.Point.vertex u : (G.toWeightedMetricGraph ω hpos).Point) (.vertex v) =
      PaperLib.ProbabilityTheory.fppDist G (ProbabilityTheory.fppEdgeWeight G ω) u v := by
  let Gw := G.toWeightedMetricGraph ω hpos
  let τ := ProbabilityTheory.fppEdgeWeight G ω
  have hτ_nn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ τ x y :=
    fun x y h ↦ ProbabilityTheory.fppEdgeWeight_nonneg G (fun e ↦ (hpos e).le) h
  have hτ_sym : ∀ ⦃x y : V⦄, G.Adj x y → τ x y = τ y x :=
    fun x y _ ↦ ProbabilityTheory.fppEdgeWeight_symm G ω
  refine le_antisymm ?_ ?_
  · rw [PaperLib.ProbabilityTheory.fppDist_def]
    refine le_csInf ?_ ?_
    · obtain ⟨p₀⟩ := hconn.out u v; exact ⟨_, p₀, rfl⟩
    · rintro _ ⟨p, rfl⟩
      simpa using Gw.dist_vertex_le_walk_length (p.toWeightedMetricGraphWalk ω hpos)
  · let fV : V → ℝ := fun w ↦ PaperLib.ProbabilityTheory.fppDist G τ u w
    let fE : { p : Sym2 V // p ∈ G.edgeSet } → ℝ → ℝ := fun e t ↦
      (1 - t / Gw.edgeLen e) * fV (Gw.src e) + (t / Gw.edgeLen e) * fV (Gw.tgt e)
    have hlip := Gw.abs_sub_le_dist_of_edge_ray_lipschitz (f := Gw.mkFun fV fE Empty.elim)
      (fun e s _ t _ ↦ by
        have hLpos : 0 < Gw.edgeLen e := Gw.edgeLen_pos e
        have hE0 : fE e 0 = fV (Gw.src e) := by simp [fE]
        have hEl : fE e (Gw.edgeLen e) = fV (Gw.tgt e) := by
          simp [fE, div_self hLpos.ne']
        rw [Gw.mkFun_edgeMap fV fE Empty.elim e hE0 hEl ‹_›,
          Gw.mkFun_edgeMap fV fE Empty.elim e hE0 hEl ‹_›]
        have hadj := G.toWeightedMetricGraph_adj ω hpos e
        have hd_le :
            PaperLib.ProbabilityTheory.fppDist G τ (Gw.src e) (Gw.tgt e) ≤ Gw.edgeLen e := by
          have h1 := PaperLib.ProbabilityTheory.fppDist_le_fppWalkTime hτ_nn hadj.toWalk
          simpa [τ, ProbabilityTheory.fppEdgeWeight_adj G ω hadj, Gw] using h1
        have htri1 :=
          PaperLib.ProbabilityTheory.fppDist_triangle hconn.out hτ_nn u (Gw.src e) (Gw.tgt e)
        have htri2 :=
          PaperLib.ProbabilityTheory.fppDist_triangle hconn.out hτ_nn u (Gw.tgt e) (Gw.src e)
        rw [PaperLib.ProbabilityTheory.fppDist_symm hτ_sym (Gw.tgt e) (Gw.src e)] at htri2
        have habs : |fV (Gw.tgt e) - fV (Gw.src e)| ≤ Gw.edgeLen e :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hdiff : fE e t - fE e s =
            ((t - s) / Gw.edgeLen e) * (fV (Gw.tgt e) - fV (Gw.src e)) := by
          dsimp only [fE]; ring
        rw [hdiff, abs_mul, abs_div, abs_of_pos hLpos]
        calc (|t - s| / Gw.edgeLen e) * |fV (Gw.tgt e) - fV (Gw.src e)|
            ≤ (|t - s| / Gw.edgeLen e) * Gw.edgeLen e :=
              mul_le_mul_of_nonneg_left habs (by positivity)
          _ = |t - s| := div_mul_cancel₀ _ hLpos.ne')
      (fun r ↦ Empty.elim r) (.vertex u) (.vertex v)
    simpa [fV, PaperLib.ProbabilityTheory.fppDist_self hτ_nn,
      abs_of_nonneg (PaperLib.ProbabilityTheory.fppDist_nonneg hτ_nn u v)] using hlip

end SimpleGraph

/-! ### 2. Local Metric Space and Geodesic / Properness Criteria -/

namespace MetricGraph

section LocallyFiniteMetric

variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

private lemma vertexSep_le_dist_local [DecidableEq V] (v : V) {ℓv : ℝ} (hℓv_pos : 0 < ℓv)
    (hsrc_le : ∀ e : BEdge, G.src e = v → ℓv ≤ G.edgeLen e)
    (htgt_le : ∀ e : BEdge, G.tgt e = v → ℓv ≤ G.edgeLen e) (y : G.Point) :
    G.mkFun (fun w ↦ if w = v then 0 else ℓv)
      (fun e u ↦ if G.src e = v then if G.tgt e = v then min (min u (G.edgeLen e - u)) ℓv
        else min u ℓv else if G.tgt e = v then min (G.edgeLen e - u) ℓv else ℓv)
      (fun r u ↦ if G.rayOrigin r = v then min u ℓv else ℓv) y ≤
      dist (Point.vertex v : G.Point) y := by
  let uV : V → ℝ := fun w ↦ if w = v then 0 else ℓv
  let uE : BEdge → ℝ → ℝ := fun e u ↦ if G.src e = v then
      if G.tgt e = v then min (min u (G.edgeLen e - u)) ℓv else min u ℓv
    else if G.tgt e = v then min (G.edgeLen e - u) ℓv else ℓv
  let uR : Ray → ℝ → ℝ := fun r u ↦ if G.rayOrigin r = v then min u ℓv else ℓv
  have hE0 : ∀ e, uE e 0 = uV (G.src e) := fun e ↦ by
    by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v
    · simp [uE, uV, hs, ht, hℓv_pos.le, G.edgeLen_nonneg e]
    · simp [uE, uV, hs, ht, hℓv_pos.le]
    · simp [uE, uV, hs, ht, htgt_le e ht]
    · simp [uE, uV, hs, ht]
  have hEl : ∀ e, uE e (G.edgeLen e) = uV (G.tgt e) := fun e ↦ by
    by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v
    · simp [uE, uV, hs, ht, hℓv_pos.le, G.edgeLen_nonneg e]
    · simp [uE, uV, hs, ht, hsrc_le e hs]
    · simp [uE, uV, hs, ht, hℓv_pos.le]
    · simp [uE, uV, hs, ht]
  have hR0 : ∀ r, uR r 0 = uV (G.rayOrigin r) := fun r ↦ by
    by_cases hr : G.rayOrigin r = v <;> simp [uR, uV, hr, hℓv_pos.le]
  have hb := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := G.mkFun uV uE uR)
    (fun e s hs t ht ↦ by
      rw [G.mkFun_edgeMap uV uE uR e (hE0 e) (hEl e) hs,
        G.mkFun_edgeMap uV uE uR e (hE0 e) (hEl e) ht]
      by_cases hsrc : G.src e = v <;> by_cases htgt : G.tgt e = v <;>
        simp only [uE, hsrc, htgt, ↓reduceIte]
      · refine (abs_min_sub_min_le_max _ ℓv _ ℓv).trans ?_
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
        exact (abs_min_sub_min_le_max _ _ _ _).trans
          (max_le le_rfl (by rw [sub_sub_sub_cancel_left, abs_sub_comm]))
      · exact (abs_min_sub_min_le_max _ ℓv _ ℓv).trans (by simp [abs_nonneg])
      · exact (abs_min_sub_min_le_max _ ℓv _ ℓv).trans
          (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left,
            abs_sub_comm])
      · simp)
    (fun r s hs t ht ↦ by
      rw [G.mkFun_rayMap uV uE uR r (hR0 r) hs, G.mkFun_rayMap uV uE uR r (hR0 r) ht]
      by_cases hr : G.rayOrigin r = v <;> simp only [uR, hr, ↓reduceIte]
      · exact (abs_min_sub_min_le_max _ ℓv _ ℓv).trans (by simp [abs_nonneg])
      · simp)
    (.vertex v) y
  have hv0 : G.mkFun uV uE uR (.vertex v) = 0 := by simp [uV]
  rw [hv0, sub_zero] at hb
  exact (le_abs_self _).trans hb

omit [Fact G.IsPreconnected] in
private lemma exists_local_edge_lower_bound (hloc : G.IsLocallyFinite) (v : V) :
    ∃ ℓv : ℝ, 0 < ℓv ∧ (∀ e : BEdge, G.src e = v → ℓv ≤ G.edgeLen e) ∧
      (∀ e : BEdge, G.tgt e = v → ℓv ≤ G.edgeLen e) := by
  classical
  have hfin : Finite (G.IncidHalfEdge v) := hloc v
  cases nonempty_fintype (G.IncidHalfEdge v)
  let lenH : G.IncidHalfEdge v → ℝ := fun h ↦ match h with
    | .outEdge e _ => G.edgeLen e
    | .inEdge e _ => G.edgeLen e
    | .ray _ _ => 1
  have hlen_pos : ∀ h : G.IncidHalfEdge v, 0 < lenH h := fun h ↦ by
    cases h with
    | outEdge e _ => exact G.edgeLen_pos e
    | inEdge e _ => exact G.edgeLen_pos e
    | ray _ _ => exact zero_lt_one
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h₀⟩ := hne
    let s : Finset ℝ := Finset.univ.image lenH
    have hs : s.Nonempty := ⟨lenH h₀, Finset.mem_image_of_mem _ (Finset.mem_univ h₀)⟩
    refine ⟨s.min' hs, ?_, ?_, ?_⟩
    · obtain ⟨h, _, hh⟩ := Finset.mem_image.mp (s.min'_mem hs)
      exact hh ▸ hlen_pos h
    · intro e he
      exact s.min'_le _ (Finset.mem_image_of_mem lenH (Finset.mem_univ (.outEdge e he)))
    · intro e he
      exact s.min'_le _ (Finset.mem_image_of_mem lenH (Finset.mem_univ (.inEdge e he)))
  · rw [not_nonempty_iff] at hne
    exact ⟨1, zero_lt_one, fun e he ↦ (hne.false (.outEdge e he)).elim,
      fun e he ↦ (hne.false (.inEdge e he)).elim⟩

/-- On any walk-preconnected locally finite metric multigraph, zero distance implies point
equality (even without a global positive lower bound on edge lengths). -/
theorem eq_of_dist_eq_zero_of_isLocallyFinite (hloc : G.IsLocallyFinite) {x y : G.Point}
    (hxy : dist x y = 0) : x = y := by
  classical
  cases x with
  | vertex v =>
    obtain ⟨ℓv, hℓv_pos, hsrc_le, htgt_le⟩ := G.exists_local_edge_lower_bound hloc v
    have hle := (G.vertexSep_le_dist_local v hℓv_pos hsrc_le htgt_le y).trans_eq hxy
    cases y with
    | vertex w =>
      by_cases hw : w = v
      · exact congrArg Point.vertex hw.symm
      · simp only [mkFun_vertex, hw, ↓reduceIte] at hle; linarith
    | edge e t =>
      simp only [mkFun_edge] at hle
      by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;>
        simp only [hs, ht, ↓reduceIte] at hle
      · linarith [lt_min (lt_min t.2.1 (sub_pos.mpr t.2.2)) hℓv_pos]
      · linarith [lt_min t.2.1 hℓv_pos]
      · linarith [lt_min (sub_pos.mpr t.2.2) hℓv_pos]
      · linarith
    | ray r t =>
      simp only [mkFun_ray] at hle
      by_cases hr : G.rayOrigin r = v <;> simp only [hr, ↓reduceIte] at hle
      · linarith [lt_min t.2 hℓv_pos]
      · linarith
  | edge e s =>
    by_cases hy : y ∈ G.openEdgeSet e
    · rcases hy with ⟨t, rfl⟩
      have hmin : min |t.1 - s.1| (G.edgeLen e - |t.1 - s.1|) ≤ 0 := by
        simpa [G.edgeMap_coe_Ioo e s, G.edgeMap_coe_Ioo e t, hxy] using
          G.min_abs_sub_le_dist_edgeMap e ⟨s.2.1.le, s.2.2.le⟩ ⟨t.2.1.le, t.2.2.le⟩
      have hlt : |t.1 - s.1| < G.edgeLen e :=
        abs_lt.mpr ⟨by linarith [s.2.2, t.2.1], by linarith [s.2.1, t.2.2]⟩
      rcases min_le_iff.mp hmin with h0 | h0
      · exact congrArg (Point.edge e) (Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h0)).symm)
      · linarith
    · linarith [G.min_le_dist_edge_of_notMem_openEdgeSet e s hy,
        lt_min s.2.1 (sub_pos.mpr s.2.2)]
  | ray r s =>
    by_cases hy : y ∈ G.openRaySet r
    · rcases hy with ⟨t, rfl⟩
      have h := G.dist_rayMap_eq_abs_sub r s.2.le t.2.le
      rw [G.rayMap_coe_Ioi r s, G.rayMap_coe_Ioi r t, hxy] at h
      exact congrArg (Point.ray r) (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h.symm)).symm)
    · have hs_pos : (0 : ℝ) < s.1 := s.2
      linarith [G.le_dist_ray_of_notMem_openRaySet r s hy]

/-- Genuine `MetricSpace` structure on `G.Point` for any walk-preconnected locally finite
metric multigraph `G`. -/
@[instance_reducible]
noncomputable def metricSpaceOfIsLocallyFinite (hloc : G.IsLocallyFinite) :
    MetricSpace G.Point where
  toPseudoMetricSpace := G.instPseudoMetricSpacePoint
  eq_of_dist_eq_zero := G.eq_of_dist_eq_zero_of_isLocallyFinite hloc

end LocallyFiniteMetric

section GeneralGeodesicSpace

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]

private noncomputable def segParam : ∀ {x y : G.Point}, G.SegWalk x y → ℝ → G.Point
  | x, _, .nil _ => fun _ ↦ x
  | _, _, .edgeSeg e s t _ _ q => fun u ↦
      if u < |t - s| then G.edgeMap e (s + (max 0 u / |t - s|) * (t - s))
      else segParam q (u - |t - s|)
  | _, _, .raySeg r _ _ _ _ _ => Empty.elim r

omit [Fact G.IsPreconnected] in
private lemma segParam_of_le_zero {x y : G.Point} (p : G.SegWalk x y) {u : ℝ} (hu : u ≤ 0) :
    segParam G p u = x := by
  induction p generalizing u with
  | nil _ => rfl
  | raySeg r => exact Empty.elim r
  | edgeSeg e s t _ _ q ih =>
    by_cases hlt : u < |t - s|
    · simp [segParam, hlt, max_eq_left hu]
    · have hst : t = s := sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [abs_nonneg (t - s)]) (abs_nonneg _)))
      subst hst; simp only [sub_self, abs_zero] at hlt
      simp only [segParam, sub_self, abs_zero, sub_zero, hlt, ↓reduceIte]; exact ih hu

omit [Fact G.IsPreconnected] in
private lemma segParam_of_length_le {x y : G.Point} (p : G.SegWalk x y) {u : ℝ}
    (hu : p.length ≤ u) : segParam G p u = y := by
  induction p generalizing u with
  | nil _ => rfl
  | raySeg r => exact Empty.elim r
  | edgeSeg e s t _ _ q ih =>
    simp only [SegWalk.length_edgeSeg] at hu
    have hlt : ¬ u < |t - s| := not_lt.mpr (by linarith [q.length_nonneg])
    simp only [segParam, hlt, ↓reduceIte]; exact ih (by linarith)

private lemma dist_segParam_le {x y : G.Point} (p : G.SegWalk x y) (u v : ℝ) :
    dist (segParam G p u) (segParam G p v) ≤ |v - u| := by
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]; exact this v u (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr huv)]
  induction p generalizing u v with
  | nil _ => simp [segParam, sub_nonneg.mpr huv]
  | raySeg r => exact Empty.elim r
  | edgeSeg e s t hs ht q ih =>
    have htail : ∀ {w : ℝ}, |t - s| ≤ w →
        segParam G (.edgeSeg e s t hs ht q) w = segParam G q (w - |t - s|) := fun hw ↦ by
      simp [segParam, not_lt.mpr hw]
    have hhead_dist : ∀ {a b : ℝ}, a ≤ b → b ≤ |t - s| →
        dist (segParam G (.edgeSeg e s t hs ht q) a)
          (segParam G (.edgeSeg e s t hs ht q) b) ≤ b - a := fun {a b} hab hbd ↦ by
      rcases eq_or_lt_of_le (abs_nonneg (t - s)) with hd0 | hdpos
      · rw [segParam_of_le_zero G _ (hab.trans (hbd.trans_eq hd0.symm)),
          segParam_of_le_zero G _ (hbd.trans_eq hd0.symm), dist_self]
        exact sub_nonneg.mpr hab
      · have hhead : ∀ {w : ℝ}, w ≤ |t - s| → segParam G (.edgeSeg e s t hs ht q) w =
            G.edgeMap e (s + (max 0 w / |t - s|) * (t - s)) := fun {w} hw ↦ by
          by_cases hwd : w < |t - s|
          · simp [segParam, hwd]
          · rw [le_antisymm hw (le_of_not_gt hwd), htail le_rfl, sub_self,
              segParam_of_le_zero G q le_rfl, max_eq_right (abs_nonneg _),
              div_self hdpos.ne', one_mul, add_sub_cancel]
        rw [hhead (hab.trans hbd), hhead hbd]
        refine (G.dist_edgeMap_le e _ _).trans ?_
        rw [show (s + (max 0 b / |t - s|) * (t - s)) - (s + (max 0 a / |t - s|) * (t - s)) =
            ((max 0 b - max 0 a) / |t - s|) * (t - s) by ring, abs_mul, abs_div,
          abs_of_pos hdpos, div_mul_cancel₀ _ hdpos.ne',
          abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl hab))]
        exact (max_sub_max_le_max 0 b 0 a).trans (max_le (by linarith) le_rfl)
    rcases le_total |t - s| u with hdu | hud
    · rw [htail hdu, htail (hdu.trans huv)]
      exact (ih (u - |t - s|) (v - |t - s|) (by linarith)).trans_eq (by ring)
    · rcases le_total v |t - s| with hvd | hdv
      · exact hhead_dist huv hvd
      · calc dist (segParam G _ u) (segParam G _ v)
            ≤ dist (segParam G _ u) (segParam G _ |t - s|) +
              dist (segParam G _ |t - s|) (segParam G _ v) := dist_triangle _ _ _
          _ ≤ (|t - s| - u) + (v - |t - s|) := add_le_add (hhead_dist hud le_rfl) (by
              rw [htail le_rfl, htail hdv]; exact (ih _ _ (by linarith)).trans_eq (by ring))
          _ = v - u := by ring

private noncomputable def mkEdgeSeg (e : BEdge) {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {x y : G.Point} (hx : G.edgeMap e s = x)
    (hy : G.edgeMap e t = y) : G.SegWalk x y :=
  (SegWalk.edgeSeg e s t hs ht (.nil _)).cast hx hy

omit [Fact G.IsPreconnected] in
private lemma length_mkEdgeSeg (e : BEdge) {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {x y : G.Point} (hx : G.edgeMap e s = x)
    (hy : G.edgeMap e t = y) : (G.mkEdgeSeg e hs ht hx hy).length = |t - s| := by
  dsimp only [mkEdgeSeg]; rw [SegWalk.length_cast, SegWalk.length_edgeSeg, SegWalk.length_nil]
  ring

private lemma exists_segWalk_vertex_point_of_walk
    (hwalk : ∀ u w : V, ∃ p : G.Walk u w, G.IsShortestWalk p) (u : V) (y : G.Point) :
    ∃ γ : G.SegWalk (.vertex u) y, γ.length = dist (Point.vertex u : G.Point) y := by
  have hvv : ∀ w : V, ∃ γ : G.SegWalk (.vertex u) (.vertex w),
      γ.length = dist (Point.vertex u : G.Point) (.vertex w) := fun w ↦ by
    obtain ⟨p, hp⟩ := hwalk u w
    exact ⟨p.toSegWalk, by simpa [G.isShortestWalk_iff] using hp⟩
  cases y with
  | vertex w => exact hvv w
  | ray r _ => exact Empty.elim r
  | edge e t =>
    have hx : (Point.vertex u : G.Point) ∉ G.openEdgeSet e :=
      Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e) (G.vertex_mem_vertexSet u)
    have ht : t.1 ∈ Set.Icc 0 (G.edgeLen e) := Set.Ioo_subset_Icc_self t.2
    have htent := G.geodesicDist_edgeMap_eq_min (.vertex u) e hx ht
    rw [G.edgeMap_coe_Ioo e t, geodesicDist_def, geodesicDist_def, geodesicDist_def] at htent
    rcases min_choice (dist (Point.vertex u : G.Point) (.vertex (G.src e)) + t.1)
        (dist (Point.vertex u : G.Point) (.vertex (G.tgt e)) + (G.edgeLen e - t.1)) with hm | hm
    · obtain ⟨γ, hγ⟩ := hvv (G.src e)
      refine ⟨γ.append (G.mkEdgeSeg e (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e)) ht
        (G.edgeMap_zero e) (G.edgeMap_coe_Ioo e t)), ?_⟩
      rw [SegWalk.length_append, hγ, G.length_mkEdgeSeg, sub_zero, abs_of_pos t.2.1, htent, hm]
    · obtain ⟨γ, hγ⟩ := hvv (G.tgt e)
      refine ⟨γ.append (G.mkEdgeSeg e (Set.right_mem_Icc.mpr (G.edgeLen_nonneg e)) ht
        (G.edgeMap_edgeLen e) (G.edgeMap_coe_Ioo e t)), ?_⟩
      rw [SegWalk.length_append, hγ, G.length_mkEdgeSeg, abs_sub_comm,
        abs_of_pos (sub_pos.mpr t.2.2), htent, hm]

/-- If every pair of vertices in a walk-preconnected rayless metric multigraph `G` is joined by a
shortest combinatorial walk, then `G.Point` is a geodesic metric space (`TauCeti.IsGeodesicSpace`).
-/
theorem isGeodesicSpace_of_exists_isShortestWalk
    (hwalk : ∀ u w : V, ∃ p : G.Walk u w, G.IsShortestWalk p) :
    TauCeti.IsGeodesicSpace G.Point where
  exists_isGeodesicSegment x y := by
    have hseg : ∀ a b : G.Point, ∃ γ : G.SegWalk a b, γ.length = dist a b := fun a b ↦ by
      cases a with
      | vertex u => exact G.exists_segWalk_vertex_point_of_walk hwalk u b
      | ray r _ => exact Empty.elim r
      | edge e s =>
        cases b with
        | vertex w =>
          obtain ⟨γ, hγ⟩ := G.exists_segWalk_vertex_point_of_walk hwalk w (.edge e s)
          exact ⟨γ.reverse, by rw [SegWalk.length_reverse, hγ, dist_comm]⟩
        | ray r _ => exact Empty.elim r
        | edge e' t =>
          have hs := Set.Ioo_subset_Icc_self s.2
          have ht := Set.Ioo_subset_Icc_self t.2
          by_cases he : e = e'
          · subst he
            have hmin := G.dist_edgeMap_eq_min e hs ht
            rw [G.edgeMap_coe_Ioo e s, G.edgeMap_coe_Ioo e t] at hmin
            rcases min_choice |t.1 - s.1| (G.edgeLen e - |t.1 - s.1| +
                dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))) with hm | hm
            · exact ⟨G.mkEdgeSeg e hs ht (G.edgeMap_coe_Ioo e s) (G.edgeMap_coe_Ioo e t),
                by rw [G.length_mkEdgeSeg, hmin, hm]⟩
            · obtain ⟨p, hp⟩ := hwalk (G.src e) (G.tgt e)
              rcases le_total s.1 t.1 with hst | hts
              · refine ⟨(G.mkEdgeSeg e hs (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e))
                  (G.edgeMap_coe_Ioo e s) (G.edgeMap_zero e)).append (p.toSegWalk.append
                  (G.mkEdgeSeg e (Set.right_mem_Icc.mpr (G.edgeLen_nonneg e)) ht
                  (G.edgeMap_edgeLen e) (G.edgeMap_coe_Ioo e t))), ?_⟩
                have h1 : |0 - s.1| = s.1 := by rw [zero_sub, abs_neg, abs_of_pos s.2.1]
                have h2 : |t.1 - G.edgeLen e| = G.edgeLen e - t.1 := by
                  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr t.2.2)]
                have h3 : |t.1 - s.1| = t.1 - s.1 := abs_of_nonneg (sub_nonneg.mpr hst)
                rw [SegWalk.length_append, SegWalk.length_append, G.length_mkEdgeSeg,
                  G.length_mkEdgeSeg, h1, h2, Walk.length_toSegWalk, (G.isShortestWalk_iff p).mp hp,
                  hmin, hm, h3]
                ring
              · refine ⟨(G.mkEdgeSeg e hs (Set.right_mem_Icc.mpr (G.edgeLen_nonneg e))
                  (G.edgeMap_coe_Ioo e s) (G.edgeMap_edgeLen e)).append (p.reverse.toSegWalk.append
                  (G.mkEdgeSeg e (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e)) ht
                  (G.edgeMap_zero e) (G.edgeMap_coe_Ioo e t))), ?_⟩
                have h1 : |G.edgeLen e - s.1| = G.edgeLen e - s.1 :=
                  abs_of_pos (sub_pos.mpr s.2.2)
                have h2 : |t.1 - 0| = t.1 := by rw [sub_zero, abs_of_pos t.2.1]
                have h3 : |t.1 - s.1| = s.1 - t.1 := by
                  rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hts)
                rw [SegWalk.length_append, SegWalk.length_append, G.length_mkEdgeSeg,
                  G.length_mkEdgeSeg, h1, h2, Walk.length_toSegWalk, Walk.length_reverse,
                  (G.isShortestWalk_iff p).mp hp, hmin, hm, h3]
                ring
          · have hy : (Point.edge e' t : G.Point) ∉ G.openEdgeSet e := by
              rintro ⟨u, hu⟩; injection hu with h1 _; exact he h1
            have hlt_or : s.1 + dist (Point.vertex (G.src e) : G.Point) (.edge e' t) ≤
                (G.edgeLen e - s.1) + dist (Point.vertex (G.tgt e) : G.Point) (.edge e' t) ∨
                (G.edgeLen e - s.1) + dist (Point.vertex (G.tgt e) : G.Point) (.edge e' t) ≤
                s.1 + dist (Point.vertex (G.src e) : G.Point) (.edge e' t) := le_total _ _
            have hge := G.geodesicDist_edgeMap_eq_min (.edge e' t) e hy hs
            rw [G.edgeMap_coe_Ioo e s, geodesicDist_def, geodesicDist_def, geodesicDist_def,
              dist_comm (Point.edge e' t : G.Point), dist_comm (Point.edge e' t : G.Point),
              dist_comm (Point.edge e' t : G.Point)] at hge
            rcases hlt_or with hle | hle
            · obtain ⟨q, hq⟩ := G.exists_segWalk_vertex_point_of_walk hwalk (G.src e) (.edge e' t)
              refine ⟨(G.mkEdgeSeg e hs (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e))
                (G.edgeMap_coe_Ioo e s) (G.edgeMap_zero e)).append q, ?_⟩
              rw [SegWalk.length_append, G.length_mkEdgeSeg, hq, hge,
                add_comm (Dist.dist (Point.vertex (G.src e) : G.Point) (.edge e' t)) s.1,
                add_comm (Dist.dist (Point.vertex (G.tgt e) : G.Point) (.edge e' t))
                  (G.edgeLen e - s.1),
                min_eq_left hle, zero_sub, abs_neg, abs_of_pos s.2.1]
            · obtain ⟨q, hq⟩ := G.exists_segWalk_vertex_point_of_walk hwalk (G.tgt e) (.edge e' t)
              refine ⟨(G.mkEdgeSeg e hs (Set.right_mem_Icc.mpr (G.edgeLen_nonneg e))
                (G.edgeMap_coe_Ioo e s) (G.edgeMap_edgeLen e)).append q, ?_⟩
              rw [SegWalk.length_append, G.length_mkEdgeSeg, hq, hge,
                add_comm (Dist.dist (Point.vertex (G.src e) : G.Point) (.edge e' t)) s.1,
                add_comm (Dist.dist (Point.vertex (G.tgt e) : G.Point) (.edge e' t))
                  (G.edgeLen e - s.1),
                min_eq_right hle, abs_of_pos (sub_pos.mpr s.2.2)]
    obtain ⟨p, hp⟩ := hseg x y
    refine ⟨fun t ↦ segParam G p (t * dist x y),
      TauCeti.isGeodesicSegment_of_dist_le (by rw [zero_mul, segParam_of_le_zero G p le_rfl])
        (by rw [one_mul, segParam_of_length_le G p hp.le])
        fun s _ t _ hst ↦ (dist_segParam_le G p (s * dist x y) (t * dist x y)).trans ?_⟩
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg dist_nonneg]

end GeneralGeodesicSpace

end MetricGraph

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Every locally finite simple graph induces a locally finite weighted metric graph. -/
theorem isLocallyFinite_toWeightedMetricGraph [∀ v : V, Finite (G.neighborSet v)]
    (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hpos : ∀ e, 0 < ω e) :
    (G.toWeightedMetricGraph ω hpos).IsLocallyFinite := by
  classical
  let Gw := G.toWeightedMetricGraph ω hpos
  intro v
  have hfin_src : Finite { e : { p : Sym2 V // p ∈ G.edgeSet } // Gw.src e = v } := by
    refine Finite.of_injective
      (fun e ↦ (⟨Gw.tgt e.1, (congrArg (fun u ↦ G.Adj u (Gw.tgt e.1)) e.2).mp
        (G.toWeightedMetricGraph_adj ω hpos e.1)⟩ : G.neighborSet v))
      fun e₁ e₂ h ↦ ?_
    have htgt : Gw.tgt e₁.1 = Gw.tgt e₂.1 := congrArg Subtype.val h
    ext; rw [← G.toWeightedMetricGraph_endpoints ω hpos e₁.1,
      ← G.toWeightedMetricGraph_endpoints ω hpos e₂.1, e₁.2, e₂.2, htgt]
  have hfin_tgt : Finite { e : { p : Sym2 V // p ∈ G.edgeSet } // Gw.tgt e = v } := by
    refine Finite.of_injective
      (fun e ↦ (⟨Gw.src e.1, (congrArg (fun u ↦ G.Adj u (Gw.src e.1)) e.2).mp
        (G.toWeightedMetricGraph_adj ω hpos e.1).symm⟩ : G.neighborSet v))
      fun e₁ e₂ h ↦ ?_
    have hsrc : Gw.src e₁.1 = Gw.src e₂.1 := congrArg Subtype.val h
    ext; rw [← G.toWeightedMetricGraph_endpoints ω hpos e₁.1,
      ← G.toWeightedMetricGraph_endpoints ω hpos e₂.1, e₁.2, e₂.2, hsrc]
  exact Finite.of_equiv _ (Gw.incidHalfEdgeEquivSum v).symm

/-- `MetricSpace` structure on `(G.toWeightedMetricGraph ω hpos).Point` for any connected locally
finite simple graph `G` and strictly positive edge weights `ω`. -/
@[instance_reducible]
noncomputable def metricSpaceToWeightedMetricGraph [Fact G.Connected]
    [∀ v : V, Finite (G.neighborSet v)] (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) :
    MetricSpace (G.toWeightedMetricGraph ω hpos).Point :=
  (G.toWeightedMetricGraph ω hpos).metricSpaceOfIsLocallyFinite
    (G.isLocallyFinite_toWeightedMetricGraph ω hpos)

/-- For any locally finite simple graph `G`, exact step count `n : ℕ`, and root `u : V`, there
are only finitely many combinatorial walks of length `n` starting at `u`. -/
theorem finite_walk_length_eq [∀ v : V, Finite (G.neighborSet v)] :
    ∀ (n : ℕ) (u : V), Finite { p : Σ v : V, G.Walk u v // p.2.length = n }
  | 0, u => by
    refine Finite.of_surjective (fun _ : Unit ↦ ⟨⟨u, .nil⟩, rfl⟩) ?_
    rintro ⟨⟨v, p⟩, hp⟩
    cases p with
    | nil => exact ⟨(), rfl⟩
    | cons _ _ => simp at hp
  | n + 1, u => by
    classical
    have : ∀ w : G.neighborSet u, Finite { p : Σ v : V, G.Walk w.1 v // p.2.length = n } :=
      fun w ↦ finite_walk_length_eq n w.1
    refine Finite.of_surjective
      (fun x : Σ w : G.neighborSet u, { p : Σ v : V, G.Walk w.1 v // p.2.length = n } ↦
        ⟨⟨x.2.1.1, .cons x.1.2 x.2.1.2⟩,
          (Walk.length_cons x.1.2 x.2.1.2).trans (congrArg Nat.succ x.2.2)⟩) ?_
    rintro ⟨⟨v, p⟩, hp⟩
    cases p with
    | nil => simp at hp
    | @cons _ w _ hadj q =>
      simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hp
      exact ⟨⟨⟨w, hadj⟩, ⟨⟨v, q⟩, hp⟩⟩, rfl⟩

/-- Any locally finite simple graph has finitely many walks of length at most `N` from `u`. -/
theorem finite_walk_length_le [∀ v : V, Finite (G.neighborSet v)] (u : V) (N : ℕ) :
    Finite { p : Σ v : V, G.Walk u v // p.2.length ≤ N } := by
  have : ∀ k : Fin (N + 1), Finite { p : Σ v : V, G.Walk u v // p.2.length = k.1 } :=
    fun k ↦ finite_walk_length_eq G k.1 u
  refine Finite.of_surjective
    (fun x : Σ k : Fin (N + 1), { p : Σ v : V, G.Walk u v // p.2.length = k.1 } ↦
      ⟨x.2.1, x.2.2.le.trans (Nat.le_of_lt_succ x.1.2)⟩) ?_
  rintro ⟨⟨v, p⟩, hp⟩
  exact ⟨⟨⟨p.length, Nat.lt_succ_of_le hp⟩, ⟨⟨v, p⟩, rfl⟩⟩, rfl⟩

@[simp]
private lemma support_ofWeightedMetricGraphWalk {G : SimpleGraph V}
    {ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ} {hpos : ∀ e, 0 < ω e}
    {u v : V} (p : (G.toWeightedMetricGraph ω hpos).Walk u v) :
    (ofWeightedMetricGraphWalk p).support = p.support := by
  induction p with
  | nil _ => rfl
  | consFwd _ _ _ _ ih => simp [ofWeightedMetricGraphWalk, ih]
  | consBwd _ _ _ _ ih => simp [ofWeightedMetricGraphWalk, ih]

/-- Every pair of vertices `u, w` in a connected locally finite weighted graph satisfying a linear
lower bound on simple paths starting at `u` is joined by a shortest combinatorial walk. -/
theorem exists_isShortestWalk_toWeightedMetricGraph [hconn : Fact G.Connected]
    [∀ v : V, Finite (G.neighborSet v)] (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) {c r₁ : ℝ} (hc : 0 < c) (u w : V)
    (hlb : ∀ v : V, ∀ p : G.Walk u v, p.IsPath →
      c * (p.length : ℝ) - r₁ ≤
        PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) p) :
    ∃ p : (G.toWeightedMetricGraph ω hpos).Walk u w,
      (G.toWeightedMetricGraph ω hpos).IsShortestWalk p := by
  classical
  let Gw := G.toWeightedMetricGraph ω hpos
  obtain ⟨p₀⟩ := hconn.out u w
  let q₀ := p₀.toWeightedMetricGraphWalk ω hpos
  let N : ℕ := Nat.ceil ((q₀.length + 1 + r₁) / c)
  have : Finite { p : Σ v : V, G.Walk u v // p.2.length ≤ N } := G.finite_walk_length_le u N
  let S : Set (G.Walk u w) := { r : G.Walk u w | r.length ≤ N }
  have hS_fin : S.Finite :=
    (Set.finite_range (fun x : { p : Σ v : V, G.Walk u v // p.2.length ≤ N } ↦
      if h : x.1.1 = w then x.1.2.copy rfl h else p₀)).subset
      fun r (hr : r.length ≤ N) ↦ ⟨⟨⟨w, r⟩, hr⟩, by simp⟩
  obtain ⟨r₀, hr₀_simp, hr₀_le, _, _⟩ := MetricGraph.exists_simple_walk_le q₀
  let s₀ := ofWeightedMetricGraphWalk r₀
  have hs₀_path : s₀.IsPath := by
    rw [Walk.isPath_def, support_ofWeightedMetricGraphWalk]
    exact hr₀_simp
  have hs₀_len : s₀.length ≤ N := by
    have h1 := hlb w s₀ hs₀_path
    rw [length_ofWeightedMetricGraphWalk] at h1
    have h2 : (s₀.length : ℝ) ≤ (q₀.length + 1 + r₁) / c := by
      rw [le_div_iff₀ hc]; linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hS_ne : S.Nonempty := ⟨s₀, hs₀_len⟩
  let F := hS_fin.toFinset
  have hF_ne : F.Nonempty := by simpa [F] using hS_ne
  obtain ⟨r_min, _, hr_min⟩ := F.exists_min_image
    (fun r : G.Walk u w ↦ (r.toWeightedMetricGraphWalk ω hpos).length) hF_ne
  refine ⟨r_min.toWeightedMetricGraphWalk ω hpos, le_antisymm ?_ (Gw.dist_vertex_le_walk_length _)⟩
  rw [Gw.le_dist_iff_segWalk]
  intro γ
  have htri := G.dist_toWeightedMetricGraph_vertex_vertex ω hpos u w
  have hle_seg : PaperLib.ProbabilityTheory.fppDist G (ProbabilityTheory.fppEdgeWeight G ω) u w ≤
      γ.length := htri ▸ Gw.dist_le_segWalk_length γ
  refine le_trans ?_ hle_seg
  rw [PaperLib.ProbabilityTheory.fppDist_def]
  refine le_csInf ?_ ?_
  · obtain ⟨p_any⟩ := hconn.out u w; exact ⟨_, p_any, rfl⟩
  · rintro _ ⟨p_any, rfl⟩
    obtain ⟨r_simp, hr_simp, hr_le, _, _⟩ :=
      MetricGraph.exists_simple_walk_le (p_any.toWeightedMetricGraphWalk ω hpos)
    let s_any := ofWeightedMetricGraphWalk r_simp
    have hs_any_path : s_any.IsPath := by
      rw [Walk.isPath_def, support_ofWeightedMetricGraphWalk]
      exact hr_simp
    by_cases hcmp : (p_any.toWeightedMetricGraphWalk ω hpos).length ≤ q₀.length + 1
    · have hs_len : s_any.length ≤ N := by
        have h1 := hlb w s_any hs_any_path
        rw [length_ofWeightedMetricGraphWalk] at h1
        have h2 : (s_any.length : ℝ) ≤ (q₀.length + 1 + r₁) / c := by
          rw [le_div_iff₀ hc]; linarith
        exact_mod_cast h2.trans (Nat.le_ceil _)
      have hle_min := hr_min s_any ((hS_fin.mem_toFinset).mpr hs_len)
      rw [length_toWeightedMetricGraphWalk]
      calc PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) r_min
          = (r_min.toWeightedMetricGraphWalk ω hpos).length :=
              (length_toWeightedMetricGraphWalk ω hpos r_min).symm
        _ ≤ (s_any.toWeightedMetricGraphWalk ω hpos).length := hle_min
        _ = PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) s_any :=
              length_toWeightedMetricGraphWalk ω hpos s_any
        _ = r_simp.length := length_ofWeightedMetricGraphWalk r_simp
        _ ≤ (p_any.toWeightedMetricGraphWalk ω hpos).length := hr_le
        _ = PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) p_any :=
              length_toWeightedMetricGraphWalk ω hpos p_any
    · have hmin_q₀ := hr_min s₀ ((hS_fin.mem_toFinset).mpr hs₀_len)
      rw [length_toWeightedMetricGraphWalk]
      calc PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) r_min
          = (r_min.toWeightedMetricGraphWalk ω hpos).length :=
              (length_toWeightedMetricGraphWalk ω hpos r_min).symm
        _ ≤ (s₀.toWeightedMetricGraphWalk ω hpos).length := hmin_q₀
        _ = PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) s₀ :=
              length_toWeightedMetricGraphWalk ω hpos s₀
        _ = r₀.length := length_ofWeightedMetricGraphWalk r₀
        _ ≤ q₀.length := hr₀_le
        _ ≤ (p_any.toWeightedMetricGraphWalk ω hpos).length := by linarith
        _ = PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) p_any :=
              length_toWeightedMetricGraphWalk ω hpos p_any

/-- Under a vertex-anchored linear lower bound on simple paths,
`(G.toWeightedMetricGraph ω hpos).Point` is a geodesic metric space
(`TauCeti.IsGeodesicSpace`). -/
theorem isGeodesicSpace_toWeightedMetricGraph [Fact G.Connected]
    [∀ v : V, Finite (G.neighborSet v)] (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ u : V, ∃ r₁ : ℝ, ∀ v : V, ∀ p : G.Walk u v, p.IsPath →
      c * (p.length : ℝ) - r₁ ≤
        PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) p) :
    TauCeti.IsGeodesicSpace (G.toWeightedMetricGraph ω hpos).Point :=
  (G.toWeightedMetricGraph ω hpos).isGeodesicSpace_of_exists_isShortestWalk fun u w ↦
    let ⟨_, hr₁⟩ := hlb u
    G.exists_isShortestWalk_toWeightedMetricGraph ω hpos hc u w hr₁

/-- Under a vertex-anchored linear lower bound on simple paths,
`(G.toWeightedMetricGraph ω hpos).Point` is a proper metric space. -/
theorem properSpace_toWeightedMetricGraph [hconn : Fact G.Connected]
    [∀ v : V, Finite (G.neighborSet v)] (ω : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)
    (hpos : ∀ e, 0 < ω e) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ u : V, ∃ r₁ : ℝ, ∀ v : V, ∀ p : G.Walk u v, p.IsPath →
      c * (p.length : ℝ) - r₁ ≤
        PaperLib.ProbabilityTheory.fppWalkTime (ProbabilityTheory.fppEdgeWeight G ω) p) :
    @ProperSpace (G.toWeightedMetricGraph ω hpos).Point
      (G.metricSpaceToWeightedMetricGraph ω hpos).toPseudoMetricSpace := by
  classical
  let _ : ∀ v : V, Fintype (G.neighborSet v) := fun v ↦ Fintype.ofFinite _
  let _ : MetricSpace (G.toWeightedMetricGraph ω hpos).Point :=
    G.metricSpaceToWeightedMetricGraph ω hpos
  let Gw := G.toWeightedMetricGraph ω hpos
  refine ⟨fun x r ↦ ?_⟩
  let v₀ : V := hconn.out.nonempty.some
  obtain ⟨r₁, hr₁⟩ := hlb v₀
  let R' : ℝ := Dist.dist (MetricGraph.Point.vertex v₀ : Gw.Point) x + max r 0
  let N : ℕ := Nat.ceil ((R' + r₁) / c)
  have : Finite { p : Σ v : V, G.Walk v₀ v // p.2.length ≤ N } := G.finite_walk_length_le v₀ N
  let rng := Set.finite_range (fun p : { p : Σ v : V, G.Walk v₀ v // p.2.length ≤ N } ↦ p.1.1)
  let VK : Finset V := rng.toFinset
  have hVK : ∀ u : V, Dist.dist (MetricGraph.Point.vertex v₀ : Gw.Point) (.vertex u) ≤ R' →
      u ∈ VK := fun u hu ↦ by
    obtain ⟨p, hp⟩ := G.exists_isShortestWalk_toWeightedMetricGraph ω hpos hc v₀ u hr₁
    obtain ⟨q, hq_simp, _, _, _⟩ := MetricGraph.exists_simple_walk_le p
    let s := ofWeightedMetricGraphWalk q
    have hs_path : s.IsPath := by
      rw [Walk.isPath_def, support_ofWeightedMetricGraphWalk]
      exact hq_simp
    have hs_len : s.length ≤ N := by
      have h1 := hr₁ u s hs_path
      rw [length_ofWeightedMetricGraphWalk] at h1
      have h2 : (s.length : ℝ) ≤ (R' + r₁) / c := by
        rw [le_div_iff₀ hc]
        linarith [(Gw.isShortestWalk_iff p).mp hp]
      exact_mod_cast h2.trans (Nat.le_ceil _)
    exact rng.mem_toFinset.mpr ⟨⟨⟨u, s⟩, hs_len⟩, rfl⟩
  let EK : Finset { p : Sym2 V // p ∈ G.edgeSet } :=
    VK.biUnion fun u ↦ Finset.univ.image
      fun w : G.neighborSet u ↦ ⟨s(u, w.1), G.mem_edgeSet.mpr w.2⟩
  have hEK : ∀ e : { p : Sym2 V // p ∈ G.edgeSet },
      Gw.src e ∈ VK ∨ Gw.tgt e ∈ VK → e ∈ EK := fun e he ↦ by
    have hadj := G.toWeightedMetricGraph_adj ω hpos e
    rw [Finset.mem_biUnion]
    rcases he with hs | ht
    · exact ⟨Gw.src e, hs, Finset.mem_image.mpr
        ⟨⟨Gw.tgt e, hadj⟩, Finset.mem_univ _,
          Subtype.ext (G.toWeightedMetricGraph_endpoints ω hpos e)⟩⟩
    · exact ⟨Gw.tgt e, ht, Finset.mem_image.mpr
        ⟨⟨Gw.src e, hadj.symm⟩, Finset.mem_univ _,
          Subtype.ext (Sym2.eq_swap.trans (G.toWeightedMetricGraph_endpoints ω hpos e))⟩⟩
  let K : Set Gw.Point := (⋃ u ∈ VK, {MetricGraph.Point.vertex u}) ∪
    (⋃ e ∈ EK, Gw.closedEdgeSet e)
  have hK_compact : IsCompact K :=
    (VK.isCompact_biUnion fun _ _ ↦ isCompact_singleton).union
      (EK.isCompact_biUnion fun e _ ↦ Gw.isCompact_closedEdgeSet e)
  refine hK_compact.of_isClosed_subset Metric.isClosed_closedBall fun y hy ↦ ?_
  have hyR : Dist.dist (MetricGraph.Point.vertex v₀ : Gw.Point) y ≤ R' :=
    (dist_triangle _ x y).trans (add_le_add_right
      ((Metric.mem_closedBall'.mp hy).trans (le_max_left r 0))
      (Dist.dist (MetricGraph.Point.vertex v₀ : Gw.Point) x))
  cases y with
  | vertex u =>
    exact Set.mem_union_left _ (Set.mem_biUnion (hVK u hyR) (Set.mem_singleton _))
  | ray r _ => exact Empty.elim r
  | edge e t =>
    have hx : (MetricGraph.Point.vertex v₀ : Gw.Point) ∉ Gw.openEdgeSet e :=
      Set.disjoint_left.mp (Gw.disjoint_vertexSet_openEdgeSet e) (Gw.vertex_mem_vertexSet v₀)
    have htent := Gw.geodesicDist_edgeMap_eq_min (.vertex v₀) e hx
      (Set.Ioo_subset_Icc_self t.2)
    rw [Gw.edgeMap_coe_Ioo e t, MetricGraph.geodesicDist_def, MetricGraph.geodesicDist_def,
      MetricGraph.geodesicDist_def] at htent
    have he_mem : e ∈ EK := by
      rcases min_le_iff.mp (htent ▸ hyR) with hs | ht
      · exact hEK e (Or.inl (hVK (Gw.src e) (by linarith [t.2.1])))
      · exact hEK e (Or.inr (hVK (Gw.tgt e) (by linarith [sub_pos.mpr t.2.2])))
    exact Set.mem_union_right _ (Set.mem_biUnion he_mem
      (Gw.openEdgeSet_subset_closedEdgeSet e (Gw.edge_mem_openEdgeSet e t)))

end SimpleGraph
