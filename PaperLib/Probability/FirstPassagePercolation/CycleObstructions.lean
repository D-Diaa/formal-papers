module

public import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
public import PaperLib.Analysis.MetricGraph.Geodesic
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Probability.FirstPassagePercolation.Basic
public import PaperLib.Probability.FirstPassagePercolation.WeightedGraph
public import PaperLib.Topology.GeodesicQuasiIsometry

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Length Obstructions and CAT(0) Line Projections

Develops contiguous walk subsegments (`SimpleGraph.Walk.subwalk`), deterministic cycle-length
obstructions in Gromov $\delta$-hyperbolic spaces
(`MetricGraph.edgeLen_le_eight_mul_of_isGromovHyperbolicWith`,
`MetricGraph.exists_not_slim_triangle_of_cycle_edgeLen`) and in spaces quasi-isometric to
$\mathrm{CAT}(0)$ metric spaces (`MetricGraph.edgeLen_le_of_quasiIsometry_catZero`), and unique
$1$-Lipschitz nearest-point projections onto bi-infinite geodesic lines in $\mathrm{CAT}(0)$ metric
spaces (`Metric.existsUnique_catZeroProj_isometry_real`,
`Metric.lipschitzWith_one_catZeroProj_isometry_real`).

## Main declarations

* `SimpleGraph.Walk.subwalk`, `SimpleGraph.Walk.length_subwalk`,
  `SimpleGraph.Walk.fppWalkTime_subwalk_add`, `SimpleGraph.Walk.IsPath.subwalk`: contiguous
  subwalk slicing and passage-time additivity.
* `MetricGraph.edgeLen_le_eight_mul_of_isGromovHyperbolicWith`,
  `MetricGraph.exists_not_slim_triangle_of_cycle_edgeLen`,
  `MetricGraph.edgeLen_le_of_quasiIsometry_catZero`: upper bounds on simple-cycle edge lengths
  under Gromov hyperbolicity and quasi-isometries into $\mathrm{CAT}(0)$ spaces.
* `Metric.isGeodesicallyConvex_range_of_isometry`,
  `Metric.existsUnique_catZeroProj_isometry_real`,
  `Metric.lipschitzWith_one_catZeroProj_isometry_real`: geodesic convexity and unique
  $1$-Lipschitz nearest-point projection onto a bi-infinite geodesic line in a $\mathrm{CAT}(0)$
  metric space.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

/-! ### 1. Contiguous Subwalks of Simple Graph Walks -/

namespace SimpleGraph

namespace Walk

variable {V : Type*} {G : SimpleGraph V}

/-- Contiguous subwalk of `p : G.Walk u v` from step `i` to step `j` (`i ≤ j ≤ p.length`). -/
def subwalk {u v : V} (p : G.Walk u v) :
    ∀ (i j : ℕ), i ≤ j → j ≤ p.length → G.Walk (p.getVert i) (p.getVert j)
  | i, j, hij, hj =>
    if h : i = j then
      .copy .nil rfl (congrArg p.getVert h)
    else
      .cons (p.adj_getVert_succ (by omega)) (subwalk p (i + 1) j (by omega) hj)
termination_by i j _ _ => j - i

@[simp]
lemma length_subwalk {u v : V} (p : G.Walk u v) :
    ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length),
      (p.subwalk i j hij hj).length = j - i
  | i, j, hij, hj => by
    rw [subwalk]
    split_ifs with h
    · subst h; simp
    · simp [length_subwalk p (i + 1) j (by omega) hj]; omega
termination_by i j _ _ => j - i

lemma fppWalkTime_subwalk_add (τ : V → V → ℝ) {u v : V} (p : G.Walk u v) :
    ∀ (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ p.length),
      PaperLib.ProbabilityTheory.fppWalkTime τ (p.subwalk a b hab (hbc.trans hc)) +
        PaperLib.ProbabilityTheory.fppWalkTime τ (p.subwalk b c hbc hc) =
        PaperLib.ProbabilityTheory.fppWalkTime τ (p.subwalk a c (hab.trans hbc) hc)
  | a, b, c, hab, hbc, hc => by
    by_cases h : a = b
    · subst h
      conv_lhs => rw [subwalk]; simp
    · have hac : a ≠ c := by omega
      conv_lhs =>
        lhs; rw [subwalk]; simp only [h, ↓reduceDIte, PaperLib.ProbabilityTheory.fppWalkTime_cons]
      conv_rhs =>
        rw [subwalk]; simp only [hac, ↓reduceDIte, PaperLib.ProbabilityTheory.fppWalkTime_cons]
      rw [add_assoc, fppWalkTime_subwalk_add τ p (a + 1) b c (by omega) hbc hc]
termination_by a b _ _ _ _ => b - a

lemma support_subwalk_sublist {u v : V} (p : G.Walk u v) :
    ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length),
      List.Sublist (p.subwalk i j hij hj).support (p.support.drop i)
  | i, j, hij, hj => by
    rw [subwalk]
    split_ifs with h
    · subst h
      rw [support_copy, support_nil, p.getVert_eq_support_getElem hj]
      have hget := List.getElem_cons_drop (p.length_support ▸ Nat.lt_add_one_of_le hj)
      rw [← hget]
      exact List.singleton_sublist.mpr List.mem_cons_self
    · rw [support_cons]
      have hi_lt : i < p.length := by omega
      have hget : p.getVert i :: p.support.drop (i + 1) = p.support.drop i := by
        rw [p.getVert_eq_support_getElem hi_lt.le]
        exact List.getElem_cons_drop (p.length_support ▸ Nat.lt_add_one_of_le hi_lt.le)
      rw [← hget]
      exact List.Sublist.cons_cons _ (support_subwalk_sublist p (i + 1) j (by omega) hj)
termination_by i j _ _ => j - i

lemma IsPath.subwalk {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    (p.subwalk i j hij hj).IsPath :=
  IsPath.mk' ((hp.support_nodup.sublist (List.drop_sublist i _)).sublist
    (p.support_subwalk_sublist i j hij hj))

end Walk

end SimpleGraph

/-! ### 2. Cycle Length Obstructions in Hyperbolic and CAT(0) Metric Graphs -/

namespace MetricGraph

section CycleObstructions

variable {V BEdge Ray : Type*}

private lemma exists_split_walk_of_count_one [DecidableEq BEdge] {G : MetricGraph V BEdge Ray}
    {v₀ : V} (p : G.Walk v₀ v₀) (e₀ : BEdge) (hc : p.edges.count e₀ = 1) :
    ∃ (u₁ u₂ : V) (q₁ : G.Walk v₀ u₁) (q₂ : G.Walk u₂ v₀),
      s(u₁, u₂) = s(G.src e₀, G.tgt e₀) ∧ e₀ ∉ q₁.edges ∧ e₀ ∉ q₂.edges := by
  have aux : ∀ {a b : V} (w : G.Walk a b), w.edges.count e₀ = 1 →
      ∃ (u₁ u₂ : V) (q₁ : G.Walk a u₁) (q₂ : G.Walk u₂ b),
        s(u₁, u₂) = s(G.src e₀, G.tgt e₀) ∧ e₀ ∉ q₁.edges ∧ e₀ ∉ q₂.edges := by
    intro a b w
    induction w with
    | nil z => simp
    | @consFwd u₁ u₂ z e hs ht rest ih =>
      intro hcnt
      simp only [Walk.edges_consFwd, List.count_cons] at hcnt
      by_cases he : e = e₀
      · subst he
        have hrest0 : rest.edges.count e = 0 := by simpa using hcnt
        exact ⟨u₁, u₂, .nil u₁, rest, by rw [hs, ht], by simp, List.count_eq_zero.mp hrest0⟩
      · simp only [beq_iff_eq, he, ↓reduceIte, add_zero] at hcnt
        obtain ⟨x₁, x₂, r₁, r₂, hsx, hr₁, hr₂⟩ := ih hcnt
        exact ⟨x₁, x₂, .consFwd e hs ht r₁, r₂, hsx, by simp [Ne.symm he, hr₁], hr₂⟩
    | @consBwd u₁ u₂ z e ht hs rest ih =>
      intro hcnt
      simp only [Walk.edges_consBwd, List.count_cons] at hcnt
      by_cases he : e = e₀
      · subst he
        have hrest0 : rest.edges.count e = 0 := by simpa using hcnt
        exact ⟨u₁, u₂, .nil u₁, rest, by rw [hs, ht, Sym2.eq_swap], by simp,
          List.count_eq_zero.mp hrest0⟩
      · simp only [beq_iff_eq, he, ↓reduceIte, add_zero] at hcnt
        obtain ⟨x₁, x₂, r₁, r₂, hsx, hr₁, hr₂⟩ := ih hcnt
        exact ⟨x₁, x₂, .consBwd e ht hs r₁, r₂, hsx, by simp [Ne.symm he, hr₁], hr₂⟩
  exact aux p hc

private lemma exists_avoiding_walk_between_endpoints [DecidableEq BEdge]
    {G : MetricGraph V BEdge Ray} {v₀ : V} (p : G.Walk v₀ v₀) (e₀ : BEdge)
    (hc : p.edges.count e₀ = 1) :
    ∃ P : G.Walk (G.src e₀) (G.tgt e₀), e₀ ∉ P.edges := by
  obtain ⟨u₁, u₂, q₁, q₂, hs, hq₁, hq₂⟩ := exists_split_walk_of_count_one p e₀ hc
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(q₂.append q₁).reverse, by simp [hq₁, hq₂]⟩
  · exact ⟨q₂.append q₁, by simp [hq₁, hq₂]⟩

private noncomputable def walkParam {G : MetricGraph V BEdge Ray} :
    ∀ {u v : V}, G.Walk u v → ℝ → G.Point
  | u, _, .nil _ => fun _ ↦ .vertex u
  | _, _, .consFwd e _ _ q => fun t ↦
      if t ≤ G.edgeLen e then G.edgeMap e t else walkParam q (t - G.edgeLen e)
  | _, _, .consBwd e _ _ q => fun t ↦
      if t ≤ G.edgeLen e then G.edgeMap e (G.edgeLen e - t) else walkParam q (t - G.edgeLen e)

private lemma walkParam_of_le_zero {G : MetricGraph V BEdge Ray} :
    ∀ {u v : V} (p : G.Walk u v) (t : ℝ), t ≤ 0 → walkParam p t = .vertex u
  | u, _, .nil _ => fun _ _ ↦ rfl
  | u, _, .consFwd e hs _ _ => fun t ht ↦ by
    have hle : t ≤ G.edgeLen e := ht.trans (G.edgeLen_nonneg e)
    simp [walkParam, hle, G.edgeMap_of_le_zero e ht, hs]
  | u, _, .consBwd e ht _ _ => fun t ht0 ↦ by
    have hle : t ≤ G.edgeLen e := ht0.trans (G.edgeLen_nonneg e)
    have hge : G.edgeMap e (G.edgeLen e - t) = .vertex (G.tgt e) :=
      G.edgeMap_of_ge_edgeLen e (by linarith)
    simp only [walkParam, hle, ↓reduceIte, hge, ht]

private lemma walkParam_of_length_le {G : MetricGraph V BEdge Ray} :
    ∀ {u v : V} (p : G.Walk u v) (t : ℝ), p.length ≤ t → walkParam p t = .vertex v
  | _, v, .nil _ => fun _ _ ↦ rfl
  | _, _, .consFwd e _ ht q => fun t hlen ↦ by
    rw [Walk.length_consFwd] at hlen
    by_cases h : t ≤ G.edgeLen e
    · have hlt : q.length = 0 := by linarith [q.length_nonneg]
      have hteq : t = G.edgeLen e := by linarith [q.length_nonneg]
      subst hteq
      simp only [walkParam, le_rfl, ↓reduceIte, G.edgeMap_edgeLen, ht]
      exact (walkParam_of_le_zero q 0 le_rfl).symm.trans
        (hlt ▸ walkParam_of_length_le q q.length le_rfl)
    · simp only [walkParam, h, ↓reduceIte]
      exact walkParam_of_length_le q (t - G.edgeLen e) (by linarith)
  | _, _, .consBwd e _ hs q => fun t hlen ↦ by
    rw [Walk.length_consBwd] at hlen
    by_cases h : t ≤ G.edgeLen e
    · have hlt : q.length = 0 := by linarith [q.length_nonneg]
      have hteq : t = G.edgeLen e := by linarith [q.length_nonneg]
      subst hteq
      simp only [walkParam, le_rfl, ↓reduceIte, sub_self, G.edgeMap_zero, hs]
      exact (walkParam_of_le_zero q 0 le_rfl).symm.trans
        (hlt ▸ walkParam_of_length_le q q.length le_rfl)
    · simp only [walkParam, h, ↓reduceIte]
      exact walkParam_of_length_le q (t - G.edgeLen e) (by linarith)

private lemma dist_walkParam_le {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] :
    ∀ {u v : V} (p : G.Walk u v) (s t : ℝ),
      dist (walkParam p s) (walkParam p t) ≤ |t - s|
  | u, _, .nil _ => fun s t ↦ by simp [walkParam, abs_nonneg]
  | _, _, .consFwd e _ ht q => fun s t ↦ by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    have hq0 : walkParam q 0 = G.edgeMap e (G.edgeLen e) := by
      rw [walkParam_of_le_zero q 0 le_rfl, G.edgeMap_edgeLen, ht]
    by_cases hs : s ≤ G.edgeLen e <;> by_cases ht' : t ≤ G.edgeLen e
    · simp only [walkParam, hs, ht', ↓reduceIte]
      exact (G.dist_edgeMap_le e s t).trans_eq (abs_of_nonneg (sub_nonneg.mpr hst))
    · simp only [walkParam, hs, ht', ↓reduceIte]
      have h1 : dist (G.edgeMap e s) (G.edgeMap e (G.edgeLen e)) ≤ G.edgeLen e - s := by
        simpa [abs_of_nonneg (sub_nonneg.mpr hs)] using G.dist_edgeMap_le e s (G.edgeLen e)
      have h2 : dist (walkParam q 0) (walkParam q (t - G.edgeLen e)) ≤ t - G.edgeLen e := by
        simpa [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ht'))] using
          dist_walkParam_le q 0 (t - G.edgeLen e)
      rw [← hq0] at h1
      linarith [dist_triangle (G.edgeMap e s) (walkParam q 0)
        (walkParam q (t - G.edgeLen e))]
    · exact absurd (hst.trans ht') hs
    · simp only [walkParam, hs, ht', ↓reduceIte]
      exact (dist_walkParam_le q (s - G.edgeLen e) (t - G.edgeLen e)).trans_eq
        (by rw [show (t - G.edgeLen e) - (s - G.edgeLen e) = t - s by ring,
          abs_of_nonneg (sub_nonneg.mpr hst)])
  | _, _, .consBwd e _ hs q => fun s t ↦ by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    have hq0 : walkParam q 0 = G.edgeMap e 0 := by
      rw [walkParam_of_le_zero q 0 le_rfl, G.edgeMap_zero, hs]
    by_cases hs' : s ≤ G.edgeLen e <;> by_cases ht' : t ≤ G.edgeLen e
    · simp only [walkParam, hs', ht', ↓reduceIte]
      exact (G.dist_edgeMap_le e (G.edgeLen e - s) (G.edgeLen e - t)).trans_eq
        (by rw [show (G.edgeLen e - t) - (G.edgeLen e - s) = -(t - s) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hst)])
    · simp only [walkParam, hs', ht', ↓reduceIte]
      have h1 : dist (G.edgeMap e (G.edgeLen e - s)) (G.edgeMap e 0) ≤ G.edgeLen e - s := by
        have h := G.dist_edgeMap_le e (G.edgeLen e - s) 0
        rw [zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs')] at h
        exact h
      have h2 : dist (walkParam q 0) (walkParam q (t - G.edgeLen e)) ≤ t - G.edgeLen e := by
        simpa [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ht'))] using
          dist_walkParam_le q 0 (t - G.edgeLen e)
      rw [← hq0] at h1
      linarith [dist_triangle (G.edgeMap e (G.edgeLen e - s)) (walkParam q 0)
        (walkParam q (t - G.edgeLen e))]
    · exact absurd (hst.trans ht') hs'
    · simp only [walkParam, hs', ht', ↓reduceIte]
      exact (dist_walkParam_le q (s - G.edgeLen e) (t - G.edgeLen e)).trans_eq
        (by rw [show (t - G.edgeLen e) - (s - G.edgeLen e) = t - s by ring,
          abs_of_nonneg (sub_nonneg.mpr hst)])

private lemma walkParam_notMem_openEdgeSet {G : MetricGraph V BEdge Ray} (e₀ : BEdge) :
    ∀ {u v : V} (p : G.Walk u v), e₀ ∉ p.edges → ∀ t : ℝ, walkParam p t ∉ G.openEdgeSet e₀
  | u, _, .nil _ => fun _ _ ↦
    Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e₀) (G.vertex_mem_vertexSet u)
  | _, _, .consFwd e _ _ q => fun hp t ↦ by
    simp only [Walk.edges_consFwd, List.mem_cons, not_or] at hp
    dsimp only [walkParam]
    split_ifs
    · by_cases ht0 : t ≤ 0
      · rw [G.edgeMap_of_le_zero e ht0]
        exact Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e₀) (G.vertex_mem_vertexSet _)
      · by_cases htl : G.edgeLen e ≤ t
        · rw [G.edgeMap_of_ge_edgeLen e htl]
          exact Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e₀)
            (G.vertex_mem_vertexSet _)
        · rw [G.edgeMap_of_mem_Ioo e ⟨not_le.mp ht0, not_le.mp htl⟩]
          exact Set.disjoint_left.mp (G.disjoint_openEdgeSet (Ne.symm hp.1))
            (G.edge_mem_openEdgeSet e _)
    · exact walkParam_notMem_openEdgeSet e₀ q hp.2 (t - G.edgeLen e)
  | _, _, .consBwd e _ _ q => fun hp t ↦ by
    simp only [Walk.edges_consBwd, List.mem_cons, not_or] at hp
    dsimp only [walkParam]
    split_ifs
    · by_cases ht0 : G.edgeLen e - t ≤ 0
      · rw [G.edgeMap_of_le_zero e ht0]
        exact Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e₀) (G.vertex_mem_vertexSet _)
      · by_cases htl : G.edgeLen e ≤ G.edgeLen e - t
        · rw [G.edgeMap_of_ge_edgeLen e htl]
          exact Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e₀)
            (G.vertex_mem_vertexSet _)
        · rw [G.edgeMap_of_mem_Ioo e ⟨not_le.mp ht0, not_le.mp htl⟩]
          exact Set.disjoint_left.mp (G.disjoint_openEdgeSet (Ne.symm hp.1))
            (G.edge_mem_openEdgeSet e _)
    · exact walkParam_notMem_openEdgeSet e₀ q hp.2 (t - G.edgeLen e)

private lemma exists_equidistant_point_avoiding_edge [DecidableEq BEdge]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {v₀ : V} (p : G.Walk v₀ v₀)
    (e₀ : BEdge) (hc : p.edges.count e₀ = 1) :
    ∃ z : G.Point, z ∉ G.openEdgeSet e₀ ∧
      dist (Point.vertex (G.src e₀) : G.Point) z = dist (Point.vertex (G.tgt e₀) : G.Point) z := by
  obtain ⟨P, hP⟩ := exists_avoiding_walk_between_endpoints p e₀ hc
  let g : ℝ → ℝ := fun t ↦
    dist (Point.vertex (G.src e₀) : G.Point) (walkParam P t) -
    dist (Point.vertex (G.tgt e₀) : G.Point) (walkParam P t)
  have hg_cont : Continuous g := by
    refine Continuous.sub ?_ ?_
    · exact continuous_const.dist (continuous_iff_continuousAt.mpr fun x ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {y} hy ↦
          (dist_walkParam_le P y x).trans_lt (by simpa [Real.dist_eq, abs_sub_comm] using hy)⟩)
    · exact continuous_const.dist (continuous_iff_continuousAt.mpr fun x ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {y} hy ↦
          (dist_walkParam_le P y x).trans_lt (by simpa [Real.dist_eq, abs_sub_comm] using hy)⟩)
  have hg0 : g 0 ≤ 0 := by
    simp [g, walkParam_of_le_zero P 0 le_rfl, dist_nonneg]
  have hgM : 0 ≤ g P.length := by
    simp [g, walkParam_of_length_le P P.length le_rfl, dist_nonneg]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc P.length_nonneg hg_cont.continuousOn ⟨hg0, hgM⟩
  exact ⟨walkParam P t, walkParam_notMem_openEdgeSet e₀ P hP t, sub_eq_zero.mp ht⟩

/-- In any preconnected Gromov $\delta$-hyperbolic metric multigraph, any bounded edge traversed
once by a closed walk has length at most `8 * δ`. -/
theorem edgeLen_le_eight_mul_of_isGromovHyperbolicWith [DecidableEq BEdge]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ G.Point)
    {v₀ : V} (p : G.Walk v₀ v₀) (e₀ : BEdge) (hc : p.edges.count e₀ = 1) :
    G.edgeLen e₀ ≤ 8 * δ := by
  let L := G.edgeLen e₀
  have hL_def : L = G.edgeLen e₀ := rfl
  have hL : 0 < L := G.edgeLen_pos e₀
  let m : G.Point := G.edgeMidpoint e₀
  let x : G.Point := G.edgeMap e₀ (L / 4)
  let y : G.Point := G.edgeMap e₀ (3 * L / 4)
  have hm_eq : m = G.edgeMap e₀ (L / 2) := (G.edgeMap_half_edgeLen e₀).symm
  have huv_nn : 0 ≤ dist (Point.vertex (G.src e₀) : G.Point) (.vertex (G.tgt e₀)) :=
    dist_nonneg
  have hxI : L / 4 ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have hyI : 3 * L / 4 ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have hmI : L / 2 ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have hxy : dist x y = L / 2 := by
    rw [G.dist_edgeMap_eq_min e₀ hxI hyI]
    have h1 : |3 * L / 4 - L / 4| = L / 2 := by rw [abs_of_pos (by linarith)]; ring
    rw [h1]
    exact min_eq_left (by linarith [hL_def, huv_nn])
  have hxm : dist x m = L / 4 := by
    rw [hm_eq, G.dist_edgeMap_eq_min e₀ hxI hmI]
    have h1 : |L / 2 - L / 4| = L / 4 := by rw [abs_of_pos (by linarith)]; ring
    rw [h1]
    exact min_eq_left (by linarith [hL_def, huv_nn])
  have hym : dist y m = L / 4 := by
    rw [hm_eq, G.dist_edgeMap_eq_min e₀ hyI hmI]
    have h1 : |L / 2 - 3 * L / 4| = L / 4 := by rw [abs_of_neg (by linarith)]; ring
    rw [h1]
    exact min_eq_left (by linarith [hL_def, huv_nn])
  obtain ⟨z, hz_notMem, hz_eq⟩ := exists_equidistant_point_avoiding_edge p e₀ hc
  set d₀ : ℝ := dist (Point.vertex (G.src e₀) : G.Point) z
  have hd₀_def : d₀ = dist (Point.vertex (G.src e₀) : G.Point) z := rfl
  have hxz : dist x z = d₀ + L / 4 := by
    have htent := G.geodesicDist_edgeMap_eq_min z e₀ hz_notMem hxI
    rw [geodesicDist_def, geodesicDist_def, geodesicDist_def,
      dist_comm z, dist_comm z (.vertex (G.src e₀)), dist_comm z (.vertex (G.tgt e₀)),
      ← hz_eq] at htent
    rw [htent, ← hL_def, ← hd₀_def, min_eq_left (by linarith)]
  have hyz : dist y z = d₀ + L / 4 := by
    have htent := G.geodesicDist_edgeMap_eq_min z e₀ hz_notMem hyI
    rw [geodesicDist_def, geodesicDist_def, geodesicDist_def,
      dist_comm z, dist_comm z (.vertex (G.src e₀)), dist_comm z (.vertex (G.tgt e₀)),
      ← hz_eq] at htent
    rw [htent, ← hL_def, ← hd₀_def, min_eq_right (by linarith)]
    ring
  have hmz : dist m z = d₀ + L / 2 := by
    have htent := G.geodesicDist_edgeMap_eq_min z e₀ hz_notMem hmI
    rw [geodesicDist_def, geodesicDist_def, geodesicDist_def,
      dist_comm z, dist_comm z (.vertex (G.src e₀)), dist_comm z (.vertex (G.tgt e₀)),
      ← hz_eq] at htent
    rw [hm_eq, htent, ← hL_def, ← hd₀_def, min_eq_left (by linarith)]
  have hfp := hδ.dist_add_dist_le x y m z
  rw [hxy, hmz, hxm, hyz, hxz, hym,
    show L / 4 + (d₀ + L / 4) = d₀ + L / 2 by ring,
    show (d₀ + L / 4) + L / 4 = d₀ + L / 2 by ring, max_self] at hfp
  have hδ0 : 0 ≤ δ := by
    have hself := hδ.dist_add_dist_le m m m m
    simp at hself
    linarith
  linarith [hL_def]

/-- If a preconnected locally finite geodesic metric multigraph `G` has a closed walk traversing
edge `e₀` (`G.src e₀ ≠ G.tgt e₀`) once with `4 * δ ≤ G.edgeLen e₀` (`0 < δ`), then `G.Point` is
not Rips `δ`-hyperbolic. -/
theorem exists_not_slim_triangle_of_cycle_edgeLen [DecidableEq BEdge]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] [TauCeti.IsGeodesicSpace G.Point]
    (hloc : G.IsLocallyFinite) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : V} (p : G.Walk v₀ v₀) (e₀ : BEdge) (hc : p.edges.count e₀ = 1)
    (hne : G.src e₀ ≠ G.tgt e₀) (hlen : 4 * δ ≤ G.edgeLen e₀) :
    ¬ Metric.IsRipsHyperbolic G.Point δ := by
  intro hrips
  let L := G.edgeLen e₀
  have hL_def : L = G.edgeLen e₀ := rfl
  have hL : 0 < L := G.edgeLen_pos e₀
  let u : G.Point := .vertex (G.src e₀)
  let v : G.Point := .vertex (G.tgt e₀)
  let m : G.Point := G.edgeMidpoint e₀
  have hu_eq : u = G.edgeMap e₀ 0 := (G.edgeMap_zero e₀).symm
  have hv_eq : v = G.edgeMap e₀ L := (G.edgeMap_edgeLen e₀).symm
  let dv : ℝ := dist u v
  have hdv_def : dv = dist u v := rfl
  have hdv_pos : 0 < dv := lt_of_le_of_ne dist_nonneg fun h ↦ by
    have heq := G.eq_of_dist_eq_zero_of_isLocallyFinite hloc h.symm
    exact hne (Point.vertex.inj heq)
  have hdv_le : dv ≤ L := G.dist_src_tgt_le_edgeLen e₀
  have hex_z : ∃ z : G.Point, z ∉ G.openEdgeSet e₀ ∧ dist u z = dist v z := by
    by_cases hlt : dv < L
    · obtain ⟨γuv, hγuv⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u v
      have hdisj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γuv τ ∉ G.openEdgeSet e₀ := by
        rintro τ hτ ⟨r, hr⟩
        have hsum : dist u (γuv τ) + dist (γuv τ) v = dv := by
          conv_lhs => rw [← hγuv.1, ← hγuv.2]
          rw [hγuv.dist_eq 0 (Set.left_mem_Icc.mpr zero_le_one) τ hτ,
            hγuv.dist_eq τ hτ 1 (Set.right_mem_Icc.mpr zero_le_one),
            zero_sub, abs_neg, abs_of_nonneg hτ.1, abs_sub_comm τ 1,
            abs_of_nonneg (sub_nonneg.mpr hτ.2), ← hdv_def]
          ring
        have hdu_q : dist u (γuv τ) = r.1 := by
          rw [← hr, hu_eq, ← G.edgeMap_coe_Ioo e₀ r,
            G.dist_edgeMap_eq_min e₀ ⟨le_rfl, hL.le⟩ (Set.Ioo_subset_Icc_self r.2)]
          rw [sub_zero, abs_of_pos r.2.1]
          by_cases hmin : r.1 ≤ L - r.1 + dv
          · exact min_eq_left hmin
          · have hgt : dist u (γuv τ) > dv := by
              rw [← hr, hu_eq, ← G.edgeMap_coe_Ioo e₀ r,
                G.dist_edgeMap_eq_min e₀ ⟨le_rfl, hL.le⟩ (Set.Ioo_subset_Icc_self r.2),
                sub_zero, abs_of_pos r.2.1, min_eq_right (le_of_not_ge hmin)]
              linarith [r.2.2]
            linarith [dist_nonneg (x := γuv τ) (y := v)]
        have hdv_q : dist (γuv τ) v = L - r.1 := by
          rw [← hr, hv_eq, ← G.edgeMap_coe_Ioo e₀ r,
            G.dist_edgeMap_eq_min e₀ (Set.Ioo_subset_Icc_self r.2) ⟨hL.le, le_rfl⟩]
          rw [abs_of_pos (sub_pos.mpr r.2.2)]
          by_cases hmin : L - r.1 ≤ L - (L - r.1) + dv
          · exact min_eq_left hmin
          · have hgt : dist (γuv τ) v > dv := by
              rw [← hr, hv_eq, ← G.edgeMap_coe_Ioo e₀ r,
                G.dist_edgeMap_eq_min e₀ (Set.Ioo_subset_Icc_self r.2) ⟨hL.le, le_rfl⟩,
                abs_of_pos (sub_pos.mpr r.2.2), min_eq_right (le_of_not_ge hmin)]
              linarith [r.2.1]
            linarith [dist_nonneg (x := u) (y := γuv τ)]
        linarith
      refine ⟨γuv (1 / 2), hdisj (1 / 2) ⟨by norm_num, by norm_num⟩, ?_⟩
      conv_lhs => rw [← hγuv.1]
      conv_rhs => rw [← hγuv.2, dist_comm (γuv 1)]
      rw [hγuv.dist_eq 0 (Set.left_mem_Icc.mpr zero_le_one) (1 / 2) ⟨by norm_num, by norm_num⟩,
        hγuv.dist_eq (1 / 2) ⟨by norm_num, by norm_num⟩ 1 (Set.right_mem_Icc.mpr zero_le_one)]
      norm_num
    · exact exists_equidistant_point_avoiding_edge p e₀ hc
  obtain ⟨z, hz_notMem, hz_eq⟩ := hex_z
  set d₀ : ℝ := dist u z
  have hd₀_def : d₀ = dist u z := rfl
  let ℓ : ℝ := min (3 * δ) ((L + dv / 2) / 2)
  have hℓ_gt : 2 * δ < ℓ := lt_min (by linarith [hδ]) (by linarith [hL_def, hlen, hdv_pos])
  have hℓ_lt : ℓ < L := (min_le_left _ _).trans_lt (by linarith [hL_def])
  have h2ℓ_lt : 2 * ℓ < L + dv := by
    have h1 : ℓ ≤ (L + dv / 2) / 2 := min_le_right _ _
    linarith
  let s : ℝ := L / 2 - ℓ / 2
  let t : ℝ := L / 2 + ℓ / 2
  have hs_def : s = L / 2 - ℓ / 2 := rfl
  have ht_def : t = L / 2 + ℓ / 2 := rfl
  have hs_pos : 0 < s := by linarith
  have ht_lt : t < L := by linarith
  have hsI : s ∈ Set.Icc 0 L := ⟨hs_pos.le, by linarith⟩
  have htI : t ∈ Set.Icc 0 L := ⟨by linarith, ht_lt.le⟩
  let x : G.Point := G.edgeMap e₀ s
  let y : G.Point := G.edgeMap e₀ t
  have huv_nn : 0 ≤ dist (Point.vertex (G.src e₀) : G.Point) (.vertex (G.tgt e₀)) :=
    dist_nonneg
  have hxy_dist : dist x y = ℓ := by
    rw [G.dist_edgeMap_eq_min e₀ hsI htI]
    have h1 : |t - s| = ℓ := by
      rw [abs_of_pos (by linarith [hs_def, ht_def])]; linarith [hs_def, ht_def]
    rw [h1]
    exact min_eq_left (by linarith [hs_def, ht_def, hL_def, huv_nn])
  let γxy : ℝ → G.Point := fun τ ↦ G.edgeMap e₀ (s + τ * ℓ)
  have hγxy : TauCeti.IsGeodesicSegment γxy x y := by
    have hy1 : γxy 1 = y := by
      dsimp only [γxy, y]
      rw [one_mul, show s + ℓ = t by linarith [hs_def, ht_def]]
    refine TauCeti.isGeodesicSegment_of_dist_le (by simp [γxy, x]) hy1 fun τ₁ hτ₁ τ₂ hτ₂ hτ ↦ ?_
    have hℓ_nn : 0 ≤ ℓ := by linarith
    have h1I : s + τ₁ * ℓ ∈ Set.Icc 0 L :=
      ⟨by nlinarith [hτ₁.1, hs_def], by nlinarith [hτ₁.2, hs_def]⟩
    have h2I : s + τ₂ * ℓ ∈ Set.Icc 0 L :=
      ⟨by nlinarith [hτ₂.1, hs_def], by nlinarith [hτ₂.2, hs_def]⟩
    refine (G.dist_edgeMap_le e₀ _ _).trans ?_
    rw [show (s + τ₂ * ℓ) - (s + τ₁ * ℓ) = (τ₂ - τ₁) * ℓ by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ), abs_of_pos (by linarith), hxy_dist]
  obtain ⟨γyz, hγyz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y z
  obtain ⟨γxz, hγxz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x z
  obtain ⟨_, hslim, _, _⟩ := hrips.2 x y z γxy γyz γxz hγxy hγyz hγxz
  obtain ⟨q, hq_mem, hmq⟩ := hslim (1 / 2) ⟨by norm_num, by norm_num⟩
  have hm_eq : γxy (1 / 2) = m := by
    dsimp only [γxy, s, m]
    rw [show L / 2 - ℓ / 2 + 1 / 2 * ℓ = L / 2 by ring, G.edgeMap_half_edgeLen]
  rw [hm_eq] at hmq
  have hno_close : ∀ {a₀ : G.Point} (ha₀ : a₀ = x ∨ a₀ = y) (γ : ℝ → G.Point),
      TauCeti.IsGeodesicSegment γ a₀ z → ∀ w ∈ γ '' Set.Icc 0 1, ¬ dist m w ≤ δ := by
    rintro a₀ ha₀ γ hγ w ⟨τ, hτ, rfl⟩ hmw
    have h_not_out : γ τ ∈ G.openEdgeSet e₀ := by
      by_contra hout
      have hmin := G.min_le_dist_edge_of_notMem_openEdgeSet e₀
        ⟨L / 2, by linarith, by linarith⟩ hout
      change min (L / 2) (L - L / 2) ≤ dist m (γ τ) at hmin
      rw [min_eq_left (by linarith)] at hmin
      linarith [hL_def]
    rcases h_not_out with ⟨r, hr⟩
    have hr_mid : |r.1 - L / 2| ≤ δ := by
      have hdm : dist m (.edge e₀ r) ≤ δ := hr.symm ▸ hmw
      dsimp only [m] at hdm
      rw [← G.edgeMap_half_edgeLen e₀, ← G.edgeMap_coe_Ioo e₀ r,
        G.dist_edgeMap_eq_min e₀ ⟨by linarith, by linarith⟩ (Set.Ioo_subset_Icc_self r.2)] at hdm
      rcases min_le_iff.mp hdm with h1 | h1
      · exact h1
      · have habs_lt : |r.1 - L / 2| < L / 2 :=
          abs_lt.mpr ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
        linarith
    have hr_st : s < r.1 ∧ r.1 < t := by
      rcases abs_le.mp hr_mid with ⟨h1, h2⟩
      exact ⟨by linarith [hs_def], by linarith [ht_def]⟩
    have hqz : dist (γ τ) z = d₀ + min r.1 (L - r.1) := by
      have htent := G.geodesicDist_edgeMap_eq_min z e₀ hz_notMem (Set.Ioo_subset_Icc_self r.2)
      rw [G.edgeMap_coe_Ioo e₀ r, hr, geodesicDist_def, geodesicDist_def, geodesicDist_def,
        dist_comm z, dist_comm z u, dist_comm z v, ← hz_eq] at htent
      rcases le_total r.1 (L - r.1) with hr_le | hr_le
      · have hm1 : min (dist u z + r.1) (d₀ + (G.edgeLen e₀ - r.1)) = dist u z + r.1 :=
          min_eq_left (by linarith [hL_def, hd₀_def])
        have hm2 : min r.1 (L - r.1) = r.1 := min_eq_left hr_le
        rw [htent, hm1, hm2]
      · have hm1 : min (dist u z + r.1) (d₀ + (G.edgeLen e₀ - r.1)) =
            d₀ + (G.edgeLen e₀ - r.1) :=
          min_eq_right (by linarith [hL_def, hd₀_def])
        have hm2 : min r.1 (L - r.1) = L - r.1 := min_eq_right hr_le
        rw [htent, hm1, hm2]
    have hsum : dist a₀ (γ τ) + dist (γ τ) z = dist a₀ z := by
      conv_lhs => rw [← hγ.1, ← hγ.2]
      rw [hγ.dist_eq 0 (Set.left_mem_Icc.mpr zero_le_one) τ hτ,
        hγ.dist_eq τ hτ 1 (Set.right_mem_Icc.mpr zero_le_one),
        zero_sub, abs_neg, abs_of_nonneg hτ.1, abs_sub_comm τ 1,
        abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      ring
    rcases ha₀ with rfl | rfl
    · have hxq : dist x (γ τ) = r.1 - s := by
        rw [← hr, ← G.edgeMap_coe_Ioo e₀ r,
          G.dist_edgeMap_eq_min e₀ hsI (Set.Ioo_subset_Icc_self r.2),
          abs_of_pos (sub_pos.mpr hr_st.1)]
        refine min_eq_left ?_
        linarith [hr_st.2, h2ℓ_lt, hs_def, ht_def, hL_def, hdv_def]
      have hxz_le : dist x z ≤ s + d₀ := by
        have hxu : dist x u ≤ s := by
          simpa [x, u, G.edgeMap_zero, abs_of_pos hs_pos] using G.dist_edgeMap_le e₀ s 0
        linarith [dist_triangle x u z]
      have hineq : r.1 + min r.1 (L - r.1) ≤ 2 * s := by linarith
      rcases min_choice r.1 (L - r.1) with hm2 | hm2 <;> linarith [hr_st.1, hℓ_gt, hδ, hs_def]
    · have hyq : dist y (γ τ) = t - r.1 := by
        rw [← hr, ← G.edgeMap_coe_Ioo e₀ r,
          G.dist_edgeMap_eq_min e₀ htI (Set.Ioo_subset_Icc_self r.2),
          abs_sub_comm, abs_of_pos (sub_pos.mpr hr_st.2)]
        refine min_eq_left ?_
        linarith [hr_st.1, h2ℓ_lt, hs_def, ht_def, hL_def, hdv_def]
      have hyv : dist y v ≤ L - t := by
        have h1 := G.dist_edgeMap_le e₀ t L
        dsimp only [y]
        rw [hv_eq]
        rw [abs_of_pos (sub_pos.mpr ht_lt)] at h1
        exact h1
      have hyz_le : dist y z ≤ (L - t) + d₀ := by
        linarith [dist_triangle y v z, hz_eq]
      have hineq : (L - r.1) + min r.1 (L - r.1) ≤ 2 * (L - t) := by linarith
      rcases min_choice r.1 (L - r.1) with hm2 | hm2 <;> linarith [hr_st.2, hℓ_gt, hδ, ht_def]
  rcases hq_mem with hq1 | hq2
  · exact hno_close (Or.inl rfl) γxz hγxz q hq1 hmq
  · exact hno_close (Or.inr rfl) γyz hγyz q hq2 hmq

private noncomputable def modEdgeCoord (G : MetricGraph V BEdge Ray) (e₀ : BEdge) :
    G.Point → ℝ
  | .edge e t => by
    classical
    exact if e = e₀ then t.1 else 0
  | _ => 0

private lemma modEdgeCoord_nonneg (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (x : G.Point) :
    0 ≤ modEdgeCoord G e₀ x := by
  classical
  cases x with
  | vertex _ | ray _ _ => simp [modEdgeCoord]
  | edge e t =>
    dsimp only [modEdgeCoord]
    split_ifs
    · exact t.2.1.le
    · exact le_rfl

private lemma modEdgeCoord_lt (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (x : G.Point) :
    modEdgeCoord G e₀ x < G.edgeLen e₀ := by
  classical
  cases x with
  | vertex _ | ray _ _ => simpa [modEdgeCoord] using G.edgeLen_pos e₀
  | edge e t =>
    dsimp only [modEdgeCoord]
    split_ifs with he
    · subst he; exact t.2.2
    · exact G.edgeLen_pos e₀

private lemma modEdgeCoord_of_notMem (G : MetricGraph V BEdge Ray) (e₀ : BEdge) {x : G.Point}
    (hx : x ∉ G.openEdgeSet e₀) : modEdgeCoord G e₀ x = 0 := by
  classical
  cases x with
  | vertex _ | ray _ _ => rfl
  | edge e t =>
    have hne : e ≠ e₀ := fun he ↦ hx (he ▸ G.edge_mem_openEdgeSet e t)
    simp [modEdgeCoord, hne]

private lemma modEdgeCoord_edge (G : MetricGraph V BEdge Ray) (e₀ : BEdge)
    (t : Set.Ioo (0 : ℝ) (G.edgeLen e₀)) :
    modEdgeCoord G e₀ (.edge e₀ t) = t.1 := by
  classical simp [modEdgeCoord]

private lemma min_abs_modEdgeCoord_le_dist (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (e₀ : BEdge) (x y : G.Point) :
    min |modEdgeCoord G e₀ y - modEdgeCoord G e₀ x|
      (G.edgeLen e₀ - |modEdgeCoord G e₀ y - modEdgeCoord G e₀ x|) ≤ dist x y := by
  by_cases hx : x ∈ G.openEdgeSet e₀ <;> by_cases hy : y ∈ G.openEdgeSet e₀
  · rcases hx with ⟨s, rfl⟩; rcases hy with ⟨t, rfl⟩
    rw [modEdgeCoord_edge, modEdgeCoord_edge, ← G.edgeMap_coe_Ioo e₀ s, ← G.edgeMap_coe_Ioo e₀ t]
    exact G.min_abs_sub_le_dist_edgeMap e₀ (Set.Ioo_subset_Icc_self s.2)
      (Set.Ioo_subset_Icc_self t.2)
  · rcases hx with ⟨s, rfl⟩
    rw [modEdgeCoord_edge, modEdgeCoord_of_notMem G e₀ hy, zero_sub, abs_neg, abs_of_pos s.2.1]
    exact G.min_le_dist_edge_of_notMem_openEdgeSet e₀ s hy
  · rcases hy with ⟨t, rfl⟩
    rw [modEdgeCoord_of_notMem G e₀ hx, modEdgeCoord_edge, sub_zero, abs_of_pos t.2.1, dist_comm]
    exact G.min_le_dist_edge_of_notMem_openEdgeSet e₀ t hx
  · rw [modEdgeCoord_of_notMem G e₀ hx, modEdgeCoord_of_notMem G e₀ hy, sub_zero, abs_zero]
    exact (min_le_left _ _).trans dist_nonneg

private noncomputable def wrapStep (L a b : ℝ) : ℝ :=
  if b - a > L / 2 then b - a - L
  else if b - a ≤ - (L / 2) then b - a + L
  else b - a

private lemma wrapStep_sub_mem (L a b : ℝ) :
    wrapStep L a b - (b - a) = -L ∨ wrapStep L a b - (b - a) = 0 ∨
      wrapStep L a b - (b - a) = L := by
  dsimp only [wrapStep]
  split_ifs
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inr (by ring))
  · exact Or.inr (Or.inl (by ring))

private lemma abs_wrapStep_lt (L a b : ℝ) (ha0 : 0 ≤ a) (haL : a < L)
    (hb0 : 0 ≤ b) (hbL : b < L)
    (hmin : min |b - a| (L - |b - a|) < L / 4) :
    |wrapStep L a b| < L / 4 := by
  dsimp only [wrapStep]
  rcases min_lt_iff.mp hmin with h | h
  · rcases abs_lt.mp h with ⟨h1, h2⟩
    have hnot1 : ¬ (b - a > L / 2) := by linarith
    have hnot2 : ¬ (b - a ≤ - (L / 2)) := by linarith
    simp only [hnot1, hnot2, ↓reduceIte]
    exact h
  · rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
      have hgt : b - a > L / 2 := by linarith
      simp only [hgt, ↓reduceIte]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hba)] at h
      have hle : b - a ≤ - (L / 2) := by linarith
      have hnot1 : ¬ (b - a > L / 2) := by linarith
      simp only [hnot1, hle, ↓reduceIte]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma wrapStep_square_zero (L a b c d : ℝ)
    (hab : |wrapStep L a b| < L / 4) (hbc : |wrapStep L b c| < L / 4)
    (hcd : |wrapStep L c d| < L / 4) (hda : |wrapStep L d a| < L / 4) :
    wrapStep L a b + wrapStep L b c + wrapStep L c d + wrapStep L d a = 0 := by
  have h1 := wrapStep_sub_mem L a b
  have h2 := wrapStep_sub_mem L b c
  have h3 := wrapStep_sub_mem L c d
  have h4 := wrapStep_sub_mem L d a
  have habs : |wrapStep L a b + wrapStep L b c + wrapStep L c d + wrapStep L d a| < L := by
    have htri1 := abs_add_le (wrapStep L a b + wrapStep L b c + wrapStep L c d) (wrapStep L d a)
    have htri2 := abs_add_le (wrapStep L a b + wrapStep L b c) (wrapStep L c d)
    have htri3 := abs_add_le (wrapStep L a b) (wrapStep L b c)
    linarith
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
    · have hid : wrapStep L a b + wrapStep L b c + wrapStep L c d + wrapStep L d a =
          (wrapStep L a b - (b - a)) + (wrapStep L b c - (c - b)) +
          (wrapStep L c d - (d - c)) + (wrapStep L d a - (a - d)) := by ring
      rw [hid, h1, h2, h3, h4] at habs ⊢
      rcases abs_lt.mp habs with ⟨hl, hr⟩
      linarith

private lemma wrapStep_add_symm_eq_zero (L a b : ℝ)
    (hab : |wrapStep L a b| < L / 4) (hba : |wrapStep L b a| < L / 4) :
    wrapStep L a b + wrapStep L b a = 0 := by
  have h1 := wrapStep_sub_mem L a b
  have h2 := wrapStep_sub_mem L b a
  have habs : |wrapStep L a b + wrapStep L b a| < L := by
    calc |wrapStep L a b + wrapStep L b a|
        ≤ |wrapStep L a b| + |wrapStep L b a| := abs_add_le _ _
      _ < L / 4 + L / 4 := by linarith
      _ < L := by linarith [abs_nonneg (wrapStep L a b)]
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    · have hid : wrapStep L a b + wrapStep L b a =
          (wrapStep L a b - (b - a)) + (wrapStep L b a - (a - b)) := by ring
      rw [hid, h1, h2] at habs ⊢
      rcases abs_lt.mp habs with ⟨hl, hr⟩
      linarith

private lemma wrapStep_self (L a : ℝ) (hL : 0 < L) : wrapStep L a a = 0 := by
  dsimp only [wrapStep]
  split_ifs <;> linarith

/-- In any preconnected metric multigraph `G` admitting a `(q, Q)`-quasi-isometry into a
$\mathrm{CAT}(0)$ metric space `Y`, any bounded edge traversed once by a closed walk has length at
most `4 * (q * (q + 4 * Q + 1) + 1)`. -/
theorem edgeLen_le_of_quasiIsometry_catZero [DecidableEq BEdge]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {Y : Type*} [MetricSpace Y]
    [TauCeti.IsCATZeroSpace Y] {q Q : ℝ} {f : G.Point → Y}
    (hf : Metric.IsQuasiIsometry q Q f) {v₀ : V} (p : G.Walk v₀ v₀) (e₀ : BEdge)
    (hc : p.edges.count e₀ = 1) :
    G.edgeLen e₀ ≤ 4 * (q * (q + 4 * Q + 1) + 1) := by
  classical
  let R : ℝ := q * (q + 4 * Q + 1) + 1
  change G.edgeLen e₀ ≤ 4 * R
  have hq1 : 1 ≤ q := hf.1.1
  have hQ0 : 0 ≤ Q := hf.1.2.1
  have hR_ge : 3 ≤ R := by
    have : 2 ≤ q + 4 * Q + 1 := by linarith
    nlinarith [hq1]
  have hR_pos : 0 < R := by linarith
  by_contra! hgt
  let L : ℝ := G.edgeLen e₀
  change 4 * R < L at hgt
  have hL_pos : 0 < L := G.edgeLen_pos e₀
  obtain ⟨P, hP⟩ := exists_avoiding_walk_between_endpoints p e₀ hc
  let γ : ℝ → G.Point := fun t ↦
    if t ≤ L then G.edgeMap e₀ t else walkParam P.reverse (t - L)
  let M : ℝ := L + P.length
  have hLM : L ≤ M := le_add_of_nonneg_right P.length_nonneg
  have hM_pos : 0 < M := lt_of_lt_of_le hL_pos hLM
  have hγ0 : γ 0 = .vertex (G.src e₀) := by
    simp [γ, hL_pos.le, G.edgeMap_zero]
  have hγL : γ L = .vertex (G.tgt e₀) := by
    simp only [γ, le_rfl, ↓reduceIte]
    exact G.edgeMap_edgeLen e₀
  have hγM : γ M = γ 0 := by
    rw [hγ0]
    by_cases hP0 : (P.length : ℝ) = 0
    · have hML : M = L := by simp [M, hP0]
      have hv_eq : (Point.vertex (G.tgt e₀) : G.Point) = .vertex (G.src e₀) := by
        calc (Point.vertex (G.tgt e₀) : G.Point)
            = walkParam P.reverse 0 := (walkParam_of_le_zero P.reverse 0 le_rfl).symm
          _ = walkParam P.reverse (P.reverse.length : ℝ) := by simp [hP0]
          _ = .vertex (G.src e₀) := walkParam_of_length_le P.reverse P.reverse.length le_rfl
      rw [hML, hγL, hv_eq]
    · have hlt : L < M := lt_of_le_of_ne hLM (fun h ↦ hP0 (by linarith))
      have hnot : ¬ M ≤ L := not_le.mpr hlt
      simp only [γ, hnot, ↓reduceIte]
      have hrev : (P.reverse.length : ℝ) ≤ M - L := by
        simp [M]
      exact walkParam_of_length_le P.reverse (M - L) hrev
  have hγ_lip : ∀ s t : ℝ, dist (γ s) (γ t) ≤ |t - s| := by
    intro s t
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    have hrev0 : walkParam P.reverse 0 = G.edgeMap e₀ L := by
      rw [walkParam_of_le_zero P.reverse 0 le_rfl, G.edgeMap_edgeLen]
    by_cases hs : s ≤ L <;> by_cases ht : t ≤ L
    · simp only [γ, hs, ht, ↓reduceIte]
      exact (G.dist_edgeMap_le e₀ s t).trans_eq (abs_of_nonneg (sub_nonneg.mpr hst))
    · simp only [γ, hs, ht, ↓reduceIte]
      have h1 : dist (G.edgeMap e₀ s) (G.edgeMap e₀ L) ≤ L - s := by
        simpa [abs_of_nonneg (sub_nonneg.mpr hs)] using G.dist_edgeMap_le e₀ s L
      have h2 : dist (G.edgeMap e₀ L) (walkParam P.reverse (t - L)) ≤ t - L := by
        rw [← hrev0]
        simpa [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ht))] using
          dist_walkParam_le P.reverse 0 (t - L)
      linarith [dist_triangle (G.edgeMap e₀ s) (G.edgeMap e₀ L) (walkParam P.reverse (t - L))]
    · exact absurd (hst.trans ht) hs
    · simp only [γ, hs, ht, ↓reduceIte]
      exact (dist_walkParam_le P.reverse (s - L) (t - L)).trans_eq
        (by rw [show (t - L) - (s - L) = t - s by ring, abs_of_nonneg (sub_nonneg.mpr hst)])
  have hmod_γ_of_le : ∀ {t : ℝ}, 0 ≤ t → t < L → modEdgeCoord G e₀ (γ t) = t := by
    intro t ht0 htL
    simp only [γ, htL.le, ↓reduceIte]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [G.edgeMap_zero, modEdgeCoord]
    · rw [G.edgeMap_of_mem_Ioo e₀ ⟨ht_pos, htL⟩, modEdgeCoord_edge]
  have hmod_γ_of_ge : ∀ {t : ℝ}, L ≤ t → modEdgeCoord G e₀ (γ t) = 0 := by
    intro t htL
    rcases eq_or_lt_of_le htL with rfl | ht_gt
    · rw [hγL]
      exact modEdgeCoord_of_notMem G e₀
        (Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e₀) (G.vertex_mem_vertexSet _))
    · have hnot : ¬ t ≤ L := not_le.mpr ht_gt
      simp only [γ, hnot, ↓reduceIte]
      have hPrev : e₀ ∉ P.reverse.edges := by simpa using hP
      exact modEdgeCoord_of_notMem G e₀ (walkParam_notMem_openEdgeSet e₀ P.reverse hPrev (t - L))
  let N : ℕ := max 1 ⌈M⌉₊
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 ⌈M⌉₊)
  have hM_le_N : M ≤ N := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 1 ⌈M⌉₊)
  let δt : ℝ := M / N
  have hδt_pos : 0 < δt := div_pos hM_pos hN_pos
  have hδt_le_one : δt ≤ 1 := (div_le_one hN_pos).mpr hM_le_N
  let x : ℕ → G.Point := fun i ↦ γ (i * δt)
  have hx0 : x 0 = γ 0 := by simp [x]
  have hxN : x N = γ 0 := by
    have hmul : (N : ℝ) * δt = M := by
      dsimp only [δt]; field_simp [hN_pos.ne']
    simp [x, hmul, hγM]
  let y₀ : Y := f (x 0)
  let B : ℝ := ∑ i ∈ Finset.range (N + 1), dist y₀ (f (x i))
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hdist_le_B : ∀ i ≤ N, dist y₀ (f (x i)) ≤ B := fun i hi ↦
    Finset.single_le_sum (fun j _ ↦ dist_nonneg (x := y₀) (y := f (x j)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let K : ℕ := max 1 ⌈B⌉₊
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 ⌈B⌉₊)
  have hB_le_K : B ≤ K := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 ⌈B⌉₊)
  let y : ℕ → ℕ → Y := fun i j ↦ TauCeti.catZeroGeodesic y₀ (f (x i)) ((j : ℝ) / K)
  have hy_vert : ∀ i ≤ N, ∀ j < K, dist (y i j) (y i (j + 1)) ≤ 1 := fun i hi j hj ↦ by
    have hj0 : (j : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast hj.le)⟩
    have hj1 : ((j + 1 : ℕ) : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast hj)⟩
    rw [(TauCeti.isGeodesicSegment_catZeroGeodesic y₀ (f (x i))).dist_eq _ hj0 _ hj1]
    have hdiff : ((j + 1 : ℕ) : ℝ) / K - (j : ℝ) / K = 1 / K := by
      push_cast; ring
    rw [abs_sub_comm, hdiff, abs_of_pos (one_div_pos.mpr hK_pos)]
    calc (1 / (K : ℝ)) * dist y₀ (f (x i))
        ≤ (1 / (K : ℝ)) * B := mul_le_mul_of_nonneg_left (hdist_le_B i hi) (by positivity)
      _ ≤ (1 / (K : ℝ)) * K := mul_le_mul_of_nonneg_left hB_le_K (by positivity)
      _ = 1 := one_div_mul_cancel hK_pos.ne'
  have hy_horiz : ∀ i j : ℕ, j ≤ K → dist (y i j) (y (i + 1) j) ≤ q + Q := fun i j hj ↦ by
    have hjI : (j : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast hj)⟩
    have hconv := (TauCeti.isGeodesicSegment_catZeroGeodesic y₀ (f (x i))).dist_le_add
      (TauCeti.isGeodesicSegment_catZeroGeodesic y₀ (f (x (i + 1)))) hjI
    rw [dist_self, mul_zero, zero_add] at hconv
    have hfx : dist (f (x i)) (f (x (i + 1))) ≤ q + Q := by
      have hqi := (hf.1.2.2 (x i) (x (i + 1))).2
      have hx_step : dist (x i) (x (i + 1)) ≤ 1 := by
        refine (hγ_lip _ _).trans ?_
        rw [show ((i + 1 : ℕ) : ℝ) * δt - (i : ℝ) * δt = δt by push_cast; ring,
          abs_of_pos hδt_pos]
        exact hδt_le_one
      nlinarith
    calc dist (y i j) (y (i + 1) j)
        ≤ ((j : ℝ) / K) * dist (f (x i)) (f (x (i + 1))) := hconv
      _ ≤ 1 * (q + Q) := mul_le_mul hjI.2 hfx dist_nonneg zero_le_one
      _ = q + Q := one_mul _
  let z : ℕ → ℕ → G.Point := fun i j ↦
    if j = 0 then x 0
    else if j = K then x i
    else (hf.2 (y (i % N) j)).choose
  have hz_pull : ∀ i ≤ N, ∀ j ≤ K, dist (f (z i j)) (y i j) ≤ Q := fun i hi j hj ↦ by
    dsimp only [z]
    split_ifs with hj0 hjK
    · simp [y, hj0, y₀, dist_self, hQ0]
    · simp [y, hjK, div_self hK_pos.ne', dist_self, hQ0]
    · rcases eq_or_lt_of_le hi with rfl | hi_lt
      · have hyN : y N j = y 0 j := by simp [y, hxN, hx0]
        rw [Nat.mod_self, hyN]
        exact (hf.2 (y 0 j)).choose_spec
      · rw [Nat.mod_eq_of_lt hi_lt]
        exact (hf.2 (y i j)).choose_spec
  have hz_edge_lt : ∀ a b : G.Point, ∀ c d : Y,
      dist (f a) c ≤ Q → dist c d ≤ q + Q → dist d (f b) ≤ Q → dist a b < L / 4 := by
    intro a b c d hac hcd hdb
    have hfab : dist (f a) (f b) ≤ q + 3 * Q := by
      have ht1 := dist_triangle (f a) c (f b)
      have ht2 := dist_triangle c d (f b)
      linarith
    have hqi := (hf.1.2.2 a b).1
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hab_le : dist a b ≤ q * (q + 4 * Q) := by
      have hmul : q * (q⁻¹ * dist a b - Q) ≤ q * (q + 3 * Q) :=
        mul_le_mul_of_nonneg_left (hqi.trans hfab) hq_pos.le
      have hcancel : q * (q⁻¹ * dist a b - Q) = dist a b - q * Q := by
        rw [mul_sub, mul_inv_cancel_left₀ hq_pos.ne']
      linarith
    have hlt_R : q * (q + 4 * Q) < R := by
      dsimp only [R]; nlinarith
    linarith
  let φ : ℕ → ℕ → ℝ := fun i j ↦ modEdgeCoord G e₀ (z i j)
  have hwrap_lt : ∀ a b : G.Point, dist a b < L / 4 →
      |wrapStep L (modEdgeCoord G e₀ a) (modEdgeCoord G e₀ b)| < L / 4 := fun a b hab ↦
    abs_wrapStep_lt L _ _ (modEdgeCoord_nonneg G e₀ a) (modEdgeCoord_lt G e₀ a)
      (modEdgeCoord_nonneg G e₀ b) (modEdgeCoord_lt G e₀ b)
      ((min_abs_modEdgeCoord_le_dist G e₀ a b).trans_lt hab)
  have hsq : ∀ i < N, ∀ j < K,
      wrapStep L (φ i j) (φ (i + 1) j) +
      wrapStep L (φ (i + 1) j) (φ (i + 1) (j + 1)) +
      wrapStep L (φ (i + 1) (j + 1)) (φ i (j + 1)) +
      wrapStep L (φ i (j + 1)) (φ i j) = 0 := by
    intro i hi j hj
    have h1 : dist (z i j) (z (i + 1) j) < L / 4 :=
      hz_edge_lt (z i j) (z (i + 1) j) (y i j) (y (i + 1) j)
        (hz_pull i hi.le j hj.le) (hy_horiz i j hj.le)
        (by rw [dist_comm]; exact hz_pull (i + 1) hi j hj.le)
    have h2 : dist (z (i + 1) j) (z (i + 1) (j + 1)) < L / 4 :=
      hz_edge_lt (z (i + 1) j) (z (i + 1) (j + 1)) (y (i + 1) j) (y (i + 1) (j + 1))
        (hz_pull (i + 1) hi j hj.le)
        ((hy_vert (i + 1) hi j hj).trans (by linarith [hq1, hQ0]))
        (by rw [dist_comm]; exact hz_pull (i + 1) hi (j + 1) hj)
    have h3 : dist (z (i + 1) (j + 1)) (z i (j + 1)) < L / 4 :=
      hz_edge_lt (z (i + 1) (j + 1)) (z i (j + 1)) (y (i + 1) (j + 1)) (y i (j + 1))
        (hz_pull (i + 1) hi (j + 1) hj) (by rw [dist_comm]; exact hy_horiz i (j + 1) hj)
        (by rw [dist_comm]; exact hz_pull i hi.le (j + 1) hj)
    have h4 : dist (z i (j + 1)) (z i j) < L / 4 :=
      hz_edge_lt (z i (j + 1)) (z i j) (y i (j + 1)) (y i j)
        (hz_pull i hi.le (j + 1) hj)
        (by rw [dist_comm]; exact (hy_vert i hi.le j hj).trans (by linarith [hq1, hQ0]))
        (by rw [dist_comm]; exact hz_pull i hi.le j hj.le)
    exact wrapStep_square_zero L _ _ _ _
      (hwrap_lt _ _ h1) (hwrap_lt _ _ h2) (hwrap_lt _ _ h3) (hwrap_lt _ _ h4)
  have hrow_eq : ∀ j ≤ K,
      ∑ i ∈ Finset.range N, wrapStep L (φ i j) (φ (i + 1) j) = 0 := by
    intro j hj
    induction j with
    | zero =>
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hz0 : z i 0 = x 0 := by simp [z]
      have hz1 : z (i + 1) 0 = x 0 := by simp [z]
      simp only [φ, hz0, hz1, wrapStep_self L _ hL_pos]
    | succ j ih =>
      have hj' : j < K := hj
      have hsum_sq : ∑ i ∈ Finset.range N,
          (wrapStep L (φ i j) (φ (i + 1) j) +
           wrapStep L (φ (i + 1) j) (φ (i + 1) (j + 1)) +
           wrapStep L (φ (i + 1) (j + 1)) (φ i (j + 1)) +
           wrapStep L (φ i (j + 1)) (φ i j)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hsq i (Finset.mem_range.mp hi) j hj'
      have hrev_horiz : ∀ i < N,
          wrapStep L (φ (i + 1) (j + 1)) (φ i (j + 1)) =
            - wrapStep L (φ i (j + 1)) (φ (i + 1) (j + 1)) := by
        intro i hi
        have ha : dist (z i (j + 1)) (z (i + 1) (j + 1)) < L / 4 :=
          hz_edge_lt (z i (j + 1)) (z (i + 1) (j + 1)) (y i (j + 1)) (y (i + 1) (j + 1))
            (hz_pull i hi.le (j + 1) hj) (hy_horiz i (j + 1) hj)
            (by rw [dist_comm]; exact hz_pull (i + 1) hi (j + 1) hj)
        have hb : dist (z (i + 1) (j + 1)) (z i (j + 1)) < L / 4 := by
          rw [dist_comm]; exact ha
        linarith [wrapStep_add_symm_eq_zero L (φ i (j + 1)) (φ (i + 1) (j + 1))
          (hwrap_lt _ _ ha) (hwrap_lt _ _ hb)]
      have hvert_tel : ∑ i ∈ Finset.range N,
          (wrapStep L (φ (i + 1) j) (φ (i + 1) (j + 1)) -
            wrapStep L (φ i j) (φ i (j + 1))) = 0 := by
        rw [Finset.sum_range_sub (fun i ↦ wrapStep L (φ i j) (φ i (j + 1))) N]
        have hN0 : z N j = z 0 j ∧ z N (j + 1) = z 0 (j + 1) := by
          have hz_eq_mod : ∀ k : ℕ, z N k = z 0 k := fun k ↦ by
            dsimp only [z]
            simp only [hxN, hx0, Nat.mod_self, Nat.zero_mod]
          exact ⟨hz_eq_mod j, hz_eq_mod (j + 1)⟩
        simp only [φ, hN0.1, hN0.2, sub_self]
      have hvert_symm : ∀ i < N,
          wrapStep L (φ i (j + 1)) (φ i j) = - wrapStep L (φ i j) (φ i (j + 1)) := by
        intro i hi
        have ha : dist (z i j) (z i (j + 1)) < L / 4 :=
          hz_edge_lt (z i j) (z i (j + 1)) (y i j) (y i (j + 1))
            (hz_pull i hi.le j hj'.le)
            ((hy_vert i hi.le j hj').trans (by linarith [hq1, hQ0]))
            (by rw [dist_comm]; exact hz_pull i hi.le (j + 1) hj)
        have hb : dist (z i (j + 1)) (z i j) < L / 4 := by
          rw [dist_comm]; exact ha
        linarith [wrapStep_add_symm_eq_zero L (φ i j) (φ i (j + 1))
          (hwrap_lt _ _ ha) (hwrap_lt _ _ hb)]
      have hcomb : ∑ i ∈ Finset.range N,
          (wrapStep L (φ i j) (φ (i + 1) j) -
           wrapStep L (φ i (j + 1)) (φ (i + 1) (j + 1)) +
           (wrapStep L (φ (i + 1) j) (φ (i + 1) (j + 1)) -
            wrapStep L (φ i j) (φ i (j + 1)))) = 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) hsum_sq
        have hiN := Finset.mem_range.mp hi
        rw [hrev_horiz i hiN, hvert_symm i hiN]
        ring
      have hsplit : (∑ i ∈ Finset.range N, wrapStep L (φ i j) (φ (i + 1) j)) -
          (∑ i ∈ Finset.range N, wrapStep L (φ i (j + 1)) (φ (i + 1) (j + 1))) +
          (∑ i ∈ Finset.range N,
            (wrapStep L (φ (i + 1) j) (φ (i + 1) (j + 1)) -
              wrapStep L (φ i j) (φ i (j + 1)))) = 0 := by
        simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib] using hcomb
      linarith [ih hj'.le]
  have htop_zero :
      ∑ i ∈ Finset.range N, wrapStep L (modEdgeCoord G e₀ (x i)) (modEdgeCoord G e₀ (x (i + 1))) =
        0 := by
    have hK_ne0 : K ≠ 0 := by omega
    have hK := hrow_eq K le_rfl
    have hcongr : ∀ i ∈ Finset.range N, φ i K = modEdgeCoord G e₀ (x i) ∧
        φ (i + 1) K = modEdgeCoord G e₀ (x (i + 1)) := fun i _ ↦ by
      simp [φ, z, hK_ne0]
    refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) hK
    rw [(hcongr i hi).1, (hcongr i hi).2]
  have hstep_tel : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t - s < L / 2 →
      wrapStep L (modEdgeCoord G e₀ (γ s)) (modEdgeCoord G e₀ (γ t)) = min t L - min s L := by
    intro s t hs0 hst hdiff
    by_cases htL : t < L
    · have hsL : s < L := hst.trans_lt htL
      rw [hmod_γ_of_le hs0 hsL, hmod_γ_of_le (hs0.trans hst) htL,
        min_eq_left htL.le, min_eq_left hsL.le]
      have hnot1 : ¬ (t - s > L / 2) := by linarith
      have hnot2 : ¬ (t - s ≤ - (L / 2)) := by linarith
      simp [wrapStep, hnot1, hnot2]
    · have hLt : L ≤ t := not_lt.mp htL
      rw [hmod_γ_of_ge hLt, min_eq_right hLt]
      by_cases hsL : s < L
      · have hs_gt : L / 2 < s := by linarith
        rw [hmod_γ_of_le hs0 hsL, min_eq_left hsL.le]
        have hnot1 : ¬ (0 - s > L / 2) := by linarith
        have hle2 : 0 - s ≤ - (L / 2) := by linarith
        simp only [wrapStep, hnot1, hle2, ↓reduceIte]
        ring
      · have hLs : L ≤ s := not_lt.mp hsL
        rw [hmod_γ_of_ge hLs, min_eq_right hLs, wrapStep_self L 0 hL_pos, sub_self]
  have htop_eq_L :
      ∑ i ∈ Finset.range N, wrapStep L (modEdgeCoord G e₀ (x i)) (modEdgeCoord G e₀ (x (i + 1))) =
        L := by
    have hδt_lt : δt < L / 2 := by
      have h3 : (1 : ℝ) < L / 4 := by linarith
      linarith
    have hcongr : ∀ i ∈ Finset.range N,
        wrapStep L (modEdgeCoord G e₀ (x i)) (modEdgeCoord G e₀ (x (i + 1))) =
          min (((i + 1 : ℕ) : ℝ) * δt) L - min ((i : ℝ) * δt) L := fun i _ ↦ by
      refine hstep_tel ((i : ℝ) * δt) (((i + 1 : ℕ) : ℝ) * δt) (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hδt_pos.le) ?_
      have hd : ((i + 1 : ℕ) : ℝ) * δt - (i : ℝ) * δt = δt := by push_cast; ring
      rwa [hd]
    rw [Finset.sum_congr rfl hcongr,
      Finset.sum_range_sub (fun i ↦ min ((i : ℝ) * δt) L) N]
    have hmul : (N : ℝ) * δt = M := by dsimp only [δt]; field_simp [hN_pos.ne']
    simp [hmul, min_eq_right hLM, hL_pos.le]
  linarith

end CycleObstructions

end MetricGraph

/-! ### 3. Nearest-Point Projection onto Bi-Infinite Geodesic Lines in CAT(0) Spaces -/

namespace Metric

/-- The image of a bi-infinite geodesic line `b : ℝ → X` (`hb : Isometry b`) in a $\mathrm{CAT}(0)$
metric space is geodesically convex. -/
theorem isGeodesicallyConvex_range_of_isometry {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {b : ℝ → X} (hb : Isometry b) :
    IsGeodesicallyConvex (Set.range b) := by
  rw [isGeodesicallyConvex_iff]
  rintro γ x y hγ ⟨s, rfl⟩ ⟨t, rfl⟩ u hu
  let η : ℝ → X := fun r ↦ b ((1 - r) * s + r * t)
  have hη : TauCeti.IsGeodesicSegment η (b s) (b t) := by
    refine TauCeti.isGeodesicSegment_of_dist_le (by simp [η]) (by simp [η])
      fun r₁ _ r₂ _ hr ↦ ?_
    rw [hb.dist_eq, hb.dist_eq, Real.dist_eq, Real.dist_eq]
    have hdiff : ((1 - r₂) * s + r₂ * t) - ((1 - r₁) * s + r₁ * t) = (r₂ - r₁) * (t - s) := by
      ring
    rw [abs_sub_comm ((1 - r₁) * s + r₁ * t), abs_sub_comm s t, hdiff, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hr)]
  rw [hγ.eqOn hη hu]
  exact ⟨(1 - u) * s + u * t, rfl⟩

/-- Every point `x` in a $\mathrm{CAT}(0)$ metric space `X` admits a unique nearest point in the
image of any bi-infinite geodesic line `b : ℝ → X` (`hb : Isometry b`). -/
theorem existsUnique_catZeroProj_isometry_real {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {b : ℝ → X} (hb : Isometry b) (x : X) :
    ∃! p : X, p ∈ Set.range b ∧ ∀ c ∈ Set.range b, dist x p ≤ dist x c :=
  existsUnique_catZeroProj (⟨b 0, 0, rfl⟩ : (Set.range b).Nonempty)
    hb.isUniformInducing.isComplete_range (isGeodesicallyConvex_range_of_isometry hb) x

/-- The nearest-point projection onto the image of any bi-infinite geodesic line `b : ℝ → X`
(`hb : Isometry b`) in a $\mathrm{CAT}(0)$ metric space is $1$-Lipschitz. -/
theorem lipschitzWith_one_catZeroProj_isometry_real {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {b : ℝ → X} (hb : Isometry b) :
    LipschitzWith 1
      (catZeroProj (⟨b 0, 0, rfl⟩ : (Set.range b).Nonempty)
        hb.isUniformInducing.isComplete_range (isGeodesicallyConvex_range_of_isometry hb)) :=
  lipschitzWith_one_catZeroProj (⟨b 0, 0, rfl⟩ : (Set.range b).Nonempty)
    hb.isUniformInducing.isComplete_range (isGeodesicallyConvex_range_of_isometry hb)

end Metric
