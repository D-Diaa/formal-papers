module

public import PaperLib.Analysis.MetricGraph.CycleBasis
public import PaperLib.Analysis.MetricGraph.Gluing
public import PaperLib.GroupTheory.Automorphism.Outer
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.Topology.WedgeSum

import Mathlib.Tactic.Positivity
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum

/-!
# Fundamental Groups of Finite Connected Metric Graphs and Induced Outer Automorphisms

This module proves that every finite connected rayless metric multigraph
`G : MetricGraph V BEdge Empty` is homotopy equivalent to a wedge sum of `G.bettiNumber` circles,
hence its fundamental group `FundamentalGroup G.Point (.vertex v₀)` is isomorphic to
`FreeGroup (Fin G.bettiNumber)`, and constructs the canonical basepoint-path-independent outer
automorphism induced by any self-homotopy equivalence:
1. **Path-connectedness**: `MetricGraph.pathConnectedSpace_point_of_isConnected` shows that every
   connected metric multigraph (with arbitrary rays) has a path-connected point carrier `G.Point`.
2. **Single non-loop edge contraction**: `MetricGraph.contractVertex`, `MetricGraph.contractEdge`,
   `MetricGraph.isConnected_contractEdge`, `MetricGraph.bettiNumber_contractEdge`,
   `MetricGraph.card_vertex_contractEdge`, `MetricGraph.contractEdgeMap`,
   `MetricGraph.contractEdgeInv`, and `MetricGraph.contractEdgeHomotopyEquiv` establish that
   contracting a non-loop bounded edge is a homotopy equivalence preserving connectedness and first
   Betti number while decreasing the vertex count by `1`.
3. **One-vertex bouquet homeomorphism**: `MetricGraph.bouquetHomeomorphWedgeCircles` and
   `MetricGraph.bouquetToWedge` identify every finite-edge one-vertex rayless metric multigraph
   homeomorphically with the wedge sum `TauCeti.WedgeSum (fun _ : BEdge ↦ (1 : Circle))`.
4. **Fundamental group of finite connected rayless metric graphs**:
   `MetricGraph.exists_nonloop_edge_of_one_lt_card`,
   `MetricGraph.exists_homotopyEquiv_wedgeCircles`, and
   `MetricGraph.exists_fundamentalGroupMulEquiv_freeGroup` prove by induction on vertex count that
   `G.Point ≃ₕ ⋁_{Fin G.bettiNumber} S¹` and
   `π₁(G.Point, v₀) ≃* FreeGroup (Fin G.bettiNumber)`.
5. **Outer automorphism of a self-homotopy equivalence**: `MetricGraph.homotopyEquivMulAut`,
   `MetricGraph.homotopyEquivOutAut`, `MetricGraph.homotopyEquivOutAut_eq_outAutMk_of_path`,
   `MetricGraph.homotopyEquivOutAut_refl`, and `MetricGraph.homotopyEquivFreeGroupOutAut`.
6. **Nontrivial witnesses**: `MetricGraph.exists_fundamentalGroupMulEquiv_cycleGraph`,
   `MetricGraph.exists_fundamentalGroupMulEquiv_bouquetGraph_two`, and
   `MetricGraph.exists_fundamentalGroupMulEquiv_thetaGraph`.

## Main declarations

- `MetricGraph.pathConnectedSpace_point_of_isConnected`
- `MetricGraph.contractVertex`, `MetricGraph.contractEdge`, `MetricGraph.isConnected_contractEdge`,
  `MetricGraph.card_vertex_contractEdge`, `MetricGraph.bettiNumber_contractEdge`,
  `MetricGraph.contractEdgeMap`, `MetricGraph.contractEdgeInv`,
  `MetricGraph.contractEdgeHomotopyEquiv`
- `MetricGraph.bouquetHomeomorphWedgeCircles`, `MetricGraph.bouquetToWedge`
- `MetricGraph.exists_nonloop_edge_of_one_lt_card`, `MetricGraph.exists_homotopyEquiv_wedgeCircles`,
  `MetricGraph.exists_fundamentalGroupMulEquiv_freeGroup`
- `MetricGraph.homotopyEquivMulAut`, `MetricGraph.homotopyEquivOutAut`,
  `MetricGraph.homotopyEquivOutAut_eq_outAutMk_of_path`, `MetricGraph.homotopyEquivOutAut_refl`,
  `MetricGraph.homotopyEquivFreeGroupOutAut`
- `MetricGraph.exists_fundamentalGroupMulEquiv_cycleGraph`,
  `MetricGraph.exists_fundamentalGroupMulEquiv_bouquetGraph_two`,
  `MetricGraph.exists_fundamentalGroupMulEquiv_thetaGraph`

`\label{sec:metric-graph-fundamental-group}`, developing standard algebraic topology of finite
metric graphs (Hatcher, *Algebraic Topology*, §1.A; Bestvina–Handel, *Ann. of Math.* 135 (1992))
under standard Lean axioms.
-/

public section

open scoped ContinuousMap

namespace MetricGraph

/-! ### 1. Path-connectedness of connected metric graphs -/

section PathConnected

variable {V BEdge Ray : Type*}

private lemma joined_src_tgt (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (e : BEdge) :
    Joined (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) := by
  refine ⟨⟨⟨fun t : unitInterval ↦ G.edgeMap e (t.1 * G.edgeLen e),
    (G.continuous_edgeMap e).comp (continuous_subtype_val.mul continuous_const)⟩, ?_, ?_⟩⟩
  · simp
  · simp

private lemma joined_of_walk {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {u v : V}
    (p : G.Walk u v) : Joined (Point.vertex u : G.Point) (.vertex v) := by
  induction p with
  | nil w => exact Joined.refl _
  | consFwd e hs ht _ ih => exact (hs ▸ ht ▸ G.joined_src_tgt e).trans ih
  | consBwd e ht hs _ ih => exact (ht ▸ hs ▸ (G.joined_src_tgt e).symm).trans ih

private lemma joined_anchorVertex (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (x : G.Point) : Joined x (.vertex x.anchorVertex) := by
  cases x with
  | vertex v => exact Joined.refl _
  | edge e t =>
    refine ⟨⟨⟨fun τ : unitInterval ↦ G.edgeMap e ((1 - τ.1) * t.1),
      (G.continuous_edgeMap e).comp
        ((continuous_const.sub continuous_subtype_val).mul continuous_const)⟩, ?_, ?_⟩⟩
    · simp
    · simp
  | ray r t =>
    refine ⟨⟨⟨fun τ : unitInterval ↦ G.rayMap r ((1 - τ.1) * t.1),
      (G.continuous_rayMap r).comp
        ((continuous_const.sub continuous_subtype_val).mul continuous_const)⟩, ?_, ?_⟩⟩
    · simp
    · simp

/-- Every connected metric multigraph has a path-connected point carrier `G.Point`. -/
theorem pathConnectedSpace_point_of_isConnected (G : MetricGraph V BEdge Ray)
    [Fact G.IsConnected] : PathConnectedSpace G.Point where
  nonempty := inferInstance
  joined x y := by
    obtain ⟨p⟩ := (Fact.out : G.IsConnected).isPreconnected x.anchorVertex y.anchorVertex
    exact (G.joined_anchorVertex x).trans ((joined_of_walk p).trans (G.joined_anchorVertex y).symm)

end PathConnected

/-! ### 2. Single non-loop edge contraction -/

section MetricLipschitzHelpers

private lemma abs_dist_sub_dist_le_dist {Z : Type*} [PseudoMetricSpace Z] (p a b : Z) :
    |dist p b - dist p a| ≤ dist a b := by
  rw [dist_comm p b, dist_comm p a]
  exact (abs_dist_sub_le b a p).trans_eq (dist_comm b a)

private lemma dist_map_le_mul_of_edge_lipschitz {V BEdge Z : Type*} [PseudoMetricSpace Z]
    {G : MetricGraph V BEdge Empty} [Fact G.IsPreconnected] {C : ℝ} (hC : 0 < C)
    (f : G.Point → Z)
    (hE : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      dist (f (G.edgeMap e s)) (f (G.edgeMap e t)) ≤ C * |t - s|)
    (x y : G.Point) : dist (f x) (f y) ≤ C * dist x y := by
  have h := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := fun z ↦ C⁻¹ * dist (f x) (f z))
    (fun e s hs t ht ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hC)]
      refine (mul_le_mul_of_nonneg_left (abs_dist_sub_dist_le_dist _ _ _)
        (inv_nonneg.mpr hC.le)).trans ?_
      refine (mul_le_mul_of_nonneg_left (hE e s hs t ht) (inv_nonneg.mpr hC.le)).trans_eq ?_
      rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul])
    (fun r ↦ r.elim) x y
  rw [dist_self, mul_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hC),
    abs_of_nonneg dist_nonneg] at h
  exact (inv_mul_le_iff₀ hC).mp h

private lemma dist_edgeMap_affine_le {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (e : BEdge) {α β K : ℝ} (hα : |α| ≤ K) (x y : ℝ) :
    dist (G.edgeMap e (α * x + β)) (G.edgeMap e (α * y + β)) ≤ K * |y - x| :=
  (G.dist_edgeMap_le e _ _).trans <| by
    rw [show α * y + β - (α * x + β) = α * (y - x) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hα (abs_nonneg _)

private lemma piecewise_lipschitz_two {Z : Type*} [PseudoMetricSpace Z] {φ : ℝ → Z}
    {a b c K : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, dist (φ u) (φ v) ≤ K * |v - u|)
    (h2 : ∀ u ∈ Set.Icc b c, ∀ v ∈ Set.Icc b c, dist (φ u) (φ v) ≤ K * |v - u|)
    {u v : ℝ} (hu : u ∈ Set.Icc a c) (hv : v ∈ Set.Icc a c) :
    dist (φ u) (φ v) ≤ K * |v - u| := by
  have hle : ∀ {x y : ℝ}, x ∈ Set.Icc a c → y ∈ Set.Icc a c → x ≤ y →
      dist (φ x) (φ y) ≤ K * |y - x| := fun {x y} hx hy hxy ↦ by
    by_cases hyb : y ≤ b
    · exact h1 x ⟨hx.1, hxy.trans hyb⟩ y ⟨hx.1.trans hxy, hyb⟩
    · by_cases hbx : b ≤ x
      · exact h2 x ⟨hbx, hx.2⟩ y ⟨hbx.trans hxy, hy.2⟩
      · have hxb : x ≤ b := le_of_not_ge hbx
        have hby : b ≤ y := le_of_not_ge hyb
        calc dist (φ x) (φ y)
            ≤ dist (φ x) (φ b) + dist (φ b) (φ y) := dist_triangle _ _ _
          _ ≤ K * |b - x| + K * |y - b| := add_le_add
              (h1 x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩) (h2 b ⟨le_rfl, hbc⟩ y ⟨hby, hy.2⟩)
          _ = K * |y - x| := by
              rw [abs_of_nonneg (sub_nonneg.mpr hxb), abs_of_nonneg (sub_nonneg.mpr hby),
                abs_of_nonneg (sub_nonneg.mpr hxy)]; ring
  rcases le_total u v with huv | hvu
  · exact hle hu hv huv
  · rw [dist_comm, abs_sub_comm]; exact hle hv hu hvu

private lemma piecewise_ite_lipschitz {Z : Type*} [PseudoMetricSpace Z] {f g : ℝ → Z}
    {a m b K : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hagree : f m = g m)
    (hf : ∀ u ∈ Set.Icc a m, ∀ v ∈ Set.Icc a m, dist (f u) (f v) ≤ K * |v - u|)
    (hg : ∀ u ∈ Set.Icc m b, ∀ v ∈ Set.Icc m b, dist (g u) (g v) ≤ K * |v - u|)
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    dist (if u ≤ m then f u else g u) (if v ≤ m then f v else g v) ≤ K * |v - u| := by
  refine piecewise_lipschitz_two (φ := fun z ↦ if z ≤ m then f z else g z) ham hmb
    (fun x hx y hy ↦ by simp only [hx.2, hy.2, ↓reduceIte]; exact hf x hx y hy)
    (fun x hx y hy ↦ ?_) hu hv
  have hval : ∀ z ∈ Set.Icc m b, (if z ≤ m then f z else g z) = g z := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.1 with rfl | hlt
    · simp [hagree]
    · simp [not_le_of_gt hlt]
  rw [hval x hx, hval y hy]
  exact hg x hx y hy

private lemma continuous_of_lipschitz_snd_continuous_fst {X Y Z : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : X × Y → Z} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x : X, ∀ y₁ y₂ : Y, dist (F (x, y₁)) (F (x, y₂)) ≤ C * dist y₁ y₂)
    (hfst : ∀ y : Y, Continuous fun x : X ↦ F (x, y)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hopen : ∀ᶠ x in nhds x₀, dist (F (x, y₀)) (F (x₀, y₀)) < ε / 2 :=
    (Metric.continuousAt_iff'.mp (hfst y₀).continuousAt) (ε / 2) (half_pos hε)
  have hδ : 0 < ε / (2 * (C + 1)) := div_pos hε (by linarith)
  have hball : ∀ᶠ y in nhds y₀, dist y y₀ < ε / (2 * (C + 1)) :=
    Metric.ball_mem_nhds y₀ hδ
  rw [nhds_prod_eq]
  filter_upwards [hopen.prod_mk hball] with ⟨x, y⟩ ⟨hx, hy⟩
  have h1 : dist (F (x, y)) (F (x, y₀)) ≤ C * dist y y₀ := hlip x y y₀
  have h2 : C * dist y y₀ < ε / 2 := by
    calc C * dist y y₀ ≤ (C + 1) * dist y y₀ := by nlinarith [dist_nonneg (x := y) (y := y₀)]
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  linarith [dist_triangle (F (x, y)) (F (x, y₀)) (F (x₀, y₀))]

end MetricLipschitzHelpers

section EdgeContraction

variable {V BEdge : Type*}

/-- Vertex quotient map `V → {v : V // v ≠ G.tgt e₀}` contracting non-loop edge `e₀` by identifying
`G.tgt e₀` with `G.src e₀`. -/
@[expose] def contractVertex (G : MetricGraph V BEdge Empty) [DecidableEq V] (e₀ : BEdge)
    (hne : G.src e₀ ≠ G.tgt e₀) (v : V) : {w : V // w ≠ G.tgt e₀} :=
  if h : v = G.tgt e₀ then ⟨G.src e₀, hne⟩ else ⟨v, h⟩

/-- Definitional unfolding of `contractVertex`. -/
lemma contractVertex_def (G : MetricGraph V BEdge Empty) [DecidableEq V] (e₀ : BEdge)
    (hne : G.src e₀ ≠ G.tgt e₀) (v : V) :
    contractVertex G e₀ hne v = if h : v = G.tgt e₀ then ⟨G.src e₀, hne⟩ else ⟨v, h⟩ := rfl

@[simp, grind =] lemma contractVertex_tgt (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) :
    contractVertex G e₀ hne (G.tgt e₀) = ⟨G.src e₀, hne⟩ := by
  simp [contractVertex]

@[grind =] lemma contractVertex_src (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) :
    contractVertex G e₀ hne (G.src e₀) = ⟨G.src e₀, hne⟩ := by
  simp [contractVertex, hne]

@[simp, grind =] lemma contractVertex_of_ne (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) {v : V} (hv : v ≠ G.tgt e₀) :
    contractVertex G e₀ hne v = ⟨v, hv⟩ := by
  simp [contractVertex, hv]

@[simp, grind =] lemma contractVertex_coe (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) (w : {v : V // v ≠ G.tgt e₀}) :
    contractVertex G e₀ hne w.1 = w := by
  simp [contractVertex, w.2]

/-- Metric multigraph obtained from a rayless metric graph `G` by contracting a single non-loop
bounded edge `e₀` (with `G.src e₀ ≠ G.tgt e₀`) to its source vertex. -/
@[expose] def contractEdge (G : MetricGraph V BEdge Empty) [DecidableEq V] (e₀ : BEdge)
    (hne : G.src e₀ ≠ G.tgt e₀) :
    MetricGraph {v : V // v ≠ G.tgt e₀} {e : BEdge // e ≠ e₀} Empty where
  src e := contractVertex G e₀ hne (G.src e.1)
  tgt e := contractVertex G e₀ hne (G.tgt e.1)
  edgeLenPos e := G.edgeLenPos e.1
  rayOrigin := Empty.elim

/-- Definitional unfolding of `contractEdge`. -/
lemma contractEdge_def (G : MetricGraph V BEdge Empty) [DecidableEq V] (e₀ : BEdge)
    (hne : G.src e₀ ≠ G.tgt e₀) :
    contractEdge G e₀ hne =
      ⟨fun e ↦ contractVertex G e₀ hne (G.src e.1),
       fun e ↦ contractVertex G e₀ hne (G.tgt e.1),
       fun e ↦ G.edgeLenPos e.1, Empty.elim⟩ := rfl

@[simp, grind =] lemma contractEdge_src (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) (e : {e : BEdge // e ≠ e₀}) :
    (contractEdge G e₀ hne).src e = contractVertex G e₀ hne (G.src e.1) := rfl

@[simp, grind =] lemma contractEdge_tgt (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) (e : {e : BEdge // e ≠ e₀}) :
    (contractEdge G e₀ hne).tgt e = contractVertex G e₀ hne (G.tgt e.1) := rfl

@[simp, grind =] lemma contractEdge_edgeLen (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) (e : {e : BEdge // e ≠ e₀}) :
    (contractEdge G e₀ hne).edgeLen e = G.edgeLen e.1 := rfl

private def contractEdgeWalk (G : MetricGraph V BEdge Empty) [DecidableEq V] [DecidableEq BEdge]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) :
    ∀ {u v : V}, G.Walk u v →
      (contractEdge G e₀ hne).Walk (contractVertex G e₀ hne u) (contractVertex G e₀ hne v)
  | _, _, .nil u => .nil _
  | u, _, .consFwd (v := v) e hs ht p =>
    if he : e = e₀ then
      (by
        subst he; rw [← hs, ← ht, contractVertex_src, contractVertex_tgt] :
        contractVertex G e₀ hne v = contractVertex G e₀ hne u) ▸
        contractEdgeWalk G e₀ hne p
    else
      .consFwd ⟨e, he⟩ (by simp [hs]) (by simp [ht]) (contractEdgeWalk G e₀ hne p)
  | u, _, .consBwd (v := v) e ht hs p =>
    if he : e = e₀ then
      (by
        subst he; rw [← ht, ← hs, contractVertex_tgt, contractVertex_src] :
        contractVertex G e₀ hne v = contractVertex G e₀ hne u) ▸
        contractEdgeWalk G e₀ hne p
    else
      .consBwd ⟨e, he⟩ (by simp [ht]) (by simp [hs]) (contractEdgeWalk G e₀ hne p)

/-- Contracting a non-loop bounded edge preserves walk-preconnectedness. -/
theorem isPreconnected_contractEdge (G : MetricGraph V BEdge Empty) [DecidableEq V] (e₀ : BEdge)
    (hne : G.src e₀ ≠ G.tgt e₀) (hG : G.IsPreconnected) :
    (contractEdge G e₀ hne).IsPreconnected := by
  classical
  intro u v
  obtain ⟨p⟩ := hG u.1 v.1
  exact ⟨contractVertex_coe G e₀ hne u ▸ contractVertex_coe G e₀ hne v ▸
    contractEdgeWalk G e₀ hne p⟩

/-- Contracting a non-loop bounded edge preserves connectedness. -/
theorem isConnected_contractEdge (G : MetricGraph V BEdge Empty) [DecidableEq V] (e₀ : BEdge)
    (hne : G.src e₀ ≠ G.tgt e₀) (hG : G.IsConnected) :
    (contractEdge G e₀ hne).IsConnected :=
  ⟨⟨⟨G.src e₀, hne⟩⟩, isPreconnected_contractEdge G e₀ hne hG.isPreconnected⟩

/-- `Fact` instance witnessing walk-preconnectedness of `contractEdge G e₀ hne`. -/
instance instFactIsPreconnectedContractEdge (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected] :
    Fact (contractEdge G e₀ hne).IsPreconnected :=
  ⟨isPreconnected_contractEdge G e₀ hne Fact.out⟩

/-- `Fact` instance witnessing connectedness of `contractEdge G e₀ hne`. -/
instance instFactIsConnectedContractEdge (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsConnected] :
    Fact (contractEdge G e₀ hne).IsConnected :=
  ⟨isConnected_contractEdge G e₀ hne Fact.out⟩

/-- Contracting a non-loop bounded edge preserves positive infimal edge length. -/
theorem hasPosInfEdgeLen_contractEdge (G : MetricGraph V BEdge Empty) [DecidableEq V] (e₀ : BEdge)
    (hne : G.src e₀ ≠ G.tgt e₀) (hG : G.HasPosInfEdgeLen) :
    (contractEdge G e₀ hne).HasPosInfEdgeLen := by
  rw [hasPosInfEdgeLen_iff] at hG ⊢
  obtain ⟨ℓ₀, hℓ₀, hb⟩ := hG
  exact ⟨ℓ₀, hℓ₀, fun e ↦ hb e.1⟩

private lemma card_subtype_ne_succ {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  have e : Option {x : α // x ≠ a} ≃ α :=
    ⟨fun | none => a | some x => x.1, fun x ↦ if h : x = a then none else some ⟨x, h⟩,
     fun o ↦ by cases o with | none => simp | some x => simp [x.2],
     fun x ↦ by by_cases h : x = a <;> simp [h]⟩
  rw [← Fintype.card_congr e, Fintype.card_option]

/-- Contracting a non-loop edge reduces the vertex count by `1`. -/
theorem card_vertex_contractEdge (G : MetricGraph V BEdge Empty) [Fintype V] [DecidableEq V]
    (e₀ : BEdge) : Fintype.card {v : V // v ≠ G.tgt e₀} + 1 = Fintype.card V :=
  card_subtype_ne_succ (G.tgt e₀)

/-- Contracting a non-loop edge reduces the bounded-edge count by `1`. -/
theorem card_bEdge_contractEdge [Fintype BEdge] [DecidableEq BEdge] (e₀ : BEdge) :
    Fintype.card {e : BEdge // e ≠ e₀} + 1 = Fintype.card BEdge :=
  card_subtype_ne_succ e₀

/-- Contracting a non-loop bounded edge preserves the combinatorial first Betti number. -/
theorem bettiNumber_contractEdge (G : MetricGraph V BEdge Empty) [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) :
    (contractEdge G e₀ hne).bettiNumber = G.bettiNumber := by
  rw [bettiNumber_def, bettiNumber_def]
  have hV := card_vertex_contractEdge G e₀
  have hE := card_bEdge_contractEdge e₀
  omega

private def contractEdgeFun (G : MetricGraph V BEdge Empty) [DecidableEq V] [DecidableEq BEdge]
    (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) : G.Point → (contractEdge G e₀ hne).Point
  | .vertex v => .vertex (contractVertex G e₀ hne v)
  | .edge e t => if he : e = e₀ then .vertex ⟨G.src e₀, hne⟩ else .edge ⟨e, he⟩ t
  | .ray r _ => r.elim

private lemma contractEdgeFun_edgeMap_self (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) (t : ℝ) :
    contractEdgeFun G e₀ hne (G.edgeMap e₀ t) = .vertex ⟨G.src e₀, hne⟩ := by
  by_cases ht0 : t ≤ 0
  · rw [G.edgeMap_of_le_zero e₀ ht0]; simp [contractEdgeFun, contractVertex_src]
  · by_cases htl : G.edgeLen e₀ ≤ t
    · rw [G.edgeMap_of_ge_edgeLen e₀ htl]; simp [contractEdgeFun]
    · rw [G.edgeMap_of_mem_Ioo e₀ ⟨not_le.mp ht0, not_le.mp htl⟩]; simp [contractEdgeFun]

private lemma contractEdgeFun_edgeMap_ne (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) {e : BEdge} (he : e ≠ e₀)
    (t : ℝ) :
    contractEdgeFun G e₀ hne (G.edgeMap e t) = (contractEdge G e₀ hne).edgeMap ⟨e, he⟩ t := by
  by_cases ht0 : t ≤ 0
  · rw [G.edgeMap_of_le_zero e ht0, (contractEdge G e₀ hne).edgeMap_of_le_zero ⟨e, he⟩ ht0]
    rfl
  · by_cases htl : G.edgeLen e ≤ t
    · rw [G.edgeMap_of_ge_edgeLen e htl, (contractEdge G e₀ hne).edgeMap_of_ge_edgeLen ⟨e, he⟩ htl]
      rfl
    · rw [G.edgeMap_of_mem_Ioo e ⟨not_le.mp ht0, not_le.mp htl⟩,
        (contractEdge G e₀ hne).edgeMap_of_mem_Ioo ⟨e, he⟩ ⟨not_le.mp ht0, not_le.mp htl⟩]
      simp [contractEdgeFun, he]

private lemma dist_contractEdgeFun_le (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected]
    (x y : G.Point) :
    dist (contractEdgeFun G e₀ hne x) (contractEdgeFun G e₀ hne y) ≤ dist x y := by
  simpa using dist_map_le_mul_of_edge_lipschitz zero_lt_one (contractEdgeFun G e₀ hne)
    (fun e s _ t _ ↦ by
      by_cases he : e = e₀
      · rcases he with rfl
        rw [contractEdgeFun_edgeMap_self, contractEdgeFun_edgeMap_self, dist_self, one_mul]
        exact abs_nonneg _
      · rw [contractEdgeFun_edgeMap_ne G e₀ hne he, contractEdgeFun_edgeMap_ne G e₀ hne he,
          one_mul]
        exact (contractEdge G e₀ hne).dist_edgeMap_le ⟨e, he⟩ s t) x y

/-- Continuous contraction map `G.Point → (contractEdge G e₀ hne).Point` collapsing `e₀` to
`⟨G.src e₀, hne⟩` and mapping every other bounded edge identically. -/
noncomputable def contractEdgeMap (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected] :
    C(G.Point, (contractEdge G e₀ hne).Point) where
  toFun := contractEdgeFun G e₀ hne
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa using dist_contractEdgeFun_le G e₀ hne x y).continuous

@[simp, grind =] lemma contractEdgeMap_vertex (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected] (v : V) :
    contractEdgeMap G e₀ hne (.vertex v) = .vertex (contractVertex G e₀ hne v) := (rfl)

@[simp, grind =] lemma contractEdgeMap_edgeMap_self (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected] (t : ℝ) :
    contractEdgeMap G e₀ hne (G.edgeMap e₀ t) = .vertex ⟨G.src e₀, hne⟩ :=
  contractEdgeFun_edgeMap_self G e₀ hne t

@[simp, grind =] lemma contractEdgeMap_edgeMap_ne (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected]
    {e : BEdge} (he : e ≠ e₀) (t : ℝ) :
    contractEdgeMap G e₀ hne (G.edgeMap e t) = (contractEdge G e₀ hne).edgeMap ⟨e, he⟩ t :=
  contractEdgeFun_edgeMap_ne G e₀ hne he t

private noncomputable def contractEdgeSlideEdge (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ : BEdge) (e : BEdge) (τ : unitInterval) (t : ℝ) : G.Point :=
  let L := G.edgeLen e
  let L₀ := G.edgeLen e₀
  let u := t / L
  if G.src e = G.tgt e₀ then
    if G.tgt e = G.tgt e₀ then
      if u ≤ (1 - τ.1) / 3 then G.edgeMap e₀ ((τ.1 + 3 * u) * L₀)
      else if u ≤ (2 + τ.1) / 3 then G.edgeMap e ((3 * u - (1 - τ.1)) / (1 + 2 * τ.1) * L)
      else G.edgeMap e₀ ((τ.1 + 3 * (1 - u)) * L₀)
    else
      if u ≤ (1 - τ.1) / 2 then G.edgeMap e₀ ((τ.1 + 2 * u) * L₀)
      else G.edgeMap e ((2 * u - (1 - τ.1)) / (1 + τ.1) * L)
  else
    if G.tgt e = G.tgt e₀ then
      if u ≤ (1 + τ.1) / 2 then G.edgeMap e (2 * u / (1 + τ.1) * L)
      else G.edgeMap e₀ ((τ.1 + 2 * (1 - u)) * L₀)
    else
      G.edgeMap e t

private lemma contractEdgeSlideEdge_zero (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ e : BEdge) (τ : unitInterval) :
    contractEdgeSlideEdge G e₀ e τ 0 =
      if G.src e = G.tgt e₀ then G.edgeMap e₀ (τ.1 * G.edgeLen e₀) else .vertex (G.src e) := by
  have hτ0 : 0 ≤ τ.1 := τ.2.1
  have hτ1 : τ.1 ≤ 1 := τ.2.2
  by_cases hs : G.src e = G.tgt e₀ <;> by_cases ht : G.tgt e = G.tgt e₀ <;>
    simp only [contractEdgeSlideEdge, hs, ht, ↓reduceIte, zero_div]
  · simp [show (0 : ℝ) ≤ (1 - τ.1) / 3 by linarith]
  · simp [show (0 : ℝ) ≤ (1 - τ.1) / 2 by linarith]
  · simp [show (0 : ℝ) ≤ (1 + τ.1) / 2 by linarith]
  · simp

private lemma contractEdgeSlideEdge_edgeLen (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ e : BEdge) (τ : unitInterval) :
    contractEdgeSlideEdge G e₀ e τ (G.edgeLen e) =
      if G.tgt e = G.tgt e₀ then G.edgeMap e₀ (τ.1 * G.edgeLen e₀) else .vertex (G.tgt e) := by
  have hτ0 : 0 ≤ τ.1 := τ.2.1
  have hτ1 : τ.1 ≤ 1 := τ.2.2
  have hL : G.edgeLen e ≠ 0 := G.edgeLen_ne_zero e
  by_cases hs : G.src e = G.tgt e₀ <;> by_cases ht : G.tgt e = G.tgt e₀ <;>
    simp only [contractEdgeSlideEdge, hs, ht, ↓reduceIte, div_self hL]
  · rw [ite_eq_right (fun h ↦ absurd h (by linarith))]
    split_ifs with h2
    · have hτeq : τ.1 = 1 := by linarith
      have harg : (3 * 1 - (1 - τ.1)) / (1 + 2 * τ.1) * G.edgeLen e = G.edgeLen e := by
        rw [hτeq]; norm_num
      rw [harg, G.edgeMap_edgeLen, hτeq, one_mul, G.edgeMap_edgeLen, ht]
    · simp
  · rw [ite_eq_right (fun h ↦ absurd h (by linarith))]
    have hpos : (1 : ℝ) + τ.1 ≠ 0 := by linarith
    have harg : (2 * 1 - (1 - τ.1)) / (1 + τ.1) * G.edgeLen e = G.edgeLen e := by
      field_simp [hpos]; ring
    rw [harg, G.edgeMap_edgeLen]
  · split_ifs with h2
    · have hτeq : τ.1 = 1 := by linarith
      have harg : 2 * 1 / (1 + τ.1) * G.edgeLen e = G.edgeLen e := by rw [hτeq]; norm_num
      rw [harg, G.edgeMap_edgeLen, hτeq, one_mul, G.edgeMap_edgeLen, ht]
    · simp
  · rw [G.edgeMap_edgeLen]

private lemma contractEdgeSlideEdge_one (G : MetricGraph V BEdge Empty) [DecidableEq V]
    (e₀ e : BEdge) {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    contractEdgeSlideEdge G e₀ e 1 t = G.edgeMap e t := by
  have hLpos : 0 < G.edgeLen e := G.edgeLen_pos e
  have hu0 : 0 ≤ t / G.edgeLen e := div_nonneg ht.1 hLpos.le
  have hu1 : t / G.edgeLen e ≤ 1 := (div_le_one hLpos).mpr ht.2
  have h1 : (1 : unitInterval).1 = 1 := rfl
  have hzero : t / G.edgeLen e ≤ 0 → t = 0 := fun h ↦
    (div_eq_zero_iff.mp (le_antisymm h hu0)).resolve_right hLpos.ne'
  by_cases hs : G.src e = G.tgt e₀ <;> by_cases htgt : G.tgt e = G.tgt e₀ <;>
    simp only [contractEdgeSlideEdge, hs, htgt, h1, ↓reduceIte]
  · split_ifs with h0 hle
    · rw [hzero (by linarith), zero_div, mul_zero, add_zero, one_mul,
        G.edgeMap_edgeLen, G.edgeMap_zero, hs]
    · congr 1; field_simp [hLpos.ne']; ring
    · linarith
  · split_ifs with h0
    · rw [hzero (by linarith), zero_div, mul_zero, add_zero, one_mul,
        G.edgeMap_edgeLen, G.edgeMap_zero, hs]
    · congr 1; field_simp [hLpos.ne']; ring
  · simp only [show t / G.edgeLen e ≤ (1 + 1) / 2 by linarith, ↓reduceIte]
    congr 1; field_simp [hLpos.ne']; ring

private lemma continuous_contractEdgeSlideEdge_fst (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [Fact G.IsPreconnected] (e₀ e : BEdge) (t : ℝ) :
    Continuous fun τ : unitInterval ↦ contractEdgeSlideEdge G e₀ e τ t := by
  dsimp only [contractEdgeSlideEdge]
  by_cases hs : G.src e = G.tgt e₀ <;> by_cases ht : G.tgt e = G.tgt e₀ <;>
    simp only [hs, ht, ↓reduceIte]
  · have h1 : Continuous fun τ : unitInterval ↦
        G.edgeMap e₀ ((τ.1 + 3 * (t / G.edgeLen e)) * G.edgeLen e₀) :=
      (G.continuous_edgeMap e₀).comp (by fun_prop)
    have h2 : Continuous fun τ : unitInterval ↦
        G.edgeMap e ((3 * (t / G.edgeLen e) - (1 - τ.1)) / (1 + 2 * τ.1) * G.edgeLen e) := by
      refine (G.continuous_edgeMap e).comp (Continuous.mul ?_ continuous_const)
      exact Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ by linarith [τ.2.1]
    have h3 : Continuous fun τ : unitInterval ↦
        G.edgeMap e₀ ((τ.1 + 3 * (1 - t / G.edgeLen e)) * G.edgeLen e₀) :=
      (G.continuous_edgeMap e₀).comp (by fun_prop)
    have h23 : Continuous fun τ : unitInterval ↦
        if t / G.edgeLen e ≤ (2 + τ.1) / 3 then
          G.edgeMap e ((3 * (t / G.edgeLen e) - (1 - τ.1)) / (1 + 2 * τ.1) * G.edgeLen e)
        else G.edgeMap e₀ ((τ.1 + 3 * (1 - t / G.edgeLen e)) * G.edgeLen e₀) := by
      refine Continuous.if_le h2 h3 continuous_const (by fun_prop) fun τ hτ ↦ ?_
      have hpos : (1 : ℝ) + 2 * τ.1 ≠ 0 := by linarith [τ.2.1]
      have harg1 : (3 * (t / G.edgeLen e) - (1 - τ.1)) / (1 + 2 * τ.1) * G.edgeLen e =
          G.edgeLen e := by rw [hτ]; field_simp [hpos]; ring
      have harg2 : (τ.1 + 3 * (1 - t / G.edgeLen e)) * G.edgeLen e₀ = G.edgeLen e₀ := by
        rw [hτ]; ring
      rw [harg1, harg2, G.edgeMap_edgeLen, G.edgeMap_edgeLen, ht]
    refine Continuous.if_le h1 h23 continuous_const (by fun_prop) fun τ hτ ↦ ?_
    simp only [show t / G.edgeLen e ≤ (2 + τ.1) / 3 by linarith [τ.2.1], ↓reduceIte]
    have harg1 : (τ.1 + 3 * (t / G.edgeLen e)) * G.edgeLen e₀ = G.edgeLen e₀ := by rw [hτ]; ring
    have harg2 : (3 * (t / G.edgeLen e) - (1 - τ.1)) / (1 + 2 * τ.1) * G.edgeLen e = 0 := by
      rw [hτ]; ring_nf
    rw [harg1, harg2, G.edgeMap_edgeLen, G.edgeMap_zero, hs]
  · have h1 : Continuous fun τ : unitInterval ↦
        G.edgeMap e₀ ((τ.1 + 2 * (t / G.edgeLen e)) * G.edgeLen e₀) :=
      (G.continuous_edgeMap e₀).comp (by fun_prop)
    have h2 : Continuous fun τ : unitInterval ↦
        G.edgeMap e ((2 * (t / G.edgeLen e) - (1 - τ.1)) / (1 + τ.1) * G.edgeLen e) := by
      refine (G.continuous_edgeMap e).comp (Continuous.mul ?_ continuous_const)
      exact Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ by linarith [τ.2.1]
    refine Continuous.if_le h1 h2 continuous_const (by fun_prop) fun τ hτ ↦ ?_
    have harg1 : (τ.1 + 2 * (t / G.edgeLen e)) * G.edgeLen e₀ = G.edgeLen e₀ := by rw [hτ]; ring
    have harg2 : (2 * (t / G.edgeLen e) - (1 - τ.1)) / (1 + τ.1) * G.edgeLen e = 0 := by
      rw [hτ]; ring_nf
    rw [harg1, harg2, G.edgeMap_edgeLen, G.edgeMap_zero, hs]
  · have h1 : Continuous fun τ : unitInterval ↦
        G.edgeMap e (2 * (t / G.edgeLen e) / (1 + τ.1) * G.edgeLen e) := by
      refine (G.continuous_edgeMap e).comp (Continuous.mul ?_ continuous_const)
      exact Continuous.div continuous_const (by fun_prop) fun τ ↦ by linarith [τ.2.1]
    have h2 : Continuous fun τ : unitInterval ↦
        G.edgeMap e₀ ((τ.1 + 2 * (1 - t / G.edgeLen e)) * G.edgeLen e₀) :=
      (G.continuous_edgeMap e₀).comp (by fun_prop)
    refine Continuous.if_le h1 h2 continuous_const (by fun_prop) fun τ hτ ↦ ?_
    have hpos : (1 : ℝ) + τ.1 ≠ 0 := by linarith [τ.2.1]
    have harg1 : 2 * (t / G.edgeLen e) / (1 + τ.1) * G.edgeLen e = G.edgeLen e := by
      rw [hτ]; field_simp [hpos]
    have harg2 : (τ.1 + 2 * (1 - t / G.edgeLen e)) * G.edgeLen e₀ = G.edgeLen e₀ := by
      rw [hτ]; ring
    rw [harg1, harg2, G.edgeMap_edgeLen, G.edgeMap_edgeLen, ht]
  · exact continuous_const

private lemma dist_contractEdgeSlideEdge_le (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [Fact G.IsPreconnected] (e₀ e : BEdge) {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hL : ℓ₀ ≤ G.edgeLen e)
    (τ : unitInterval) {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    dist (contractEdgeSlideEdge G e₀ e τ s) (contractEdgeSlideEdge G e₀ e τ t) ≤
      max (3 : ℝ) (3 * G.edgeLen e₀ / ℓ₀) * |t - s| := by
  let L := G.edgeLen e
  let L₀ := G.edgeLen e₀
  let C := max (3 : ℝ) (3 * L₀ / ℓ₀)
  have hLpos : 0 < L := G.edgeLen_pos e
  have hL₀pos : 0 < L₀ := G.edgeLen_pos e₀
  have hC3 : (3 : ℝ) ≤ C := le_max_left _ _
  have hCL₀ : 3 * L₀ ≤ C * L :=
    (div_le_iff₀ hLpos).mp ((div_le_div_of_nonneg_left (by positivity) hℓ₀ hL).trans
      (le_max_right _ _))
  have hCL : 3 * L ≤ C * L := mul_le_mul_of_nonneg_right hC3 hLpos.le
  have hτ0 : 0 ≤ τ.1 := τ.2.1
  have hτ1 : τ.1 ≤ 1 := τ.2.2
  have hu : s / L ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hLpos.le, (div_le_one hLpos).mpr hs.2⟩
  have hv : t / L ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hLpos.le, (div_le_one hLpos).mpr ht.2⟩
  have hscale : C * L * |t / L - s / L| = C * |t - s| := by
    rw [← sub_div, abs_div, abs_of_pos hLpos, mul_assoc, mul_div_cancel₀ _ hLpos.ne']
  by_cases hsrc : G.src e = G.tgt e₀ <;> by_cases htgt : G.tgt e = G.tgt e₀ <;>
    simp only [contractEdgeSlideEdge, hsrc, htgt, ↓reduceIte]
  · refine (piecewise_ite_lipschitz (f := fun u ↦ G.edgeMap e₀ ((τ.1 + 3 * u) * L₀))
      (g := fun u ↦ if u ≤ (2 + τ.1) / 3 then
          G.edgeMap e ((3 * u - (1 - τ.1)) / (1 + 2 * τ.1) * L)
        else G.edgeMap e₀ ((τ.1 + 3 * (1 - u)) * L₀))
      (a := 0) (m := (1 - τ.1) / 3) (b := 1) (K := C * L)
      (by linarith) (by linarith) ?_
      (fun x _ y _ ↦ by
        have hα : |3 * L₀| ≤ C * L := by rw [abs_of_pos (by positivity)]; exact hCL₀
        have heq : ∀ z : ℝ, (τ.1 + 3 * z) * L₀ = (3 * L₀) * z + τ.1 * L₀ := fun _ ↦ by ring
        simp_rw [heq]; exact G.dist_edgeMap_affine_le e₀ hα x y)
      (fun x hx y hy ↦ piecewise_ite_lipschitz
        (f := fun u ↦ G.edgeMap e ((3 * u - (1 - τ.1)) / (1 + 2 * τ.1) * L))
        (g := fun u ↦ G.edgeMap e₀ ((τ.1 + 3 * (1 - u)) * L₀))
        (a := (1 - τ.1) / 3) (m := (2 + τ.1) / 3) (b := 1)
        (K := C * L) (by linarith) (by linarith) ?_
        (fun p _ q _ ↦ by
          have hden : 1 ≤ 1 + 2 * τ.1 := by linarith
          have hα : |3 * L / (1 + 2 * τ.1)| ≤ C * L := by
            rw [abs_of_pos (div_pos (by positivity) (by linarith))]
            exact (div_le_self (by positivity) hden).trans hCL
          have heq : ∀ z : ℝ, (3 * z - (1 - τ.1)) / (1 + 2 * τ.1) * L =
              (3 * L / (1 + 2 * τ.1)) * z + (-(1 - τ.1) / (1 + 2 * τ.1) * L) := fun _ ↦ by ring
          simp_rw [heq]; exact G.dist_edgeMap_affine_le e hα p q)
        (fun p _ q _ ↦ by
          have hα : |-(3 * L₀)| ≤ C * L := by
            rw [abs_neg, abs_of_pos (by positivity)]; exact hCL₀
          have heq : ∀ z : ℝ, (τ.1 + 3 * (1 - z)) * L₀ = -(3 * L₀) * z + (τ.1 + 3) * L₀ :=
            fun _ ↦ by ring
          simp_rw [heq]; exact G.dist_edgeMap_affine_le e₀ hα p q)
        hx hy)
      hu hv).trans_eq hscale
    · simp only [show (1 - τ.1) / 3 ≤ (2 + τ.1) / 3 by linarith, ↓reduceIte]
      rw [show (τ.1 + 3 * ((1 - τ.1) / 3)) * L₀ = L₀ by ring,
        show (3 * ((1 - τ.1) / 3) - (1 - τ.1)) / (1 + 2 * τ.1) * L = 0 by ring_nf,
        G.edgeMap_edgeLen, G.edgeMap_zero, hsrc]
    · have hpos : (1 : ℝ) + 2 * τ.1 ≠ 0 := by linarith
      rw [show (3 * ((2 + τ.1) / 3) - (1 - τ.1)) / (1 + 2 * τ.1) * L = L by
          field_simp [hpos]; ring,
        show (τ.1 + 3 * (1 - (2 + τ.1) / 3)) * L₀ = L₀ by ring,
        G.edgeMap_edgeLen, G.edgeMap_edgeLen, htgt]
  · refine (piecewise_ite_lipschitz (f := fun u ↦ G.edgeMap e₀ ((τ.1 + 2 * u) * L₀))
      (g := fun u ↦ G.edgeMap e ((2 * u - (1 - τ.1)) / (1 + τ.1) * L))
      (a := 0) (m := (1 - τ.1) / 2) (b := 1) (K := C * L)
      (by linarith) (by linarith) ?_
      (fun x _ y _ ↦ by
        have hα : |2 * L₀| ≤ C * L := by rw [abs_of_pos (by positivity)]; linarith
        have heq : ∀ z : ℝ, (τ.1 + 2 * z) * L₀ = (2 * L₀) * z + τ.1 * L₀ := fun _ ↦ by ring
        simp_rw [heq]; exact G.dist_edgeMap_affine_le e₀ hα x y)
      (fun x _ y _ ↦ by
        have hden : 1 ≤ 1 + τ.1 := by linarith
        have hα : |2 * L / (1 + τ.1)| ≤ C * L := by
          rw [abs_of_pos (div_pos (by positivity) (by linarith))]
          exact (div_le_self (by positivity) hden).trans (by linarith)
        have heq : ∀ z : ℝ, (2 * z - (1 - τ.1)) / (1 + τ.1) * L =
            (2 * L / (1 + τ.1)) * z + (-(1 - τ.1) / (1 + τ.1) * L) := fun _ ↦ by ring
        simp_rw [heq]; exact G.dist_edgeMap_affine_le e hα x y)
      hu hv).trans_eq hscale
    rw [show (τ.1 + 2 * ((1 - τ.1) / 2)) * L₀ = L₀ by ring,
      show (2 * ((1 - τ.1) / 2) - (1 - τ.1)) / (1 + τ.1) * L = 0 by ring_nf,
      G.edgeMap_edgeLen, G.edgeMap_zero, hsrc]
  · refine (piecewise_ite_lipschitz (f := fun u ↦ G.edgeMap e (2 * u / (1 + τ.1) * L))
      (g := fun u ↦ G.edgeMap e₀ ((τ.1 + 2 * (1 - u)) * L₀))
      (a := 0) (m := (1 + τ.1) / 2) (b := 1) (K := C * L)
      (by linarith) (by linarith) ?_
      (fun x _ y _ ↦ by
        have hden : 1 ≤ 1 + τ.1 := by linarith
        have hα : |2 * L / (1 + τ.1)| ≤ C * L := by
          rw [abs_of_pos (div_pos (by positivity) (by linarith))]
          exact (div_le_self (by positivity) hden).trans (by linarith)
        have heq : ∀ z : ℝ, 2 * z / (1 + τ.1) * L = (2 * L / (1 + τ.1)) * z + 0 :=
          fun _ ↦ by ring
        simp_rw [heq]; exact G.dist_edgeMap_affine_le e hα x y)
      (fun x _ y _ ↦ by
        have hα : |-(2 * L₀)| ≤ C * L := by
          rw [abs_neg, abs_of_pos (by positivity)]; linarith
        have heq : ∀ z : ℝ, (τ.1 + 2 * (1 - z)) * L₀ = -(2 * L₀) * z + (τ.1 + 2) * L₀ :=
          fun _ ↦ by ring
        simp_rw [heq]; exact G.dist_edgeMap_affine_le e₀ hα x y)
      hu hv).trans_eq hscale
    have hpos : (1 : ℝ) + τ.1 ≠ 0 := by linarith
    rw [show 2 * ((1 + τ.1) / 2) / (1 + τ.1) * L = L by field_simp [hpos],
      show (τ.1 + 2 * (1 - (1 + τ.1) / 2)) * L₀ = L₀ by ring,
      G.edgeMap_edgeLen, G.edgeMap_edgeLen, htgt]
  · exact (G.dist_edgeMap_le e s t).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))

private noncomputable def contractEdgeH1Fun (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (τ : unitInterval) : G.Point → G.Point
  | .vertex v => if v = G.tgt e₀ then G.edgeMap e₀ (τ.1 * G.edgeLen e₀) else .vertex v
  | .edge e t => if e = e₀ then G.edgeMap e₀ (τ.1 * t.1) else contractEdgeSlideEdge G e₀ e τ t.1
  | .ray r _ => r.elim

private lemma contractEdgeH1Fun_edgeMap_self (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) (τ : unitInterval)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e₀)) :
    contractEdgeH1Fun G e₀ τ (G.edgeMap e₀ t) = G.edgeMap e₀ (τ.1 * t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [G.edgeMap_zero, mul_zero, G.edgeMap_zero]; simp [contractEdgeH1Fun, hne]
  · rcases eq_or_lt_of_le ht.2 with rfl | htl
    · rw [G.edgeMap_edgeLen]; simp [contractEdgeH1Fun]
    · rw [G.edgeMap_of_mem_Ioo e₀ ⟨ht0, htl⟩]; simp [contractEdgeH1Fun]

private lemma contractEdgeH1Fun_edgeMap_ne (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) {e : BEdge} (he : e ≠ e₀) (τ : unitInterval)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    contractEdgeH1Fun G e₀ τ (G.edgeMap e t) = contractEdgeSlideEdge G e₀ e τ t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [G.edgeMap_zero, contractEdgeSlideEdge_zero]; rfl
  · rcases eq_or_lt_of_le ht.2 with rfl | htl
    · rw [G.edgeMap_edgeLen, contractEdgeSlideEdge_edgeLen]; rfl
    · rw [G.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩]; simp [contractEdgeH1Fun, he]

private lemma contractEdgeH1Fun_one (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (x : G.Point) :
    contractEdgeH1Fun G e₀ 1 x = x := by
  cases x with
  | vertex v =>
    dsimp only [contractEdgeH1Fun]
    split_ifs with hv
    · rw [hv, show (1 : unitInterval).1 = 1 from rfl, one_mul, G.edgeMap_edgeLen]
    · rfl
  | edge e t =>
    dsimp only [contractEdgeH1Fun]
    split_ifs with he
    · subst he; rw [show (1 : unitInterval).1 = 1 from rfl, one_mul, G.edgeMap_coe_Ioo]
    · rw [contractEdgeSlideEdge_one G e₀ e ⟨t.2.1.le, t.2.2.le⟩, G.edgeMap_coe_Ioo]
  | ray r _ => exact r.elim

private lemma continuous_contractEdgeH1Fun_fst (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) [Fact G.IsPreconnected] (x : G.Point) :
    Continuous fun τ : unitInterval ↦ contractEdgeH1Fun G e₀ τ x := by
  cases x with
  | vertex v =>
    dsimp only [contractEdgeH1Fun]
    split_ifs
    · exact (G.continuous_edgeMap e₀).comp (continuous_subtype_val.mul continuous_const)
    · exact continuous_const
  | edge e t =>
    dsimp only [contractEdgeH1Fun]
    split_ifs
    · exact (G.continuous_edgeMap e₀).comp (continuous_subtype_val.mul continuous_const)
    · exact continuous_contractEdgeSlideEdge_fst G e₀ e t.1
  | ray r _ => exact r.elim

private lemma dist_contractEdgeH1Fun_le (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected]
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hbound : ∀ e, ℓ₀ ≤ G.edgeLen e)
    (τ : unitInterval) (x y : G.Point) :
    dist (contractEdgeH1Fun G e₀ τ x) (contractEdgeH1Fun G e₀ τ y) ≤
      max (3 : ℝ) (3 * G.edgeLen e₀ / ℓ₀) * dist x y := by
  have hCpos : 0 < max (3 : ℝ) (3 * G.edgeLen e₀ / ℓ₀) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine dist_map_le_mul_of_edge_lipschitz hCpos (contractEdgeH1Fun G e₀ τ)
    (fun e s hs t ht ↦ ?_) x y
  by_cases he : e = e₀
  · rcases he with rfl
    rw [contractEdgeH1Fun_edgeMap_self G e hne τ hs, contractEdgeH1Fun_edgeMap_self G e hne τ ht]
    refine (G.dist_edgeMap_le e _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg τ.2.1]
    exact mul_le_mul_of_nonneg_right
      (τ.2.2.trans (by linarith [le_max_left (3 : ℝ) (3 * G.edgeLen e / ℓ₀)])) (abs_nonneg _)
  · rw [contractEdgeH1Fun_edgeMap_ne G e₀ he τ hs, contractEdgeH1Fun_edgeMap_ne G e₀ he τ ht]
    exact dist_contractEdgeSlideEdge_le G e₀ e hℓ₀ (hbound e) τ hs ht

private lemma continuous_contractEdgeH1Fun (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected]
    [Fact G.HasPosInfEdgeLen] :
    Continuous fun p : unitInterval × G.Point ↦ contractEdgeH1Fun G e₀ p.1 p.2 := by
  obtain ⟨ℓ₀, hℓ₀, hbound⟩ := Fact.out (p := G.HasPosInfEdgeLen)
  exact continuous_of_lipschitz_snd_continuous_fst
    (le_trans (by norm_num) (le_max_left (3 : ℝ) (3 * G.edgeLen e₀ / ℓ₀)))
    (fun τ x y ↦ dist_contractEdgeH1Fun_le G e₀ hne hℓ₀ hbound τ x y)
    (fun x ↦ continuous_contractEdgeH1Fun_fst G e₀ x)

private def contractEdgeLiftPt (G : MetricGraph V BEdge Empty) [DecidableEq V] (e₀ : BEdge)
    (hne : G.src e₀ ≠ G.tgt e₀) : (contractEdge G e₀ hne).Point → G.Point
  | .vertex w => .vertex w.1
  | .edge e t => .edge e.1 t
  | .ray r _ => r.elim

private lemma contractEdgeInvFun_edgeMap (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀)
    (e : {e : BEdge // e ≠ e₀}) {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e.1)) :
    contractEdgeH1Fun G e₀ 0 (contractEdgeLiftPt G e₀ hne ((contractEdge G e₀ hne).edgeMap e t)) =
      contractEdgeSlideEdge G e₀ e.1 0 t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [(contractEdge G e₀ hne).edgeMap_zero e, contractEdgeSlideEdge_zero]
    dsimp only [contractEdgeLiftPt, contractEdge_src]
    by_cases hs : G.src e.1 = G.tgt e₀
    · simp [hs, contractEdgeH1Fun, hne]
    · simp [hs, contractEdgeH1Fun]
  · rcases eq_or_lt_of_le ht.2 with rfl | htl
    · rw [← contractEdge_edgeLen G e₀ hne e, (contractEdge G e₀ hne).edgeMap_edgeLen e,
        contractEdge_edgeLen, contractEdgeSlideEdge_edgeLen]
      dsimp only [contractEdgeLiftPt, contractEdge_tgt]
      by_cases ht' : G.tgt e.1 = G.tgt e₀
      · simp [ht', contractEdgeH1Fun, hne]
      · simp [ht', contractEdgeH1Fun]
    · rw [(contractEdge G e₀ hne).edgeMap_of_mem_Ioo e ⟨ht0, htl⟩]
      simp [contractEdgeLiftPt, contractEdgeH1Fun, e.2]

private lemma contractEdgeH2Fun_edgeMap (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) (τ : unitInterval)
    (e : {e : BEdge // e ≠ e₀}) {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e.1)) :
    contractEdgeFun G e₀ hne
        (contractEdgeH1Fun G e₀ τ
          (contractEdgeLiftPt G e₀ hne ((contractEdge G e₀ hne).edgeMap e t))) =
      contractEdgeFun G e₀ hne (contractEdgeSlideEdge G e₀ e.1 τ t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [(contractEdge G e₀ hne).edgeMap_zero e, contractEdgeSlideEdge_zero]
    dsimp only [contractEdgeLiftPt, contractEdge_src]
    by_cases hs : G.src e.1 = G.tgt e₀
    · simp only [hs, contractVertex_tgt, ↓reduceIte, contractEdgeFun_edgeMap_self]
      simp [contractEdgeH1Fun, hne, contractEdgeFun]
    · simp [hs, contractEdgeH1Fun]
  · rcases eq_or_lt_of_le ht.2 with rfl | htl
    · rw [← contractEdge_edgeLen G e₀ hne e, (contractEdge G e₀ hne).edgeMap_edgeLen e,
        contractEdge_edgeLen, contractEdgeSlideEdge_edgeLen]
      dsimp only [contractEdgeLiftPt, contractEdge_tgt]
      by_cases ht' : G.tgt e.1 = G.tgt e₀
      · simp only [ht', contractVertex_tgt, ↓reduceIte, contractEdgeFun_edgeMap_self]
        simp [contractEdgeH1Fun, hne, contractEdgeFun]
      · simp [ht', contractEdgeH1Fun]
    · rw [(contractEdge G e₀ hne).edgeMap_of_mem_Ioo e ⟨ht0, htl⟩]
      simp [contractEdgeLiftPt, contractEdgeH1Fun, e.2]

/-- Continuous homotopy inverse `(contractEdge G e₀ hne).Point → G.Point` of `contractEdgeMap`,
prepending `e₀` and/or appending `e₀.reverse` on edges incident to `G.tgt e₀`. -/
noncomputable def contractEdgeInv (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected]
    [Fact G.HasPosInfEdgeLen] : C((contractEdge G e₀ hne).Point, G.Point) where
  toFun y := contractEdgeH1Fun G e₀ 0 (contractEdgeLiftPt G e₀ hne y)
  continuous_toFun := by
    obtain ⟨ℓ₀, hℓ₀, hbound⟩ := Fact.out (p := G.HasPosInfEdgeLen)
    let C := max (3 : ℝ) (3 * G.edgeLen e₀ / ℓ₀)
    have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hCpos.le⟩) fun x y ↦ ?_).continuous
    exact dist_map_le_mul_of_edge_lipschitz hCpos
      (fun z ↦ contractEdgeH1Fun G e₀ 0 (contractEdgeLiftPt G e₀ hne z))
      (fun e s hs t ht ↦ by
        rw [contractEdgeInvFun_edgeMap G e₀ hne e hs, contractEdgeInvFun_edgeMap G e₀ hne e ht]
        exact dist_contractEdgeSlideEdge_le G e₀ e.1 hℓ₀ (hbound e.1) 0 hs ht) x y

@[simp, grind =] lemma contractEdgeInv_vertex (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected]
    [Fact G.HasPosInfEdgeLen] (w : {v : V // v ≠ G.tgt e₀}) :
    contractEdgeInv G e₀ hne (.vertex w) = .vertex w.1 := by
  simp [contractEdgeInv, contractEdgeLiftPt, contractEdgeH1Fun, w.2]

/-- Explicit homotopy equivalence `G.Point ≃ₕ (contractEdge G e₀ hne).Point` obtained by
contracting a non-loop bounded edge `e₀` on a walk-preconnected rayless metric graph with positive
infimal edge length. -/
noncomputable def contractEdgeHomotopyEquiv (G : MetricGraph V BEdge Empty) [DecidableEq V]
    [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀) [Fact G.IsPreconnected]
    [Fact G.HasPosInfEdgeLen] : G.Point ≃ₕ (contractEdge G e₀ hne).Point where
  toFun := contractEdgeMap G e₀ hne
  invFun := contractEdgeInv G e₀ hne
  left_inv := ⟨{
    toFun p := contractEdgeH1Fun G e₀ p.1 p.2
    continuous_toFun := continuous_contractEdgeH1Fun G e₀ hne
    map_zero_left x := by
      change contractEdgeH1Fun G e₀ 0 x =
        contractEdgeH1Fun G e₀ 0 (contractEdgeLiftPt G e₀ hne (contractEdgeFun G e₀ hne x))
      cases x with
      | vertex v =>
        by_cases hv : v = G.tgt e₀
        · subst hv; simp [contractEdgeH1Fun, contractEdgeFun, contractEdgeLiftPt, hne]
        · simp [contractEdgeH1Fun, contractEdgeFun, contractEdgeLiftPt, hv]
      | edge e t =>
        by_cases he : e = e₀
        · subst he; simp [contractEdgeH1Fun, contractEdgeFun, contractEdgeLiftPt, hne]
        · simp [contractEdgeH1Fun, contractEdgeFun, contractEdgeLiftPt, he]
      | ray r _ => exact r.elim
    map_one_left x := contractEdgeH1Fun_one G e₀ x }⟩
  right_inv := ⟨{
    toFun p :=
      contractEdgeFun G e₀ hne (contractEdgeH1Fun G e₀ p.1 (contractEdgeLiftPt G e₀ hne p.2))
    continuous_toFun := by
      obtain ⟨ℓ₀, hℓ₀, hbound⟩ := Fact.out (p := G.HasPosInfEdgeLen)
      let C := max (3 : ℝ) (3 * G.edgeLen e₀ / ℓ₀)
      have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      refine continuous_of_lipschitz_snd_continuous_fst hCpos.le (fun τ x y ↦ ?_) (fun y ↦ ?_)
      · exact dist_map_le_mul_of_edge_lipschitz hCpos
          (fun z ↦
            contractEdgeFun G e₀ hne (contractEdgeH1Fun G e₀ τ (contractEdgeLiftPt G e₀ hne z)))
          (fun e s hs t ht ↦ by
            rw [contractEdgeH2Fun_edgeMap G e₀ hne τ e hs,
              contractEdgeH2Fun_edgeMap G e₀ hne τ e ht]
            exact (dist_contractEdgeFun_le G e₀ hne _ _).trans
              (dist_contractEdgeSlideEdge_le G e₀ e.1 hℓ₀ (hbound e.1) τ hs ht)) x y
      · exact (contractEdgeMap G e₀ hne).continuous.comp
          (continuous_contractEdgeH1Fun_fst G e₀ (contractEdgeLiftPt G e₀ hne y))
    map_zero_left _ := rfl
    map_one_left y := by
      change contractEdgeFun G e₀ hne (contractEdgeH1Fun G e₀ 1 (contractEdgeLiftPt G e₀ hne y)) = y
      rw [contractEdgeH1Fun_one]
      cases y with
      | vertex w => simp [contractEdgeLiftPt, contractEdgeFun]
      | edge e t => simp [contractEdgeLiftPt, contractEdgeFun, e.2]
      | ray r _ => exact r.elim }⟩

@[simp, grind =] lemma contractEdgeHomotopyEquiv_toFun (G : MetricGraph V BEdge Empty)
    [DecidableEq V] [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀)
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen] :
    (contractEdgeHomotopyEquiv G e₀ hne).toFun = contractEdgeMap G e₀ hne := (rfl)

@[simp, grind =] lemma contractEdgeHomotopyEquiv_invFun (G : MetricGraph V BEdge Empty)
    [DecidableEq V] [DecidableEq BEdge] (e₀ : BEdge) (hne : G.src e₀ ≠ G.tgt e₀)
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen] :
    (contractEdgeHomotopyEquiv G e₀ hne).invFun = contractEdgeInv G e₀ hne := (rfl)

end EdgeContraction

/-! ### 3. One-vertex bouquet homeomorphism to a wedge sum of circles -/

section BouquetHomeomorph

variable {V BEdge : Type*}

private noncomputable def bouquetEdgeLoop (G : MetricGraph V BEdge Empty) [Subsingleton V]
    [Fact G.IsConnected] (v₀ : V) (e : BEdge) : Path (Point.vertex v₀ : G.Point) (.vertex v₀) where
  toFun t := G.edgeMap e (t.1 * G.edgeLen e)
  continuous_toFun := (G.continuous_edgeMap e).comp (continuous_subtype_val.mul continuous_const)
  source' := by simp [Subsingleton.elim (G.src e) v₀]
  target' := by simp [Subsingleton.elim (G.tgt e) v₀]

private noncomputable def wedgeToBouquetMap (G : MetricGraph V BEdge Empty) [Nonempty V]
    [Subsingleton V] [Fact G.IsConnected] :
    C(TauCeti.WedgeSum (fun _ : BEdge ↦ (1 : Circle)), G.Point) :=
  let v₀ : V := Classical.arbitrary V
  TauCeti.WedgeSum.lift (fun e ↦ (bouquetEdgeLoop G v₀ e).toCircle) (.vertex v₀)
    (fun e ↦ (bouquetEdgeLoop G v₀ e).toCircle_one)

private noncomputable def bouquetToWedgeFun (G : MetricGraph V BEdge Empty) :
    G.Point → TauCeti.WedgeSum (fun _ : BEdge ↦ (1 : Circle))
  | .vertex _ => TauCeti.WedgeSum.base _
  | .edge e t => TauCeti.WedgeSum.incl _ e (Circle.exp (2 * Real.pi * t.1 / G.edgeLen e))
  | .ray r _ => r.elim

private lemma compactSpace_wedgeCircles [Finite BEdge] :
    CompactSpace (TauCeti.WedgeSum fun _ : BEdge ↦ (1 : Circle)) := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (TauCeti.WedgeSum fun _ : BEdge ↦ (1 : Circle))) =
      {TauCeti.WedgeSum.base _} ∪ ⋃ e : BEdge, Set.range (TauCeti.WedgeSum.incl _ e) := by
    ext w
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_range, true_iff]
    induction w using TauCeti.WedgeSum.ind with
    | base => exact Or.inl rfl
    | incl e z => exact Or.inr ⟨e, z, rfl⟩
  rw [huniv]
  exact isCompact_singleton.union
    (isCompact_iUnion fun e ↦ isCompact_range (TauCeti.WedgeSum.incl _ e).continuous)

private noncomputable def wedgeCirclesEquivBouquet (G : MetricGraph V BEdge Empty) [Nonempty V]
    [Subsingleton V] [Fact G.IsConnected] :
    TauCeti.WedgeSum (fun _ : BEdge ↦ (1 : Circle)) ≃ G.Point where
  toFun := wedgeToBouquetMap G
  invFun := bouquetToWedgeFun G
  left_inv w := by
    induction w using TauCeti.WedgeSum.ind with
    | base => simp [wedgeToBouquetMap, bouquetToWedgeFun]
    | incl e z =>
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
      simp only [wedgeToBouquetMap, TauCeti.WedgeSum.lift_incl, Path.toCircle_unitToCircle]
      change bouquetToWedgeFun G (G.edgeMap e (t.1 * G.edgeLen e)) = _
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · have h0 : t = 0 := Subtype.ext ht0.symm
        subst h0; simp [bouquetToWedgeFun]
      · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · have h1 : t = 1 := Subtype.ext ht1
          subst h1; simp [bouquetToWedgeFun]
        · have hL : 0 < G.edgeLen e := G.edgeLen_pos e
          have hmem : t.1 * G.edgeLen e ∈ Set.Ioo 0 (G.edgeLen e) :=
            ⟨mul_pos ht0 hL, (mul_lt_iff_lt_one_left hL).mpr ht1⟩
          rw [G.edgeMap_of_mem_Ioo e hmem]
          simp only [bouquetToWedgeFun, TauCeti.unitToCircle_apply]
          congr 2
          field_simp [hL.ne']
  right_inv x := by
    cases x with
    | vertex v =>
      simp only [bouquetToWedgeFun, wedgeToBouquetMap, TauCeti.WedgeSum.lift_base]
      rw [Subsingleton.elim (Classical.arbitrary V) v]
    | edge e s =>
      have hL : 0 < G.edgeLen e := G.edgeLen_pos e
      let t : unitInterval := ⟨s.1 / G.edgeLen e, div_nonneg s.2.1.le hL.le,
        (div_le_one hL).mpr s.2.2.le⟩
      have hexp : Circle.exp (2 * Real.pi * s.1 / G.edgeLen e) = TauCeti.unitToCircle t := by
        rw [TauCeti.unitToCircle_apply, mul_div_assoc]
      simp only [bouquetToWedgeFun, hexp, wedgeToBouquetMap, TauCeti.WedgeSum.lift_incl,
        Path.toCircle_unitToCircle]
      change G.edgeMap e (s.1 / G.edgeLen e * G.edgeLen e) = .edge e s
      rw [div_mul_cancel₀ _ hL.ne', G.edgeMap_coe_Ioo]
    | ray r _ => exact r.elim

/-- Canonical homeomorphism `G.Point ≃ₜ TauCeti.WedgeSum (fun _ : BEdge ↦ (1 : Circle))` for every
one-vertex rayless metric multigraph with finitely many bounded edges. -/
noncomputable def bouquetHomeomorphWedgeCircles (G : MetricGraph V BEdge Empty) [Finite BEdge]
    [Nonempty V] [Subsingleton V] [Fact G.IsConnected] :
    G.Point ≃ₜ TauCeti.WedgeSum (fun _ : BEdge ↦ (1 : Circle)) :=
  have := compactSpace_wedgeCircles (BEdge := BEdge)
  (Continuous.homeoOfEquivCompactToT2 (f := wedgeCirclesEquivBouquet G)
    (wedgeToBouquetMap G).continuous).symm

/-- Continuous bijection `G.Point → TauCeti.WedgeSum (fun _ : BEdge ↦ (1 : Circle))` sending the
unique vertex to `base _` and `.edge e t` to `incl _ e (Circle.exp (2π t / ℓ_e))`. -/
noncomputable def bouquetToWedge (G : MetricGraph V BEdge Empty) [Finite BEdge] [Nonempty V]
    [Subsingleton V] [Fact G.IsConnected] :
    C(G.Point, TauCeti.WedgeSum (fun _ : BEdge ↦ (1 : Circle))) :=
  ⟨bouquetHomeomorphWedgeCircles G, (bouquetHomeomorphWedgeCircles G).continuous⟩

/-- Definitional unfolding of `bouquetToWedge`. -/
lemma bouquetToWedge_def (G : MetricGraph V BEdge Empty) [Finite BEdge] [Nonempty V]
    [Subsingleton V] [Fact G.IsConnected] :
    bouquetToWedge G =
      ⟨bouquetHomeomorphWedgeCircles G, (bouquetHomeomorphWedgeCircles G).continuous⟩ := (rfl)

@[simp, grind =] lemma bouquetHomeomorphWedgeCircles_vertex (G : MetricGraph V BEdge Empty)
    [Finite BEdge] [Nonempty V] [Subsingleton V] [Fact G.IsConnected] (v : V) :
    bouquetHomeomorphWedgeCircles G (.vertex v) = TauCeti.WedgeSum.base _ := (rfl)

@[simp, grind =] lemma bouquetHomeomorphWedgeCircles_edge (G : MetricGraph V BEdge Empty)
    [Finite BEdge] [Nonempty V] [Subsingleton V] [Fact G.IsConnected] (e : BEdge)
    (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    bouquetHomeomorphWedgeCircles G (.edge e t) =
      TauCeti.WedgeSum.incl _ e (Circle.exp (2 * Real.pi * t.1 / G.edgeLen e)) := (rfl)

@[simp, grind =] lemma bouquetToWedge_vertex (G : MetricGraph V BEdge Empty) [Finite BEdge]
    [Nonempty V] [Subsingleton V] [Fact G.IsConnected] (v : V) :
    bouquetToWedge G (.vertex v) = TauCeti.WedgeSum.base _ := (rfl)

@[simp, grind =] lemma bouquetToWedge_edge (G : MetricGraph V BEdge Empty) [Finite BEdge]
    [Nonempty V] [Subsingleton V] [Fact G.IsConnected] (e : BEdge)
    (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    bouquetToWedge G (.edge e t) =
      TauCeti.WedgeSum.incl _ e (Circle.exp (2 * Real.pi * t.1 / G.edgeLen e)) := (rfl)

/-- The inverse of `bouquetHomeomorphWedgeCircles` sends `TauCeti.WedgeSum.base _` to the unique
vertex of `G`. -/
theorem bouquetHomeomorphWedgeCircles_symm_base (G : MetricGraph V BEdge Empty) [Finite BEdge]
    [Nonempty V] [Subsingleton V] [Fact G.IsConnected] (v : V) :
    (bouquetHomeomorphWedgeCircles G).symm (TauCeti.WedgeSum.base _) = .vertex v := by
  exact (bouquetHomeomorphWedgeCircles G).injective (by simp)

private noncomputable def wedgeCirclesCongr {ι₁ ι₂ : Type*} (eIdx : ι₁ ≃ ι₂) :
    TauCeti.WedgeSum (fun _ : ι₁ ↦ (1 : Circle)) ≃ₜ
      TauCeti.WedgeSum (fun _ : ι₂ ↦ (1 : Circle)) :=
  let fwd : C(TauCeti.WedgeSum (fun _ : ι₁ ↦ (1 : Circle)),
      TauCeti.WedgeSum (fun _ : ι₂ ↦ (1 : Circle))) :=
    TauCeti.WedgeSum.lift (fun i ↦ TauCeti.WedgeSum.incl (fun _ : ι₂ ↦ (1 : Circle)) (eIdx i))
      (TauCeti.WedgeSum.base (fun _ : ι₂ ↦ (1 : Circle)))
      (fun i ↦ TauCeti.WedgeSum.incl_apply_self (x := fun _ : ι₂ ↦ (1 : Circle)) (eIdx i))
  let bwd : C(TauCeti.WedgeSum (fun _ : ι₂ ↦ (1 : Circle)),
      TauCeti.WedgeSum (fun _ : ι₁ ↦ (1 : Circle))) :=
    TauCeti.WedgeSum.lift (fun j ↦ TauCeti.WedgeSum.incl (fun _ : ι₁ ↦ (1 : Circle)) (eIdx.symm j))
      (TauCeti.WedgeSum.base (fun _ : ι₁ ↦ (1 : Circle)))
      (fun j ↦ TauCeti.WedgeSum.incl_apply_self (x := fun _ : ι₁ ↦ (1 : Circle)) (eIdx.symm j))
  { toFun := fwd
    invFun := bwd
    left_inv w := by
      induction w using TauCeti.WedgeSum.ind with
      | base => simp [fwd, bwd]
      | incl i z => simp [fwd, bwd]
    right_inv w := by
      induction w using TauCeti.WedgeSum.ind with
      | base => simp [fwd, bwd]
      | incl j z => simp [fwd, bwd]
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

end BouquetHomeomorph

/-! ### 4. Fundamental group of finite connected rayless metric graphs -/

section FundamentalGroupFree

/-- Any connected finite-vertex metric multigraph with more than one vertex has a non-loop bounded
edge. -/
theorem exists_nonloop_edge_of_one_lt_card {V BEdge Ray : Type*} [Fintype V]
    (G : MetricGraph V BEdge Ray) (hG : G.IsConnected) (hcard : 1 < Fintype.card V) :
    ∃ e : BEdge, G.src e ≠ G.tgt e := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hcard
  obtain ⟨p⟩ := hG.isPreconnected u v
  induction p with
  | nil w => exact absurd rfl huv
  | consFwd e hs ht q ih =>
    by_cases h : G.src e = G.tgt e
    · exact ih (by rwa [← ht, ← h, hs])
    · exact ⟨e, h⟩
  | consBwd e ht hs q ih =>
    by_cases h : G.src e = G.tgt e
    · exact ih (by rwa [← hs, h, ht])
    · exact ⟨e, h⟩

private lemma exists_homotopyEquiv_wedgeCircles_aux.{u, v} :
    ∀ (n : ℕ) {V : Type u} {BEdge : Type v} [Fintype V] [Fintype BEdge]
      (G : MetricGraph V BEdge Empty) [Fact G.IsConnected],
      Fintype.card V = n →
      Nonempty (G.Point ≃ₕ TauCeti.WedgeSum (fun _ : Fin G.bettiNumber ↦ (1 : Circle))) := by
  intro n
  induction n with
  | zero =>
    intro V BEdge _ _ G _ hcard
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr (Fact.out : G.IsConnected).nonempty
    omega
  | succ k ih =>
    intro V BEdge _ _ G _ hcard
    by_cases hk : k = 0
    · subst hk
      have : Nonempty V := (Fact.out : G.IsConnected).nonempty
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hbetti : Fintype.card BEdge = G.bettiNumber := by
        rw [bettiNumber_def, hcard]; omega
      let eIdx : BEdge ≃ Fin G.bettiNumber := (Fintype.equivFin BEdge).trans (finCongr hbetti)
      exact ⟨((bouquetHomeomorphWedgeCircles G).trans (wedgeCirclesCongr eIdx)).toHomotopyEquiv⟩
    · classical
      obtain ⟨e₀, hne⟩ := exists_nonloop_edge_of_one_lt_card G Fact.out (by omega)
      let G' := contractEdge G e₀ hne
      have hcard' : Fintype.card {v : V // v ≠ G.tgt e₀} = k := by
        have := card_vertex_contractEdge G e₀; omega
      obtain ⟨e₂⟩ := ih G' hcard'
      have e₁ : G.Point ≃ₕ G'.Point := contractEdgeHomotopyEquiv G e₀ hne
      have hbetti : G'.bettiNumber = G.bettiNumber := bettiNumber_contractEdge G e₀ hne
      exact ⟨(e₁.trans e₂).trans (wedgeCirclesCongr (finCongr hbetti)).toHomotopyEquiv⟩

/-- Every finite connected rayless metric multigraph `G` is homotopy equivalent to a wedge sum of
`G.bettiNumber` circles. -/
theorem exists_homotopyEquiv_wedgeCircles {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsConnected] :
    Nonempty (G.Point ≃ₕ TauCeti.WedgeSum (fun _ : Fin G.bettiNumber ↦ (1 : Circle))) :=
  exists_homotopyEquiv_wedgeCircles_aux (Fintype.card V) G rfl

/-- The fundamental group of any finite connected rayless metric multigraph `G` at any vertex `v₀`
is isomorphic to the free group `FreeGroup (Fin G.bettiNumber)`. -/
theorem exists_fundamentalGroupMulEquiv_freeGroup {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsConnected] (v₀ : V) :
    Nonempty (FundamentalGroup G.Point (.vertex v₀) ≃* FreeGroup (Fin G.bettiNumber)) := by
  obtain ⟨e⟩ := exists_homotopyEquiv_wedgeCircles G
  have : PathConnectedSpace G.Point := pathConnectedSpace_point_of_isConnected G
  obtain ⟨φ⟩ := e.nonempty_fundamentalGroupMulEquiv (.vertex v₀) (TauCeti.WedgeSum.base _)
  exact ⟨φ.trans (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv (Fin G.bettiNumber))⟩

end FundamentalGroupFree

/-! ### 5. Outer automorphism induced by a self-homotopy equivalence -/

section SelfHomotopyEquivOutAut

variable {X : Type*} [TopologicalSpace X]

/-- Automorphism of `FundamentalGroup X x₀` induced by a self-homotopy equivalence `e : X ≃ₕ X`
together with a basepoint-return path `γ : Path (e x₀) x₀`. -/
@[expose] noncomputable def homotopyEquivMulAut (e : X ≃ₕ X) (x₀ : X) (γ : Path (e x₀) x₀) :
    MulAut (FundamentalGroup X x₀) :=
  (e.fundamentalGroupMulEquiv x₀).trans (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)

/-- Definitional unfolding of `homotopyEquivMulAut`. -/
lemma homotopyEquivMulAut_def (e : X ≃ₕ X) (x₀ : X) (γ : Path (e x₀) x₀) :
    homotopyEquivMulAut e x₀ γ =
      (e.fundamentalGroupMulEquiv x₀).trans (FundamentalGroup.fundamentalGroupMulEquivOfPath γ) :=
  rfl

@[simp, grind =] lemma homotopyEquivMulAut_apply (e : X ≃ₕ X) (x₀ : X) (γ : Path (e x₀) x₀)
    (a : FundamentalGroup X x₀) :
    homotopyEquivMulAut e x₀ γ a =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (e.fundamentalGroupMulEquiv x₀ a) := rfl

/-- Canonical outer automorphism in `MulAut.OutAut (FundamentalGroup X x₀)` induced by a
self-homotopy equivalence `e : X ≃ₕ X` on a path-connected space `X`. -/
@[expose] noncomputable def homotopyEquivOutAut [PathConnectedSpace X] (e : X ≃ₕ X) (x₀ : X) :
    MulAut.OutAut (FundamentalGroup X x₀) :=
  MulAut.outAutMk _ (homotopyEquivMulAut e x₀ (PathConnectedSpace.somePath (e x₀) x₀))

/-- Definitional unfolding of `homotopyEquivOutAut`. -/
lemma homotopyEquivOutAut_def [PathConnectedSpace X] (e : X ≃ₕ X) (x₀ : X) :
    homotopyEquivOutAut e x₀ =
      MulAut.outAutMk _ (homotopyEquivMulAut e x₀ (PathConnectedSpace.somePath (e x₀) x₀)) := rfl

/-- The outer automorphism `homotopyEquivOutAut e x₀` is independent of the choice of return path
`γ : Path (e x₀) x₀`. -/
theorem homotopyEquivOutAut_eq_outAutMk_of_path [PathConnectedSpace X] (e : X ≃ₕ X) (x₀ : X)
    (γ : Path (e x₀) x₀) :
    homotopyEquivOutAut e x₀ = MulAut.outAutMk _ (homotopyEquivMulAut e x₀ γ) := by
  rw [homotopyEquivOutAut_def, MulAut.outAutMk_eq_iff]
  let γ₀ := PathConnectedSpace.somePath (e x₀) x₀
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₀.symm.trans γ)), fun a ↦ ?_⟩
  have h := MulEquiv.congr_fun
    (FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj (γ₀.symm.trans γ))
    (homotopyEquivMulAut e x₀ γ₀ a)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm,
    MulEquiv.trans_apply, MulAut.conj_apply] at h
  have hcancel :
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ₀).symm (homotopyEquivMulAut e x₀ γ₀ a) =
        e.fundamentalGroupMulEquiv x₀ a := by
    rw [homotopyEquivMulAut_apply, MulEquiv.symm_apply_apply]
  rw [hcancel] at h
  rw [homotopyEquivMulAut_apply]
  exact h

/-- The identity self-homotopy equivalence induces the trivial outer automorphism `1`. -/
@[simp, grind =] theorem homotopyEquivOutAut_refl [PathConnectedSpace X] (x₀ : X) :
    homotopyEquivOutAut (ContinuousMap.HomotopyEquiv.refl X) x₀ = 1 := by
  rw [homotopyEquivOutAut_eq_outAutMk_of_path _ x₀ (Path.refl x₀)]
  have h : homotopyEquivMulAut (ContinuousMap.HomotopyEquiv.refl X) x₀ (Path.refl x₀) = 1 := by
    refine MulEquiv.ext fun a ↦ ?_
    have h1 : (ContinuousMap.HomotopyEquiv.refl X).fundamentalGroupMulEquiv x₀ a = a :=
      MulEquiv.congr_fun (ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_refl x₀) a
    have h2 : FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x₀) a = a :=
      MulEquiv.congr_fun (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl x₀) a
    exact (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x₀)) h1).trans h2
  rw [h, map_one]

/-- Outer automorphism in `MulAut.OutAut (FreeGroup (Fin r))` induced by a self-homotopy
equivalence `e : G.Point ≃ₕ G.Point` of a connected metric graph `G` equipped with a marking
`μ : FundamentalGroup G.Point (.vertex v₀) ≃* FreeGroup (Fin r)`. -/
@[expose] noncomputable def homotopyEquivFreeGroupOutAut {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] (v₀ : V) {r : ℕ}
    (μ : FundamentalGroup G.Point (.vertex v₀) ≃* FreeGroup (Fin r))
    (e : G.Point ≃ₕ G.Point) : MulAut.OutAut (FreeGroup (Fin r)) :=
  have := pathConnectedSpace_point_of_isConnected G
  MulAut.OutAut.congr μ (homotopyEquivOutAut e (.vertex v₀))

/-- Definitional unfolding of `homotopyEquivFreeGroupOutAut`. -/
lemma homotopyEquivFreeGroupOutAut_def {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsConnected] (v₀ : V) {r : ℕ}
    (μ : FundamentalGroup G.Point (.vertex v₀) ≃* FreeGroup (Fin r))
    (e : G.Point ≃ₕ G.Point) :
    homotopyEquivFreeGroupOutAut G v₀ μ e =
      have := pathConnectedSpace_point_of_isConnected G
      MulAut.OutAut.congr μ (homotopyEquivOutAut e (.vertex v₀)) := rfl

@[simp, grind =] theorem homotopyEquivFreeGroupOutAut_refl {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] (v₀ : V) {r : ℕ}
    (μ : FundamentalGroup G.Point (.vertex v₀) ≃* FreeGroup (Fin r)) :
    homotopyEquivFreeGroupOutAut G v₀ μ (ContinuousMap.HomotopyEquiv.refl G.Point) = 1 := by
  have := pathConnectedSpace_point_of_isConnected G
  change MulAut.OutAut.congr μ (homotopyEquivOutAut (ContinuousMap.HomotopyEquiv.refl G.Point)
    (.vertex v₀)) = 1
  rw [homotopyEquivOutAut_refl, map_one]

end SelfHomotopyEquivOutAut

/-! ### 6. Nontrivial witnesses -/

section Witnesses

/-- Nontrivial witness: the fundamental group of the unit circle graph `cycleGraph 1 one_pos` is
isomorphic to `FreeGroup (Fin 1)`. -/
theorem exists_fundamentalGroupMulEquiv_cycleGraph :
    Nonempty (FundamentalGroup (cycleGraph 1 one_pos).Point (.vertex ()) ≃* FreeGroup (Fin 1)) := by
  have hbetti : (cycleGraph 1 one_pos).bettiNumber = 1 := by
    rw [bettiNumber_def]; decide
  obtain ⟨φ⟩ := exists_fundamentalGroupMulEquiv_freeGroup (cycleGraph 1 one_pos) ()
  exact ⟨φ.trans (FreeGroup.freeGroupCongr (finCongr hbetti))⟩

/-- Nontrivial witness: the fundamental group of the 2-petal bouquet metric graph is isomorphic to
the non-abelian free group `FreeGroup (Fin 2)`. -/
theorem exists_fundamentalGroupMulEquiv_bouquetGraph_two :
    Nonempty (FundamentalGroup (bouquetGraph 2 (fun _ ↦ 1) (fun _ ↦ one_pos)).Point (.vertex ()) ≃*
      FreeGroup (Fin 2)) := by
  have hbetti : (bouquetGraph 2 (fun _ ↦ 1) (fun _ ↦ one_pos)).bettiNumber = 2 := by
    rw [bettiNumber_def]; decide
  obtain ⟨φ⟩ :=
    exists_fundamentalGroupMulEquiv_freeGroup (bouquetGraph 2 (fun _ ↦ 1) (fun _ ↦ one_pos)) ()
  exact ⟨φ.trans (FreeGroup.freeGroupCongr (finCongr hbetti))⟩

/-- Nontrivial multi-vertex witness: the 2-vertex, 3-edge theta metric graph (requiring edge
contraction) has fundamental group isomorphic to `FreeGroup (Fin 2)`. -/
theorem exists_fundamentalGroupMulEquiv_thetaGraph :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Fact G.IsConnected),
      G.bettiNumber = 2 ∧
        Nonempty (FundamentalGroup G.Point (.vertex false) ≃* FreeGroup (Fin 2)) := by
  let G : MetricGraph Bool (Fin 3) Empty :=
    ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ one_pos) Empty.elim
  have hconn : G.IsConnected := ⟨⟨false⟩, fun u v ↦ by
    cases u <;> cases v
    exacts [⟨.nil false⟩, ⟨.consFwd 0 rfl rfl (.nil true)⟩,
      ⟨.consBwd 0 rfl rfl (.nil false)⟩, ⟨.nil true⟩]⟩
  have hfact : Fact G.IsConnected := ⟨hconn⟩
  have hbetti : G.bettiNumber = 2 := by rw [bettiNumber_def]; decide
  obtain ⟨φ⟩ := exists_fundamentalGroupMulEquiv_freeGroup G false
  exact ⟨G, hfact, hbetti, ⟨φ.trans (FreeGroup.freeGroupCongr (finCongr hbetti))⟩⟩

end Witnesses

end MetricGraph
