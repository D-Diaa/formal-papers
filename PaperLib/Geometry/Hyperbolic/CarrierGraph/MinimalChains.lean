module

public import PaperLib.Geometry.Hyperbolic.CarrierGraph.RelativeLength

/-!
# Circle Base Case and Dimension-1 Sharpness for Carrier-Graph Chains

Unconditional base-case example and dimension-$1$ ($m = 0$) sharpness refutation under standard
Lean axioms for bounded-length single-edge chains of geodesic carrier graphs.

## Main results

* `PaperLib.Geometry.Hyperbolic.CarrierGraph.not_exists_singleEdgeChain_circleCarrierGraph_of_lt`

## References

* J. G. Ratcliffe (2006), *Foundations of Hyperbolic Manifolds*, Springer,
  DOI `10.1007/978-0-387-47322-2`.
* M. R. Bridson and A. Haefliger (1999), *Metric Spaces of Non-Positive Curvature*, Springer,
  DOI `10.1007/978-3-662-12494-9`.
-/

public section

open Metric Set TauCeti
open scoped Graph

namespace PaperLib.Geometry.Hyperbolic.CarrierGraph

/-! ### Base Case and Dimension-1 Sharpness (under standard Lean axioms) -/

section StandardLeanAxiomsSharpness

example (L : ℝ) (hL : 0 < L) (ε : ℝ) :
    HasEssentialCycles (circleCarrierGraph L hL) ∧
    HasCoreHullControl (circleCarrierGraph L hL) ε (fun _ ↦ 0) ∧
    ∃ Y : Fin 2 → Graph (Fin 1) (Fin 1),
      IsSingleEdgeChain (circleCarrierGraph L hL) ε (L + 1) 1 Y :=
  let ⟨hEss, hCore, hChain, _⟩ := circleCarrierGraph_hasEssentialCycles_and_chain L hL ε
  ⟨hEss, hCore, hChain⟩

/-- Geometric sharpness (under standard Lean axioms) of dimension $n \ge 2$ (`1 ≤ m`) for
bounded-length chains: in dimension $n = 1$ ($m = 0$), for any prescribed relative-length bound
`B : ℝ` and any circle length `L > 0` with `B + 2 ≤ L`, the single-loop carrier graph
`circleCarrierGraph L hL` admits **no** single-edge chain of relative length `< B` at any scale
`ε : ℝ` (even without the trivalent $3(\mathrm{rank}(M) - 1)$ edge count). -/
theorem not_exists_singleEdgeChain_circleCarrierGraph_of_lt {L B : ℝ} (hL : 0 < L)
    (hBL : B + 2 ≤ L) (ε : ℝ) :
    ¬ ∃ (k : ℕ) (Y : Fin (k + 1) → Graph (Fin 1) (Fin 1)),
      IsSingleEdgeChain (circleCarrierGraph L hL) ε B k Y := by
  rintro ⟨k, Y, ⟨hY0_span, hY0_E⟩, hYk, hstep⟩
  let X := circleCarrierGraph L hL
  have hk_ne : k ≠ 0 := by
    intro hk0
    subst hk0
    have hE : E(X.graph) = ∅ := by
      have h0 : Y 0 = X.graph := hYk
      rw [← h0, hY0_E]
    have hmem : (0 : Fin 1) ∈ E(X.graph) := by simp [X]
    rw [hE] at hmem
    exact hmem
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
  let i0 : Fin k := ⟨0, hk_pos⟩
  obtain ⟨_, e, heX, _, _, hrel⟩ := hstep i0
  have he0 : e = 0 := Fin.eq_zero e
  subst he0
  have hY0_eq : Y i0.castSucc = Graph.bouquet (0 : Fin 1) (∅ : Set (Fin 1)) := by
    have hi0 : i0.castSucc = 0 := Fin.ext rfl
    rw [hi0]
    have hV0 : V(Y 0) = {0} := by
      rw [hY0_span.vertexSet_eq, circleCarrierGraph_graph, Graph.vertexSet_bouquet]
    rw [← hY0_E]
    exact Graph.eq_bouquet_iff.mpr hV0
  rw [hY0_eq] at hrel
  let W : Graph (Fin 1) (Fin 1) := Graph.bouquet (0 : Fin 1) (∅ : Set (Fin 1))
  have hW_conn : W.Connected := by
    refine Graph.connected_iff_forall_reachable.mpr ⟨⟨0, by simp [W]⟩, fun u v _ _ ↦ ?_⟩
    rw [Fin.eq_zero u, Fin.eq_zero v]
    exact Graph.Reachable.refl (by simp [W])
  have hW_comp : W.IsConnectedComponentOf W :=
    Graph.connected_iff_isConnectedComponentOf_self.mp hW_conn
  have hW_tree : W.IsTree := by
    refine (Graph.isTree_def W).mpr ⟨hW_conn, Graph.isForest_def.mpr fun x p hp ↦ ?_⟩
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons f hf _ =>
      have hfe : f ∈ E(W) := hf.edge_mem
      simp [W] at hfe
  let g₀ : (circleManifold L hL).subgroup := circleBoostGen L hL
  let C₁ : Graph ((circleManifold L hL).subgroup × Fin 1)
      ((circleManifold L hL).subgroup × Fin 1) := Graph.bouquet (1, 0) ∅
  let C₂ : Graph ((circleManifold L hL).subgroup × Fin 1)
      ((circleManifold L hL).subgroup × Fin 1) := Graph.bouquet (g₀, 0) ∅
  have hLift_edgeless : ∀ γ : (circleManifold L hL).subgroup,
      X.IsLiftComp W (Graph.bouquet (γ, 0) ∅) := by
    intro γ
    have hmemV : (γ, (0 : Fin 1)) ∈ V(X.liftGraph W) := by
      change (0 : Fin 1) ∈ V(W); simp [W]
    let comp := (X.liftGraph W).connectedComponentOf (γ, (0 : Fin 1)) hmemV
    have hE_lift : E(X.liftGraph W) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ge hge ↦ by
      have hgeW : ge.2 ∈ E(W) := hge.2.edge_mem
      simp [W] at hgeW
    have hE_comp : E(comp.1) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ge hge ↦ by
      have hge' : ge ∈ E(X.liftGraph W) := comp.2.le.edgeSet_mono hge
      rw [hE_lift] at hge'
      exact hge'
    have hV_comp : V(comp.1) = {(γ, (0 : Fin 1))} := by
      ext p
      rw [Graph.mem_vertexSet_connectedComponentOf_iff hmemV, Set.mem_singleton_iff]
      refine ⟨fun hreach ↦ ?_, fun hp ↦ hp.symm ▸ Graph.Reachable.refl hmemV⟩
      rw [Graph.reachable_def] at hreach
      obtain ⟨_, ⟨w⟩⟩ := hreach
      cases w with
      | nil => rfl
      | cons ge hlink _ =>
        have hge : ge ∈ E(X.liftGraph W) := hlink.edge_mem
        rw [hE_lift] at hge
        exact False.elim hge
    have hEq : comp.1 = Graph.bouquet (γ, (0 : Fin 1)) ∅ := by
      rw [← hE_comp]
      exact Graph.eq_bouquet_iff.mpr hV_comp
    rw [← hEq]
    exact comp.2
  have hC₁ : X.IsLiftComp W C₁ := hLift_edgeless 1
  have hC₂ : X.IsLiftComp W C₂ := hLift_edgeless g₀
  let σ : ℝ → HypSpace 0 := X.orientedEdgeGeodesic (1, 0) false
  have hinc : X.IsIncidentEdgeLift 0 σ C₁ C₂ := by
    refine ⟨heX, 1, false, rfl, ?_, ?_⟩
    · simp only [C₁, Graph.vertexSet_bouquet, Set.mem_singleton_iff]
      exact Prod.ext rfl (Fin.eq_zero _)
    · simp only [C₂, Graph.vertexSet_bouquet, Set.mem_singleton_iff]
      exact Prod.ext (by simp [X, g₀]) (Fin.eq_zero _)
  have hlt : relativeEdgeLength X ε 0 σ C₁ C₂ < B := hrel hW_comp hW_comp hC₁ hC₂ hinc
  have hreal_pt : ∀ γ : (circleManifold L hL).subgroup,
      X.realize (Graph.bouquet (γ, 0) ∅) = {γ.1 • (HyperboloidSpace.origin : HypSpace 0)} := by
    intro γ
    ext x
    simp [CarrierGraph.realize_def, X]
  have hcthick : ∀ (γ : (circleManifold L hL).subgroup),
      X.IsLiftComp W (Graph.bouquet (γ, 0) ∅) →
      Metric.cthickening 1
        (Metric.relThickenedConvexHull (X.realize (Graph.bouquet (γ, 0) ∅))
          (X.compStab (Graph.bouquet (γ, 0) ∅)) ε) =
      Metric.closedBall (γ.1 • (HyperboloidSpace.origin : HypSpace 0)) 1 := by
    intro γ hC
    rw [(X.tree_liftComp_props hW_tree hC).1, Metric.relThickenedConvexHull_bot, hreal_pt γ,
      Metric.closedGeodesicConvexHull_singleton, Metric.cthickening_singleton _ zero_le_one]
  have hσ_geo : IsConstSpeedGeodesic σ L := by
    rw [← circleCarrierGraph_edgeLength L hL]
    exact X.isConstSpeedGeodesic_orientedEdgeGeodesic (1, 0) heX false
  have hσ0 : σ 0 = (HyperboloidSpace.origin : HypSpace 0) := by
    change X.orientedEdgeGeodesic (1, 0) false 0 = _
    rw [X.orientedEdgeGeodesic_zero (1, 0) heX false]
    simp [X]
  have hσ1 : σ 1 = g₀.1 • (HyperboloidSpace.origin : HypSpace 0) := by
    change X.orientedEdgeGeodesic (1, 0) false 1 = _
    rw [X.orientedEdgeGeodesic_one (1, 0) heX false]
    simp [X, g₀]
  let S₁ : Set ℝ :=
    {t ∈ Icc (0 : ℝ) 1 | σ t ∈ Metric.closedBall (HyperboloidSpace.origin : HypSpace 0) 1}
  let S₂ : Set ℝ :=
    {t ∈ Icc (0 : ℝ) 1 | σ t ∈ Metric.closedBall (g₀.1 • (HyperboloidSpace.origin : HypSpace 0)) 1}
  have hsup_le : sSup S₁ ≤ 1 / L := by
    refine csSup_le ⟨0, left_mem_Icc.2 zero_le_one, by rw [hσ0]; simp⟩ fun t ht ↦ ?_
    have hd : dist (σ t) (σ 0) = t * L := by
      rw [hσ_geo.2 t ht.1 0 (left_mem_Icc.2 zero_le_one), zero_sub, abs_neg, abs_of_nonneg ht.1.1]
    have hball : dist (σ t) (σ 0) ≤ 1 := by
      simpa only [hσ0, Metric.mem_closedBall] using ht.2
    exact (le_div_iff₀ hL).mpr (hd ▸ hball)
  have hinf_ge : 1 - 1 / L ≤ sInf S₂ := by
    refine le_csInf ⟨1, right_mem_Icc.2 zero_le_one, by rw [hσ1]; simp⟩ fun t ht ↦ ?_
    have hd : dist (σ t) (σ 1) = (1 - t) * L := by
      rw [hσ_geo.2 t ht.1 1 (right_mem_Icc.2 zero_le_one), abs_of_nonneg (sub_nonneg.mpr ht.1.2)]
    have hball : dist (σ t) (σ 1) ≤ 1 := by
      simpa only [hσ1, Metric.mem_closedBall] using ht.2
    have h1t : 1 - t ≤ 1 / L := (le_div_iff₀ hL).mpr (hd ▸ hball)
    linarith
  have hrel_ge : L - 2 ≤ relativeEdgeLength X ε 0 σ C₁ C₂ := by
    rw [relativeEdgeLength_def, circleCarrierGraph_edgeLength,
      hcthick 1 hC₁, hcthick g₀ hC₂, geodesicOutsideLength_def]
    simp only [OneMemClass.coe_one, one_smul]
    change L - 2 ≤ max 0 (sInf S₂ - sSup S₁) * L
    have htwo : 2 / L = 1 / L + 1 / L := by ring
    have hdiff : 1 - 2 / L ≤ sInf S₂ - sSup S₁ := by linarith
    have hmax : (1 - 2 / L) * L ≤ max 0 (sInf S₂ - sSup S₁) * L :=
      mul_le_mul_of_nonneg_right (hdiff.trans (le_max_right _ _)) hL.le
    have hmul : (1 - 2 / L) * L = L - 2 := by field_simp [hL.ne']
    linarith
  linarith

end StandardLeanAxiomsSharpness

end PaperLib.Geometry.Hyperbolic.CarrierGraph
