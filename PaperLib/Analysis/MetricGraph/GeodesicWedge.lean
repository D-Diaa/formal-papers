module

public import PaperLib.Analysis.MetricGraph.GeodesicDensity
public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Analysis.MetricGraph.TreeOfLoops

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pointed-Wedge Geodesic Diagrams and Exact Lifespans on Trees of Loops

Develops canonical-graph arbitrary-basepoint geodesic persistence diagrams, pointed-wedge and
leaf-attachment geodesic diagram decompositions, and exact basepoint-independent lifespan
projections on trees of loops (`MetricGraph.IsTreeOfLoops`):

1. **Canonical graphs at arbitrary basepoints**: vanishing characterization
   `geodesicDiagram_eq_empty_iff` and tree vanishing `geodesicDiagram_of_isMetricTree`,
   `persistenceDistortionSet_of_isMetricTree`, `persistenceDistortionDist_of_isMetricTree`,
   explicit diagrams on `trivialTree`, `segmentGraph`, `bouquetGraph` (at the hub vertex), and
   `cycleGraph` at *every* basepoint via `subdivideCycleSwapIso`.
2. **Pointed-wedge decomposition and leaf attachment**: exact shifted disjoint-union splitting of
   `vertexGeodesicDiagram` on `pointedWedge` and `pointedWedgeRayless` via
   `pointedWedgeCycleEquiv` and inclusion-exclusion multiplicities, extension to arbitrary interior
   basepoints via commutation of interior edge subdivision with `pointedWedgeRayless`, and
   invariance/shift corollaries for `attachLeafSegment`.
3. **Exact lifespans on trees of loops**: structural induction along `IsTreeOfLoops.induction`
   showing that at every basepoint `v`, `G.geodesicDiagram v` has the form
   `{(p i, p i + G.halfShortestLoopLengths i)}` with `0 ≤ p i`, yielding basepoint-independence of
   `PlanarDiagramSpace.lifespanProjection (G.geodesicDiagram v)` and the $1$-Lipschitz lower bound
   in terms of `halfShortestLoopLengths`.
4. **Nontrivial witness**: explicit shifted pointed-wedge tree-of-loops witness exhibiting a
   nonempty strictly shifted diagram whose lifespan projection recovers the loop half-length.

## Main declarations

- Canonical graphs & trees: `MetricGraph.geodesicDiagram_eq_empty_iff`,
  `MetricGraph.geodesicDiagram_eq_empty_iff_cycleSpace_eq_bot`,
  `MetricGraph.geodesicDiagram_of_isMetricTree`,
  `MetricGraph.persistenceDistortionSet_of_isMetricTree`,
  `MetricGraph.persistenceDistortionDist_of_isMetricTree`,
  `MetricGraph.geodesicDiagram_trivialTree`, `MetricGraph.geodesicDiagram_segmentGraph`,
  `MetricGraph.geodesicDiagram_bouquetGraph_vertex`, `MetricGraph.geodesicDiagram_cycleGraph`,
  `MetricGraph.persistenceDistortionSet_cycleGraph`
- Pointed-wedge & leaf decomposition: `MetricGraph.vertexGeodesicDiagram_pointedWedge_inl`,
  `MetricGraph.vertexGeodesicDiagram_pointedWedge_inr`,
  `MetricGraph.vertexGeodesicDiagram_pointedWedgeRayless_inl`,
  `MetricGraph.vertexGeodesicDiagram_pointedWedgeRayless_inr`,
  `MetricGraph.geodesicDiagram_pointedWedgeRayless_inl`,
  `MetricGraph.geodesicDiagram_pointedWedgeRayless_inr`,
  `MetricGraph.instFactIsPreconnectedAttachLeafSegment`,
  `MetricGraph.geodesicDiagram_attachLeafSegment_inl`,
  `MetricGraph.geodesicDiagram_attachLeafSegment_inr`
- Trees of loops & lifespans: `MetricGraph.IsTreeOfLoops.exists_geodesicDiagram_eq_ofFamily`,
  `MetricGraph.IsTreeOfLoops.lifespanProjection_geodesicDiagram`,
  `MetricGraph.IsTreeOfLoops.dist_halfShortestLoopLengths_le_dist_geodesicDiagram`,
  `MetricGraph.IsTreeOfLoops.dist_halfShortestLoopLengths_le_persistenceDistortionDist`
- Nontrivial witness: `MetricGraph.exists_pointedWedgeRayless_geodesicDiagram_shifted_nontrivial`
-/

@[expose] public section

namespace MetricGraph

open AlgebraicTopology PlanarDiagramSpace Submodule

/-! ### 1. Canonical Graph Geodesic Diagrams at Arbitrary Basepoints -/

section CanonicalArbitraryBasepoint

section EmptyAndTrees
variable {V BEdge : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Empty)
  [Fact G.IsPreconnected]

/-- `G.geodesicDiagram v` is empty if and only if `Module.finrank (ZMod 2) G.cycleSpace = 0`. -/
theorem geodesicDiagram_eq_empty_iff (v : G.Point) :
    G.geodesicDiagram v = PlanarDiagramSpace.empty ↔
      Module.finrank (ZMod 2) G.cycleSpace = 0 := by
  rw [← offDiagMultiset_injective.eq_iff, offDiagMultiset_empty, ← Multiset.card_eq_zero,
    G.card_offDiag_geodesicDiagram_eq_finrank v]

/-- `G.geodesicDiagram v` is empty if and only if `G.cycleSpace = ⊥`. -/
theorem geodesicDiagram_eq_empty_iff_cycleSpace_eq_bot (v : G.Point) :
    G.geodesicDiagram v = PlanarDiagramSpace.empty ↔ G.cycleSpace = ⊥ :=
  (G.geodesicDiagram_eq_empty_iff v).trans Submodule.finrank_eq_zero

/-- Every finite metric tree has empty geodesic persistence diagram at every basepoint. -/
theorem geodesicDiagram_of_isMetricTree (hT : G.IsMetricTree) (v : G.Point) :
    G.geodesicDiagram v = PlanarDiagramSpace.empty :=
  (G.geodesicDiagram_eq_empty_iff_cycleSpace_eq_bot v).mpr hT.cycleSpace_eq_bot

/-- The persistence distortion signature of any finite metric tree is
`{PlanarDiagramSpace.empty}`. -/
theorem persistenceDistortionSet_of_isMetricTree (hT : G.IsMetricTree) :
    G.persistenceDistortionSet = {PlanarDiagramSpace.empty} := by
  ext D
  rw [mem_persistenceDistortionSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ hv.symm.trans (G.geodesicDiagram_of_isMetricTree hT v),
    fun hD ↦ ?_⟩
  obtain ⟨v₀⟩ := hT.isConnected.1
  exact ⟨.vertex v₀, (G.geodesicDiagram_of_isMetricTree hT (.vertex v₀)).trans hD.symm⟩

end EmptyAndTrees

/-- Any two finite metric trees have persistence distortion distance `0`. -/
theorem persistenceDistortionDist_of_isMetricTree {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (hT₁ : G₁.IsMetricTree) (hT₂ : G₂.IsMetricTree) :
    persistenceDistortionDist G₁ G₂ = 0 := by
  rw [persistenceDistortionDist_def, G₁.persistenceDistortionSet_of_isMetricTree hT₁,
    G₂.persistenceDistortionSet_of_isMetricTree hT₂, Metric.hausdorffDist_self_zero]

/-- The trivial one-vertex metric tree has empty geodesic persistence diagram everywhere. -/
@[simp, grind =] theorem geodesicDiagram_trivialTree (v : trivialTree.Point) :
    trivialTree.geodesicDiagram v = PlanarDiagramSpace.empty :=
  trivialTree.geodesicDiagram_of_isMetricTree isMetricTree_trivialTree v

/-- Every single-segment metric graph has empty geodesic persistence diagram at every basepoint. -/
@[simp, grind =] theorem geodesicDiagram_segmentGraph (L : ℝ) (hL : 0 < L)
    (v : (segmentGraph L hL).Point) :
    (segmentGraph L hL).geodesicDiagram v = PlanarDiagramSpace.empty :=
  (segmentGraph L hL).geodesicDiagram_of_isMetricTree (isMetricTree_segmentGraph L hL) v

/-- At its hub vertex `()`, `bouquetGraph m ℓ hℓ` has geodesic persistence diagram
`{(0, ℓ i / 2)}`. -/
theorem geodesicDiagram_bouquetGraph_vertex (m : ℕ) (ℓ : Fin m → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    (bouquetGraph m ℓ hℓ).geodesicDiagram (.vertex ()) =
      PlanarDiagramSpace.ofFamily (fun i ↦ yAxisPoint (ℓ i / 2)) :=
  vertexGeodesicDiagram_bouquetGraph m ℓ hℓ

/-- On `cycleGraph L hL`, the geodesic persistence diagram equals `{(0, L / 2)}` at *every*
basepoint `v : (cycleGraph L hL).Point`. -/
theorem geodesicDiagram_cycleGraph (L : ℝ) (hL : 0 < L) (v : (cycleGraph L hL).Point) :
    (cycleGraph L hL).geodesicDiagram v =
      PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ yAxisPoint (L / 2)) := by
  cases v with
  | vertex u =>
    cases u
    exact geodesicDiagram_bouquetGraph_vertex 1 (fun _ ↦ L) (fun _ ↦ hL)
  | ray r _ => exact r.elim
  | edge i s =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [(cycleGraph L hL).geodesicDiagram_edge 0 s]
    have hswap := (subdivideCycleSwapIso L hL s.1 s.2).vertexGeodesicDiagram_eq (some ())
    rw [subdivideCycleSwapIso_vEquiv_some] at hswap
    rw [hswap, vertexGeodesicDiagram_subdivideEdge_some (cycleGraph L hL) 0 s.1 s.2 ()]
    exact vertexGeodesicDiagram_cycleGraph L hL

/-- The persistence distortion set of `cycleGraph L hL` is the singleton `{{(0, L / 2)}}`. -/
theorem persistenceDistortionSet_cycleGraph (L : ℝ) (hL : 0 < L) :
    (cycleGraph L hL).persistenceDistortionSet =
      {PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ yAxisPoint (L / 2))} := by
  ext D
  rw [mem_persistenceDistortionSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ hv.symm.trans (geodesicDiagram_cycleGraph L hL v),
    fun hD ↦ ⟨.vertex (), (geodesicDiagram_cycleGraph L hL (.vertex ())).trans hD.symm⟩⟩

end CanonicalArbitraryBasepoint

/-! ### 2. Pointed-Wedge Geodesic Diagram Decomposition and Leaf Attachment -/

section PrivateWedgeHelpers

private lemma count_offDiagMultiset_diag [DecidableEq (ℝ × ℝ)]
    (X : PlanarDiagramSpace) (a : ℝ) :
    Multiset.count (a, a) (PlanarDiagramSpace.offDiagMultiset X) = 0 := by
  induction X using Quotient.ind with | _ R =>
  change Multiset.count (a, a) (AlgebraicTopology.offDiagMultiset R.2) = 0
  rw [AlgebraicTopology.offDiagMultiset_def, Multiset.count_filter,
    ite_eq_right (not_not.mpr rfl)]

private lemma count_offDiagMultiset_shift [DecidableEq (ℝ × ℝ)]
    (c : ℝ) (X : PlanarDiagramSpace) (b d : ℝ) :
    Multiset.count (b, d) (PlanarDiagramSpace.offDiagMultiset (PlanarDiagramSpace.shift c X)) =
      Multiset.count (b - c, d - c) (PlanarDiagramSpace.offDiagMultiset X) := by
  rw [offDiagMultiset_shift,
    show (b, d) = shiftPoint c (b - c, d - c) by ext <;> simp [shiftPoint_def]]
  by_cases hmem : (b - c, d - c) ∈ PlanarDiagramSpace.offDiagMultiset X
  · exact Multiset.count_map_eq_count (shiftPoint c) _ (shiftPoint_injective c).injOn _ hmem
  · rw [Multiset.count_eq_zero.mpr hmem, Multiset.count_eq_zero.mpr]
    intro hm
    rcases Multiset.mem_map.mp hm with ⟨q, hq, hqe⟩
    exact hmem (shiftPoint_injective c hqe ▸ hq)

private lemma finrank_prod_submodule {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (ZMod 2) M₁]
    [AddCommGroup M₂] [Module (ZMod 2) M₂]
    [FiniteDimensional (ZMod 2) M₁] [FiniteDimensional (ZMod 2) M₂]
    (A : Submodule (ZMod 2) M₁) (B : Submodule (ZMod 2) M₂) :
    Module.finrank (ZMod 2) ↥(A.prod B) =
      Module.finrank (ZMod 2) ↥A + Module.finrank (ZMod 2) ↥B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : ↥(A.prod B) ≃ₗ[ZMod 2] ↥A × ↥B :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

private lemma finrank_inf_of_map_eq_prod {Z M₁ M₂ : Type*}
    [AddCommGroup Z] [Module (ZMod 2) Z]
    [AddCommGroup M₁] [Module (ZMod 2) M₁] [FiniteDimensional (ZMod 2) M₁]
    [AddCommGroup M₂] [Module (ZMod 2) M₂] [FiniteDimensional (ZMod 2) M₂]
    (e : Z ≃ₗ[ZMod 2] M₁ × M₂) {U W : Submodule (ZMod 2) Z}
    {U₁ W₁ : Submodule (ZMod 2) M₁} {U₂ W₂ : Submodule (ZMod 2) M₂}
    (hU : Submodule.map e.toLinearMap U = U₁.prod U₂)
    (hW : Submodule.map e.toLinearMap W = W₁.prod W₂) :
    Module.finrank (ZMod 2) ↥(U ⊓ W) =
      Module.finrank (ZMod 2) ↥(U₁ ⊓ W₁) + Module.finrank (ZMod 2) ↥(U₂ ⊓ W₂) := by
  have hmap : Submodule.map e.toLinearMap (U ⊓ W) = (U₁ ⊓ W₁).prod (U₂ ⊓ W₂) := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_prod]
    constructor
    · rintro ⟨z, ⟨hzU, hzW⟩, rfl⟩
      have hxU : e z ∈ U₁.prod U₂ := hU ▸ Submodule.mem_map_of_mem hzU
      have hxW : e z ∈ W₁.prod W₂ := hW ▸ Submodule.mem_map_of_mem hzW
      exact ⟨⟨hxU.1, hxW.1⟩, ⟨hxU.2, hxW.2⟩⟩
    · rintro ⟨⟨hxU₁, hxW₁⟩, ⟨hxU₂, hxW₂⟩⟩
      have hxU : x ∈ Submodule.map e.toLinearMap U := by rw [hU]; exact ⟨hxU₁, hxU₂⟩
      have hxW : x ∈ Submodule.map e.toLinearMap W := by rw [hW]; exact ⟨hxW₁, hxW₂⟩
      rcases Submodule.mem_map.mp hxU with ⟨z₁, hz₁, rfl⟩
      rcases Submodule.mem_map.mp hxW with ⟨z₂, hz₂, heq⟩
      cases e.injective heq
      exact ⟨z₁, ⟨hz₁, hz₂⟩, rfl⟩
  rw [← LinearEquiv.finrank_map_eq e (U ⊓ W), hmap, finrank_prod_submodule]

private lemma map_pointedWedgeCycleEquiv_supportFilter
    {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
    (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    (v₁ : V₁) (v₂ : V₂)
    {PW : BEdge₁ ⊕ BEdge₂ → Prop} {P₁ : BEdge₁ → Prop} {P₂ : BEdge₂ → Prop}
    (hInl : ∀ e₁ : BEdge₁, PW (.inl e₁) ↔ P₁ e₁)
    (hInr : ∀ e₂ : BEdge₂, PW (.inr e₂) ↔ P₂ e₂) :
    Submodule.map (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂).toLinearMap
        (supportFilterSubmodule (G₁.pointedWedge G₂ v₁ v₂).cycleSpace PW) =
      (supportFilterSubmodule G₁.cycleSpace P₁).prod
        (supportFilterSubmodule G₂.cycleSpace P₂) := by
  let eW := G₁.pointedWedgeCycleEquiv G₂ v₁ v₂
  ext ⟨c₁, c₂⟩
  rw [Submodule.mem_map, Submodule.mem_prod, mem_supportFilterSubmodule_iff,
    mem_supportFilterSubmodule_iff]
  refine ⟨?_, fun ⟨hc₁, hc₂⟩ ↦
    ⟨eW.symm (c₁, c₂), ?_, eW.apply_symm_apply (c₁, c₂)⟩⟩
  · rintro ⟨c, hc, hce⟩
    have hc1 : (eW c).1 = c₁ := congrArg Prod.fst hce
    have hc2 : (eW c).2 = c₂ := congrArg Prod.snd hce
    exact ⟨fun e₁ he₁ ↦ (hInl e₁).mp (hc (.inl e₁) (by
        rwa [← pointedWedgeCycleEquiv_fst_apply, hc1])),
      fun e₂ he₂ ↦ (hInr e₂).mp (hc (.inr e₂) (by
        rwa [← pointedWedgeCycleEquiv_snd_apply, hc2]))⟩
  · intro e he
    rcases e with e₁ | e₂
    · exact (hInl e₁).mpr (hc₁ e₁ (by simpa [eW] using he))
    · exact (hInr e₂).mpr (hc₂ e₂ (by simpa [eW] using he))

private noncomputable def wedgeVertexSwapEquiv {V₁ V₂ : Type*} (v₁ : V₁) (v₂ : V₂) :
    WedgeVertex V₁ V₂ v₂ ≃ WedgeVertex V₂ V₁ v₁ where
  toFun
    | .inl u₁ => wedgeVertexInr v₂ v₁ u₁
    | .inr w₂ => .inl w₂.1
  invFun
    | .inl u₂ => wedgeVertexInr v₁ v₂ u₂
    | .inr w₁ => .inl w₁.1
  left_inv z := by
    rcases z with u₁ | ⟨w₂, hw₂⟩
    · by_cases hu : u₁ = v₁
      · subst hu; simp
      · simp [hu]
    · simp [hw₂]
  right_inv z := by
    rcases z with u₂ | ⟨w₁, hw₁⟩
    · by_cases hu : u₂ = v₂
      · subst hu; simp
      · simp [hu]
    · simp [hw₁]

private lemma wedgeVertexSwapEquiv_inr {V₁ V₂ : Type*} (v₁ : V₁) (v₂ : V₂)
    (u₂ : V₂) :
    wedgeVertexSwapEquiv v₁ v₂ (wedgeVertexInr v₁ v₂ u₂) = wedgeVertexInl u₂ := by
  by_cases hu : u₂ = v₂
  · subst hu; simp [wedgeVertexSwapEquiv, wedgeVertexInl_def]
  · simp [wedgeVertexSwapEquiv, wedgeVertexInl_def, hu]

private noncomputable def pointedWedgeSwapIso {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    (v₁ : V₁) (v₂ : V₂) :
    (G₁.pointedWedge G₂ v₁ v₂).CombIso (G₂.pointedWedge G₁ v₂ v₁) where
  vEquiv := wedgeVertexSwapEquiv v₁ v₂
  bEdgeEquiv := Equiv.sumComm BEdge₁ BEdge₂
  rayEquiv := Equiv.sumComm Ray₁ Ray₂
  edgeLen_eq
    | .inl _ => rfl
    | .inr _ => rfl
  endpoints_eq
    | .inl e₁ => by
      change s(wedgeVertexInr v₂ v₁ (G₁.src e₁), wedgeVertexInr v₂ v₁ (G₁.tgt e₁)) =
        Sym2.map (wedgeVertexSwapEquiv v₁ v₂) s(.inl (G₁.src e₁), .inl (G₁.tgt e₁))
      rfl
    | .inr e₂ => by
      change s(.inl (G₂.src e₂), .inl (G₂.tgt e₂)) =
        s(wedgeVertexSwapEquiv v₁ v₂ (wedgeVertexInr v₁ v₂ (G₂.src e₂)),
          wedgeVertexSwapEquiv v₁ v₂ (wedgeVertexInr v₁ v₂ (G₂.tgt e₂)))
      rw [wedgeVertexSwapEquiv_inr, wedgeVertexSwapEquiv_inr]
      rfl
  rayOrigin_eq
    | .inl _ => rfl
    | .inr r₂ => by
      change .inl (G₂.rayOrigin r₂) =
        wedgeVertexSwapEquiv v₁ v₂ (wedgeVertexInr v₁ v₂ _)
      rw [wedgeVertexSwapEquiv_inr]; rfl

private noncomputable def pointedWedgeRaylessSwapIso {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).CombIso (G₂.pointedWedgeRayless G₁ v₂ v₁) :=
  ((G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).trans
    (pointedWedgeSwapIso G₁ G₂ v₁ v₂)).trans
    (G₂.pointedWedgeRaylessCombIso G₁ v₂ v₁).symm

private lemma pointedWedgeRaylessInl_vertex {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) (u₁ : V₁) :
    G₁.pointedWedgeRaylessInl G₂ v₁ v₂ (.vertex u₁) = .vertex (wedgeVertexInl u₁) := by
  have hdef := pointedWedgeRaylessCombIso_def G₁ G₂ v₁ v₂
  rw [pointedWedgeRaylessInl_def, Equiv.symm_apply_eq, pointedWedgeInl_vertex,
    CombIso.pointEquiv_vertex, hdef.1, Equiv.refl_apply, wedgeVertexInl_def]

private lemma pointedWedgeRaylessInl_edge {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) (e₁ : BEdge₁) (s : Set.Ioo (0 : ℝ) (G₁.edgeLen e₁)) :
    G₁.pointedWedgeRaylessInl G₂ v₁ v₂ (.edge e₁ s) =
      Point.edge (G := G₁.pointedWedgeRayless G₂ v₁ v₂) (.inl e₁) s := by
  classical
  have hdef := pointedWedgeRaylessCombIso_def G₁ G₂ v₁ v₂
  rw [pointedWedgeRaylessInl_def, Equiv.symm_apply_eq, pointedWedgeInl_edge]
  rw [(G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).pointEquiv_edge (.inl e₁) s]
  simp only [hdef.1, hdef.2, Equiv.refl_apply, pointedWedge_src_inl, pointedWedge_tgt_inl,
    pointedWedgeRayless_src_inl, pointedWedgeRayless_tgt_inl, and_self, ↓reduceIte]
  rfl

private lemma pointedWedgeRaylessInr_vertex {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) (u₂ : V₂) :
    G₁.pointedWedgeRaylessInr G₂ v₁ v₂ (.vertex u₂) =
      .vertex (wedgeVertexInr v₁ v₂ u₂) := by
  have hdef := pointedWedgeRaylessCombIso_def G₁ G₂ v₁ v₂
  rw [pointedWedgeRaylessInr_def, Equiv.symm_apply_eq, pointedWedgeInr_vertex,
    CombIso.pointEquiv_vertex, hdef.1, Equiv.refl_apply]

private lemma pointedWedgeRaylessInr_edge {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) (e₂ : BEdge₂) (s : Set.Ioo (0 : ℝ) (G₂.edgeLen e₂)) :
    G₁.pointedWedgeRaylessInr G₂ v₁ v₂ (.edge e₂ s) =
      Point.edge (G := G₁.pointedWedgeRayless G₂ v₁ v₂) (.inr e₂) s := by
  classical
  have hdef := pointedWedgeRaylessCombIso_def G₁ G₂ v₁ v₂
  rw [pointedWedgeRaylessInr_def, Equiv.symm_apply_eq, pointedWedgeInr_edge]
  rw [(G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).pointEquiv_edge (.inr e₂) s]
  simp only [hdef.1, hdef.2, Equiv.refl_apply, pointedWedge_src_inr, pointedWedge_tgt_inr,
    pointedWedgeRayless_src_inr, pointedWedgeRayless_tgt_inr, and_self, ↓reduceIte]
  rfl

private lemma pointedWedgeRaylessSwapIso_pointEquiv_inr {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) (x₂ : G₂.Point) :
    (pointedWedgeRaylessSwapIso G₁ G₂ v₁ v₂).pointEquiv
        (G₁.pointedWedgeRaylessInr G₂ v₁ v₂ x₂) =
      G₂.pointedWedgeRaylessInl G₁ v₂ v₁ x₂ := by
  classical
  have h1 := pointedWedgeRaylessCombIso_def G₁ G₂ v₁ v₂
  have h2 := pointedWedgeRaylessCombIso_def G₂ G₁ v₂ v₁
  have hv : (pointedWedgeRaylessSwapIso G₁ G₂ v₁ v₂).vEquiv =
      wedgeVertexSwapEquiv v₁ v₂ := by
    ext z; simp [pointedWedgeRaylessSwapIso, pointedWedgeSwapIso, h1.1, h2.1]
  have he : (pointedWedgeRaylessSwapIso G₁ G₂ v₁ v₂).bEdgeEquiv =
      Equiv.sumComm BEdge₁ BEdge₂ := by
    ext e; simp [pointedWedgeRaylessSwapIso, pointedWedgeSwapIso, h1.2, h2.2]
  cases x₂ with
  | vertex u₂ =>
    rw [pointedWedgeRaylessInr_vertex, pointedWedgeRaylessInl_vertex, CombIso.pointEquiv_vertex, hv,
      wedgeVertexSwapEquiv_inr]
  | ray r _ => exact r.elim
  | edge e₂ s =>
    rw [pointedWedgeRaylessInr_edge, pointedWedgeRaylessInl_edge]
    rw [(pointedWedgeRaylessSwapIso G₁ G₂ v₁ v₂).pointEquiv_edge (.inr e₂) s]
    simp only [hv, he, Equiv.sumComm_apply, Sum.swap_inr, pointedWedgeRayless_src_inr,
      pointedWedgeRayless_tgt_inr, pointedWedgeRayless_src_inl, pointedWedgeRayless_tgt_inl,
      wedgeVertexSwapEquiv_inr, wedgeVertexInl_def, and_self, ↓reduceIte]
    rfl

private def subdivideWedgeVertexEquiv {V₁ V₂ : Type*} (v₂ : V₂) :
    Option (WedgeVertex V₁ V₂ v₂) ≃ WedgeVertex (Option V₁) V₂ v₂ where
  toFun
    | none => .inl none
    | some (.inl u₁) => .inl (some u₁)
    | some (.inr w₂) => .inr w₂
  invFun
    | .inl none => none
    | .inl (some u₁) => some (.inl u₁)
    | .inr w₂ => some (.inr w₂)
  left_inv o := by rcases o with _ | (_ | _) <;> rfl
  right_inv z := by rcases z with (_ | _) | _ <;> rfl

private lemma subdivideWedgeVertexEquiv_some_inr {V₁ V₂ : Type*} (v₁ : V₁)
    (v₂ w₂ : V₂) :
    subdivideWedgeVertexEquiv v₂ (some (wedgeVertexInr v₁ v₂ w₂)) =
      wedgeVertexInr (some v₁) v₂ w₂ := by
  by_cases hw : w₂ = v₂
  · subst hw; simp [subdivideWedgeVertexEquiv]
  · simp [subdivideWedgeVertexEquiv, hw]

private def subdivideWedgeEdgeEquiv {BEdge₁ BEdge₂ : Type*} (e₁ : BEdge₁) :
    SubdivideEdgeIdx (.inl e₁ : BEdge₁ ⊕ BEdge₂) ≃
      SubdivideEdgeIdx e₁ ⊕ BEdge₂ where
  toFun
    | .inl ⟨.inl e, h⟩ => .inl (.inl ⟨e, fun he ↦ h (congrArg Sum.inl he)⟩)
    | .inl ⟨.inr e₂, _⟩ => .inr e₂
    | .inr b => .inl (.inr b)
  invFun
    | .inl (.inl ⟨e, h⟩) => .inl ⟨.inl e, fun he ↦ h (Sum.inl.inj he)⟩
    | .inl (.inr b) => .inr b
    | .inr e₂ => .inl ⟨.inr e₂, Sum.inr_ne_inl⟩
  left_inv x := by rcases x with ⟨_ | _, _⟩ | _ <;> rfl
  right_inv x := by rcases x with (⟨_, _⟩ | _) | _ <;> rfl

private noncomputable def subdividePointedWedgeRaylessInlIso {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) (e₁ : BEdge₁) (t₁ : ℝ)
    (ht₁ : t₁ ∈ Set.Ioo 0 (G₁.edgeLen e₁)) :
    ((G₁.pointedWedgeRayless G₂ v₁ v₂).subdivideEdge (.inl e₁) t₁ ht₁).CombIso
      ((G₁.subdivideEdge e₁ t₁ ht₁).pointedWedgeRayless G₂ (some v₁) v₂) where
  vEquiv := subdivideWedgeVertexEquiv v₂
  bEdgeEquiv := subdivideWedgeEdgeEquiv e₁
  rayEquiv := Equiv.refl Empty
  edgeLen_eq x := by rcases x with ⟨_ | _, _⟩ | (false | true) <;> rfl
  endpoints_eq x := by
    rcases x with ⟨_ | e₂, _⟩ | (false | true)
    · rfl
    · change s(wedgeVertexInr (some v₁) v₂ (G₂.src e₂),
          wedgeVertexInr (some v₁) v₂ (G₂.tgt e₂)) =
        s(subdivideWedgeVertexEquiv v₂ (some (wedgeVertexInr v₁ v₂ (G₂.src e₂))),
          subdivideWedgeVertexEquiv v₂ (some (wedgeVertexInr v₁ v₂ (G₂.tgt e₂))))
      rw [subdivideWedgeVertexEquiv_some_inr, subdivideWedgeVertexEquiv_some_inr]
    · rfl
    · rfl
  rayOrigin_eq r := r.elim

private lemma pointedWedgeRayless_point_mem_range_inl_or_inr {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) (z : (G₁.pointedWedgeRayless G₂ v₁ v₂).Point) :
    z ∈ Set.range (G₁.pointedWedgeRaylessInl G₂ v₁ v₂) ∨
      z ∈ Set.range (G₁.pointedWedgeRaylessInr G₂ v₁ v₂) := by
  let φ := G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂
  rcases pointedWedge_point_mem_range_inl_or_inr G₁ G₂ v₁ v₂ (φ.pointEquiv z) with
    ⟨x₁, hx₁⟩ | ⟨x₂, hx₂⟩
  · exact Or.inl ⟨x₁, by rw [pointedWedgeRaylessInl_def, hx₁, Equiv.symm_apply_apply]⟩
  · exact Or.inr ⟨x₂, by rw [pointedWedgeRaylessInr_def, hx₂, Equiv.symm_apply_apply]⟩

end PrivateWedgeHelpers

section PointedWedgeDecomposition

/-- Vertex-rooted geodesic persistence diagram of a pointed wedge sum at a left-branch vertex
`wedgeVertexInl u₁` splits as the disjoint union of `G₁.vertexGeodesicDiagram u₁` and
`G₂.vertexGeodesicDiagram v₂` shifted diagonally by `dist (.vertex u₁) (.vertex v₁)`. -/
theorem vertexGeodesicDiagram_pointedWedge_inl {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    [Fintype BEdge₁] [Fintype BEdge₂]
    (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (v₁ : V₁) (v₂ : V₂) (u₁ : V₁) :
    (G₁.pointedWedge G₂ v₁ v₂).vertexGeodesicDiagram (wedgeVertexInl u₁) =
      (G₁.vertexGeodesicDiagram u₁).union
        ((G₂.vertexGeodesicDiagram v₂).shift
          (dist (Point.vertex u₁ : G₁.Point) (.vertex v₁))) := by
  classical
  let W := G₁.pointedWedge G₂ v₁ v₂
  let δ := dist (Point.vertex u₁ : G₁.Point) (.vertex v₁)
  have hd_inl : ∀ w₁ : V₁,
      dist (Point.vertex (.inl u₁) : W.Point) (.vertex (.inl w₁)) =
        dist (Point.vertex u₁ : G₁.Point) (.vertex w₁) := fun w₁ ↦ by
    simpa [W] using
      dist_pointedWedgeInl_pointedWedgeInl G₁ G₂ v₁ v₂ (.vertex u₁) (.vertex w₁)
  have hd_inr : ∀ w₂ : V₂,
      dist (Point.vertex (.inl u₁) : W.Point) (.vertex (wedgeVertexInr v₁ v₂ w₂)) =
        δ + dist (Point.vertex v₂ : G₂.Point) (.vertex w₂) := fun w₂ ↦ by
    simpa [W, δ] using
      dist_pointedWedgeInl_pointedWedgeInr G₁ G₂ v₁ v₂ (.vertex u₁) (.vertex w₂)
  have hM_inl : ∀ e₁ : BEdge₁,
      W.geodesicEdgeMax (wedgeVertexInl u₁) (.inl e₁) =
        G₁.geodesicEdgeMax u₁ e₁ := fun e₁ ↦ by
    rw [W.geodesicEdgeMax_def, G₁.geodesicEdgeMax_def, pointedWedge_src_inl,
      pointedWedge_tgt_inl, pointedWedge_edgeLen_inl, wedgeVertexInl_def, hd_inl, hd_inl]
  have hm_inl : ∀ e₁ : BEdge₁,
      W.geodesicEdgeMin (wedgeVertexInl u₁) (.inl e₁) =
        G₁.geodesicEdgeMin u₁ e₁ := fun e₁ ↦ by
    rw [W.geodesicEdgeMin_def, G₁.geodesicEdgeMin_def, pointedWedge_src_inl,
      pointedWedge_tgt_inl, wedgeVertexInl_def, hd_inl, hd_inl]
  have hM_inr : ∀ e₂ : BEdge₂,
      W.geodesicEdgeMax (wedgeVertexInl u₁) (.inr e₂) =
        G₂.geodesicEdgeMax v₂ e₂ + δ := fun e₂ ↦ by
    rw [W.geodesicEdgeMax_def, G₂.geodesicEdgeMax_def, pointedWedge_src_inr,
      pointedWedge_tgt_inr, pointedWedge_edgeLen_inr, wedgeVertexInl_def, hd_inr, hd_inr]
    ring
  have hm_inr : ∀ e₂ : BEdge₂,
      W.geodesicEdgeMin (wedgeVertexInl u₁) (.inr e₂) =
        G₂.geodesicEdgeMin v₂ e₂ + δ := fun e₂ ↦ by
    rw [W.geodesicEdgeMin_def, G₂.geodesicEdgeMin_def, pointedWedge_src_inr,
      pointedWedge_tgt_inr, wedgeVertexInl_def, hd_inr, hd_inr, ← add_min, add_comm]
  let eW := G₁.pointedWedgeCycleEquiv G₂ v₁ v₂
  have hSub : ∀ d : ℝ,
      Submodule.map eW.toLinearMap (W.geodesicSublevel (wedgeVertexInl u₁) d) =
        (G₁.geodesicSublevel u₁ d).prod (G₂.geodesicSublevel v₂ (d - δ)) := fun d ↦
    map_pointedWedgeCycleEquiv_supportFilter G₁ G₂ v₁ v₂ (fun e₁ ↦ by rw [hM_inl e₁])
      (fun e₂ ↦ by rw [hM_inr e₂, le_sub_iff_add_le])
  have hSSub : ∀ d : ℝ,
      Submodule.map eW.toLinearMap (W.geodesicStrictSublevel (wedgeVertexInl u₁) d) =
        (G₁.geodesicStrictSublevel u₁ d).prod
          (G₂.geodesicStrictSublevel v₂ (d - δ)) := fun d ↦
    map_pointedWedgeCycleEquiv_supportFilter G₁ G₂ v₁ v₂ (fun e₁ ↦ by rw [hM_inl e₁])
      (fun e₂ ↦ by rw [hM_inr e₂, lt_sub_iff_add_lt])
  have hSup : ∀ b : ℝ,
      Submodule.map eW.toLinearMap (W.geodesicSuperlevel (wedgeVertexInl u₁) b) =
        (G₁.geodesicSuperlevel u₁ b).prod (G₂.geodesicSuperlevel v₂ (b - δ)) := fun b ↦
    map_pointedWedgeCycleEquiv_supportFilter G₁ G₂ v₁ v₂ (fun e₁ ↦ by rw [hm_inl e₁])
      (fun e₂ ↦ by rw [hm_inr e₂, sub_le_iff_le_add])
  have hSSup : ∀ b : ℝ,
      Submodule.map eW.toLinearMap (W.geodesicStrictSuperlevel (wedgeVertexInl u₁) b) =
        (G₁.geodesicStrictSuperlevel u₁ b).prod
          (G₂.geodesicStrictSuperlevel v₂ (b - δ)) := fun b ↦
    map_pointedWedgeCycleEquiv_supportFilter G₁ G₂ v₁ v₂ (fun e₁ ↦ by rw [hm_inl e₁])
      (fun e₂ ↦ by rw [hm_inr e₂, sub_lt_iff_lt_add])
  apply offDiagMultiset_injective
  ext ⟨b, d⟩
  by_cases hbd : b ≠ d
  · have hbd' : b - δ ≠ d - δ := fun h ↦ hbd (by linarith)
    rw [W.count_offDiagMultiset_vertexGeodesicDiagram (wedgeVertexInl u₁) hbd,
      offDiagMultiset_union, Multiset.count_add, count_offDiagMultiset_shift,
      G₁.count_offDiagMultiset_vertexGeodesicDiagram u₁ hbd,
      G₂.count_offDiagMultiset_vertexGeodesicDiagram v₂ hbd',
      finrank_inf_of_map_eq_prod eW (hSub d) (hSup b),
      finrank_inf_of_map_eq_prod eW (hSSub d) (hSup b),
      finrank_inf_of_map_eq_prod eW (hSub d) (hSSup b),
      finrank_inf_of_map_eq_prod eW (hSSub d) (hSSup b)]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1a := Submodule.finrank_mono (inf_le_inf_right (G₁.geodesicSuperlevel u₁ b)
      (G₁.geodesicStrictSublevel_le_geodesicSublevel u₁ d))
    have h1b := Submodule.finrank_mono (inf_le_inf_right (G₁.geodesicStrictSuperlevel u₁ b)
      (G₁.geodesicStrictSublevel_le_geodesicSublevel u₁ d))
    have h1r := Submodule.rect_finrank_inf_nonneg
      (G₁.geodesicStrictSublevel_le_geodesicSublevel u₁ d)
      (G₁.geodesicStrictSuperlevel_le_geodesicSuperlevel u₁ b)
    have h2a := Submodule.finrank_mono (inf_le_inf_right (G₂.geodesicSuperlevel v₂ (b - δ))
      (G₂.geodesicStrictSublevel_le_geodesicSublevel v₂ (d - δ)))
    have h2b := Submodule.finrank_mono
      (inf_le_inf_right (G₂.geodesicStrictSuperlevel v₂ (b - δ))
        (G₂.geodesicStrictSublevel_le_geodesicSublevel v₂ (d - δ)))
    have h2r := Submodule.rect_finrank_inf_nonneg
      (G₂.geodesicStrictSublevel_le_geodesicSublevel v₂ (d - δ))
      (G₂.geodesicStrictSuperlevel_le_geodesicSuperlevel v₂ (b - δ))
    omega
  · push Not at hbd
    subst hbd
    rw [count_offDiagMultiset_diag, count_offDiagMultiset_diag]

/-- Vertex-rooted geodesic persistence diagram of a pointed wedge sum at a right-branch vertex
`wedgeVertexInr v₁ v₂ u₂` splits as `G₁.vertexGeodesicDiagram v₁` shifted by
`dist (.vertex u₂) (.vertex v₂)` union `G₂.vertexGeodesicDiagram u₂`. -/
theorem vertexGeodesicDiagram_pointedWedge_inr {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    [Fintype BEdge₁] [Fintype BEdge₂]
    (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (v₁ : V₁) (v₂ : V₂) (u₂ : V₂) :
    (G₁.pointedWedge G₂ v₁ v₂).vertexGeodesicDiagram (wedgeVertexInr v₁ v₂ u₂) =
      ((G₁.vertexGeodesicDiagram v₁).shift
          (dist (Point.vertex u₂ : G₂.Point) (.vertex v₂))).union
        (G₂.vertexGeodesicDiagram u₂) := by
  have hswap :=
    (pointedWedgeSwapIso G₁ G₂ v₁ v₂).vertexGeodesicDiagram_eq
      (wedgeVertexInr v₁ v₂ u₂)
  rw [show (pointedWedgeSwapIso G₁ G₂ v₁ v₂).vEquiv (wedgeVertexInr v₁ v₂ u₂) =
      wedgeVertexInl u₂ from wedgeVertexSwapEquiv_inr v₁ v₂ u₂] at hswap
  rw [← hswap, vertexGeodesicDiagram_pointedWedge_inl G₂ G₁ v₂ v₁ u₂, union_comm]

section RaylessWedgeDiagrams
variable {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] (v₁ : V₁) (v₂ : V₂)

/-- Vertex-level left-branch decomposition of `vertexGeodesicDiagram` on `pointedWedgeRayless`. -/
theorem vertexGeodesicDiagram_pointedWedgeRayless_inl (u₁ : V₁) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).vertexGeodesicDiagram (wedgeVertexInl u₁) =
      (G₁.vertexGeodesicDiagram u₁).union
        ((G₂.vertexGeodesicDiagram v₂).shift
          (dist (Point.vertex u₁ : G₁.Point) (.vertex v₁))) := by
  have h :=
    (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).vertexGeodesicDiagram_eq (wedgeVertexInl u₁)
  rw [(pointedWedgeRaylessCombIso_def G₁ G₂ v₁ v₂).1, Equiv.refl_apply] at h
  rw [← h, vertexGeodesicDiagram_pointedWedge_inl]

/-- Vertex-level right-branch decomposition of `vertexGeodesicDiagram` on `pointedWedgeRayless`. -/
theorem vertexGeodesicDiagram_pointedWedgeRayless_inr (u₂ : V₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).vertexGeodesicDiagram
        (wedgeVertexInr v₁ v₂ u₂) =
      ((G₁.vertexGeodesicDiagram v₁).shift
          (dist (Point.vertex u₂ : G₂.Point) (.vertex v₂))).union
        (G₂.vertexGeodesicDiagram u₂) := by
  have h := (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).vertexGeodesicDiagram_eq
    (wedgeVertexInr v₁ v₂ u₂)
  rw [(pointedWedgeRaylessCombIso_def G₁ G₂ v₁ v₂).1, Equiv.refl_apply] at h
  rw [← h, vertexGeodesicDiagram_pointedWedge_inr]

/-- Arbitrary-basepoint left-branch decomposition of `geodesicDiagram` on `pointedWedgeRayless`:
at `x₁ ∈ G₁`, the diagram equals `G₁.geodesicDiagram x₁` union
`G₂.vertexGeodesicDiagram v₂` shifted by `dist x₁ (.vertex v₁)`. -/
theorem geodesicDiagram_pointedWedgeRayless_inl (x₁ : G₁.Point) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).geodesicDiagram
        (G₁.pointedWedgeRaylessInl G₂ v₁ v₂ x₁) =
      (G₁.geodesicDiagram x₁).union
        ((G₂.vertexGeodesicDiagram v₂).shift (dist x₁ (.vertex v₁))) := by
  classical
  cases x₁ with
  | vertex u₁ =>
    rw [pointedWedgeRaylessInl_vertex, geodesicDiagram_vertex, geodesicDiagram_vertex]
    exact vertexGeodesicDiagram_pointedWedgeRayless_inl G₁ G₂ v₁ v₂ u₁
  | ray r _ => exact r.elim
  | edge e₁ s =>
    rw [pointedWedgeRaylessInl_edge,
      (G₁.pointedWedgeRayless G₂ v₁ v₂).geodesicDiagram_edge (.inl e₁) s,
      G₁.geodesicDiagram_edge e₁ s]
    have : Fact ((G₁.pointedWedgeRayless G₂ v₁ v₂).subdivideEdge
        (.inl e₁) s.1 s.2).IsPreconnected :=
      ⟨isPreconnected_subdivideEdge _ _ _ _ Fact.out⟩
    let φ := subdividePointedWedgeRaylessInlIso G₁ G₂ v₁ v₂ e₁ s.1 s.2
    have hφ := φ.vertexGeodesicDiagram_eq none
    have hnone : φ.vEquiv none = wedgeVertexInl none := rfl
    rw [hnone] at hφ
    rw [← hφ, vertexGeodesicDiagram_pointedWedgeRayless_inl
      (G₁.subdivideEdge e₁ s.1 s.2) G₂ (some v₁) v₂ none]
    have hdist := (G₁.subdivideEdgeIsometryEquiv e₁ s.1 s.2).dist_eq (.vertex none)
      (.vertex (some v₁))
    rw [subdivideEdgeIsometryEquiv_vertex_none, subdivideEdgeIsometryEquiv_vertex_some] at hdist
    rw [hdist]

/-- Arbitrary-basepoint right-branch decomposition of `geodesicDiagram` on `pointedWedgeRayless`:
at `x₂ ∈ G₂`, the diagram equals `G₁.vertexGeodesicDiagram v₁` shifted by
`dist x₂ (.vertex v₂)` union `G₂.geodesicDiagram x₂`. -/
theorem geodesicDiagram_pointedWedgeRayless_inr (x₂ : G₂.Point) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).geodesicDiagram
        (G₁.pointedWedgeRaylessInr G₂ v₁ v₂ x₂) =
      ((G₁.vertexGeodesicDiagram v₁).shift (dist x₂ (.vertex v₂))).union
        (G₂.geodesicDiagram x₂) := by
  have h := (pointedWedgeRaylessSwapIso G₁ G₂ v₁ v₂).geodesicDiagram_eq
    (G₁.pointedWedgeRaylessInr G₂ v₁ v₂ x₂)
  rw [pointedWedgeRaylessSwapIso_pointEquiv_inr] at h
  rw [← h, geodesicDiagram_pointedWedgeRayless_inl G₂ G₁ v₂ v₁ x₂, union_comm]

end RaylessWedgeDiagrams

/-- `Fact` instance witnessing walk-preconnectedness of `attachLeafSegment`. -/
instance instFactIsPreconnectedAttachLeafSegment {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected] (v₀ : V) (L : ℝ) (hL : 0 < L) :
    Fact (G.attachLeafSegment v₀ L hL).IsPreconnected :=
  ⟨(isConnected_attachLeafSegment G v₀ L hL Fact.out).isPreconnected⟩

section AttachLeafDiagrams
variable {V BEdge : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Empty)
  [Fact G.IsPreconnected] (v₀ : V) (L : ℝ) (hL : 0 < L)

/-- Attaching a pendant leaf segment preserves `geodesicDiagram` at every point of `G`. -/
theorem geodesicDiagram_attachLeafSegment_inl (x : G.Point) :
    (G.attachLeafSegment v₀ L hL).geodesicDiagram
        (G.pointedWedgeRaylessInl (segmentGraph L hL) v₀ false x) =
      G.geodesicDiagram x := by
  change (G.pointedWedgeRayless (segmentGraph L hL) v₀ false).geodesicDiagram
      (G.pointedWedgeRaylessInl (segmentGraph L hL) v₀ false x) = _
  rw [geodesicDiagram_pointedWedgeRayless_inl, vertexGeodesicDiagram_segmentGraph,
    shift_empty, union_empty]

/-- At every point `y` of an attached pendant leaf segment, `geodesicDiagram` equals
`G.vertexGeodesicDiagram v₀` shifted diagonally by `dist y (.vertex false)`. -/
theorem geodesicDiagram_attachLeafSegment_inr (y : (segmentGraph L hL).Point) :
    (G.attachLeafSegment v₀ L hL).geodesicDiagram
        (G.pointedWedgeRaylessInr (segmentGraph L hL) v₀ false y) =
      (G.vertexGeodesicDiagram v₀).shift (dist y (.vertex false)) := by
  change (G.pointedWedgeRayless (segmentGraph L hL) v₀ false).geodesicDiagram
      (G.pointedWedgeRaylessInr (segmentGraph L hL) v₀ false y) = _
  rw [geodesicDiagram_pointedWedgeRayless_inr, geodesicDiagram_segmentGraph, union_empty]

end AttachLeafDiagrams
end PointedWedgeDecomposition

/-! ### 3. Exact Lifespans on Trees of Loops -/

section TreeOfLoopsLifespans

private lemma exists_ofFamily_union_pointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Fintype BEdge₁] [Fintype BEdge₂]
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂)
    {p₁ : Fin (Module.finrank (ZMod 2) G₁.cycleSpace) → ℝ} (hp₁ : ∀ i, 0 ≤ p₁ i)
    {p₂ : Fin (Module.finrank (ZMod 2) G₂.cycleSpace) → ℝ} (hp₂ : ∀ j, 0 ≤ p₂ j) :
    ∃ p : Fin (Module.finrank (ZMod 2)
        (G₁.pointedWedgeRayless G₂ v₁ v₂).cycleSpace) → ℝ,
      (∀ k, 0 ≤ p k) ∧
      (PlanarDiagramSpace.ofFamily
          (fun i ↦ (p₁ i, p₁ i + G₁.halfShortestLoopLengths i))).union
        (PlanarDiagramSpace.ofFamily
          (fun j ↦ (p₂ j, p₂ j + G₂.halfShortestLoopLengths j))) =
        PlanarDiagramSpace.ofFamily (fun k ↦
          (p k, p k + (G₁.pointedWedgeRayless G₂ v₁ v₂).halfShortestLoopLengths k)) := by
  let W := G₁.pointedWedgeRayless G₂ v₁ v₂
  let hdim := finrank_cycleSpace_pointedWedgeRayless G₁ G₂ v₁ v₂
  let σ := Tuple.sort (Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths)
  let e : Fin (Module.finrank (ZMod 2) W.cycleSpace) ≃
      Fin (Module.finrank (ZMod 2) G₁.cycleSpace) ⊕
        Fin (Module.finrank (ZMod 2) G₂.cycleSpace) :=
    ((finCongr hdim).trans σ).trans finSumFinEquiv.symm
  refine ⟨fun k ↦ Sum.elim p₁ p₂ (e k), fun k ↦ ?_, ?_⟩
  · dsimp only
    rcases e k with i | j
    · exact hp₁ i
    · exact hp₂ j
  rw [union_ofFamily, ← ofFamily_comp_equiv _ e]
  congr 1; funext k
  have hhalf : W.halfShortestLoopLengths k =
      Sum.elim G₁.halfShortestLoopLengths G₂.halfShortestLoopLengths (e k) := by
    have hk :=
      halfShortestLoopLengths_pointedWedgeRayless_eq_sort G₁ G₂ v₁ v₂ (Fin.cast hdim k)
    rw [Fin.cast_cast, Fin.cast_refl, id_eq] at hk
    rw [hk]
    change Fin.append G₁.halfShortestLoopLengths G₂.halfShortestLoopLengths
        (σ (Fin.cast hdim k)) =
      Sum.elim G₁.halfShortestLoopLengths G₂.halfShortestLoopLengths
        (finSumFinEquiv.symm (σ (Fin.cast hdim k)))
    rcases hx : finSumFinEquiv.symm (σ (Fin.cast hdim k)) with i | j
    · rw [← Equiv.apply_symm_apply finSumFinEquiv (σ (Fin.cast hdim k)), hx]
      simp
    · rw [← Equiv.apply_symm_apply finSumFinEquiv (σ (Fin.cast hdim k)), hx]
      simp
  rw [hhalf]
  dsimp only [Function.comp_apply]
  rcases hek : e k with i | j <;> rfl

/-- On every tree of loops `G` and at every basepoint `v : G.Point`, there exist nonnegative shifts
`p : Fin (finrank (ZMod 2) G.cycleSpace) → ℝ` such that
`G.geodesicDiagram v = {(p i, p i + G.halfShortestLoopLengths i)}`. -/
theorem IsTreeOfLoops.exists_geodesicDiagram_eq_ofFamily {V BEdge : Type*} [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} [Fact G.IsPreconnected]
    (hG : G.IsTreeOfLoops) (v : G.Point) :
    ∃ p : Fin (Module.finrank (ZMod 2) G.cycleSpace) → ℝ,
      (∀ i, 0 ≤ p i) ∧
      G.geodesicDiagram v =
        PlanarDiagramSpace.ofFamily (fun i ↦ (p i, p i + G.halfShortestLoopLengths i)) := by
  let P : ∀ {V₀ BEdge₀ : Type}, MetricGraph V₀ BEdge₀ Empty → Prop :=
    fun {V₀ BEdge₀} G₀ ↦
      ∃ (_ : Fact G₀.IsPreconnected) (_ : Fintype BEdge₀),
        ∀ v₀ : G₀.Point,
          ∃ p : Fin (Module.finrank (ZMod 2) G₀.cycleSpace) → ℝ,
            (∀ i, 0 ≤ p i) ∧
            G₀.geodesicDiagram v₀ =
              PlanarDiagramSpace.ofFamily (fun i ↦ (p i, p i + G₀.halfShortestLoopLengths i))
  refine hG.induction (P := P) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨⟨isPreconnected_trivialTree⟩, inferInstance,
      fun v₀ ↦ ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩⟩
    have : IsEmpty (Fin (Module.finrank (ZMod 2) trivialTree.cycleSpace)) := by
      rw [finrank_cycleSpace_trivialTree]; infer_instance
    rw [geodesicDiagram_trivialTree, ofFamily_of_isEmpty]
  · intro L hL
    refine ⟨⟨isPreconnected_segmentGraph L hL⟩, inferInstance,
      fun v₀ ↦ ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩⟩
    have : IsEmpty (Fin (Module.finrank (ZMod 2) (segmentGraph L hL).cycleSpace)) := by
      rw [finrank_cycleSpace_segmentGraph L hL]; infer_instance
    rw [geodesicDiagram_segmentGraph, ofFamily_of_isEmpty]
  · intro L hL
    refine ⟨⟨isPreconnected_cycleGraph L hL⟩, inferInstance,
      fun v₀ ↦ ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩⟩
    rw [geodesicDiagram_cycleGraph L hL v₀,
      ← ofFamily_comp_equiv _ (finCongr (finrank_cycleSpace_cycleGraph L hL))]
    congr 1; funext i
    rw [Function.comp_apply, halfShortestLoopLengths_cycleGraph, zero_add, yAxisPoint_def]
  · intro V₁ E₁ V₂ E₂ G₁ G₂ v₁ v₂ ih₁ ih₂
    obtain ⟨_, _, h₁⟩ := ih₁
    obtain ⟨_, _, h₂⟩ := ih₂
    refine ⟨inferInstance, inferInstance, fun w ↦ ?_⟩
    rcases pointedWedgeRayless_point_mem_range_inl_or_inr G₁ G₂ v₁ v₂ w with
      ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩
    · obtain ⟨p₁, hp₁, hD₁⟩ := h₁ x₁
      obtain ⟨p₂, hp₂, hD₂⟩ := h₂ (.vertex v₂)
      have hshift :
          (G₂.vertexGeodesicDiagram v₂).shift (dist x₁ (.vertex v₁)) =
            ofFamily (fun j ↦
              (p₂ j + dist x₁ (.vertex v₁),
                p₂ j + dist x₁ (.vertex v₁) + G₂.halfShortestLoopLengths j)) := by
        rw [← geodesicDiagram_vertex, hD₂, shift_ofFamily]
        congr 1; funext j
        exact Prod.ext rfl (by simp only [Function.comp_apply, shiftPoint_snd]; ring)
      obtain ⟨p, hp, hU⟩ := exists_ofFamily_union_pointedWedgeRayless G₁ G₂ v₁ v₂ hp₁
        (fun j ↦ add_nonneg (hp₂ j) (dist_nonneg (x := x₁) (y := .vertex v₁)))
      refine ⟨p, hp, ?_⟩
      rw [geodesicDiagram_pointedWedgeRayless_inl, hD₁, hshift, hU]
    · obtain ⟨p₁, hp₁, hD₁⟩ := h₁ (.vertex v₁)
      obtain ⟨p₂, hp₂, hD₂⟩ := h₂ x₂
      have hshift :
          (G₁.vertexGeodesicDiagram v₁).shift (dist x₂ (.vertex v₂)) =
            ofFamily (fun i ↦
              (p₁ i + dist x₂ (.vertex v₂),
                p₁ i + dist x₂ (.vertex v₂) + G₁.halfShortestLoopLengths i)) := by
        rw [← geodesicDiagram_vertex, hD₁, shift_ofFamily]
        congr 1; funext i
        exact Prod.ext rfl (by simp only [Function.comp_apply, shiftPoint_snd]; ring)
      obtain ⟨p, hp, hU⟩ := exists_ofFamily_union_pointedWedgeRayless G₁ G₂ v₁ v₂
        (fun i ↦ add_nonneg (hp₁ i) (dist_nonneg (x := x₂) (y := .vertex v₂))) hp₂
      refine ⟨p, hp, ?_⟩
      rw [geodesicDiagram_pointedWedgeRayless_inr, hD₂, hshift, hU]
  · intro V₀ E₀ G₀ e₀ t₀ ht₀ ih
    obtain ⟨_, _, h₀⟩ := ih
    classical
    refine ⟨inferInstance, inferInstance, fun w ↦ ?_⟩
    obtain ⟨p₀, hp₀, hD₀⟩ := h₀ (G₀.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ w)
    let hdim := G₀.finrank_cycleSpace_subdivideEdge e₀ t₀ ht₀
    refine ⟨fun i ↦ p₀ (Fin.cast hdim i), fun i ↦ hp₀ _, ?_⟩
    rw [geodesicDiagram_subdivideEdge G₀ e₀ t₀ ht₀ w, hD₀,
      ← ofFamily_comp_equiv _ (finCongr hdim)]
    congr 1; funext i
    simp only [Function.comp_apply, finCongr_apply, halfShortestLoopLengths_subdivideEdge]
  · intro V₀ E₀ G₀ φ hP
    obtain ⟨_, _, h₀⟩ := hP
    obtain ⟨p₀, hp₀, hD₀⟩ := h₀ (φ.pointEquiv v)
    refine ⟨fun i ↦ p₀ (Fin.cast φ.finrank_cycleSpace_eq i), fun i ↦ hp₀ _, ?_⟩
    rw [← φ.geodesicDiagram_eq v, hD₀,
      ← ofFamily_comp_equiv _ (finCongr φ.finrank_cycleSpace_eq)]
    congr 1; funext i
    simp only [Function.comp_apply, finCongr_apply, φ.halfShortestLoopLengths_eq]

/-- On every tree of loops `G`, the lifespan projection of `G.geodesicDiagram v` is basepoint-
independent and equals `{(0, G.halfShortestLoopLengths i)}`. -/
theorem IsTreeOfLoops.lifespanProjection_geodesicDiagram {V BEdge : Type*} [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} [Fact G.IsPreconnected]
    (hG : G.IsTreeOfLoops) (v : G.Point) :
    PlanarDiagramSpace.lifespanProjection (G.geodesicDiagram v) =
      PlanarDiagramSpace.ofFamily (yAxisPoint ∘ G.halfShortestLoopLengths) := by
  obtain ⟨p, _, hp⟩ := hG.exists_geodesicDiagram_eq_ofFamily v
  rw [hp, PlanarDiagramSpace.lifespanProjection_ofFamily]
  congr 1; funext i
  simp [add_sub_cancel_left]

/-- For any two trees of loops `G₁, G₂` and arbitrary basepoints `v₁, v₂`, the bottleneck
distance between their half-shortest-loop $y$-axis diagrams lower-bounds the bottleneck distance
between `G₁.geodesicDiagram v₁` and `G₂.geodesicDiagram v₂`. -/
theorem IsTreeOfLoops.dist_halfShortestLoopLengths_le_dist_geodesicDiagram
    {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (hG₁ : G₁.IsTreeOfLoops) (hG₂ : G₂.IsTreeOfLoops)
    (v₁ : G₁.Point) (v₂ : G₂.Point) :
    dist (PlanarDiagramSpace.ofFamily (yAxisPoint ∘ G₁.halfShortestLoopLengths))
        (PlanarDiagramSpace.ofFamily (yAxisPoint ∘ G₂.halfShortestLoopLengths)) ≤
      dist (G₁.geodesicDiagram v₁) (G₂.geodesicDiagram v₂) := by
  rw [← hG₁.lifespanProjection_geodesicDiagram v₁,
    ← hG₂.lifespanProjection_geodesicDiagram v₂]
  exact PlanarDiagramSpace.dist_lifespanProjection_le _ _

/-- For any two trees of loops `G₁, G₂`, the bottleneck distance between their
half-shortest-loop $y$-axis diagrams lower-bounds `persistenceDistortionDist G₁ G₂`. -/
theorem IsTreeOfLoops.dist_halfShortestLoopLengths_le_persistenceDistortionDist
    {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (hG₁ : G₁.IsTreeOfLoops) (hG₂ : G₂.IsTreeOfLoops) :
    dist (PlanarDiagramSpace.ofFamily (yAxisPoint ∘ G₁.halfShortestLoopLengths))
        (PlanarDiagramSpace.ofFamily (yAxisPoint ∘ G₂.halfShortestLoopLengths)) ≤
      persistenceDistortionDist G₁ G₂ := by
  have : Fact G₁.IsConnected := ⟨hG₁.isConnected⟩
  have : Fact G₂.IsConnected := ⟨hG₂.isConnected⟩
  obtain ⟨v₁⟩ := hG₁.isConnected.1
  convert le_persistenceDistortionDist_of_forall_le_dist G₁ G₂ (x₁ := .vertex v₁)
    (fun v₂ ↦
      hG₁.dist_halfShortestLoopLengths_le_dist_geodesicDiagram hG₂ (.vertex v₁) v₂)

end TreeOfLoopsLifespans

/-! ### 4. Nontrivial Shifted Pointed-Wedge Witness -/

section NontrivialWitness

/-- Positive nontrivial witness of a pointed-wedge tree of loops (`cycleGraph 2` with an attached
unit leaf segment): its geodesic diagram at the leaf tip is the strictly shifted nonempty diagram
`{(1, 2)}` (distinct from `empty` and from the hub diagram `{(0, 1)}`), while `lifespanProjection`
recovers the $y$-axis loop half-length `{(0, 1)}`. -/
theorem exists_pointedWedgeRayless_geodesicDiagram_shifted_nontrivial :
    ∃ (W : MetricGraph (WedgeVertex PUnit.{1} Bool false) (Fin 1 ⊕ PUnit.{1}) Empty)
      (_ : Nontrivial W.Point) (_ : Fact W.IsPreconnected) (u w : W.Point),
      W.IsTreeOfLoops ∧
      W.geodesicDiagram u = PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ (0, 1)) ∧
      W.geodesicDiagram w = PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ (1, 2)) ∧
      W.geodesicDiagram w ≠ PlanarDiagramSpace.empty ∧
      W.geodesicDiagram w ≠ W.geodesicDiagram u ∧
      PlanarDiagramSpace.lifespanProjection (W.geodesicDiagram w) =
        PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ yAxisPoint 1) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  let C := cycleGraph 2 h2
  let I := segmentGraph 1 zero_lt_one
  let W := C.attachLeafSegment () 1 zero_lt_one
  let u : W.Point := C.pointedWedgeRaylessInl I () false (.vertex ())
  let w : W.Point := C.pointedWedgeRaylessInr I () false (.vertex true)
  have hnt : Nontrivial W.Point := ⟨⟨u, w, fun h ↦ by
    have h1 : u = .vertex (.inl ()) := pointedWedgeRaylessInl_vertex C I () false ()
    have h2' : w = .vertex (wedgeVertexInr () false true) :=
      pointedWedgeRaylessInr_vertex C I () false true
    rw [h1, h2', wedgeVertexInr_of_ne () Bool.false_ne_true.symm] at h
    cases h⟩⟩
  have hTree : W.IsTreeOfLoops :=
    isTreeOfLoops_attachLeafSegment (isTreeOfLoops_cycleGraph 2 h2) () 1 zero_lt_one
  have hu : W.geodesicDiagram u = PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ (0, 1)) := by
    rw [geodesicDiagram_attachLeafSegment_inl, geodesicDiagram_cycleGraph]
    congr 1; funext _; rw [yAxisPoint_def]; norm_num
  have hw : W.geodesicDiagram w = PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ (1, 2)) := by
    rw [geodesicDiagram_attachLeafSegment_inr, vertexGeodesicDiagram_cycleGraph,
      dist_comm (Point.vertex true : I.Point), dist_segmentGraph_false_true, shift_ofFamily]
    congr 1; funext _; simp only [Function.comp_apply, shiftPoint_def]; ext <;> norm_num
  have hne_empty : W.geodesicDiagram w ≠ PlanarDiagramSpace.empty := by
    intro h
    have hcnt :=
      congrArg (Multiset.count ((1 : ℝ), (2 : ℝ)) ∘ PlanarDiagramSpace.offDiagMultiset) h
    simp only [Function.comp_apply, hw, offDiagMultiset_empty, Multiset.count_zero,
      offDiagMultiset_ofFamily, AlgebraicTopology.offDiagMultiset_def, Multiset.count_filter,
      ite_eq_left (by norm_num : (1 : ℝ) ≠ 2)] at hcnt
    simp at hcnt
  have hne_u : W.geodesicDiagram w ≠ W.geodesicDiagram u := by
    intro h
    have hcnt :=
      congrArg (Multiset.count ((1 : ℝ), (2 : ℝ)) ∘ PlanarDiagramSpace.offDiagMultiset) h
    simp only [Function.comp_apply, hw, hu, offDiagMultiset_ofFamily,
      AlgebraicTopology.offDiagMultiset_def, Multiset.count_filter,
      ite_eq_left (by norm_num : (1 : ℝ) ≠ 2)] at hcnt
    simp at hcnt
  have hlife : PlanarDiagramSpace.lifespanProjection (W.geodesicDiagram w) =
      PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ yAxisPoint 1) := by
    rw [hw, lifespanProjection_ofFamily]
    congr 1; funext _; norm_num
  exact ⟨W, hnt, inferInstance, u, w, hTree, hu, hw, hne_empty, hne_u, hlife⟩

end NontrivialWitness
end MetricGraph
