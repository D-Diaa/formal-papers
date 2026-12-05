module

public import PaperLib.Analysis.MetricGraph.GeodesicPersistence
public import Mathlib.Topology.MetricSpace.GromovHausdorff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Basepoint Geodesic Persistence Distortion, Subdivision Invariance, and Generic Density

Develops arbitrary-basepoint geodesic extended persistence diagrams, the persistence distortion map
and Hausdorff distortion distance on finite rayless metric multigraphs, subdivision and
combinatorial-isomorphism invariance, global $2$-Lipschitz continuity, compactness and minimax
Hausdorff formulas, same-skeleton edge-length perturbation bounds, and base-$3$ strictly generic
perturbation density.

## Main declarations

- Diagrams & distortion: `MetricGraph.geodesicDiagram`,
  `MetricGraph.card_offDiag_geodesicDiagram_eq_finrank`,
  `MetricGraph.card_offDiag_geodesicDiagram_eq_bettiNumber`,
  `MetricGraph.persistenceDistortionMap`, `MetricGraph.persistenceDistortionSet`,
  `MetricGraph.persistenceDistortionDist`
- Subdivision & `CombIso` invariance: `MetricGraph.vertexGeodesicDiagram_subdivideEdge_some`,
  `MetricGraph.geodesicDiagram_subdivideEdge_vertex`, `MetricGraph.geodesicDiagram_subdivideEdge`,
  `MetricGraph.persistenceDistortionSet_subdivideEdge`, `MetricGraph.CombIso.geodesicDiagram_eq`,
  `MetricGraph.CombIso.persistenceDistortionSet_eq`,
  `MetricGraph.CombIso.persistenceDistortionDist_congr`,
  `MetricGraph.CombIso.persistenceDistortionDist_eq_zero`
- $2$-Lipschitz distortion, compactness & minimax Hausdorff:
  `MetricGraph.dist_geodesicDiagram_le_two_mul_dist`,
  `MetricGraph.lipschitzWith_two_geodesicDiagram`,
  `MetricGraph.lipschitzWith_two_persistenceDistortionMap`,
  `MetricGraph.continuous_geodesicDiagram`, `MetricGraph.isCompact_persistenceDistortionSet`,
  `MetricGraph.persistenceDistortionDist_triangle`,
  `MetricGraph.persistenceDistortionDist_eq_zero_iff`,
  `MetricGraph.le_persistenceDistortionDist_of_forall_le_dist`,
  `MetricGraph.persistenceDistortionDist_le_of_forall_exists_le`,
  `MetricGraph.persistenceDistortionDist_eq_max_sSup_sInf`
- Skeleton perturbation & base-$3$ strictly generic density:
  `MetricGraph.abs_dist_vertex_sub_le_of_same_skeleton`,
  `MetricGraph.dist_vertexGeodesicDiagram_ofEdgeLen_le`,
  `MetricGraph.persistenceDistortionDist_ofEdgeLen_le`, `MetricGraph.ghDist_ofEdgeLen_le`,
  `MetricGraph.halfShortestLoopLengths_perturb_abs_le`,
  `MetricGraph.exists_isStrictlyGenericFrom_approx`, `MetricGraph.exists_isGenericFrom_approx`,
  `MetricGraph.exists_persistenceDistortionDist_pos_nontrivial`
-/

@[expose] public section

namespace MetricGraph

open AlgebraicTopology PlanarDiagramSpace Submodule

/-! ### Private Subdivision Cycle-Space & Multiplicity Helpers -/

section PrivateSubdivisionHelpers

private lemma vertexGeodesicDiagram_eq_of_linearEquiv
    {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (e : G₁.cycleSpace ≃ₗ[ZMod 2] G₂.cycleSpace) (v₁ : V₁) (v₂ : V₂)
    (hSub : ∀ d, Submodule.map e.toLinearMap (G₁.geodesicSublevel v₁ d) = G₂.geodesicSublevel v₂ d)
    (hSSub : ∀ d, Submodule.map e.toLinearMap (G₁.geodesicStrictSublevel v₁ d) =
      G₂.geodesicStrictSublevel v₂ d)
    (hSup : ∀ b, Submodule.map e.toLinearMap (G₁.geodesicSuperlevel v₁ b) =
      G₂.geodesicSuperlevel v₂ b)
    (hSSup : ∀ b, Submodule.map e.toLinearMap (G₁.geodesicStrictSuperlevel v₁ b) =
      G₂.geodesicStrictSuperlevel v₂ b) :
    G₂.vertexGeodesicDiagram v₂ = G₁.vertexGeodesicDiagram v₁ := by
  classical
  apply offDiagMultiset_injective; ext ⟨b, d⟩
  by_cases hbd : b ≠ d
  · rw [G₂.count_offDiagMultiset_vertexGeodesicDiagram v₂ hbd,
      G₁.count_offDiagMultiset_vertexGeodesicDiagram v₁ hbd]
    have hdim : ∀ (U₁ W₁ : Submodule (ZMod 2) G₁.cycleSpace)
        (U₂ W₂ : Submodule (ZMod 2) G₂.cycleSpace),
        Submodule.map e.toLinearMap U₁ = U₂ → Submodule.map e.toLinearMap W₁ = W₂ →
        Module.finrank (ZMod 2) ↥(U₂ ⊓ W₂) = Module.finrank (ZMod 2) ↥(U₁ ⊓ W₁) := by
      intro U₁ W₁ U₂ W₂ hU hW
      have hinf : Submodule.map e.toLinearMap (U₁ ⊓ W₁) = U₂ ⊓ W₂ := by
        rw [← hU, ← hW]; ext x; simp only [Submodule.mem_map, Submodule.mem_inf]
        exact ⟨by rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨y, h1, rfl⟩, ⟨y, h2, rfl⟩⟩,
          by rintro ⟨⟨y1, h1, e1⟩, ⟨y2, h2, e2⟩⟩
             cases e.injective (e1.trans e2.symm); exact ⟨y1, ⟨h1, h2⟩, e1⟩⟩
      rw [← hinf]; exact LinearEquiv.finrank_map_eq e (U₁ ⊓ W₁)
    rw [hdim _ _ _ _ (hSub d) (hSup b), hdim _ _ _ _ (hSSub d) (hSup b),
      hdim _ _ _ _ (hSub d) (hSSup b), hdim _ _ _ _ (hSSub d) (hSSup b)]
  · rw [G₂.vertexGeodesicDiagram_def, G₁.vertexGeodesicDiagram_def, ofOppositeWeightPair_def,
      ofOppositeWeightPair_def, offDiagMultiset_ofFamily, offDiagMultiset_ofFamily,
      AlgebraicTopology.offDiagMultiset_def, AlgebraicTopology.offDiagMultiset_def,
      Multiset.count_filter, Multiset.count_filter, ite_eq_right hbd, ite_eq_right hbd]

private def subdivideChainFun {BEdge : Type*} (e₀ : BEdge) (c : BEdge → ZMod 2) :
    SubdivideEdgeIdx e₀ → ZMod 2
  | .inl e => c e.1
  | .inr _ => c e₀

section SubdivCycle
variable {V BEdge Ray : Type*} [Fintype BEdge] [DecidableEq BEdge]
  (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))

private lemma edgeBoundary_subdivideChainFun (c : BEdge → ZMod 2) :
    (G.subdivideEdge e₀ t₀ ht₀).edgeBoundary (subdivideChainFun e₀ c) =
      (G.edgeBoundary c).mapDomain some := by
  classical
  let S := G.subdivideEdge e₀ t₀ ht₀
  rw [S.edgeBoundary_def, G.edgeBoundary_def,
    show Finsupp.mapDomain (Option.some : V → Option V) _ =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) some _ from rfl, map_sum,
    Fintype.sum_sum_type, Fintype.sum_bool]
  have hsub : (∑ e : {e : BEdge // e ≠ e₀}, subdivideChainFun e₀ c (.inl e) •
      (Finsupp.single (S.src (.inl e)) (1 : ZMod 2) + Finsupp.single (S.tgt (.inl e)) 1)) =
      ∑ e ∈ Finset.univ.erase e₀, c e •
        (Finsupp.single (some (G.src e)) (1 : ZMod 2) + Finsupp.single (some (G.tgt e)) 1) :=
    Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hpair :
      c e₀ • (Finsupp.single (none : Option V) (1 : ZMod 2) + Finsupp.single (some (G.tgt e₀)) 1) +
      c e₀ • (Finsupp.single (some (G.src e₀)) (1 : ZMod 2) + Finsupp.single none 1) =
      c e₀ • (Finsupp.single (some (G.src e₀)) (1 : ZMod 2) +
        Finsupp.single (some (G.tgt e₀)) 1) := by
    rw [← smul_add]; congr 1; ext v; simp only [Finsupp.coe_add, Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (Finsupp.single (none : Option V) (1 : ZMod 2) v)
  rw [hsub]
  simp only [S, subdivideChainFun, subdivideEdge_src_inr_true, subdivideEdge_tgt_inr_true,
    subdivideEdge_src_inr_false, subdivideEdge_tgt_inr_false]
  rw [hpair, Finset.sum_erase_add Finset.univ _ (Finset.mem_univ e₀)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change _ = Finsupp.mapDomain some _
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]

private lemma subdivideEdge_cycle_false_eq_true (z : (G.subdivideEdge e₀ t₀ ht₀).cycleSpace) :
    z.1 (.inr false) = z.1 (.inr true) := by
  classical
  let S := G.subdivideEdge e₀ t₀ ht₀
  have hz : S.edgeBoundary z.1 none = 0 := by rw [(S.mem_cycleSpace_iff z.1).mp z.2]; rfl
  rw [S.edgeBoundary_apply z.1 none, Fintype.sum_sum_type, Fintype.sum_bool] at hz
  simp only [S, subdivideEdge_src_inl, subdivideEdge_tgt_inl, subdivideEdge_src_inr_false,
    subdivideEdge_tgt_inr_false, subdivideEdge_src_inr_true, subdivideEdge_tgt_inr_true,
    reduceCtorEq, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero] at hz
  exact (CharTwo.add_eq_zero.mp hz).symm

private noncomputable def subdivideEdgeCycleSpaceEquiv :
    G.cycleSpace ≃ₗ[ZMod 2] (G.subdivideEdge e₀ t₀ ht₀).cycleSpace :=
  let S := G.subdivideEdge e₀ t₀ ht₀
  have hinv (z : S.cycleSpace) : subdivideChainFun e₀
      (fun e ↦ if he : e = e₀ then z.1 (.inr false) else z.1 (.inl ⟨e, he⟩)) = z.1 :=
    funext fun e' ↦ by
      rcases e' with ⟨e, he⟩ | (false | true)
      · simp [subdivideChainFun, he]
      · simp [subdivideChainFun]
      · simpa [subdivideChainFun] using subdivideEdge_cycle_false_eq_true G e₀ t₀ ht₀ z
  { toFun := fun z ↦ ⟨subdivideChainFun e₀ z.1, (S.mem_cycleSpace_iff _).mpr (by
      rw [edgeBoundary_subdivideChainFun G e₀ t₀ ht₀ z.1, (G.mem_cycleSpace_iff z.1).mp z.2,
        Finsupp.mapDomain_zero])⟩
    invFun := fun z ↦ ⟨fun e ↦ if he : e = e₀ then z.1 (.inr false) else z.1 (.inl ⟨e, he⟩),
      (G.mem_cycleSpace_iff _).mpr (Finsupp.mapDomain_injective (Option.some_injective V) (by
        rw [← edgeBoundary_subdivideChainFun G e₀ t₀ ht₀, hinv z, (S.mem_cycleSpace_iff z.1).mp z.2,
          Finsupp.mapDomain_zero]))⟩
    map_add' := fun _ _ ↦ Subtype.ext (funext fun e' ↦ by rcases e' with _ | _ <;> rfl)
    map_smul' := fun _ _ ↦ Subtype.ext (funext fun e' ↦ by rcases e' with _ | _ <;> rfl)
    left_inv := fun z ↦ Subtype.ext (funext fun e ↦ by
      by_cases he : e = e₀ <;> simp [subdivideChainFun, he])
    right_inv := fun z ↦ Subtype.ext (hinv z) }

private lemma map_subdivideEdge_supportFilter {P₁ : BEdge → Prop} {P₂ : SubdivideEdgeIdx e₀ → Prop}
    (hInl : ∀ e : {e : BEdge // e ≠ e₀}, P₂ (.inl e) ↔ P₁ e.1)
    (hInr : (P₂ (.inr false) ∧ P₂ (.inr true)) ↔ P₁ e₀) :
    Submodule.map (subdivideEdgeCycleSpaceEquiv G e₀ t₀ ht₀).toLinearMap
        (supportFilterSubmodule G.cycleSpace P₁) =
      supportFilterSubmodule (G.subdivideEdge e₀ t₀ ht₀).cycleSpace P₂ := by
  let e := subdivideEdgeCycleSpaceEquiv G e₀ t₀ ht₀
  ext z₂; rw [Submodule.mem_map, mem_supportFilterSubmodule_iff]
  refine ⟨?_, fun hz₂ ↦ ⟨e.symm z₂, ?_, e.apply_symm_apply z₂⟩⟩
  · rintro ⟨z₁, hz₁, rfl⟩ (e'' | (false | true)) he'
    · exact (hInl e'').mpr (hz₁ e''.1 he')
    · exact (hInr.mpr (hz₁ e₀ he')).1
    · exact (hInr.mpr (hz₁ e₀ he')).2
  · intro e₁ he₁
    by_cases h : e₁ = e₀
    · subst h
      have hf : z₂.1 (.inr false) ≠ 0 := by simpa [e, subdivideEdgeCycleSpaceEquiv] using he₁
      exact hInr.mp ⟨hz₂ (.inr false) hf, hz₂ (.inr true)
        (by rwa [← subdivideEdge_cycle_false_eq_true G e₁ t₀ ht₀ z₂])⟩
    · exact (hInl ⟨e₁, h⟩).mp (hz₂ (.inl ⟨e₁, h⟩)
        (by simpa [e, subdivideEdgeCycleSpaceEquiv, h] using he₁))

end SubdivCycle

section SubdivDist
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
  (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))

private lemma subdivideEdge_dist_some_some (u w : V) :
    dist (Point.vertex (some u) : (G.subdivideEdge e₀ t₀ ht₀).Point) (.vertex (some w)) =
      dist (Point.vertex u : G.Point) (.vertex w) := by
  rw [← (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀).dist_eq, subdivideEdgeIsometryEquiv_vertex_some,
    subdivideEdgeIsometryEquiv_vertex_some]

private lemma subdivideEdge_dist_some_none (u : V) :
    dist (Point.vertex (some u) : (G.subdivideEdge e₀ t₀ ht₀).Point) (.vertex none) =
      min (dist (Point.vertex u : G.Point) (.vertex (G.src e₀)) + t₀)
        (dist (Point.vertex u : G.Point) (.vertex (G.tgt e₀)) + (G.edgeLen e₀ - t₀)) := by
  rw [← (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀).dist_eq, subdivideEdgeIsometryEquiv_vertex_some,
    subdivideEdgeIsometryEquiv_vertex_none, ← G.edgeMap_of_mem_Ioo e₀ ht₀]
  simpa [geodesicDist_def] using
    G.geodesicDist_vertex_edgeMap_eq_min u e₀ (Set.Ioo_subset_Icc_self ht₀)

private lemma subdivideEdge_geodesicEdgeMax_max (u : V) :
    max ((G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMax (some u) (.inr false))
        ((G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMax (some u) (.inr true)) =
      G.geodesicEdgeMax u e₀ := by
  rw [(G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMax_def,
    (G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMax_def, G.geodesicEdgeMax_def,
    subdivideEdge_src_inr_false, subdivideEdge_tgt_inr_false, subdivideEdge_edgeLen_inr_false,
    subdivideEdge_src_inr_true, subdivideEdge_tgt_inr_true, subdivideEdge_edgeLen_inr_true,
    subdivideEdge_dist_some_some, subdivideEdge_dist_some_some, subdivideEdge_dist_some_none]
  set a := dist (Point.vertex u : G.Point) (.vertex (G.src e₀))
  set b := dist (Point.vertex u : G.Point) (.vertex (G.tgt e₀)); set L := G.edgeLen e₀
  rcases le_total (a + t₀) (b + (L - t₀)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

private lemma subdivideEdge_geodesicEdgeMin_min (u : V) :
    min ((G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMin (some u) (.inr false))
        ((G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMin (some u) (.inr true)) =
      G.geodesicEdgeMin u e₀ := by
  rw [(G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMin_def,
    (G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMin_def, G.geodesicEdgeMin_def,
    subdivideEdge_src_inr_false, subdivideEdge_tgt_inr_false,
    subdivideEdge_src_inr_true, subdivideEdge_tgt_inr_true,
    subdivideEdge_dist_some_some, subdivideEdge_dist_some_some, subdivideEdge_dist_some_none]
  set a := dist (Point.vertex u : G.Point) (.vertex (G.src e₀))
  set b := dist (Point.vertex u : G.Point) (.vertex (G.tgt e₀))
  have hc : min a b ≤ min (a + t₀) (b + (G.edgeLen e₀ - t₀)) :=
    le_min (le_trans (min_le_left _ _) (by linarith [ht₀.1]))
      (le_trans (min_le_right _ _) (by linarith [ht₀.2]))
  exact le_antisymm (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _)))
    (le_min (le_min (min_le_left _ _) hc) (le_min hc (min_le_right _ _)))

end SubdivDist
end PrivateSubdivisionHelpers

/-! ### 1. Arbitrary-Basepoint Geodesic Diagrams and Persistence Distortion -/

section ArbitraryBasepointAndDistortion

/-- `Fact` instance witnessing combinatorial compactness of any finite-edge rayless metric
multigraph. -/
instance instFactIsCompactGraphOfFiniteRayless {V BEdge Ray : Type*} [Finite BEdge] [IsEmpty Ray]
    (G : MetricGraph V BEdge Ray) : Fact G.IsCompactGraph :=
  ⟨G.isCompactGraph_iff.mpr ⟨inferInstance, inferInstance⟩⟩

/-- Every connected, finite-edge, rayless metric multigraph has a compact point carrier. -/
instance instCompactSpacePoint {V BEdge Ray : Type*} [Finite BEdge] [IsEmpty Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] : CompactSpace G.Point :=
  G.compactSpace_of_isCompactGraph

/-- Vertex-level subdivision invariance of `vertexGeodesicDiagram`: subdividing an interior point
`t₀ ∈ (0, ℓ_{e₀})` preserves `vertexGeodesicDiagram` at every original vertex `u : V`. -/
theorem vertexGeodesicDiagram_subdivideEdge_some {V BEdge Ray : Type*} [Fintype BEdge]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) (u : V) :
    (G.subdivideEdge e₀ t₀ ht₀).vertexGeodesicDiagram (some u) = G.vertexGeodesicDiagram u := by
  have hM := subdivideEdge_geodesicEdgeMax_max G e₀ t₀ ht₀ u
  have hm := subdivideEdge_geodesicEdgeMin_min G e₀ t₀ ht₀ u
  have hM_inl : ∀ e : {e : BEdge // e ≠ e₀},
      (G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMax (some u) (.inl e) = G.geodesicEdgeMax u e.1 :=
    fun e ↦ by
      rw [(G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMax_def, G.geodesicEdgeMax_def,
        subdivideEdge_src_inl, subdivideEdge_tgt_inl, subdivideEdge_edgeLen_inl,
        subdivideEdge_dist_some_some, subdivideEdge_dist_some_some]
  have hm_inl : ∀ e : {e : BEdge // e ≠ e₀},
      (G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMin (some u) (.inl e) = G.geodesicEdgeMin u e.1 :=
    fun e ↦ by
      rw [(G.subdivideEdge e₀ t₀ ht₀).geodesicEdgeMin_def, G.geodesicEdgeMin_def,
        subdivideEdge_src_inl, subdivideEdge_tgt_inl,
        subdivideEdge_dist_some_some, subdivideEdge_dist_some_some]
  refine vertexGeodesicDiagram_eq_of_linearEquiv (subdivideEdgeCycleSpaceEquiv G e₀ t₀ ht₀) u
    (some u)
    (fun _ ↦ map_subdivideEdge_supportFilter G e₀ t₀ ht₀ (fun _ ↦ by rw [hM_inl])
      (by rw [← hM, max_le_iff]))
    (fun _ ↦ map_subdivideEdge_supportFilter G e₀ t₀ ht₀ (fun _ ↦ by rw [hM_inl])
      (by rw [← hM, max_lt_iff]))
    (fun _ ↦ map_subdivideEdge_supportFilter G e₀ t₀ ht₀ (fun _ ↦ by rw [hm_inl])
      (by rw [← hm, le_min_iff]))
    (fun _ ↦ map_subdivideEdge_supportFilter G e₀ t₀ ht₀ (fun _ ↦ by rw [hm_inl])
      (by rw [← hm, lt_min_iff]))

section GeodesicDiagramDef
variable {V BEdge : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Empty)
  [Fact G.IsPreconnected]

/-- Arbitrary-basepoint geodesic extended persistence diagram $\mathrm{Dg}_1(f_v) \in
\mathcal{D}_1$ for any point `v : G.Point` of a finite-edge rayless preconnected metric multigraph,
defined as `G.vertexGeodesicDiagram v₀` at vertices and via interior edge subdivision at edge
points. -/
noncomputable def geodesicDiagram : G.Point → PlanarDiagramSpace
  | .vertex v₀ => G.vertexGeodesicDiagram v₀
  | .edge e₀ s => by
    classical
    exact (G.subdivideEdge e₀ s.1 s.2).vertexGeodesicDiagram none
  | .ray r _ => r.elim

lemma geodesicDiagram_def [DecidableEq BEdge] (v : G.Point) :
    G.geodesicDiagram v = match v with
      | .vertex v₀ => G.vertexGeodesicDiagram v₀
      | .edge e₀ s => (G.subdivideEdge e₀ s.1 s.2).vertexGeodesicDiagram none
      | .ray r _ => r.elim := by
  cases v with
  | vertex _ => rfl
  | ray r _ => exact r.elim
  | edge e₀ s =>
    exact congrArg (fun inst : Fintype (SubdivideEdgeIdx e₀) ↦
      @MetricGraph.vertexGeodesicDiagram _ _ _ inst (G.subdivideEdge e₀ s.1 s.2) _ none)
      (Subsingleton.elim _ _)

@[simp, grind =] lemma geodesicDiagram_vertex (v₀ : V) :
    G.geodesicDiagram (.vertex v₀) = G.vertexGeodesicDiagram v₀ := rfl

@[simp, grind =] lemma geodesicDiagram_edge [DecidableEq BEdge] (e₀ : BEdge)
    (s : Set.Ioo (0 : ℝ) (G.edgeLen e₀)) :
    G.geodesicDiagram (.edge e₀ s) = (G.subdivideEdge e₀ s.1 s.2).vertexGeodesicDiagram none :=
  G.geodesicDiagram_def (.edge e₀ s)

/-- Every off-diagonal point count of `G.geodesicDiagram v` equals
`Module.finrank (ZMod 2) G.cycleSpace`. -/
theorem card_offDiag_geodesicDiagram_eq_finrank (v : G.Point) :
    Multiset.card (PlanarDiagramSpace.offDiagMultiset (G.geodesicDiagram v)) =
      Module.finrank (ZMod 2) G.cycleSpace := by
  classical
  cases v with
  | vertex v₀ => exact G.card_offDiag_vertexGeodesicDiagram_eq_finrank v₀
  | edge e₀ s =>
    rw [G.geodesicDiagram_edge e₀ s,
      (G.subdivideEdge e₀ s.1 s.2).card_offDiag_vertexGeodesicDiagram_eq_finrank none,
      (subdivideEdgeCycleSpaceEquiv G e₀ s.1 s.2).finrank_eq]
  | ray r _ => exact r.elim

/-- On a finite-vertex preconnected rayless graph, the off-diagonal cardinality of
`G.geodesicDiagram v` equals `G.bettiNumber` at every basepoint `v : G.Point`. -/
theorem card_offDiag_geodesicDiagram_eq_bettiNumber [Fintype V] (v : G.Point) :
    Multiset.card (PlanarDiagramSpace.offDiagMultiset (G.geodesicDiagram v)) = G.bettiNumber := by
  rw [G.card_offDiag_geodesicDiagram_eq_finrank v]
  cases v with
  | vertex v₀ => exact G.finrank_cycleSpace_eq_bettiNumber ⟨⟨v₀⟩, Fact.out⟩
  | edge e₀ _ => exact G.finrank_cycleSpace_eq_bettiNumber ⟨⟨G.src e₀⟩, Fact.out⟩
  | ray r _ => exact r.elim

/-- The persistence distortion map $\Phi_G : G.\mathrm{Point} \to \mathcal{D}_1$ sending each
basepoint $v$ to $\mathrm{Dg}_1(f_v)$. -/
noncomputable def persistenceDistortionMap : G.Point → PlanarDiagramSpace := G.geodesicDiagram

lemma persistenceDistortionMap_def : G.persistenceDistortionMap = G.geodesicDiagram := rfl

@[simp, grind =] lemma persistenceDistortionMap_apply (v : G.Point) :
    G.persistenceDistortionMap v = G.geodesicDiagram v := rfl

/-- The persistence distortion signature $\Phi_G(G) = \mathrm{range}(\Phi_G) \subseteq
\mathcal{D}_1$. -/
noncomputable def persistenceDistortionSet : Set PlanarDiagramSpace :=
  Set.range G.persistenceDistortionMap

lemma persistenceDistortionSet_def :
    G.persistenceDistortionSet = Set.range G.persistenceDistortionMap := rfl

@[simp, grind =] lemma mem_persistenceDistortionSet_iff {D : PlanarDiagramSpace} :
    D ∈ G.persistenceDistortionSet ↔ ∃ v : G.Point, G.geodesicDiagram v = D := Iff.rfl

end GeodesicDiagramDef

section PersistenceDistortionDistDef
variable {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]

/-- Persistence distortion distance
$d_{\mathrm{PD}}(G_1, G_2) := d_H(\Phi_{G_1}(G_1), \Phi_{G_2}(G_2))$ in `PlanarDiagramSpace`. -/
noncomputable def persistenceDistortionDist : ℝ :=
  Metric.hausdorffDist G₁.persistenceDistortionSet G₂.persistenceDistortionSet

lemma persistenceDistortionDist_def :
    persistenceDistortionDist G₁ G₂ =
      Metric.hausdorffDist G₁.persistenceDistortionSet G₂.persistenceDistortionSet := rfl

/-- Symmetry of persistence distortion distance. -/
theorem persistenceDistortionDist_comm :
    persistenceDistortionDist G₁ G₂ = persistenceDistortionDist G₂ G₁ :=
  Metric.hausdorffDist_comm

/-- Nonnegativity of persistence distortion distance. -/
theorem persistenceDistortionDist_nonneg : 0 ≤ persistenceDistortionDist G₁ G₂ :=
  Metric.hausdorffDist_nonneg

end PersistenceDistortionDistDef

/-- Persistence distortion distance from a graph to itself vanishes. -/
@[simp, grind =] theorem persistenceDistortionDist_self {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected] :
    persistenceDistortionDist G G = 0 := Metric.hausdorffDist_self_zero

end ArbitraryBasepointAndDistortion

/-! ### 2. Full Subdivision Invariance and `CombIso` Invariance -/

section SubdivisionAndCombIsoInvariance

private def doubleSubdivVertexSwap (V : Type*) : Option (Option V) ≃ Option (Option V) where
  toFun | none => some none | some none => none | some (some v) => some (some v)
  invFun | none => some none | some none => none | some (some v) => some (some v)
  left_inv o := by rcases o with _ | (_ | _) <;> rfl
  right_inv o := by rcases o with _ | (_ | _) <;> rfl

private def doubleSubdivSameEquiv {BEdge : Type*} (e₀ : BEdge) :
    SubdivideEdgeIdx (.inr false : SubdivideEdgeIdx e₀) ≃
      SubdivideEdgeIdx (.inr true : SubdivideEdgeIdx e₀) where
  toFun
    | .inl ⟨.inl e, _⟩ => .inl ⟨.inl e, Sum.inl_ne_inr⟩
    | .inl ⟨.inr false, h⟩ => False.elim (h rfl)
    | .inl ⟨.inr true, _⟩ => .inr true
    | .inr false => .inl ⟨.inr false, fun h ↦ by cases h⟩
    | .inr true => .inr false
  invFun
    | .inl ⟨.inl e, _⟩ => .inl ⟨.inl e, Sum.inl_ne_inr⟩
    | .inl ⟨.inr false, _⟩ => .inr false
    | .inl ⟨.inr true, h⟩ => False.elim (h rfl)
    | .inr false => .inr true
    | .inr true => .inl ⟨.inr true, fun h ↦ by cases h⟩
  left_inv x := by rcases x with ⟨_ | (false | true), hx⟩ | (false | true)
                   exacts [rfl, False.elim (hx rfl), rfl, rfl, rfl]
  right_inv x := by rcases x with ⟨_ | (false | true), hx⟩ | (false | true)
                    exacts [rfl, rfl, False.elim (hx rfl), rfl, rfl]

private lemma doubleSubdiv_comm_distinct {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) {e₀ e₁ : BEdge} (hne : e₁ ≠ e₀)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ioo 0 (G.edgeLen e₁)) :
    ∃ φ : ((G.subdivideEdge e₀ t₀ ht₀).subdivideEdge (.inl ⟨e₁, hne⟩) t₁ ht₁).CombIso
        ((G.subdivideEdge e₁ t₁ ht₁).subdivideEdge (.inl ⟨e₀, hne.symm⟩) t₀ ht₀),
      φ.vEquiv none = some none :=
  ⟨{ vEquiv := doubleSubdivVertexSwap V
     bEdgeEquiv :=
      { toFun
          | .inl ⟨.inl ⟨e, h0⟩, h1⟩ =>
              .inl ⟨.inl ⟨e, fun h ↦ h1 (congrArg Sum.inl (Subtype.ext h))⟩,
                fun h ↦ h0 (Subtype.mk.inj (Sum.inl.inj h))⟩
          | .inl ⟨.inr b, _⟩ => .inr b
          | .inr b => .inl ⟨.inr b, Sum.inr_ne_inl⟩
        invFun
          | .inl ⟨.inl ⟨e, h1⟩, h0⟩ =>
              .inl ⟨.inl ⟨e, fun h ↦ h0 (congrArg Sum.inl (Subtype.ext h))⟩,
                fun h ↦ h1 (Subtype.mk.inj (Sum.inl.inj h))⟩
          | .inl ⟨.inr b, _⟩ => .inr b
          | .inr b => .inl ⟨.inr b, Sum.inr_ne_inl⟩
        left_inv x := by rcases x with ⟨⟨_, _⟩ | _, _⟩ | _ <;> rfl
        right_inv x := by rcases x with ⟨⟨_, _⟩ | _, _⟩ | _ <;> rfl }
     rayEquiv := Equiv.refl Ray
     edgeLen_eq x := by rcases x with ⟨⟨_, _⟩ | (false | true), _⟩ | (false | true) <;> rfl
     endpoints_eq x := by rcases x with ⟨⟨_, _⟩ | (false | true), _⟩ | (false | true) <;> rfl
     rayOrigin_eq _ := rfl }, rfl⟩

private lemma doubleSubdiv_comm_same_lt {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) (e₀ : BEdge)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Ioo 0 t₀)
    (hs₁G : s₁ ∈ Set.Ioo 0 (G.edgeLen e₀))
    (ht₀' : t₀ - s₁ ∈ Set.Ioo 0 ((G.subdivideEdge e₀ s₁ hs₁G).edgeLen (.inr true))) :
    ∃ φ : ((G.subdivideEdge e₀ t₀ ht₀).subdivideEdge (.inr false) s₁ hs₁).CombIso
        ((G.subdivideEdge e₀ s₁ hs₁G).subdivideEdge (.inr true) (t₀ - s₁) ht₀'),
      φ.vEquiv none = some none :=
  ⟨{ vEquiv := doubleSubdivVertexSwap V
     bEdgeEquiv := doubleSubdivSameEquiv e₀
     rayEquiv := Equiv.refl Ray
     edgeLen_eq x := by
       rcases x with ⟨_ | (false | true), hx⟩ | (false | true)
       · rfl
       · exact False.elim (hx rfl)
       · change (G.edgeLen e₀ - s₁) - (t₀ - s₁) = G.edgeLen e₀ - t₀; ring
       · rfl
       · rfl
     endpoints_eq x := by rcases x with ⟨_ | (false | true), hx⟩ | (false | true)
                          exacts [rfl, False.elim (hx rfl), rfl, rfl, rfl]
     rayOrigin_eq _ := rfl }, rfl⟩

private lemma doubleSubdiv_comm_same_gt {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) (e₀ : BEdge)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Ioo 0 (G.edgeLen e₀ - t₀))
    (hs₁G : t₀ + s₁ ∈ Set.Ioo 0 (G.edgeLen e₀))
    (ht₀' : t₀ ∈ Set.Ioo 0 ((G.subdivideEdge e₀ (t₀ + s₁) hs₁G).edgeLen (.inr false))) :
    ∃ φ : ((G.subdivideEdge e₀ t₀ ht₀).subdivideEdge (.inr true) s₁ hs₁).CombIso
        ((G.subdivideEdge e₀ (t₀ + s₁) hs₁G).subdivideEdge (.inr false) t₀ ht₀'),
      φ.vEquiv none = some none :=
  ⟨{ vEquiv := doubleSubdivVertexSwap V
     bEdgeEquiv := (doubleSubdivSameEquiv e₀).symm
     rayEquiv := Equiv.refl Ray
     edgeLen_eq x := by
       rcases x with ⟨_ | (false | true), hx⟩ | (false | true)
       · rfl
       · rfl
       · exact False.elim (hx rfl)
       · change (t₀ + s₁) - t₀ = s₁; ring
       · change G.edgeLen e₀ - (t₀ + s₁) = (G.edgeLen e₀ - t₀) - s₁; ring
     endpoints_eq x := by rcases x with ⟨_ | (false | true), hx⟩ | (false | true)
                          exacts [rfl, rfl, False.elim (hx rfl), rfl, rfl]
     rayOrigin_eq _ := rfl }, rfl⟩

private lemma vertexGeodesicDiagram_none_of_doubleSubdiv {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]
    {e₁ e₂ : BEdge} {t₁ : ℝ} {ht₁ : t₁ ∈ Set.Ioo 0 (G.edgeLen e₁)}
    {t₂ : ℝ} {ht₂ : t₂ ∈ Set.Ioo 0 (G.edgeLen e₂)}
    {f₁ : SubdivideEdgeIdx e₁} {s₁ : ℝ}
    {hs₁ : s₁ ∈ Set.Ioo 0 ((G.subdivideEdge e₁ t₁ ht₁).edgeLen f₁)}
    {f₂ : SubdivideEdgeIdx e₂} {s₂ : ℝ}
    {hs₂ : s₂ ∈ Set.Ioo 0 ((G.subdivideEdge e₂ t₂ ht₂).edgeLen f₂)}
    (φ : ((G.subdivideEdge e₁ t₁ ht₁).subdivideEdge f₁ s₁ hs₁).CombIso
      ((G.subdivideEdge e₂ t₂ ht₂).subdivideEdge f₂ s₂ hs₂))
    (hφ : φ.vEquiv none = some none) :
    ((G.subdivideEdge e₁ t₁ ht₁).subdivideEdge f₁ s₁ hs₁).vertexGeodesicDiagram none =
      (G.subdivideEdge e₂ t₂ ht₂).vertexGeodesicDiagram none := by
  have : Fact (G.subdivideEdge e₁ t₁ ht₁).IsPreconnected :=
    ⟨isPreconnected_subdivideEdge G e₁ t₁ ht₁ Fact.out⟩
  have : Fact (G.subdivideEdge e₂ t₂ ht₂).IsPreconnected :=
    ⟨isPreconnected_subdivideEdge G e₂ t₂ ht₂ Fact.out⟩
  have : Fact ((G.subdivideEdge e₁ t₁ ht₁).subdivideEdge f₁ s₁ hs₁).IsPreconnected :=
    ⟨isPreconnected_subdivideEdge _ f₁ s₁ hs₁ Fact.out⟩
  have : Fact ((G.subdivideEdge e₂ t₂ ht₂).subdivideEdge f₂ s₂ hs₂).IsPreconnected :=
    ⟨isPreconnected_subdivideEdge _ f₂ s₂ hs₂ Fact.out⟩
  rw [← φ.vertexGeodesicDiagram_eq none, hφ]
  exact vertexGeodesicDiagram_subdivideEdge_some (G.subdivideEdge e₂ t₂ ht₂) f₂ s₂ hs₂ none

/-- Subdivision invariance of `geodesicDiagram` on vertices of `G.subdivideEdge e₀ t₀ ht₀`:
original vertices `some u` preserve `G.geodesicDiagram (.vertex u)`, and the inserted vertex
`none` reproduces `G.geodesicDiagram (.edge e₀ ⟨t₀, ht₀⟩)`. -/
theorem geodesicDiagram_subdivideEdge_vertex {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]
    (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) (w : Option V) :
    (G.subdivideEdge e₀ t₀ ht₀).geodesicDiagram (.vertex w) =
      G.geodesicDiagram (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ (.vertex w)) := by
  cases w with
  | none => rw [subdivideEdgeIsometryEquiv_vertex_none, G.geodesicDiagram_edge e₀ ⟨t₀, ht₀⟩]; rfl
  | some u =>
    rw [subdivideEdgeIsometryEquiv_vertex_some, geodesicDiagram_vertex, geodesicDiagram_vertex]
    exact vertexGeodesicDiagram_subdivideEdge_some G e₀ t₀ ht₀ u

/-- Full subdivision invariance of `geodesicDiagram` at every point `x` (vertex or interior edge
point) under the global subdivision isometry `G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀`. -/
theorem geodesicDiagram_subdivideEdge {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]
    (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))
    (x : (G.subdivideEdge e₀ t₀ ht₀).Point) :
    (G.subdivideEdge e₀ t₀ ht₀).geodesicDiagram x =
      G.geodesicDiagram (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ x) := by
  let S := G.subdivideEdge e₀ t₀ ht₀
  cases x with
  | vertex w => exact geodesicDiagram_subdivideEdge_vertex G e₀ t₀ ht₀ w
  | ray r _ => exact r.elim
  | edge e₁ s₁ =>
    rw [S.geodesicDiagram_edge e₁ s₁]
    rcases e₁ with ⟨e', he'⟩ | (false | true)
    · rw [show G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ (.edge (.inl ⟨e', he'⟩) s₁) = .edge e' s₁
        from rfl, G.geodesicDiagram_edge e' s₁]
      obtain ⟨φ, hφ⟩ := doubleSubdiv_comm_distinct G he' ht₀ s₁.2
      exact vertexGeodesicDiagram_none_of_doubleSubdiv G φ hφ
    · have hs₁G : s₁.1 ∈ Set.Ioo 0 (G.edgeLen e₀) := ⟨s₁.2.1, s₁.2.2.trans ht₀.2⟩
      have ht₀' : t₀ - s₁.1 ∈ Set.Ioo 0 ((G.subdivideEdge e₀ s₁.1 hs₁G).edgeLen (.inr true)) :=
        ⟨sub_pos.mpr s₁.2.2, sub_lt_sub_right ht₀.2 s₁.1⟩
      rw [show G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ (.edge (.inr false) s₁) =
        .edge e₀ ⟨s₁.1, hs₁G⟩ from rfl, G.geodesicDiagram_edge e₀ ⟨s₁.1, hs₁G⟩]
      obtain ⟨φ, hφ⟩ := doubleSubdiv_comm_same_lt G e₀ ht₀ s₁.2 hs₁G ht₀'
      exact vertexGeodesicDiagram_none_of_doubleSubdiv G φ hφ
    · have hs₁G : t₀ + s₁.1 ∈ Set.Ioo 0 (G.edgeLen e₀) :=
        ⟨add_pos ht₀.1 s₁.2.1, by linarith [show s₁.1 < G.edgeLen e₀ - t₀ from s₁.2.2]⟩
      have ht₀' : t₀ ∈ Set.Ioo 0 ((G.subdivideEdge e₀ (t₀ + s₁.1) hs₁G).edgeLen (.inr false)) :=
        ⟨ht₀.1, by rw [subdivideEdge_edgeLen_inr_false]; linarith [s₁.2.1]⟩
      rw [show G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ (.edge (.inr true) s₁) =
        .edge e₀ ⟨t₀ + s₁.1, hs₁G⟩ from rfl, G.geodesicDiagram_edge e₀ ⟨t₀ + s₁.1, hs₁G⟩]
      obtain ⟨φ, hφ⟩ := doubleSubdiv_comm_same_gt G e₀ ht₀ s₁.2 hs₁G ht₀'
      exact vertexGeodesicDiagram_none_of_doubleSubdiv G φ hφ

/-- Interior edge subdivision preserves `persistenceDistortionSet`. -/
theorem persistenceDistortionSet_subdivideEdge {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]
    (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) :
    (G.subdivideEdge e₀ t₀ ht₀).persistenceDistortionSet = G.persistenceDistortionSet := by
  ext D; rw [mem_persistenceDistortionSet_iff, mem_persistenceDistortionSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ x,
      (geodesicDiagram_subdivideEdge G e₀ t₀ ht₀ x).symm.trans hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨(G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀).symm y, by
      rw [geodesicDiagram_subdivideEdge G e₀ t₀ ht₀,
        (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀).apply_symm_apply]; exact hy⟩⟩

/-- Interior edge subdivision has persistence distortion distance `0` from the original graph. -/
@[simp, grind =] theorem persistenceDistortionDist_subdivideEdge_eq_zero {V BEdge : Type*}
    [Fintype BEdge] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected]
    (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) :
    persistenceDistortionDist (G.subdivideEdge e₀ t₀ ht₀) G = 0 := by
  rw [persistenceDistortionDist_def, persistenceDistortionSet_subdivideEdge,
    Metric.hausdorffDist_self_zero]

private def CombIso.subdivideEdgeEquiv {BEdge₁ BEdge₂ : Type*} (bEquiv : BEdge₁ ≃ BEdge₂)
    (e₁ : BEdge₁) (rev : Bool) : SubdivideEdgeIdx e₁ ≃ SubdivideEdgeIdx (bEquiv e₁) where
  toFun
    | .inl ⟨e, he⟩ => .inl ⟨bEquiv e, fun h ↦ he (bEquiv.injective h)⟩
    | .inr b => .inr (xor rev b)
  invFun
    | .inl ⟨e, he⟩ => .inl ⟨bEquiv.symm e, fun h ↦ he (by rw [← h, Equiv.apply_symm_apply])⟩
    | .inr b => .inr (xor rev b)
  left_inv x := by rcases x with ⟨_, _⟩ | (false | true) <;> cases rev <;> simp
  right_inv x := by rcases x with ⟨_, _⟩ | (false | true) <;> cases rev <;> simp

private def CombIso.subdivideEdgeIso {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) (e₁ : BEdge₁) (t₁ : ℝ) (ht₁ : t₁ ∈ Set.Ioo 0 (G₁.edgeLen e₁))
    (rev : Bool) (t₂ : ℝ) (ht₂ : t₂ ∈ Set.Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)))
    (hspec :
      (rev = false ∧ t₂ = t₁ ∧ G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
        G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁)) ∨
      (rev = true ∧ t₂ = G₁.edgeLen e₁ - t₁ ∧ G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁) ∧
        G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁))) :
    (G₁.subdivideEdge e₁ t₁ ht₁).CombIso (G₂.subdivideEdge (φ.bEdgeEquiv e₁) t₂ ht₂) where
  vEquiv := Equiv.optionCongr φ.vEquiv
  bEdgeEquiv := CombIso.subdivideEdgeEquiv φ.bEdgeEquiv e₁ rev
  rayEquiv := φ.rayEquiv
  edgeLen_eq
    | .inl ⟨e, _⟩ => φ.edgeLen_eq e
    | .inr false => by
      rcases hspec with ⟨rfl, ht₂eq, _, _⟩ | ⟨rfl, ht₂eq, _, _⟩
      · exact ht₂eq
      · change G₂.edgeLen (φ.bEdgeEquiv e₁) - t₂ = t₁; rw [ht₂eq, φ.edgeLen_eq e₁]; ring
    | .inr true => by
      rcases hspec with ⟨rfl, ht₂eq, _, _⟩ | ⟨rfl, ht₂eq, _, _⟩
      · change G₂.edgeLen (φ.bEdgeEquiv e₁) - t₂ = G₁.edgeLen e₁ - t₁; rw [ht₂eq, φ.edgeLen_eq e₁]
      · exact ht₂eq
  endpoints_eq
    | .inl ⟨e, _⟩ => by
      change Sym2.map Option.some s(G₂.src (φ.bEdgeEquiv e), G₂.tgt (φ.bEdgeEquiv e)) =
        Sym2.map Option.some s(φ.vEquiv (G₁.src e), φ.vEquiv (G₁.tgt e))
      exact congrArg (Sym2.map Option.some) (φ.endpoints_eq e)
    | .inr false => by
      rcases hspec with ⟨rfl, _, hs, _⟩ | ⟨rfl, _, _, ht⟩
      · change s(some (G₂.src (φ.bEdgeEquiv e₁)), none) = _; rw [hs]; rfl
      · change s(none, some (G₂.tgt (φ.bEdgeEquiv e₁))) = _; rw [ht, Sym2.eq_swap]; rfl
    | .inr true => by
      rcases hspec with ⟨rfl, _, _, ht⟩ | ⟨rfl, _, hs, _⟩
      · change s(none, some (G₂.tgt (φ.bEdgeEquiv e₁))) = _; rw [ht]; rfl
      · change s(some (G₂.src (φ.bEdgeEquiv e₁)), none) = _; rw [hs, Sym2.eq_swap]; rfl
  rayOrigin_eq r := congrArg Option.some (φ.rayOrigin_eq r)

section CombIsoDistortion
variable {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]

/-- Exact invariance of arbitrary-basepoint `geodesicDiagram` under combinatorial metric-graph
isomorphisms. -/
theorem CombIso.geodesicDiagram_eq (φ : G₁.CombIso G₂) (x : G₁.Point) :
    G₂.geodesicDiagram (φ.pointEquiv x) = G₁.geodesicDiagram x := by
  classical
  cases x with
  | vertex v₀ => exact φ.vertexGeodesicDiagram_eq v₀
  | ray r _ => exact r.elim
  | edge e₁ s =>
    rw [φ.pointEquiv_edge e₁ s, G₁.geodesicDiagram_edge e₁ s]
    have : Fact (G₁.subdivideEdge e₁ s.1 s.2).IsPreconnected :=
      ⟨isPreconnected_subdivideEdge _ _ _ _ Fact.out⟩
    split_ifs with hc
    · rw [G₂.geodesicDiagram_edge]
      have ht₂ : s.1 ∈ Set.Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)) :=
        ⟨s.2.1, s.2.2.trans_eq (φ.edgeLen_eq e₁).symm⟩
      have : Fact (G₂.subdivideEdge (φ.bEdgeEquiv e₁) s.1 ht₂).IsPreconnected :=
        ⟨isPreconnected_subdivideEdge _ _ _ _ Fact.out⟩
      exact (φ.subdivideEdgeIso e₁ s.1 s.2 false s.1 ht₂
        (Or.inl ⟨rfl, rfl, hc.1, hc.2⟩)).vertexGeodesicDiagram_eq none
    · rw [G₂.geodesicDiagram_edge]
      have hrev := (φ.endpoints_or e₁).resolve_left hc
      have ht₂ : G₁.edgeLen e₁ - s.1 ∈ Set.Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)) :=
        ⟨sub_pos.mpr s.2.2, (sub_lt_self _ s.2.1).trans_eq (φ.edgeLen_eq e₁).symm⟩
      have : Fact (G₂.subdivideEdge (φ.bEdgeEquiv e₁) (G₁.edgeLen e₁ - s.1) ht₂).IsPreconnected :=
        ⟨isPreconnected_subdivideEdge _ _ _ _ Fact.out⟩
      exact (φ.subdivideEdgeIso e₁ s.1 s.2 true (G₁.edgeLen e₁ - s.1) ht₂
        (Or.inr ⟨rfl, rfl, hrev.1, hrev.2⟩)).vertexGeodesicDiagram_eq none

/-- Combinatorial metric-graph isomorphisms preserve `persistenceDistortionSet`. -/
theorem CombIso.persistenceDistortionSet_eq (φ : G₁.CombIso G₂) :
    G₁.persistenceDistortionSet = G₂.persistenceDistortionSet := by
  ext D; rw [mem_persistenceDistortionSet_iff, mem_persistenceDistortionSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨φ.pointEquiv x, (φ.geodesicDiagram_eq x).trans hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨φ.pointEquiv.symm y, by
      rw [← φ.geodesicDiagram_eq (φ.pointEquiv.symm y), Equiv.apply_symm_apply]; exact hy⟩⟩

/-- Combinatorial isomorphisms yield persistence distortion distance `0`. -/
theorem CombIso.persistenceDistortionDist_eq_zero (φ : G₁.CombIso G₂) :
    persistenceDistortionDist G₁ G₂ = 0 := by
  rw [persistenceDistortionDist_def, φ.persistenceDistortionSet_eq, Metric.hausdorffDist_self_zero]

/-- Congruence of `persistenceDistortionDist` under combinatorial metric-graph isomorphisms. -/
theorem CombIso.persistenceDistortionDist_congr {V₃ BEdge₃ V₄ BEdge₄ : Type*}
    [Fintype BEdge₃] [Fintype BEdge₄]
    {G₃ : MetricGraph V₃ BEdge₃ Empty} {G₄ : MetricGraph V₄ BEdge₄ Empty}
    [Fact G₃.IsPreconnected] [Fact G₄.IsPreconnected]
    (φ₁ : G₁.CombIso G₃) (φ₂ : G₂.CombIso G₄) :
    persistenceDistortionDist G₁ G₂ = persistenceDistortionDist G₃ G₄ := by
  rw [persistenceDistortionDist_def, persistenceDistortionDist_def,
    φ₁.persistenceDistortionSet_eq, φ₂.persistenceDistortionSet_eq]

end CombIsoDistortion
end SubdivisionAndCombIsoInvariance

/-! ### 3. Global $2$-Lipschitz Continuity, Compactness, and Minimax Hausdorff Formula -/

section LipschitzAndHausdorff

private lemma dist_geodesicDiagram_vertex_point_le {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsPreconnected] (u : V) (y : G.Point) :
    dist (G.geodesicDiagram (.vertex u)) (G.geodesicDiagram y) ≤
      2 * dist (Point.vertex u : G.Point) y := by
  classical
  cases y with
  | vertex w => exact G.dist_vertexGeodesicDiagram_le_two_mul_dist u w
  | ray r _ => exact r.elim
  | edge e₀ s =>
    rcases s with ⟨t, ht⟩; let S := G.subdivideEdge e₀ t ht
    have hdist := (G.subdivideEdgeIsometryEquiv e₀ t ht).dist_eq (.vertex (some u)) (.vertex none)
    rw [subdivideEdgeIsometryEquiv_vertex_some, subdivideEdgeIsometryEquiv_vertex_none] at hdist
    rw [geodesicDiagram_vertex, G.geodesicDiagram_edge e₀ ⟨t, ht⟩,
      ← vertexGeodesicDiagram_subdivideEdge_some G e₀ t ht u, hdist]
    exact S.dist_vertexGeodesicDiagram_le_two_mul_dist (some u) none

section PreconnectedLipschitz
variable {V BEdge : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Empty)
  [Fact G.IsPreconnected]

/-- Global $2$-Lipschitz bottleneck continuity of `G.geodesicDiagram` on all of `G.Point`. -/
theorem dist_geodesicDiagram_le_two_mul_dist (x y : G.Point) :
    dist (G.geodesicDiagram x) (G.geodesicDiagram y) ≤ 2 * dist x y := by
  classical
  cases x with
  | vertex u => exact dist_geodesicDiagram_vertex_point_le G u y
  | ray r _ => exact r.elim
  | edge e₀ s =>
    let S := G.subdivideEdge e₀ s.1 s.2; let Φ := G.subdivideEdgeIsometryEquiv e₀ s.1 s.2
    rw [G.geodesicDiagram_edge e₀ s,
      show G.geodesicDiagram y = S.geodesicDiagram (Φ.symm y) by
        rw [geodesicDiagram_subdivideEdge G e₀ s.1 s.2, Φ.apply_symm_apply],
      show dist (Point.edge e₀ s : G.Point) y = dist (Point.vertex none : S.Point) (Φ.symm y) by
        rw [← Φ.dist_eq, subdivideEdgeIsometryEquiv_vertex_none, Φ.apply_symm_apply]]
    exact dist_geodesicDiagram_vertex_point_le S none (Φ.symm y)

/-- `G.geodesicDiagram` is globally `2`-Lipschitz. -/
theorem lipschitzWith_two_geodesicDiagram : LipschitzWith 2 G.geodesicDiagram :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [NNReal.coe_ofNat] using G.dist_geodesicDiagram_le_two_mul_dist x y

/-- `G.persistenceDistortionMap` is globally `2`-Lipschitz. -/
theorem lipschitzWith_two_persistenceDistortionMap :
    LipschitzWith 2 G.persistenceDistortionMap := G.lipschitzWith_two_geodesicDiagram

/-- `G.geodesicDiagram` is continuous on `G.Point`. -/
theorem continuous_geodesicDiagram : Continuous G.geodesicDiagram :=
  G.lipschitzWith_two_geodesicDiagram.continuous

end PreconnectedLipschitz

section ConnectedCompactDistortion
variable {V BEdge : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Empty) [Fact G.IsConnected]

/-- The persistence distortion set of a connected finite-edge rayless graph is nonempty. -/
theorem persistenceDistortionSet_nonempty : G.persistenceDistortionSet.Nonempty :=
  Set.range_nonempty G.persistenceDistortionMap

/-- The persistence distortion set of a connected finite-edge rayless graph is compact in
`PlanarDiagramSpace`. -/
theorem isCompact_persistenceDistortionSet : IsCompact G.persistenceDistortionSet :=
  isCompact_range G.continuous_geodesicDiagram

end ConnectedCompactDistortion

section ConnectedDistortionMetric
variable {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
  [Fact G₁.IsConnected] [Fact G₂.IsConnected]

private lemma hausdorffEDist_persistenceDistortionSet_ne_top :
    Metric.hausdorffEDist G₁.persistenceDistortionSet G₂.persistenceDistortionSet ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    G₁.persistenceDistortionSet_nonempty G₂.persistenceDistortionSet_nonempty
    G₁.isCompact_persistenceDistortionSet.isBounded G₂.isCompact_persistenceDistortionSet.isBounded

/-- Triangle inequality for persistence distortion distance on connected finite-edge rayless
metric multigraphs. -/
theorem persistenceDistortionDist_triangle {V₃ BEdge₃ : Type*} [Fintype BEdge₃]
    (G₃ : MetricGraph V₃ BEdge₃ Empty) [Fact G₃.IsConnected] :
    persistenceDistortionDist G₁ G₃ ≤
      persistenceDistortionDist G₁ G₂ + persistenceDistortionDist G₂ G₃ :=
  Metric.hausdorffDist_triangle (hausdorffEDist_persistenceDistortionSet_ne_top G₁ G₂)

/-- Persistence distortion distance between connected finite-edge rayless graphs vanishes iff their
persistence distortion sets coincide. -/
theorem persistenceDistortionDist_eq_zero_iff :
    persistenceDistortionDist G₁ G₂ = 0 ↔
      G₁.persistenceDistortionSet = G₂.persistenceDistortionSet :=
  IsClosed.hausdorffDist_zero_iff_eq G₁.isCompact_persistenceDistortionSet.isClosed
    G₂.isCompact_persistenceDistortionSet.isClosed
    (hausdorffEDist_persistenceDistortionSet_ne_top G₁ G₂)

/-- Lower bound helper for `persistenceDistortionDist`: if a single point `x₁ : G₁.Point` has
geodesic diagram at distance at least `c` from all diagrams of `G₂`, then
`c ≤ persistenceDistortionDist G₁ G₂`. -/
theorem le_persistenceDistortionDist_of_forall_le_dist {x₁ : G₁.Point} {c : ℝ}
    (hc : ∀ x₂ : G₂.Point, c ≤ dist (G₁.geodesicDiagram x₁) (G₂.geodesicDiagram x₂)) :
    c ≤ persistenceDistortionDist G₁ G₂ :=
  ((Metric.le_infDist G₂.persistenceDistortionSet_nonempty).mpr
    (by rintro _ ⟨x₂, rfl⟩; exact hc x₂)).trans
    (Metric.infDist_le_hausdorffDist_of_mem ⟨x₁, rfl⟩
      (hausdorffEDist_persistenceDistortionSet_ne_top G₁ G₂))

/-- Upper bound helper for `persistenceDistortionDist`: if every point of each graph matches some
point of the other within diagram distance `r ≥ 0`, then `persistenceDistortionDist G₁ G₂ ≤ r`. -/
theorem persistenceDistortionDist_le_of_forall_exists_le {r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ x₁ : G₁.Point, ∃ x₂ : G₂.Point,
      dist (G₁.geodesicDiagram x₁) (G₂.geodesicDiagram x₂) ≤ r)
    (h2 : ∀ x₂ : G₂.Point, ∃ x₁ : G₁.Point,
      dist (G₁.geodesicDiagram x₁) (G₂.geodesicDiagram x₂) ≤ r) :
    persistenceDistortionDist G₁ G₂ ≤ r :=
  Metric.hausdorffDist_le_of_mem_dist hr
    (by rintro _ ⟨x₁, rfl⟩; obtain ⟨x₂, hx₂⟩ := h1 x₁
        exact ⟨G₂.geodesicDiagram x₂, ⟨x₂, rfl⟩, hx₂⟩)
    (by rintro _ ⟨x₂, rfl⟩; obtain ⟨x₁, hx₁⟩ := h2 x₂
        exact ⟨G₁.geodesicDiagram x₁, ⟨x₁, rfl⟩, by rwa [dist_comm]⟩)

/-- Exact minimax Hausdorff formula for `persistenceDistortionDist` on connected finite-edge
rayless metric multigraphs. -/
theorem persistenceDistortionDist_eq_max_sSup_sInf :
    persistenceDistortionDist G₁ G₂ =
      max (sSup ((fun x₁ : G₁.Point ↦
            sInf ((fun x₂ : G₂.Point ↦
              dist (G₁.geodesicDiagram x₁) (G₂.geodesicDiagram x₂)) '' Set.univ)) '' Set.univ))
        (sSup ((fun x₂ : G₂.Point ↦
            sInf ((fun x₁ : G₁.Point ↦
              dist (G₁.geodesicDiagram x₁) (G₂.geodesicDiagram x₂)) '' Set.univ)) '' Set.univ)) :=
  PlanarDiagramSpace.hausdorffDist_range_eq_max_sSup_sInf
    G₁.continuous_geodesicDiagram G₂.continuous_geodesicDiagram

end ConnectedDistortionMetric
end LipschitzAndHausdorff

/-! ### 4. Same-Skeleton Edge-Length Perturbation and Base-$3$ Strictly Generic Density -/

section PerturbationAndGenericDensity

section SameSkeletonPerturbation

private def walkTransfer {V BEdge Ray₁ Ray₂ : Type*}
    {G₁ : MetricGraph V BEdge Ray₁} {G₂ : MetricGraph V BEdge Ray₂}
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) :
    ∀ {u v : V}, G₁.Walk u v → G₂.Walk u v
  | _, _, .nil u => .nil u
  | _, _, .consFwd e hs ht p => .consFwd e (hsrc ▸ hs) (htgt ▸ ht) (walkTransfer hsrc htgt p)
  | _, _, .consBwd e ht hs p => .consBwd e (htgt ▸ ht) (hsrc ▸ hs) (walkTransfer hsrc htgt p)

private lemma walkTransfer_length_le {V BEdge Ray₁ Ray₂ : Type*}
    {G₁ : MetricGraph V BEdge Ray₁} {G₂ : MetricGraph V BEdge Ray₂}
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) {δ : ℝ}
    (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ)
    {u v : V} (p : G₁.Walk u v) :
    (walkTransfer hsrc htgt p).length ≤ p.length + (p.stepCount : ℝ) * δ := by
  induction p with
  | nil _ => simp [walkTransfer]
  | consFwd e _ _ q ih | consBwd e _ _ q ih =>
    have he := (abs_sub_le_iff.mp (hδ e)).2
    simp only [walkTransfer, Walk.length_consFwd, Walk.length_consBwd, Walk.stepCount_consFwd,
      Walk.stepCount_consBwd, Nat.cast_add, Nat.cast_one]
    linarith

private lemma isPreconnected_of_same_skeleton {V BEdge Ray₁ Ray₂ : Type*}
    {G₁ : MetricGraph V BEdge Ray₁} {G₂ : MetricGraph V BEdge Ray₂}
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) (h₁ : G₁.IsPreconnected) :
    G₂.IsPreconnected := fun u v ↦ let ⟨p⟩ := h₁ u v; ⟨walkTransfer hsrc htgt p⟩

/-- Vertex-distance perturbation bound on graphs sharing the same bounded-edge skeleton: if
`|G₁.edgeLen e - G₂.edgeLen e| ≤ δ` for all `e`, then vertex distances shift by at most
`Fintype.card BEdge * δ`. -/
theorem abs_dist_vertex_sub_le_of_same_skeleton {V BEdge Ray : Type*} [Fintype BEdge]
    {G₁ G₂ : MetricGraph V BEdge Ray} [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ) (u v : V) :
    |dist (Point.vertex u : G₁.Point) (.vertex v) -
      dist (Point.vertex u : G₂.Point) (.vertex v)| ≤ (Fintype.card BEdge : ℝ) * δ := by
  have hle : ∀ {H₁ H₂ : MetricGraph V BEdge Ray} [Fact H₁.IsPreconnected] [Fact H₂.IsPreconnected],
      H₁.src = H₂.src → H₁.tgt = H₂.tgt → (∀ e, |H₁.edgeLen e - H₂.edgeLen e| ≤ δ) →
      dist (Point.vertex u : H₂.Point) (.vertex v) ≤
        dist (Point.vertex u : H₁.Point) (.vertex v) + (Fintype.card BEdge : ℝ) * δ := by
    intro H₁ H₂ _ _ hs ht hlen
    obtain ⟨p, hp⟩ := H₁.exists_walk_length_eq_dist u v
    calc dist (Point.vertex u : H₂.Point) (.vertex v)
        ≤ (walkTransfer hs ht p).length := H₂.dist_vertex_le_walk_length _
      _ ≤ p.length + (p.stepCount : ℝ) * δ := walkTransfer_length_le hs ht hlen p
      _ ≤ dist (Point.vertex u : H₁.Point) (.vertex v) + (Fintype.card BEdge : ℝ) * δ := by
        rw [(H₁.isShortestWalk_iff p).mp hp]; gcongr
        exact Nat.cast_le.mpr hp.isSimple.stepCount_le_card_edge
  exact abs_sub_le_iff.mpr
    ⟨by linarith [hle hsrc.symm htgt.symm fun e ↦ by rw [abs_sub_comm]; exact hδ e],
     by linarith [hle hsrc htgt hδ]⟩

/-- Vertex geodesic diagram stability under edge-length perturbations on the same skeleton:
`dist (G₁.vertexGeodesicDiagram v₀) (G₂.vertexGeodesicDiagram v₀) ≤ (2 * card BEdge + 1) * δ`. -/
theorem dist_vertexGeodesicDiagram_le_of_same_skeleton {V BEdge Ray : Type*} [Fintype BEdge]
    {G₁ G₂ : MetricGraph V BEdge Ray} [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ) (v₀ : V) :
    dist (G₁.vertexGeodesicDiagram v₀) (G₂.vertexGeodesicDiagram v₀) ≤
      (2 * (Fintype.card BEdge : ℝ) + 1) * δ := by
  have hΔ : 0 ≤ ((Fintype.card BEdge : ℝ) + 1 / 2) * δ := by positivity
  have hmax : ∀ e : BEdge, |G₁.geodesicEdgeMax v₀ e - G₂.geodesicEdgeMax v₀ e| ≤
      ((Fintype.card BEdge : ℝ) + 1 / 2) * δ := fun e ↦ by
    rw [G₁.geodesicEdgeMax_def, G₂.geodesicEdgeMax_def, ← hsrc, ← htgt]
    have h1 := abs_le.mp (abs_dist_vertex_sub_le_of_same_skeleton hsrc htgt hδ0 hδ v₀ (G₁.src e))
    have h2 := abs_le.mp (abs_dist_vertex_sub_le_of_same_skeleton hsrc htgt hδ0 hδ v₀ (G₁.tgt e))
    have h3 := abs_le.mp (hδ e); exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmin : ∀ e : BEdge, |G₁.geodesicEdgeMin v₀ e - G₂.geodesicEdgeMin v₀ e| ≤
      ((Fintype.card BEdge : ℝ) + 1 / 2) * δ := fun e ↦ by
    rw [G₁.geodesicEdgeMin_def, G₂.geodesicEdgeMin_def, ← hsrc, ← htgt]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      ((abs_dist_vertex_sub_le_of_same_skeleton hsrc htgt hδ0 hδ v₀ (G₁.src e)).trans
        (by linarith))
      ((abs_dist_vertex_sub_le_of_same_skeleton hsrc htgt hδ0 hδ v₀ (G₁.tgt e)).trans
        (by linarith)))
  exact (dist_vertexGeodesicDiagram_le_two_mul_of_same_skeleton hsrc htgt v₀ v₀ hΔ hmax hmin).trans
    (by linarith)

/-- `ofEdgeLen` specialization of `dist_vertexGeodesicDiagram_le_of_same_skeleton`. -/
theorem dist_vertexGeodesicDiagram_ofEdgeLen_le {V BEdge Ray : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {ℓ' : BEdge → ℝ} (hℓ' : ∀ e, 0 < ℓ' e) (rayOrigin' : Ray → V)
    [Fact (ofEdgeLen G.src G.tgt ℓ' hℓ' rayOrigin').IsPreconnected]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : BEdge, |ℓ' e - G.edgeLen e| ≤ δ) (v₀ : V) :
    dist ((ofEdgeLen G.src G.tgt ℓ' hℓ' rayOrigin').vertexGeodesicDiagram v₀)
        (G.vertexGeodesicDiagram v₀) ≤
      (2 * (Fintype.card BEdge : ℝ) + 1) * δ :=
  dist_vertexGeodesicDiagram_le_of_same_skeleton
    (G₁ := ofEdgeLen G.src G.tgt ℓ' hℓ' rayOrigin') (G₂ := G) rfl rfl hδ0
    (fun e ↦ by simpa only [ofEdgeLen_edgeLen] using hδ e) v₀

private noncomputable def propCoord {L₁ L₂ : ℝ} (hL1 : 0 < L₁) (hL2 : 0 < L₂)
    (s : Set.Ioo (0 : ℝ) L₁) : Set.Ioo (0 : ℝ) L₂ :=
  ⟨s.1 * (L₂ / L₁), mul_pos s.2.1 (div_pos hL2 hL1),
   (mul_lt_mul_of_pos_right s.2.2 (div_pos hL2 hL1)).trans_eq (mul_div_cancel₀ _ hL1.ne')⟩

private noncomputable def propEdgeMap {V BEdge : Type*}
    {G₁ G₂ : MetricGraph V BEdge Empty} : G₁.Point → G₂.Point
  | .vertex v => .vertex v
  | .edge e s => .edge e (propCoord (G₁.edgeLen_pos e) (G₂.edgeLen_pos e) s)
  | .ray r _ => r.elim

private lemma propEdgeMap_left_inv {V BEdge : Type*} {G₁ G₂ : MetricGraph V BEdge Empty}
    (x : G₁.Point) : propEdgeMap (G₁ := G₂) (G₂ := G₁) (propEdgeMap x) = x := by
  cases x with
  | vertex _ => rfl
  | ray r _ => exact r.elim
  | edge e s =>
    dsimp only [propEdgeMap, propCoord]; congr 1; apply Subtype.ext
    have h1 := (G₁.edgeLen_pos e).ne'; have h2 := (G₂.edgeLen_pos e).ne'; field_simp

private lemma abs_prop_sub_le {L₁ L₂ s δ : ℝ} (hL1 : 0 < L₁) (hs : s ∈ Set.Icc 0 L₁)
    (hδ : |L₁ - L₂| ≤ δ) : |s - s * (L₂ / L₁)| ≤ δ := by
  rw [show s - s * (L₂ / L₁) = (s / L₁) * (L₁ - L₂) by field_simp [hL1.ne'], abs_mul,
    abs_of_nonneg (div_nonneg hs.1 hL1.le)]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hL1).mpr hs.2) (abs_nonneg _)).trans
    (by simpa using hδ)

private lemma abs_prop_compl_sub_le {L₁ L₂ s δ : ℝ} (hL1 : 0 < L₁) (hs : s ∈ Set.Icc 0 L₁)
    (hδ : |L₁ - L₂| ≤ δ) : |(L₁ - s) - (L₂ - s * (L₂ / L₁))| ≤ δ := by
  rw [show (L₁ - s) - (L₂ - s * (L₂ / L₁)) = ((L₁ - s) / L₁) * (L₁ - L₂) by field_simp [hL1.ne'],
    abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hs.2) hL1.le)]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hL1).mpr (by linarith [hs.1]))
    (abs_nonneg _)).trans (by simpa using hδ)

private lemma abs_tent_perturb_le {a₁ b₁ a₂ b₂ L₁ L₂ s δ A : ℝ}
    (hL1 : 0 < L₁) (hs : s ∈ Set.Icc 0 L₁) (hδ : |L₁ - L₂| ≤ δ)
    (ha : |a₁ - a₂| ≤ A) (hb : |b₁ - b₂| ≤ A) :
    |min (a₁ + s) (b₁ + (L₁ - s)) - min (a₂ + s * (L₂ / L₁)) (b₂ + (L₂ - s * (L₂ / L₁)))| ≤
      A + δ := by
  have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
  have h1 := abs_le.mp (abs_prop_sub_le hL1 hs hδ)
  have h2 := abs_le.mp (abs_prop_compl_sub_le hL1 hs hδ)
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))

private lemma dist_edge_eq_min_of_notMem {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    [Fact G.IsPreconnected] {x : G.Point} {e : BEdge} (hx : x ∉ G.openEdgeSet e)
    (s : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    dist x (.edge e s) = min (dist x (.vertex (G.src e)) + s.1)
      (dist x (.vertex (G.tgt e)) + (G.edgeLen e - s.1)) := by
  rw [← G.edgeMap_coe_Ioo e s]
  simpa [geodesicDist_def] using G.geodesicDist_edgeMap_eq_min x e hx (Set.Ioo_subset_Icc_self s.2)

section RaylessPerturb
variable {V BEdge : Type*} [Fintype BEdge] {G₁ G₂ : MetricGraph V BEdge Empty}
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] (hsrc : G₁.src = G₂.src)
  (htgt : G₁.tgt = G₂.tgt) {δ : ℝ} (hδ0 : 0 ≤ δ)
  (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ)

include hsrc htgt hδ0 hδ

private lemma dist_geodesicDiagram_propEdgeMap_le (x : G₁.Point) :
    dist (G₁.geodesicDiagram x) (G₂.geodesicDiagram (propEdgeMap x)) ≤
      (2 * (Fintype.card BEdge : ℝ) + 3) * δ := by
  classical
  cases x with
  | vertex v₀ =>
    exact (dist_vertexGeodesicDiagram_le_of_same_skeleton hsrc htgt hδ0 hδ v₀).trans (by linarith)
  | ray r _ => exact r.elim
  | edge e₀ s =>
    let t₂ := propCoord (G₁.edgeLen_pos e₀) (G₂.edgeLen_pos e₀) s
    let S₁ := G₁.subdivideEdge e₀ s.1 s.2; let S₂ := G₂.subdivideEdge e₀ t₂.1 t₂.2
    have hsS : S₁.src = S₂.src :=
      funext fun e' ↦ by rcases e' with _ | (_ | _) <;> simp [S₁, S₂, hsrc]
    have htS : S₁.tgt = S₂.tgt :=
      funext fun e' ↦ by rcases e' with _ | (_ | _) <;> simp [S₁, S₂, htgt]
    have hδS : ∀ e' : SubdivideEdgeIdx e₀, |S₁.edgeLen e' - S₂.edgeLen e'| ≤ δ := fun
      | .inl e => hδ e.1
      | .inr false => abs_prop_sub_le (G₁.edgeLen_pos e₀) (Set.Ioo_subset_Icc_self s.2) (hδ e₀)
      | .inr true => abs_prop_compl_sub_le (G₁.edgeLen_pos e₀) (Set.Ioo_subset_Icc_self s.2) (hδ e₀)
    have hmain := dist_vertexGeodesicDiagram_le_of_same_skeleton hsS htS hδ0 hδS none
    rw [card_subdivideEdgeIdx e₀, Nat.cast_add, Nat.cast_one] at hmain
    rw [G₁.geodesicDiagram_edge e₀ s, propEdgeMap, G₂.geodesicDiagram_edge e₀ t₂]
    exact hmain.trans (by linarith)

private lemma abs_dist_vertex_propEdgeMap_le (u : V) (y : G₁.Point) :
    |dist (Point.vertex u : G₁.Point) y - dist (Point.vertex u : G₂.Point) (propEdgeMap y)| ≤
      ((Fintype.card BEdge : ℝ) + 1) * δ := by
  cases y with
  | vertex v =>
    exact (abs_dist_vertex_sub_le_of_same_skeleton hsrc htgt hδ0 hδ u v).trans (by linarith)
  | ray r _ => exact r.elim
  | edge e s =>
    have hnot : ∀ {G : MetricGraph V BEdge Empty}, (Point.vertex u : G.Point) ∉ G.openEdgeSet e :=
      fun ⟨_, h⟩ ↦ by cases h
    rw [dist_edge_eq_min_of_notMem hnot, propEdgeMap, dist_edge_eq_min_of_notMem hnot,
      ← hsrc, ← htgt]
    exact (abs_tent_perturb_le (G₁.edgeLen_pos e) (Set.Ioo_subset_Icc_self s.2) (hδ e)
      (abs_dist_vertex_sub_le_of_same_skeleton hsrc htgt hδ0 hδ u (G₁.src e))
      (abs_dist_vertex_sub_le_of_same_skeleton hsrc htgt hδ0 hδ u (G₁.tgt e))).trans (by linarith)

private lemma abs_dist_propEdgeMap_le (x y : G₁.Point) :
    |dist x y - dist (propEdgeMap (G₂ := G₂) x) (propEdgeMap y)| ≤
      ((Fintype.card BEdge : ℝ) + 2) * δ := by
  cases x with
  | vertex u => exact (abs_dist_vertex_propEdgeMap_le hsrc htgt hδ0 hδ u y).trans (by linarith)
  | ray r _ => exact r.elim
  | edge e₁ s₁ =>
    cases y with
    | vertex v =>
      rw [dist_comm (.edge e₁ s₁ : G₁.Point), dist_comm (propEdgeMap (.edge e₁ s₁))]
      exact (abs_dist_vertex_propEdgeMap_le hsrc htgt hδ0 hδ v (.edge e₁ s₁)).trans (by linarith)
    | ray r _ => exact r.elim
    | edge e₂ s₂ =>
      by_cases he : e₁ = e₂
      · subst he
        let t₁ := propCoord (G₁.edgeLen_pos e₁) (G₂.edgeLen_pos e₁) s₁
        let t₂ := propCoord (G₁.edgeLen_pos e₁) (G₂.edgeLen_pos e₁) s₂
        have hd1 := G₁.dist_edgeMap_eq_min e₁ (Set.Ioo_subset_Icc_self s₁.2)
          (Set.Ioo_subset_Icc_self s₂.2)
        have hd2 := G₂.dist_edgeMap_eq_min e₁ (Set.Ioo_subset_Icc_self t₁.2)
          (Set.Ioo_subset_Icc_self t₂.2)
        rw [G₁.edgeMap_coe_Ioo, G₁.edgeMap_coe_Ioo] at hd1
        rw [G₂.edgeMap_coe_Ioo, G₂.edgeMap_coe_Ioo, ← hsrc, ← htgt] at hd2
        have hdiff : |t₂.1 - t₁.1| = |s₂.1 - s₁.1| * (G₂.edgeLen e₁ / G₁.edgeLen e₁) := by
          rw [show t₂.1 - t₁.1 = (s₂.1 - s₁.1) * (G₂.edgeLen e₁ / G₁.edgeLen e₁) by
            dsimp [t₁, t₂, propCoord]; ring, abs_mul,
            abs_of_pos (div_pos (G₂.edgeLen_pos e₁) (G₁.edgeLen_pos e₁))]
        have hmem : |s₂.1 - s₁.1| ∈ Set.Icc 0 (G₁.edgeLen e₁) :=
          ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [s₁.2.2, s₂.2.1], by linarith [s₁.2.1, s₂.2.2]⟩⟩
        have h1 := abs_le.mp (abs_prop_sub_le (G₁.edgeLen_pos e₁) hmem (hδ e₁))
        have h2 := abs_le.mp (abs_prop_compl_sub_le (G₁.edgeLen_pos e₁) hmem (hδ e₁))
        have hst := abs_le.mp
          (abs_dist_vertex_sub_le_of_same_skeleton hsrc htgt hδ0 hδ (G₁.src e₁) (G₁.tgt e₁))
        change |dist (Point.edge e₁ s₁ : G₁.Point) (.edge e₁ s₂) -
          dist (Point.edge e₁ t₁ : G₂.Point) (.edge e₁ t₂)| ≤ _
        rw [hd1, hd2, hdiff]
        exact (abs_min_sub_min_le_max _ _ _ _).trans
          (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
      · have hx1 : (Point.edge e₁ s₁ : G₁.Point) ∉ G₁.openEdgeSet e₂ :=
          Set.disjoint_left.mp (G₁.disjoint_openEdgeSet he) (G₁.edge_mem_openEdgeSet e₁ s₁)
        have hx2 : propEdgeMap (G₂ := G₂) (.edge e₁ s₁) ∉ G₂.openEdgeSet e₂ :=
          Set.disjoint_left.mp (G₂.disjoint_openEdgeSet he) (G₂.edge_mem_openEdgeSet e₁ _)
        have hd2 := dist_edge_eq_min_of_notMem hx2
          (propCoord (G₁.edgeLen_pos e₂) (G₂.edgeLen_pos e₂) s₂)
        rw [dist_edge_eq_min_of_notMem hx1,
          show propEdgeMap (G₂ := G₂) (.edge e₂ s₂) =
            .edge e₂ (propCoord (G₁.edgeLen_pos e₂) (G₂.edgeLen_pos e₂) s₂) from rfl,
          hd2, ← hsrc, ← htgt]
        refine (abs_tent_perturb_le (A := ((Fintype.card BEdge : ℝ) + 1) * δ)
          (G₁.edgeLen_pos e₂) (Set.Ioo_subset_Icc_self s₂.2) (hδ e₂) ?_ ?_).trans (by linarith)
        · rw [dist_comm (.edge e₁ s₁ : G₁.Point), dist_comm (propEdgeMap (.edge e₁ s₁))]
          exact abs_dist_vertex_propEdgeMap_le hsrc htgt hδ0 hδ (G₁.src e₂) (.edge e₁ s₁)
        · rw [dist_comm (.edge e₁ s₁ : G₁.Point), dist_comm (propEdgeMap (.edge e₁ s₁))]
          exact abs_dist_vertex_propEdgeMap_le hsrc htgt hδ0 hδ (G₁.tgt e₂) (.edge e₁ s₁)

end RaylessPerturb

/-- Persistence distortion distance perturbation bound on graphs sharing the same bounded-edge
skeleton: `persistenceDistortionDist G₁ G₂ ≤ (2 * card BEdge + 3) * δ`. -/
theorem persistenceDistortionDist_le_of_same_skeleton {V BEdge : Type*} [Fintype BEdge]
    {G₁ G₂ : MetricGraph V BEdge Empty} [Fact G₁.IsConnected] [Fact G₂.IsConnected]
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ) :
    persistenceDistortionDist G₁ G₂ ≤ (2 * (Fintype.card BEdge : ℝ) + 3) * δ :=
  persistenceDistortionDist_le_of_forall_exists_le G₁ G₂ (by positivity)
    (fun x₁ ↦ ⟨propEdgeMap x₁, dist_geodesicDiagram_propEdgeMap_le hsrc htgt hδ0 hδ x₁⟩)
    (fun x₂ ↦ ⟨propEdgeMap x₂, by
      rw [dist_comm]
      exact dist_geodesicDiagram_propEdgeMap_le hsrc.symm htgt.symm hδ0
        (fun e ↦ by rw [abs_sub_comm]; exact hδ e) x₂⟩)

/-- `ofEdgeLen` specialization of `persistenceDistortionDist_le_of_same_skeleton`. -/
theorem persistenceDistortionDist_ofEdgeLen_le {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsConnected]
    {ℓ' : BEdge → ℝ} (hℓ' : ∀ e, 0 < ℓ' e)
    [Fact (ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim).IsConnected]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : BEdge, |ℓ' e - G.edgeLen e| ≤ δ) :
    persistenceDistortionDist G (ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim) ≤
      (2 * (Fintype.card BEdge : ℝ) + 3) * δ :=
  persistenceDistortionDist_le_of_same_skeleton
    (G₁ := G) (G₂ := ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim) rfl rfl hδ0 fun e ↦ by
      rw [abs_sub_comm]; simpa only [ofEdgeLen_edgeLen] using hδ e

/-- Gromov–Hausdorff distance bound for edge-length perturbations on the same bounded-edge
skeleton: `ghDist G₁.Point G₂.Point ≤ (card BEdge + 2) * δ / 2`. -/
theorem ghDist_le_of_same_skeleton {V BEdge : Type*} [Fintype BEdge]
    {G₁ G₂ : MetricGraph V BEdge Empty} [Fact G₁.IsConnected] [Fact G₂.IsConnected]
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ) :
    GromovHausdorff.ghDist G₁.Point G₂.Point ≤ ((Fintype.card BEdge : ℝ) + 2) * δ / 2 := by
  have h := GromovHausdorff.ghDist_le_of_approx_subsets
    (s := (Set.univ : Set G₁.Point)) (Φ := fun x ↦ propEdgeMap (G₂ := G₂) x.1)
    (ε₁ := 0) (ε₂ := ((Fintype.card BEdge : ℝ) + 2) * δ) (ε₃ := 0)
    (fun x ↦ ⟨x, Set.mem_univ _, by simp⟩)
    (fun y ↦ ⟨⟨propEdgeMap (G₂ := G₁) y, Set.mem_univ _⟩, by rw [propEdgeMap_left_inv]; simp⟩)
    (fun x y ↦ abs_dist_propEdgeMap_le hsrc htgt hδ0 hδ x.1 y.1)
  linarith

/-- `ofEdgeLen` specialization of `ghDist_le_of_same_skeleton`. -/
theorem ghDist_ofEdgeLen_le {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsConnected]
    {ℓ' : BEdge → ℝ} (hℓ' : ∀ e, 0 < ℓ' e)
    [Fact (ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim).IsConnected]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : BEdge, |ℓ' e - G.edgeLen e| ≤ δ) :
    GromovHausdorff.ghDist G.Point (ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim).Point ≤
      ((Fintype.card BEdge : ℝ) + 2) * δ / 2 :=
  ghDist_le_of_same_skeleton (G₁ := G) (G₂ := ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim)
    rfl rfl hδ0 fun e ↦ by rw [abs_sub_comm]; simpa only [ofEdgeLen_edgeLen] using hδ e

/-- Stability of half-shortest-loop lengths under edge-length perturbations on a fixed skeleton:
`|G₁.halfShortestLoopLengths i - G₂.halfShortestLoopLengths (Fin.cast _ i)| ≤ card BEdge * δ / 2`.
-/
theorem halfShortestLoopLengths_perturb_abs_le {V BEdge Ray : Type*} [Fintype BEdge]
    {G₁ G₂ : MetricGraph V BEdge Ray} (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt)
    {δ : ℝ} (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ)
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) :
    |G₁.halfShortestLoopLengths i -
      G₂.halfShortestLoopLengths (Fin.cast (finrank_cycleSpace_eq_of_src_tgt hsrc htgt) i)| ≤
      (Fintype.card BEdge : ℝ) * δ / 2 := by
  have h := shortestLoopLengths_perturb_abs_le hsrc htgt hδ i
  rw [G₁.halfShortestLoopLengths_def, G₂.halfShortestLoopLengths_def, ← sub_div, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

end SameSkeletonPerturbation

section Base3StrictlyGenericDensity

private lemma base3_sum_lt {n : ℕ} (a : Fin n → Fin 3) :
    ∑ i : Fin n, (a i).val * 3 ^ i.val < 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin k, (a i.succ).val * 3 ^ (i.val + 1) =
        3 * ∑ i : Fin k, (a i.succ).val * 3 ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [hrest, pow_succ]; have := (a 0).isLt; have := ih (fun i ↦ a i.succ); omega

private lemma base3_sum_injective {n : ℕ} {a b : Fin n → Fin 3}
    (h : ∑ i : Fin n, (a i).val * 3 ^ i.val = ∑ i : Fin n, (b i).val * 3 ^ i.val) : a = b := by
  induction n with
  | zero => exact Subsingleton.elim a b
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have hmul : ∀ c : Fin (k + 1) → Fin 3, ∑ i : Fin k, (c i.succ).val * 3 ^ (i.val + 1) =
        3 * ∑ i : Fin k, (c i.succ).val * 3 ^ i.val := fun c ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, hmul] at h
    have := (a 0).isLt; have := (b 0).isLt
    have h0 : a 0 = b 0 := Fin.ext (by omega)
    have hsucc := ih (by omega : ∑ i : Fin k, (a i.succ).val * 3 ^ i.val =
      ∑ i : Fin k, (b i.succ).val * 3 ^ i.val)
    ext i; exact Fin.cases (congrArg Fin.val h0) (fun j ↦ congrArg (fun f ↦ (f j).val) hsucc) i

private lemma simple_walk_eq_of_mem_edges_iff {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u w : V} {p₁ p₂ : G.Walk u w} (h₁ : p₁.IsSimple) (h₂ : p₂.IsSimple)
    (he : ∀ e : BEdge, e ∈ p₁.edges ↔ e ∈ p₂.edges) : p₁ = p₂ := by
  induction p₁ with
  | nil u =>
    cases p₂ with
    | nil _ => rfl
    | consFwd e _ _ _ | consBwd e _ _ _ =>
      exact False.elim (by simpa using (he e).mpr List.mem_cons_self)
  | @consFwd u v₁ w e₁ hs₁ ht₁ q₁ ih =>
    have hnd₁ := h₁.edges_nodup; rw [Walk.isSimple_iff, Walk.support_consFwd, List.nodup_cons] at h₁
    rw [Walk.edges_consFwd, List.nodup_cons] at hnd₁
    cases p₂ with
    | nil _ => exact False.elim (by simpa using (he e₁).mp List.mem_cons_self)
    | @consFwd _ _ _ e₂ hs₂ ht₂ q₂ =>
      have hnd₂ := h₂.edges_nodup
      rw [Walk.isSimple_iff, Walk.support_consFwd, List.nodup_cons] at h₂
      rw [Walk.edges_consFwd, List.nodup_cons] at hnd₂
      have heq : e₁ = e₂ := by
        by_contra hne
        exact h₁.1 (hs₂ ▸ (q₁.endpoints_mem_support_of_mem_edges
          ((List.mem_cons.mp ((he e₂).mpr List.mem_cons_self)).resolve_left (Ne.symm hne))).1)
      subst heq; cases ht₁.symm.trans ht₂
      cases ih h₁.2 h₂.2 fun e ↦ by
        by_cases h : e = e₁
        · subst h; exact ⟨fun hm ↦ absurd hm hnd₁.1, fun hm ↦ absurd hm hnd₂.1⟩
        · simpa [Walk.edges_consFwd, h] using he e
      rfl
    | @consBwd _ _ _ e₂ ht₂ _ _ =>
      exfalso; by_cases hne : e₂ = e₁
      · subst hne; exact h₁.1 ((ht₁.symm.trans ht₂) ▸ q₁.start_mem_support)
      · exact h₁.1 (ht₂ ▸ (q₁.endpoints_mem_support_of_mem_edges
          ((List.mem_cons.mp ((he e₂).mpr List.mem_cons_self)).resolve_left hne)).2)
  | @consBwd u v₁ w e₁ ht₁ hs₁ q₁ ih =>
    have hnd₁ := h₁.edges_nodup; rw [Walk.isSimple_iff, Walk.support_consBwd, List.nodup_cons] at h₁
    rw [Walk.edges_consBwd, List.nodup_cons] at hnd₁
    cases p₂ with
    | nil _ => exact False.elim (by simpa using (he e₁).mp List.mem_cons_self)
    | @consFwd _ _ _ e₂ hs₂ _ _ =>
      exfalso; by_cases hne : e₂ = e₁
      · subst hne; exact h₁.1 ((hs₁.symm.trans hs₂) ▸ q₁.start_mem_support)
      · exact h₁.1 (hs₂ ▸ (q₁.endpoints_mem_support_of_mem_edges
          ((List.mem_cons.mp ((he e₂).mpr List.mem_cons_self)).resolve_left hne)).1)
    | @consBwd _ _ _ e₂ ht₂ hs₂ q₂ =>
      have hnd₂ := h₂.edges_nodup
      rw [Walk.isSimple_iff, Walk.support_consBwd, List.nodup_cons] at h₂
      rw [Walk.edges_consBwd, List.nodup_cons] at hnd₂
      have heq : e₁ = e₂ := by
        by_contra hne
        exact h₁.1 (ht₂ ▸ (q₁.endpoints_mem_support_of_mem_edges
          ((List.mem_cons.mp ((he e₂).mpr List.mem_cons_self)).resolve_left (Ne.symm hne))).2)
      subst heq; cases hs₁.symm.trans hs₂
      cases ih h₁.2 h₂.2 fun e ↦ by
        by_cases h : e = e₁
        · subst h; exact ⟨fun hm ↦ absurd hm hnd₁.1, fun hm ↦ absurd hm hnd₂.1⟩
        · simpa [Walk.edges_consBwd, h] using he e
      rfl

private lemma walk_length_eq_sum_indicator {V BEdge Ray : Type*} [Fintype BEdge]
    [DecidableEq BEdge] {G : MetricGraph V BEdge Ray} {u w : V} {p : G.Walk u w}
    (hp : p.IsSimple) :
    p.length = ∑ e : BEdge, (if e ∈ p.edges then (1 : ℝ) else 0) * G.edgeLen e := by
  rw [p.length_eq_sum_edges, ← List.sum_toFinset G.edgeLen hp.edges_nodup]
  trans ∑ e ∈ Finset.univ.filter (· ∈ p.edges), G.edgeLen e
  · exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

private lemma isStrictlyGenericFrom_of_ternary_inj {V BEdge Ray : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (v₀ : V)
    (hinj : Function.Injective fun c : BEdge → Fin 3 ↦
      ∑ e : BEdge, ((c e).val : ℝ) * G.edgeLen e) :
    G.IsStrictlyGenericFrom v₀ := by
  classical
  have hgen : G.IsGenericFrom v₀ := fun w ↦ by
    obtain ⟨p, hp⟩ := G.exists_walk_length_eq_dist v₀ w
    refine ⟨p, hp, fun q hq ↦ ?_⟩
    let ind : List BEdge → BEdge → Fin 3 := fun l e ↦ if e ∈ l then 1 else 0
    have hind : ∀ {r : G.Walk v₀ w}, r.IsSimple →
        r.length = ∑ e : BEdge, ((ind r.edges e).val : ℝ) * G.edgeLen e := fun {r} hr ↦ by
      rw [walk_length_eq_sum_indicator hr]
      exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e ∈ r.edges <;> simp [ind, h]
    have hce : ind q.edges = ind p.edges := hinj (by
      dsimp only
      rw [← hind hq.isSimple, ← hind hp.isSimple, (G.isShortestWalk_iff q).mp hq,
        (G.isShortestWalk_iff p).mp hp])
    refine simple_walk_eq_of_mem_edges_iff hq.isSimple hp.isSimple fun e ↦ ?_
    have he := congrFun hce e
    by_cases h1 : e ∈ q.edges <;> by_cases h2 : e ∈ p.edges <;> simp [ind, h1, h2] at he ⊢
  refine ⟨hgen, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  have hch_vec : ∀ (e : BEdge), e ∉ G.shortestPathTree v₀ →
      ∃ c : BEdge → Fin 3,
        (∑ e' : BEdge, ((c e').val : ℝ) * G.edgeLen e') = 2 * G.geodesicEdgeMax v₀ e ∧
        c e = 1 ∧ ∀ e' : BEdge, e' ∉ G.shortestPathTree v₀ → e' ≠ e → c e' = 0 := fun e he ↦ by
    obtain ⟨ps, hps, hpsT⟩ := G.exists_walk_shortestPathTree_eq_dist v₀ (G.src e)
    obtain ⟨pt, hpt, hptT⟩ := G.exists_walk_shortestPathTree_eq_dist v₀ (G.tgt e)
    have hnot : ∀ e', e' ∉ G.shortestPathTree v₀ → e' ∉ ps.edges ∧ e' ∉ pt.edges :=
      fun e' he' ↦ ⟨fun hm ↦ he' (hpsT e' hm), fun hm ↦ he' (hptT e' hm)⟩
    have hlt3 : ∀ e' : BEdge, (if e' ∈ ps.edges then 1 else 0) +
        (if e' ∈ pt.edges then 1 else 0) + (if e' = e then 1 else 0) < 3 := fun e' ↦ by
      by_cases h : e' = e
      · subst h; simp [(hnot e' he).1, (hnot e' he).2]
      · split_ifs <;> omega
    let c : BEdge → Fin 3 := fun e' ↦ ⟨(if e' ∈ ps.edges then 1 else 0) +
      (if e' ∈ pt.edges then 1 else 0) + (if e' = e then 1 else 0), hlt3 e'⟩
    refine ⟨c, ?_, Fin.ext (by simp [c, (hnot e he).1, (hnot e he).2]),
      fun e' he' hne ↦ Fin.ext (by simp [c, (hnot e' he').1, (hnot e' he').2, hne])⟩
    have hsum : (∑ e' : BEdge, ((c e').val : ℝ) * G.edgeLen e') =
        ps.length + pt.length + G.edgeLen e := by
      rw [walk_length_eq_sum_indicator hps.isSimple, walk_length_eq_sum_indicator hpt.isSimple,
        ← Finset.sum_add_distrib,
        show G.edgeLen e = ∑ e' : BEdge, (if e' = e then (1 : ℝ) else 0) * G.edgeLen e' by simp,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e' _ ↦ by dsimp only [c]; push_cast; split_ifs <;> ring
    rw [hsum, (G.isShortestWalk_iff ps).mp hps, (G.isShortestWalk_iff pt).mp hpt,
      G.geodesicEdgeMax_def]; ring
  obtain ⟨c₁, hsum₁, hc₁, _⟩ := hch_vec e₁ he₁; obtain ⟨c₂, hsum₂, _, hc₂⟩ := hch_vec e₂ he₂
  have hce : c₁ = c₂ := hinj (show (∑ e, ((c₁ e).val : ℝ) * G.edgeLen e) =
    ∑ e, ((c₂ e).val : ℝ) * G.edgeLen e by rw [hsum₁, hsum₂, heq])
  by_contra hne
  have hval := congrFun hce e₁; rw [hc₁, hc₂ e₁ he₁ hne] at hval; exact absurd hval (by decide)

private lemma exists_pos_gap_of_finite {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ gap > 0, ∀ a b : α, f a ≠ f b → gap ≤ |f a - f b| := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S : Finset (α × α) := Finset.univ.filter fun p ↦ f p.1 ≠ f p.2
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p ↦ |f p.1 - f p.2|) hS
    exact ⟨|f p.1 - f p.2|, abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2),
      fun a b hab ↦ hmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)⟩
  · exact ⟨1, zero_lt_one, fun a b hab ↦
      False.elim (hS ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩)⟩

/-- **Base-$3$ strictly generic perturbation density**: for any finite connected rayless metric
multigraph `G`, vertex `v₀ : V`, and `ε > 0`, perturbing edge lengths on the same skeleton by
`η * 3 ^ idx(e)` produces positive lengths `ℓ'` such that `G' := ofEdgeLen G.src G.tgt ℓ' hℓ'
Empty.elim` is strictly generic from `v₀` while lying within `ε` of `G` in edge lengths,
vertex geodesic persistence diagram, Gromov–Hausdorff distance, persistence distortion distance,
and all half-shortest-loop lengths. -/
theorem exists_isStrictlyGenericFrom_approx {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsConnected] (v₀ : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
      (_ : Fact (ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim).IsConnected),
      let G' := ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim
      G'.IsStrictlyGenericFrom v₀ ∧
      (∀ e : BEdge, |ℓ' e - G.edgeLen e| < ε) ∧
      dist (G'.vertexGeodesicDiagram v₀) (G.vertexGeodesicDiagram v₀) < ε ∧
      GromovHausdorff.ghDist G.Point G'.Point < ε ∧
      persistenceDistortionDist G G' < ε ∧
      ∀ i : Fin (Module.finrank (ZMod 2) G.cycleSpace),
        |G'.halfShortestLoopLengths
          (Fin.cast (finrank_cycleSpace_eq_of_src_tgt rfl rfl) i) -
          G.halfShortestLoopLengths i| < ε := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let n := Fintype.card BEdge; let idx : BEdge ≃ Fin n := Fintype.equivFin BEdge
  let origSum : (BEdge → Fin 3) → ℝ := fun c ↦ ∑ e : BEdge, ((c e).val : ℝ) * G.edgeLen e
  let b3Sum : (BEdge → Fin 3) → ℕ := fun c ↦ ∑ e : BEdge, (c e).val * 3 ^ (idx e).val
  obtain ⟨gap, hgap, hgap_le⟩ := exists_pos_gap_of_finite origSum
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hC : (0 : ℝ) < 2 * (n : ℝ) + 4 := by positivity
  let δ : ℝ := min (gap / 2) (ε / (2 * (n : ℝ) + 4))
  have hδ_pos : 0 < δ := lt_min (half_pos hgap) (div_pos hε hC)
  let η : ℝ := δ / (3 : ℝ) ^ n; have hη_pos : 0 < η := div_pos hδ_pos h3n
  let ℓ' : BEdge → ℝ := fun e ↦ G.edgeLen e + η * (3 : ℝ) ^ (idx e).val
  have hℓ' : ∀ e : BEdge, 0 < ℓ' e := fun e ↦ add_pos (G.edgeLen_pos e) (by positivity)
  let G' := ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim
  have hFact' : Fact G'.IsConnected := ⟨⟨(Fact.out : G.IsConnected).nonempty,
    isPreconnected_of_same_skeleton (G₁ := G) (G₂ := G') rfl rfl
      (Fact.out : G.IsConnected).isPreconnected⟩⟩
  have hδ_le : ∀ e : BEdge, |ℓ' e - G.edgeLen e| ≤ δ := fun e ↦ by
    rw [show ℓ' e - G.edgeLen e = η * (3 : ℝ) ^ (idx e).val by dsimp [ℓ']; ring,
      abs_of_pos (by positivity : 0 < η * (3 : ℝ) ^ (idx e).val)]
    calc η * (3 : ℝ) ^ (idx e).val ≤ η * (3 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (idx e).isLt.le) hη_pos.le
      _ = δ := div_mul_cancel₀ δ h3n.ne'
  have hb3_rew : ∀ c : BEdge → Fin 3, b3Sum c = ∑ i : Fin n, (c (idx.symm i)).val * 3 ^ i.val :=
    fun c ↦ Fintype.sum_equiv idx _ _ fun e ↦ by simp
  have htern_inj : Function.Injective fun c : BEdge → Fin 3 ↦
      ∑ e : BEdge, ((c e).val : ℝ) * G'.edgeLen e := fun c₁ c₂ h ↦ by
    dsimp only at h
    have hdec : ∀ c : BEdge → Fin 3,
        (∑ e : BEdge, ((c e).val : ℝ) * G'.edgeLen e) = origSum c + η * (b3Sum c : ℝ) := fun c ↦ by
      simp only [G', ofEdgeLen_edgeLen, ℓ', mul_add, Finset.sum_add_distrib, origSum, b3Sum,
        Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hdec c₁, hdec c₂] at h; by_contra hne
    by_cases ho : origSum c₁ = origSum c₂
    · rw [ho] at h
      have hnat : b3Sum c₁ = b3Sum c₂ :=
        Nat.cast_injective (mul_left_cancel₀ hη_pos.ne' (by linarith))
      rw [hb3_rew c₁, hb3_rew c₂] at hnat
      exact hne (funext fun e ↦ by simpa using congrFun (base3_sum_injective hnat) (idx e))
    · have hlt_n (c : BEdge → Fin 3) : (b3Sum c : ℝ) < (3 : ℝ) ^ n := by
        exact_mod_cast (hb3_rew c ▸ base3_sum_lt (fun i ↦ c (idx.symm i)))
      have habs : |(b3Sum c₂ : ℝ) - (b3Sum c₁ : ℝ)| ≤ (3 : ℝ) ^ n := abs_le.mpr
        ⟨by linarith [hlt_n c₁, Nat.cast_nonneg (α := ℝ) (b3Sum c₂)],
         by linarith [hlt_n c₂, Nat.cast_nonneg (α := ℝ) (b3Sum c₁)]⟩
      have hlt : |origSum c₁ - origSum c₂| < gap := by
        rw [show origSum c₁ - origSum c₂ = η * ((b3Sum c₂ : ℝ) - (b3Sum c₁ : ℝ)) by linarith,
          abs_mul, abs_of_pos hη_pos]
        exact (mul_le_mul_of_nonneg_left habs hη_pos.le).trans_lt
          (((div_mul_cancel₀ δ h3n.ne').le.trans (min_le_left _ _)).trans_lt (half_lt_self hgap))
      linarith [hgap_le c₁ c₂ ho]
  have hCδ : (2 * (n : ℝ) + 4) * δ ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')
  refine ⟨ℓ', hℓ', hFact', isStrictlyGenericFrom_of_ternary_inj G' v₀ htern_inj,
    fun e ↦ (hδ_le e).trans_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) n]),
    (dist_vertexGeodesicDiagram_ofEdgeLen_le G hℓ' Empty.elim hδ_pos.le hδ_le v₀).trans_lt
      (by linarith),
    (ghDist_ofEdgeLen_le G hℓ' hδ_pos.le hδ_le).trans_lt (by linarith),
    (persistenceDistortionDist_ofEdgeLen_le G hℓ' hδ_pos.le hδ_le).trans_lt (by linarith),
    fun i ↦ ?_⟩
  have hs := halfShortestLoopLengths_perturb_abs_le (G₁ := G) (G₂ := G') rfl rfl
    (fun e ↦ by rw [abs_sub_comm]; exact hδ_le e) i
  rw [abs_sub_comm] at hs; exact hs.trans_lt (by linarith)

/-- Immediate corollary of `exists_isStrictlyGenericFrom_approx` yielding `G'.IsGenericFrom v₀`. -/
theorem exists_isGenericFrom_approx {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) [Fact G.IsConnected] (v₀ : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
      (_ : Fact (ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim).IsConnected),
      let G' := ofEdgeLen G.src G.tgt ℓ' hℓ' Empty.elim
      G'.IsGenericFrom v₀ ∧
      (∀ e : BEdge, |ℓ' e - G.edgeLen e| < ε) ∧
      dist (G'.vertexGeodesicDiagram v₀) (G.vertexGeodesicDiagram v₀) < ε ∧
      GromovHausdorff.ghDist G.Point G'.Point < ε ∧
      persistenceDistortionDist G G' < ε ∧
      ∀ i : Fin (Module.finrank (ZMod 2) G.cycleSpace),
        |G'.halfShortestLoopLengths
          (Fin.cast (finrank_cycleSpace_eq_of_src_tgt rfl rfl) i) -
          G.halfShortestLoopLengths i| < ε :=
  let ⟨ℓ', hℓ', hF, hstrict, h1, h2, h3, h4, h5⟩ := exists_isStrictlyGenericFrom_approx G v₀ hε
  ⟨ℓ', hℓ', hF, hstrict.1, h1, h2, h3, h4, h5⟩

end Base3StrictlyGenericDensity

/-! ### 5. Nontrivial Persistence-Distortion Separation Witness -/

section Witnesses

/-- Nontrivial separation witness for `persistenceDistortionDist`: the single-segment graph
`segmentGraph 1 _` (whose geodesic diagram is empty at every basepoint) and the cycle graph
`cycleGraph 2 _` (whose geodesic diagram at `()` has one off-diagonal point) lie at strictly
positive persistence distortion distance. -/
theorem exists_persistenceDistortionDist_pos_nontrivial :
    ∃ (G₁ : MetricGraph Bool PUnit.{1} Empty) (G₂ : MetricGraph PUnit.{1} (Fin 1) Empty)
      (_ : Nontrivial G₁.Point) (_ : Nontrivial G₂.Point)
      (_ : Fact G₁.IsConnected) (_ : Fact G₂.IsConnected),
      0 < persistenceDistortionDist G₁ G₂ := by
  let G₁ := segmentGraph 1 zero_lt_one; let G₂ := cycleGraph 2 two_pos
  have hG₁_emp : ∀ x₁ : G₁.Point, G₁.geodesicDiagram x₁ = PlanarDiagramSpace.empty := fun x₁ ↦ by
    apply offDiagMultiset_injective
    rw [offDiagMultiset_empty, ← Multiset.card_eq_zero,
      G₁.card_offDiag_geodesicDiagram_eq_bettiNumber x₁, bettiNumber_def]; decide
  have hG₂_ne : G₂.geodesicDiagram (.vertex ()) ≠ PlanarDiagramSpace.empty := fun h ↦ by
    have hc := congrArg (fun D ↦ Multiset.card (PlanarDiagramSpace.offDiagMultiset D)) h
    rw [G₂.card_offDiag_geodesicDiagram_eq_bettiNumber (.vertex ()),
      offDiagMultiset_empty, Multiset.card_zero, bettiNumber_def] at hc; norm_num at hc
  refine ⟨G₁, G₂, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [persistenceDistortionDist_comm]
  exact (dist_pos.mpr hG₂_ne).trans_le
    (le_persistenceDistortionDist_of_forall_le_dist G₂ G₁ fun x₁ ↦ by rw [hG₁_emp x₁])

end Witnesses

end PerturbationAndGenericDensity

end MetricGraph
