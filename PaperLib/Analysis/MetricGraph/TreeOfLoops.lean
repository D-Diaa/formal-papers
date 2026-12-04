module

public import PaperLib.Analysis.MetricGraph.CycleBasis
public import PaperLib.Analysis.MetricGraph.Gluing
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Basis.Prod

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cycle-Space Gluing, Subdivision Isomorphisms, and Trees of Loops

Cycle-space homological invariance under interior bounded-edge subdivision and pointed wedge sum,
exact shortest loop lengths on canonical rayless families (`trivialTree`, `segmentGraph`,
`bouquetGraph`, `cycleGraph`), and the inductive class of trees of loops (`TreeOfLoopsModel`,
`IsTreeOfLoops`, `CombIso` functoriality, pairwise edge-disjoint cycle bases, total-length
inequalities, and `uniformBridgeGraph` / `unitThetaGraph` separation witnesses).

## Main declarations

- Length-preserving transfer: `MetricGraph.isShortestLoopSystem_map_iff_of_chainLength_eq`,
  `MetricGraph.shortestLoopLengths_eq_of_chainLength_eq`,
  `MetricGraph.halfShortestLoopLengths_eq_of_chainLength_eq`
- Subdivision: `MetricGraph.subdivideEdge_cycle_left_eq_right`,
  `MetricGraph.subdivideEdgeCycleEquiv`, `MetricGraph.finrank_cycleSpace_subdivideEdge`,
  `MetricGraph.bettiNumber_subdivideEdge`, `MetricGraph.isShortestLoopSystem_subdivideEdge_iff`,
  `MetricGraph.shortestLoopLengths_subdivideEdge`,
  `MetricGraph.halfShortestLoopLengths_subdivideEdge`
- Canonical families: `MetricGraph.cycleSpace_trivialTree`, `MetricGraph.cycleSpace_segmentGraph`,
  `MetricGraph.cycleSpace_bouquetGraph`, `MetricGraph.bouquetCycleBasis`,
  `MetricGraph.bouquetSortedBasis`, `MetricGraph.isShortestLoopSystem_bouquetSortedBasis`,
  `MetricGraph.shortestLoopLengths_bouquetGraph`,
  `MetricGraph.shortestLoopLengths_bouquetGraph_of_monotone`,
  `MetricGraph.halfShortestLoopLengths_bouquetGraph_of_monotone`,
  `MetricGraph.shortestLoopLengths_cycleGraph`, `MetricGraph.halfShortestLoopLengths_cycleGraph`
- Wedge sums & leaves: `MetricGraph.edgeBoundary_finsupp_sum`, `MetricGraph.pointedWedgeCycleEquiv`,
  `MetricGraph.finrank_cycleSpace_pointedWedge`, `MetricGraph.bettiNumber_pointedWedge`,
  `MetricGraph.pointedWedgeShortestLoopBasis`,
  `MetricGraph.isShortestLoopSystem_pointedWedgeShortestLoopBasis`,
  `MetricGraph.shortestLoopLengths_pointedWedge_eq_sort`,
  `MetricGraph.halfShortestLoopLengths_pointedWedge_eq_sort`,
  `MetricGraph.multiset_shortestLoopLengths_pointedWedge`,
  `MetricGraph.sum_shortestLoopLengths_pointedWedge`, `MetricGraph.pointedWedgeRaylessCycleEquiv`,
  `MetricGraph.attachLeafSegmentCycleEquiv`, `MetricGraph.shortestLoopLengths_attachLeafSegment`
- Trees of loops & witnesses: `MetricGraph.TreeOfLoopsModel`, `MetricGraph.IsTreeOfLoops`,
  `MetricGraph.IsTreeOfLoops.induction`, `MetricGraph.CombIso.pointedWedge`,
  `MetricGraph.CombIso.pointedWedgeRayless`, `MetricGraph.CombIso.exists_subdivideEdge_combIso`,
  `MetricGraph.CombIso.isTreeOfLoops_iff`, `MetricGraph.isTreeOfLoops_bouquetGraph`,
  `MetricGraph.IsTreeOfLoops.exists_pairwise_disjoint_cycleBasis`,
  `MetricGraph.sum_shortestLoopLengths_le_sum_edgeLen_of_pairwise_disjoint`,
  `MetricGraph.IsTreeOfLoops.sum_shortestLoopLengths_le_sum_edgeLen`,
  `MetricGraph.uniformBridgeGraph`, `MetricGraph.unitThetaGraph`,
  `MetricGraph.not_isTreeOfLoops_uniformBridgeGraph`,
  `MetricGraph.not_isTreeOfLoops_unitThetaGraph`, `MetricGraph.exists_isTreeOfLoops_nontrivial`,
  `MetricGraph.exists_not_isTreeOfLoops_nontrivial`
-/

@[expose] public section

namespace MetricGraph

/-! ### 1. Length-Preserving Cycle-Space Transfer -/

section CycleLengthTransfer
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}

/-- A length-preserving $\mathbb{F}_2$-linear equivalence preserves `IsShortestLoopSystem`. -/
theorem isShortestLoopSystem_map_of_chainLength_eq (e : G₁.cycleSpace ≃ₗ[ZMod 2] G₂.cycleSpace)
    (hlen : ∀ c : G₁.cycleSpace, G₂.chainLength (e c).1 = G₁.chainLength c.1)
    {b : Module.Basis (Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) (ZMod 2) G₁.cycleSpace}
    (hb : G₁.IsShortestLoopSystem b) :
    G₂.IsShortestLoopSystem ((b.map e).reindex (finCongr e.finrank_eq)) := by
  let hdim := e.finrank_eq
  have hmap : ∀ j, G₂.basisLengths ((b.map e).reindex (finCongr hdim)) j =
      G₁.basisLengths b (Fin.cast hdim.symm j) := fun j ↦ by
    rw [G₂.basisLengths_def, G₁.basisLengths_def, Module.Basis.reindex_apply]; exact hlen _
  refine ⟨fun _ _ hj ↦ by rw [hmap, hmap]; exact hb.monotone hj, fun b₂' hb₂' j ↦ ?_⟩
  let b₁' := (b₂'.map e.symm).reindex (finCongr hdim.symm)
  have hb₁' : ∀ k, G₁.basisLengths b₁' k = G₂.basisLengths b₂' (Fin.cast hdim k) := fun k ↦ by
    simpa [G₁.basisLengths_def, G₂.basisLengths_def, b₁', Module.Basis.reindex_apply] using
      (hlen (e.symm _)).symm
  have hle := hb.le_of_monotone (fun _ _ hk ↦ by rw [hb₁', hb₁']; exact hb₂' hk)
    (Fin.cast hdim.symm j)
  rw [hmap]; rwa [hb₁', Fin.cast_cast, Fin.cast_refl, id_eq] at hle

/-- Bi-directional transfer of `IsShortestLoopSystem` along a length-preserving equivalence. -/
theorem isShortestLoopSystem_map_iff_of_chainLength_eq (e : G₁.cycleSpace ≃ₗ[ZMod 2] G₂.cycleSpace)
    (hlen : ∀ c : G₁.cycleSpace, G₂.chainLength (e c).1 = G₁.chainLength c.1)
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) (ZMod 2) G₁.cycleSpace) :
    G₂.IsShortestLoopSystem ((b.map e).reindex (finCongr e.finrank_eq)) ↔
      G₁.IsShortestLoopSystem b := by
  refine ⟨fun h ↦ ?_, isShortestLoopSystem_map_of_chainLength_eq e hlen⟩
  have hback := isShortestLoopSystem_map_of_chainLength_eq e.symm
    (fun d ↦ by simpa using (hlen (e.symm d)).symm) h
  rwa [show (((b.map e).reindex (finCongr e.finrank_eq)).map e.symm).reindex
      (finCongr e.symm.finrank_eq) = b by ext i; simp [Module.Basis.reindex_apply]] at hback

/-- A length-preserving $\mathbb{F}_2$-linear equivalence preserves `shortestLoopLengths`. -/
theorem shortestLoopLengths_eq_of_chainLength_eq (e : G₁.cycleSpace ≃ₗ[ZMod 2] G₂.cycleSpace)
    (hlen : ∀ c : G₁.cycleSpace, G₂.chainLength (e c).1 = G₁.chainLength c.1)
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) :
    G₂.shortestLoopLengths (Fin.cast e.finrank_eq i) = G₁.shortestLoopLengths i := by
  rw [shortestLoopLengths_eq_of_isShortestLoopSystem
      (isShortestLoopSystem_map_of_chainLength_eq e hlen G₁.shortestLoopBasis_spec),
    G₂.basisLengths_def, Module.Basis.reindex_apply]
  simpa [G₁.shortestLoopLengths_def, G₁.basisLengths_def] using hlen (G₁.shortestLoopBasis i)

/-- A length-preserving $\mathbb{F}_2$-linear equivalence preserves `halfShortestLoopLengths`. -/
theorem halfShortestLoopLengths_eq_of_chainLength_eq (e : G₁.cycleSpace ≃ₗ[ZMod 2] G₂.cycleSpace)
    (hlen : ∀ c : G₁.cycleSpace, G₂.chainLength (e c).1 = G₁.chainLength c.1)
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) :
    G₂.halfShortestLoopLengths (Fin.cast e.finrank_eq i) = G₁.halfShortestLoopLengths i := by
  rw [G₂.halfShortestLoopLengths_def, G₁.halfShortestLoopLengths_def,
    shortestLoopLengths_eq_of_chainLength_eq e hlen i]
end CycleLengthTransfer

/-! ### 2. Interior Edge Subdivision Cycle-Space Isomorphism -/

section SubdivideEdgeCycles
variable {V BEdge Ray : Type*}

private lemma sum_subdivideEdgeIdx {e₀ : BEdge} [inst : Fintype (SubdivideEdgeIdx e₀)]
    [Fintype {e : BEdge // e ≠ e₀}] {α : Type*} [AddCommMonoid α] (f : SubdivideEdgeIdx e₀ → α) :
    ∑ e : SubdivideEdgeIdx e₀, f e =
      (∑ e : {e : BEdge // e ≠ e₀}, f (.inl e)) + (f (.inr true) + f (.inr false)) := by
  have h : inst = @instFintypeSum _ _ _ _ := Subsingleton.elim _ _
  subst h; rw [Fintype.sum_sum_type, Fintype.sum_bool]

private lemma sum_bEdge_split_at [Fintype BEdge] [DecidableEq BEdge] (e₀ : BEdge)
    {α : Type*} [AddCommMonoid α] (f : BEdge → α) :
    ∑ e : BEdge, f e = (∑ e : {e : BEdge // e ≠ e₀}, f e.1) + f e₀ := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f e₀, add_comm]

/-- On any binary cycle `c` of `G.subdivideEdge e₀ t₀ ht₀`, `c.1 (.inr false) = c.1 (.inr true)`. -/
theorem subdivideEdge_cycle_left_eq_right (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) [Fintype (SubdivideEdgeIdx e₀)]
    (c : (G.subdivideEdge e₀ t₀ ht₀).cycleSpace) : c.1 (.inr false) = c.1 (.inr true) := by
  classical
  have : Finite {e : BEdge // e ≠ e₀} :=
    Finite.of_injective (Sum.inl : {e : BEdge // e ≠ e₀} → SubdivideEdgeIdx e₀) Sum.inl_injective
  cases nonempty_fintype {e : BEdge // e ≠ e₀}
  have h0 := DFunLike.congr_fun (((G.subdivideEdge e₀ t₀ ht₀).mem_cycleSpace_iff c.1).mp c.2) none
  rw [(G.subdivideEdge e₀ t₀ ht₀).edgeBoundary_apply c.1 none, sum_subdivideEdgeIdx] at h0
  simp only [subdivideEdge_src_inl, subdivideEdge_tgt_inl, subdivideEdge_src_inr_false,
    subdivideEdge_tgt_inr_false, subdivideEdge_src_inr_true, subdivideEdge_tgt_inr_true,
    reduceCtorEq, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero] at h0
  exact (CharTwo.add_eq_zero.mp h0).symm

variable [Fintype BEdge] (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
  (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) [Fintype (SubdivideEdgeIdx e₀)]

private lemma edgeBoundary_subdivideEdge_of_eq (c : SubdivideEdgeIdx e₀ → ZMod 2)
    (heq : c (.inr false) = c (.inr true)) : (G.subdivideEdge e₀ t₀ ht₀).edgeBoundary c =
      Finsupp.mapDomain some (G.edgeBoundary fun e ↦ by
        classical exact if h : e = e₀ then c (.inr false) else c (.inl ⟨e, h⟩)) := by
  classical
  rw [(G.subdivideEdge e₀ t₀ ht₀).edgeBoundary_def, sum_subdivideEdgeIdx, G.edgeBoundary_def,
    sum_bEdge_split_at e₀, Finsupp.mapDomain_add]
  change _ = (Finsupp.mapDomain.addMonoidHom some) (∑ e : {e : BEdge // e ≠ e₀}, _) +
    Finsupp.mapDomain some _
  rw [map_sum]; congr 1
  · exact Finset.sum_congr rfl fun e _ ↦ by
      change _ = Finsupp.mapDomain some _
      simp [e.2, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  · simp only [subdivideEdge_src_inr_false, subdivideEdge_tgt_inr_false,
      subdivideEdge_src_inr_true, subdivideEdge_tgt_inr_true, ↓reduceDIte, heq, ← smul_add,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    congr 1; ext v; rcases v with _ | v <;> simp [CharTwo.add_self_eq_zero, add_comm]

/-- Length-preserving $\mathbb{F}_2$-linear equivalence
$Z_1(\mathrm{Subdiv}(\mathcal{G}, e_0, t_0)) \simeq Z_1(\mathcal{G})$. -/
noncomputable def subdivideEdgeCycleEquiv :
    (G.subdivideEdge e₀ t₀ ht₀).cycleSpace ≃ₗ[ZMod 2] G.cycleSpace where
  toFun c :=
    ⟨fun e ↦ by classical exact if h : e = e₀ then c.1 (.inr false) else c.1 (.inl ⟨e, h⟩), by
      classical rw [G.mem_cycleSpace_iff]
      have h := edgeBoundary_subdivideEdge_of_eq G e₀ t₀ ht₀ c.1
        (subdivideEdge_cycle_left_eq_right G e₀ t₀ ht₀ c)
      rw [((G.subdivideEdge e₀ t₀ ht₀).mem_cycleSpace_iff c.1).mp c.2] at h
      exact Finsupp.mapDomain_injective (Option.some_injective V)
        (by rw [Finsupp.mapDomain_zero]; exact h.symm)⟩
  map_add' _ _ := by classical ext e; by_cases h : e = e₀ <;> simp [h]
  map_smul' _ _ := by classical ext e; by_cases h : e = e₀ <;> simp [h]
  invFun d := ⟨fun | .inl e => d.1 e.1 | .inr _ => d.1 e₀, by
    classical rw [(G.subdivideEdge e₀ t₀ ht₀).mem_cycleSpace_iff,
      edgeBoundary_subdivideEdge_of_eq G e₀ t₀ ht₀ _ rfl,
      show (fun e : BEdge ↦ if h : e = e₀ then d.1 e₀ else d.1 e) = d.1 from
        funext fun e ↦ by by_cases he : e = e₀ <;> simp [he],
      (G.mem_cycleSpace_iff d.1).mp d.2, Finsupp.mapDomain_zero]⟩
  left_inv c := by
    classical ext e; rcases e with ⟨e', he'⟩ | (false | true)
    exacts [by simp [he'], by simp, by simp [subdivideEdge_cycle_left_eq_right G e₀ t₀ ht₀ c]]
  right_inv d := by classical ext e; by_cases h : e = e₀ <;> simp [h]

lemma subdivideEdgeCycleEquiv_def [DecidableEq BEdge] (c : (G.subdivideEdge e₀ t₀ ht₀).cycleSpace)
    (e : BEdge) : (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀ c).1 e =
      if h : e = e₀ then c.1 (.inr false) else c.1 (.inl ⟨e, h⟩) := by
  simp only [subdivideEdgeCycleEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> rfl
@[simp, grind =] lemma subdivideEdgeCycleEquiv_apply_self
    (c : (G.subdivideEdge e₀ t₀ ht₀).cycleSpace) :
    (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀ c).1 e₀ = c.1 (.inr false) := by
  classical rw [subdivideEdgeCycleEquiv_def]; simp
@[simp, grind =] lemma subdivideEdgeCycleEquiv_apply_of_ne
    (c : (G.subdivideEdge e₀ t₀ ht₀).cycleSpace) {e : BEdge} (he : e ≠ e₀) :
    (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀ c).1 e = c.1 (.inl ⟨e, he⟩) := by
  classical rw [subdivideEdgeCycleEquiv_def]; simp [he]
@[simp, grind =] lemma subdivideEdgeCycleEquiv_symm_apply_inl (d : G.cycleSpace)
    (e : {e : BEdge // e ≠ e₀}) :
    ((G.subdivideEdgeCycleEquiv e₀ t₀ ht₀).symm d).1 (.inl e) = d.1 e.1 := rfl
@[simp, grind =] lemma subdivideEdgeCycleEquiv_symm_apply_inr (d : G.cycleSpace) (b : Bool) :
    ((G.subdivideEdgeCycleEquiv e₀ t₀ ht₀).symm d).1 (.inr b) = d.1 e₀ := rfl

/-- `subdivideEdgeCycleEquiv.symm` preserves `chainLength`. -/
@[simp, grind =] theorem chainLength_subdivideEdgeCycleEquiv_symm (d : G.cycleSpace) :
    (G.subdivideEdge e₀ t₀ ht₀).chainLength
      ((G.subdivideEdgeCycleEquiv e₀ t₀ ht₀).symm d).1 = G.chainLength d.1 := by
  classical
  rw [(G.subdivideEdge e₀ t₀ ht₀).chainLength_def, chainSupport_def, Finset.sum_filter,
    G.chainLength_def, chainSupport_def, Finset.sum_filter, sum_subdivideEdgeIdx,
    sum_bEdge_split_at e₀]
  simp only [subdivideEdgeCycleEquiv_symm_apply_inl, subdivideEdgeCycleEquiv_symm_apply_inr,
    subdivideEdge_edgeLen_inl, subdivideEdge_edgeLen_inr_false, subdivideEdge_edgeLen_inr_true]
  congr 1; by_cases h : d.1 e₀ = 0 <;> simp [h]
/-- `subdivideEdgeCycleEquiv` preserves `chainLength`. -/
@[simp, grind =] theorem chainLength_subdivideEdgeCycleEquiv
    (c : (G.subdivideEdge e₀ t₀ ht₀).cycleSpace) :
    G.chainLength (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀ c).1 =
      (G.subdivideEdge e₀ t₀ ht₀).chainLength c.1 := by
  simpa using (chainLength_subdivideEdgeCycleEquiv_symm G e₀ t₀ ht₀
    (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀ c)).symm
/-- Interior bounded-edge subdivision preserves `Module.finrank (ZMod 2) G.cycleSpace`. -/
theorem finrank_cycleSpace_subdivideEdge :
    Module.finrank (ZMod 2) (G.subdivideEdge e₀ t₀ ht₀).cycleSpace =
      Module.finrank (ZMod 2) G.cycleSpace := (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀).finrank_eq
/-- Interior bounded-edge subdivision preserves `bettiNumber` unconditionally for finite `V`. -/
theorem bettiNumber_subdivideEdge [Fintype V] :
    (G.subdivideEdge e₀ t₀ ht₀).bettiNumber = G.bettiNumber := by
  classical rw [bettiNumber_def, bettiNumber_def, Fintype.card_option]
  have hcard : Fintype.card (SubdivideEdgeIdx e₀) = Fintype.card BEdge + 1 := by
    convert @card_subdivideEdgeIdx BEdge _ (Classical.decEq BEdge) e₀
  rw [hcard]; omega
/-- Interior bounded-edge subdivision preserves `IsShortestLoopSystem`. -/
theorem isShortestLoopSystem_subdivideEdge_iff
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) (G.subdivideEdge e₀ t₀ ht₀).cycleSpace))
      (ZMod 2) (G.subdivideEdge e₀ t₀ ht₀).cycleSpace) :
    G.IsShortestLoopSystem ((b.map (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀)).reindex
        (finCongr (G.finrank_cycleSpace_subdivideEdge e₀ t₀ ht₀))) ↔
      (G.subdivideEdge e₀ t₀ ht₀).IsShortestLoopSystem b :=
  isShortestLoopSystem_map_iff_of_chainLength_eq (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀)
    (chainLength_subdivideEdgeCycleEquiv G e₀ t₀ ht₀) b
/-- Interior bounded-edge subdivision preserves `shortestLoopLengths`. -/
theorem shortestLoopLengths_subdivideEdge
    (i : Fin (Module.finrank (ZMod 2) (G.subdivideEdge e₀ t₀ ht₀).cycleSpace)) :
    G.shortestLoopLengths (Fin.cast (G.finrank_cycleSpace_subdivideEdge e₀ t₀ ht₀) i) =
      (G.subdivideEdge e₀ t₀ ht₀).shortestLoopLengths i :=
  shortestLoopLengths_eq_of_chainLength_eq (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀)
    (chainLength_subdivideEdgeCycleEquiv G e₀ t₀ ht₀) i
/-- Interior bounded-edge subdivision preserves `halfShortestLoopLengths`. -/
theorem halfShortestLoopLengths_subdivideEdge
    (i : Fin (Module.finrank (ZMod 2) (G.subdivideEdge e₀ t₀ ht₀).cycleSpace)) :
    G.halfShortestLoopLengths (Fin.cast (G.finrank_cycleSpace_subdivideEdge e₀ t₀ ht₀) i) =
      (G.subdivideEdge e₀ t₀ ht₀).halfShortestLoopLengths i :=
  halfShortestLoopLengths_eq_of_chainLength_eq (G.subdivideEdgeCycleEquiv e₀ t₀ ht₀)
    (chainLength_subdivideEdgeCycleEquiv G e₀ t₀ ht₀) i
end SubdivideEdgeCycles

/-! ### 3. Canonical Rayless Families: Cycle Spaces and Shortest Loop Lengths -/

section CanonicalFamilyCycles
/-- The binary cycle space of `trivialTree` is `⊥`. -/
@[simp] theorem cycleSpace_trivialTree : trivialTree.cycleSpace = ⊥ :=
  eq_bot_iff.mpr fun _ _ ↦ funext fun e ↦ Empty.elim e
/-- The binary cycle space of `trivialTree` has dimension `0`. -/
@[simp] theorem finrank_cycleSpace_trivialTree :
    Module.finrank (ZMod 2) trivialTree.cycleSpace = 0 := by
  rw [cycleSpace_trivialTree, finrank_bot]
/-- The combinatorial Betti number of `trivialTree` is `0`. -/
@[simp] theorem bettiNumber_trivialTree : trivialTree.bettiNumber = 0 := by
  rw [bettiNumber_def]; decide
/-- The binary cycle space of `segmentGraph L hL` is `⊥`. -/
@[simp] theorem cycleSpace_segmentGraph (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).cycleSpace = ⊥ := by
  rw [eq_bot_iff]; intro c hc
  have h0 := DFunLike.congr_fun (((segmentGraph L hL).mem_cycleSpace_iff c).mp hc) false
  rw [(segmentGraph L hL).edgeBoundary_apply c false] at h0
  ext e; simpa [Fintype.sum_unique, segmentGraph_src, segmentGraph_tgt] using h0
/-- The binary cycle space of `segmentGraph L hL` has dimension `0`. -/
@[simp] theorem finrank_cycleSpace_segmentGraph (L : ℝ) (hL : 0 < L) :
    Module.finrank (ZMod 2) (segmentGraph L hL).cycleSpace = 0 := by
  rw [cycleSpace_segmentGraph L hL, finrank_bot]
/-- The combinatorial Betti number of `segmentGraph L hL` is `0`. -/
@[simp] theorem bettiNumber_segmentGraph (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).bettiNumber = 0 := by rw [bettiNumber_def]; decide

section BouquetCycles
variable (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i)
/-- Every edge of `bouquetGraph m ℓ hℓ` is a self-loop, so `edgeBoundary = 0`. -/
@[simp] theorem edgeBoundary_bouquetGraph_eq_zero : (bouquetGraph m ℓ hℓ).edgeBoundary = 0 := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun v ↦ ?_
  rw [(bouquetGraph m ℓ hℓ).edgeBoundary_apply c v]
  exact Finset.sum_eq_zero fun _ _ ↦ by
    simp only [bouquetGraph_src, bouquetGraph_tgt]; split_ifs <;> simp [CharTwo.add_self_eq_zero]
/-- On `bouquetGraph m ℓ hℓ`, every binary `1`-chain is a cycle (`cycleSpace = ⊤`). -/
@[simp] theorem cycleSpace_bouquetGraph : (bouquetGraph m ℓ hℓ).cycleSpace = ⊤ := by
  rw [(bouquetGraph m ℓ hℓ).cycleSpace_def, edgeBoundary_bouquetGraph_eq_zero, LinearMap.ker_zero]
/-- The combinatorial Betti number of `bouquetGraph m ℓ hℓ` equals `m`. -/
@[simp] theorem bettiNumber_bouquetGraph : (bouquetGraph m ℓ hℓ).bettiNumber = m := by
  rw [bettiNumber_def, Fintype.card_fin, Fintype.card_punit]; omega
/-- The cycle space of `bouquetGraph m ℓ hℓ` has $\mathbb{F}_2$-dimension `m`. -/
@[simp] theorem finrank_cycleSpace_bouquetGraph :
    Module.finrank (ZMod 2) (bouquetGraph m ℓ hℓ).cycleSpace = m := by
  rw [(bouquetGraph m ℓ hℓ).finrank_cycleSpace_eq_bettiNumber (isConnected_bouquetGraph m ℓ hℓ),
    bettiNumber_bouquetGraph]

private lemma sum_smul_singleChain_apply {E : Type*} [Fintype E] (g : E → ZMod 2) (e : E) :
    (∑ i : E, g i • singleChain i) e = g e := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single e (fun j _ hj ↦ by simp [singleChain_of_ne hj.symm])
    (fun h ↦ absurd (Finset.mem_univ e) h)]; simp

/-- Elementary indicator cycle basis `i ↦ singleChain i` of `(bouquetGraph m ℓ hℓ).cycleSpace`. -/
noncomputable def bouquetCycleBasis :
    Module.Basis (Fin m) (ZMod 2) (bouquetGraph m ℓ hℓ).cycleSpace :=
  Module.Basis.mk (v := fun i : Fin m ↦ ⟨singleChain i, by rw [cycleSpace_bouquetGraph]; trivial⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have h := congrFun (congrArg Subtype.val hg) i
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, Pi.zero_apply] at h
      rwa [sum_smul_singleChain_apply] at h)
    (fun z _ ↦ by
      rw [show z = ∑ i : Fin m, z.1 i • (⟨singleChain i, by rw [cycleSpace_bouquetGraph]; trivial⟩
          : (bouquetGraph m ℓ hℓ).cycleSpace) by
        ext e; simp only [Submodule.coe_sum, Submodule.coe_smul]
        exact (sum_smul_singleChain_apply z.1 e).symm]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
lemma bouquetCycleBasis_def (i : Fin m) : (bouquetCycleBasis m ℓ hℓ i).1 = singleChain i := by
  rw [bouquetCycleBasis, Module.Basis.mk_apply]
@[simp, grind =] lemma bouquetCycleBasis_apply_val (i j : Fin m) :
    (bouquetCycleBasis m ℓ hℓ i).1 j = if j = i then 1 else 0 := by
  rw [bouquetCycleBasis_def]; by_cases h : j = i <;> simp [h]
@[simp, grind =] lemma chainLength_bouquetCycleBasis (i : Fin m) :
    (bouquetGraph m ℓ hℓ).chainLength (bouquetCycleBasis m ℓ hℓ i).1 = ℓ i := by
  rw [bouquetCycleBasis_def, (bouquetGraph m ℓ hℓ).chainLength_singleChain, bouquetGraph_edgeLen]

/-- Sorted indicator basis of `bouquetGraph m ℓ hℓ` indexed by `Fin (finrank ...)`. -/
noncomputable def bouquetSortedBasis :
    Module.Basis (Fin (Module.finrank (ZMod 2) (bouquetGraph m ℓ hℓ).cycleSpace)) (ZMod 2)
      (bouquetGraph m ℓ hℓ).cycleSpace :=
  ((bouquetCycleBasis m ℓ hℓ).reindex (Tuple.sort ℓ).symm).reindex
    (finCongr (finrank_cycleSpace_bouquetGraph m ℓ hℓ).symm)
lemma bouquetSortedBasis_apply (i : Fin m) :
    bouquetSortedBasis m ℓ hℓ (Fin.cast (finrank_cycleSpace_bouquetGraph m ℓ hℓ).symm i) =
      bouquetCycleBasis m ℓ hℓ (Tuple.sort ℓ i) := by
  simp [bouquetSortedBasis, Module.Basis.reindex_apply]

/-- The sorted indicator loops form a shortest loop system of `bouquetGraph m ℓ hℓ`. -/
theorem isShortestLoopSystem_bouquetSortedBasis :
    (bouquetGraph m ℓ hℓ).IsShortestLoopSystem (bouquetSortedBasis m ℓ hℓ) := by
  let hdim := finrank_cycleSpace_bouquetGraph m ℓ hℓ; let σ := Tuple.sort ℓ
  have hlen : ∀ k, (bouquetGraph m ℓ hℓ).basisLengths (bouquetSortedBasis m ℓ hℓ) k =
      ℓ (σ (Fin.cast hdim k)) := fun k ↦ by
    rw [(bouquetGraph m ℓ hℓ).basisLengths_def]
    conv_lhs => rw [show k = Fin.cast hdim.symm (Fin.cast hdim k) by simp,
      bouquetSortedBasis_apply, chainLength_bouquetCycleBasis]
  rw [(bouquetGraph m ℓ hℓ).isShortestLoopSystem_iff_greedy]
  refine ⟨fun k₁ k₂ hk ↦ by rw [hlen, hlen]; exact Tuple.monotone_sort ℓ hk, fun k z hz ↦ ?_⟩
  rw [show (bouquetGraph m ℓ hℓ).chainLength (bouquetSortedBasis m ℓ hℓ k).1 =
    ℓ (σ (Fin.cast hdim k)) from hlen k]
  have hex : ∃ j : Fin m, Fin.cast hdim k ≤ j ∧ z.1 (σ j) ≠ 0 := by
    by_contra hno; push Not at hno; apply hz
    rw [show z = ∑ j : Fin m, z.1 (σ j) • bouquetCycleBasis m ℓ hℓ (σ j) by
      rw [Equiv.sum_comp σ (fun i ↦ z.1 i • bouquetCycleBasis m ℓ hℓ i)]
      ext e; simp only [Submodule.coe_sum, Submodule.coe_smul, bouquetCycleBasis_def]
      exact (sum_smul_singleChain_apply z.1 e).symm]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hjk : j < Fin.cast hdim k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨Fin.cast hdim.symm j, hjk, bouquetSortedBasis_apply m ℓ hℓ j⟩)
    · rw [hno j (not_lt.mp hjk), zero_smul]; exact Submodule.zero_mem _
  obtain ⟨j, hkj, hzj⟩ := hex
  refine (Tuple.monotone_sort ℓ hkj).trans ?_
  rw [(bouquetGraph m ℓ hℓ).chainLength_def]
  simpa [bouquetGraph_edgeLen] using Finset.single_le_sum (f := (bouquetGraph m ℓ hℓ).edgeLen)
    (fun e _ ↦ (bouquetGraph m ℓ hℓ).edgeLen_nonneg e) (mem_chainSupport_iff.mpr hzj)

/-- Exact shortest loop lengths of `bouquetGraph m ℓ hℓ`: the sorted permutation of `ℓ`. -/
theorem shortestLoopLengths_bouquetGraph (i : Fin m) : (bouquetGraph m ℓ hℓ).shortestLoopLengths
    (Fin.cast (finrank_cycleSpace_bouquetGraph m ℓ hℓ).symm i) = ℓ (Tuple.sort ℓ i) := by
  rw [shortestLoopLengths_eq_of_isShortestLoopSystem
      (isShortestLoopSystem_bouquetSortedBasis m ℓ hℓ),
    (bouquetGraph m ℓ hℓ).basisLengths_def, bouquetSortedBasis_apply, chainLength_bouquetCycleBasis]
/-- Exact half-shortest-loop lengths of `bouquetGraph m ℓ hℓ`. -/
theorem halfShortestLoopLengths_bouquetGraph (i : Fin m) :
    (bouquetGraph m ℓ hℓ).halfShortestLoopLengths
        (Fin.cast (finrank_cycleSpace_bouquetGraph m ℓ hℓ).symm i) = ℓ (Tuple.sort ℓ i) / 2 := by
  rw [(bouquetGraph m ℓ hℓ).halfShortestLoopLengths_def, shortestLoopLengths_bouquetGraph]
/-- When `ℓ` is monotone, `shortestLoopLengths` on `bouquetGraph m ℓ hℓ` equals `ℓ`. -/
theorem shortestLoopLengths_bouquetGraph_of_monotone (hmono : Monotone ℓ) (i : Fin m) :
    (bouquetGraph m ℓ hℓ).shortestLoopLengths
        (Fin.cast (finrank_cycleSpace_bouquetGraph m ℓ hℓ).symm i) = ℓ i := by
  rw [shortestLoopLengths_bouquetGraph, Tuple.sort_eq_refl_iff_monotone.mpr hmono]; rfl
/-- When `ℓ` is monotone, `halfShortestLoopLengths` on `bouquetGraph m ℓ hℓ` equals `ℓ / 2`. -/
theorem halfShortestLoopLengths_bouquetGraph_of_monotone (hmono : Monotone ℓ) (i : Fin m) :
    (bouquetGraph m ℓ hℓ).halfShortestLoopLengths
        (Fin.cast (finrank_cycleSpace_bouquetGraph m ℓ hℓ).symm i) = ℓ i / 2 := by
  rw [(bouquetGraph m ℓ hℓ).halfShortestLoopLengths_def,
    shortestLoopLengths_bouquetGraph_of_monotone m ℓ hℓ hmono i]
/-- The multiset of shortest loop lengths of `bouquetGraph m ℓ hℓ` equals the multiset of `ℓ`. -/
theorem multiset_shortestLoopLengths_bouquetGraph :
    Multiset.ofList (List.ofFn (bouquetGraph m ℓ hℓ).shortestLoopLengths) =
      Multiset.ofList (List.ofFn ℓ) := by
  rw [show List.ofFn (bouquetGraph m ℓ hℓ).shortestLoopLengths = List.ofFn (ℓ ∘ Tuple.sort ℓ) from
    List.ext_getElem (by simp [finrank_cycleSpace_bouquetGraph]) fun n hn _ ↦ by
      simp only [List.getElem_ofFn]
      exact shortestLoopLengths_bouquetGraph m ℓ hℓ ⟨n, by simpa using hn⟩]
  exact Multiset.coe_eq_coe.mpr ((Tuple.sort ℓ).ofFn_comp_perm ℓ)
/-- Sum of shortest loop lengths on `bouquetGraph m ℓ hℓ` equals `∑ i, ℓ i`. -/
theorem sum_shortestLoopLengths_bouquetGraph :
    ∑ i, (bouquetGraph m ℓ hℓ).shortestLoopLengths i = ∑ i : Fin m, ℓ i := by
  rw [← Equiv.sum_comp (finCongr (finrank_cycleSpace_bouquetGraph m ℓ hℓ).symm)]
  simp only [finCongr_apply, shortestLoopLengths_bouquetGraph]
  exact Equiv.sum_comp (Tuple.sort ℓ) ℓ
end BouquetCycles

section CycleGraphCycles
variable (L : ℝ) (hL : 0 < L)
/-- The cycle space of `cycleGraph L hL` is `⊤`. -/
@[simp] theorem cycleSpace_cycleGraph : (cycleGraph L hL).cycleSpace = ⊤ :=
  cycleSpace_bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)
/-- The combinatorial Betti number of `cycleGraph L hL` is `1`. -/
@[simp] theorem bettiNumber_cycleGraph : (cycleGraph L hL).bettiNumber = 1 :=
  bettiNumber_bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)
/-- The cycle space of `cycleGraph L hL` has $\mathbb{F}_2$-dimension `1`. -/
@[simp] theorem finrank_cycleSpace_cycleGraph :
    Module.finrank (ZMod 2) (cycleGraph L hL).cycleSpace = 1 :=
  finrank_cycleSpace_bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)
/-- The unique shortest loop length of `cycleGraph L hL` equals `L`. -/
@[simp] theorem shortestLoopLengths_cycleGraph
    (i : Fin (Module.finrank (ZMod 2) (cycleGraph L hL).cycleSpace)) :
    (cycleGraph L hL).shortestLoopLengths i = L := by
  rw [show i = Fin.cast (finrank_cycleSpace_cycleGraph L hL).symm 0 from Fin.ext
    (by have := i.2.trans_eq (finrank_cycleSpace_cycleGraph L hL); change i.val = 0; omega)]
  exact shortestLoopLengths_bouquetGraph_of_monotone 1 (fun _ ↦ L) (fun _ ↦ hL)
    (fun _ _ _ ↦ le_rfl) 0
/-- The unique half-shortest-loop length of `cycleGraph L hL` equals `L / 2`. -/
@[simp] theorem halfShortestLoopLengths_cycleGraph
    (i : Fin (Module.finrank (ZMod 2) (cycleGraph L hL).cycleSpace)) :
    (cycleGraph L hL).halfShortestLoopLengths i = L / 2 := by
  rw [(cycleGraph L hL).halfShortestLoopLengths_def, shortestLoopLengths_cycleGraph]
end CycleGraphCycles
end CanonicalFamilyCycles

/-! ### 4. Pointed Wedge Sum Cycle-Space Isomorphism, Sorting, and Leaf Attachment -/

section PointedWedgeCycles
/-- The finitely supported boundary `G.edgeBoundary c` has total coefficient sum `0` in `ZMod 2`. -/
theorem edgeBoundary_finsupp_sum {V BEdge Ray : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Ray) (c : BEdge → ZMod 2) :
    (G.edgeBoundary c).sum (fun _ a ↦ a) = 0 := by
  let σ : (V →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 := Finsupp.lsum (ZMod 2) (fun _ ↦ LinearMap.id)
  have hσ : ∀ f : V →₀ ZMod 2, σ f = f.sum (fun _ a ↦ a) := fun _ ↦ rfl
  rw [← hσ, G.edgeBoundary_def, map_sum]
  exact Finset.sum_eq_zero fun e _ ↦ by
    rw [map_smul, map_add, hσ, hσ, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      CharTwo.add_self_eq_zero, smul_zero]

private lemma finsupp_eq_zero_of_ne {V : Type*} (v₀ : V) {f : V →₀ ZMod 2}
    (hsum : f.sum (fun _ a ↦ a) = 0) (hne : ∀ u : V, u ≠ v₀ → f u = 0) : f = 0 := by
  have hsingle : f = Finsupp.single v₀ (f v₀) := by
    ext u; by_cases hu : u = v₀
    · subst hu; simp
    · simp [hne u hu, Ne.symm hu]
  have hs : f.sum (fun _ a ↦ a) = f v₀ := by
    conv_lhs => rw [hsingle]
    exact Finsupp.sum_single_index rfl
  rw [hsingle, hs.symm.trans hsum, Finsupp.single_zero]

private lemma greedy_branch_extract {M W : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup W] [Module (ZMod 2) W] {m n : ℕ} (b : Module.Basis (Fin m) (ZMod 2) M)
    (bW : Fin n → W) (k : Fin n) (ι : M →ₗ[ZMod 2] W) (idx : Fin m → Fin n) (z : M)
    (hmap : ∀ i, idx i < k → ι (b i) ∈ Submodule.span (ZMod 2) (bW '' {j | j < k}))
    (hz : ι z ∉ Submodule.span (ZMod 2) (bW '' {j | j < k})) :
    ∃ i₀ : Fin m, k ≤ idx i₀ ∧ z ∉ Submodule.span (ZMod 2) (b '' {i | i < i₀}) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ k ≤ idx i
  have hSne : S.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; apply hz
    rw [← b.sum_repr z, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ (hmap i (by_contra fun hge ↦
      Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩)))
  refine ⟨S.min' hSne, (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun hmem ↦ hz ?_⟩
  refine Submodule.mem_comap.mp (Submodule.span_le.mpr ?_ hmem)
  rintro _ ⟨i, hi, rfl⟩; refine hmap i (by_contra fun hge ↦ not_le_of_gt (Set.mem_ofPred.mp hi)
    (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩)))

private lemma greedy_branch_step {V E R VW EW RW : Type*} [Fintype E] [Fintype EW]
    (G : MetricGraph V E R) {W : MetricGraph VW EW RW} {m : ℕ}
    (hdim : Module.finrank (ZMod 2) W.cycleSpace = m) (f : Fin m → ℝ)
    (bW : Module.Basis (Fin (Module.finrank (ZMod 2) W.cycleSpace)) (ZMod 2) W.cycleSpace)
    (hlen : ∀ k, W.basisLengths bW k = f (Tuple.sort f (Fin.cast hdim k)))
    (k : Fin (Module.finrank (ZMod 2) W.cycleSpace)) (z : W.cycleSpace)
    (ι : G.cycleSpace →ₗ[ZMod 2] W.cycleSpace)
    (emb : Fin (Module.finrank (ZMod 2) G.cycleSpace) → Fin m) (c : G.cycleSpace)
    (hbi : ∀ i, bW (Fin.cast hdim.symm ((Tuple.sort f).symm (emb i))) = ι (G.shortestLoopBasis i))
    (hfi : ∀ i, f (emb i) = G.shortestLoopLengths i) (hle : G.chainLength c.1 ≤ W.chainLength z.1)
    (hc : ι c ∉ Submodule.span (ZMod 2) (bW '' {j | j < k})) :
    W.chainLength (bW k).1 ≤ W.chainLength z.1 := by
  obtain ⟨i, hi_ge, hnot⟩ := greedy_branch_extract G.shortestLoopBasis (⇑bW) k ι
    (fun i ↦ Fin.cast hdim.symm ((Tuple.sort f).symm (emb i))) c
    (fun i hi ↦ Submodule.subset_span ⟨_, hi, hbi i⟩) hc
  have h1 : W.chainLength (bW k).1 ≤ G.shortestLoopLengths i := by
    rw [show W.chainLength (bW k).1 = f (Tuple.sort f (Fin.cast hdim k)) from hlen k, ← hfi i,
      ← Equiv.apply_symm_apply (Tuple.sort f) (emb i)]; exact Tuple.monotone_sort f hi_ge
  exact (h1.trans
    (G.shortestLoopLengths_le_of_notMem_span G.shortestLoopBasis_spec i hnot)).trans hle

private lemma multiset_halfShortestLoopLengths_eq_map {V E R : Type*} [Fintype E]
    (G : MetricGraph V E R) : Multiset.ofList (List.ofFn G.halfShortestLoopLengths) =
      (Multiset.ofList (List.ofFn G.shortestLoopLengths)).map (· / 2) := by
  rw [Multiset.map_coe]; congr 1
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [G.halfShortestLoopLengths_def]

section PointedWedgeIso
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂) (v₁ : V₁) (v₂ : V₂)

private lemma edgeBoundary_pointedWedge (c : BEdge₁ ⊕ BEdge₂ → ZMod 2) :
    (G₁.pointedWedge G₂ v₁ v₂).edgeBoundary c =
      Finsupp.mapDomain Sum.inl (G₁.edgeBoundary (c ∘ Sum.inl)) +
        Finsupp.mapDomain (wedgeVertexInr v₁ v₂) (G₂.edgeBoundary (c ∘ Sum.inr)) := by
  rw [(G₁.pointedWedge G₂ v₁ v₂).edgeBoundary_def, Fintype.sum_sum_type,
    G₁.edgeBoundary_def, G₂.edgeBoundary_def]
  change _ = (Finsupp.mapDomain.addMonoidHom Sum.inl) (∑ e, _) +
    (Finsupp.mapDomain.addMonoidHom (wedgeVertexInr v₁ v₂)) (∑ e, _)
  rw [map_sum, map_sum]; congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ by
    change _ = Finsupp.mapDomain _ _
    simp [Finsupp.mapDomain_smul, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

/-- Branch-restriction $\mathbb{F}_2$-linear equivalence
$Z_1(\mathcal{G}_1 \vee_{v_1 \sim v_2} \mathcal{G}_2; \mathbb{F}_2) \simeq
Z_1(\mathcal{G}_1; \mathbb{F}_2) \times Z_1(\mathcal{G}_2; \mathbb{F}_2)$. -/
noncomputable def pointedWedgeCycleEquiv :
    (G₁.pointedWedge G₂ v₁ v₂).cycleSpace ≃ₗ[ZMod 2] G₁.cycleSpace × G₂.cycleSpace where
  toFun c :=
    (⟨c.1 ∘ Sum.inl, by
        rw [G₁.mem_cycleSpace_iff]
        refine finsupp_eq_zero_of_ne v₁ (G₁.edgeBoundary_finsupp_sum _) fun u hu ↦ ?_
        have h0 := DFunLike.congr_fun
          (((G₁.pointedWedge G₂ v₁ v₂).mem_cycleSpace_iff c.1).mp c.2) (.inl u)
        rwa [edgeBoundary_pointedWedge, Finsupp.add_apply,
          Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨_, hw⟩ ↦
            hu (wedgeVertexInl_eq_wedgeVertexInr_iff.mp hw.symm).1), add_zero] at h0⟩,
     ⟨c.1 ∘ Sum.inr, by
        rw [G₂.mem_cycleSpace_iff]
        refine finsupp_eq_zero_of_ne v₂ (G₂.edgeBoundary_finsupp_sum _) fun w hw ↦ ?_
        have h0 := DFunLike.congr_fun
          (((G₁.pointedWedge G₂ v₁ v₂).mem_cycleSpace_iff c.1).mp c.2) (.inr ⟨w, hw⟩)
        rwa [edgeBoundary_pointedWedge, Finsupp.add_apply,
          Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h), zero_add,
          ← wedgeVertexInr_of_ne v₁ hw,
          Finsupp.mapDomain_apply_of_injective (wedgeVertexInr_injective v₁ v₂)] at h0⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨Sum.elim p.1.1 p.2.1, by
    rw [(G₁.pointedWedge G₂ v₁ v₂).mem_cycleSpace_iff, edgeBoundary_pointedWedge]
    change Finsupp.mapDomain _ (G₁.edgeBoundary p.1.1) +
      Finsupp.mapDomain _ (G₂.edgeBoundary p.2.1) = 0
    rw [(G₁.mem_cycleSpace_iff p.1.1).mp p.1.2, (G₂.mem_cycleSpace_iff p.2.1).mp p.2.2,
      Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero]⟩
  left_inv c := by ext e; cases e <;> rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

lemma pointedWedgeCycleEquiv_def (c : (G₁.pointedWedge G₂ v₁ v₂).cycleSpace) :
    ((G₁.pointedWedgeCycleEquiv G₂ v₁ v₂ c).1.1,
     (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂ c).2.1) = (c.1 ∘ Sum.inl, c.1 ∘ Sum.inr) := rfl
@[simp, grind =] lemma pointedWedgeCycleEquiv_fst_apply (c : (G₁.pointedWedge G₂ v₁ v₂).cycleSpace)
    (e : BEdge₁) : (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂ c).1.1 e = c.1 (.inl e) := rfl
@[simp, grind =] lemma pointedWedgeCycleEquiv_snd_apply (c : (G₁.pointedWedge G₂ v₁ v₂).cycleSpace)
    (e : BEdge₂) : (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂ c).2.1 e = c.1 (.inr e) := rfl
@[simp, grind =] lemma pointedWedgeCycleEquiv_symm_inl (c₁ : G₁.cycleSpace) (c₂ : G₂.cycleSpace)
    (e : BEdge₁) : ((G₁.pointedWedgeCycleEquiv G₂ v₁ v₂).symm (c₁, c₂)).1 (.inl e) = c₁.1 e := rfl
@[simp, grind =] lemma pointedWedgeCycleEquiv_symm_inr (c₁ : G₁.cycleSpace) (c₂ : G₂.cycleSpace)
    (e : BEdge₂) : ((G₁.pointedWedgeCycleEquiv G₂ v₁ v₂).symm (c₁, c₂)).1 (.inr e) = c₂.1 e := rfl

/-- Length additivity of binary `1`-chains on `pointedWedge`. -/
theorem chainLength_pointedWedge_elim (c₁ : BEdge₁ → ZMod 2) (c₂ : BEdge₂ → ZMod 2) :
    (G₁.pointedWedge G₂ v₁ v₂).chainLength (Sum.elim c₁ c₂) =
      G₁.chainLength c₁ + G₂.chainLength c₂ := by
  classical
  rw [(G₁.pointedWedge G₂ v₁ v₂).chainLength_def, chainSupport_def, Finset.sum_filter,
    Fintype.sum_sum_type, G₁.chainLength_def, chainSupport_def, Finset.sum_filter,
    G₂.chainLength_def, chainSupport_def, Finset.sum_filter]; rfl
/-- `pointedWedgeCycleEquiv` splits `chainLength` additively. -/
@[simp, grind =] theorem chainLength_pointedWedgeCycleEquiv
    (c : (G₁.pointedWedge G₂ v₁ v₂).cycleSpace) : (G₁.pointedWedge G₂ v₁ v₂).chainLength c.1 =
      G₁.chainLength (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂ c).1.1 +
        G₂.chainLength (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂ c).2.1 := by
  conv_lhs => rw [show c.1 = Sum.elim (c.1 ∘ Sum.inl) (c.1 ∘ Sum.inr) from
    funext fun e ↦ by cases e <;> rfl]
  exact chainLength_pointedWedge_elim G₁ G₂ v₁ v₂ _ _
/-- `pointedWedgeCycleEquiv.symm` splits `chainLength` additively. -/
@[grind =] theorem chainLength_pointedWedgeCycleEquiv_symm (c₁ : G₁.cycleSpace)
    (c₂ : G₂.cycleSpace) : (G₁.pointedWedge G₂ v₁ v₂).chainLength
      ((G₁.pointedWedgeCycleEquiv G₂ v₁ v₂).symm (c₁, c₂)).1 =
    G₁.chainLength c₁.1 + G₂.chainLength c₂.1 :=
  chainLength_pointedWedge_elim G₁ G₂ v₁ v₂ c₁.1 c₂.1

/-- Cycle-space dimension is additive under `pointedWedge`. -/
theorem finrank_cycleSpace_pointedWedge :
    Module.finrank (ZMod 2) (G₁.pointedWedge G₂ v₁ v₂).cycleSpace =
      Module.finrank (ZMod 2) G₁.cycleSpace + Module.finrank (ZMod 2) G₂.cycleSpace := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [(G₁.pointedWedgeCycleEquiv G₂ v₁ v₂).finrank_eq, Module.finrank_prod]
/-- On finite-vertex walk-preconnected graphs, `bettiNumber` is additive under `pointedWedge`. -/
theorem bettiNumber_pointedWedge [Fintype V₁] [Fintype V₂]
    [Fintype (WedgeVertex V₁ V₂ v₂)] (h₁ : G₁.IsPreconnected) (h₂ : G₂.IsPreconnected) :
    (G₁.pointedWedge G₂ v₁ v₂).bettiNumber = G₁.bettiNumber + G₂.bettiNumber := by
  rw [← (G₁.pointedWedge G₂ v₁ v₂).finrank_cycleSpace_eq_bettiNumber
      (isConnected_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂),
    ← G₁.finrank_cycleSpace_eq_bettiNumber ⟨⟨v₁⟩, h₁⟩,
    ← G₂.finrank_cycleSpace_eq_bettiNumber ⟨⟨v₂⟩, h₂⟩, finrank_cycleSpace_pointedWedge]

/-- Combined sorted shortest loop basis of `G₁.pointedWedge G₂ v₁ v₂`. -/
noncomputable def pointedWedgeShortestLoopBasis :
    Module.Basis (Fin (Module.finrank (ZMod 2) (G₁.pointedWedge G₂ v₁ v₂).cycleSpace)) (ZMod 2)
      (G₁.pointedWedge G₂ v₁ v₂).cycleSpace :=
  let f := Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths
  (((G₁.shortestLoopBasis.prod G₂.shortestLoopBasis).map
      (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂).symm).reindex finSumFinEquiv).reindex
    ((Tuple.sort f).symm.trans (finCongr (finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂).symm))

private lemma pointedWedgeShortestLoopBasis_apply_sort
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace + Module.finrank (ZMod 2) G₂.cycleSpace)) :
    (G₁.pointedWedge G₂ v₁ v₂).chainLength
        (G₁.pointedWedgeShortestLoopBasis G₂ v₁ v₂
          (Fin.cast (finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂).symm i)).1 =
      Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths
        (Tuple.sort (Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths) i) := by
  set f := Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths; set j := Tuple.sort f i
  rw [show G₁.pointedWedgeShortestLoopBasis G₂ v₁ v₂
        (Fin.cast (finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂).symm i) =
      (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂).symm
        ((G₁.shortestLoopBasis.prod G₂.shortestLoopBasis) (finSumFinEquiv.symm j)) by
    simp [pointedWedgeShortestLoopBasis, f, j, Module.Basis.reindex_apply]]
  rcases h : finSumFinEquiv.symm j with i₁ | i₂
  · have hj : j = finSumFinEquiv (.inl i₁) := by rw [← h, Equiv.apply_symm_apply]
    simp [Module.Basis.prod_apply, hj, f, G₁.shortestLoopLengths_def, G₁.basisLengths_def]
  · have hj : j = finSumFinEquiv (.inr i₂) := by rw [← h, Equiv.apply_symm_apply]
    simp [Module.Basis.prod_apply, hj, f, G₂.shortestLoopLengths_def, G₂.basisLengths_def]

/-- Sorted concatenation of the branch shortest loop bases is a shortest loop system. -/
theorem isShortestLoopSystem_pointedWedgeShortestLoopBasis :
    (G₁.pointedWedge G₂ v₁ v₂).IsShortestLoopSystem
      (G₁.pointedWedgeShortestLoopBasis G₂ v₁ v₂) := by
  set W := G₁.pointedWedge G₂ v₁ v₂; set bW := G₁.pointedWedgeShortestLoopBasis G₂ v₁ v₂
  set hdim := finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂
  set f := Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths
  have hlen : ∀ k, W.basisLengths bW k = f (Tuple.sort f (Fin.cast hdim k)) := fun k ↦ by
    rw [W.basisLengths_def]
    simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using
      pointedWedgeShortestLoopBasis_apply_sort G₁ G₂ v₁ v₂ (Fin.cast hdim k)
  rw [W.isShortestLoopSystem_iff_greedy]
  refine ⟨fun k₁ k₂ hk ↦ by rw [hlen, hlen]; exact Tuple.monotone_sort f hk, fun k z hz ↦ ?_⟩
  let eW := G₁.pointedWedgeCycleEquiv G₂ v₁ v₂; let z₁ := (eW z).1; let z₂ := (eW z).2
  have hnot_or : eW.symm (z₁, 0) ∉ Submodule.span (ZMod 2) (bW '' {j | j < k}) ∨
      eW.symm (0, z₂) ∉ Submodule.span (ZMod 2) (bW '' {j | j < k}) := by
    by_contra hboth; push Not at hboth
    exact hz ((show z = eW.symm (z₁, 0) + eW.symm (0, z₂) by rw [← map_add]; simp [z₁, z₂]) ▸
      Submodule.add_mem _ hboth.1 hboth.2)
  rcases hnot_or with hl | hr
  · exact greedy_branch_step G₁ hdim f bW hlen k z
      (eW.symm.toLinearMap.comp (LinearMap.inl (ZMod 2) _ _)) (fun i ↦ finSumFinEquiv (.inl i)) z₁
      (fun i ↦ by
        change bW _ = eW.symm (G₁.shortestLoopBasis i, 0)
        simp [bW, pointedWedgeShortestLoopBasis, eW, f])
      (fun i ↦ by simp [f])
      (by rw [chainLength_pointedWedgeCycleEquiv]
          exact le_add_of_nonneg_right (G₂.chainLength_nonneg _)) hl
  · exact greedy_branch_step G₂ hdim f bW hlen k z
      (eW.symm.toLinearMap.comp (LinearMap.inr (ZMod 2) _ _)) (fun i ↦ finSumFinEquiv (.inr i)) z₂
      (fun i ↦ by
        change bW _ = eW.symm (0, G₂.shortestLoopBasis i)
        simp [bW, pointedWedgeShortestLoopBasis, eW, f])
      (fun i ↦ by simp [f])
      (by rw [chainLength_pointedWedgeCycleEquiv]
          exact le_add_of_nonneg_left (G₁.chainLength_nonneg _)) hr

/-- Exact sorted-concatenation formula for `shortestLoopLengths` on `pointedWedge`. -/
theorem shortestLoopLengths_pointedWedge_eq_sort
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace + Module.finrank (ZMod 2) G₂.cycleSpace)) :
    (G₁.pointedWedge G₂ v₁ v₂).shortestLoopLengths
        (Fin.cast (finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂).symm i) =
      Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths
        (Tuple.sort (Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths) i) := by
  rw [shortestLoopLengths_eq_of_isShortestLoopSystem
      (isShortestLoopSystem_pointedWedgeShortestLoopBasis G₁ G₂ v₁ v₂),
    (G₁.pointedWedge G₂ v₁ v₂).basisLengths_def, pointedWedgeShortestLoopBasis_apply_sort]
/-- Exact sorted-concatenation formula for `halfShortestLoopLengths` on `pointedWedge`. -/
theorem halfShortestLoopLengths_pointedWedge_eq_sort
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace + Module.finrank (ZMod 2) G₂.cycleSpace)) :
    (G₁.pointedWedge G₂ v₁ v₂).halfShortestLoopLengths
        (Fin.cast (finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂).symm i) =
      Fin.append G₁.halfShortestLoopLengths G₂.halfShortestLoopLengths
        (Tuple.sort (Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths) i) := by
  rw [(G₁.pointedWedge G₂ v₁ v₂).halfShortestLoopLengths_def,
    shortestLoopLengths_pointedWedge_eq_sort]
  refine Fin.addCases (motive := fun j ↦
    Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths j / 2 =
      Fin.append G₁.halfShortestLoopLengths G₂.halfShortestLoopLengths j)
    (fun i₁ ↦ by rw [Fin.append_left, Fin.append_left, G₁.halfShortestLoopLengths_def])
    (fun i₂ ↦ by rw [Fin.append_right, Fin.append_right, G₂.halfShortestLoopLengths_def]) _
/-- Multiset additivity of `shortestLoopLengths` under `pointedWedge`. -/
theorem multiset_shortestLoopLengths_pointedWedge :
    Multiset.ofList (List.ofFn (G₁.pointedWedge G₂ v₁ v₂).shortestLoopLengths) =
      Multiset.ofList (List.ofFn G₁.shortestLoopLengths) +
        Multiset.ofList (List.ofFn G₂.shortestLoopLengths) := by
  let hdim := finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂
  let f := Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths
  rw [show List.ofFn (G₁.pointedWedge G₂ v₁ v₂).shortestLoopLengths = List.ofFn (f ∘ Tuple.sort f)
    from List.ext_getElem (by simp [hdim]) fun n hn _ ↦ by
      simp only [List.getElem_ofFn, Function.comp_apply]
      exact shortestLoopLengths_pointedWedge_eq_sort G₁ G₂ v₁ v₂ ⟨n, by simpa [hdim] using hn⟩]
  exact (Multiset.coe_eq_coe.mpr ((Tuple.sort f).ofFn_comp_perm f)).trans
    (by rw [List.ofFn_fin_append, Multiset.coe_add])
/-- Multiset additivity of `halfShortestLoopLengths` under `pointedWedge`. -/
theorem multiset_halfShortestLoopLengths_pointedWedge :
    Multiset.ofList (List.ofFn (G₁.pointedWedge G₂ v₁ v₂).halfShortestLoopLengths) =
      Multiset.ofList (List.ofFn G₁.halfShortestLoopLengths) +
        Multiset.ofList (List.ofFn G₂.halfShortestLoopLengths) := by
  rw [multiset_halfShortestLoopLengths_eq_map, multiset_halfShortestLoopLengths_eq_map,
    multiset_halfShortestLoopLengths_eq_map, multiset_shortestLoopLengths_pointedWedge,
    Multiset.map_add]
/-- Sum additivity of `shortestLoopLengths` under `pointedWedge`. -/
theorem sum_shortestLoopLengths_pointedWedge :
    ∑ i, (G₁.pointedWedge G₂ v₁ v₂).shortestLoopLengths i =
      (∑ i, G₁.shortestLoopLengths i) + (∑ j, G₂.shortestLoopLengths j) := by
  let f := Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths
  rw [← Equiv.sum_comp (finCongr (finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂).symm)]
  simp only [finCongr_apply, shortestLoopLengths_pointedWedge_eq_sort]
  rw [Equiv.sum_comp (Tuple.sort f) f, Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by simp [f]
end PointedWedgeIso

section RaylessWedgeCycles
variable {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty) (v₁ : V₁) (v₂ : V₂)

/-- Branch-restriction $\mathbb{F}_2$-linear equivalence on `pointedWedgeRayless`. -/
noncomputable def pointedWedgeRaylessCycleEquiv :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).cycleSpace ≃ₗ[ZMod 2] G₁.cycleSpace × G₂.cycleSpace :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).cycleSpaceEquiv.trans
    (G₁.pointedWedgeCycleEquiv G₂ v₁ v₂)
lemma pointedWedgeRaylessCycleEquiv_def (c : (G₁.pointedWedgeRayless G₂ v₁ v₂).cycleSpace) :
    G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂ c =
      G₁.pointedWedgeCycleEquiv G₂ v₁ v₂
        ((G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).cycleSpaceEquiv c) := rfl
@[simp, grind =] lemma pointedWedgeRaylessCycleEquiv_fst_apply
    (c : (G₁.pointedWedgeRayless G₂ v₁ v₂).cycleSpace) (e : BEdge₁) :
    (G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂ c).1.1 e = c.1 (.inl e) := rfl
@[simp, grind =] lemma pointedWedgeRaylessCycleEquiv_snd_apply
    (c : (G₁.pointedWedgeRayless G₂ v₁ v₂).cycleSpace) (e : BEdge₂) :
    (G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂ c).2.1 e = c.1 (.inr e) := rfl
@[simp, grind =] lemma pointedWedgeRaylessCycleEquiv_symm_inl (c₁ : G₁.cycleSpace)
    (c₂ : G₂.cycleSpace) (e : BEdge₁) :
    ((G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂).symm (c₁, c₂)).1 (.inl e) = c₁.1 e := rfl
@[simp, grind =] lemma pointedWedgeRaylessCycleEquiv_symm_inr (c₁ : G₁.cycleSpace)
    (c₂ : G₂.cycleSpace) (e : BEdge₂) :
    ((G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂).symm (c₁, c₂)).1 (.inr e) = c₂.1 e := rfl
/-- `pointedWedgeRaylessCycleEquiv` splits `chainLength` additively. -/
@[simp, grind =] theorem chainLength_pointedWedgeRaylessCycleEquiv
    (c : (G₁.pointedWedgeRayless G₂ v₁ v₂).cycleSpace) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).chainLength c.1 =
      G₁.chainLength (G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂ c).1.1 +
        G₂.chainLength (G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂ c).2.1 := by
  rw [← (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).chainLength_cycleSpaceEquiv c,
    chainLength_pointedWedgeCycleEquiv]; rfl
/-- `pointedWedgeRaylessCycleEquiv.symm` splits `chainLength` additively. -/
@[grind =] theorem chainLength_pointedWedgeRaylessCycleEquiv_symm (c₁ : G₁.cycleSpace)
    (c₂ : G₂.cycleSpace) : (G₁.pointedWedgeRayless G₂ v₁ v₂).chainLength
      ((G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂).symm (c₁, c₂)).1 =
    G₁.chainLength c₁.1 + G₂.chainLength c₂.1 := by simp
/-- Cycle-space dimension is additive under `pointedWedgeRayless`. -/
theorem finrank_cycleSpace_pointedWedgeRayless :
    Module.finrank (ZMod 2) (G₁.pointedWedgeRayless G₂ v₁ v₂).cycleSpace =
      Module.finrank (ZMod 2) G₁.cycleSpace + Module.finrank (ZMod 2) G₂.cycleSpace :=
  ((G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).finrank_cycleSpace_eq).trans
    (finrank_cycleSpace_pointedWedge G₁ G₂ v₁ v₂)
/-- `bettiNumber` is additive under `pointedWedgeRayless` on finite-vertex preconnected graphs. -/
theorem bettiNumber_pointedWedgeRayless [Fintype V₁] [Fintype V₂]
    [Fintype (WedgeVertex V₁ V₂ v₂)] (h₁ : G₁.IsPreconnected) (h₂ : G₂.IsPreconnected) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).bettiNumber = G₁.bettiNumber + G₂.bettiNumber := by
  rw [← (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).bettiNumber_eq,
    bettiNumber_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂]
/-- Sorted-concatenation formula for `shortestLoopLengths` on `pointedWedgeRayless`. -/
theorem shortestLoopLengths_pointedWedgeRayless_eq_sort
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace + Module.finrank (ZMod 2) G₂.cycleSpace)) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).shortestLoopLengths
        (Fin.cast (finrank_cycleSpace_pointedWedgeRayless G₁ G₂ v₁ v₂).symm i) =
      Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths
        (Tuple.sort (Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths) i) := by
  rw [← (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).shortestLoopLengths_eq _, Fin.cast_cast]
  exact shortestLoopLengths_pointedWedge_eq_sort G₁ G₂ v₁ v₂ i
/-- Sorted-concatenation formula for `halfShortestLoopLengths` on `pointedWedgeRayless`. -/
theorem halfShortestLoopLengths_pointedWedgeRayless_eq_sort
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace + Module.finrank (ZMod 2) G₂.cycleSpace)) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).halfShortestLoopLengths
        (Fin.cast (finrank_cycleSpace_pointedWedgeRayless G₁ G₂ v₁ v₂).symm i) =
      Fin.append G₁.halfShortestLoopLengths G₂.halfShortestLoopLengths
        (Tuple.sort (Fin.append G₁.shortestLoopLengths G₂.shortestLoopLengths) i) := by
  rw [← (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).halfShortestLoopLengths_eq _, Fin.cast_cast]
  exact halfShortestLoopLengths_pointedWedge_eq_sort G₁ G₂ v₁ v₂ i
/-- Multiset additivity of `shortestLoopLengths` under `pointedWedgeRayless`. -/
theorem multiset_shortestLoopLengths_pointedWedgeRayless :
    Multiset.ofList (List.ofFn (G₁.pointedWedgeRayless G₂ v₁ v₂).shortestLoopLengths) =
      Multiset.ofList (List.ofFn G₁.shortestLoopLengths) +
        Multiset.ofList (List.ofFn G₂.shortestLoopLengths) := by
  let φ := G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂
  rw [show List.ofFn (G₁.pointedWedgeRayless G₂ v₁ v₂).shortestLoopLengths =
      List.ofFn (G₁.pointedWedge G₂ v₁ v₂).shortestLoopLengths from
    List.ext_getElem (by simp [φ.finrank_cycleSpace_eq]) fun n hn₁ _ ↦ by
      simp only [List.getElem_ofFn]; exact (φ.shortestLoopLengths_eq ⟨n, by simpa using hn₁⟩).symm]
  exact multiset_shortestLoopLengths_pointedWedge G₁ G₂ v₁ v₂
/-- Sum additivity of `shortestLoopLengths` under `pointedWedgeRayless`. -/
theorem sum_shortestLoopLengths_pointedWedgeRayless :
    ∑ i, (G₁.pointedWedgeRayless G₂ v₁ v₂).shortestLoopLengths i =
      (∑ i, G₁.shortestLoopLengths i) + (∑ j, G₂.shortestLoopLengths j) := by
  let φ := G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂
  rw [← sum_shortestLoopLengths_pointedWedge G₁ G₂ v₁ v₂,
    ← Equiv.sum_comp (finCongr φ.finrank_cycleSpace_eq)]
  exact Finset.sum_congr rfl fun i _ ↦ (φ.shortestLoopLengths_eq i).symm
end RaylessWedgeCycles

section AttachLeafCycles
variable {V BEdge : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Empty) (v₀ : V) (L : ℝ)
  (hL : 0 < L)
/-- Length-preserving $\mathbb{F}_2$-linear equivalence on `attachLeafSegment`. -/
noncomputable def attachLeafSegmentCycleEquiv :
    (G.attachLeafSegment v₀ L hL).cycleSpace ≃ₗ[ZMod 2] G.cycleSpace :=
  (G.pointedWedgeRaylessCycleEquiv (segmentGraph L hL) v₀ false).trans
    { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun c ↦ (c, 0), right_inv := fun _ ↦ rfl,
      left_inv := fun ⟨_, c₂⟩ ↦ Prod.ext rfl (Subtype.ext
        (show c₂.1 = 0 by simpa [cycleSpace_segmentGraph L hL] using c₂.2).symm) }
lemma attachLeafSegmentCycleEquiv_def (c : (G.attachLeafSegment v₀ L hL).cycleSpace) :
    G.attachLeafSegmentCycleEquiv v₀ L hL c =
      (G.pointedWedgeRaylessCycleEquiv (segmentGraph L hL) v₀ false c).1 := rfl
@[simp, grind =] lemma attachLeafSegmentCycleEquiv_apply
    (c : (G.attachLeafSegment v₀ L hL).cycleSpace) (e : BEdge) :
    (G.attachLeafSegmentCycleEquiv v₀ L hL c).1 e = c.1 (.inl e) := rfl
@[simp, grind =] lemma attachLeafSegmentCycleEquiv_symm_inl (c : G.cycleSpace) (e : BEdge) :
    ((G.attachLeafSegmentCycleEquiv v₀ L hL).symm c).1 (.inl e) = c.1 e := rfl
@[simp, grind =] lemma attachLeafSegmentCycleEquiv_symm_inr (c : G.cycleSpace) (e : PUnit.{1}) :
    ((G.attachLeafSegmentCycleEquiv v₀ L hL).symm c).1 (.inr e) = 0 := rfl

/-- Attaching a leaf segment preserves cycle length across `attachLeafSegmentCycleEquiv`. -/
@[simp, grind =] theorem chainLength_attachLeafSegmentCycleEquiv
    (c : (G.attachLeafSegment v₀ L hL).cycleSpace) :
    G.chainLength (G.attachLeafSegmentCycleEquiv v₀ L hL c).1 =
      (G.attachLeafSegment v₀ L hL).chainLength c.1 := by
  have h := chainLength_pointedWedgeRaylessCycleEquiv G (segmentGraph L hL) v₀ false c
  have h0 : (G.pointedWedgeRaylessCycleEquiv (segmentGraph L hL) v₀ false c).2.1 = 0 := by
    simpa [cycleSpace_segmentGraph L hL] using
      (G.pointedWedgeRaylessCycleEquiv (segmentGraph L hL) v₀ false c).2.2
  rw [h0, chainLength_zero, add_zero] at h; exact h.symm
/-- Attaching a leaf segment preserves `Module.finrank (ZMod 2) G.cycleSpace`. -/
theorem finrank_cycleSpace_attachLeafSegment :
    Module.finrank (ZMod 2) (G.attachLeafSegment v₀ L hL).cycleSpace =
      Module.finrank (ZMod 2) G.cycleSpace := (G.attachLeafSegmentCycleEquiv v₀ L hL).finrank_eq
/-- On a finite-vertex preconnected rayless graph, `attachLeafSegment` preserves `bettiNumber`. -/
theorem bettiNumber_attachLeafSegment [Fintype V] [Fintype (WedgeVertex V Bool false)]
    (hG : G.IsPreconnected) : (G.attachLeafSegment v₀ L hL).bettiNumber = G.bettiNumber := by
  rw [attachLeafSegment_def, bettiNumber_pointedWedgeRayless G (segmentGraph L hL) v₀ false hG
    (isPreconnected_segmentGraph L hL), bettiNumber_segmentGraph, add_zero]
/-- Attaching a leaf segment preserves `shortestLoopLengths`. -/
theorem shortestLoopLengths_attachLeafSegment
    (i : Fin (Module.finrank (ZMod 2) (G.attachLeafSegment v₀ L hL).cycleSpace)) :
    G.shortestLoopLengths (Fin.cast (G.finrank_cycleSpace_attachLeafSegment v₀ L hL) i) =
      (G.attachLeafSegment v₀ L hL).shortestLoopLengths i :=
  shortestLoopLengths_eq_of_chainLength_eq (G.attachLeafSegmentCycleEquiv v₀ L hL)
    (chainLength_attachLeafSegmentCycleEquiv G v₀ L hL) i
/-- Attaching a leaf segment preserves `halfShortestLoopLengths`. -/
theorem halfShortestLoopLengths_attachLeafSegment
    (i : Fin (Module.finrank (ZMod 2) (G.attachLeafSegment v₀ L hL).cycleSpace)) :
    G.halfShortestLoopLengths (Fin.cast (G.finrank_cycleSpace_attachLeafSegment v₀ L hL) i) =
      (G.attachLeafSegment v₀ L hL).halfShortestLoopLengths i :=
  halfShortestLoopLengths_eq_of_chainLength_eq (G.attachLeafSegmentCycleEquiv v₀ L hL)
    (chainLength_attachLeafSegmentCycleEquiv G v₀ L hL) i
end AttachLeafCycles
end PointedWedgeCycles

/-! ### 5. Trees of Loops (`IsTreeOfLoops`) and Pairwise Disjoint Cycle Bases -/

section TreeOfLoopsSection
section CombIsoFunctoriality
/-- Bijection between `WedgeVertex` carriers induced by vertex equivalences `e₁, e₂`. -/
def wedgeVertexEquiv {V₁ V₂ V₁' V₂' : Type*} (e₁ : V₁ ≃ V₁') (e₂ : V₂ ≃ V₂') (v₂ : V₂) :
    WedgeVertex V₁ V₂ v₂ ≃ WedgeVertex V₁' V₂' (e₂ v₂) where
  toFun | .inl u => .inl (e₁ u) | .inr w => .inr ⟨e₂ w.1, fun h ↦ w.2 (e₂.injective h)⟩
  invFun | .inl u' => .inl (e₁.symm u')
         | .inr w' => .inr ⟨e₂.symm w'.1, fun h ↦ w'.2 (e₂.symm_apply_eq.mp h)⟩
  left_inv z := by rcases z with _ | ⟨_, _⟩ <;> simp
  right_inv z := by rcases z with _ | ⟨_, _⟩ <;> simp
lemma wedgeVertexEquiv_def {V₁ V₂ V₁' V₂' : Type*} (e₁ : V₁ ≃ V₁') (e₂ : V₂ ≃ V₂') (v₂ : V₂)
    (z : WedgeVertex V₁ V₂ v₂) : wedgeVertexEquiv e₁ e₂ v₂ z = match z with
      | .inl u => .inl (e₁ u) | .inr w => .inr ⟨e₂ w.1, fun h ↦ w.2 (e₂.injective h)⟩ := by
  cases z <;> rfl
@[simp, grind =] lemma wedgeVertexEquiv_inl {V₁ V₂ V₁' V₂' : Type*} (e₁ : V₁ ≃ V₁') (e₂ : V₂ ≃ V₂')
    (v₂ : V₂) (u : V₁) : wedgeVertexEquiv e₁ e₂ v₂ (.inl u) = .inl (e₁ u) := rfl
@[simp, grind =] lemma wedgeVertexEquiv_inr_apply {V₁ V₂ V₁' V₂' : Type*} (e₁ : V₁ ≃ V₁')
    (e₂ : V₂ ≃ V₂') (v₁ : V₁) (v₂ : V₂) (w : V₂) :
    wedgeVertexEquiv e₁ e₂ v₂ (wedgeVertexInr v₁ v₂ w) = wedgeVertexInr (e₁ v₁) (e₂ v₂) (e₂ w) := by
  by_cases hw : w = v₂ <;> simp [wedgeVertexEquiv, hw]

/-- Functoriality of `pointedWedge` under `CombIso`. -/
noncomputable def CombIso.pointedWedge
    {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ V₁' BEdge₁' Ray₁' V₂' BEdge₂' Ray₂' : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₁' : MetricGraph V₁' BEdge₁' Ray₁'}
    {G₂ : MetricGraph V₂ BEdge₂ Ray₂} {G₂' : MetricGraph V₂' BEdge₂' Ray₂'}
    (φ₁ : G₁.CombIso G₁') (φ₂ : G₂.CombIso G₂') (v₁ : V₁) (v₂ : V₂) :
    (G₁.pointedWedge G₂ v₁ v₂).CombIso
      (G₁'.pointedWedge G₂' (φ₁.vEquiv v₁) (φ₂.vEquiv v₂)) where
  vEquiv := wedgeVertexEquiv φ₁.vEquiv φ₂.vEquiv v₂
  bEdgeEquiv := Equiv.sumCongr φ₁.bEdgeEquiv φ₂.bEdgeEquiv
  rayEquiv := Equiv.sumCongr φ₁.rayEquiv φ₂.rayEquiv
  edgeLen_eq | .inl e₁ => φ₁.edgeLen_eq e₁ | .inr e₂ => φ₂.edgeLen_eq e₂
  endpoints_eq
    | .inl e₁ => congrArg (Sym2.map Sum.inl) (φ₁.endpoints_eq e₁)
    | .inr e₂ => by
      change Sym2.map (wedgeVertexInr _ _) s(_, _) =
        Sym2.map (wedgeVertexEquiv φ₁.vEquiv φ₂.vEquiv v₂ ∘ wedgeVertexInr v₁ v₂) s(_, _)
      rw [show wedgeVertexEquiv φ₁.vEquiv φ₂.vEquiv v₂ ∘ wedgeVertexInr v₁ v₂ =
        wedgeVertexInr (φ₁.vEquiv v₁) (φ₂.vEquiv v₂) ∘ φ₂.vEquiv from
          funext (wedgeVertexEquiv_inr_apply φ₁.vEquiv φ₂.vEquiv v₁ v₂)]
      exact congrArg (Sym2.map (wedgeVertexInr _ _)) (φ₂.endpoints_eq e₂)
  rayOrigin_eq | .inl r₁ => by simp [φ₁.rayOrigin_eq] | .inr r₂ => by simp [φ₂.rayOrigin_eq]

/-- Functoriality of `pointedWedgeRayless` under `CombIso`. -/
noncomputable def CombIso.pointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ V₁' BEdge₁' V₂' BEdge₂' : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₁' : MetricGraph V₁' BEdge₁' Empty}
    {G₂ : MetricGraph V₂ BEdge₂ Empty} {G₂' : MetricGraph V₂' BEdge₂' Empty}
    (φ₁ : G₁.CombIso G₁') (φ₂ : G₂.CombIso G₂') (v₁ : V₁) (v₂ : V₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).CombIso
      (G₁'.pointedWedgeRayless G₂' (φ₁.vEquiv v₁) (φ₂.vEquiv v₂)) :=
  ((G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).trans (φ₁.pointedWedge φ₂ v₁ v₂)).trans
    (G₁'.pointedWedgeRaylessCombIso G₂' (φ₁.vEquiv v₁) (φ₂.vEquiv v₂)).symm

/-- Bijection between `SubdivideEdgeIdx` carriers induced by `eEq : BEdge₁ ≃ BEdge₂`. -/
def subdivideEdgeIdxEquiv {BEdge₁ BEdge₂ : Type*} (eEq : BEdge₁ ≃ BEdge₂) (e₀ : BEdge₁)
    (swap : Bool) : SubdivideEdgeIdx e₀ ≃ SubdivideEdgeIdx (eEq e₀) where
  toFun | .inl e => .inl ⟨eEq e.1, fun h ↦ e.2 (eEq.injective h)⟩
        | .inr b => .inr (if swap then !b else b)
  invFun | .inl e => .inl ⟨eEq.symm e.1, fun h ↦ e.2 (eEq.symm_apply_eq.mp h)⟩
         | .inr b => .inr (if swap then !b else b)
  left_inv x := by rcases x with ⟨_, _⟩ | b <;> cases swap <;> simp
  right_inv x := by rcases x with ⟨_, _⟩ | b <;> cases swap <;> simp
lemma subdivideEdgeIdxEquiv_def {BEdge₁ BEdge₂ : Type*} (eEq : BEdge₁ ≃ BEdge₂) (e₀ : BEdge₁)
    (swap : Bool) (x : SubdivideEdgeIdx e₀) : subdivideEdgeIdxEquiv eEq e₀ swap x = match x with
      | .inl e => .inl ⟨eEq e.1, fun h ↦ e.2 (eEq.injective h)⟩
      | .inr b => .inr (if swap then !b else b) := by cases x <;> rfl
@[simp, grind =] lemma subdivideEdgeIdxEquiv_inl {BEdge₁ BEdge₂ : Type*} (eEq : BEdge₁ ≃ BEdge₂)
    (e₀ : BEdge₁) (swap : Bool) (e : {e : BEdge₁ // e ≠ e₀}) :
    subdivideEdgeIdxEquiv eEq e₀ swap (.inl e) =
      .inl ⟨eEq e.1, fun h ↦ e.2 (eEq.injective h)⟩ := rfl
@[simp, grind =] lemma subdivideEdgeIdxEquiv_inr {BEdge₁ BEdge₂ : Type*} (eEq : BEdge₁ ≃ BEdge₂)
    (e₀ : BEdge₁) (swap b : Bool) :
    subdivideEdgeIdxEquiv eEq e₀ swap (.inr b) = .inr (if swap then !b else b) := rfl

/-- Orientation-adjusted functoriality of `subdivideEdge` under `CombIso`. -/
theorem CombIso.exists_subdivideEdge_combIso {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) (e₀ : BEdge₁) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G₁.edgeLen e₀)) :
    ∃ (t₀' : ℝ) (ht₀' : t₀' ∈ Set.Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₀))),
      Nonempty ((G₁.subdivideEdge e₀ t₀ ht₀).CombIso
        (G₂.subdivideEdge (φ.bEdgeEquiv e₀) t₀' ht₀')) := by
  have hlen₀ : G₂.edgeLen (φ.bEdgeEquiv e₀) = G₁.edgeLen e₀ := φ.edgeLen_eq e₀
  rcases φ.endpoints_or e₀ with ⟨hs₀, ht₀_ep⟩ | ⟨hs₀, ht₀_ep⟩
  · refine ⟨t₀, ⟨ht₀.1, ht₀.2.trans_eq hlen₀.symm⟩, ⟨{
      vEquiv := Equiv.optionCongr φ.vEquiv
      bEdgeEquiv := subdivideEdgeIdxEquiv φ.bEdgeEquiv e₀ false
      rayEquiv := φ.rayEquiv, rayOrigin_eq := fun r ↦ congrArg some (φ.rayOrigin_eq r)
      edgeLen_eq := fun | .inl e' => φ.edgeLen_eq e'.1 | .inr false => rfl
                        | .inr true => by change G₂.edgeLen _ - t₀ = G₁.edgeLen _ - t₀; rw [hlen₀]
      endpoints_eq := fun
        | .inl e' => congrArg (Sym2.map some) (φ.endpoints_eq e'.1)
        | .inr false => by change s(some _, none) = s(some _, none); rw [hs₀]
        | .inr true => by change s(none, some _) = s(none, some _); rw [ht₀_ep] }⟩⟩
  · refine ⟨G₁.edgeLen e₀ - t₀, ⟨sub_pos.mpr ht₀.2, by linarith [ht₀.1, hlen₀]⟩, ⟨{
      vEquiv := Equiv.optionCongr φ.vEquiv, bEdgeEquiv := subdivideEdgeIdxEquiv φ.bEdgeEquiv e₀ true
      rayEquiv := φ.rayEquiv, rayOrigin_eq := fun r ↦ congrArg some (φ.rayOrigin_eq r)
      edgeLen_eq := fun
        | .inl e' => φ.edgeLen_eq e'.1
        | .inr true => rfl
        | .inr false => by change G₂.edgeLen _ - (G₁.edgeLen _ - t₀) = t₀; rw [hlen₀]; ring
      endpoints_eq := fun
        | .inl e' => congrArg (Sym2.map some) (φ.endpoints_eq e'.1)
        | .inr false => by change s(none, some _) = s(some _, none); rw [ht₀_ep, Sym2.eq_swap]
        | .inr true => by change s(some _, none) = s(none, some _); rw [hs₀, Sym2.eq_swap] }⟩⟩
end CombIsoFunctoriality

/-- Inductive canonical `Type 0` models of trees of loops generated from `trivialTree`,
`segmentGraph`, and `cycleGraph` by rayless pointed wedge sums and interior subdivisions. -/
inductive TreeOfLoopsModel : ∀ {V BEdge : Type}, MetricGraph V BEdge Empty → Prop
  | trivialTree : TreeOfLoopsModel MetricGraph.trivialTree
  | segmentGraph (L : ℝ) (hL : 0 < L) : TreeOfLoopsModel (MetricGraph.segmentGraph L hL)
  | cycleGraph (L : ℝ) (hL : 0 < L) : TreeOfLoopsModel (MetricGraph.cycleGraph L hL)
  | pointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ : Type}
      {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
      (h₁ : TreeOfLoopsModel G₁) (h₂ : TreeOfLoopsModel G₂) (v₁ : V₁) (v₂ : V₂) :
      TreeOfLoopsModel (G₁.pointedWedgeRayless G₂ v₁ v₂)
  | subdivideEdge {V BEdge : Type} {G : MetricGraph V BEdge Empty} (hG : TreeOfLoopsModel G)
      (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) :
      TreeOfLoopsModel (G.subdivideEdge e₀ t₀ ht₀)

/-- Every `TreeOfLoopsModel` is connected. -/
theorem TreeOfLoopsModel.isConnected {V BEdge : Type} {G : MetricGraph V BEdge Empty}
    (hG : TreeOfLoopsModel G) : G.IsConnected := by
  induction hG with
  | trivialTree => exact isConnected_trivialTree
  | segmentGraph L hL => exact isConnected_segmentGraph L hL
  | cycleGraph L hL => exact isConnected_cycleGraph L hL
  | pointedWedgeRayless _ _ v₁ v₂ ih₁ ih₂ =>
    exact isConnected_pointedWedgeRayless _ _ v₁ v₂ ih₁.isPreconnected ih₂.isPreconnected
  | subdivideEdge _ e₀ t₀ ht₀ ih => exact isConnected_subdivideEdge _ e₀ t₀ ht₀ ih.isPreconnected
/-- Every `TreeOfLoopsModel` has finite vertex set. -/
theorem TreeOfLoopsModel.finite_vertex {V BEdge : Type} {G : MetricGraph V BEdge Empty}
    (hG : TreeOfLoopsModel G) : Finite V := by induction hG <;> infer_instance
/-- Every `TreeOfLoopsModel` has finite bounded-edge set. -/
theorem TreeOfLoopsModel.finite_bEdge {V BEdge : Type} {G : MetricGraph V BEdge Empty}
    (hG : TreeOfLoopsModel G) : Finite BEdge := by induction hG <;> infer_instance

section IsTreeOfLoopsAPI
universe u v w
variable {V : Type u} {BEdge : Type v} {Ray : Type w}
/-- A metric multigraph `G` is a *tree of loops* if it is `CombIso` to a `TreeOfLoopsModel`. -/
def IsTreeOfLoops (G : MetricGraph V BEdge Ray) : Prop :=
  ∃ (V₀ BEdge₀ : Type) (G₀ : MetricGraph V₀ BEdge₀ Empty),
    TreeOfLoopsModel G₀ ∧ Nonempty (G.CombIso G₀)
lemma isTreeOfLoops_def (G : MetricGraph V BEdge Ray) :
    G.IsTreeOfLoops = (∃ (V₀ BEdge₀ : Type) (G₀ : MetricGraph V₀ BEdge₀ Empty),
      TreeOfLoopsModel G₀ ∧ Nonempty (G.CombIso G₀)) := rfl
lemma isTreeOfLoops_iff (G : MetricGraph V BEdge Ray) :
    G.IsTreeOfLoops ↔ ∃ (V₀ BEdge₀ : Type) (G₀ : MetricGraph V₀ BEdge₀ Empty),
      TreeOfLoopsModel G₀ ∧ Nonempty (G.CombIso G₀) := Iff.rfl

/-- Structural induction principle for `IsTreeOfLoops` across arbitrary universes. -/
theorem IsTreeOfLoops.induction {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops)
    {P : ∀ {V₀ BEdge₀ : Type}, MetricGraph V₀ BEdge₀ Empty → Prop}
    (htriv : P trivialTree) (hseg : ∀ (L : ℝ) (hL : 0 < L), P (segmentGraph L hL))
    (hcyc : ∀ (L : ℝ) (hL : 0 < L), P (cycleGraph L hL))
    (hwedge : ∀ {V₁ BEdge₁ V₂ BEdge₂ : Type}
      {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
      (v₁ : V₁) (v₂ : V₂), P G₁ → P G₂ → P (G₁.pointedWedgeRayless G₂ v₁ v₂))
    (hsub : ∀ {V₀ BEdge₀ : Type} {G₀ : MetricGraph V₀ BEdge₀ Empty}
      (e₀ : BEdge₀) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G₀.edgeLen e₀)),
      P G₀ → P (G₀.subdivideEdge e₀ t₀ ht₀))
    {Q : Prop} (hiso : ∀ {V₀ BEdge₀ : Type} {G₀ : MetricGraph V₀ BEdge₀ Empty},
      G.CombIso G₀ → P G₀ → Q) : Q := by
  obtain ⟨_, _, G₀, hM, ⟨φ⟩⟩ := hG; refine hiso φ ?_; clear φ
  induction hM with
  | trivialTree => exact htriv | segmentGraph L hL => exact hseg L hL
  | cycleGraph L hL => exact hcyc L hL
  | pointedWedgeRayless _ _ v₁ v₂ ih₁ ih₂ => exact hwedge v₁ v₂ ih₁ ih₂
  | subdivideEdge _ e₀ t₀ ht₀ ih => exact hsub e₀ t₀ ht₀ ih

/-- Every tree of loops is connected. -/
theorem IsTreeOfLoops.isConnected {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    G.IsConnected := let ⟨_, _, _, hM, ⟨φ⟩⟩ := hG; φ.isConnected_iff.mpr hM.isConnected
/-- Every tree of loops is walk-preconnected. -/
theorem IsTreeOfLoops.isPreconnected {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    G.IsPreconnected := hG.isConnected.isPreconnected
/-- Every tree of loops has a finite vertex set. -/
theorem IsTreeOfLoops.finite_vertex {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    Finite V := let ⟨_, _, _, hM, ⟨φ⟩⟩ := hG; @Finite.of_equiv _ _ hM.finite_vertex φ.vEquiv.symm
/-- Every tree of loops has a finite bounded-edge set. -/
theorem IsTreeOfLoops.finite_bEdge {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    Finite BEdge :=
  let ⟨_, _, _, hM, ⟨φ⟩⟩ := hG; @Finite.of_equiv _ _ hM.finite_bEdge φ.bEdgeEquiv.symm
/-- Every tree of loops is rayless (`IsEmpty Ray`). -/
theorem IsTreeOfLoops.isEmpty_ray {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    IsEmpty Ray := let ⟨_, _, _, _, ⟨φ⟩⟩ := hG; φ.rayEquiv.isEmpty
/-- Every tree of loops is combinatorially compact. -/
theorem IsTreeOfLoops.isCompactGraph {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    G.IsCompactGraph := (isCompactGraph_iff _).mpr ⟨hG.finite_bEdge, hG.isEmpty_ray⟩
/-- Every tree of loops has positive infimal bounded-edge length. -/
theorem IsTreeOfLoops.hasPosInfEdgeLen {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    G.HasPosInfEdgeLen := by have := hG.finite_bEdge; exact G.hasPosInfEdgeLen_of_finite
end IsTreeOfLoopsAPI

/-- Every `TreeOfLoopsModel` satisfies `IsTreeOfLoops`. -/
theorem TreeOfLoopsModel.isTreeOfLoops {V BEdge : Type} {G : MetricGraph V BEdge Empty}
    (hG : TreeOfLoopsModel G) : G.IsTreeOfLoops := ⟨V, BEdge, G, hG, ⟨CombIso.refl G⟩⟩
/-- `IsTreeOfLoops` is invariant under combinatorial metric-graph isomorphism. -/
theorem CombIso.isTreeOfLoops_iff {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) : G₁.IsTreeOfLoops ↔ G₂.IsTreeOfLoops :=
  ⟨fun ⟨V₀, E₀, G₀, hM, ⟨ψ⟩⟩ ↦ ⟨V₀, E₀, G₀, hM, ⟨φ.symm.trans ψ⟩⟩,
   fun ⟨V₀, E₀, G₀, hM, ⟨ψ⟩⟩ ↦ ⟨V₀, E₀, G₀, hM, ⟨φ.trans ψ⟩⟩⟩
/-- `trivialTree` is a tree of loops. -/
theorem isTreeOfLoops_trivialTree : trivialTree.IsTreeOfLoops :=
  TreeOfLoopsModel.trivialTree.isTreeOfLoops
/-- Every `segmentGraph L hL` is a tree of loops. -/
theorem isTreeOfLoops_segmentGraph (L : ℝ) (hL : 0 < L) : (segmentGraph L hL).IsTreeOfLoops :=
  (TreeOfLoopsModel.segmentGraph L hL).isTreeOfLoops
/-- Every `cycleGraph L hL` is a tree of loops. -/
theorem isTreeOfLoops_cycleGraph (L : ℝ) (hL : 0 < L) : (cycleGraph L hL).IsTreeOfLoops :=
  (TreeOfLoopsModel.cycleGraph L hL).isTreeOfLoops
/-- `IsTreeOfLoops` is closed under general pointed wedge sum `pointedWedge`. -/
theorem isTreeOfLoops_pointedWedge {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (h₁ : G₁.IsTreeOfLoops) (h₂ : G₂.IsTreeOfLoops) (v₁ : V₁) (v₂ : V₂) :
    (G₁.pointedWedge G₂ v₁ v₂).IsTreeOfLoops := by
  obtain ⟨_, _, M₁, hM₁, ⟨φ₁⟩⟩ := h₁; obtain ⟨_, _, M₂, hM₂, ⟨φ₂⟩⟩ := h₂
  exact ⟨_, _, M₁.pointedWedgeRayless M₂ (φ₁.vEquiv v₁) (φ₂.vEquiv v₂),
    hM₁.pointedWedgeRayless hM₂ _ _, ⟨(φ₁.pointedWedge φ₂ v₁ v₂).trans
      (M₁.pointedWedgeRaylessCombIso M₂ (φ₁.vEquiv v₁) (φ₂.vEquiv v₂)).symm⟩⟩
/-- `IsTreeOfLoops` is closed under rayless pointed wedge sum `pointedWedgeRayless`. -/
theorem isTreeOfLoops_pointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (h₁ : G₁.IsTreeOfLoops) (h₂ : G₂.IsTreeOfLoops) (v₁ : V₁) (v₂ : V₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).IsTreeOfLoops :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).isTreeOfLoops_iff.mpr
    (isTreeOfLoops_pointedWedge h₁ h₂ v₁ v₂)
/-- `IsTreeOfLoops` is closed under attaching a leaf segment `attachLeafSegment`. -/
theorem isTreeOfLoops_attachLeafSegment {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (hG : G.IsTreeOfLoops) (v₀ : V) (L : ℝ) (hL : 0 < L) :
    (G.attachLeafSegment v₀ L hL).IsTreeOfLoops :=
  isTreeOfLoops_pointedWedgeRayless hG (isTreeOfLoops_segmentGraph L hL) v₀ false
/-- `IsTreeOfLoops` is closed under interior bounded-edge subdivision `subdivideEdge`. -/
theorem isTreeOfLoops_subdivideEdge {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (hG : G.IsTreeOfLoops) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) :
    (G.subdivideEdge e₀ t₀ ht₀).IsTreeOfLoops := by
  obtain ⟨_, _, M, hM, ⟨φ⟩⟩ := hG
  obtain ⟨t₀', ht₀', ⟨ψ⟩⟩ := φ.exists_subdivideEdge_combIso e₀ t₀ ht₀
  exact ⟨_, _, M.subdivideEdge (φ.bEdgeEquiv e₀) t₀' ht₀', hM.subdivideEdge _ t₀' ht₀', ⟨ψ⟩⟩

/-- Every bouquet graph `bouquetGraph m ℓ hℓ` is a tree of loops. -/
theorem isTreeOfLoops_bouquetGraph (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (bouquetGraph m ℓ hℓ).IsTreeOfLoops := by
  induction m with
  | zero =>
    exact (CombIso.isTreeOfLoops_iff {
      vEquiv := Equiv.refl PUnit.{1}, bEdgeEquiv := Equiv.equivOfIsEmpty (Fin 0) Empty
      rayEquiv := Equiv.refl Empty, edgeLen_eq := fun e ↦ e.elim0
      endpoints_eq := fun e ↦ e.elim0, rayOrigin_eq := fun r ↦ r.elim :
      (bouquetGraph 0 ℓ hℓ).CombIso trivialTree }).mpr isTreeOfLoops_trivialTree
  | succ k ih =>
    let B := bouquetGraph k (fun i ↦ ℓ i.castSucc) (fun i ↦ hℓ i.castSucc)
    let C := cycleGraph (ℓ (Fin.last k)) (hℓ (Fin.last k))
    let vEq : PUnit.{1} ≃ WedgeVertex PUnit.{1} PUnit.{1} () := ⟨fun _ ↦ .inl (), fun _ ↦ (),
      fun _ ↦ rfl, fun | .inl () => rfl | .inr ⟨w, hw⟩ => absurd (Subsingleton.elim w ()) hw⟩
    exact (CombIso.isTreeOfLoops_iff {
      vEquiv := vEq, bEdgeEquiv := finSumFinEquiv.symm, rayEquiv := Equiv.refl Empty
      edgeLen_eq := fun i ↦ Fin.lastCases
        (by simp [show finSumFinEquiv.symm (Fin.last k) = .inr 0 from
              finSumFinEquiv.symm_apply_eq.mpr rfl, C, pointedWedgeRayless_edgeLen_inr])
        (fun j ↦ by simp [show finSumFinEquiv.symm j.castSucc = .inl j from
              finSumFinEquiv.symm_apply_eq.mpr rfl, B, pointedWedgeRayless_edgeLen_inl]) i
      endpoints_eq := fun i ↦ by
        rcases finSumFinEquiv.symm i with j | j <;> simp [pointedWedgeRayless_src_inl,
          pointedWedgeRayless_tgt_inl, pointedWedgeRayless_src_inr, pointedWedgeRayless_tgt_inr,
          vEq]
      rayOrigin_eq := fun r ↦ r.elim :
      (bouquetGraph (k + 1) ℓ hℓ).CombIso (B.pointedWedgeRayless C () ()) }).mpr
      (isTreeOfLoops_pointedWedgeRayless (ih _ fun i ↦ hℓ i.castSucc)
        (isTreeOfLoops_cycleGraph _ (hℓ (Fin.last k))) () ())

private lemma exists_pairwise_disjoint_of_pullback {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    [Fintype E₁] [Fintype E₂] {G₁ : MetricGraph V₁ E₁ R₁} {G₂ : MetricGraph V₂ E₂ R₂}
    (eqv : G₁.cycleSpace ≃ₗ[ZMod 2] G₂.cycleSpace) (f : E₁ → E₂)
    (hpull : ∀ (c : G₂.cycleSpace) (e : E₁), (eqv.symm c).1 e = c.1 (f e))
    {b₂ : Module.Basis (Fin (Module.finrank (ZMod 2) G₂.cycleSpace)) (ZMod 2) G₂.cycleSpace}
    (hd : Pairwise fun i j ↦ Disjoint (chainSupport (b₂ i).1) (chainSupport (b₂ j).1)) :
    ∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) (ZMod 2) G₁.cycleSpace,
      Pairwise fun i j ↦ Disjoint (chainSupport (b i).1) (chainSupport (b j).1) := by
  refine ⟨(b₂.map eqv.symm).reindex (finCongr eqv.finrank_eq.symm),
    fun i j hij ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_⟩
  rw [mem_chainSupport_iff] at he₁ he₂
  simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, finCongr_symm,
    finCongr_apply, hpull] at he₁ he₂
  exact Finset.disjoint_left.mp (hd fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
    (mem_chainSupport_iff.mpr he₁) (mem_chainSupport_iff.mpr he₂)

private theorem TreeOfLoopsModel.exists_pairwise_disjoint_cycleBasis
    {V BEdge : Type} {G : MetricGraph V BEdge Empty} (hM : TreeOfLoopsModel G) :
    ∃ (_ : Fintype BEdge),
      ∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace,
        Pairwise fun i j ↦ Disjoint (chainSupport (b i).1) (chainSupport (b j).1) := by
  induction hM with
  | trivialTree => exact ⟨inferInstance, MetricGraph.trivialTree.shortestLoopBasis,
      fun i _ _ ↦ absurd (i.2.trans_eq finrank_cycleSpace_trivialTree) (Nat.not_lt_zero _)⟩
  | segmentGraph L hL => exact ⟨inferInstance, (MetricGraph.segmentGraph L hL).shortestLoopBasis,
      fun i _ _ ↦ absurd (i.2.trans_eq (finrank_cycleSpace_segmentGraph L hL)) (Nat.not_lt_zero _)⟩
  | cycleGraph L hL =>
    exact ⟨inferInstance, (MetricGraph.cycleGraph L hL).shortestLoopBasis, fun i j hij ↦
      absurd (Fin.ext (by
        have := i.2.trans_eq (finrank_cycleSpace_cycleGraph L hL)
        have := j.2.trans_eq (finrank_cycleSpace_cycleGraph L hL); omega)) hij⟩
  | @pointedWedgeRayless V₁ E₁ V₂ E₂ G₁ G₂ _ _ v₁ v₂ ih₁ ih₂ =>
    obtain ⟨_, b₁, hd₁⟩ := ih₁; obtain ⟨_, b₂, hd₂⟩ := ih₂
    let eW := G₁.pointedWedgeRaylessCycleEquiv G₂ v₁ v₂
    let hdim := finrank_cycleSpace_pointedWedgeRayless G₁ G₂ v₁ v₂
    let b := (((b₁.prod b₂).map eW.symm).reindex finSumFinEquiv).reindex (finCongr hdim.symm)
    refine ⟨inferInstance, b, fun i j hij ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_⟩
    rw [mem_chainSupport_iff] at he₁ he₂
    let si := finSumFinEquiv.symm (Fin.cast hdim i); let sj := finSumFinEquiv.symm (Fin.cast hdim j)
    have hne : si ≠ sj := fun h ↦ hij (Fin.ext (by
      simpa [si, sj] using congrArg (fun x ↦ (finSumFinEquiv x).val) h))
    rw [show b i = eW.symm ((b₁.prod b₂) si) by simp [b, si, Module.Basis.reindex_apply]] at he₁
    rw [show b j = eW.symm ((b₁.prod b₂) sj) by simp [b, sj, Module.Basis.reindex_apply]] at he₂
    rcases si with i₁ | i₂ <;> rcases sj with j₁ | j₂ <;> rcases e with e₁ | e₂ <;>
      simp only [Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, eW, pointedWedgeRaylessCycleEquiv_symm_inl,
        pointedWedgeRaylessCycleEquiv_symm_inr, ZeroMemClass.coe_zero, Pi.zero_apply, ne_eq,
        not_true_eq_false] at he₁ he₂
    · exact Finset.disjoint_left.mp (hd₁ fun h ↦ hne (congrArg Sum.inl h))
        (mem_chainSupport_iff.mpr he₁) (mem_chainSupport_iff.mpr he₂)
    · exact Finset.disjoint_left.mp (hd₂ fun h ↦ hne (congrArg Sum.inr h))
        (mem_chainSupport_iff.mpr he₁) (mem_chainSupport_iff.mpr he₂)
  | @subdivideEdge V₀ E₀ G₀ _ e₀ t₀ ht₀ ih =>
    obtain ⟨_, b₀, hd₀⟩ := ih; classical
    exact ⟨inferInstance, exists_pairwise_disjoint_of_pullback
      (G₀.subdivideEdgeCycleEquiv e₀ t₀ ht₀) (Sum.elim Subtype.val fun _ ↦ e₀)
      (fun _ ↦ fun | .inl _ => rfl | .inr _ => rfl) hd₀⟩

/-- Every tree of loops admits a cycle basis with pairwise disjoint edge supports. -/
theorem IsTreeOfLoops.exists_pairwise_disjoint_cycleBasis
    {V BEdge Ray : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    ∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace,
      Pairwise fun i j ↦ Disjoint (chainSupport (b i).1) (chainSupport (b j).1) := by
  obtain ⟨_, _, _, hM, ⟨φ⟩⟩ := hG; obtain ⟨_, _, hd₀⟩ := hM.exists_pairwise_disjoint_cycleBasis
  exact exists_pairwise_disjoint_of_pullback φ.cycleSpaceEquiv φ.bEdgeEquiv (fun _ _ ↦ rfl) hd₀

/-- Pairwise edge-disjoint cycle basis implies $\sum_i \Lambda_i(\mathcal{G}) \le \sum_e \ell_e$. -/
theorem sum_shortestLoopLengths_le_sum_edgeLen_of_pairwise_disjoint
    {V BEdge Ray : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Ray)
    {b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace}
    (hdisj : Pairwise fun i j ↦ Disjoint (chainSupport (b i).1) (chainSupport (b j).1)) :
    ∑ i, G.shortestLoopLengths i ≤ ∑ e : BEdge, G.edgeLen e := by
  classical
  let σ := Tuple.sort (G.basisLengths b); let b' := b.reindex σ.symm
  have hb'_len : ∀ i, G.basisLengths b' i = G.basisLengths b (σ i) := fun i ↦ by
    simp [b', G.basisLengths_def, Module.Basis.reindex_apply]
  calc ∑ i, G.shortestLoopLengths i
      ≤ ∑ i, G.basisLengths b' i := Finset.sum_le_sum fun i _ ↦
        G.shortestLoopBasis_spec.le_of_monotone (fun _ _ hij ↦ by
          rw [hb'_len, hb'_len]; exact Tuple.monotone_sort (G.basisLengths b) hij) i
    _ = ∑ i, G.basisLengths b i := by simp_rw [hb'_len]; exact Equiv.sum_comp σ _
    _ = ∑ e ∈ Finset.univ.biUnion (fun i ↦ chainSupport (b i).1), G.edgeLen e :=
        (Finset.sum_biUnion fun i _ j _ hij ↦ hdisj hij).symm
    _ ≤ ∑ e : BEdge, G.edgeLen e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ G.edgeLen_nonneg e

/-- Total-length inequality on trees of loops: $\sum_i \Lambda_i(\mathcal{G}) \le \sum_e \ell_e$. -/
theorem IsTreeOfLoops.sum_shortestLoopLengths_le_sum_edgeLen
    {V BEdge Ray : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    ∑ i, G.shortestLoopLengths i ≤ ∑ e : BEdge, G.edgeLen e :=
  let ⟨_, hdisj⟩ := hG.exists_pairwise_disjoint_cycleBasis
  sum_shortestLoopLengths_le_sum_edgeLen_of_pairwise_disjoint G hdisj

/-- Half-shortest-loop inequality: $\sum_i s_i(\mathcal{G}) \le \frac{1}{2}\sum_e \ell_e$. -/
theorem IsTreeOfLoops.sum_halfShortestLoopLengths_le_half_sum_edgeLen
    {V BEdge Ray : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Ray} (hG : G.IsTreeOfLoops) :
    ∑ i, G.halfShortestLoopLengths i ≤ (∑ e : BEdge, G.edgeLen e) / 2 := by
  have h : ∑ i, G.halfShortestLoopLengths i = (∑ i, G.shortestLoopLengths i) / 2 := by
    simp_rw [G.halfShortestLoopLengths_def, div_eq_mul_inv]; rw [← Finset.sum_mul]
  rw [h]; exact div_le_div_of_nonneg_right hG.sum_shortestLoopLengths_le_sum_edgeLen (by norm_num)
end TreeOfLoopsSection

/-! ### 6. Uniform Bridge / Theta Graphs and Nontrivial Separation Witnesses -/

section BridgeAndWitnesses
/-- Uniform $m$-bridge graph: two vertices joined by `m` parallel edges of length `L > 0`. -/
def uniformBridgeGraph (m : ℕ) (L : ℝ) (hL : 0 < L) : MetricGraph Bool (Fin m) Empty :=
  ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ L) (fun _ ↦ hL) Empty.elim
lemma uniformBridgeGraph_def (m : ℕ) (L : ℝ) (hL : 0 < L) : uniformBridgeGraph m L hL =
    ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ L) (fun _ ↦ hL) Empty.elim := rfl
@[simp, grind =] lemma uniformBridgeGraph_src (m : ℕ) (L : ℝ) (hL : 0 < L) (e : Fin m) :
    (uniformBridgeGraph m L hL).src e = false := rfl
@[simp, grind =] lemma uniformBridgeGraph_tgt (m : ℕ) (L : ℝ) (hL : 0 < L) (e : Fin m) :
    (uniformBridgeGraph m L hL).tgt e = true := rfl
@[simp, grind =] lemma uniformBridgeGraph_edgeLen (m : ℕ) (L : ℝ) (hL : 0 < L) (e : Fin m) :
    (uniformBridgeGraph m L hL).edgeLen e = L := rfl
/-- For `0 < m`, `uniformBridgeGraph m L hL` is connected. -/
theorem isConnected_uniformBridgeGraph {m : ℕ} (hm : 0 < m) (L : ℝ) (hL : 0 < L) :
    (uniformBridgeGraph m L hL).IsConnected :=
  ⟨⟨false⟩, fun
    | false, false => ⟨.nil false⟩ | false, true => ⟨.consFwd ⟨0, hm⟩ rfl rfl (.nil true)⟩
    | true, false => ⟨.consBwd ⟨0, hm⟩ rfl rfl (.nil false)⟩ | true, true => ⟨.nil true⟩⟩
/-- Every `uniformBridgeGraph m L hL` is combinatorially compact. -/
theorem isCompactGraph_uniformBridgeGraph (m : ℕ) (L : ℝ) (hL : 0 < L) :
    (uniformBridgeGraph m L hL).IsCompactGraph :=
  (isCompactGraph_iff _).mpr ⟨inferInstance, inferInstance⟩
/-- For `0 < m`, `uniformBridgeGraph m L hL` belongs to `IsFiniteGraph`. -/
theorem isFiniteGraph_uniformBridgeGraph {m : ℕ} (hm : 0 < m) (L : ℝ) (hL : 0 < L) :
    (uniformBridgeGraph m L hL).IsFiniteGraph :=
  (isFiniteGraph_iff_connected_and_finite_edges _).mpr
    ⟨isConnected_uniformBridgeGraph hm L hL, ⟨.inl ⟨0, hm⟩⟩, inferInstance, inferInstance⟩
/-- Combinatorial Betti number of `uniformBridgeGraph m L hL` is `m - 1`. -/
@[simp] theorem bettiNumber_uniformBridgeGraph (m : ℕ) (L : ℝ) (hL : 0 < L) :
    (uniformBridgeGraph m L hL).bettiNumber = m - 1 := by
  rw [bettiNumber_def, Fintype.card_fin, Fintype.card_bool]; omega
/-- For `0 < m`, `uniformBridgeGraph m L hL` has cycle-space dimension `m - 1`. -/
theorem finrank_cycleSpace_uniformBridgeGraph {m : ℕ} (hm : 0 < m) (L : ℝ) (hL : 0 < L) :
    Module.finrank (ZMod 2) (uniformBridgeGraph m L hL).cycleSpace = m - 1 := by
  rw [(uniformBridgeGraph m L hL).finrank_cycleSpace_eq_bettiNumber
      (isConnected_uniformBridgeGraph hm L hL), bettiNumber_uniformBridgeGraph]
private lemma card_chainSupport_uniformBridge_even_and_ge_two {m : ℕ} {L : ℝ} {hL : 0 < L}
    {c : (uniformBridgeGraph m L hL).cycleSpace} (hc : c ≠ 0) :
    2 ∣ (chainSupport c.1).card ∧ 2 ≤ (chainSupport c.1).card := by
  let B := uniformBridgeGraph m L hL
  have hdvd : 2 ∣ (chainSupport c.1).card := by
    have h0 := DFunLike.congr_fun ((B.mem_cycleSpace_iff c.1).mp c.2) false
    rw [B.edgeBoundary_apply c.1 false] at h0; refine (ZMod.natCast_eq_zero_iff _ 2).mp ?_
    rw [← (by simpa [B, uniformBridgeGraph_src] using h0 : ∑ e : Fin m, c.1 e = 0),
      chainSupport_def, show ((Finset.univ.filter (c.1 · ≠ 0)).card : ZMod 2) =
        ∑ _e ∈ Finset.univ.filter (c.1 · ≠ 0), (1 : ZMod 2) by simp, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by match c.1 e with | 0 => simp | 1 => simp
  have hpos : 0 < (chainSupport c.1).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    (mt (chainSupport_eq_empty_iff c.1).mp fun h ↦ hc (Subtype.ext h)))
  obtain ⟨k, hk⟩ := hdvd; exact ⟨⟨k, hk⟩, by omega⟩
/-- Every nonzero cycle on `uniformBridgeGraph m L hL` uses at least `2` edges (`≥ 2 * L`). -/
theorem two_mul_le_chainLength_uniformBridgeGraph {m : ℕ} {L : ℝ} {hL : 0 < L}
    {c : (uniformBridgeGraph m L hL).cycleSpace} (hc : c ≠ 0) :
    2 * L ≤ (uniformBridgeGraph m L hL).chainLength c.1 := by
  rw [(uniformBridgeGraph m L hL).chainLength_def]
  simpa [uniformBridgeGraph_edgeLen, nsmul_eq_mul] using mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_chainSupport_uniformBridge_even_and_ge_two hc).2) hL.le
/-- For `3 ≤ m` and `L > 0`, `uniformBridgeGraph m L hL` is not a tree of loops. -/
theorem not_isTreeOfLoops_uniformBridgeGraph {m : ℕ} (hm : 3 ≤ m) (L : ℝ) (hL : 0 < L) :
    ¬ (uniformBridgeGraph m L hL).IsTreeOfLoops := by
  intro hT; have hm0 : 0 < m := by omega
  let B := uniformBridgeGraph m L hL
  have hup := hT.sum_shortestLoopLengths_le_sum_edgeLen
  have htot : ∑ e : Fin m, B.edgeLen e = (m : ℝ) * L := by simp [B]
  have hlo : ((m - 1 : ℕ) : ℝ) * (2 * L) ≤ ∑ i, B.shortestLoopLengths i :=
    calc ((m - 1 : ℕ) : ℝ) * (2 * L)
        = ∑ _i : Fin (Module.finrank (ZMod 2) B.cycleSpace), (2 * L) := by
          simp [B, finrank_cycleSpace_uniformBridgeGraph hm0 L hL]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦
          two_mul_le_chainLength_uniformBridgeGraph (B.shortestLoopBasis.ne_zero i)
  have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hlo; nlinarith
/-- Unit $3$-bridge theta graph: two vertices joined by three parallel edges of length `1`. -/
def unitThetaGraph : MetricGraph Bool (Fin 3) Empty := uniformBridgeGraph 3 1 zero_lt_one
lemma unitThetaGraph_def : unitThetaGraph = uniformBridgeGraph 3 1 zero_lt_one := rfl
/-- `unitThetaGraph` belongs to `IsFiniteGraph`. -/
theorem isFiniteGraph_unitThetaGraph : unitThetaGraph.IsFiniteGraph :=
  isFiniteGraph_uniformBridgeGraph (by omega) 1 zero_lt_one
/-- `unitThetaGraph` is combinatorially compact. -/
theorem isCompactGraph_unitThetaGraph : unitThetaGraph.IsCompactGraph :=
  isCompactGraph_uniformBridgeGraph 3 1 zero_lt_one
/-- The combinatorial Betti number of `unitThetaGraph` is `2`. -/
@[simp] theorem bettiNumber_unitThetaGraph : unitThetaGraph.bettiNumber = 2 :=
  bettiNumber_uniformBridgeGraph 3 1 zero_lt_one
/-- The cycle space of `unitThetaGraph` has $\mathbb{F}_2$-dimension `2`. -/
@[simp] theorem finrank_cycleSpace_unitThetaGraph :
    Module.finrank (ZMod 2) unitThetaGraph.cycleSpace = 2 :=
  finrank_cycleSpace_uniformBridgeGraph (by omega) 1 zero_lt_one
/-- Every nonzero cycle on `unitThetaGraph` has exact length `2`. -/
theorem chainLength_unitThetaGraph_of_ne_zero {c : unitThetaGraph.cycleSpace} (hc : c ≠ 0) :
    unitThetaGraph.chainLength c.1 = 2 := by
  obtain ⟨⟨k, hk⟩, hge⟩ := card_chainSupport_uniformBridge_even_and_ge_two hc
  have hle : (chainSupport c.1).card ≤ 3 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
  rw [unitThetaGraph.chainLength_def]; change ∑ _e ∈ chainSupport c.1, (1 : ℝ) = 2
  simp [show (chainSupport c.1).card = 2 by omega]
/-- Both shortest loop lengths of `unitThetaGraph` equal `2`. -/
@[simp] theorem shortestLoopLengths_unitThetaGraph
    (i : Fin (Module.finrank (ZMod 2) unitThetaGraph.cycleSpace)) :
    unitThetaGraph.shortestLoopLengths i = 2 :=
  chainLength_unitThetaGraph_of_ne_zero (unitThetaGraph.shortestLoopBasis.ne_zero i)
/-- Both half-shortest-loop lengths of `unitThetaGraph` equal `1`. -/
@[simp] theorem halfShortestLoopLengths_unitThetaGraph
    (i : Fin (Module.finrank (ZMod 2) unitThetaGraph.cycleSpace)) :
    unitThetaGraph.halfShortestLoopLengths i = 1 := by
  rw [unitThetaGraph.halfShortestLoopLengths_def, shortestLoopLengths_unitThetaGraph]; norm_num
/-- On `unitThetaGraph`, $\Lambda_0 + \Lambda_1 = 4$. -/
theorem sum_shortestLoopLengths_unitThetaGraph : ∑ i, unitThetaGraph.shortestLoopLengths i = 4 := by
  simp [finrank_cycleSpace_unitThetaGraph]; norm_num
/-- Total edge length of `unitThetaGraph` is `3`. -/
theorem sum_edgeLen_unitThetaGraph : ∑ e : Fin 3, unitThetaGraph.edgeLen e = 3 := by
  rw [unitThetaGraph_def]; simp
/-- `unitThetaGraph` is compact and in `IsFiniteGraph`, yet is not a tree of loops. -/
theorem not_isTreeOfLoops_unitThetaGraph : ¬ unitThetaGraph.IsTreeOfLoops :=
  not_isTreeOfLoops_uniformBridgeGraph (by omega) 1 zero_lt_one
/-- Nontrivial positive witness for `IsTreeOfLoops` (`β₁ = 1`, `Λ₀ = 2`). -/
theorem exists_isTreeOfLoops_nontrivial :
    ∃ (V BEdge : Type) (G : MetricGraph V BEdge Empty) (_ : Nontrivial G.Point)
      (_ : Fintype BEdge), G.IsFiniteGraph ∧ G.IsCompactGraph ∧ G.IsTreeOfLoops ∧
        Module.finrank (ZMod 2) G.cycleSpace = 1 ∧ ∀ i, G.shortestLoopLengths i = 2 := by
  let C := cycleGraph 2 (by norm_num)
  have h1 : (1 : ℝ) ∈ Set.Ioo 0 (C.edgeLen 0) := by simp [C]
  let S := C.subdivideEdge 0 1 h1; let G := S.attachLeafSegment none 1 zero_lt_one
  have htree := isTreeOfLoops_attachLeafSegment (isTreeOfLoops_subdivideEdge
    (isTreeOfLoops_cycleGraph 2 (by norm_num)) 0 1 h1) none 1 zero_lt_one
  refine ⟨_, _, G, ⟨⟨.vertex (.inl none), .vertex (.inl (some ())),
    fun h ↦ by cases Point.vertex.inj h⟩⟩, inferInstance,
    isFiniteGraph_attachLeafSegment S none 1 zero_lt_one
      (isConnected_subdivideEdge C 0 1 h1 (isPreconnected_cycleGraph 2 _)).isPreconnected,
    htree.isCompactGraph, htree,
    by rw [S.finrank_cycleSpace_attachLeafSegment, C.finrank_cycleSpace_subdivideEdge,
      finrank_cycleSpace_cycleGraph], fun i ↦ by
    rw [← S.shortestLoopLengths_attachLeafSegment, ← C.shortestLoopLengths_subdivideEdge]
    exact shortestLoopLengths_cycleGraph 2 (by norm_num) _⟩
/-- Nontrivial negative witness failing `IsTreeOfLoops` (`unitThetaGraph`). -/
theorem exists_not_isTreeOfLoops_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point),
      G.IsFiniteGraph ∧ G.IsCompactGraph ∧ G.bettiNumber = 2 ∧
        ∑ i, G.shortestLoopLengths i = 4 ∧ ∑ e : Fin 3, G.edgeLen e = 3 ∧ ¬ G.IsTreeOfLoops :=
  ⟨unitThetaGraph, inferInstance, isFiniteGraph_unitThetaGraph, isCompactGraph_unitThetaGraph,
    bettiNumber_unitThetaGraph, sum_shortestLoopLengths_unitThetaGraph,
    sum_edgeLen_unitThetaGraph, not_isTreeOfLoops_unitThetaGraph⟩
end BridgeAndWitnesses

end MetricGraph
