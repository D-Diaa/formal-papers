/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Probability.Independence.BinaryNegativeAssociation
public import PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.UniformOn

import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.UniformSampling

/-!
# Uniform Spanning Tree Measures, Simple-Graph Bridge, and Feder--Mihail Negative Association

Connects combinatorial spanning-tree probabilities on multigraphs (`Graph α β`) and simple graphs
(`SimpleGraph V`) to genuine measure-theoretic probability measures, establishes the
deletion--contraction conditioning law and hereditary pairwise negative correlation (`h-CNC`), and
deduces the Feder--Mihail negative association theorem for uniform spanning trees.

## Main declarations

- **Uniform spanning tree measures**:
  - `SimpleGraph.uniformSpanningTree`, `SimpleGraph.uniformSpanningTree_def`,
    `SimpleGraph.uniformSpanningTree_eq_zero_of_not_connected`,
    `SimpleGraph.Connected.isProbabilityMeasure_uniformSpanningTree`,
    `SimpleGraph.uniformSpanningTree_real_apply`,
    `SimpleGraph.uniformSpanningTree_real_mem_edgeSet_eq_wustEdgeProb`,
    `SimpleGraph.uniformSpanningTree_real_mem_inter_edgeSet`,
    `SimpleGraph.ae_mem_spanningTrees_uniformSpanningTree`,
    `SimpleGraph.ae_sum_indicator_uniformSpanningTree`.
  - `Graph.uniformSpanningTree`, `Graph.uniformSpanningTree_def`,
    `Graph.uniformSpanningTree_eq_zero_of_not_connected`,
    `Graph.uniformSpanningTree_eq_zero_of_infinite`,
    `Graph.uniformSpanningTree_eq_uniformOn`,
    `Graph.uniformSpanningTree_apply_of_measurable`,
    `Graph.uniformSpanningTree_real_apply_of_measurable`,
    `Graph.Connected.isProbabilityMeasure_uniformSpanningTree`,
    `Graph.uniformSpanningTree_real_mem_eq_spanningTreeProb`,
    `Graph.uniformSpanningTree_real_mem_inter_eq_spanningTreeJointProb`,
    `Graph.integral_uniformSpanningTree`, `Graph.ae_uniformSpanningTree_of_measurableSet`,
    `Graph.ae_sum_indicator_uniformSpanningTree`.
- **Simple-graph to multigraph bridge and complete-graph marginals**:
  - `SimpleGraph.ofSimpleGraph_restrict_eq`, `SimpleGraph.ofSimpleGraph_reachable_iff`,
    `SimpleGraph.ofSimpleGraph_connected_iff`, `SimpleGraph.ofSimpleGraph_spanningTreeSets_iff`,
    `SimpleGraph.spanningTrees_card_eq_ofSimpleGraph`,
    `SimpleGraph.map_uniformSpanningTree_edgeSet`,
    `SimpleGraph.map_ofSimpleGraph_uniformSpanningTree_fromEdgeSet`,
    `SimpleGraph.wustEdgeProb_one_eq_spanningTreeProb`,
    `SimpleGraph.wustEdgeProb_one_eq_effectiveResistance`,
    `SimpleGraph.spanningTreeProb_ofSimpleGraph_eq_effectiveResistance`,
    `SimpleGraph.uniformSpanningTree_real_mem_edgeSet_eq_effectiveResistance`,
    `SimpleGraph.wustEdgeProb_top`, `SimpleGraph.spanningTreeProb_ofSimpleGraph_top`,
    `SimpleGraph.uniformSpanningTree_top_real_mem_edgeSet`.
- **Deletion--contraction conditioning, `h-CNC`, and Feder--Mihail negative association**:
  - `Graph.spanningTreeSets_deleteEdges`, `Graph.mem_spanningTreeSets_contractEdges_iff`,
    `Graph.mem_spanningTreeSets_deleteEdges_contractEdges_iff`,
    `Graph.cond_uniformSpanningTree_map_sdiff`,
    `Graph.covariance_uniformSpanningTree_eq`,
    `Graph.covariance_cond_uniformSpanningTree_nonpos`,
    `SimpleGraph.covariance_cond_uniformSpanningTree_nonpos`,
    `Graph.isNegAssociated_edgeIndicator_uniformSpanningTree`,
    `SimpleGraph.isNegAssociated_edgeIndicator_uniformSpanningTree`.
- **Nontrivial and negative witnesses**:
  - `Graph.uniformSpanningTree_banana_witness`,
    `SimpleGraph.uniformSpanningTree_top_fin_three_witness`,
    `SimpleGraph.uniformSpanningTree_bot_fin_two_eq_zero`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Graph

universe u v

private lemma measurableSet_mem_set {γ : Type*} (x : γ) :
    MeasurableSet {s : Set γ | x ∈ s} := by
  convert (measurable_set_mem x) (measurableSet_singleton True)
  simp

/-! ### 1. Uniform Spanning Tree Probability Measures -/

namespace SimpleGraph

section UniformSpanningTree

variable {V : Type*} [Fintype V]

/-- The uniform spanning tree measure on `SimpleGraph V`, defined as
`ProbabilityTheory.uniformOn (G.spanningTrees : Set (SimpleGraph V))` (equal to `0` when `G` is
disconnected). -/
noncomputable def uniformSpanningTree (G : SimpleGraph V) : Measure (SimpleGraph V) :=
  ProbabilityTheory.uniformOn (G.spanningTrees : Set (SimpleGraph V))

/-- Definitional expansion of `SimpleGraph.uniformSpanningTree`. -/
theorem uniformSpanningTree_def (G : SimpleGraph V) :
    G.uniformSpanningTree = ProbabilityTheory.uniformOn (G.spanningTrees : Set (SimpleGraph V)) :=
  by rfl

/-- When `G` is not connected, `G.uniformSpanningTree = 0`. -/
theorem uniformSpanningTree_eq_zero_of_not_connected {G : SimpleGraph V} (hG : ¬ G.Connected) :
    G.uniformSpanningTree = 0 := by
  rw [uniformSpanningTree_def, spanningTrees_eq_empty_of_not_connected hG, Finset.coe_empty,
    uniformOn_empty_meas]

/-- For a connected finite simple graph `G`, `G.uniformSpanningTree` is a probability measure. -/
theorem Connected.isProbabilityMeasure_uniformSpanningTree {G : SimpleGraph V}
    (hG : G.Connected) : IsProbabilityMeasure G.uniformSpanningTree :=
  isProbabilityMeasure_uniformOn G.spanningTrees.finite_toSet hG.spanningTrees_nonempty

/-- Real-valued probability of an event `A : Set (SimpleGraph V)` under `G.uniformSpanningTree`. -/
theorem uniformSpanningTree_real_apply (G : SimpleGraph V) (A : Set (SimpleGraph V)) :
    G.uniformSpanningTree.real A =
      ({T ∈ (G.spanningTrees : Set (SimpleGraph V)) | T ∈ A}.ncard : ℝ) /
        (G.spanningTrees.card : ℝ) := by
  classical
  rw [uniformSpanningTree_def, measureReal_def, TauCeti.Probability.uniformOn_toReal]
  change (({T ∈ (G.spanningTrees : Set (SimpleGraph V)) | T ∈ A}.ncard : ℝ) /
    ((G.spanningTrees : Set (SimpleGraph V)).ncard : ℝ)) = _
  rw [Set.ncard_coe_finset]

/-- Real-valued edge-inclusion probability under `G.uniformSpanningTree` equals
`G.wustEdgeProb (fun _ ↦ 1) e`. -/
theorem uniformSpanningTree_real_mem_edgeSet_eq_wustEdgeProb (G : SimpleGraph V) (e : Sym2 V) :
    G.uniformSpanningTree.real {T : SimpleGraph V | e ∈ T.edgeSet} =
      G.wustEdgeProb (fun _ ↦ 1) e := by
  classical
  rw [uniformSpanningTree_real_apply, wustEdgeProb_eq_sum_filter, spanningTreePartitionFun_one]
  simp only [spanningTreeWeight_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hcoe : ({T ∈ (G.spanningTrees : Set (SimpleGraph V)) | e ∈ T.edgeSet} : Set _) =
      ((G.spanningTrees.filter fun T ↦ e ∈ T.edgeSet : Finset (SimpleGraph V)) :
        Set (SimpleGraph V)) := by
    ext T; simp
  change (({T ∈ (G.spanningTrees : Set (SimpleGraph V)) | e ∈ T.edgeSet}).ncard : ℝ) = _
  rw [hcoe, Set.ncard_coe_finset]

/-- Real-valued joint two-edge probability under `G.uniformSpanningTree`. -/
theorem uniformSpanningTree_real_mem_inter_edgeSet (G : SimpleGraph V) (e f : Sym2 V) :
    G.uniformSpanningTree.real {T : SimpleGraph V | e ∈ T.edgeSet ∧ f ∈ T.edgeSet} =
      ({T ∈ (G.spanningTrees : Set (SimpleGraph V)) | e ∈ T.edgeSet ∧ f ∈ T.edgeSet}.ncard :
        ℝ) / (G.spanningTrees.card : ℝ) :=
  G.uniformSpanningTree_real_apply _

/-- Almost every graph drawn from `G.uniformSpanningTree` is a spanning tree of `G`. -/
theorem ae_mem_spanningTrees_uniformSpanningTree (G : SimpleGraph V) :
    ∀ᵐ T ∂G.uniformSpanningTree, T ∈ G.spanningTrees := by
  rw [ae_iff, uniformSpanningTree_def]
  change (uniformOn (G.spanningTrees : Set (SimpleGraph V)))
    (G.spanningTrees : Set (SimpleGraph V))ᶜ = 0
  rw [uniformOn_eq_zero_iff G.spanningTrees.finite_toSet]
  exact Set.inter_compl_self _

/-- Almost every spanning tree drawn from `G.uniformSpanningTree` contains exactly
`Fintype.card V - 1` edges of `G`. -/
theorem ae_sum_indicator_uniformSpanningTree (G : SimpleGraph V) [Fintype ↑G.edgeSet] :
    ∀ᵐ T ∂G.uniformSpanningTree,
      ∑ e : ↑G.edgeSet, ({T : SimpleGraph V | e.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) T) =
        ((Fintype.card V - 1 : ℕ) : ℝ) := by
  classical
  filter_upwards [G.ae_mem_spanningTrees_uniformSpanningTree] with T hT
  obtain ⟨hTG, hTtree⟩ := mem_spanningTrees_iff.mp hT
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := hTtree.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he; exact G.mem_edgeFinset.mpr (edgeSet_mono hTG (T.mem_edgeFinset.mp he))
  have hmem_iff : ∀ e : Sym2 V, e ∈ G.edgeFinset ↔ e ∈ G.edgeSet := fun e ↦ G.mem_edgeFinset
  have hsum :
      (∑ e : ↑G.edgeSet, ({T : SimpleGraph V | e.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) T)) =
        (T.edgeFinset.card : ℝ) := by
    have hite :
        (∑ e : ↑G.edgeSet, ({T : SimpleGraph V | e.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) T)) =
          ∑ e : ↑G.edgeSet, (if e.1 ∈ T.edgeSet then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun e _ ↦ by simp [Set.indicator_apply]
    rw [hite, ← Finset.sum_subtype G.edgeFinset hmem_iff
      (fun e ↦ if e ∈ T.edgeSet then (1 : ℝ) else 0)]
    have hcongr : ∑ e ∈ G.edgeFinset, (if e ∈ T.edgeSet then (1 : ℝ) else 0) =
        ∑ e ∈ G.edgeFinset, (if e ∈ T.edgeFinset then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun e _ ↦ by simp
    rw [hcongr, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  exact hsum.trans
    (by exact_mod_cast (show T.edgeFinset.card = Fintype.card V - 1 by omega))

end UniformSpanningTree

end SimpleGraph

namespace Graph

section UniformSpanningTree

variable {α : Type u} {β : Type v}

/-- The uniform spanning tree measure on `Set β` associated to a multigraph `G : Graph α β`.
Defined via the normalized sum of Dirac masses on `G.spanningTreeSets` so that it is a genuine
probability measure for every connected multigraph with `[Finite E(G)]` without requiring
`[Countable β]`. When `[MeasurableSingletonClass (Set β)]` (in particular `[Countable β]`), it
coincides with `ProbabilityTheory.uniformOn G.spanningTreeSets`. -/
noncomputable def uniformSpanningTree (G : Graph α β) : Measure (Set β) :=
  (G.spanningTreeSets.encard : ℝ≥0∞)⁻¹ •
    Measure.sum fun T : G.spanningTreeSets ↦ Measure.dirac T.1

/-- Definitional expansion of `Graph.uniformSpanningTree`. -/
theorem uniformSpanningTree_def (G : Graph α β) :
    G.uniformSpanningTree = (G.spanningTreeSets.encard : ℝ≥0∞)⁻¹ •
      Measure.sum fun T : G.spanningTreeSets ↦ Measure.dirac T.1 :=
  by rfl

private lemma coe_encard_eq_natCast_of_finite {γ : Type*} {s : Set γ} (hs : s.Finite) :
    (s.encard : ℝ≥0∞) = (s.ncard : ℝ≥0∞) := by
  rw [← hs.cast_ncard_eq]
  rfl

private lemma coe_encard_eq_top_of_infinite {γ : Type*} {s : Set γ} (hs : s.Infinite) :
    (s.encard : ℝ≥0∞) = ⊤ := by
  rw [hs.encard_eq]
  rfl

/-- When `G` is not connected, `G.uniformSpanningTree = 0`. -/
theorem uniformSpanningTree_eq_zero_of_not_connected {G : Graph α β} (hG : ¬ G.Connected) :
    G.uniformSpanningTree = 0 := by
  rw [uniformSpanningTree_def, spanningTreeSets_eq_empty_of_not_connected hG]
  have : IsEmpty ↑(∅ : Set (Set β)) := Set.isEmpty_coe_sort.mpr rfl
  rw [Measure.sum_of_isEmpty, smul_zero]

/-- When `G.spanningTreeSets` is infinite, `G.uniformSpanningTree = 0` under the finite-uniform
normalization convention. -/
theorem uniformSpanningTree_eq_zero_of_infinite {G : Graph α β}
    (hinf : G.spanningTreeSets.Infinite) : G.uniformSpanningTree = 0 := by
  rw [uniformSpanningTree_def, coe_encard_eq_top_of_infinite hinf, ENNReal.inv_top, zero_smul]

/-- When `[MeasurableSingletonClass (Set β)]` (in particular when `[Countable β]`),
`G.uniformSpanningTree` agrees identically with `ProbabilityTheory.uniformOn G.spanningTreeSets`. -/
theorem uniformSpanningTree_eq_uniformOn [MeasurableSingletonClass (Set β)] (G : Graph α β) :
    G.uniformSpanningTree = ProbabilityTheory.uniformOn G.spanningTreeSets := by
  classical
  by_cases hinf : G.spanningTreeSets.Infinite
  · rw [uniformSpanningTree_eq_zero_of_infinite hinf, uniformOn_eq_zero.mpr (Or.inl hinf)]
  · have hfin : G.spanningTreeSets.Finite := Set.not_infinite.mp hinf
    let _ : Fintype G.spanningTreeSets := hfin.fintype
    ext A hA
    rw [uniformSpanningTree_def, uniformOn, cond_apply hfin.measurableSet, smul_apply,
      smul_eq_mul, Measure.count_apply hfin.measurableSet,
      Measure.count_apply (hfin.inter_of_left A).measurableSet, Measure.sum_apply _ hA]
    congr 1
    have hcard_eq : (hfin.inter_of_left A).toFinset.card =
        ∑ T ∈ hfin.toFinset, if T ∈ A then 1 else 0 := by
      rw [Finset.sum_boole]
      congr 1
      ext T; simp
    rw [← Measure.count_apply (hfin.inter_of_left A).measurableSet,
      Measure.count_apply_finite _ (hfin.inter_of_left A), tsum_fintype, hcard_eq, Nat.cast_sum]
    refine Finset.sum_bij (fun (T : G.spanningTreeSets) _ ↦ T.1)
      (fun T _ ↦ hfin.mem_toFinset.mpr T.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun T hT ↦ ⟨⟨T, hfin.mem_toFinset.mp hT⟩, Finset.mem_univ _, rfl⟩) fun T _ ↦ ?_
    rw [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> simp

/-- Evaluation of `G.uniformSpanningTree` on any measurable set `A : Set (Set β)` when
`[Finite E(G)]`. -/
theorem uniformSpanningTree_apply_of_measurable (G : Graph α β) [Finite E(G)]
    {A : Set (Set β)} (hA : MeasurableSet A) :
    G.uniformSpanningTree A =
      ({T ∈ G.spanningTreeSets | T ∈ A}.ncard : ℝ≥0∞) / (G.spanningTreeCount : ℝ≥0∞) := by
  classical
  have hfin : G.spanningTreeSets.Finite := G.finite_spanningTreeSets
  let _ : Fintype G.spanningTreeSets := hfin.fintype
  rw [uniformSpanningTree_def, smul_apply, smul_eq_mul, coe_encard_eq_natCast_of_finite hfin,
    ← spanningTreeCount_def, Measure.sum_apply _ hA, tsum_fintype, div_eq_mul_inv, mul_comm]
  congr 1
  have hsub : {T ∈ G.spanningTreeSets | T ∈ A} =
      ((hfin.toFinset.filter fun T ↦ T ∈ A : Finset (Set β)) : Set (Set β)) := by
    ext T; simp
  rw [hsub, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_bij (fun (T : G.spanningTreeSets) _ ↦ T.1)
    (fun T _ ↦ hfin.mem_toFinset.mpr T.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun T hT ↦ ⟨⟨T, hfin.mem_toFinset.mp hT⟩, Finset.mem_univ _, rfl⟩) fun T _ ↦ ?_
  rw [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

/-- Real-valued probability of a measurable event `A : Set (Set β)` under `G.uniformSpanningTree`
when `[Finite E(G)]`. -/
theorem uniformSpanningTree_real_apply_of_measurable (G : Graph α β) [Finite E(G)]
    {A : Set (Set β)} (hA : MeasurableSet A) :
    G.uniformSpanningTree.real A =
      ({T ∈ G.spanningTreeSets | T ∈ A}.ncard : ℝ) / (G.spanningTreeCount : ℝ) := by
  rw [measureReal_def, G.uniformSpanningTree_apply_of_measurable hA, ENNReal.toReal_div]
  simp

/-- For a connected multigraph `G` with `[Finite E(G)]`, `G.uniformSpanningTree` is a probability
measure. -/
theorem Connected.isProbabilityMeasure_uniformSpanningTree {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) : IsProbabilityMeasure G.uniformSpanningTree := by
  refine ⟨?_⟩
  rw [G.uniformSpanningTree_apply_of_measurable MeasurableSet.univ]
  have hpos : (G.spanningTreeCount : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hG.spanningTreeCount_pos.ne'
  rw [show {T ∈ G.spanningTreeSets | T ∈ (Set.univ : Set (Set β))} = G.spanningTreeSets by
    ext T; simp, ← spanningTreeCount_def, ENNReal.div_self hpos (ENNReal.natCast_ne_top _)]

/-- Under `G.uniformSpanningTree`, the real-valued probability of `{T | e ∈ T}` equals
`G.spanningTreeProb e`. -/
theorem uniformSpanningTree_real_mem_eq_spanningTreeProb (G : Graph α β) [Finite E(G)] (e : β) :
    G.uniformSpanningTree.real {T : Set β | e ∈ T} = G.spanningTreeProb e := by
  rw [G.uniformSpanningTree_real_apply_of_measurable (measurableSet_mem_set e),
    spanningTreeProb_def]
  rfl

/-- Under `G.uniformSpanningTree`, the real-valued probability of `{T | e ∈ T ∧ f ∈ T}` equals
`G.spanningTreeJointProb e f`. -/
theorem uniformSpanningTree_real_mem_inter_eq_spanningTreeJointProb (G : Graph α β) [Finite E(G)]
    (e f : β) :
    G.uniformSpanningTree.real {T : Set β | e ∈ T ∧ f ∈ T} = G.spanningTreeJointProb e f := by
  have hm : MeasurableSet {T : Set β | e ∈ T ∧ f ∈ T} :=
    (measurableSet_mem_set e).inter (measurableSet_mem_set f)
  rw [G.uniformSpanningTree_real_apply_of_measurable hm, spanningTreeJointProb_def]
  rfl

/-- Expectation formula for any strongly measurable function `f : Set β → ℝ` against
`G.uniformSpanningTree` when `[Finite E(G)]`. -/
theorem integral_uniformSpanningTree (G : Graph α β) [Finite E(G)] {f : Set β → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ T, f T ∂G.uniformSpanningTree =
      (G.spanningTreeCount : ℝ)⁻¹ * ∑ T ∈ G.finite_spanningTreeSets.toFinset, f T := by
  have hfin : G.spanningTreeSets.Finite := G.finite_spanningTreeSets
  let _ : Fintype G.spanningTreeSets := hfin.fintype
  have hint : ∀ T : G.spanningTreeSets, Integrable f (Measure.dirac T.1) := fun T ↦
    ⟨hf.aestronglyMeasurable, by simp [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]⟩
  rw [uniformSpanningTree_def, integral_smul_measure, coe_encard_eq_natCast_of_finite hfin,
    ← spanningTreeCount_def, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    Measure.sum_fintype, integral_finsetSum_measure (fun T _ ↦ hint T)]
  congr 1
  simp_rw [integral_dirac' f _ hf]
  exact Finset.sum_bij (fun (T : G.spanningTreeSets) _ ↦ T.1)
    (fun T _ ↦ hfin.mem_toFinset.mpr T.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun T hT ↦ ⟨⟨T, hfin.mem_toFinset.mp hT⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

/-- Almost-everywhere transfer from `G.spanningTreeSets` to `G.uniformSpanningTree` for any
measurable predicate `p : Set β → Prop`, without requiring `[Countable β]`. -/
theorem ae_uniformSpanningTree_of_measurableSet (G : Graph α β) {p : Set β → Prop}
    (hp_meas : MeasurableSet {T | p T}) (hp : ∀ T ∈ G.spanningTreeSets, p T) :
    ∀ᵐ T ∂G.uniformSpanningTree, p T := by
  classical
  rw [ae_iff, uniformSpanningTree_def]
  change ((G.spanningTreeSets.encard : ℝ≥0∞)⁻¹ •
    Measure.sum fun T : G.spanningTreeSets ↦ Measure.dirac T.1) {T | p T}ᶜ = 0
  rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hp_meas.compl]
  have h0 : ∑' T : G.spanningTreeSets, Measure.dirac T.1 {T | p T}ᶜ = 0 := by
    refine tsum_eq_zero_iff.mpr fun T ↦ ?_
    rw [Measure.dirac_apply' _ hp_meas.compl, Set.indicator_apply, Pi.one_apply]
    simp [hp T.1 T.2]
  rw [h0, mul_zero]

/-- Almost every spanning tree drawn from `G.uniformSpanningTree` satisfies
`∑ e : E(G), ({T | e.1 ∈ T}.indicator 1 T) = V(G).ncard - 1`. -/
theorem ae_sum_indicator_uniformSpanningTree (G : Graph α β) [Finite V(G)] [Fintype ↑E(G)] :
    ∀ᵐ T ∂G.uniformSpanningTree,
      ∑ e : ↑E(G), ({T : Set β | e.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T) =
        ((V(G).ncard - 1 : ℕ) : ℝ) := by
  have : Finite E(G) := Finite.of_fintype _
  let sumFn : Set β → ℝ :=
    fun T ↦ ∑ e : ↑E(G), ({T : Set β | e.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T)
  have hsum_meas : Measurable sumFn :=
    Finset.measurable_sum Finset.univ fun e _ ↦
      measurable_const.indicator (measurableSet_mem_set e.1)
  have hp_meas : MeasurableSet {T : Set β | sumFn T = ((V(G).ncard - 1 : ℕ) : ℝ)} :=
    hsum_meas (measurableSet_singleton _)
  refine G.ae_uniformSpanningTree_of_measurableSet hp_meas fun T hT ↦ ?_
  classical
  have hT' := G.mem_spanningTreeSets_iff_connected_and_ncard.mp hT
  have hT_sub : T ⊆ E(G) := hT'.1
  have hT_card : T.ncard + 1 = V(G).ncard := hT'.2.2
  have hEfin := Set.toFinite E(G)
  have hmem_iff : ∀ e : β, e ∈ hEfin.toFinset ↔ e ∈ E(G) := fun e ↦ hEfin.mem_toFinset
  have hsum_eq : sumFn T = (T.ncard : ℝ) := by
    have hite : sumFn T = ∑ e : ↑E(G), (if e.1 ∈ T then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun e _ ↦ by simp [Set.indicator_apply]
    rw [hite, ← Finset.sum_subtype hEfin.toFinset hmem_iff (fun e ↦ if e ∈ T then (1 : ℝ) else 0),
      Finset.sum_boole, Nat.cast_inj]
    have hinter : (hEfin.toFinset.filter (· ∈ T) : Set β) = T := by
      ext e; simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨And.right, fun he ↦ ⟨hT_sub he, he⟩⟩
    rw [← Set.ncard_coe_finset, hinter]
  exact hsum_eq.trans (by exact_mod_cast (show T.ncard = V(G).ncard - 1 by omega))

end UniformSpanningTree

end Graph

/-! ### 2. Simple-Graph to Multigraph Bridge and Complete-Graph Marginals -/

namespace SimpleGraph

section Bridge

variable {V : Type*}

/-- Restricting `Graph.ofSimpleGraph G` to the edge set of a subgraph `H ≤ G` recovers
`Graph.ofSimpleGraph H`. -/
theorem ofSimpleGraph_restrict_eq {G H : SimpleGraph V} (hHG : H ≤ G) :
    (Graph.ofSimpleGraph G).restrict H.edgeSet = Graph.ofSimpleGraph H :=
  Graph.ext (by simp) fun _ _ _ ↦ by
    simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink]
    exact ⟨fun ⟨heH, hxy, _⟩ ↦ ⟨hxy, heH⟩, fun ⟨hxy, heH⟩ ↦ ⟨heH, hxy, edgeSet_mono hHG heH⟩⟩

/-- Vertex reachability in `Graph.ofSimpleGraph G` coincides with reachability in `G`. -/
theorem ofSimpleGraph_reachable_iff {G : SimpleGraph V} {x y : V} :
    (Graph.ofSimpleGraph G).Reachable x y ↔ G.Reachable x y := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons _ he _ ih => exact ((Graph.ofSimpleGraph_adj_iff _ _).mp ⟨_, he⟩).reachable.trans ih
  · obtain ⟨w⟩ := hr
    induction w with
    | nil => exact Graph.Reachable.refl (by simp)
    | cons hab _ ih =>
      exact ((Graph.ofSimpleGraph_adj_iff _ _).mpr hab).choose_spec.reachable.trans ih

/-- Connectedness of `Graph.ofSimpleGraph G` coincides with connectedness of `G`. -/
theorem ofSimpleGraph_connected_iff {G : SimpleGraph V} :
    (Graph.ofSimpleGraph G).Connected ↔ G.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨fun ⟨⟨v₀, _⟩, hr⟩ ↦ ?_, fun hG ↦ ?_⟩
  · have : Nonempty V := ⟨v₀⟩
    exact SimpleGraph.Connected.mk fun x y ↦
      ofSimpleGraph_reachable_iff.mp (hr (Set.mem_univ _) (Set.mem_univ _))
  · obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨⟨v₀, by simp⟩, fun _ _ _ _ ↦ ofSimpleGraph_reachable_iff.mpr (hG.preconnected _ _)⟩

/-- For any finite simple graph `G`, `SimpleGraph.edgeSet` maps `G.spanningTrees` bijectively
onto `(Graph.ofSimpleGraph G).spanningTreeSets`. -/
theorem ofSimpleGraph_spanningTreeSets_iff [Fintype V] {G : SimpleGraph V} {S : Set (Sym2 V)} :
    S ∈ (Graph.ofSimpleGraph G).spanningTreeSets ↔ ∃ T ∈ G.spanningTrees, T.edgeSet = S := by
  have hcardV : V(Graph.ofSimpleGraph G).ncard = Fintype.card V := by
    rw [Graph.vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_eq_fintype_card]
  have : Finite V(Graph.ofSimpleGraph G) := Set.toFinite _
  have : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  rw [Graph.mem_spanningTreeSets_iff_connected_and_ncard, Graph.edgeSet_ofSimpleGraph, hcardV]
  refine ⟨fun ⟨hSG, hconn, hcard⟩ ↦ ?_, fun ⟨T, hT, hTS⟩ ↦ ?_⟩
  · let T : SimpleGraph V := SimpleGraph.fromEdgeSet S
    have hTS : T.edgeSet = S := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e; exact ⟨And.left, fun heS ↦ ⟨heS, G.not_isDiag_of_mem_edgeSet (hSG heS)⟩⟩
    have hTG : T ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp (hTS.symm ▸ hSG)
    exact ⟨T, mem_spanningTrees_iff.mpr ⟨hTG, SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨ofSimpleGraph_connected_iff.mp (by rwa [← ofSimpleGraph_restrict_eq hTG, hTS]),
        by rwa [hTS, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]⟩⟩, hTS⟩
  · obtain ⟨hTG, hTtree⟩ := mem_spanningTrees_iff.mp hT; subst hTS
    rw [ofSimpleGraph_restrict_eq hTG, ofSimpleGraph_connected_iff]
    exact ⟨edgeSet_mono hTG, hTtree.connected,
      by simpa [Nat.card_eq_fintype_card] using hTtree.ncard_edgeSet_add_one⟩

/-- The spanning-tree count of `G : SimpleGraph V` equals
`(Graph.ofSimpleGraph G).spanningTreeCount`. -/
theorem spanningTrees_card_eq_ofSimpleGraph [Fintype V] (G : SimpleGraph V) :
    G.spanningTrees.card = (Graph.ofSimpleGraph G).spanningTreeCount := by
  rw [Graph.spanningTreeCount_def, ← Set.ncard_coe_finset]
  have himg : SimpleGraph.edgeSet '' (G.spanningTrees : Set (SimpleGraph V)) =
      (Graph.ofSimpleGraph G).spanningTreeSets := by
    ext S
    rw [Set.mem_image, ofSimpleGraph_spanningTreeSets_iff]
    simp only [Finset.mem_coe]
  rw [← himg, Set.ncard_def, Set.ncard_def, edgeSet_injective.encard_image]

/-- Pushing forward `G.uniformSpanningTree` along `SimpleGraph.edgeSet` recovers
`(Graph.ofSimpleGraph G).uniformSpanningTree`. -/
theorem map_uniformSpanningTree_edgeSet [Fintype V] (G : SimpleGraph V) :
    G.uniformSpanningTree.map SimpleGraph.edgeSet =
      (Graph.ofSimpleGraph G).uniformSpanningTree := by
  have : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  ext A hA
  rw [Measure.map_apply measurable_edgeSet hA,
    (Graph.ofSimpleGraph G).uniformSpanningTree_apply_of_measurable hA,
    uniformSpanningTree_def, uniformOn, cond_apply G.spanningTrees.finite_toSet.measurableSet,
    Measure.count_apply G.spanningTrees.finite_toSet.measurableSet,
    Measure.count_apply (G.spanningTrees.finite_toSet.inter_of_left _).measurableSet,
    ← Set.Finite.cast_ncard_eq G.spanningTrees.finite_toSet,
    ← Set.Finite.cast_ncard_eq (G.spanningTrees.finite_toSet.inter_of_left _),
    Set.ncard_coe_finset, spanningTrees_card_eq_ofSimpleGraph, div_eq_mul_inv, mul_comm]
  congr 2
  have himg : SimpleGraph.edgeSet ''
      ((G.spanningTrees : Set (SimpleGraph V)) ∩ SimpleGraph.edgeSet ⁻¹' A) =
      {S ∈ (Graph.ofSimpleGraph G).spanningTreeSets | S ∈ A} := by
    ext S; simp only [Set.mem_image, Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage,
      Set.mem_ofPred_eq, ofSimpleGraph_spanningTreeSets_iff]
    constructor
    · rintro ⟨T, ⟨hT, hTA⟩, rfl⟩; exact ⟨⟨T, hT, rfl⟩, hTA⟩
    · rintro ⟨⟨T, hT, rfl⟩, hTA⟩; exact ⟨T, ⟨hT, hTA⟩, rfl⟩
  rw [← himg]
  exact congrArg Nat.cast (edgeSet_injective.injOn.ncard_image).symm

/-- Pushing forward `(Graph.ofSimpleGraph G).uniformSpanningTree` along `SimpleGraph.fromEdgeSet`
recovers `G.uniformSpanningTree`. -/
theorem map_ofSimpleGraph_uniformSpanningTree_fromEdgeSet [Fintype V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).uniformSpanningTree.map SimpleGraph.fromEdgeSet =
      G.uniformSpanningTree := by
  rw [← map_uniformSpanningTree_edgeSet G,
    Measure.map_map measurable_fromEdgeSet measurable_edgeSet]
  have hcomp : SimpleGraph.fromEdgeSet ∘ (SimpleGraph.edgeSet : SimpleGraph V → Set (Sym2 V)) =
      id := funext SimpleGraph.fromEdgeSet_edgeSet
  rw [hcomp, Measure.map_id]

/-- Exact equality between simple-graph `wustEdgeProb` (with unit weights) and multigraph
`spanningTreeProb` on `Graph.ofSimpleGraph G`. -/
theorem wustEdgeProb_one_eq_spanningTreeProb [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    G.wustEdgeProb (fun _ ↦ 1) e = (Graph.ofSimpleGraph G).spanningTreeProb e := by
  have : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  rw [← uniformSpanningTree_real_mem_edgeSet_eq_wustEdgeProb,
    ← (Graph.ofSimpleGraph G).uniformSpanningTree_real_mem_eq_spanningTreeProb,
    ← map_uniformSpanningTree_edgeSet G, measureReal_def, measureReal_def,
    Measure.map_apply measurable_edgeSet (measurableSet_mem_set e)]
  rfl

/-- Kirchhoff's identity for unit-weighted simple graphs expressed in terms of
`SimpleGraph.effectiveResistance 1`. -/
theorem wustEdgeProb_one_eq_effectiveResistance [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (huv : G.Adj u v) :
    G.wustEdgeProb (fun _ ↦ 1) s(u, v) = G.effectiveResistance 1 u v := by
  let _ : MeasurableSpace V := ⊤
  rw [wustEdgeProb_eq_mul_effectiveResistance hG (fun _ _ ↦ one_pos) huv, one_mul,
    weightedConductance_one, G.effectiveResistance_unitConductance huv.ne huv.reachable]

/-- Multigraph `spanningTreeProb` on `Graph.ofSimpleGraph G` equals `G.effectiveResistance 1`. -/
theorem spanningTreeProb_ofSimpleGraph_eq_effectiveResistance [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (huv : G.Adj u v) :
    (Graph.ofSimpleGraph G).spanningTreeProb s(u, v) = G.effectiveResistance 1 u v := by
  rw [← wustEdgeProb_one_eq_spanningTreeProb, wustEdgeProb_one_eq_effectiveResistance hG huv]

/-- Under `G.uniformSpanningTree`, the marginal probability that a random spanning tree contains
edge `s(u, v)` equals `G.effectiveResistance 1 u v`. -/
theorem uniformSpanningTree_real_mem_edgeSet_eq_effectiveResistance [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (huv : G.Adj u v) :
    G.uniformSpanningTree.real {T : SimpleGraph V | s(u, v) ∈ T.edgeSet} =
      G.effectiveResistance 1 u v := by
  rw [uniformSpanningTree_real_mem_edgeSet_eq_wustEdgeProb,
    wustEdgeProb_one_eq_effectiveResistance hG huv]

/-- Marginal edge-inclusion probability in a uniform spanning tree of `K_n` equals `2 / n` for
any distinct vertices `i ≠ j : Fin n`. -/
theorem wustEdgeProb_top {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (⊤ : SimpleGraph (Fin n)).wustEdgeProb (fun _ ↦ 1) s(i, j) = 2 / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨i⟩
  rw [wustEdgeProb_one_eq_effectiveResistance connected_top hij, effectiveResistance_top hij]

/-- Multigraph `spanningTreeProb` on `Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))` equals
`2 / n` for distinct `i ≠ j`. -/
theorem spanningTreeProb_ofSimpleGraph_top {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).spanningTreeProb s(i, j) = 2 / (n : ℝ) := by
  rw [← wustEdgeProb_one_eq_spanningTreeProb, wustEdgeProb_top hij]

/-- Under `(⊤ : SimpleGraph (Fin n)).uniformSpanningTree`, every edge `s(i, j)` (`i ≠ j`) is
included with probability `2 / n`. -/
theorem uniformSpanningTree_top_real_mem_edgeSet {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (⊤ : SimpleGraph (Fin n)).uniformSpanningTree.real {T | s(i, j) ∈ T.edgeSet} =
      2 / (n : ℝ) := by
  rw [uniformSpanningTree_real_mem_edgeSet_eq_wustEdgeProb, wustEdgeProb_top hij]

end Bridge

end SimpleGraph

/-! ### 3. Deletion--Contraction Conditioning and Hereditary Pairwise Negative Correlation -/

namespace Graph

section ConditioningAndHCNC

variable {α : Type u} {β : Type v}

private lemma finite_edgeSet_deleteEdges' (G : Graph α β) [Finite E(G)] (D : Set β) :
    Finite E(G.deleteEdges D) := by
  rw [edgeSet_deleteEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype

private lemma finite_edgeSet_contractEdges' (G : Graph α β) [Finite E(G)] (C : Set β) :
    Finite E(G.contractEdges C) := by
  rw [edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype

private lemma finite_vertexSet_contractEdges' (G : Graph α β) [Finite V(G)] (C : Set β) :
    Finite V(G.contractEdges C) := by
  rw [vertexSet_contractEdges]; exact ((Set.toFinite V(G)).image _).to_subtype

/-- Spanning-tree edge sets of `G.deleteEdges D` are the spanning-tree edge sets of `G`
disjoint from `D`. -/
theorem spanningTreeSets_deleteEdges (G : Graph α β) (D : Set β) :
    (G.deleteEdges D).spanningTreeSets = {T ∈ G.spanningTreeSets | Disjoint T D} := by
  ext T
  simp only [mem_spanningTreeSets_iff, isSpanningTree_def, edgeSet_deleteEdges,
    Set.subset_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hTE, hTD⟩, ⟨⟨_, hV⟩, htree⟩⟩ ↦ ⟨⟨hTE, ⟨⟨G.restrict_le, hV⟩, ?_⟩⟩, hTD⟩,
    fun ⟨⟨hTE, ⟨⟨_, hV⟩, htree⟩⟩, hTD⟩ ↦ ⟨⟨hTE, hTD⟩, ⟨⟨(G.deleteEdges D).restrict_le, hV⟩, ?_⟩⟩⟩
  · rwa [show G.restrict T = (G.deleteEdges D).restrict T from Graph.ext rfl fun e u v ↦ by
      simp only [restrict_isLink, deleteEdges_isLink]
      exact ⟨fun ⟨heT, hlk⟩ ↦ ⟨heT, hlk, Set.disjoint_left.mp hTD heT⟩,
        fun ⟨heT, hlk, _⟩ ↦ ⟨heT, hlk⟩⟩]
  · rwa [show (G.deleteEdges D).restrict T = G.restrict T from Graph.ext rfl fun e u v ↦ by
      simp only [restrict_isLink, deleteEdges_isLink]
      exact ⟨fun ⟨heT, hlk, _⟩ ↦ ⟨heT, hlk⟩,
        fun ⟨heT, hlk⟩ ↦ ⟨heT, hlk, Set.disjoint_left.mp hTD heT⟩⟩]

/-- Spanning-tree edge sets of `G.contractEdges C` when `C` is contained in some spanning tree of
the connected multigraph `G`. -/
theorem mem_spanningTreeSets_contractEdges_iff {G : Graph α β} (hG : G.Connected) {C : Set β}
    (hC : ∃ T₀ ∈ G.spanningTreeSets, C ⊆ T₀) {S : Set β} :
    S ∈ (G.contractEdges C).spanningTreeSets ↔ Disjoint S C ∧ S ∪ C ∈ G.spanningTreeSets := by
  obtain ⟨T₀, hT₀, hCT₀⟩ := hC
  have hT₀_base : G.cycleMatroid.IsBase T₀ := hG.mem_spanningTreeSets_iff_isBase.mp hT₀
  have hC_ind : G.cycleMatroid.Indep C := hT₀_base.indep.subset hCT₀
  have hcon : (G.contractEdges C).Connected := (G.contractEdges_connected_iff C).mpr hG
  rw [hcon.mem_spanningTreeSets_iff_isBase, G.cycleMatroid_contractEdges,
    hC_ind.contract_isBase_iff, hG.mem_spanningTreeSets_iff_isBase, and_comm]

/-- Spanning-tree edge sets of `(G.deleteEdges D).contractEdges C` for disjoint `D, C : Set β`
when some spanning tree `T₀` of `G` avoids `D` and contains `C`. -/
theorem mem_spanningTreeSets_deleteEdges_contractEdges_iff {G : Graph α β} {D C : Set β}
    (hDC : Disjoint D C) (hT₀ : ∃ T₀ ∈ G.spanningTreeSets, Disjoint T₀ D ∧ C ⊆ T₀)
    {S : Set β} :
    S ∈ ((G.deleteEdges D).contractEdges C).spanningTreeSets ↔
      Disjoint S D ∧ Disjoint S C ∧ S ∪ C ∈ G.spanningTreeSets := by
  obtain ⟨T₀, hT₀_st, hT₀_D, hT₀_C⟩ := hT₀
  have hT₀_del : T₀ ∈ (G.deleteEdges D).spanningTreeSets := by
    rw [spanningTreeSets_deleteEdges]; exact ⟨hT₀_st, hT₀_D⟩
  have hdel_conn : (G.deleteEdges D).Connected :=
    (mem_spanningTreeSets_iff.mp hT₀_del).2.connected
  rw [mem_spanningTreeSets_contractEdges_iff hdel_conn ⟨T₀, hT₀_del, hT₀_C⟩,
    spanningTreeSets_deleteEdges]
  simp only [Set.mem_ofPred_eq, Set.disjoint_union_left, hDC.symm, and_true]
  tauto

private lemma measurable_sdiff_const {γ : Type*} (C : Set γ) :
    Measurable (fun T : Set γ ↦ T \ C) := by
  refine measurable_set_iff.mpr fun a ↦ ?_
  by_cases ha : a ∈ C
  · simp [ha, measurable_const]
  · simp only [Set.mem_sdiff, ha, not_false_eq_true, and_true]
    exact measurable_set_mem a

private lemma measurableSet_disjoint_and_subset {γ : Type*} {D C : Set γ}
    (hD : D.Finite) (hC : C.Finite) :
    MeasurableSet {T : Set γ | Disjoint T D ∧ C ⊆ T} := by
  have heq : {T : Set γ | Disjoint T D ∧ C ⊆ T} =
      (⋂ d ∈ D, {T : Set γ | d ∉ T}) ∩ (⋂ c ∈ C, {T : Set γ | c ∈ T}) := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.disjoint_right,
      Set.subset_def]
  rw [heq]
  exact (MeasurableSet.biInter hD.countable fun d _ ↦ (measurableSet_mem_set d).compl).inter
    (MeasurableSet.biInter hC.countable fun c _ ↦ measurableSet_mem_set c)

/-- Conditioning `G.uniformSpanningTree` on avoiding `D` and containing `C`, then removing `C`
via `T ↦ T \ C`, produces the uniform spanning tree measure of the minor
`(G.deleteEdges D).contractEdges C`. -/
theorem cond_uniformSpanningTree_map_sdiff (G : Graph α β) [Finite E(G)] {D C : Set β}
    (hD : D.Finite) (hC : C.Finite) (hDC : Disjoint D C)
    (hpos : G.uniformSpanningTree {T : Set β | Disjoint T D ∧ C ⊆ T} ≠ 0) :
    (G.uniformSpanningTree[|{T : Set β | Disjoint T D ∧ C ⊆ T}]).map (· \ C) =
      ((G.deleteEdges D).contractEdges C).uniformSpanningTree := by
  let Econd : Set (Set β) := {T : Set β | Disjoint T D ∧ C ⊆ T}
  have hEcond_meas : MeasurableSet Econd := measurableSet_disjoint_and_subset hD hC
  have hEcond_ne : (G.spanningTreeSets ∩ Econd).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : G.uniformSpanningTree Econd = 0 := by
      rw [G.uniformSpanningTree_apply_of_measurable hEcond_meas]
      have hfilt : {T ∈ G.spanningTreeSets | T ∈ Econd} = ∅ := hemp
      rw [hfilt, Set.ncard_empty, Nat.cast_zero, ENNReal.zero_div]
    exact hpos h0
  obtain ⟨T₀, hT₀_st, hT₀_D, hT₀_C⟩ := hEcond_ne
  let G' := (G.deleteEdges D).contractEdges C
  have := G.finite_edgeSet_deleteEdges' D
  have := (G.deleteEdges D).finite_edgeSet_contractEdges' C
  have hfin_G' : G'.spanningTreeSets.Finite := G'.finite_spanningTreeSets
  have hfin_cond : (G.spanningTreeSets ∩ Econd).Finite :=
    G.finite_spanningTreeSets.subset Set.inter_subset_left
  have hbij : Set.BijOn (fun T : Set β ↦ T \ C) (G.spanningTreeSets ∩ Econd)
      G'.spanningTreeSets := by
    refine ⟨fun T ⟨hT_st, hT_D, hT_C⟩ ↦ ?_, fun T₁ ⟨_, _, hT₁_C⟩ T₂ ⟨_, _, hT₂_C⟩ h ↦ ?_,
      fun S hS ↦ ?_⟩
    · rw [mem_spanningTreeSets_deleteEdges_contractEdges_iff hDC ⟨T₀, hT₀_st, hT₀_D, hT₀_C⟩]
      refine ⟨hT_D.mono_left Set.sdiff_subset, disjoint_sdiff_self_left, ?_⟩
      rwa [Set.sdiff_union_of_subset hT_C]
    · rw [← Set.sdiff_union_of_subset hT₁_C, ← Set.sdiff_union_of_subset hT₂_C]
      exact congrArg (· ∪ C) h
    · rw [mem_spanningTreeSets_deleteEdges_contractEdges_iff hDC ⟨T₀, hT₀_st, hT₀_D, hT₀_C⟩] at hS
      refine ⟨S ∪ C, ⟨hS.2.2, ?_, Set.subset_union_right⟩, ?_⟩
      · exact Set.disjoint_union_left.mpr ⟨hS.1, hDC.symm⟩
      · ext x
        simp only [Set.mem_sdiff, Set.mem_union]
        exact ⟨fun ⟨hx, hxC⟩ ↦ hx.resolve_right hxC,
          fun hx ↦ ⟨Or.inl hx, Set.disjoint_left.mp hS.2.1 hx⟩⟩
  have hcard_eq : (G.spanningTreeSets ∩ Econd).ncard = G'.spanningTreeCount := by
    rw [spanningTreeCount_def, ← hbij.image_eq]
    exact (hbij.injOn.ncard_image).symm
  ext A hA
  rw [Measure.map_apply (measurable_sdiff_const C) hA, cond_apply hEcond_meas,
    G.uniformSpanningTree_apply_of_measurable hEcond_meas,
    G.uniformSpanningTree_apply_of_measurable
      (hEcond_meas.inter ((measurable_sdiff_const C) hA)),
    G'.uniformSpanningTree_apply_of_measurable hA]
  have hG_pos : G.spanningTreeCount ≠ 0 :=
    ((Set.ncard_pos G.finite_spanningTreeSets).mpr ⟨T₀, hT₀_st⟩).ne'
  have hG_ne_top : (G.spanningTreeCount : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hG_ne_zero : (G.spanningTreeCount : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos
  have hinter_eq : {T ∈ G.spanningTreeSets | T ∈ Econd ∩ (fun T ↦ T \ C) ⁻¹' A} =
      (G.spanningTreeSets ∩ Econd) ∩ (fun T ↦ T \ C) ⁻¹' A := by
    ext T; simp [and_assoc]
  have himg_A : (fun T : Set β ↦ T \ C) '' ((G.spanningTreeSets ∩ Econd) ∩
      (fun T ↦ T \ C) ⁻¹' A) = {S ∈ G'.spanningTreeSets | S ∈ A} := by
    ext S
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨T, ⟨⟨hT_st, hT_E⟩, hTA⟩, rfl⟩
      exact ⟨hbij.mapsTo ⟨hT_st, hT_E⟩, hTA⟩
    · rintro ⟨hS_st, hSA⟩
      obtain ⟨T, hT_mem, rfl⟩ := hbij.surjOn hS_st
      exact ⟨T, ⟨hT_mem, hSA⟩, rfl⟩
  have hnum_eq : {T ∈ G.spanningTreeSets | T ∈ Econd ∩ (fun T ↦ T \ C) ⁻¹' A}.ncard =
      {S ∈ G'.spanningTreeSets | S ∈ A}.ncard := by
    rw [hinter_eq, ← himg_A]
    exact (hbij.injOn.mono Set.inter_subset_left).ncard_image.symm
  have hcond_eq : {T ∈ G.spanningTreeSets | T ∈ Econd}.ncard = G'.spanningTreeCount := by
    exact hcard_eq
  rw [hcond_eq, hnum_eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by
      rw [← hcard_eq]
      exact (Set.ncard_pos hfin_cond).mpr ⟨T₀, hT₀_st, hT₀_D, hT₀_C⟩ |>.ne')))
      (Or.inl (ENNReal.natCast_ne_top _)),
    inv_inv, mul_assoc, mul_left_comm (G.spanningTreeCount : ℝ≥0∞),
    ENNReal.mul_inv_cancel hG_ne_zero hG_ne_top, mul_one, mul_comm]

/-- Covariance of two edge indicators under `G.uniformSpanningTree` equals
`G.spanningTreeJointProb e f - G.spanningTreeProb e * G.spanningTreeProb f`. -/
theorem covariance_uniformSpanningTree_eq (G : Graph α β) [Finite E(G)] (hG : G.Connected)
    (e f : β) :
    cov[{T : Set β | e ∈ T}.indicator (fun _ ↦ (1 : ℝ)),
        {T : Set β | f ∈ T}.indicator (fun _ ↦ (1 : ℝ)); G.uniformSpanningTree] =
      G.spanningTreeJointProb e f - G.spanningTreeProb e * G.spanningTreeProb f := by
  have := hG.isProbabilityMeasure_uniformSpanningTree
  let Xe : Set β → ℝ := {T : Set β | e ∈ T}.indicator (fun _ ↦ (1 : ℝ))
  let Xf : Set β → ℝ := {T : Set β | f ∈ T}.indicator (fun _ ↦ (1 : ℝ))
  have hXe_meas : Measurable Xe := measurable_const.indicator (measurableSet_mem_set e)
  have hXf_meas : Measurable Xf := measurable_const.indicator (measurableSet_mem_set f)
  have hXe2 : MemLp Xe 2 G.uniformSpanningTree :=
    MemLp.of_bound hXe_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun T ↦ by
      classical dsimp only [Xe]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hXf2 : MemLp Xf 2 G.uniformSpanningTree :=
    MemLp.of_bound hXf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun T ↦ by
      classical dsimp only [Xf]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  rw [covariance_eq_sub hXe2 hXf2]
  have hprod_eq : Xe * Xf = {T : Set β | e ∈ T ∧ f ∈ T}.indicator (fun _ ↦ (1 : ℝ)) := by
    classical
    ext T; simp only [Pi.mul_apply, Xe, Xf, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  have hm_inter : MeasurableSet {T : Set β | e ∈ T ∧ f ∈ T} :=
    (measurableSet_mem_set e).inter (measurableSet_mem_set f)
  rw [hprod_eq, integral_indicator_const _ hm_inter,
    integral_indicator_const _ (measurableSet_mem_set e),
    integral_indicator_const _ (measurableSet_mem_set f),
    smul_eq_mul, mul_one, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
    G.uniformSpanningTree_real_mem_inter_eq_spanningTreeJointProb e f,
    G.uniformSpanningTree_real_mem_eq_spanningTreeProb e,
    G.uniformSpanningTree_real_mem_eq_spanningTreeProb f]

private lemma covariance_eq_zero_of_ae_eq_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {c : ℝ}
    (hX : X =ᵐ[μ] fun _ ↦ c) : cov[X, Y; μ] = 0 := by
  rw [covariance]
  have hconst : μ[X] = c := by
    rw [integral_congr_ae hX, integral_const, probReal_univ, one_smul]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hX] with ω hω
  simp [hω, hconst]

/-- **Hereditary pairwise negative correlation (`h-CNC`) for multigraph uniform spanning trees**:
conditioning `G.uniformSpanningTree` on any event fixing `S₀` absent and `S₁` present leaves every
pair of distinct edges `e ≠ f` nonpositively correlated. -/
theorem covariance_cond_uniformSpanningTree_nonpos (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) {S₀ S₁ : Finset ↑E(G)} (hS : Disjoint S₀ S₁) {e f : ↑E(G)} (hef : e ≠ f) :
    cov[{T : Set β | e.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)),
        {T : Set β | f.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ));
        G.uniformSpanningTree[|
          (⋂ i ∈ S₀, {T : Set β | ({T : Set β | i.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T) = 0}) ∩
          (⋂ i ∈ S₁, {T : Set β | ({T : Set β | i.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T) = 1})]] ≤
      0 := by
  classical
  let D : Set β := (S₀.image Subtype.val : Set β)
  let C : Set β := (S₁.image Subtype.val : Set β)
  have hDfin : D.Finite := Finset.finite_toSet _
  have hCfin : C.Finite := Finset.finite_toSet _
  have hDC : Disjoint D C := by
    simp only [D, C, Set.disjoint_left, Finset.mem_coe, Finset.mem_image]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
    have hij' : j = i := Subtype.ext hij
    exact Finset.disjoint_left.mp hS hi (hij' ▸ hj)
  let Econd : Set (Set β) :=
    (⋂ i ∈ S₀, {T : Set β | ({T : Set β | i.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T) = 0}) ∩
    (⋂ i ∈ S₁, {T : Set β | ({T : Set β | i.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T) = 1})
  have hEcond_eq : Econd = {T : Set β | Disjoint T D ∧ C ⊆ T} := by
    ext T
    simp only [Econd, D, C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.indicator_apply, Set.disjoint_left, Set.subset_def, Finset.mem_coe,
      Finset.mem_image]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun x hxT ⟨i, hi, hix⟩ ↦ ?_, fun x ⟨i, hi, hix⟩ ↦ ?_⟩
      · have hval := h0 i hi; simp [hix ▸ hxT] at hval
      · have hval := h1 i hi; by_contra hxT; simp [hix ▸ hxT] at hval
    · rintro ⟨h0, h1⟩
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hnot : i.1 ∉ T := fun hx ↦ h0 hx ⟨i, hi, rfl⟩
        simp [hnot]
      · have hmem : i.1 ∈ T := h1 i.1 ⟨i, hi, rfl⟩
        simp [hmem]
  have hEcond_meas : MeasurableSet Econd := by
    rw [hEcond_eq]; exact measurableSet_disjoint_and_subset hDfin hCfin
  by_cases hpos : G.uniformSpanningTree Econd = 0
  · rw [cond_eq_zero_of_meas_eq_zero hpos, covariance_zero_measure]
  · have := hG.isProbabilityMeasure_uniformSpanningTree
    have : IsProbabilityMeasure (G.uniformSpanningTree[|Econd]) := cond_isProbabilityMeasure hpos
    by_cases heS₀ : e ∈ S₀
    · refine (covariance_eq_zero_of_ae_eq_const (c := 0) ?_).le
      filter_upwards [ae_cond_mem hEcond_meas] with T hT
      have hmem := hT.1; simp only [Set.mem_iInter] at hmem
      exact hmem e heS₀
    · by_cases heS₁ : e ∈ S₁
      · refine (covariance_eq_zero_of_ae_eq_const (c := 1) ?_).le
        filter_upwards [ae_cond_mem hEcond_meas] with T hT
        have hmem := hT.2; simp only [Set.mem_iInter] at hmem
        exact hmem e heS₁
      · by_cases hfS₀ : f ∈ S₀
        · rw [covariance_comm]
          refine (covariance_eq_zero_of_ae_eq_const (c := 0) ?_).le
          filter_upwards [ae_cond_mem hEcond_meas] with T hT
          have hmem := hT.1; simp only [Set.mem_iInter] at hmem
          exact hmem f hfS₀
        · by_cases hfS₁ : f ∈ S₁
          · rw [covariance_comm]
            refine (covariance_eq_zero_of_ae_eq_const (c := 1) ?_).le
            filter_upwards [ae_cond_mem hEcond_meas] with T hT
            have hmem := hT.2; simp only [Set.mem_iInter] at hmem
            exact hmem f hfS₁
          · have heD : e.1 ∉ D := by
              simp only [D, Finset.mem_coe, Finset.mem_image]
              rintro ⟨i, hi, hie⟩
              exact heS₀ (Subtype.ext hie ▸ hi)
            have heC : e.1 ∉ C := by
              simp only [C, Finset.mem_coe, Finset.mem_image]
              rintro ⟨i, hi, hie⟩
              exact heS₁ (Subtype.ext hie ▸ hi)
            have hfD : f.1 ∉ D := by
              simp only [D, Finset.mem_coe, Finset.mem_image]
              rintro ⟨i, hi, hfe⟩
              exact hfS₀ (Subtype.ext hfe ▸ hi)
            have hfC : f.1 ∉ C := by
              simp only [C, Finset.mem_coe, Finset.mem_image]
              rintro ⟨i, hi, hfe⟩
              exact hfS₁ (Subtype.ext hfe ▸ hi)
            have hEcond_ne :
                (G.spanningTreeSets ∩ {T : Set β | Disjoint T D ∧ C ⊆ T}).Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              apply hpos
              rw [hEcond_eq, G.uniformSpanningTree_apply_of_measurable (hEcond_eq ▸ hEcond_meas)]
              have hfilt : {T ∈ G.spanningTreeSets | T ∈ {T : Set β | Disjoint T D ∧ C ⊆ T}} =
                  ∅ := hemp
              rw [hfilt, Set.ncard_empty, Nat.cast_zero, ENNReal.zero_div]
            obtain ⟨T₀, hT₀_st, hT₀_D, hT₀_C⟩ := hEcond_ne
            let G' := (G.deleteEdges D).contractEdges C
            have : Finite V(G.deleteEdges D) := by rw [vertexSet_deleteEdges]; infer_instance
            have : Finite V(G') := (G.deleteEdges D).finite_vertexSet_contractEdges' C
            have := G.finite_edgeSet_deleteEdges' D
            have : Finite E(G') := (G.deleteEdges D).finite_edgeSet_contractEdges' C
            have hG'_conn : G'.Connected := by
              have hT₀_del : T₀ ∈ (G.deleteEdges D).spanningTreeSets := by
                rw [spanningTreeSets_deleteEdges]; exact ⟨hT₀_st, hT₀_D⟩
              exact (G.deleteEdges D).contractEdges_connected_iff C |>.mpr
                (mem_spanningTreeSets_iff.mp hT₀_del).2.connected
            have hmap : (G.uniformSpanningTree[|Econd]).map (· \ C) = G'.uniformSpanningTree := by
              rw [hEcond_eq]
              exact G.cond_uniformSpanningTree_map_sdiff hDfin hCfin hDC (hEcond_eq ▸ hpos)
            let Xe : Set β → ℝ := {T : Set β | e.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ))
            let Xf : Set β → ℝ := {T : Set β | f.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ))
            have hXe_meas : Measurable Xe := measurable_const.indicator (measurableSet_mem_set e.1)
            have hXf_meas : Measurable Xf := measurable_const.indicator (measurableSet_mem_set f.1)
            have hcov_map : cov[Xe, Xf; G'.uniformSpanningTree] =
                cov[fun T ↦ Xe (T \ C), fun T ↦ Xf (T \ C); G.uniformSpanningTree[|Econd]] := by
              rw [← hmap]
              exact covariance_map_fun hXe_meas.aestronglyMeasurable hXf_meas.aestronglyMeasurable
                (measurable_sdiff_const C).aemeasurable
            have hXe_sdiff : (fun T : Set β ↦ Xe (T \ C)) = Xe := by
              ext T; simp [Xe, Set.indicator_apply, heC]
            have hXf_sdiff : (fun T : Set β ↦ Xf (T \ C)) = Xf := by
              ext T; simp [Xf, Set.indicator_apply, hfC]
            rw [hXe_sdiff, hXf_sdiff] at hcov_map
            rw [← hcov_map, G'.covariance_uniformSpanningTree_eq hG'_conn e.1 f.1, sub_nonpos]
            have he' : e.1 ∈ E(G') := by
              rw [edgeSet_contractEdges, edgeSet_deleteEdges]; exact ⟨⟨e.2, heD⟩, heC⟩
            have hf' : f.1 ∈ E(G') := by
              rw [edgeSet_contractEdges, edgeSet_deleteEdges]; exact ⟨⟨f.2, hfD⟩, hfC⟩
            exact G'.spanningTree_negative_correlation hG'_conn he' hf'
              (fun h ↦ hef (Subtype.ext h))

/-- **Feder--Mihail negative association of multigraph uniform spanning trees**: for every
finite multigraph `G : Graph α β`, the edge-inclusion indicators `T ↦ 1_{e ∈ T}` (`e : E(G)`)
are negatively associated under `G.uniformSpanningTree`. -/
theorem isNegAssociated_edgeIndicator_uniformSpanningTree (G : Graph α β)
    [Finite V(G)] [Finite E(G)] :
    ProbabilityTheory.IsNegAssociated
      (fun (e : ↑E(G)) ↦ {T : Set β | e.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)))
      G.uniformSpanningTree := by
  let _ : Fintype ↑E(G) := Set.Finite.fintype (Set.toFinite E(G))
  by_cases hG : G.Connected
  · have := hG.isProbabilityMeasure_uniformSpanningTree
    refine ProbabilityTheory.isNegAssociated_of_isCondNegCorr
      (fun e ↦ (measurable_const.indicator (measurableSet_mem_set e.1)).aemeasurable)
      (fun e ↦ Filter.Eventually.of_forall fun T ↦ by
        classical rw [Set.indicator_apply]; split_ifs <;> simp)
      ⟨((V(G).ncard - 1 : ℕ) : ℝ), G.ae_sum_indicator_uniformSpanningTree⟩ ?_
    rw [ProbabilityTheory.isCondNegCorr_iff]
    intro S₀ S₁ hS _ e f _ _ _ _ hef
    rw [ProbabilityTheory.binaryCondEvent_def]
    exact G.covariance_cond_uniformSpanningTree_nonpos hG hS hef
  · rw [G.uniformSpanningTree_eq_zero_of_not_connected hG]
    exact ProbabilityTheory.isNegAssociated_zero_measure _

end ConditioningAndHCNC

end Graph

namespace SimpleGraph

section ConditioningAndHCNC

variable {V : Type*} [Fintype V]

/-- **Hereditary pairwise negative correlation (`h-CNC`) for simple-graph uniform spanning
trees**: conditioning `G.uniformSpanningTree` on any event fixing `S₀` absent and `S₁` present
leaves every pair of distinct edges `e ≠ f` nonpositively correlated. -/
theorem covariance_cond_uniformSpanningTree_nonpos (G : SimpleGraph V) (hG : G.Connected)
    {S₀ S₁ : Finset ↑G.edgeSet} (hS : Disjoint S₀ S₁) {e f : ↑G.edgeSet} (hef : e ≠ f) :
    cov[{T : SimpleGraph V | e.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)),
        {T : SimpleGraph V | f.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ));
        G.uniformSpanningTree[|
          (⋂ i ∈ S₀,
            {T : SimpleGraph V |
              ({T : SimpleGraph V | i.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) T) = 0}) ∩
          (⋂ i ∈ S₁,
            {T : SimpleGraph V |
              ({T : SimpleGraph V | i.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) T) = 1})]] ≤
      0 := by
  classical
  let H := Graph.ofSimpleGraph G
  have : Finite V(H) := Set.toFinite _
  have : Finite E(H) := Set.toFinite _
  have hHconn : H.Connected := ofSimpleGraph_connected_iff.mpr hG
  let φ : ↑G.edgeSet ≃ ↑E(H) := Equiv.subtypeEquivRight fun _ ↦ by simp [H]
  let S₀' : Finset ↑E(H) := S₀.map φ.toEmbedding
  let S₁' : Finset ↑E(H) := S₁.map φ.toEmbedding
  have hS' : Disjoint S₀' S₁' := (Finset.disjoint_map φ.toEmbedding).mpr hS
  have hef' : φ e ≠ φ f := fun h ↦ hef (φ.injective h)
  let EcondG : Set (SimpleGraph V) :=
    (⋂ i ∈ S₀,
      {T : SimpleGraph V |
        ({T : SimpleGraph V | i.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) T) = 0}) ∩
    (⋂ i ∈ S₁,
      {T : SimpleGraph V |
        ({T : SimpleGraph V | i.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) T) = 1})
  let EcondH : Set (Set (Sym2 V)) :=
    (⋂ i ∈ S₀',
      {T : Set (Sym2 V) | ({T : Set (Sym2 V) | i.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T) = 0}) ∩
    (⋂ i ∈ S₁',
      {T : Set (Sym2 V) | ({T : Set (Sym2 V) | i.1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T) = 1})
  have hpre : SimpleGraph.edgeSet ⁻¹' EcondH = EcondG := by
    ext T
    simp only [EcondG, EcondH, S₀', S₁', Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.indicator_apply, Finset.mem_map, Equiv.coe_toEmbedding,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine and_congr (forall₂_congr fun a _ ↦ ?_) (forall₂_congr fun a _ ↦ ?_)
    · split_ifs <;> simp_all [φ]
    · split_ifs <;> simp_all [φ]
  have hEcondH_meas : MeasurableSet EcondH := by
    refine (MeasurableSet.biInter S₀'.finite_toSet.countable fun i _ ↦ ?_).inter
      (MeasurableSet.biInter S₁'.finite_toSet.countable fun i _ ↦ ?_)
    · exact (measurable_const.indicator (measurableSet_mem_set i.1))
        (measurableSet_singleton 0)
    · exact (measurable_const.indicator (measurableSet_mem_set i.1))
        (measurableSet_singleton 1)
  have hmap_cond :
      (G.uniformSpanningTree[|EcondG]).map SimpleGraph.edgeSet =
        H.uniformSpanningTree[|EcondH] := by
    rw [← hpre, ← map_uniformSpanningTree_edgeSet G]
    exact ProbabilityTheory.map_cond_preimage (μ := G.uniformSpanningTree) measurable_edgeSet
      one_ne_zero ENNReal.one_ne_top
      (fun A _ ↦ by rw [Measure.map_apply measurable_edgeSet ‹_›, one_mul]) hEcondH_meas
  have hXe_meas : Measurable ({T : Set (Sym2 V) | (φ e).1 ∈ T}.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_mem_set (φ e).1)
  have hXf_meas : Measurable ({T : Set (Sym2 V) | (φ f).1 ∈ T}.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_mem_set (φ f).1)
  have hcov_eq := covariance_map_fun (μ := G.uniformSpanningTree[|EcondG])
    hXe_meas.aestronglyMeasurable hXf_meas.aestronglyMeasurable measurable_edgeSet.aemeasurable
  rw [hmap_cond] at hcov_eq
  have hlhs :
      cov[{T : Set (Sym2 V) | (φ e).1 ∈ T}.indicator (fun _ ↦ (1 : ℝ)),
          {T : Set (Sym2 V) | (φ f).1 ∈ T}.indicator (fun _ ↦ (1 : ℝ));
          H.uniformSpanningTree[|EcondH]] =
        cov[{T : SimpleGraph V | e.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)),
          {T : SimpleGraph V | f.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ));
          G.uniformSpanningTree[|EcondG]] := by
    convert hcov_eq using 2 <;> ext T <;> simp [Set.indicator_apply, φ]
  rw [← hlhs]
  exact H.covariance_cond_uniformSpanningTree_nonpos hHconn hS' hef'

/-- **Feder--Mihail negative association of simple-graph uniform spanning trees**: for every
finite simple graph `G : SimpleGraph V`, the edge-inclusion indicators `T ↦ 1_{e ∈ T.edgeSet}`
(`e : G.edgeSet`) are negatively associated under `G.uniformSpanningTree`. -/
theorem isNegAssociated_edgeIndicator_uniformSpanningTree (G : SimpleGraph V) :
    ProbabilityTheory.IsNegAssociated
      (fun (e : ↑G.edgeSet) ↦ {T : SimpleGraph V | e.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)))
      G.uniformSpanningTree := by
  let _ : Fintype ↑G.edgeSet := Set.Finite.fintype (Set.toFinite G.edgeSet)
  by_cases hG : G.Connected
  · have := hG.isProbabilityMeasure_uniformSpanningTree
    have hmeas : ∀ e : ↑G.edgeSet,
        Measurable ({T : SimpleGraph V | e.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ))) := fun e ↦
      measurable_const.indicator (measurable_edgeSet (measurableSet_mem_set e.1))
    refine ProbabilityTheory.isNegAssociated_of_isCondNegCorr
      (fun e ↦ (hmeas e).aemeasurable)
      (fun e ↦ Filter.Eventually.of_forall fun T ↦ by
        classical rw [Set.indicator_apply]; split_ifs <;> simp)
      ⟨((Fintype.card V - 1 : ℕ) : ℝ), G.ae_sum_indicator_uniformSpanningTree⟩ ?_
    rw [ProbabilityTheory.isCondNegCorr_iff]
    intro S₀ S₁ hS _ e f _ _ _ _ hef
    rw [ProbabilityTheory.binaryCondEvent_def]
    exact G.covariance_cond_uniformSpanningTree_nonpos hG hS hef
  · rw [G.uniformSpanningTree_eq_zero_of_not_connected hG]
    exact ProbabilityTheory.isNegAssociated_zero_measure _

end ConditioningAndHCNC

end SimpleGraph

/-! ### 4. Nontrivial and Negative Witnesses -/

section Witnesses

/-- Concrete witness on the 2-edge digon `Graph.banana false true Set.univ`: `uniformSpanningTree`
is a probability measure, each edge has inclusion probability `1 / 2`, the two distinct edges have
strictly negative covariance `-1 / 4 < 0`, and almost every tree has `1` edge. -/
theorem Graph.uniformSpanningTree_banana_witness :
    let G : Graph Bool Bool := Graph.banana false true Set.univ
    IsProbabilityMeasure G.uniformSpanningTree ∧
      G.uniformSpanningTree.real {T : Set Bool | false ∈ T} = 1 / 2 ∧
      cov[{T : Set Bool | false ∈ T}.indicator (fun _ ↦ (1 : ℝ)),
          {T : Set Bool | true ∈ T}.indicator (fun _ ↦ (1 : ℝ)); G.uniformSpanningTree] = -1 / 4 ∧
      (∀ᵐ T ∂G.uniformSpanningTree,
        ∑ e : Bool, ({T : Set Bool | e ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T) = 1) := by
  intro G
  classical
  have hconn : G.Connected :=
    Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana (Set.univ_nonempty (α := Bool)))
  have hprob : IsProbabilityMeasure G.uniformSpanningTree :=
    hconn.isProbabilityMeasure_uniformSpanningTree
  have hneg := Graph.spanningTree_strict_negative_correlation_banana Bool.false_ne_true
  obtain ⟨hcnt, -, -, hlt⟩ := hneg
  have hst : G.spanningTreeSets = {{false}, {true}} := by
    have hV : V(G) = {false, true} := by ext x; simp [G]
    have hVfin : Finite V(G) := by rw [hV]; exact Set.toFinite _
    have hVcard : V(G).ncard = 2 := by rw [hV, Set.ncard_pair Bool.false_ne_true]
    ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
      cases e <;> [exact Or.inl rfl; exact Or.inr rfl]
    · have htr : ∀ c : Bool, G.restrict {c} = Graph.banana false true {c} :=
        fun c ↦ by ext <;> simp [G]
      rcases h with rfl | rfl <;> exact ⟨by simp [G],
        by rw [htr]; exact (Graph.isTree_banana_singleton Bool.false_ne_true _).connected,
        by rw [Set.ncard_singleton, hVcard]⟩
  have hp : ∀ c : Bool, G.spanningTreeProb c = 1 / 2 := fun c ↦ by
    have hfilt : {T ∈ G.spanningTreeSets | c ∈ T} = {{c}} := by
      ext T; rw [hst]; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases c <;> constructor
      · rintro ⟨rfl | rfl, h⟩ <;> [rfl; simp at h]
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      · rintro ⟨rfl | rfl, h⟩ <;> [simp at h; rfl]
      · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
    rw [Graph.spanningTreeProb_def, hfilt, Set.ncard_singleton, hcnt]; norm_num
  have hj : G.spanningTreeJointProb false true = 0 := by
    have hemp : {T ∈ G.spanningTreeSets | false ∈ T ∧ true ∈ T} = ∅ := by
      ext T; rw [hst]; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, h1, h2⟩ <;> simp at h1 h2
    rw [Graph.spanningTreeJointProb_def, hemp, Set.ncard_empty, Nat.cast_zero, zero_div]
  refine ⟨hprob, ?_, ?_, ?_⟩
  · rw [G.uniformSpanningTree_real_mem_eq_spanningTreeProb, hp false]
  · rw [G.covariance_uniformSpanningTree_eq hconn false true, hj, hp false, hp true]; norm_num
  · have hae := G.ae_sum_indicator_uniformSpanningTree
    have hVcard : V(G).ncard = 2 := by
      rw [show V(G) = {false, true} from by ext x; simp [G], Set.ncard_pair Bool.false_ne_true]
    let hequiv : ↑E(G) ≃ Bool :=
      { toFun := Subtype.val
        invFun := fun b ↦ ⟨b, by simp [G]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    filter_upwards [hae] with T hT
    rw [← Equiv.sum_comp hequiv
      (fun b : Bool ↦ {T : Set Bool | b ∈ T}.indicator (fun _ ↦ (1 : ℝ)) T)]
    simpa [hequiv, hVcard] using hT

/-- Concrete witness on `K_3 = (⊤ : SimpleGraph (Fin 3))`: `uniformSpanningTree` is a probability
measure, each edge has inclusion probability `2 / 3`, distinct edges `(0, 1)` and `(0, 2)` have
strictly negative covariance `-1 / 9 < 0`, and almost every spanning tree has `2` edges. -/
theorem SimpleGraph.uniformSpanningTree_top_fin_three_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    IsProbabilityMeasure G.uniformSpanningTree ∧
      G.uniformSpanningTree.real {T : SimpleGraph (Fin 3) | s(0, 1) ∈ T.edgeSet} = 2 / 3 ∧
      cov[{T : SimpleGraph (Fin 3) | s(0, 1) ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)),
          {T : SimpleGraph (Fin 3) | s(0, 2) ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ));
          G.uniformSpanningTree] = -1 / 9 ∧
      (∀ᵐ T ∂G.uniformSpanningTree,
        ∑ e : ↑G.edgeSet,
          ({T : SimpleGraph (Fin 3) | e.1 ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) T) = 2) := by
  intro G
  have hprob : IsProbabilityMeasure G.uniformSpanningTree :=
    connected_top.isProbabilityMeasure_uniformSpanningTree
  have hm01 : G.uniformSpanningTree.real {T | s(0, 1) ∈ T.edgeSet} = 2 / 3 := by
    simpa [G] using uniformSpanningTree_top_real_mem_edgeSet (n := 3) (i := 0) (j := 1) (by decide)
  have hm02 : G.uniformSpanningTree.real {T | s(0, 2) ∈ T.edgeSet} = 2 / 3 := by
    simpa [G] using uniformSpanningTree_top_real_mem_edgeSet (n := 3) (i := 0) (j := 2) (by decide)
  have hj0102 : G.uniformSpanningTree.real {T | s(0, 1) ∈ T.edgeSet ∧ s(0, 2) ∈ T.edgeSet} =
      1 / 3 := by
    let P : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2)}
    have hP_tree : P ∈ G.spanningTrees := by
      rw [mem_spanningTrees_iff]
      refine ⟨le_top, isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩⟩
      · refine Connected.mk fun x y ↦ ?_
        have h01 : P.Adj 0 1 := by simp [P]
        have h02 : P.Adj 0 2 := by simp [P]
        fin_cases x <;> fin_cases y <;>
          first
          | exact Reachable.rfl
          | exact h01.reachable
          | exact h02.reachable
          | exact h01.symm.reachable
          | exact h02.symm.reachable
          | exact h01.symm.reachable.trans h02.reachable
          | exact h02.symm.reachable.trans h01.reachable
      · have hPE : P.edgeSet = {s(0, 1), s(0, 2)} := by
          rw [edgeSet_fromEdgeSet]
          ext e; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨And.left, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> simp⟩⟩
        rw [hPE, Nat.card_coe_set_eq, Set.ncard_pair (by decide), Nat.card_eq_fintype_card,
          Fintype.card_fin]
    have hfilt : {T ∈ (G.spanningTrees : Set (SimpleGraph (Fin 3))) |
        s(0, 1) ∈ T.edgeSet ∧ s(0, 2) ∈ T.edgeSet} = {P} := by
      ext T
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hT, h1, h2⟩
        have hTtree := (mem_spanningTrees_iff.mp hT).2
        have hcard : T.edgeSet.ncard = 2 := by
          have := hTtree.ncard_edgeSet_add_one
          rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
          omega
        have hsub : {s(0, 1), s(0, 2)} ⊆ T.edgeSet := Set.pair_subset h1 h2
        have hPE : P.edgeSet = {s(0, 1), s(0, 2)} := by
          rw [edgeSet_fromEdgeSet]
          ext e; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨And.left, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> simp⟩⟩
        have heq : T.edgeSet = P.edgeSet := by
          rw [hPE]
          exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair (by decide), hcard])
            (Set.toFinite _)).symm
        exact edgeSet_injective heq
      · rintro rfl
        refine ⟨hP_tree, ?_, ?_⟩ <;> simp [P]
    rw [G.uniformSpanningTree_real_mem_inter_edgeSet, hfilt, Set.ncard_singleton,
      spanningTrees_top_fin_three_card]; norm_num
  let X1 : SimpleGraph (Fin 3) → ℝ :=
    {T : SimpleGraph (Fin 3) | s(0, 1) ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ))
  let X2 : SimpleGraph (Fin 3) → ℝ :=
    {T : SimpleGraph (Fin 3) | s(0, 2) ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ))
  have hX1_mem : MemLp X1 2 G.uniformSpanningTree :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun T ↦ by
        classical dsimp only [X1]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hX2_mem : MemLp X2 2 G.uniformSpanningTree :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun T ↦ by
        classical dsimp only [X2]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hcov : cov[X1, X2; G.uniformSpanningTree] = -1 / 9 := by
    rw [covariance_eq_sub hX1_mem hX2_mem]
    have h12_ind : X1 * X2 =
        {T | s(0, 1) ∈ T.edgeSet ∧ s(0, 2) ∈ T.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) := by
      classical
      ext T; simp only [Pi.mul_apply, X1, X2, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp_all
    rw [h12_ind, integral_indicator_const _ (Set.toFinite _).measurableSet,
      integral_indicator_const _ (Set.toFinite _).measurableSet,
      integral_indicator_const _ (Set.toFinite _).measurableSet,
      smul_eq_mul, mul_one, smul_eq_mul, mul_one, smul_eq_mul, mul_one, hj0102, hm01, hm02]
    norm_num
  refine ⟨hprob, hm01, hcov, ?_⟩
  filter_upwards [G.ae_sum_indicator_uniformSpanningTree] with T hT
  convert hT
  norm_num

/-- Negative witness: the disconnected graph `⊥ : SimpleGraph (Fin 2)` has zero uniform spanning
tree measure (not a probability measure). -/
theorem SimpleGraph.uniformSpanningTree_bot_fin_two_eq_zero :
    (⊥ : SimpleGraph (Fin 2)).uniformSpanningTree = 0 :=
  uniformSpanningTree_eq_zero_of_not_connected fun h ↦ by
    obtain ⟨p⟩ := h.preconnected 0 1
    cases p with | cons hadj _ => exact hadj

end Witnesses
