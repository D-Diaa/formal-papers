module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.CircularConvolution
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interaction Networks on Attributed Directed Multigraphs

This module formalizes Interaction Networks (Battaglia et al., 2016) with layer normalization
(Ba, Kiros, and Hinton, 2016) over universe-polymorphic attributed directed multigraphs:

- **Attributed directed multigraphs and aggregation (`AttributedDigraph`, `incomingEdges`,
  `sumEdgeAggregation`, `inLayer`)**: directed multigraphs `(V, E, r, s)` with node features in
  `ℝ^{dN}` and edge features in `ℝ^{dE}`, incoming-edge partition and cardinality laws, sum
  aggregation `∑_{k : r(k) = i} e'_k`, global message conservation, and `inLayer`.
- **Layer-normalization positivity and MLP-Norm blocks (`layerNormVec_pos_of_sqrt_lt`,
  `MLPNormBlock`, `LayerTuple`)**: strict coordinatewise positivity of `NeuralNetwork.layerNormVec`
  under `0 < d`, `0 < ε`, `0 < γ_i`, and `γ_i * √d ≤ β_i`, and rectified MLPs followed by
  affine layer normalization (`MLPNormBlock.ofLayers`, `MLPNormBlock.single`).
- **Interaction layers, chains, networks, and readouts (`InteractionLayer`, `InteractionChain`,
  `finalReadoutLayer`, `InteractionNetwork`, `scalarNodeReadout`)**: relational edge-update and
  object node-update blocks on `(e_k, x_{r(k)}, x_{s(k)})` and `(ē_i, x_i)`, heterogeneous layer
  chains, scalar affine readouts, and exact graph-isomorphism equivariance.
- **Readout positivity and non-vacuity (`InteractionNetwork.HasPositiveNodeReadout`,
  `InteractionNetwork.scalarNodeReadout_pos_of_hasPositiveNodeReadout`,
  `exists_nontrivial_interactionNetwork`)**: parameter-level sufficient conditions for strictly
  positive scalar node readouts, instantiated on a `2`-node, `2`-edge attributed digraph.

All results are proved under standard Lean axioms.

## Main declarations

- `NeuralNetwork.AttributedDigraph`, `NeuralNetwork.incomingEdges`,
  `NeuralNetwork.sum_incomingEdges_card`, `NeuralNetwork.sumEdgeAggregation`,
  `NeuralNetwork.sum_sumEdgeAggregation`, `NeuralNetwork.inLayer`,
  `NeuralNetwork.layerNormVec_pos_of_sqrt_lt`, `NeuralNetwork.LayerTuple`,
  `NeuralNetwork.ANNChain.ofLayerTuple`, `NeuralNetwork.MLPNormBlock`,
  `NeuralNetwork.MLPNormBlock.eval`, `NeuralNetwork.MLPNormBlock.eval_pos_of_sqrt_lt`,
  `NeuralNetwork.MLPNormBlock.ofLayers`, `NeuralNetwork.MLPNormBlock.single`.
- `NeuralNetwork.InteractionLayer`, `NeuralNetwork.InteractionLayer.eval`,
  `NeuralNetwork.InteractionChain`, `NeuralNetwork.InteractionChain.length`,
  `NeuralNetwork.InteractionChain.eval`, `NeuralNetwork.InteractionChain.append`,
  `NeuralNetwork.InteractionChain.eval_append`, `NeuralNetwork.InteractionChain.ofHomogeneous`,
  `NeuralNetwork.finalReadoutLayer`, `NeuralNetwork.InteractionNetwork`,
  `NeuralNetwork.InteractionNetwork.eval`, `NeuralNetwork.InteractionNetwork.depth`,
  `NeuralNetwork.scalarNodeReadout`.
- `NeuralNetwork.inLayer_iso_equivariant`,
  `NeuralNetwork.InteractionNetwork.scalarNodeReadout_iso_invariant`,
  `NeuralNetwork.InteractionLayer.HasPositiveNodeOutput`,
  `NeuralNetwork.InteractionChain.HasPositiveNodeOutput`,
  `NeuralNetwork.InteractionNetwork.HasPositiveNodeReadout`,
  `NeuralNetwork.InteractionNetwork.scalarNodeReadout_pos_of_hasPositiveNodeReadout`,
  `NeuralNetwork.exists_nontrivial_interactionNetwork`.
-/

public section
namespace NeuralNetwork
universe u v

/-! ### Attributed Directed Multigraphs and Incoming-Edge Aggregation -/
section AttributedDigraph

/-- Directed multigraph with vertex type `V`, directed edge type `E`, node feature vectors in
`ℝ^{dN}`, edge feature vectors in `ℝ^{dE}`, and explicit receiver and source incidence maps. -/
@[ext]
structure AttributedDigraph (V : Type u) (E : Type v) (dN dE : ℕ) where
  /-- Node feature vector `x_v ∈ ℝ^{dN}` attached to each vertex `v : V`. -/
  nodeFeat : V → Fin dN → ℝ
  /-- Edge feature vector `e_k ∈ ℝ^{dE}` attached to each directed edge `k : E`. -/
  edgeFeat : E → Fin dE → ℝ
  /-- Receiver (target) vertex `r(k) ∈ V` of each directed edge `k : E`. -/
  receiver : E → V
  /-- Source (sender) vertex `s(k) ∈ V` of each directed edge `k : E`. -/
  source : E → V

section
variable {V : Type u} {E : Type v} [DecidableEq V] [Fintype E]

/-- Finite set of directed edges `k : E` whose receiver vertex `r k` equals `i`. -/
def incomingEdges (r : E → V) (i : V) : Finset E := Finset.univ.filter (fun k ↦ r k = i)

/-- Definitional expansion of `NeuralNetwork.incomingEdges`. -/
lemma incomingEdges_def (r : E → V) (i : V) :
    incomingEdges r i = Finset.univ.filter (fun k ↦ r k = i) := by rfl

@[simp, grind =]
lemma mem_incomingEdges_iff {r : E → V} {i : V} {k : E} : k ∈ incomingEdges r i ↔ r k = i := by
  simp [incomingEdges_def]

/-- Incoming edge sets of distinct receiver vertices are disjoint. -/
lemma incomingEdges_disjoint (r : E → V) {i j : V} (hij : i ≠ j) :
    Disjoint (incomingEdges r i) (incomingEdges r j) := by
  rw [Finset.disjoint_left]
  intro k hki hkj
  rw [mem_incomingEdges_iff] at hki hkj
  exact hij (hki.symm.trans hkj)

/-- The incoming edge sets across all vertices partition the finite edge set `E`. -/
theorem biUnion_incomingEdges [Fintype V] [DecidableEq E] (r : E → V) :
    Finset.univ.biUnion (incomingEdges r) = Finset.univ := by ext k; simp

/-- The sum of incoming edge counts across all vertices `i : V` equals `Fintype.card E`. -/
theorem sum_incomingEdges_card [Fintype V] (r : E → V) :
    ∑ i : V, (incomingEdges r i).card = Fintype.card E := by
  simp only [incomingEdges_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Coordinatewise sum aggregation `∑_{k : r(k) = i} e'_k` of edge features over all edges
incoming to vertex `i`. -/
def sumEdgeAggregation {dE' : ℕ} (r : E → V) (e' : E → Fin dE' → ℝ) (i : V) : Fin dE' → ℝ :=
  ∑ k ∈ incomingEdges r i, e' k

/-- Definitional expansion of `NeuralNetwork.sumEdgeAggregation`. -/
lemma sumEdgeAggregation_def {dE' : ℕ} (r : E → V) (e' : E → Fin dE' → ℝ) (i : V) :
    sumEdgeAggregation r e' i = ∑ k ∈ incomingEdges r i, e' k := by rfl

@[simp, grind =]
lemma sumEdgeAggregation_apply {dE' : ℕ} (r : E → V) (e' : E → Fin dE' → ℝ)
    (i : V) (a : Fin dE') :
    sumEdgeAggregation r e' i a = ∑ k ∈ incomingEdges r i, e' k a := by
  rw [sumEdgeAggregation_def, Finset.sum_apply]

/-- Total aggregated edge messages across all receiver vertices equal the total edge feature sum
over all directed edges. -/
theorem sum_sumEdgeAggregation [Fintype V] {dE' : ℕ} (r : E → V) (e' : E → Fin dE' → ℝ) :
    ∑ i : V, sumEdgeAggregation r e' i = ∑ k : E, e' k := by
  ext a
  simp only [Finset.sum_apply, sumEdgeAggregation_apply, incomingEdges_def, Finset.sum_filter]
  rw [Finset.sum_comm]; simp

section InLayer
variable {dN dE dN' dE' : ℕ}
  (ηE : (Fin dE → ℝ) → (Fin dN → ℝ) → (Fin dN → ℝ) → (Fin dE' → ℝ))
  (ηN : (Fin dE' → ℝ) → (Fin dN → ℝ) → (Fin dN' → ℝ))
  (G : AttributedDigraph V E dN dE)

/-- General Interaction Network message-passing operator (Battaglia et al., 2016): updates each
edge feature via `ηE e_k x_{r(k)} x_{s(k)}`, aggregates incoming updated edge features at each
vertex by summation, and updates each node feature via `ηN ē_i x_i`, preserving `(receiver,
source)`. -/
def inLayer : AttributedDigraph V E dN' dE' where
  nodeFeat v :=
    let e' : E → Fin dE' → ℝ :=
      fun k ↦ ηE (G.edgeFeat k) (G.nodeFeat (G.receiver k)) (G.nodeFeat (G.source k))
    ηN (sumEdgeAggregation G.receiver e' v) (G.nodeFeat v)
  edgeFeat k := ηE (G.edgeFeat k) (G.nodeFeat (G.receiver k)) (G.nodeFeat (G.source k))
  receiver := G.receiver
  source := G.source

@[simp, grind =]
lemma inLayer_nodeFeat (v : V) :
    (inLayer ηE ηN G).nodeFeat v =
      ηN (sumEdgeAggregation G.receiver
        (fun k ↦ ηE (G.edgeFeat k) (G.nodeFeat (G.receiver k)) (G.nodeFeat (G.source k))) v)
        (G.nodeFeat v) := by rfl

@[simp, grind =]
lemma inLayer_edgeFeat (k : E) :
    (inLayer ηE ηN G).edgeFeat k =
      ηE (G.edgeFeat k) (G.nodeFeat (G.receiver k)) (G.nodeFeat (G.source k)) := by rfl

@[simp, grind =] lemma inLayer_receiver : (inLayer ηE ηN G).receiver = G.receiver := by rfl

@[simp, grind =] lemma inLayer_source : (inLayer ηE ηN G).source = G.source := by rfl

end InLayer
end
end AttributedDigraph

/-! ### Layer-Normalization Positivity and MLP-Norm Blocks -/

section MLPNorm

/-- Strict coordinatewise positivity of `NeuralNetwork.layerNormVec` (Ba, Kiros, and Hinton, 2016)
at index `i` whenever `0 < d`, `0 < ε`, `0 < γ i`, and `γ i * √d ≤ β i`, uniformly across all
input vectors `x : EuclideanSpace ℝ (Fin d)`. -/
theorem layerNormVec_pos_of_sqrt_lt {d : ℕ} (hd : 0 < d) {γ β : Fin d → ℝ} {ε : ℝ}
    (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) {i : Fin d}
    (hγ : 0 < γ i) (hβ : γ i * Real.sqrt d ≤ β i) :
    0 < layerNormVec ε γ β x i := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hvar_add_pos : 0 < seqSampleVar x + ε := add_pos_of_nonneg_of_pos (seqSampleVar_nonneg x) hε
  have hsqrt_pos : 0 < Real.sqrt (seqSampleVar x + ε) := Real.sqrt_pos.mpr hvar_add_pos
  have hsum_eq : ∑ j : Fin d, (x j - seqSampleMean x) ^ 2 = (d : ℝ) * seqSampleVar x := by
    rw [seqSampleVar_def, mul_div_cancel₀ _ hd_pos.ne']
  have hterm_le : (x i - seqSampleMean x) ^ 2 ≤ (d : ℝ) * seqSampleVar x := by
    rw [← hsum_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - seqSampleMean x)) (Finset.mem_univ i)
  have hsq_lt : (x i - seqSampleMean x) ^ 2 < (d : ℝ) * (seqSampleVar x + ε) :=
    lt_of_le_of_lt hterm_le (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hε) hd_pos)
  have habs_lt : |x i - seqSampleMean x| < Real.sqrt d * Real.sqrt (seqSampleVar x + ε) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hdiv_gt : -Real.sqrt d < (x i - seqSampleMean x) / Real.sqrt (seqSampleVar x + ε) := by
    rw [lt_div_iff₀ hsqrt_pos]
    linarith [neg_le_abs (x i - seqSampleMean x)]
  have hmul_gt : -(γ i * Real.sqrt d) <
      γ i * ((x i - seqSampleMean x) / Real.sqrt (seqSampleVar x + ε)) := by
    have := mul_lt_mul_of_pos_left hdiv_gt hγ; linarith
  rw [layerNormVec_apply]; linarith

/-- Dependent right-associated tuple of dimension-compatible affine layers mapping `ℝ^{dIn}`
through hidden dimensions `hiddenDims` to `ℝ^{dOut}`. -/
@[expose] def LayerTuple : ℕ → List ℕ → ℕ → Type
  | dIn, [], dOut => AffineLayer dIn dOut
  | dIn, d :: ds, dOut => AffineLayer dIn d × LayerTuple d ds dOut

/-- Construct an `ANNChain dIn dOut` from a compatible `LayerTuple`. -/
def ANNChain.ofLayerTuple : {dIn : ℕ} → (hiddenDims : List ℕ) → {dOut : ℕ} →
    LayerTuple dIn hiddenDims dOut → ANNChain dIn dOut
  | _, [], _, L => .single L
  | _, _ :: ds, _, (L, rest) => .cons L (ofLayerTuple ds rest)

@[simp, grind =]
lemma ANNChain.length_ofLayerTuple {dIn : ℕ} (hiddenDims : List ℕ) {dOut : ℕ}
    (layers : LayerTuple dIn hiddenDims dOut) :
    (ANNChain.ofLayerTuple hiddenDims layers).length = hiddenDims.length + 1 := by
  induction hiddenDims generalizing dIn with
  | nil => rfl
  | cons d ds ih => rcases layers with ⟨L, rest⟩; simp [ANNChain.ofLayerTuple, ih]

/-- Multi-layer perceptron block with rectified linear (`relu`) activations after every affine
layer (both hidden layers and the final affine layer) followed by affine layer normalization
(`layerNormVec`). -/
@[ext]
structure MLPNormBlock (dIn dOut : ℕ) where
  /-- Feedforward chain of affine layers mapping `ℝ^{dIn}` to `ℝ^{dOut}`. -/
  chain : ANNChain dIn dOut
  /-- Post-MLP layer-normalization gain parameters `γ ∈ ℝ^{dOut}`. -/
  gain : Fin dOut → ℝ
  /-- Post-MLP layer-normalization bias parameters `β ∈ ℝ^{dOut}`. -/
  bias : Fin dOut → ℝ

namespace MLPNormBlock

/-- Evaluate an `MLPNormBlock` with stabilizer `eps` by applying `B.chain.realize relu`, a
terminal coordinatewise `relu` (`multidimAct relu`), and then `layerNormVec eps B.gain B.bias`. -/
noncomputable def eval {dIn dOut : ℕ} (B : MLPNormBlock dIn dOut) (eps : ℝ)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  (layerNormVec eps B.gain B.bias
    (WithLp.toLp 2 (multidimAct relu (B.chain.realize relu x)))).ofLp

/-- Definitional expansion of `NeuralNetwork.MLPNormBlock.eval`. -/
lemma eval_def {dIn dOut : ℕ} (B : MLPNormBlock dIn dOut) (eps : ℝ) (x : Fin dIn → ℝ) :
    B.eval eps x =
      (layerNormVec eps B.gain B.bias
        (WithLp.toLp 2 (multidimAct relu (B.chain.realize relu x)))).ofLp := by rfl

@[simp, grind =] lemma eval_apply {dIn dOut : ℕ} (B : MLPNormBlock dIn dOut) (eps : ℝ)
    (x : Fin dIn → ℝ) (i : Fin dOut) :
    B.eval eps x i =
      layerNormVec eps B.gain B.bias
        (WithLp.toLp 2 (multidimAct relu (B.chain.realize relu x))) i := by rfl

/-- Every output coordinate `i` of `B.eval eps x` is strictly positive whenever `0 < dOut`,
`0 < eps`, `0 < B.gain i`, and `B.gain i * √dOut ≤ B.bias i`. -/
theorem eval_pos_of_sqrt_lt {dIn dOut : ℕ} (hd : 0 < dOut) (B : MLPNormBlock dIn dOut)
    {eps : ℝ} (heps : 0 < eps) (x : Fin dIn → ℝ) {i : Fin dOut}
    (hγ : 0 < B.gain i) (hβ : B.gain i * Real.sqrt dOut ≤ B.bias i) :
    0 < B.eval eps x i :=
  layerNormVec_pos_of_sqrt_lt hd heps
    (WithLp.toLp 2 (multidimAct relu (B.chain.realize relu x))) hγ hβ

/-- Construct a single-layer `MLPNormBlock` from an affine layer and layer-normalization gain and
bias vectors. -/
def single {dIn dOut : ℕ} (layer : AffineLayer dIn dOut) (gain bias : Fin dOut → ℝ) :
    MLPNormBlock dIn dOut := ⟨.single layer, gain, bias⟩

@[simp, grind =] lemma gain_single {dIn dOut : ℕ} (layer : AffineLayer dIn dOut)
    (gain bias : Fin dOut → ℝ) : (single layer gain bias).gain = gain := by rfl

@[simp, grind =] lemma bias_single {dIn dOut : ℕ} (layer : AffineLayer dIn dOut)
    (gain bias : Fin dOut → ℝ) : (single layer gain bias).bias = bias := by rfl

/-- Construct an `MLPNormBlock dIn dOut` from a hidden-dimension list `hiddenDims`, a compatible
tuple `layers : LayerTuple dIn hiddenDims dOut` of affine layers, and layer-normalization gain
and bias vectors. -/
def ofLayers {dIn : ℕ} (hiddenDims : List ℕ) {dOut : ℕ}
    (layers : LayerTuple dIn hiddenDims dOut) (gain bias : Fin dOut → ℝ) :
    MLPNormBlock dIn dOut := ⟨ANNChain.ofLayerTuple hiddenDims layers, gain, bias⟩

@[simp, grind =] lemma gain_ofLayers {dIn : ℕ} (hiddenDims : List ℕ) {dOut : ℕ}
    (layers : LayerTuple dIn hiddenDims dOut) (gain bias : Fin dOut → ℝ) :
    (ofLayers hiddenDims layers gain bias).gain = gain := by rfl

@[simp, grind =] lemma bias_ofLayers {dIn : ℕ} (hiddenDims : List ℕ) {dOut : ℕ}
    (layers : LayerTuple dIn hiddenDims dOut) (gain bias : Fin dOut → ℝ) :
    (ofLayers hiddenDims layers gain bias).bias = bias := by rfl

end MLPNormBlock

end MLPNorm

/-! ### Interaction Layers, Chains, Networks, and Readouts -/

section InteractionNetwork

/-- Single Interaction Network message-passing layer (Battaglia et al., 2016) mapping node and
edge feature dimensions `(dN₀, dE₀)` to `(dN₁, dE₁)` via relational edge update `edgeUpdate` and
object node update `nodeUpdate`. -/
@[ext]
structure InteractionLayer (dN₀ dE₀ dN₁ dE₁ : ℕ) where
  /-- Edge update block `φ_E` taking concatenated `(e_k, x_{r(k)}, x_{s(k)}) ∈ ℝ^{dE₀ + dN₀ + dN₀}`
  to updated edge features in `ℝ^{dE₁}`. -/
  edgeUpdate : MLPNormBlock (dE₀ + dN₀ + dN₀) dE₁
  /-- Node update block `φ_O` taking concatenated `(ē_i, x_i) ∈ ℝ^{dE₁ + dN₀}` to updated node
  features in `ℝ^{dN₁}`. -/
  nodeUpdate : MLPNormBlock (dE₁ + dN₀) dN₁

namespace InteractionLayer
section
variable {V : Type u} {E : Type v} [DecidableEq V] [Fintype E] {dN₀ dE₀ dN₁ dE₁ : ℕ}
  (L : InteractionLayer dN₀ dE₀ dN₁ dE₁) (eps : ℝ) (G : AttributedDigraph V E dN₀ dE₀)

/-- Evaluate an `InteractionLayer` on an attributed digraph `G` with layer-normalization
stabilizer `eps`. -/
noncomputable def eval : AttributedDigraph V E dN₁ dE₁ :=
  inLayer
    (fun e nr ns ↦ L.edgeUpdate.eval eps (Fin.append (Fin.append e nr) ns))
    (fun eBar n ↦ L.nodeUpdate.eval eps (Fin.append eBar n)) G

/-- Definitional expansion of `NeuralNetwork.InteractionLayer.eval`. -/
lemma eval_def :
    L.eval eps G =
      inLayer
        (fun e nr ns ↦ L.edgeUpdate.eval eps (Fin.append (Fin.append e nr) ns))
        (fun eBar n ↦ L.nodeUpdate.eval eps (Fin.append eBar n)) G := by rfl

@[simp, grind =] lemma eval_receiver : (L.eval eps G).receiver = G.receiver := by rfl

@[simp, grind =] lemma eval_source : (L.eval eps G).source = G.source := by rfl

@[simp, grind =] lemma eval_edgeFeat (k : E) :
    (L.eval eps G).edgeFeat k =
      L.edgeUpdate.eval eps
        (Fin.append (Fin.append (G.edgeFeat k) (G.nodeFeat (G.receiver k)))
          (G.nodeFeat (G.source k))) := by rfl

@[simp, grind =] lemma eval_nodeFeat (v : V) :
    (L.eval eps G).nodeFeat v =
      L.nodeUpdate.eval eps
        (Fin.append
          (sumEdgeAggregation G.receiver
            (fun k ↦ L.edgeUpdate.eval eps
              (Fin.append (Fin.append (G.edgeFeat k) (G.nodeFeat (G.receiver k)))
                (G.nodeFeat (G.source k)))) v)
          (G.nodeFeat v)) := by rfl

end
end InteractionLayer

/-- Sequence of dimension-compatible `InteractionLayer` blocks mapping feature dimensions
`(dN₀, dE₀)` to `(dN₁, dE₁)`. -/
inductive InteractionChain : ℕ → ℕ → ℕ → ℕ → Type
  /-- Empty interaction chain acting as the identity on attributed digraphs. -/
  | nil {dN dE : ℕ} : InteractionChain dN dE dN dE
  /-- Prepend an interaction layer `layer` before a compatible chain `rest`. -/
  | cons {dN₀ dE₀ dN₁ dE₁ dN₂ dE₂ : ℕ}
      (layer : InteractionLayer dN₀ dE₀ dN₁ dE₁)
      (rest : InteractionChain dN₁ dE₁ dN₂ dE₂) :
      InteractionChain dN₀ dE₀ dN₂ dE₂

namespace InteractionChain

/-- Number of interaction layers in an `InteractionChain`. -/
def length : {dN₀ dE₀ dN₁ dE₁ : ℕ} → InteractionChain dN₀ dE₀ dN₁ dE₁ → ℕ
  | _, _, _, _, .nil => 0
  | _, _, _, _, .cons _ rest => rest.length + 1

@[simp, grind =] lemma length_nil {dN dE : ℕ} :
    (.nil : InteractionChain dN dE dN dE).length = 0 := by rfl

@[simp, grind =] lemma length_cons {dN₀ dE₀ dN₁ dE₁ dN₂ dE₂ : ℕ}
    (layer : InteractionLayer dN₀ dE₀ dN₁ dE₁) (rest : InteractionChain dN₁ dE₁ dN₂ dE₂) :
    (cons layer rest).length = rest.length + 1 := by rfl

section
variable {V : Type u} {E : Type v} [DecidableEq V] [Fintype E]

/-- Sequentially evaluate an `InteractionChain` on an attributed digraph `G` with stabilizer
`eps`. -/
noncomputable def eval :
    {dN₀ dE₀ dN₁ dE₁ : ℕ} → InteractionChain dN₀ dE₀ dN₁ dE₁ → ℝ →
      AttributedDigraph V E dN₀ dE₀ → AttributedDigraph V E dN₁ dE₁
  | _, _, _, _, .nil, _, G => G
  | _, _, _, _, .cons layer rest, eps, G => rest.eval eps (layer.eval eps G)

@[simp, grind =] lemma eval_nil {dN dE : ℕ} (eps : ℝ) (G : AttributedDigraph V E dN dE) :
    (.nil : InteractionChain dN dE dN dE).eval eps G = G := by rfl

@[simp, grind =] lemma eval_cons {dN₀ dE₀ dN₁ dE₁ dN₂ dE₂ : ℕ}
    (layer : InteractionLayer dN₀ dE₀ dN₁ dE₁) (rest : InteractionChain dN₁ dE₁ dN₂ dE₂)
    (eps : ℝ) (G : AttributedDigraph V E dN₀ dE₀) :
    (cons layer rest).eval eps G = rest.eval eps (layer.eval eps G) := by rfl

@[simp, grind =] theorem eval_receiver {dN₀ dE₀ dN₁ dE₁ : ℕ}
    (C : InteractionChain dN₀ dE₀ dN₁ dE₁) (eps : ℝ) (G : AttributedDigraph V E dN₀ dE₀) :
    (C.eval eps G).receiver = G.receiver := by
  induction C with | nil => rfl | cons _ _ ih => rw [eval_cons, ih, InteractionLayer.eval_receiver]

@[simp, grind =] theorem eval_source {dN₀ dE₀ dN₁ dE₁ : ℕ}
    (C : InteractionChain dN₀ dE₀ dN₁ dE₁) (eps : ℝ) (G : AttributedDigraph V E dN₀ dE₀) :
    (C.eval eps G).source = G.source := by
  induction C with | nil => rfl | cons _ _ ih => rw [eval_cons, ih, InteractionLayer.eval_source]

end

/-- Concatenate two dimension-compatible interaction chains. -/
def append : {dN₀ dE₀ dN₁ dE₁ dN₂ dE₂ : ℕ} →
    InteractionChain dN₀ dE₀ dN₁ dE₁ → InteractionChain dN₁ dE₁ dN₂ dE₂ →
    InteractionChain dN₀ dE₀ dN₂ dE₂
  | _, _, _, _, _, _, .nil, C₂ => C₂
  | _, _, _, _, _, _, .cons layer rest, C₂ => .cons layer (append rest C₂)

@[simp, grind =] lemma nil_append {dN₀ dE₀ dN₁ dE₁ : ℕ} (C : InteractionChain dN₀ dE₀ dN₁ dE₁) :
    append .nil C = C := by rfl

@[simp, grind =] lemma append_nil {dN₀ dE₀ dN₁ dE₁ : ℕ} (C : InteractionChain dN₀ dE₀ dN₁ dE₁) :
    C.append .nil = C := by
  induction C with | nil => rfl | cons _ _ ih => simp [append, ih]

@[simp, grind =] lemma append_cons {dN₀ dE₀ dN₁ dE₁ dN₂ dE₂ dN₃ dE₃ : ℕ}
    (layer : InteractionLayer dN₀ dE₀ dN₁ dE₁) (rest : InteractionChain dN₁ dE₁ dN₂ dE₂)
    (C₂ : InteractionChain dN₂ dE₂ dN₃ dE₃) :
    (cons layer rest).append C₂ = cons layer (rest.append C₂) := by rfl

@[simp, grind =] lemma length_append {dN₀ dE₀ dN₁ dE₁ dN₂ dE₂ : ℕ}
    (C₁ : InteractionChain dN₀ dE₀ dN₁ dE₁) (C₂ : InteractionChain dN₁ dE₁ dN₂ dE₂) :
    (C₁.append C₂).length = C₁.length + C₂.length := by
  induction C₁ with
  | nil => simp
  | cons _ _ ih => rw [append_cons, length_cons, length_cons, ih]; omega

/-- Evaluating a concatenated interaction chain equals sequential evaluation of its halves. -/
@[simp, grind =] theorem eval_append {V : Type u} {E : Type v} [DecidableEq V] [Fintype E]
    {dN₀ dE₀ dN₁ dE₁ dN₂ dE₂ : ℕ}
    (C₁ : InteractionChain dN₀ dE₀ dN₁ dE₁) (C₂ : InteractionChain dN₁ dE₁ dN₂ dE₂)
    (eps : ℝ) (G : AttributedDigraph V E dN₀ dE₀) :
    (C₁.append C₂).eval eps G = C₂.eval eps (C₁.eval eps G) := by
  induction C₁ with | nil => rfl | cons _ _ ih => rw [append_cons, eval_cons, eval_cons, ih]

/-- Construct a homogeneous-dimension `InteractionChain dN dE dN dE` from a list of
homogeneous interaction layers. -/
def ofHomogeneous {dN dE : ℕ} :
    List (InteractionLayer dN dE dN dE) → InteractionChain dN dE dN dE
  | [] => .nil
  | L :: rest => .cons L (ofHomogeneous rest)

@[simp, grind =] lemma ofHomogeneous_nil {dN dE : ℕ} :
    ofHomogeneous ([] : List (InteractionLayer dN dE dN dE)) = .nil := by rfl

@[simp, grind =] lemma ofHomogeneous_cons {dN dE : ℕ} (L : InteractionLayer dN dE dN dE)
    (rest : List (InteractionLayer dN dE dN dE)) :
    ofHomogeneous (L :: rest) = .cons L (ofHomogeneous rest) := by rfl

@[simp, grind =] lemma length_ofHomogeneous {dN dE : ℕ}
    (layers : List (InteractionLayer dN dE dN dE)) :
    (ofHomogeneous layers).length = layers.length := by
  induction layers with | nil => rfl | cons _ _ ih => simp [ih]

end InteractionChain

section Readout
variable {V : Type u} {E : Type v} {dN dE : ℕ}
  (nodeReadout : AffineLayer dN 1) (edgeReadout : AffineLayer dE 1)
  (G : AttributedDigraph V E dN dE)

/-- Final graph-to-graph affine readout operator mapping node features `ℝ^{dN} → ℝ^1` via
`nodeReadout` and edge features `ℝ^{dE} → ℝ^1` via `edgeReadout`, preserving `(receiver,
source)`. -/
def finalReadoutLayer : AttributedDigraph V E 1 1 where
  nodeFeat v := nodeReadout.eval (G.nodeFeat v)
  edgeFeat k := edgeReadout.eval (G.edgeFeat k)
  receiver := G.receiver
  source := G.source

@[simp, grind =] lemma finalReadoutLayer_nodeFeat (v : V) :
    (finalReadoutLayer nodeReadout edgeReadout G).nodeFeat v =
      nodeReadout.eval (G.nodeFeat v) := by rfl

@[simp, grind =] lemma finalReadoutLayer_edgeFeat (k : E) :
    (finalReadoutLayer nodeReadout edgeReadout G).edgeFeat k =
      edgeReadout.eval (G.edgeFeat k) := by rfl

@[simp, grind =] lemma finalReadoutLayer_receiver :
    (finalReadoutLayer nodeReadout edgeReadout G).receiver = G.receiver := by rfl

@[simp, grind =] lemma finalReadoutLayer_source :
    (finalReadoutLayer nodeReadout edgeReadout G).source = G.source := by rfl

end Readout

/-- Full Interaction Network architecture (Battaglia et al., 2016) mapping an attributed digraph
with `(dN₀, dE₀)` features through a chain of interaction layers to `(dNOut, dEOut)` features and
applying final scalar affine readouts to every node and edge. -/
@[ext]
structure InteractionNetwork (dN₀ dE₀ : ℕ) where
  /-- Output node feature dimension after message passing. -/
  dNOut : ℕ
  /-- Output edge feature dimension after message passing. -/
  dEOut : ℕ
  /-- Sequence of dimension-compatible interaction message-passing layers. -/
  layers : InteractionChain dN₀ dE₀ dNOut dEOut
  /-- Final affine node readout mapping `ℝ^{dNOut} → ℝ^1`. -/
  nodeReadout : AffineLayer dNOut 1
  /-- Final affine edge readout mapping `ℝ^{dEOut} → ℝ^1`. -/
  edgeReadout : AffineLayer dEOut 1

namespace InteractionNetwork
section Eval
variable {V : Type u} {E : Type v} [DecidableEq V] [Fintype E] {dN₀ dE₀ : ℕ}
  (θ : InteractionNetwork dN₀ dE₀) (eps : ℝ) (G : AttributedDigraph V E dN₀ dE₀)

/-- Evaluate an `InteractionNetwork` on an attributed digraph `G` with layer-normalization
stabilizer `eps`. -/
noncomputable def eval : AttributedDigraph V E 1 1 :=
  finalReadoutLayer θ.nodeReadout θ.edgeReadout (θ.layers.eval eps G)

/-- Definitional expansion of `NeuralNetwork.InteractionNetwork.eval`. -/
lemma eval_def :
    θ.eval eps G = finalReadoutLayer θ.nodeReadout θ.edgeReadout (θ.layers.eval eps G) := by rfl

@[simp, grind =] lemma eval_receiver : (θ.eval eps G).receiver = G.receiver := by
  rw [eval_def, finalReadoutLayer_receiver, InteractionChain.eval_receiver]

@[simp, grind =] lemma eval_source : (θ.eval eps G).source = G.source := by
  rw [eval_def, finalReadoutLayer_source, InteractionChain.eval_source]

@[simp, grind =] lemma eval_nodeFeat (v : V) :
    (θ.eval eps G).nodeFeat v = θ.nodeReadout.eval ((θ.layers.eval eps G).nodeFeat v) := by rfl

@[simp, grind =] lemma eval_edgeFeat (k : E) :
    (θ.eval eps G).edgeFeat k = θ.edgeReadout.eval ((θ.layers.eval eps G).edgeFeat k) := by rfl

end Eval

/-- Number of message-passing layers in an `InteractionNetwork`. -/
def depth {dN₀ dE₀ : ℕ} (θ : InteractionNetwork dN₀ dE₀) : ℕ := θ.layers.length

/-- Definitional expansion of `NeuralNetwork.InteractionNetwork.depth`. -/
lemma depth_def {dN₀ dE₀ : ℕ} (θ : InteractionNetwork dN₀ dE₀) :
    θ.depth = θ.layers.length := by rfl

end InteractionNetwork

/-- Extract the scalar prediction at vertex `v` from a `(1, 1)`-featured attributed digraph. -/
def scalarNodeReadout {V : Type u} {E : Type v} (G' : AttributedDigraph V E 1 1) (v : V) : ℝ :=
  G'.nodeFeat v 0

/-- Definitional expansion of `NeuralNetwork.scalarNodeReadout`. -/
lemma scalarNodeReadout_def {V : Type u} {E : Type v} (G' : AttributedDigraph V E 1 1) (v : V) :
    scalarNodeReadout G' v = G'.nodeFeat v 0 := by rfl

@[simp, grind =] lemma scalarNodeReadout_apply {V : Type u} {E : Type v}
    (G' : AttributedDigraph V E 1 1) (v : V) : scalarNodeReadout G' v = G'.nodeFeat v 0 := by rfl

end InteractionNetwork

/-! ### Graph-Isomorphism Equivariance -/

section Equivariance

variable {V₁ : Type u} {E₁ : Type v} {V₂ : Type*} {E₂ : Type*}
  [DecidableEq V₁] [Fintype E₁] [DecidableEq V₂] [Fintype E₂]

private abbrev IsIso {dN dE : ℕ} (G₁ : AttributedDigraph V₁ E₁ dN dE)
    (G₂ : AttributedDigraph V₂ E₂ dN dE) (σV : V₁ ≃ V₂) (σE : E₁ ≃ E₂) : Prop :=
  (∀ v : V₁, G₂.nodeFeat (σV v) = G₁.nodeFeat v) ∧
    (∀ k : E₁, G₂.edgeFeat (σE k) = G₁.edgeFeat k) ∧
    (∀ k : E₁, G₂.receiver (σE k) = σV (G₁.receiver k)) ∧
    (∀ k : E₁, G₂.source (σE k) = σV (G₁.source k))

private lemma incomingEdges_map_equiv (r₁ : E₁ → V₁) (r₂ : E₂ → V₂)
    (σV : V₁ ≃ V₂) (σE : E₁ ≃ E₂) (hRec : ∀ k : E₁, r₂ (σE k) = σV (r₁ k)) (i : V₁) :
    incomingEdges r₂ (σV i) = (incomingEdges r₁ i).map σE.toEmbedding := by
  ext k₂; obtain ⟨k₁, rfl⟩ := σE.surjective k₂
  simp only [mem_incomingEdges_iff, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rw [hRec k₁, σV.injective.eq_iff]

/-- Graph-isomorphism equivariance of `inLayer`: if `(σV, σE)` is an attributed digraph
isomorphism `G₁ ≃ G₂`, then `(σV, σE)` is also an attributed digraph isomorphism
`inLayer ηE ηN G₁ ≃ inLayer ηE ηN G₂`. -/
theorem inLayer_iso_equivariant {dN dE dN' dE' : ℕ}
    (ηE : (Fin dE → ℝ) → (Fin dN → ℝ) → (Fin dN → ℝ) → (Fin dE' → ℝ))
    (ηN : (Fin dE' → ℝ) → (Fin dN → ℝ) → (Fin dN' → ℝ))
    (G₁ : AttributedDigraph V₁ E₁ dN dE) (G₂ : AttributedDigraph V₂ E₂ dN dE)
    (σV : V₁ ≃ V₂) (σE : E₁ ≃ E₂)
    (hNode : ∀ v : V₁, G₂.nodeFeat (σV v) = G₁.nodeFeat v)
    (hEdge : ∀ k : E₁, G₂.edgeFeat (σE k) = G₁.edgeFeat k)
    (hRec : ∀ k : E₁, G₂.receiver (σE k) = σV (G₁.receiver k))
    (hSrc : ∀ k : E₁, G₂.source (σE k) = σV (G₁.source k)) :
    (∀ v : V₁, (inLayer ηE ηN G₂).nodeFeat (σV v) = (inLayer ηE ηN G₁).nodeFeat v) ∧
      (∀ k : E₁, (inLayer ηE ηN G₂).edgeFeat (σE k) = (inLayer ηE ηN G₁).edgeFeat k) ∧
      (∀ k : E₁, (inLayer ηE ηN G₂).receiver (σE k) = σV ((inLayer ηE ηN G₁).receiver k)) ∧
      (∀ k : E₁, (inLayer ηE ηN G₂).source (σE k) = σV ((inLayer ηE ηN G₁).source k)) := by
  have hEdge' : ∀ k : E₁,
      (inLayer ηE ηN G₂).edgeFeat (σE k) = (inLayer ηE ηN G₁).edgeFeat k := by
    intro k; simp only [inLayer_edgeFeat, hEdge k, hRec k, hSrc k, hNode]
  refine ⟨fun v ↦ ?_, hEdge', hRec, hSrc⟩
  simp only [inLayer_nodeFeat, sumEdgeAggregation_def,
    incomingEdges_map_equiv G₁.receiver G₂.receiver σV σE hRec v, Finset.sum_map, hNode v]
  refine congrArg (fun x ↦ ηN x (G₁.nodeFeat v)) ?_
  ext a; simp only [Finset.sum_apply]; congr 1; ext k; exact congrFun (hEdge' k) a

private lemma chain_eval_iso_equivariant {dN₀ dE₀ dN₁ dE₁ : ℕ}
    (C : InteractionChain dN₀ dE₀ dN₁ dE₁) (eps : ℝ)
    (G₁ : AttributedDigraph V₁ E₁ dN₀ dE₀) (G₂ : AttributedDigraph V₂ E₂ dN₀ dE₀)
    (σV : V₁ ≃ V₂) (σE : E₁ ≃ E₂) (h : IsIso G₁ G₂ σV σE) :
    IsIso (C.eval eps G₁) (C.eval eps G₂) σV σE := by
  induction C with
  | nil => exact h
  | cons layer rest ih =>
    rcases h with ⟨hN, hE, hR, hS⟩
    exact ih _ _ (inLayer_iso_equivariant _ _ G₁ G₂ σV σE hN hE hR hS)

/-- Graph-isomorphism invariance of `scalarNodeReadout` for any `InteractionNetwork`. -/
theorem InteractionNetwork.scalarNodeReadout_iso_invariant {dN₀ dE₀ : ℕ}
    (θ : InteractionNetwork dN₀ dE₀) (eps : ℝ)
    (G₁ : AttributedDigraph V₁ E₁ dN₀ dE₀) (G₂ : AttributedDigraph V₂ E₂ dN₀ dE₀)
    (σV : V₁ ≃ V₂) (σE : E₁ ≃ E₂)
    (hNode : ∀ v : V₁, G₂.nodeFeat (σV v) = G₁.nodeFeat v)
    (hEdge : ∀ k : E₁, G₂.edgeFeat (σE k) = G₁.edgeFeat k)
    (hRec : ∀ k : E₁, G₂.receiver (σE k) = σV (G₁.receiver k))
    (hSrc : ∀ k : E₁, G₂.source (σE k) = σV (G₁.source k))
    (v : V₁) :
    scalarNodeReadout (θ.eval eps G₂) (σV v) = scalarNodeReadout (θ.eval eps G₁) v := by
  obtain ⟨hNode', _, _, _⟩ :=
    chain_eval_iso_equivariant θ.layers eps G₁ G₂ σV σE ⟨hNode, hEdge, hRec, hSrc⟩
  simp only [scalarNodeReadout_apply, InteractionNetwork.eval_nodeFeat, hNode' v]

end Equivariance

/-! ### Sufficient Readout Positivity and Non-Vacuity Witness -/

section Positivity

/-- Sufficient layer-normalization condition on an `InteractionLayer` ensuring every output node
feature coordinate is strictly positive: `0 < dN₁`, `0 < eps`, and for each `i : Fin dN₁`,
`0 < γ_i` and `γ_i * √dN₁ ≤ β_i` in `L.nodeUpdate`. -/
def InteractionLayer.HasPositiveNodeOutput {dN₀ dE₀ dN₁ dE₁ : ℕ}
    (L : InteractionLayer dN₀ dE₀ dN₁ dE₁) (eps : ℝ) : Prop :=
  0 < dN₁ ∧ 0 < eps ∧
    ∀ i : Fin dN₁, 0 < L.nodeUpdate.gain i ∧
      L.nodeUpdate.gain i * Real.sqrt dN₁ ≤ L.nodeUpdate.bias i

lemma InteractionLayer.hasPositiveNodeOutput_def {dN₀ dE₀ dN₁ dE₁ : ℕ}
    (L : InteractionLayer dN₀ dE₀ dN₁ dE₁) (eps : ℝ) :
    L.HasPositiveNodeOutput eps ↔
      0 < dN₁ ∧ 0 < eps ∧
        ∀ i : Fin dN₁, 0 < L.nodeUpdate.gain i ∧
          L.nodeUpdate.gain i * Real.sqrt dN₁ ≤ L.nodeUpdate.bias i := by
  rfl

/-- Every output node coordinate `(L.eval eps G).nodeFeat v i` is strictly positive whenever
`L.HasPositiveNodeOutput eps`. -/
theorem InteractionLayer.nodeFeat_pos_of_hasPositiveNodeOutput
    {V : Type u} {E : Type v} [DecidableEq V] [Fintype E] {dN₀ dE₀ dN₁ dE₁ : ℕ}
    {L : InteractionLayer dN₀ dE₀ dN₁ dE₁} {eps : ℝ}
    (hL : L.HasPositiveNodeOutput eps) (G : AttributedDigraph V E dN₀ dE₀)
    (v : V) (i : Fin dN₁) :
    0 < (L.eval eps G).nodeFeat v i := by
  rcases hL with ⟨hd, heps, hnorm⟩
  exact L.nodeUpdate.eval_pos_of_sqrt_lt hd heps _ (hnorm i).1 (hnorm i).2

/-- Inductive condition on an `InteractionChain` asserting that the chain has at least one layer
and its terminal layer satisfies `InteractionLayer.HasPositiveNodeOutput eps`. -/
def InteractionChain.HasPositiveNodeOutput (eps : ℝ) :
    {dN₀ dE₀ dN₁ dE₁ : ℕ} → InteractionChain dN₀ dE₀ dN₁ dE₁ → Prop
  | _, _, _, _, .nil => False
  | _, _, _, _, .cons layer .nil => layer.HasPositiveNodeOutput eps
  | _, _, _, _, .cons _ (.cons l₂ rest) => HasPositiveNodeOutput eps (.cons l₂ rest)

@[simp]
lemma InteractionChain.hasPositiveNodeOutput_nil {dN dE : ℕ} (eps : ℝ) :
    ¬ (.nil : InteractionChain dN dE dN dE).HasPositiveNodeOutput eps := by intro h; exact h

@[simp, grind =]
lemma InteractionChain.hasPositiveNodeOutput_singleton {dN₀ dE₀ dN₁ dE₁ : ℕ}
    (layer : InteractionLayer dN₀ dE₀ dN₁ dE₁) (eps : ℝ) :
    (InteractionChain.cons layer .nil).HasPositiveNodeOutput eps ↔
      layer.HasPositiveNodeOutput eps := by rfl

@[simp, grind =]
lemma InteractionChain.hasPositiveNodeOutput_cons_cons
    {dN₀ dE₀ dN₁ dE₁ dN₂ dE₂ dN₃ dE₃ : ℕ}
    (l₁ : InteractionLayer dN₀ dE₀ dN₁ dE₁) (l₂ : InteractionLayer dN₁ dE₁ dN₂ dE₂)
    (rest : InteractionChain dN₂ dE₂ dN₃ dE₃) (eps : ℝ) :
    (InteractionChain.cons l₁ (.cons l₂ rest)).HasPositiveNodeOutput eps ↔
      (InteractionChain.cons l₂ rest).HasPositiveNodeOutput eps := by rfl

/-- Every output node coordinate `(C.eval eps G).nodeFeat v i` is strictly positive whenever
`C.HasPositiveNodeOutput eps`. -/
theorem InteractionChain.nodeFeat_pos_of_hasPositiveNodeOutput
    {V : Type u} {E : Type v} [DecidableEq V] [Fintype E] {dN₀ dE₀ dN₁ dE₁ : ℕ}
    {C : InteractionChain dN₀ dE₀ dN₁ dE₁} {eps : ℝ}
    (hC : C.HasPositiveNodeOutput eps) (G : AttributedDigraph V E dN₀ dE₀)
    (v : V) (i : Fin dN₁) :
    0 < (C.eval eps G).nodeFeat v i := by
  induction C generalizing v with
  | nil => exact False.elim hC
  | cons layer rest ih =>
    cases rest with
    | nil => exact layer.nodeFeat_pos_of_hasPositiveNodeOutput hC G v i
    | cons l₂ rest' => rw [eval_cons]; exact ih hC (layer.eval eps G) v i

/-- Sufficient positivity condition on an `InteractionNetwork` ensuring strictly positive scalar
node readouts on every input attributed digraph: the message-passing chain is nonempty with
terminal node-update layer normalization satisfying `0 < γ_i` and `γ_i * √dNOut ≤ β_i`, and the
final scalar node readout has nonnegative weights (with at least one strictly positive weight)
and nonnegative bias. -/
def InteractionNetwork.HasPositiveNodeReadout {dN₀ dE₀ : ℕ}
    (θ : InteractionNetwork dN₀ dE₀) (eps : ℝ) : Prop :=
  θ.layers.HasPositiveNodeOutput eps ∧
    (∀ i : Fin θ.dNOut, 0 ≤ θ.nodeReadout.weight 0 i) ∧
    (∃ i : Fin θ.dNOut, 0 < θ.nodeReadout.weight 0 i) ∧
    0 ≤ θ.nodeReadout.bias 0

/-- Definitional expansion of `NeuralNetwork.InteractionNetwork.HasPositiveNodeReadout`. -/
lemma InteractionNetwork.hasPositiveNodeReadout_def {dN₀ dE₀ : ℕ}
    (θ : InteractionNetwork dN₀ dE₀) (eps : ℝ) :
    θ.HasPositiveNodeReadout eps ↔
      θ.layers.HasPositiveNodeOutput eps ∧
        (∀ i : Fin θ.dNOut, 0 ≤ θ.nodeReadout.weight 0 i) ∧
        (∃ i : Fin θ.dNOut, 0 < θ.nodeReadout.weight 0 i) ∧
        0 ≤ θ.nodeReadout.bias 0 := Iff.rfl

/-- Every vertex `v : V` receives a strictly positive scalar readout
`0 < scalarNodeReadout (θ.eval eps G) v` whenever `θ.HasPositiveNodeReadout eps`. -/
theorem InteractionNetwork.scalarNodeReadout_pos_of_hasPositiveNodeReadout
    {V : Type u} {E : Type v} [DecidableEq V] [Fintype E] {dN₀ dE₀ : ℕ}
    {θ : InteractionNetwork dN₀ dE₀} {eps : ℝ}
    (hθ : θ.HasPositiveNodeReadout eps) (G : AttributedDigraph V E dN₀ dE₀) (v : V) :
    0 < scalarNodeReadout (θ.eval eps G) v := by
  rcases hθ with ⟨hchain, hw_nonneg, ⟨i₀, hw_pos⟩, hbias⟩
  let z : Fin θ.dNOut → ℝ := (θ.layers.eval eps G).nodeFeat v
  have hz_pos : ∀ i : Fin θ.dNOut, 0 < z i :=
    fun i ↦ θ.layers.nodeFeat_pos_of_hasPositiveNodeOutput hchain G v i
  have hterm_pos : 0 < θ.nodeReadout.weight 0 i₀ * z i₀ := mul_pos hw_pos (hz_pos i₀)
  have hsum_ge : θ.nodeReadout.weight 0 i₀ * z i₀ ≤
      ∑ i : Fin θ.dNOut, θ.nodeReadout.weight 0 i * z i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw_nonneg i) (hz_pos i).le) (Finset.mem_univ i₀)
  rw [scalarNodeReadout_apply, InteractionNetwork.eval_nodeFeat, AffineLayer.eval_apply]
  change 0 < (∑ i : Fin θ.dNOut, θ.nodeReadout.weight 0 i * z i) + θ.nodeReadout.bias 0
  linarith

section Witness

private def witnessDigraph : AttributedDigraph (Fin 2) (Fin 2) 3 2 where
  nodeFeat v i :=
    if v = 0 then (if i = 0 then 1 else if i = 1 then 2 else -1)
    else (if i = 0 then -1 else if i = 1 then 3 else 0)
  edgeFeat k j := if k = 0 then (if j = 0 then 1 else -2) else (if j = 0 then -1 else 4)
  receiver k := if k = 0 then 1 else 0
  source k := if k = 0 then 0 else 1

private def witnessLayer₁ : InteractionLayer 3 2 2 2 where
  edgeUpdate := MLPNormBlock.ofLayers [2]
    (⟨Matrix.of fun i j ↦ if i.val = j.val % 2 then 1 else -1, fun i ↦ if i = 0 then 1 else 0⟩,
     ⟨Matrix.of fun i j ↦ if i = j then 2 else 1, fun _ ↦ 0⟩) (fun _ ↦ 1) (fun _ ↦ 0)
  nodeUpdate := MLPNormBlock.single
    ⟨Matrix.of fun i j ↦ if i.val = j.val % 2 then 1 else 0, fun _ ↦ 1⟩ (fun _ ↦ 1) (fun _ ↦ 0)

private def witnessLayer₂ : InteractionLayer 2 2 2 2 where
  edgeUpdate := MLPNormBlock.single
    ⟨Matrix.of fun i j ↦ if i.val = j.val % 2 then 1 else 0, fun _ ↦ 0⟩ (fun _ ↦ 1) (fun _ ↦ 0)
  nodeUpdate := MLPNormBlock.single
    ⟨Matrix.of fun i j ↦ if i.val = j.val % 2 then 1 else 2, fun _ ↦ 1⟩ (fun _ ↦ 1) (fun _ ↦ 2)

private def witnessNetwork : InteractionNetwork 3 2 where
  dNOut := 2
  dEOut := 2
  layers := .cons witnessLayer₁ (.cons witnessLayer₂ .nil)
  nodeReadout := ⟨Matrix.of fun _ j ↦ if j = 0 then 2 else 1, fun _ ↦ 1⟩
  edgeReadout := ⟨Matrix.of fun _ _ ↦ 1, 0⟩

/-- Concrete non-vacuity witness: there exist a nontrivial `2`-node, `2`-edge attributed digraph
`G` with `(3, 2)` features and a `2`-layer `InteractionNetwork 3 2` satisfying
`θ.HasPositiveNodeReadout 1`, so `0 < scalarNodeReadout (θ.eval 1 G) v` for every vertex
`v : Fin 2`. -/
theorem exists_nontrivial_interactionNetwork :
    ∃ (G : AttributedDigraph (Fin 2) (Fin 2) 3 2) (θ : InteractionNetwork 3 2),
      G.nodeFeat 0 ≠ G.nodeFeat 1 ∧ G.edgeFeat 0 ≠ G.edgeFeat 1 ∧
      G.receiver 0 ≠ G.source 0 ∧ θ.depth = 2 ∧ θ.HasPositiveNodeReadout 1 ∧
      ∀ v : Fin 2, 0 < scalarNodeReadout (θ.eval 1 G) v := by
  have hpos : witnessNetwork.HasPositiveNodeReadout 1 := by
    dsimp only [witnessNetwork]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num, ⟨0, by norm_num⟩, by norm_num⟩
    rw [InteractionChain.hasPositiveNodeOutput_cons_cons,
      InteractionChain.hasPositiveNodeOutput_singleton]
    refine ⟨by norm_num, by norm_num, fun i ↦ ⟨by norm_num [witnessLayer₂], ?_⟩⟩
    simp only [witnessLayer₂, MLPNormBlock.gain_single, MLPNormBlock.bias_single, Nat.cast_ofNat,
      one_mul]
    have hsq : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  exact ⟨witnessDigraph, witnessNetwork,
    fun h ↦ by have h0 := congrFun h 0; norm_num [witnessDigraph] at h0,
    fun h ↦ by have h0 := congrFun h 0; norm_num [witnessDigraph] at h0,
    by norm_num [witnessDigraph], rfl, hpos,
    fun v ↦ witnessNetwork.scalarNodeReadout_pos_of_hasPositiveNodeReadout hpos witnessDigraph v⟩

end Witness
end Positivity

end NeuralNetwork
