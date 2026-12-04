module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.UnitIntervalEmbedding
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Finite
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import TauCeti.Combinatorics.DenseGraphLimits.Sampling.PointSampling
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Weighted Graphs, Two-Stage Graphon Sampling, and Edge Rounding

A **weighted graph** on a vertex type `V` assigns a symmetric `[0, 1]`-valued weight to each pair
of vertices and vanishes on the diagonal. Sampling a simple graph from a graphon `W` on `(Ω, μ)`
factors into drawing vertex positions `x : Fin n → Ω` from `μ^{⊗ n}` to form
`sampleWeightedGraph W x`, then independently rounding each pair via `roundingMeasure`.

## Main declarations

- `DenseGraphLimits.WeightedGraph` (`ofSimpleGraph`, `const`, compact/Polish/Borel instances),
  `DenseGraphLimits.weightedGraphGraphon`, `DenseGraphLimits.continuous_mk_weightedGraphGraphon`.
- `DenseGraphLimits.sampleWeightedGraph`, `DenseGraphLimits.weightedSampleGraphLaw`,
  `DenseGraphLimits.weightedSampleQuotLaw`,
  `DenseGraphLimits.weightedSampleQuotLaw_cutDist_tendsto_inProbability`.
- `DenseGraphLimits.edgeWeight`, `DenseGraphLimits.roundingWeight`,
  `DenseGraphLimits.roundingMeasure`,
  `DenseGraphLimits.bind_weightedSampleGraphLaw_roundingMeasure`,
  `DenseGraphLimits.roundingMeasure_ofSimpleGraph`, `DenseGraphLimits.roundingMeasure_const`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal Topology unitInterval

namespace DenseGraphLimits

/-! ### Weighted graphs and their topological/Borel structure -/

/-- A symmetric loopless `[0, 1]`-weighted graph on a vertex type `V`. -/
structure WeightedGraph (V : Type*) where
  /-- The symmetric `[0, 1]`-valued edge weight between two vertices. -/
  weight : V → V → Set.Icc (0 : ℝ) 1
  /-- Symmetry of edge weights. Stated via `WeightedGraph.symm`. -/
  symm' : ∀ u v, weight u v = weight v u
  /-- Vanishing of diagonal weights. Stated via `WeightedGraph.loopless`. -/
  loopless' : ∀ v, weight v v = 0

namespace WeightedGraph

variable {V : Type*}

/-- View a weighted graph as its underlying weight function `V → V → [0, 1]`. -/
instance instFunLikeWeightedGraph : FunLike (WeightedGraph V) V (V → Set.Icc (0 : ℝ) 1) where
  coe H := H.weight
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr 1

/-- Coercing a weighted graph to a function agrees with its `weight` field. -/
@[simp] theorem coe_apply (H : WeightedGraph V) (u v : V) : H u v = H.weight u v := by rfl

/-- Two weighted graphs with the same edge weights at every pair of vertices are equal. -/
@[ext] theorem ext {H₁ H₂ : WeightedGraph V} (h : ∀ u v, H₁.weight u v = H₂.weight u v) :
    H₁ = H₂ := by cases H₁; cases H₂; congr 1; exact funext fun u ↦ funext fun v ↦ h u v

/-- Edge weights of a weighted graph are symmetric. -/
theorem symm (H : WeightedGraph V) (u v : V) : H.weight u v = H.weight v u := H.symm' u v

/-- Diagonal edge weights of a weighted graph vanish. -/
@[simp] theorem loopless (H : WeightedGraph V) (v : V) : H.weight v v = 0 := H.loopless' v

/-- Every edge weight of a weighted graph is nonnegative as a real number. -/
theorem weight_nonneg (H : WeightedGraph V) (u v : V) : 0 ≤ (H.weight u v : ℝ) := (H.weight u v).2.1

/-- Every edge weight of a weighted graph is at most `1` as a real number. -/
theorem weight_le_one (H : WeightedGraph V) (u v : V) : (H.weight u v : ℝ) ≤ 1 := (H.weight u v).2.2

/-- Embed a simple graph as a `{0, 1}`-valued weighted graph. -/
def ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] : WeightedGraph V where
  weight u v := if G.Adj u v then 1 else 0
  symm' u v := by simp only [G.adj_comm]
  loopless' v := by simp

/-- Evaluating `ofSimpleGraph G` returns the `{0, 1}` adjacency indicator. -/
@[simp] theorem ofSimpleGraph_weight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (ofSimpleGraph G).weight u v = if G.Adj u v then 1 else 0 := by rfl

/-- Real-valued form of `ofSimpleGraph_weight`. -/
theorem ofSimpleGraph_weight_val (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    ((ofSimpleGraph G).weight u v : ℝ) = if G.Adj u v then 1 else 0 := by
  rw [ofSimpleGraph_weight]; split_ifs <;> rfl

/-- The constant loopless weighted graph with off-diagonal weight `p`. -/
def const (V : Type*) (p : Set.Icc (0 : ℝ) 1) : WeightedGraph V where
  weight u v := @ite _ (u = v) (Classical.propDecidable _) 0 p
  symm' u v := by by_cases huv : u = v <;> simp [huv, Ne.symm]
  loopless' v := by simp

/-- Definitional formula for the edge weights of `WeightedGraph.const`. -/
theorem const_weight (V : Type*) [DecidableEq V] (p : Set.Icc (0 : ℝ) 1) (u v : V) :
    (const V p).weight u v = if u = v then 0 else p := by
  by_cases huv : u = v <;> simp [const, huv]

/-- Off-diagonal edge weights of `WeightedGraph.const V p` equal `p`. -/
@[simp] theorem const_weight_of_ne (V : Type*) (p : Set.Icc (0 : ℝ) 1) {u v : V} (h : u ≠ v) :
    (const V p).weight u v = p := by simp [const, h]

/-- The complete simple graph embeds as the constant `1`-weighted graph. -/
@[simp] theorem ofSimpleGraph_top (V : Type*) [DecidableEq V] :
    ofSimpleGraph (⊤ : SimpleGraph V) = const V 1 := by
  ext u v; by_cases huv : u = v <;> simp [huv]

/-- The empty simple graph embeds as the constant `0`-weighted graph. -/
@[simp] theorem ofSimpleGraph_bot (V : Type*) : ofSimpleGraph (⊥ : SimpleGraph V) = const V 0 := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · simp [const_weight_of_ne V 0 huv]

/-- Product-space topology on `WeightedGraph V` induced by all edge-weight coordinates. -/
instance instTopologicalSpaceWeightedGraph (V : Type*) : TopologicalSpace (WeightedGraph V) :=
  TopologicalSpace.induced (fun H (p : V × V) ↦ H.weight p.1 p.2) inferInstance

/-- Product-space measurable space on `WeightedGraph V` induced by all edge-weight coordinates. -/
instance instMeasurableSpaceWeightedGraph (V : Type*) : MeasurableSpace (WeightedGraph V) :=
  MeasurableSpace.comap (fun H (p : V × V) ↦ H.weight p.1 p.2) inferInstance

/-- The coordinate map `H ↦ (H.weight p.1 p.2)_{p}` is a closed embedding into `(V × V) → I`. -/
theorem isClosedEmbedding_weightProd (V : Type*) :
    Topology.IsClosedEmbedding (fun (H : WeightedGraph V) (p : V × V) ↦ H.weight p.1 p.2) := by
  refine ⟨⟨⟨rfl⟩, fun H₁ H₂ h ↦ WeightedGraph.ext fun u v ↦ congrFun h (u, v)⟩, ?_⟩
  have hrange : Set.range (fun (H : WeightedGraph V) (p : V × V) ↦ H.weight p.1 p.2) =
      (⋂ p : V × V, {f : V × V → Set.Icc (0 : ℝ) 1 | f p = f (p.2, p.1)}) ∩
        (⋂ v : V, {f : V × V → Set.Icc (0 : ℝ) 1 | f (v, v) = 0}) := by
    ext f; simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨H, hH⟩ ↦ hH ▸ ⟨fun p ↦ H.symm p.1 p.2, fun v ↦ H.loopless v⟩,
      fun ⟨hs, hl⟩ ↦ ⟨⟨fun u v ↦ f (u, v), fun u v ↦ hs (u, v), hl⟩, rfl⟩⟩
  rw [hrange]
  exact (isClosed_iInter fun p ↦ isClosed_eq (continuous_apply p)
    (continuous_apply (p.2, p.1))).inter
    (isClosed_iInter fun v ↦ isClosed_eq (continuous_apply (v, v)) continuous_const)

/-- `WeightedGraph V` is Hausdorff for every vertex type `V`. -/
instance instT2SpaceWeightedGraph (V : Type*) : T2Space (WeightedGraph V) :=
  (isClosedEmbedding_weightProd V).isEmbedding.t2Space

/-- `WeightedGraph V` is compact for every vertex type `V`. -/
instance instCompactSpaceWeightedGraph (V : Type*) : CompactSpace (WeightedGraph V) :=
  (isClosedEmbedding_weightProd V).compactSpace

/-- When `V` is countable, `WeightedGraph V` is second-countable. -/
instance instSecondCountableTopologyWeightedGraph (V : Type*) [Countable V] :
    SecondCountableTopology (WeightedGraph V) :=
  (isClosedEmbedding_weightProd V).isInducing.secondCountableTopology

/-- When `V` is countable, `WeightedGraph V` is a Polish space. -/
instance instPolishSpaceWeightedGraph (V : Type*) [Countable V] : PolishSpace (WeightedGraph V) :=
  (isClosedEmbedding_weightProd V).polishSpace

/-- When `V` is countable, the induced measurable structure on `WeightedGraph V` is Borel. -/
instance instBorelSpaceWeightedGraph (V : Type*) [Countable V] : BorelSpace (WeightedGraph V) :=
  ⟨by rw [← (isClosedEmbedding_weightProd V).isInducing.comap_borel,
    ← BorelSpace.measurable_eq (α := V × V → Set.Icc (0 : ℝ) 1)]; rfl⟩

/-- Evaluating a single edge weight `(u, v)` is continuous on `WeightedGraph V`. -/
@[fun_prop] theorem continuous_weight (u v : V) :
    Continuous fun H : WeightedGraph V ↦ H.weight u v :=
  (continuous_apply (u, v)).comp (isClosedEmbedding_weightProd V).continuous

/-- Evaluating a single real-valued edge weight is continuous on `WeightedGraph V`. -/
@[fun_prop] theorem continuous_weight_val (u v : V) :
    Continuous fun H : WeightedGraph V ↦ (H.weight u v : ℝ) :=
  continuous_subtype_val.comp (continuous_weight u v)

/-- A map into `WeightedGraph V` is continuous iff every edge-weight coordinate is continuous. -/
theorem continuous_iff_weight {α : Type*} [TopologicalSpace α] {f : α → WeightedGraph V} :
    Continuous f ↔ ∀ u v, Continuous fun a ↦ (f a).weight u v := by
  rw [(isClosedEmbedding_weightProd V).isInducing.continuous_iff, continuous_pi_iff, Prod.forall]
  rfl

/-- Evaluating a single edge weight `(u, v)` is measurable on `WeightedGraph V`. -/
@[fun_prop] theorem measurable_weight (u v : V) :
    Measurable fun H : WeightedGraph V ↦ H.weight u v :=
  (measurable_pi_apply (u, v)).comp (measurable_iff_comap_le.2 le_rfl :
    Measurable fun H : WeightedGraph V ↦ fun p : V × V ↦ H.weight p.1 p.2)

/-- Evaluating a single real-valued edge weight is measurable on `WeightedGraph V`. -/
@[fun_prop] theorem measurable_weight_val (u v : V) :
    Measurable fun H : WeightedGraph V ↦ (H.weight u v : ℝ) :=
  measurable_subtype_coe.comp (measurable_weight u v)

/-- A map into `WeightedGraph V` is measurable iff every edge-weight coordinate is measurable. -/
theorem measurable_iff_weight {α : Type*} [MeasurableSpace α] {f : α → WeightedGraph V} :
    Measurable f ↔ ∀ u v, Measurable fun a ↦ (f a).weight u v := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap f (MeasurableSpace.comap
    (fun H (p : V × V) ↦ H.weight p.1 p.2) inferInstance) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le, measurable_pi_iff, Prod.forall]; rfl

end WeightedGraph

/-! ### Step graphon of a finite weighted graph -/

section WeightedGraphGraphon

private def weightAt {m : ℕ} (H : WeightedGraph (Fin m)) (i j : ℕ) : Set.Icc (0 : ℝ) 1 :=
  if h : i < m ∧ j < m then H.weight ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

private theorem weightAt_symm {m : ℕ} (H : WeightedGraph (Fin m)) (i j : ℕ) :
    weightAt H i j = weightAt H j i := by
  by_cases hi : i < m <;> by_cases hj : j < m
  · simp only [weightAt, hi, hj, and_self, ↓reduceDIte]; exact H.symm ⟨i, hi⟩ ⟨j, hj⟩
  all_goals simp [weightAt, hi, hj]

/-- The step graphon on `(I, volume)` associated with a finite weighted graph `H` on `Fin m`. -/
def weightedGraphGraphon {m : ℕ} (H : WeightedGraph (Fin m)) : Graphon I (volume : Measure I) where
  toFun x y := (weightAt H (cellIdx m x) (cellIdx m y) : ℝ)
  symm' x y := congrArg Subtype.val (weightAt_symm H _ _)
  meas' := (measurable_of_countable fun q : ℕ × ℕ ↦ (weightAt H q.1 q.2 : ℝ)).comp
    ((measurable_cellIdx.comp measurable_fst).prodMk (measurable_cellIdx.comp measurable_snd))
  bdd' := ⟨1, fun x y ↦ by
    rw [abs_of_nonneg (weightAt H (cellIdx m x) (cellIdx m y)).2.1]
    exact (weightAt H (cellIdx m x) (cellIdx m y)).2.2⟩
  mem01' x y := (weightAt H (cellIdx m x) (cellIdx m y)).2

/-- Definitional cell-index evaluation of `weightedGraphGraphon`. -/
theorem weightedGraphGraphon_apply {m : ℕ} (H : WeightedGraph (Fin m)) (x y : I) :
    weightedGraphGraphon H x y = if h : cellIdx m x < m ∧ cellIdx m y < m then
      (H.weight ⟨cellIdx m x, h.1⟩ ⟨cellIdx m y, h.2⟩ : ℝ) else 0 := by
  change (weightAt H (cellIdx m x) (cellIdx m y) : ℝ) = _; unfold weightAt; split_ifs <;> rfl

/-- A weighted graph on `Fin 0` defines the constant zero graphon. -/
@[simp] theorem weightedGraphGraphon_eq_const_zero (H : WeightedGraph (Fin 0)) :
    weightedGraphGraphon H = Graphon.const volume 0 := by ext x y; simp [weightedGraphGraphon_apply]

/-- Pointwise evaluation of `weightedGraphGraphon` when `0 < m` in terms of `Fin m` indices. -/
@[simp] theorem weightedGraphGraphon_apply_fin {m : ℕ} (H : WeightedGraph (Fin m)) (hm : 0 < m)
    (x y : I) : weightedGraphGraphon H x y =
      (H.weight ⟨cellIdx m x, cellIdx_lt hm x⟩ ⟨cellIdx m y, cellIdx_lt hm y⟩ : ℝ) := by
  rw [weightedGraphGraphon_apply]
  split_ifs with h <;> [rfl; exact absurd ⟨cellIdx_lt hm x, cellIdx_lt hm y⟩ h]

/-- Embedding a simple graph as a weighted graph agrees with `finiteGraphGraphon`. -/
@[simp] theorem weightedGraphGraphon_ofSimpleGraph {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] :
    weightedGraphGraphon (WeightedGraph.ofSimpleGraph G) = finiteGraphGraphon G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [weightedGraphGraphon_eq_const_zero, finiteGraphGraphon_eq_const_zero]
  · ext x y; rw [weightedGraphGraphon_apply_fin _ hm, finiteGraphGraphon_apply_fin G hm,
      WeightedGraph.ofSimpleGraph_weight_val]

/-- A weighted graph on `Fin m` (`m ≠ 0`) viewed on `(Fin m, uniformOn univ)`. -/
def weightedGraphGraphonOnFin {m : ℕ} [NeZero m] (H : WeightedGraph (Fin m)) :
    Graphon (Fin m) (uniformOn Set.univ) := Graphon.ofMatrix (uniformOn Set.univ) H.weight H.symm

/-- Definitional unfolding of `weightedGraphGraphonOnFin`. -/
theorem weightedGraphGraphonOnFin_def {m : ℕ} [NeZero m] (H : WeightedGraph (Fin m)) :
    weightedGraphGraphonOnFin H = Graphon.ofMatrix (uniformOn Set.univ) H.weight H.symm := by rfl

/-- Pointwise evaluation of `weightedGraphGraphonOnFin`. -/
@[simp] theorem weightedGraphGraphonOnFin_apply {m : ℕ} [NeZero m] (H : WeightedGraph (Fin m))
    (i j : Fin m) : weightedGraphGraphonOnFin H i j = (H.weight i j : ℝ) := by
  rw [weightedGraphGraphonOnFin, Graphon.ofMatrix_apply]

/-- The unit-interval step graphon of `H` is the pullback of `weightedGraphGraphonOnFin H`. -/
theorem weightedGraphGraphon_eq_comap {m : ℕ} [NeZero m] (H : WeightedGraph (Fin m)) :
    weightedGraphGraphon H =
      (weightedGraphGraphonOnFin H).comap (cellFin m) measurable_cellFin volume := by
  ext x y
  have hcell : ∀ z : I, cellFin m z = ⟨cellIdx m z, cellIdx_lt (NeZero.pos m) z⟩ :=
    fun z ↦ Fin.ext (coe_cellFin z)
  rw [weightedGraphGraphon_apply_fin H (NeZero.pos m), Graphon.comap_apply,
    weightedGraphGraphonOnFin_apply, hcell, hcell]

private theorem cutDist_onFin_le_sum_abs {n : ℕ} [NeZero n]
    (U V : Graphon (Fin n) (uniformOn Set.univ)) :
    cutDist U V ≤ (∑ i : Fin n, ∑ j : Fin n, |U i j - V i j|) / (n : ℝ) ^ 2 := by
  let K := U.toSymmKernel - V.toSymmKernel
  let A : SymmKernel (Fin n) (uniformOn Set.univ) :=
    ⟨fun i j ↦ |K i j|, fun i j ↦ by rw [K.symm], continuous_abs.measurable.comp K.measurable,
      by obtain ⟨C, hC⟩ := K.exists_bound; exact ⟨C, fun i j ↦ by simpa using hC i j⟩⟩
  refine (cutDist_le_cutNorm_sub U V).trans ((cutNorm_le_integral_abs _ K).trans ?_)
  have hsum := SymmKernel.rectIntegral_uniformOn_univ A Finset.univ Finset.univ
  simp only [Finset.coe_univ, SymmKernel.rectIntegral_univ_univ, Fintype.card_fin] at hsum
  have hK : ∀ p : Fin n × Fin n, |K p.1 p.2| = A p.1 p.2 := fun _ ↦ rfl
  simp_rw [hK]; rw [hsum]; exact le_rfl

/-- Quantitative `L¹` / cut-distance stability bound for `weightedGraphGraphon` on `Fin m`. -/
theorem cutDist_weightedGraphGraphon_le {m : ℕ} (H H' : WeightedGraph (Fin m)) :
    cutDist (weightedGraphGraphon H) (weightedGraphGraphon H') ≤
      (∑ i : Fin m, ∑ j : Fin m, |(H.weight i j : ℝ) - (H'.weight i j : ℝ)|) / (m : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [weightedGraphGraphon_eq_const_zero]
  · have : NeZero m := ⟨hm.ne'⟩
    rw [weightedGraphGraphon_eq_comap H, weightedGraphGraphon_eq_comap H',
      cutDist_comap_right _ _ measurePreserving_cellFin, cutDist_comm,
      cutDist_comap_right _ _ measurePreserving_cellFin, cutDist_comm]
    simpa [weightedGraphGraphonOnFin_apply] using
      cutDist_onFin_le_sum_abs (weightedGraphGraphonOnFin H) (weightedGraphGraphonOnFin H')

/-- Sending a weighted graph on `Fin m` to its class in `GraphonSpaceI` is continuous. -/
@[fun_prop] theorem continuous_mk_weightedGraphGraphon {m : ℕ} :
    Continuous fun H : WeightedGraph (Fin m) ↦
      (SeparationQuotient.mk (weightedGraphGraphon H) : GraphonSpaceI) := by
  refine continuous_iff_continuousAt.2 fun H₀ ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let d : WeightedGraph (Fin m) → ℝ := fun H ↦
    (∑ i : Fin m, ∑ j : Fin m, |(H.weight i j : ℝ) - (H₀.weight i j : ℝ)|) / (m : ℝ) ^ 2
  have hd_cont : Continuous d :=
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((WeightedGraph.continuous_weight_val i j).sub continuous_const).abs).div_const _
  filter_upwards [(isOpen_Iio.preimage hd_cont).mem_nhds (by simpa [d] using hε)] with H hH
  rw [dist_graphonSpace_mk_mk]; exact (cutDist_weightedGraphGraphon_le H H₀).trans_lt hH

/-- Sending a weighted graph on `Fin m` to its class in `GraphonSpaceI` is Borel measurable. -/
@[fun_prop] theorem measurable_mk_weightedGraphGraphon {m : ℕ} :
    Measurable fun H : WeightedGraph (Fin m) ↦
      (SeparationQuotient.mk (weightedGraphGraphon H) : GraphonSpaceI) :=
  continuous_mk_weightedGraphGraphon.measurable

end WeightedGraphGraphon

/-! ### Two-stage point sampling and weighted-graph laws -/

section WeightedSampleLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The `W`-weighted graph on `Fin n` from vertex samples `x : Fin n → Ω`. -/
def sampleWeightedGraph (W : Graphon Ω μ) {n : ℕ} (x : Fin n → Ω) : WeightedGraph (Fin n) where
  weight i j := if i = j then 0 else ⟨W (x i) (x j), W.mem_Icc _ _⟩
  symm' i j := by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, Ne.symm hij]; exact Subtype.ext (W.symm _ _)
  loopless' i := by simp

/-- Coordinate formula for the weights of `sampleWeightedGraph`. -/
@[simp] theorem sampleWeightedGraph_weight (W : Graphon Ω μ) {n : ℕ} (x : Fin n → Ω)
    (i j : Fin n) :
    (sampleWeightedGraph W x).weight i j =
      if i = j then 0 else ⟨W (x i) (x j), W.mem_Icc _ _⟩ := by rfl

/-- Real-valued off-diagonal weight of `sampleWeightedGraph`. -/
theorem sampleWeightedGraph_val_of_ne (W : Graphon Ω μ) {n : ℕ} (x : Fin n → Ω)
    {i j : Fin n} (hij : i ≠ j) :
    ((sampleWeightedGraph W x).weight i j : ℝ) = W (x i) (x j) := by simp [hij]

/-- Sampling a constant graphon `Graphon.const μ p` produces `WeightedGraph.const (Fin n) p`. -/
@[simp] theorem sampleWeightedGraph_const (p : Set.Icc (0 : ℝ) 1) {n : ℕ} (x : Fin n → Ω) :
    sampleWeightedGraph (Graphon.const μ p) x = WeightedGraph.const (Fin n) p := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- The weighted-graph sampling map `x ↦ sampleWeightedGraph W x` is measurable. -/
@[fun_prop] theorem measurable_sampleWeightedGraph (W : Graphon Ω μ) {n : ℕ} :
    Measurable (sampleWeightedGraph W (n := n)) := by
  rw [WeightedGraph.measurable_iff_weight]; intro i j
  by_cases hij : i = j
  · subst hij; simpa only [sampleWeightedGraph_weight, ↓reduceIte] using measurable_const
  · simp only [sampleWeightedGraph_weight, hij, ↓reduceIte]
    have hpair : Measurable fun x : Fin n → Ω ↦ (x i, x j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact (W.measurable.comp hpair).subtype_mk

/-- The law of the `W`-random weighted graph on `Fin n` on `WeightedGraph (Fin n)`. -/
def weightedSampleGraphLaw (W : Graphon Ω μ) (n : ℕ) : Measure (WeightedGraph (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ μ).map (sampleWeightedGraph W)

/-- Definitional unfolding of `weightedSampleGraphLaw`. -/
theorem weightedSampleGraphLaw_def (W : Graphon Ω μ) (n : ℕ) :
    weightedSampleGraphLaw W n = (Measure.pi fun _ : Fin n ↦ μ).map (sampleWeightedGraph W) := by
  rfl

/-- `weightedSampleGraphLaw W n` is a probability measure. -/
instance instIsProbabilityMeasureWeightedSampleGraphLaw (W : Graphon Ω μ) (n : ℕ) :
    IsProbabilityMeasure (weightedSampleGraphLaw W n) := by
  rw [weightedSampleGraphLaw_def]; infer_instance

/-- Sampling weighted graphs from a constant graphon yields a Dirac measure. -/
theorem weightedSampleGraphLaw_const (p : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    weightedSampleGraphLaw (Graphon.const μ p) n =
      Measure.dirac (WeightedGraph.const (Fin n) p) := by
  rw [weightedSampleGraphLaw_def]
  have hfun : sampleWeightedGraph (Graphon.const μ p) (n := n) =
      fun _ ↦ WeightedGraph.const (Fin n) p := funext (sampleWeightedGraph_const p)
  rw [hfun, Measure.map_const, measure_univ, one_smul]

/-- The law of the `W`-random weighted graph on `Fin n` pushed forward into `GraphonSpaceI`. -/
def weightedSampleQuotLaw (W : Graphon Ω μ) (n : ℕ) : Measure GraphonSpaceI :=
  (Measure.pi fun _ : Fin n ↦ μ).map fun x ↦
    (SeparationQuotient.mk (weightedGraphGraphon (sampleWeightedGraph W x)) : GraphonSpaceI)

/-- Definitional unfolding of `weightedSampleQuotLaw`. -/
theorem weightedSampleQuotLaw_def (W : Graphon Ω μ) (n : ℕ) :
    weightedSampleQuotLaw W n = (Measure.pi fun _ : Fin n ↦ μ).map fun x ↦
      (SeparationQuotient.mk (weightedGraphGraphon (sampleWeightedGraph W x)) :
        GraphonSpaceI) := by rfl

/-- `weightedSampleQuotLaw W n` is a probability measure. -/
instance instIsProbabilityMeasureWeightedSampleQuotLaw (W : Graphon Ω μ) (n : ℕ) :
    IsProbabilityMeasure (weightedSampleQuotLaw W n) := by
  rw [weightedSampleQuotLaw_def]; infer_instance

/-- `weightedSampleQuotLaw W n` is the pushforward of `weightedSampleGraphLaw W n`. -/
theorem weightedSampleQuotLaw_eq_map (W : Graphon Ω μ) (n : ℕ) :
    weightedSampleQuotLaw W n = (weightedSampleGraphLaw W n).map fun H ↦
      (SeparationQuotient.mk (weightedGraphGraphon H) : GraphonSpaceI) := by
  rw [weightedSampleQuotLaw_def, weightedSampleGraphLaw_def,
    Measure.map_map measurable_mk_weightedGraphGraphon (measurable_sampleWeightedGraph W)]; rfl

/-- The quotient-space weighted sampling law of a constant graphon is a Dirac measure. -/
theorem weightedSampleQuotLaw_const (p : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    weightedSampleQuotLaw (Graphon.const μ p) n = Measure.dirac
      (SeparationQuotient.mk (weightedGraphGraphon (WeightedGraph.const (Fin n) p))) := by
  rw [weightedSampleQuotLaw_eq_map, weightedSampleGraphLaw_const,
    Measure.map_dirac' measurable_mk_weightedGraphGraphon]

end WeightedSampleLaw

/-! ### Diagonal cut-distance bound and convergence in probability -/

section Convergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Zeroing out the diagonal of `W.comap x` moves the step graphon by at most `1 / n`. -/
theorem cutDist_weightedGraphGraphon_sample_comap_le (W : Graphon Ω μ) {n : ℕ} [NeZero n]
    (x : Fin n → Ω) :
    cutDist (weightedGraphGraphon (sampleWeightedGraph W x))
        (W.comap x (measurable_of_finite x) (uniformOn Set.univ)) ≤ 1 / (n : ℝ) := by
  let U := weightedGraphGraphonOnFin (sampleWeightedGraph W x)
  let V := W.comap x (measurable_of_finite x) (uniformOn Set.univ)
  rw [weightedGraphGraphon_eq_comap, cutDist_comm,
    cutDist_comap_right _ _ measurePreserving_cellFin, cutDist_comm]
  have hterm : ∀ i j : Fin n, |U i j - V i j| ≤ if i = j then (1 : ℝ) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [U, V, abs_of_nonneg (W.nonneg _ _), W.le_one]
    · simp [U, V, hij]
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, |U i j - V i j| ≤ (n : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq (by simp)
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  exact (cutDist_onFin_le_sum_abs U V).trans
    ((div_le_div_of_nonneg_right hsum_le (sq_nonneg _)).trans_eq (by field_simp))

/-- The step graphon of `sampleWeightedGraph W x` converges to `W` in cut distance. -/
theorem tendsto_measureReal_cutDist_weightedGraphGraphon_sample (W : Graphon Ω μ) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {x : Fin n → Ω | ε ≤ cutDist (weightedGraphGraphon (sampleWeightedGraph W x)) W})
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (cutDist_comap_tendsto_inProbability W (half_pos hε))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop ⌈2 / ε⌉₊] with n hn
  have hn' : 2 / ε ≤ ((n + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn.trans (Nat.le_succ n))
  have hinv : 1 / ((n + 1 : ℕ) : ℝ) ≤ ε / 2 := by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hε] at hn'; rw [div_le_div_iff₀ hn1 two_pos]; linarith
  refine measureReal_mono fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  linarith [cutDist_triangle (weightedGraphGraphon (sampleWeightedGraph W x))
    (W.comap x (measurable_of_finite x) (uniformOn Set.univ)) W,
    cutDist_weightedGraphGraphon_sample_comap_le W x]

/-- The law `weightedSampleQuotLaw W n` concentrates around `[W.unitIntervalRepr]`. -/
theorem weightedSampleQuotLaw_cutDist_tendsto_inProbability (W : Graphon Ω μ) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (weightedSampleQuotLaw W n).real
      {U : GraphonSpaceI | ε ≤ dist U (SeparationQuotient.mk W.unitIntervalRepr)})
      atTop (𝓝 0) := by
  have heq : ∀ n : ℕ, (weightedSampleQuotLaw W n).real
        {U : GraphonSpaceI | ε ≤ dist U (SeparationQuotient.mk W.unitIntervalRepr)} =
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → Ω | ε ≤ cutDist (weightedGraphGraphon (sampleWeightedGraph W x)) W} := by
    intro n
    have hs : MeasurableSet
        {U : GraphonSpaceI | ε ≤ dist U (SeparationQuotient.mk W.unitIntervalRepr)} :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
    have hm : Measurable fun x : Fin n → Ω ↦ (SeparationQuotient.mk
        (weightedGraphGraphon (sampleWeightedGraph W x)) : GraphonSpaceI) :=
      measurable_mk_weightedGraphGraphon.comp (measurable_sampleWeightedGraph W)
    rw [weightedSampleQuotLaw_def, map_measureReal_apply hm hs]; congr 1; ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dist_graphonSpace_mk_mk,
      Graphon.cutDist_unitIntervalRepr_right]
  simp_rw [heq]; exact tendsto_measureReal_cutDist_weightedGraphGraphon_sample W hε

end Convergence

/-! ### Bernoulli edge rounding of a finite weighted graph -/

section Rounding

variable {V : Type*}

/-- The edge weight of a weighted graph on an unordered pair `e : Sym2 V`. -/
def edgeWeight (H : WeightedGraph V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ (H.weight u v : ℝ), fun u v ↦ congrArg Subtype.val (H.symm u v)⟩ e

/-- Evaluating `edgeWeight` on an unordered pair `s(u, v)`. -/
@[simp] theorem edgeWeight_mk (H : WeightedGraph V) (u v : V) :
    edgeWeight H s(u, v) = (H.weight u v : ℝ) := by rfl

/-- Every edge weight on `Sym2 V` is nonnegative. -/
theorem edgeWeight_nonneg (H : WeightedGraph V) (e : Sym2 V) : 0 ≤ edgeWeight H e := by
  induction e using Sym2.ind with | _ u v => exact H.weight_nonneg u v

/-- Every edge weight on `Sym2 V` is at most `1`. -/
theorem edgeWeight_le_one (H : WeightedGraph V) (e : Sym2 V) : edgeWeight H e ≤ 1 := by
  induction e using Sym2.ind with | _ u v => exact H.weight_le_one u v

/-- Evaluating `edgeWeight` at a fixed pair `e : Sym2 V` is continuous in `H`. -/
@[fun_prop] theorem continuous_edgeWeight (e : Sym2 V) :
    Continuous fun H : WeightedGraph V ↦ edgeWeight H e := by
  induction e using Sym2.ind with | _ u v => simpa using WeightedGraph.continuous_weight_val u v

/-- Evaluating `edgeWeight` at a fixed pair `e : Sym2 V` is measurable in `H`. -/
@[fun_prop] theorem measurable_edgeWeight (e : Sym2 V) :
    Measurable fun H : WeightedGraph V ↦ edgeWeight H e := by
  induction e using Sym2.ind with | _ u v => exact WeightedGraph.measurable_weight_val u v

/-- The Bernoulli edge-rounding weight assigned by `H` to `G : SimpleGraph (Fin n)`. -/
def roundingWeight {n : ℕ} (H : WeightedGraph (Fin n)) (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact (∏ e ∈ G.edgeFinset, edgeWeight H e) *
    ∏ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset, (1 - edgeWeight H e)

/-- Definitional product formula for `roundingWeight`. -/
theorem roundingWeight_def {n : ℕ} (H : WeightedGraph (Fin n)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    roundingWeight H G = (∏ e ∈ G.edgeFinset, edgeWeight H e) *
      ∏ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset, (1 - edgeWeight H e) := by
  classical
  dsimp [roundingWeight]; congr!

/-- `roundingWeight H G` is nonnegative. -/
theorem roundingWeight_nonneg {n : ℕ} (H : WeightedGraph (Fin n)) (G : SimpleGraph (Fin n)) :
    0 ≤ roundingWeight H G := by
  classical
  rw [roundingWeight_def]
  exact mul_nonneg (Finset.prod_nonneg fun e _ ↦ edgeWeight_nonneg H e)
    (Finset.prod_nonneg fun e _ ↦ sub_nonneg.2 (edgeWeight_le_one H e))

/-- `roundingWeight H G` is at most `1`. -/
theorem roundingWeight_le_one {n : ℕ} (H : WeightedGraph (Fin n)) (G : SimpleGraph (Fin n)) :
    roundingWeight H G ≤ 1 := by
  classical
  rw [roundingWeight_def]
  have h1 : ∀ e, 0 ≤ 1 - edgeWeight H e := fun e ↦ sub_nonneg.2 (edgeWeight_le_one H e)
  exact (mul_le_mul (Finset.prod_le_one₀ (fun e _ ↦ edgeWeight_nonneg H e)
      fun e _ ↦ edgeWeight_le_one H e)
    (Finset.prod_le_one₀ (fun e _ ↦ h1 e) fun e _ ↦ sub_le_self _ (edgeWeight_nonneg H e))
    (Finset.prod_nonneg fun e _ ↦ h1 e) zero_le_one).trans_eq (one_mul 1)

/-- For each `G`, `H ↦ roundingWeight H G` is continuous on `WeightedGraph (Fin n)`. -/
@[fun_prop] theorem continuous_roundingWeight {n : ℕ} (G : SimpleGraph (Fin n)) :
    Continuous fun H : WeightedGraph (Fin n) ↦ roundingWeight H G := by
  classical
  simp_rw [roundingWeight_def]
  exact (continuous_finsetProd _ fun e _ ↦ continuous_edgeWeight e).mul
    (continuous_finsetProd _ fun e _ ↦ continuous_const.sub (continuous_edgeWeight e))

/-- For each `G`, `H ↦ roundingWeight H G` is measurable on `WeightedGraph (Fin n)`. -/
@[fun_prop] theorem measurable_roundingWeight {n : ℕ} (G : SimpleGraph (Fin n)) :
    Measurable fun H : WeightedGraph (Fin n) ↦ roundingWeight H G :=
  (continuous_roundingWeight G).measurable

/-- The rounding weights of `H : WeightedGraph (Fin n)` sum to `1` over `SimpleGraph (Fin n)`. -/
theorem sum_roundingWeight_eq_one {n : ℕ} (H : WeightedGraph (Fin n)) :
    ∑ G : SimpleGraph (Fin n), roundingWeight H G = 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : ∀ s : Finset (Sym2 (Fin 0)), s = ∅ :=
      fun s ↦ Finset.eq_empty_of_forall_notMem fun e _ ↦ Sym2.ind (fun i _ ↦ i.elim0) e
    simp [roundingWeight_def, hemp]
  · have : NeZero n := ⟨hn.ne'⟩
    have hfactor : ∀ e : Sym2 (Fin n),
        edgeWeight H e = edgeFactor (weightedGraphGraphonOnFin H) id e := fun e ↦ by
      induction e using Sym2.ind with
      | _ u v => simp [edgeWeight_mk, edgeFactor_mk, weightedGraphGraphonOnFin_apply]
    simp_rw [show ∀ G : SimpleGraph (Fin n),
        roundingWeight H G = sampleIntegrand (weightedGraphGraphonOnFin H) G id from
      fun G ↦ by rw [roundingWeight_def, sampleIntegrand_def]; simp_rw [hfactor]]
    exact sum_sampleIntegrand_eq_one (weightedGraphGraphonOnFin H) id

private def roundingPMF {n : ℕ} (H : WeightedGraph (Fin n)) : PMF (SimpleGraph (Fin n)) := by
  classical
  exact PMF.ofFintype (fun G ↦ ENNReal.ofReal (roundingWeight H G)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ ↦ roundingWeight_nonneg H G),
      sum_roundingWeight_eq_one H, ENNReal.ofReal_one])

/-- The Bernoulli edge-rounding probability measure on `SimpleGraph (Fin n)` for `H`. -/
def roundingMeasure {n : ℕ} (H : WeightedGraph (Fin n)) : Measure (SimpleGraph (Fin n)) :=
  (roundingPMF H).toMeasure

/-- `roundingMeasure H` is a probability measure. -/
instance instIsProbabilityMeasureRoundingMeasure {n : ℕ} (H : WeightedGraph (Fin n)) :
    IsProbabilityMeasure (roundingMeasure H) := by rw [roundingMeasure]; infer_instance

/-- Singleton probability mass under `roundingMeasure H`. -/
@[simp] theorem roundingMeasure_singleton {n : ℕ} (H : WeightedGraph (Fin n))
    (G : SimpleGraph (Fin n)) :
    roundingMeasure H {G} = ENNReal.ofReal (roundingWeight H G) := by
  classical
  rw [roundingMeasure, PMF.toMeasure_apply_singleton, roundingPMF, PMF.ofFintype_apply]
  exact measurableSet_singleton G

/-- Measure of any finset of simple graphs under `roundingMeasure H`. -/
theorem roundingMeasure_apply_finset {n : ℕ} (H : WeightedGraph (Fin n))
    (S : Finset (SimpleGraph (Fin n))) :
    roundingMeasure H (S : Set (SimpleGraph (Fin n))) =
      ∑ G ∈ S, ENNReal.ofReal (roundingWeight H G) := by
  classical
  have hs_eq : (S : Set (SimpleGraph (Fin n))) = ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  conv_lhs => rw [hs_eq]
  rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.2 hne)
    (fun G _ ↦ measurableSet_singleton G)]
  exact Finset.sum_congr rfl fun G _ ↦ roundingMeasure_singleton H G

/-- Measure of any subset of simple graphs under `roundingMeasure H`. -/
theorem roundingMeasure_apply {n : ℕ} (H : WeightedGraph (Fin n))
    (s : Set (SimpleGraph (Fin n))) :
    roundingMeasure H s = ∑ G ∈ s.toFinite.toFinset, ENNReal.ofReal (roundingWeight H G) := by
  classical
  simpa using roundingMeasure_apply_finset H s.toFinite.toFinset

/-- Evaluating `roundingMeasure H` on any subset of simple graphs is measurable in `H`. -/
@[fun_prop] theorem measurable_roundingMeasure_apply {n : ℕ} (s : Set (SimpleGraph (Fin n))) :
    Measurable fun H : WeightedGraph (Fin n) ↦ roundingMeasure H s := by
  classical
  simp_rw [roundingMeasure_apply]
  exact Finset.measurable_sum _ fun G _ ↦
    ENNReal.measurable_ofReal.comp (measurable_roundingWeight G)

/-- The Markov kernel map `H ↦ roundingMeasure H` is measurable. -/
@[fun_prop] theorem measurable_roundingMeasure {n : ℕ} : Measurable (roundingMeasure (n := n)) :=
  Measure.measurable_of_measurable_coe _ fun s _ ↦ measurable_roundingMeasure_apply s

section SampledRounding

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At sampled positions `x`, `roundingWeight (sampleWeightedGraph W x) G` is `sampleIntegrand`. -/
theorem roundingWeight_sampleWeightedGraph (W : Graphon Ω μ) {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → Ω) : roundingWeight (sampleWeightedGraph W x) G = sampleIntegrand W G x := by
  classical
  have hfactor : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      edgeWeight (sampleWeightedGraph W x) e = edgeFactor W x e := fun e he ↦ by
    have hnd : ¬ e.IsDiag :=
      SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.mem_edgeFinset.1 he)
    induction e using Sym2.ind with | _ i j =>
      have hij : i ≠ j := by simpa [Sym2.IsDiag] using hnd
      rw [edgeWeight_mk, edgeFactor_mk, sampleWeightedGraph_val_of_ne W x hij]
  rw [roundingWeight_def, sampleIntegrand_def]; congr 1
  · exact Finset.prod_congr rfl fun e he ↦ hfactor e (SimpleGraph.edgeFinset_mono le_top he)
  · exact Finset.prod_congr rfl fun e he ↦ congrArg (1 - ·) (hfactor e (Finset.sdiff_subset he))

/-- Integrating `roundingWeight (sampleWeightedGraph W x) G` recovers `sampleGraph W n {G}`. -/
theorem lintegral_roundingWeight_sampleWeightedGraph_eq_sampleGraph (W : Graphon Ω μ) (n : ℕ)
    (G : SimpleGraph (Fin n)) :
    ∫⁻ x : Fin n → Ω, ENNReal.ofReal (roundingWeight (sampleWeightedGraph W x) G)
        ∂(Measure.pi fun _ : Fin n ↦ μ) = sampleGraph W n {G} := by
  simp_rw [roundingWeight_sampleWeightedGraph W G]
  rw [sampleGraph_singleton, sampleMass_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_sampleIntegrand W G) (ae_of_all _ (sampleIntegrand_nonneg W G))]

/-- Integrating `roundingMeasure H {G}` over `weightedSampleGraphLaw W n` gives `sampleGraph`. -/
theorem lintegral_roundingMeasure_singleton_eq_sampleGraph (W : Graphon Ω μ) (n : ℕ)
    (G : SimpleGraph (Fin n)) :
    ∫⁻ H : WeightedGraph (Fin n), roundingMeasure H {G} ∂weightedSampleGraphLaw W n =
      sampleGraph W n {G} := by
  rw [weightedSampleGraphLaw_def,
    lintegral_map (measurable_roundingMeasure_apply {G}) (measurable_sampleWeightedGraph W)]
  simp_rw [roundingMeasure_singleton]
  exact lintegral_roundingWeight_sampleWeightedGraph_eq_sampleGraph W n G

/-- Binding `roundingMeasure` to `weightedSampleGraphLaw W n` recovers `sampleGraph W n`. -/
theorem bind_weightedSampleGraphLaw_roundingMeasure (W : Graphon Ω μ) (n : ℕ) :
    (weightedSampleGraphLaw W n).bind roundingMeasure = sampleGraph W n := by
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton G) measurable_roundingMeasure.aemeasurable]
  exact lintegral_roundingMeasure_singleton_eq_sampleGraph W n G

end SampledRounding

private lemma edgeWeight_ofSimpleGraph {n : ℕ} (G₀ : SimpleGraph (Fin n))
    [DecidableRel G₀.Adj] (e : Sym2 (Fin n)) :
    edgeWeight (WeightedGraph.ofSimpleGraph G₀) e =
      @ite _ (e ∈ G₀.edgeSet) (Classical.propDecidable _) (1 : ℝ) 0 := by
  induction e using Sym2.ind with | _ u v =>
    rw [edgeWeight_mk, WeightedGraph.ofSimpleGraph_weight_val]
    by_cases h : G₀.Adj u v <;> simp [SimpleGraph.mem_edgeSet, h]

/-- Rounding a simple graph `G` viewed as a `{0, 1}`-weighted graph assigns weight `1` to `G`. -/
@[simp] theorem roundingWeight_ofSimpleGraph_self {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : roundingWeight (WeightedGraph.ofSimpleGraph G) G = 1 := by
  classical
  rw [roundingWeight_def]; simp_rw [edgeWeight_ofSimpleGraph]
  rw [Finset.prod_eq_one fun e he ↦ by simp [SimpleGraph.mem_edgeFinset.1 he],
    Finset.prod_eq_one fun e he ↦ by
      split_ifs with h
      · exact absurd (SimpleGraph.mem_edgeFinset.2 h) (Finset.mem_sdiff.1 he).2
      · norm_num, mul_one]

/-- Rounding a simple graph `G₀` viewed as a weighted graph assigns weight `0` to `G ≠ G₀`. -/
@[simp] theorem roundingWeight_ofSimpleGraph_of_ne {n : ℕ} (G₀ G : SimpleGraph (Fin n))
    [DecidableRel G₀.Adj] (h : G ≠ G₀) :
    roundingWeight (WeightedGraph.ofSimpleGraph G₀) G = 0 := by
  classical
  rw [roundingWeight_def]; simp_rw [edgeWeight_ofSimpleGraph]
  have hne : G.edgeFinset ≠ G₀.edgeFinset := fun heq ↦ h (SimpleGraph.edgeFinset_inj.1 heq)
  by_cases hsub : G.edgeFinset ⊆ G₀.edgeFinset
  · obtain ⟨e, he0, heG⟩ := Finset.not_subset.1 fun hsub' ↦ hne (Finset.Subset.antisymm hsub hsub')
    have he_top : e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset :=
      Finset.mem_sdiff.2 ⟨SimpleGraph.edgeFinset_mono le_top he0, heG⟩
    rw [Finset.prod_eq_zero he_top (by simp [SimpleGraph.mem_edgeFinset.1 he0]), mul_zero]
  · obtain ⟨e, heG, he0⟩ := Finset.not_subset.1 hsub
    rw [Finset.prod_eq_zero heG (by
      split_ifs with hmem <;> [exact absurd (SimpleGraph.mem_edgeFinset.2 hmem) he0; rfl]),
      zero_mul]

/-- Rounding a simple graph viewed as a weighted graph recovers the Dirac measure at that graph. -/
@[simp] theorem roundingMeasure_ofSimpleGraph {n : ℕ} (G₀ : SimpleGraph (Fin n))
    [DecidableRel G₀.Adj] :
    roundingMeasure (WeightedGraph.ofSimpleGraph G₀) = Measure.dirac G₀ := by
  classical
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [roundingMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton G)]
  by_cases hG : G = G₀
  · subst hG; simp
  · simp [hG, Ne.symm hG]

/-- Rounding `WeightedGraph.const (Fin n) p` gives the binomial random graph probability mass. -/
theorem roundingWeight_const {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (G : SimpleGraph (Fin n)) :
    roundingWeight (WeightedGraph.const (Fin n) p) G =
      (p : ℝ) ^ G.edgeSet.ncard * (1 - (p : ℝ)) ^ (n.choose 2 - G.edgeSet.ncard) := by
  classical
  have hfactor : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      edgeWeight (WeightedGraph.const (Fin n) p) e = (p : ℝ) := fun e he ↦ by
    induction e using Sym2.ind with | _ i j =>
      rw [edgeWeight_mk, WeightedGraph.const_weight_of_ne (Fin n) p (by
        simpa [Sym2.IsDiag] using
          SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.mem_edgeFinset.1 he))]
  have hncard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]
  have hcard : ((⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset).card =
      n.choose 2 - G.edgeSet.ncard := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (SimpleGraph.edgeFinset_mono le_top),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, hncard]
  rw [roundingWeight_def,
    Finset.prod_congr rfl (fun e he ↦ hfactor e (SimpleGraph.edgeFinset_mono le_top he)),
    Finset.prod_congr rfl (fun e he ↦ congrArg (1 - ·) (hfactor e (Finset.sdiff_subset he))),
    Finset.prod_const, Finset.prod_const, hncard, hcard]

/-- Rounding `WeightedGraph.const (Fin n) p` gives `SimpleGraph.binomialRandom (Fin n) p`. -/
@[simp] theorem roundingMeasure_const {n : ℕ} (p : Set.Icc (0 : ℝ) 1) :
    roundingMeasure (WeightedGraph.const (Fin n) p) = SimpleGraph.binomialRandom (Fin n) p := by
  classical
  refine Measure.ext_of_singleton fun G ↦ ?_
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [roundingMeasure_singleton, roundingWeight_const, hncard,
    ← sampleMass_const (μ := (volume : Measure I)),
    ← sampleGraph_singleton (μ := (volume : Measure I)), sampleGraph_const]

end Rounding

end DenseGraphLimits
