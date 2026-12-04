module

public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Polish

/-!
# Generalized Bratteli Diagrams and Path Spaces

This module formalizes generalized (countable-level) Bratteli diagrams, their infinite path spaces
with the standard cylinder metric, Polish / zero-dimensional / standard Borel structure, finite
paths and clopen cylinders, the countable Borel tail equivalence relation `tailEquiv`, telescoping,
and local compactness under finite out-degree.

## Main declarations

- `Dynamics.GeneralizedBratteliDiagram`: countable graded graph `V = ⨆ i, V_i`, `E = ⨆ i, E_i`
  with countably infinite vertex levels, finite nonempty incoming edge sets for `i ≥ 1`, and
  nonempty outgoing edge sets.
- `Dynamics.GeneralizedBratteliDiagram.incidenceMatrix`: nonnegative integer incidence entries
  `f^{(i)}_{w,v} = |E(v, w)|` for `v ∈ V_i`, `w ∈ V_{i+1}`.
- `Dynamics.PathSpace`: infinite path space `Y_B` with metric, completeness, second-countability,
  Polish, zero-dimensional, and standard Borel instances.
- `Dynamics.PathSpace.PrefixPath`, `Dynamics.PathSpace.FinitePathSegment`,
  `Dynamics.PathSpace.prefixCylinder`, `Dynamics.PathSpace.vertexCylinder`: finite path segments,
  prefixes from level `0`, and clopen cylinder sets.
- `Dynamics.PathSpace.tailEquiv`: the tail equivalence relation `R`, proved countably measurably
  generated (`Setoid.IsCountablyMeasurablyGenerated`) and countable Borel
  (`Setoid.IsCountableBorel`).
- `Dynamics.GeneralizedBratteliDiagram.telescope`: telescoping along a strictly increasing sequence
  `k : ℕ → ℕ` with `k 0 = 0`, with path-space homeomorphism.
-/

universe u v

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Dynamics

/-! ### 1. Generalized Bratteli Diagrams and Incidence Matrices -/

/-- A generalized Bratteli diagram `B` has countably infinite vertex sets `Vertex i` and countable
edge sets `Edge i` between `Vertex i` and `Vertex (i + 1)` for every `i : ℕ`, such that every
vertex has at least one outgoing edge and every vertex at level `i + 1` has finitely many (and at
least one) incoming edges. -/
structure GeneralizedBratteliDiagram where
  /-- Vertex set `V_i` at level `i : ℕ`. -/
  Vertex : ℕ → Type u
  /-- Edge set `E_i` from `V_i` to `V_{i+1}` for `i : ℕ`. -/
  Edge : ℕ → Type v
  /-- Source map `s_i : E_i → V_i`. -/
  source : ∀ i : ℕ, Edge i → Vertex i
  /-- Range map `r_i : E_i → V_{i+1}`. -/
  range : ∀ i : ℕ, Edge i → Vertex (i + 1)
  /-- Each vertex level `V_i` is countable. -/
  countable_vertex : ∀ i : ℕ, Countable (Vertex i)
  /-- Each vertex level `V_i` is infinite (so countably infinite). -/
  infinite_vertex : ∀ i : ℕ, Infinite (Vertex i)
  /-- Each edge level `E_i` is countable. -/
  countable_edge : ∀ i : ℕ, Countable (Edge i)
  /-- Every vertex at level `i` has at least one outgoing edge in `E_i`. -/
  nonempty_outgoing : ∀ (i : ℕ) (w : Vertex i), ∃ e : Edge i, source i e = w
  /-- Every vertex at level `i + 1` has at least one incoming edge in `E_i`. -/
  nonempty_incoming : ∀ (i : ℕ) (w : Vertex (i + 1)), ∃ e : Edge i, range i e = w
  /-- Every vertex at level `i + 1` has finitely many incoming edges in `E_i`. -/
  finite_incoming : ∀ (i : ℕ) (w : Vertex (i + 1)), {e : Edge i | range i e = w}.Finite

namespace GeneralizedBratteliDiagram

section Incidence

variable (B : GeneralizedBratteliDiagram.{u, v})

/-- Countable instance on `B.Vertex i`. -/
instance instCountableVertex (i : ℕ) : Countable (B.Vertex i) :=
  B.countable_vertex i

/-- Infinite instance on `B.Vertex i`. -/
instance instInfiniteVertex (i : ℕ) : Infinite (B.Vertex i) :=
  B.infinite_vertex i

/-- Countable instance on `B.Edge i`. -/
instance instCountableEdge (i : ℕ) : Countable (B.Edge i) :=
  B.countable_edge i

/-- Finite set of incoming edges at level `i` with range `w : B.Vertex (i + 1)`. -/
noncomputable def incomingFinset (i : ℕ) (w : B.Vertex (i + 1)) : Finset (B.Edge i) :=
  (B.finite_incoming i w).toFinset

/-- Membership in `B.incomingFinset i w`. -/
@[simp, grind =]
theorem mem_incomingFinset {B : GeneralizedBratteliDiagram.{u, v}} {i : ℕ}
    {w : B.Vertex (i + 1)} {e : B.Edge i} :
    e ∈ B.incomingFinset i w ↔ B.range i e = w := by
  simp [incomingFinset]

/-- The finset `B.incomingFinset i w` is always nonempty. -/
theorem incomingFinset_nonempty (i : ℕ) (w : B.Vertex (i + 1)) :
    (B.incomingFinset i w).Nonempty := by
  obtain ⟨e, he⟩ := B.nonempty_incoming i w
  exact ⟨e, mem_incomingFinset.mpr he⟩

/-- Finite set of edges in `E_i` from `v : B.Vertex i` to `w : B.Vertex (i + 1)`. -/
noncomputable def edgeFinset (i : ℕ) (v : B.Vertex i) (w : B.Vertex (i + 1)) : Finset (B.Edge i) :=
  by classical exact (B.incomingFinset i w).filter fun e ↦ B.source i e = v

/-- Membership characterization for `B.edgeFinset i v w`. -/
@[simp, grind =]
theorem mem_edgeFinset {B : GeneralizedBratteliDiagram.{u, v}} {i : ℕ} {v : B.Vertex i}
    {w : B.Vertex (i + 1)} {e : B.Edge i} :
    e ∈ B.edgeFinset i v w ↔ B.source i e = v ∧ B.range i e = w := by
  classical
  simp [edgeFinset, and_comm]

/-- Incidence matrix entry `f^{(i)}_{w, v} = |E(v, w)|` for `w ∈ V_{i+1}` and `v ∈ V_i`. -/
@[expose]
noncomputable def incidenceMatrix (i : ℕ) (w : B.Vertex (i + 1)) (v : B.Vertex i) : ℕ :=
  (B.edgeFinset i v w).card

/-- `B.incidenceMatrix i w v = (B.edgeFinset i v w).card`. -/
@[simp, grind =]
theorem incidenceMatrix_eq_card (i : ℕ) (w : B.Vertex (i + 1)) (v : B.Vertex i) :
    B.incidenceMatrix i w v = (B.edgeFinset i v w).card := rfl

/-- For fixed `w ∈ V_{i+1}`, `B.incidenceMatrix i w` is supported on the finite set of sources of
incoming edges to `w`. -/
theorem finite_support_incidenceMatrix_row (i : ℕ) (w : B.Vertex (i + 1)) :
    {v : B.Vertex i | B.incidenceMatrix i w v ≠ 0}.Finite := by
  classical
  refine ((B.incomingFinset i w).image (B.source i)).finite_toSet.subset ?_
  intro v hv
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hv)
  rw [mem_edgeFinset] at he
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, mem_incomingFinset.mpr he.2, he.1⟩)

/-- Every row `w ∈ V_{i+1}` of `B.incidenceMatrix i` has a nonzero entry (strictly positive
incoming degree). -/
theorem exists_incidenceMatrix_pos_row (i : ℕ) (w : B.Vertex (i + 1)) :
    ∃ v : B.Vertex i, 0 < B.incidenceMatrix i w v := by
  obtain ⟨e, he⟩ := B.nonempty_incoming i w
  exact ⟨B.source i e, Finset.card_pos.mpr ⟨e, mem_edgeFinset.mpr ⟨rfl, he⟩⟩⟩

/-- Every column `v ∈ V_i` of `B.incidenceMatrix i` has a nonzero entry (strictly positive
outgoing degree). -/
theorem exists_incidenceMatrix_pos_col (i : ℕ) (v : B.Vertex i) :
    ∃ w : B.Vertex (i + 1), 0 < B.incidenceMatrix i w v := by
  obtain ⟨e, he⟩ := B.nonempty_outgoing i v
  exact ⟨B.range i e, Finset.card_pos.mpr ⟨e, mem_edgeFinset.mpr ⟨he, rfl⟩⟩⟩

end Incidence

end GeneralizedBratteliDiagram

/-! ### 2. Infinite Path Space, Topology, Metric, and Standard Borel Structure -/

/-- Infinite path space `Y_B` of a generalized Bratteli diagram `B`, consisting of sequences
`(e_i)_{i ∈ ℕ}` with `B.range i (e i) = B.source (i + 1) (e (i + 1))`. -/
@[ext]
structure PathSpace (B : GeneralizedBratteliDiagram.{u, v}) : Type v where
  /-- Coordinate edge at level `i : ℕ`. -/
  edge : ∀ i : ℕ, B.Edge i
  /-- Adjacent edges match range to source. -/
  range_eq_source' : ∀ i : ℕ, B.range i (edge i) = B.source (i + 1) (edge (i + 1))

namespace PathSpace

section BasicPath

variable {B : GeneralizedBratteliDiagram.{u, v}}

/-- Coercion from `PathSpace B` to edge sequences `∀ i : ℕ, B.Edge i`. -/
instance instCoeFun : CoeFun (PathSpace B) fun _ ↦ ∀ i : ℕ, B.Edge i :=
  ⟨PathSpace.edge⟩

/-- Injectivity of `PathSpace.edge`. -/
theorem edge_injective : Injective (PathSpace.edge : PathSpace B → ∀ i : ℕ, B.Edge i)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Matching condition along an infinite path `y : PathSpace B`. -/
@[simp]
theorem range_eq_source (y : PathSpace B) (i : ℕ) :
    B.range i (y i) = B.source (i + 1) (y (i + 1)) :=
  y.range_eq_source' i

/-- Source vertex at level `n` visited by `y : PathSpace B`. -/
def vertex (y : PathSpace B) (n : ℕ) : B.Vertex n :=
  B.source n (y n)

/-- Vertex at level `n + 1` equals the range of edge `y n`. -/
@[simp, grind =]
theorem vertex_succ (y : PathSpace B) (n : ℕ) : y.vertex (n + 1) = B.range n (y n) :=
  (y.range_eq_source n).symm

private noncomputable def nextEdge (B : GeneralizedBratteliDiagram.{u, v})
    (i : ℕ) (e : B.Edge i) :
    {e' : B.Edge (i + 1) // B.range i e = B.source (i + 1) e'} := by
  classical
  let h : ∃ e', B.source (i + 1) e' = B.range i e := B.nonempty_outgoing (i + 1) (B.range i e)
  exact ⟨Classical.choose h, (Classical.choose_spec h).symm⟩

private noncomputable def infEdgeSeq (B : GeneralizedBratteliDiagram.{u, v})
    (e₀ : B.Edge 0) : ∀ i : ℕ, B.Edge i
  | 0 => e₀
  | i + 1 => (nextEdge B i (infEdgeSeq B e₀ i)).1

/-- Every generalized Bratteli diagram has a nonempty path space. -/
instance instNonempty : Nonempty (PathSpace B) := by
  classical
  obtain ⟨w₀⟩ := (B.infinite_vertex 0).nonempty
  let e₀ : B.Edge 0 := Classical.choose (B.nonempty_outgoing 0 w₀)
  exact ⟨⟨infEdgeSeq B e₀, fun i ↦ (nextEdge B i (infEdgeSeq B e₀ i)).2⟩⟩

end BasicPath

section TopologyAndBorel

variable {B : GeneralizedBratteliDiagram.{u, v}}

/-- Canonical ultrametric space structure on `PathSpace B`, given by `dist x y = 2^{-N}` where `N`
is the first edge index where `x` and `y` differ. -/
noncomputable instance instMetricSpace : MetricSpace (PathSpace B) :=
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  let _ : MetricSpace (∀ i : ℕ, B.Edge i) := @PiNat.metricSpace B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩)
  MetricSpace.induced PathSpace.edge PathSpace.edge_injective inferInstance

/-- Formula `dist x y = (1 / 2 : ℝ) ^ PiNat.firstDiff x.edge y.edge` for distinct paths. -/
theorem dist_eq_of_ne {x y : PathSpace B} (h : x ≠ y) :
    dist x y = (1 / 2 : ℝ) ^ PiNat.firstDiff x.edge y.edge := by
  have hne : x.edge ≠ y.edge := fun heq ↦ h (edge_injective heq)
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  let _ : MetricSpace (∀ i : ℕ, B.Edge i) := @PiNat.metricSpace B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩)
  change dist x.edge y.edge = (1 / 2 : ℝ) ^ PiNat.firstDiff x.edge y.edge
  exact PiNat.dist_eq_of_ne hne

private lemma range_edge_eq :
    Set.range (PathSpace.edge : PathSpace B → ∀ i : ℕ, B.Edge i) =
      ⋂ i : ℕ, {x : ∀ j : ℕ, B.Edge j | B.range i (x i) = B.source (i + 1) (x (i + 1))} := by
  ext x
  simp only [mem_range, mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy⟩ i ↦ by rw [← hy]; exact y.range_eq_source i,
    fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private lemma isClosed_range_edge :
    @IsClosed (∀ i : ℕ, B.Edge i) (@Pi.topologicalSpace ℕ B.Edge (fun _ ↦ ⊥))
      (Set.range (PathSpace.edge : PathSpace B → ∀ i : ℕ, B.Edge i)) := by
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  rw [range_edge_eq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun x : ∀ j : ℕ, B.Edge j ↦ (x i, x (i + 1))) :=
    (continuous_apply i).prodMk (continuous_apply (i + 1))
  have hpre : {x : ∀ j : ℕ, B.Edge j | B.range i (x i) = B.source (i + 1) (x (i + 1))} =
      (fun x : ∀ j : ℕ, B.Edge j ↦ (x i, x (i + 1))) ⁻¹'
        {p : B.Edge i × B.Edge (i + 1) | B.range i p.1 = B.source (i + 1) p.2} := rfl
  rw [hpre]
  exact (isClosed_discrete _).preimage hcont

private lemma isClosedEmbedding_edge :
    @Topology.IsClosedEmbedding (PathSpace B) (∀ i : ℕ, B.Edge i) _
      (@Pi.topologicalSpace ℕ B.Edge (fun _ ↦ ⊥)) PathSpace.edge := by
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  let _ : MetricSpace (∀ i : ℕ, B.Edge i) := @PiNat.metricSpace B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩)
  have hind : Topology.IsInducing (PathSpace.edge : PathSpace B → ∀ i : ℕ, B.Edge i) := ⟨rfl⟩
  exact ⟨⟨hind, edge_injective⟩, isClosed_range_edge⟩

/-- Continuity into `PathSpace B` is equivalent to continuity of every coordinate edge map
(under discrete topology on each `B.Edge i`). -/
theorem continuous_iff_forall_discrete {Z : Type*} [TopologicalSpace Z] {f : Z → PathSpace B} :
    Continuous f ↔
      ∀ i : ℕ, @Continuous Z (B.Edge i) _ ⊥ (fun z ↦ f z i) := by
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  have hind := (isClosedEmbedding_edge (B := B)).isInducing
  rw [hind.continuous_iff]
  exact @continuous_pi_iff Z ℕ B.Edge _ (fun _ ↦ ⊥) (fun z i ↦ f z i)

/-- Every coordinate evaluation `y ↦ y i` on `PathSpace B` is continuous into discrete
`B.Edge i`. -/
theorem continuous_edge_eval (i : ℕ) :
    @Continuous (PathSpace B) (B.Edge i) _ ⊥ (fun y : PathSpace B ↦ y i) :=
  (continuous_iff_forall_discrete.mp continuous_id) i

/-- `PathSpace B` is complete in its canonical metric. -/
instance instCompleteSpace : CompleteSpace (PathSpace B) := by
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  let _ : MetricSpace (∀ i : ℕ, B.Edge i) := @PiNat.metricSpace B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩)
  have hcomp : CompleteSpace (∀ i : ℕ, B.Edge i) :=
    @PiNat.completeSpace B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩)
  have hunif : IsUniformInducing (PathSpace.edge : PathSpace B → ∀ i : ℕ, B.Edge i) :=
    ⟨rfl⟩
  exact (completeSpace_iff_isComplete_range hunif).mpr isClosed_range_edge.isComplete

private lemma discrete_secondCountableTopology {α : Type*} [Countable α] :
    @SecondCountableTopology α ⊥ := by
  let _ : TopologicalSpace α := ⊥
  let _ : DiscreteTopology α := ⟨rfl⟩
  refine ⟨⟨Set.range (fun x : α ↦ ({x} : Set α)), Set.countable_range _, ?_⟩⟩
  refine le_antisymm ?_ ?_
  · intro U _
    exact isOpen_discrete U
  · intro U _
    have hU : U = ⋃ x ∈ U, ({x} : Set α) := by ext x; simp
    rw [hU]
    exact @isOpen_biUnion _ _ (TopologicalSpace.generateFrom _) _ _
      fun x _ ↦ isOpen_generateFrom_of_mem ⟨x, rfl⟩

/-- `PathSpace B` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (PathSpace B) := by
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ i, SecondCountableTopology (B.Edge i) := fun i ↦
    @discrete_secondCountableTopology (B.Edge i) (B.countable_edge i)
  have _ : SecondCountableTopology (∀ i : ℕ, B.Edge i) := inferInstance
  exact isClosedEmbedding_edge.isInducing.secondCountableTopology

/-- `PathSpace B` is a Polish space. -/
instance instPolishSpace : PolishSpace (PathSpace B) :=
  inferInstance

/-- `PathSpace B` is zero-dimensional. -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace (PathSpace B) := by
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  let _ : MetricSpace (∀ i : ℕ, B.Edge i) := @PiNat.metricSpace B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩)
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  refine ⟨fun s ↦ ?_⟩
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hs⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    let C : Set (PathSpace B) := PathSpace.edge ⁻¹' PiNat.cylinder x.edge n
    have hC_open : IsOpen C :=
      (@PiNat.isOpen_cylinder B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩) x.edge n).preimage
        isClosedEmbedding_edge.continuous
    have hC_closed : IsClosed C := by
      have heq : C = ⋂ i ∈ Finset.range n, (fun y : PathSpace B ↦ y i) ⁻¹' {x i} := by
        ext y
        simp [C, PiNat.mem_cylinder_iff]
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
      exact (isClosed_discrete _).preimage (continuous_edge_eval i)
    refine ⟨C, ⟨⟨hC_closed, hC_open⟩, fun i _ ↦ rfl⟩, fun y hy ↦ hs ?_⟩
    rw [Metric.mem_ball]
    change dist y.edge x.edge < ε
    exact lt_of_le_of_lt ((PiNat.mem_cylinder_iff_dist_le).mp hy) hn
  · rintro ⟨C, ⟨hC_clopen, hxC⟩, hCs⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_clopen.isOpen x hxC
    exact ⟨ε, hε, fun y hy ↦ hCs (hball hy)⟩

/-- Borel measurable space on `PathSpace B`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (PathSpace B) :=
  borel (PathSpace B)

/-- `PathSpace B` is a Borel space. -/
instance instBorelSpace : BorelSpace (PathSpace B) := ⟨rfl⟩

/-- `PathSpace B` is a standard Borel space. -/
instance instStandardBorelSpace : StandardBorelSpace (PathSpace B) :=
  inferInstance

/-- Measurability into `PathSpace B` is equivalent to measurability of every coordinate edge map
into discrete `B.Edge i`. -/
theorem measurable_iff_forall_discrete {Z : Type*} [MeasurableSpace Z] {f : Z → PathSpace B} :
    Measurable f ↔
      ∀ i : ℕ, @Measurable Z (B.Edge i) _ ⊤ (fun z ↦ f z i) := by
  let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
  let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ i, SecondCountableTopology (B.Edge i) := fun i ↦
    @discrete_secondCountableTopology (B.Edge i) (B.countable_edge i)
  let _ : ∀ i, MeasurableSpace (B.Edge i) := fun _ ↦ ⊤
  have _ : ∀ i, BorelSpace (B.Edge i) := fun _ ↦ ⟨(@borel_eq_top_of_discrete _ ⊥ ⟨rfl⟩).symm⟩
  let _ : MeasurableSpace (∀ i : ℕ, B.Edge i) := MeasurableSpace.pi
  have _ : BorelSpace (∀ i : ℕ, B.Edge i) := inferInstance
  have hmeas_edge : Measurable (PathSpace.edge : PathSpace B → ∀ i : ℕ, B.Edge i) :=
    isClosedEmbedding_edge.continuous.measurable
  refine ⟨fun hf i ↦ (measurable_pi_apply i).comp (hmeas_edge.comp hf), fun hcoord ↦ ?_⟩
  have hpi : Measurable (fun z ↦ (f z).edge) := Measurable.of_eval hcoord
  have hemb : MeasurableEmbedding (PathSpace.edge : PathSpace B → ∀ i : ℕ, B.Edge i) :=
    isClosedEmbedding_edge.continuous.measurableEmbedding edge_injective
  exact hemb.measurable_comp_iff.mp hpi

/-- Every coordinate projection `y ↦ y i` on `PathSpace B` is measurable into discrete
`B.Edge i`. -/
theorem measurable_edge_eval (i : ℕ) :
    @Measurable (PathSpace B) (B.Edge i) _ ⊤ (fun y : PathSpace B ↦ y i) :=
  (measurable_iff_forall_discrete.mp measurable_id) i

end TopologyAndBorel

end PathSpace

/-! ### 3. Finite Paths and Clopen Cylinder Sets -/

namespace GeneralizedBratteliDiagram

section FinitePaths

variable (B : GeneralizedBratteliDiagram.{u, v})

/-- A finite prefix path of `n` edges `(e_0, ..., e_{n-1})` starting at level `0` (`E(V_0, V_n)`).
-/
@[ext]
structure PrefixPath (n : ℕ) : Type v where
  /-- Edge at step `j : Fin n`, lying in `B.Edge j`. -/
  edge : ∀ j : Fin n, B.Edge j
  /-- Adjacency matching along consecutive edges of the prefix path. -/
  range_eq_source' : ∀ (j : ℕ) (hj : j + 1 < n),
    B.range j (edge ⟨j, Nat.lt_of_succ_lt hj⟩) = B.source (j + 1) (edge ⟨j + 1, hj⟩)

variable {B}

/-- Adjacency matching along `p : B.PrefixPath n`. -/
@[simp]
theorem PrefixPath.range_eq_source {n : ℕ} (p : B.PrefixPath n)
    {j : ℕ} (hj : j + 1 < n) :
    B.range j (p.edge ⟨j, Nat.lt_of_succ_lt hj⟩) = B.source (j + 1) (p.edge ⟨j + 1, hj⟩) :=
  p.range_eq_source' j hj

/-- Empty prefix path of length `0`. -/
def PrefixPath.empty (B : GeneralizedBratteliDiagram.{u, v}) : B.PrefixPath 0 where
  edge j := Fin.elim0 j
  range_eq_source' _ hj := (Nat.not_lt_zero _ hj).elim

/-- Unique inhabitant of `B.PrefixPath 0`. -/
instance PrefixPath.instUniqueZero : Unique (B.PrefixPath 0) where
  default := PrefixPath.empty B
  uniq p := by ext j; exact Fin.elim0 j

/-- Single-edge prefix path of length `1`. -/
def PrefixPath.single (e : B.Edge 0) : B.PrefixPath 1 where
  edge j := cast (congrArg B.Edge (by omega)) e
  range_eq_source' _ hj := (by omega : False).elim

/-- Append an edge `e : B.Edge (n + 1)` matching the terminal vertex of `p : B.PrefixPath (n + 1)`.
-/
def PrefixPath.snoc {n : ℕ} (p : B.PrefixPath (n + 1)) (e : B.Edge (n + 1))
    (he : B.range n (p.edge ⟨n, Nat.lt_succ_self n⟩) = B.source (n + 1) e) :
    B.PrefixPath (n + 2) where
  edge j :=
    if hj : j.1 < n + 1 then p.edge ⟨j.1, hj⟩
    else cast (congrArg B.Edge (by omega)) e
  range_eq_source' j hj := by
    by_cases hjn : j = n
    · subst hjn
      have h0 : j < j + 1 := Nat.lt_succ_self j
      have h1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl (j + 1)
      simp only [h0, h1, ↓reduceDIte, cast_eq]
      exact he
    · have hj1 : j + 1 < n + 1 := by omega
      have hj0 : j < n + 1 := Nat.lt_of_succ_lt hj1
      simp only [hj0, hj1, ↓reduceDIte]
      exact p.range_eq_source hj1

/-- Drop the last edge of `p : B.PrefixPath (n + 1)`. -/
def PrefixPath.init {n : ℕ} (p : B.PrefixPath (n + 1)) : B.PrefixPath n where
  edge j := p.edge j.castSucc
  range_eq_source' _ hj := p.range_eq_source (Nat.lt_succ_of_lt hj)

/-- Initial vertex of a nonempty prefix path `p : B.PrefixPath (n + 1)`, lying in `B.Vertex 0`. -/
def PrefixPath.startVertex {n : ℕ} (p : B.PrefixPath (n + 1)) : B.Vertex 0 :=
  B.source 0 (p.edge ⟨0, Nat.succ_pos n⟩)

/-- Terminal vertex of a nonempty prefix path `p : B.PrefixPath (n + 1)`, lying in
`B.Vertex (n + 1)`. -/
def PrefixPath.endVertex {n : ℕ} (p : B.PrefixPath (n + 1)) : B.Vertex (n + 1) :=
  B.range n (p.edge ⟨n, Nat.lt_succ_self n⟩)

/-- Countability of `B.PrefixPath n`. -/
instance PrefixPath.instCountable (n : ℕ) : Countable (B.PrefixPath n) :=
  Function.Injective.countable (f := fun p : B.PrefixPath n ↦ p.edge) fun p q h ↦ by
    ext j; exact congrFun h j

/-- Extract the length-`n` prefix path of `y : PathSpace B`. -/
def PathSpace.prefixOf (y : PathSpace B) (n : ℕ) : B.PrefixPath n where
  edge j := y j
  range_eq_source' j _ := y.range_eq_source j

/-- Cylinder set `[w]` at level `0` consisting of paths starting at vertex `w : B.Vertex 0`. -/
def vertexCylinder (B : GeneralizedBratteliDiagram.{u, v}) (w : B.Vertex 0) : Set (PathSpace B) :=
  {y : PathSpace B | B.source 0 (y 0) = w}

/-- Definitional unfolding of `vertexCylinder`. -/
theorem vertexCylinder_def (B : GeneralizedBratteliDiagram.{u, v}) (w : B.Vertex 0) :
    vertexCylinder B w = {y : PathSpace B | B.source 0 (y 0) = w} := by
  ext y; exact Iff.rfl

/-- Membership characterization for `vertexCylinder`. -/
@[simp, grind =]
theorem mem_vertexCylinder_iff {w : B.Vertex 0} {y : PathSpace B} :
    y ∈ vertexCylinder B w ↔ B.source 0 (y 0) = w := Iff.rfl

/-- `vertexCylinder B w` is clopen in `PathSpace B`. -/
theorem isClopen_vertexCylinder (B : GeneralizedBratteliDiagram.{u, v}) (w : B.Vertex 0) :
    IsClopen (vertexCylinder B w) := by
  let _ : TopologicalSpace (B.Edge 0) := ⊥
  let _ : DiscreteTopology (B.Edge 0) := ⟨rfl⟩
  let _ : TopologicalSpace (B.Vertex 0) := ⊥
  let _ : DiscreteTopology (B.Vertex 0) := ⟨rfl⟩
  have hcont : Continuous (fun y : PathSpace B ↦ B.source 0 (y 0)) :=
    continuous_of_discreteTopology.comp (PathSpace.continuous_edge_eval 0)
  exact (isClopen_discrete {w}).preimage hcont

/-- `vertexCylinder B w` is measurable in `PathSpace B`. -/
theorem measurableSet_vertexCylinder (B : GeneralizedBratteliDiagram.{u, v}) (w : B.Vertex 0) :
    MeasurableSet (vertexCylinder B w) :=
  (isClopen_vertexCylinder B w).isOpen.measurableSet

/-- Pairwise disjointness of `vertexCylinder B w` across `w : B.Vertex 0`. -/
theorem pairwise_disjoint_vertexCylinder (B : GeneralizedBratteliDiagram.{u, v}) :
    Pairwise (Disjoint on vertexCylinder B) := by
  intro w₁ w₂ hne
  change Disjoint (vertexCylinder B w₁) (vertexCylinder B w₂)
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  exact hne (hy₁.symm.trans hy₂)

/-- Union of `vertexCylinder B w` over `w : B.Vertex 0` is `Set.univ`. -/
theorem iUnion_vertexCylinder (B : GeneralizedBratteliDiagram.{u, v}) :
    (⋃ w : B.Vertex 0, vertexCylinder B w) = Set.univ := by
  ext y; simp

/-- Cylinder set `[p]` of all infinite paths whose initial `n` edges agree with
`p : B.PrefixPath n`. -/
def prefixCylinder {n : ℕ} (p : B.PrefixPath n) : Set (PathSpace B) :=
  {y : PathSpace B | ∀ j : Fin n, y j = p.edge j}

/-- Definitional unfolding of `prefixCylinder`. -/
theorem prefixCylinder_def {n : ℕ} (p : B.PrefixPath n) :
    prefixCylinder p = {y : PathSpace B | ∀ j : Fin n, y j = p.edge j} := by
  ext y; exact Iff.rfl

/-- Membership characterization for `prefixCylinder`. -/
@[simp, grind =]
theorem mem_prefixCylinder_iff {n : ℕ} {p : B.PrefixPath n} {y : PathSpace B} :
    y ∈ prefixCylinder p ↔ ∀ j : Fin n, y j = p.edge j := Iff.rfl

/-- `prefixCylinder p` is clopen in `PathSpace B`. -/
theorem isClopen_prefixCylinder {n : ℕ} (p : B.PrefixPath n) : IsClopen (prefixCylinder p) := by
  have heq : prefixCylinder p =
      ⋂ j : Fin n, (fun y : PathSpace B ↦ y j) ⁻¹' {p.edge j} := by
    ext y; simp
  rw [heq]
  refine ⟨isClosed_iInter fun j ↦ ?_, isOpen_iInter_of_finite fun j ↦ ?_⟩
  · let _ : TopologicalSpace (B.Edge j) := ⊥
    let _ : DiscreteTopology (B.Edge j) := ⟨rfl⟩
    exact (isClosed_discrete _).preimage (PathSpace.continuous_edge_eval j)
  · let _ : TopologicalSpace (B.Edge j) := ⊥
    let _ : DiscreteTopology (B.Edge j) := ⟨rfl⟩
    exact (isOpen_discrete _).preimage (PathSpace.continuous_edge_eval j)

/-- `prefixCylinder p` is measurable in `PathSpace B`. -/
theorem measurableSet_prefixCylinder {n : ℕ} (p : B.PrefixPath n) :
    MeasurableSet (prefixCylinder p) :=
  (isClopen_prefixCylinder p).isOpen.measurableSet

private lemma range_cast_edge {a b : ℕ} (h : a = b) (e : B.Edge a) :
    B.range b (cast (congrArg B.Edge h) e) =
      cast (congrArg B.Vertex (congrArg (· + 1) h)) (B.range a e) := by
  subst h; rfl

private lemma source_cast_edge {a b : ℕ} (h : a = b) (e : B.Edge a) :
    B.source b (cast (congrArg B.Edge h) e) =
      cast (congrArg B.Vertex h) (B.source a e) := by
  subst h; rfl

private noncomputable def extendPrefixStep (B : GeneralizedBratteliDiagram.{u, v})
    (i : ℕ) (e : B.Edge i) :
    {e' : B.Edge (i + 1) // B.range i e = B.source (i + 1) e'} := by
  classical
  let h : ∃ e', B.source (i + 1) e' = B.range i e := B.nonempty_outgoing (i + 1) (B.range i e)
  exact ⟨Classical.choose h, (Classical.choose_spec h).symm⟩

private noncomputable def extendPrefixTail (B : GeneralizedBratteliDiagram.{u, v})
    (n : ℕ) (e₀ : B.Edge n) : ∀ k : ℕ, B.Edge (n + k)
  | 0 => e₀
  | k + 1 => (extendPrefixStep B (n + k) (extendPrefixTail B n e₀ k)).1

private lemma range_extendPrefixTail (B : GeneralizedBratteliDiagram.{u, v})
    (n : ℕ) (e₀ : B.Edge n) (k : ℕ) :
    B.range (n + k) (extendPrefixTail B n e₀ k) =
      B.source (n + k + 1) (extendPrefixTail B n e₀ (k + 1)) :=
  (extendPrefixStep B (n + k) (extendPrefixTail B n e₀ k)).2

/-- Every finite prefix path `p : B.PrefixPath n` extends to at least one infinite path in
`PathSpace B`. -/
theorem nonempty_prefixCylinder {n : ℕ} (p : B.PrefixPath n) :
    (prefixCylinder p).Nonempty := by
  cases n with
  | zero =>
    obtain ⟨y⟩ := PathSpace.instNonempty (B := B)
    exact ⟨y, fun j ↦ Fin.elim0 j⟩
  | succ n =>
    let e₀ := p.edge ⟨n, Nat.lt_succ_self n⟩
    let edgeSeq : ∀ i : ℕ, B.Edge i := fun i ↦
      if hi : i < n + 1 then p.edge ⟨i, hi⟩
      else cast (congrArg B.Edge (by omega)) (extendPrefixTail B n e₀ (i - n))
    refine ⟨⟨edgeSeq, fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · by_cases hi1 : i + 1 < n + 1
      · have hi : i < n + 1 := by omega
        dsimp only [edgeSeq]
        simp only [hi, hi1, ↓reduceDIte]
        exact p.range_eq_source (j := i) hi1
      · by_cases hi : i < n + 1
        · have hin : i = n := by omega
          subst hin
          dsimp only [edgeSeq]
          have h0 : i < i + 1 := Nat.lt_succ_self i
          have h1 : ¬ (i + 1 < i + 1) := Nat.lt_irrefl (i + 1)
          simp only [h0, h1, ↓reduceDIte]
          rw [source_cast_edge (show i + (i + 1 - i) = i + 1 by omega)]
          have hstep : B.range i e₀ = B.source (i + 1) (extendPrefixTail B i e₀ 1) :=
            range_extendPrefixTail B i e₀ 0
          rw [hstep]
          have h1 : i + 1 - i = 1 := by omega
          have hpair : ∀ (d : ℕ) (hd : d = 1) (heq : i + d = i + 1),
              B.source (i + 1) (B.extendPrefixTail i e₀ 1) =
              cast (congrArg B.Vertex heq) (B.source (i + d) (B.extendPrefixTail i e₀ d)) := by
            rintro d rfl _; rfl
          exact hpair _ h1 (by omega)
        · dsimp only [edgeSeq]
          simp only [hi, hi1, ↓reduceDIte]
          rw [range_cast_edge (show n + (i - n) = i by omega),
            source_cast_edge (show n + (i + 1 - n) = i + 1 by omega)]
          have hk : i + 1 - n = (i - n) + 1 := by omega
          have hstep := range_extendPrefixTail B n e₀ (i - n)
          have hpair : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
              (h_eq : n + k₂ = i + 1),
              cast (congrArg B.Vertex (show n + k₁ = i + 1 by rw [hk]; exact h_eq))
                (B.source (n + k₁) (extendPrefixTail B n e₀ k₁)) =
              cast (congrArg B.Vertex h_eq)
                (B.source (n + k₂) (extendPrefixTail B n e₀ k₂)) := by
            rintro k₁ k₂ rfl _; rfl
          rw [hstep]
          exact hpair _ _ hk.symm (by omega)
    · dsimp only [edgeSeq]
      simp only [j.isLt, ↓reduceDIte]

/-- Finiteness of the set of length-`(n + 1)` prefix paths terminating at a given vertex
`w : B.Vertex (n + 1)`. -/
theorem finite_prefixPath_endVertex (B : GeneralizedBratteliDiagram.{u, v}) :
    ∀ (n : ℕ) (w : B.Vertex (n + 1)),
      {p : B.PrefixPath (n + 1) | p.endVertex = w}.Finite := by
  intro n
  induction n with
  | zero =>
    intro w
    let proj : B.PrefixPath 1 → B.Edge 0 := fun p ↦ p.edge ⟨0, Nat.zero_lt_one⟩
    have hproj_inj : Injective proj := fun p q h ↦ by
      ext j; fin_cases j; exact h
    refine Set.Finite.of_finite_image (f := proj)
      ((B.incomingFinset 0 w).finite_toSet.subset ?_) hproj_inj.injOn
    rintro _ ⟨p, hp, rfl⟩
    rw [Finset.mem_coe, GeneralizedBratteliDiagram.mem_incomingFinset]
    exact hp
  | succ m ih =>
    intro w
    let split : B.PrefixPath (m + 2) → B.Edge (m + 1) × B.PrefixPath (m + 1) :=
      fun p ↦ (p.edge ⟨m + 1, Nat.lt_succ_self (m + 1)⟩, p.init)
    have hsplit_inj : Injective split := by
      intro p q h
      have h1 : p.edge ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
          q.edge ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := (Prod.mk.inj h).1
      have h2 : p.init = q.init := (Prod.mk.inj h).2
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · exact h1
      · exact congrArg (fun r : B.PrefixPath (m + 1) ↦ r.edge k) h2
    let S_prev : Set (B.PrefixPath (m + 1)) :=
      ⋃ e ∈ B.incomingFinset (m + 1) w,
        {q : B.PrefixPath (m + 1) | q.endVertex = B.source (m + 1) e}
    have hS_prev_fin : S_prev.Finite :=
      (B.incomingFinset (m + 1) w).finite_toSet.biUnion fun e _ ↦ ih (B.source (m + 1) e)
    have hpairs_fin :
        ((B.incomingFinset (m + 1) w : Set (B.Edge (m + 1))) ×ˢ S_prev).Finite :=
      (B.incomingFinset (m + 1) w).finite_toSet.prod hS_prev_fin
    refine Set.Finite.of_finite_image (f := split) (hpairs_fin.subset ?_) hsplit_inj.injOn
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, mem_iUnion₂.mpr ⟨p.edge ⟨m + 1, Nat.lt_succ_self (m + 1)⟩, ?_, ?_⟩⟩
    · rw [Finset.mem_coe, GeneralizedBratteliDiagram.mem_incomingFinset]
      exact hp
    · rw [GeneralizedBratteliDiagram.mem_incomingFinset]
      exact hp
    · exact p.range_eq_source (j := m) (Nat.lt_succ_self (m + 1))

end FinitePaths

/-! ### 4. Tail Equivalence Relation -/

section TailEquivalence

variable (B : GeneralizedBratteliDiagram.{u, v})

/-- The tail equivalence relation `R` on `PathSpace B`: two infinite paths are tail-equivalent if
their edges agree from some level `N` onward (`∃ N, ∀ i ≥ N, x i = y i`). -/
def tailEquiv : Setoid (PathSpace B) where
  r x y := ∃ N : ℕ, ∀ i : ℕ, N ≤ i → x i = y i
  iseqv :=
    { refl := fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
      symm := fun ⟨N, h⟩ ↦ ⟨N, fun i hi ↦ (h i hi).symm⟩
      trans := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦
        ⟨max N₁ N₂, fun i hi ↦ (h₁ i ((le_max_left _ _).trans hi)).trans
          (h₂ i ((le_max_right _ _).trans hi))⟩ }

/-- Definitional characterization of `tailEquiv B`. -/
@[simp, grind =]
theorem tailEquiv_iff {x y : PathSpace B} :
    tailEquiv B x y ↔ ∃ N : ℕ, ∀ i : ℕ, N ≤ i → x i = y i := Iff.rfl

private noncomputable def replacePrefix (n : ℕ) (p : B.PrefixPath (n + 1))
    (y : PathSpace B) : PathSpace B := by
  classical
  exact
    if h : p.endVertex = y.vertex (n + 1) then
      { edge := fun i ↦ if hi : i < n + 1 then p.edge ⟨i, hi⟩ else y i
        range_eq_source' := fun i ↦ by
          by_cases hi1 : i + 1 < n + 1
          · have hi : i < n + 1 := by omega
            have heq := p.range_eq_source (j := i) hi1
            simp [hi, hi1, heq]
          · by_cases hi : i < n + 1
            · have hin : i = n := by omega
              subst hin
              simp only [Nat.lt_succ_self, ↓reduceDIte, lt_self_iff_false]
              exact h
            · simp only [hi, hi1, ↓reduceDIte]
              exact y.range_eq_source i }
    else y

private lemma measurable_replacePrefix (n : ℕ) (p : B.PrefixPath (n + 1)) :
    Measurable (replacePrefix B n p) := by
  classical
  rw [PathSpace.measurable_iff_forall_discrete]
  intro i
  let _ : MeasurableSpace (B.Edge i) := ⊤
  let _ : MeasurableSpace (B.Edge (n + 1)) := ⊤
  let _ : MeasurableSpace (B.Vertex (n + 1)) := ⊤
  have hcond : MeasurableSet {y : PathSpace B | p.endVertex = y.vertex (n + 1)} := by
    have hvy : @Measurable (PathSpace B) (B.Vertex (n + 1)) _ ⊤ (fun y ↦ y.vertex (n + 1)) :=
      (measurable_of_countable (B.source (n + 1))).comp (PathSpace.measurable_edge_eval (n + 1))
    have hset : {y : PathSpace B | p.endVertex = y.vertex (n + 1)} =
        (fun y : PathSpace B ↦ y.vertex (n + 1)) ⁻¹' {p.endVertex} := by
      ext y; simp [eq_comm]
    rw [hset]
    exact hvy (measurableSet_singleton p.endVertex)
  by_cases hi : i < n + 1
  · have hfn : (fun y : PathSpace B ↦ replacePrefix B n p y i) =
        fun y ↦ if p.endVertex = y.vertex (n + 1) then p.edge ⟨i, hi⟩ else y i := by
      ext y
      dsimp only [replacePrefix]
      split_ifs with h1
      · change (if hi' : i < n + 1 then p.edge ⟨i, hi'⟩ else y i) = p.edge ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
      · rfl
    rw [hfn]
    exact Measurable.ite hcond measurable_const (PathSpace.measurable_edge_eval i)
  · have hfn : (fun y : PathSpace B ↦ replacePrefix B n p y i) =
        fun y ↦ y i := by
      ext y
      dsimp only [replacePrefix]
      split_ifs with h1
      · change (if hi' : i < n + 1 then p.edge ⟨i, hi'⟩ else y i) = y i
        simp only [hi, ↓reduceDIte]
      · rfl
    rw [hfn]
    exact PathSpace.measurable_edge_eval i

/-- `tailEquiv B` is countably measurably generated by finite prefix replacements. -/
instance instIsCountablyMeasurablyGeneratedTailEquiv :
    (tailEquiv B).IsCountablyMeasurablyGenerated := by
  classical
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Σ n : ℕ, B.PrefixPath (n + 1))
  let ψ : ℕ → PathSpace B → PathSpace B := fun k y ↦
    if h : ∃ q : Σ n : ℕ, B.PrefixPath (n + 1), enc q = k then
      replacePrefix B (Classical.choose h).1 (Classical.choose h).2 y
    else y
  refine ⟨⟨ψ, fun k ↦ ?_, fun x y ↦ ?_⟩⟩
  · dsimp only [ψ]
    split_ifs with h
    · exact measurable_replacePrefix B _ _
    · exact measurable_id
  · constructor
    · rintro ⟨N, hN⟩
      let p : B.PrefixPath (N + 1) := PathSpace.prefixOf y (N + 1)
      have hex : ∃ q : Σ n : ℕ, B.PrefixPath (n + 1), enc q = enc ⟨N, p⟩ := ⟨⟨N, p⟩, rfl⟩
      have hch : Classical.choose hex = ⟨N, p⟩ := henc (Classical.choose_spec hex)
      refine ⟨enc ⟨N, p⟩, ?_⟩
      dsimp only [ψ]
      rw [dite_eq_left_of_eq_true (eq_true hex), hch]
      have hend : p.endVertex = x.vertex (N + 1) := by
        dsimp only [PrefixPath.endVertex, p, PathSpace.prefixOf, PathSpace.vertex]
        exact (y.range_eq_source N).trans
          (congrArg (B.source (N + 1)) (hN (N + 1) (Nat.le_succ N)).symm)
      ext i
      dsimp only [replacePrefix]
      rw [dite_eq_left_of_eq_true (eq_true hend)]
      by_cases hi : i < N + 1
      · simp [hi, p, PathSpace.prefixOf]
      · simp [hi, hN i (by omega)]
    · rintro ⟨k, rfl⟩
      dsimp only [ψ]
      split_ifs with h
      · rcases hq : Classical.choose h with ⟨n, p⟩
        refine ⟨n + 1, fun i hi ↦ ?_⟩
        dsimp only [replacePrefix]
        split_ifs with hend
        · simp [show ¬ (i < n + 1) by omega]
        · rfl
      · exact ⟨0, fun _ _ ↦ rfl⟩

/-- `tailEquiv B` is a countable Borel equivalence relation on `PathSpace B`. -/
instance instIsCountableBorelTailEquiv : (tailEquiv B).IsCountableBorel :=
  Setoid.IsCountablyMeasurablyGenerated.isCountableBorel

end TailEquivalence

/-! ### 5. Telescoping of Generalized Bratteli Diagrams -/

section Telescoping

variable (B : GeneralizedBratteliDiagram.{u, v})

/-- Telescoping of a generalized Bratteli diagram `B` along a strictly increasing sequence
`k : ℕ → ℕ` with `k 0 = 0`. Vertices at level `m` are `B.Vertex (k m)` and edges at level `m` are
finite path segments of length `k (m + 1) - k m` from `B.Vertex (k m)` to `B.Vertex (k (m + 1))`.
-/
@[ext]
structure TelescopeEdge (k : ℕ → ℕ) (hk : StrictMono k) (m : ℕ) : Type v where
  /-- Underlying path segment of length `k (m + 1) - k m` starting at level `k m`. -/
  edge : ∀ j : Fin (k (m + 1) - k m), B.Edge (k m + j.1)
  /-- Adjacency matching along consecutive edges. -/
  range_eq_source' : ∀ (j : ℕ) (hj : j + 1 < k (m + 1) - k m),
    B.range (k m + j) (edge ⟨j, Nat.lt_of_succ_lt hj⟩) =
      B.source (k m + (j + 1)) (edge ⟨j + 1, hj⟩)

/-- Initial vertex of a telescoped edge `e : B.TelescopeEdge k hk m`, in `B.Vertex (k m)`. -/
def TelescopeEdge.sourceVertex {k : ℕ → ℕ} {hk : StrictMono k} {m : ℕ}
    (e : B.TelescopeEdge k hk m) : B.Vertex (k m) :=
  B.source (k m) (e.edge ⟨0, Nat.sub_pos_of_lt (hk (Nat.lt_succ_self m))⟩)

/-- Terminal vertex of a telescoped edge `e : B.TelescopeEdge k hk m`, in `B.Vertex (k (m + 1))`. -/
def TelescopeEdge.rangeVertex {k : ℕ → ℕ} {hk : StrictMono k} {m : ℕ}
    (e : B.TelescopeEdge k hk m) : B.Vertex (k (m + 1)) :=
  have hpos : 0 < k (m + 1) - k m := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self m))
  have heq : k m + (k (m + 1) - k m - 1) + 1 = k (m + 1) := by
    have := hk (Nat.lt_succ_self m); omega
  cast (congrArg B.Vertex heq)
    (B.range (k m + (k (m + 1) - k m - 1))
      (e.edge ⟨k (m + 1) - k m - 1, Nat.sub_lt hpos zero_lt_one⟩))

/-- Construct a telescoped edge from a slice `i ↦ y i` of an infinite path `y : PathSpace B`. -/
def PathSpace.toTelescopeEdge {k : ℕ → ℕ} {hk : StrictMono k} (y : PathSpace B) (m : ℕ) :
    B.TelescopeEdge k hk m where
  edge j := y (k m + j.1)
  range_eq_source' j _ := y.range_eq_source (k m + j)

private lemma cast_edge_apply {a b : ℕ} (h : a = b) (f : ∀ i : ℕ, B.Edge i) :
    cast (congrArg B.Edge h) (f a) = f b := by
  subst h; rfl

private lemma cast_vertex_apply {a b : ℕ} (h : a = b) (f : ∀ i : ℕ, B.Vertex i) :
    cast (congrArg B.Vertex h) (f a) = f b := by
  subst h; rfl

/-- Extend any finite path segment of length `len` starting at `v : B.Vertex m` to a matching
segment of length `len + 1`. -/
private noncomputable def extendSegmentRight (m : ℕ) :
    ∀ (len : ℕ) (v : B.Vertex m),
      {e : ∀ j : Fin (len + 1), B.Edge (m + j.1) //
        B.source m (e ⟨0, Nat.succ_pos len⟩) = v ∧
        ∀ (j : ℕ) (hj : j + 1 < len + 1),
          B.range (m + j) (e ⟨j, Nat.lt_of_succ_lt hj⟩) =
            B.source (m + (j + 1)) (e ⟨j + 1, hj⟩)}
  | 0, v => by
    classical
    let h : ∃ e, B.source m e = v := B.nonempty_outgoing m v
    refine ⟨fun _ ↦ cast (congrArg B.Edge (by omega)) (Classical.choose h), ?_,
      fun _ hj ↦ (by omega : False).elim⟩
    have h0 : B.source (m + (0 : Fin 1).1)
        (cast (congrArg B.Edge (by omega : m + (0 : Fin 1).1 = m)) (Classical.choose h)) =
        B.source m (Classical.choose h) := by
      generalize_proofs hp
      cases hp
      rfl
    exact h0.trans (Classical.choose_spec h)
  | len + 1, v => by
    classical
    obtain ⟨prev, hstart, hadj⟩ := extendSegmentRight m len v
    let last_r := B.range (m + len) (prev ⟨len, Nat.lt_succ_self len⟩)
    let h : ∃ e, B.source (m + (len + 1)) e = last_r :=
      B.nonempty_outgoing (m + (len + 1)) last_r
    let ext : ∀ j : Fin (len + 2), B.Edge (m + j.1) := fun j ↦
      if hj : j.1 < len + 1 then prev ⟨j.1, hj⟩
      else cast (congrArg B.Edge (by omega)) (Classical.choose h)
    refine ⟨ext, ?_, ?_⟩
    · have h0 : ext ⟨0, Nat.succ_pos (len + 1)⟩ = prev ⟨0, Nat.succ_pos len⟩ := by
        dsimp only [ext]
        simp only [Nat.succ_pos len, ↓reduceDIte]
      rw [h0]
      exact hstart
    · intro j hj
      by_cases hjlen : j = len
      · subst hjlen
        have hev1 : ext ⟨j, Nat.lt_of_succ_lt hj⟩ = prev ⟨j, Nat.lt_succ_self j⟩ := by
          dsimp only [ext]; simp only [Nat.lt_succ_self j, ↓reduceDIte]
        have hev2 : ext ⟨j + 1, hj⟩ =
            cast (congrArg B.Edge (show m + (j + 1) = m + (j + 1) from rfl))
              (Classical.choose h) := by
          dsimp only [ext]; simp only [lt_self_iff_false, ↓reduceDIte]
        rw [hev1, hev2, cast_eq]
        exact (Classical.choose_spec h).symm
      · have hj1 : j + 1 < len + 1 := by omega
        have hj0 : j < len + 1 := Nat.lt_of_succ_lt hj1
        have hev1 : ext ⟨j, Nat.lt_of_succ_lt hj⟩ = prev ⟨j, hj0⟩ := by
          dsimp only [ext]; simp only [hj0, ↓reduceDIte]
        have hev2 : ext ⟨j + 1, hj⟩ = prev ⟨j + 1, hj1⟩ := by
          dsimp only [ext]; simp only [hj1, ↓reduceDIte]
        rw [hev1, hev2]
        exact hadj j hj1

private noncomputable def buildSegmentLeft (m : ℕ) :
    ∀ (r : ℕ) (u : B.Vertex (m + (r + 1))),
      {s : ∀ j : Fin (r + 1), B.Edge (m + j.1) //
        (∀ (j : ℕ) (hj : j + 1 < r + 1),
          B.range (m + j) (s ⟨j, Nat.lt_of_succ_lt hj⟩) =
            B.source (m + (j + 1)) (s ⟨j + 1, hj⟩)) ∧
        B.range (m + r) (s ⟨r, Nat.lt_succ_self r⟩) = u}
  | 0, u => by
    classical
    let h : ∃ e, B.range m e = u := B.nonempty_incoming m u
    refine ⟨fun _ ↦ cast (congrArg B.Edge (by omega)) (Classical.choose h),
      fun _ hj ↦ (by omega : False).elim, ?_⟩
    have h0 : B.range (m + (0 : Fin 1).1)
        (cast (congrArg B.Edge (by omega : m + (0 : Fin 1).1 = m)) (Classical.choose h)) =
        B.range m (Classical.choose h) := by
      generalize_proofs hp
      cases hp
      rfl
    exact h0.trans (Classical.choose_spec h)
  | r + 1, u => by
    classical
    let hlast : ∃ e, B.range (m + (r + 1)) e = u := B.nonempty_incoming (m + (r + 1)) u
    let elast := Classical.choose hlast
    obtain ⟨prev, hadj, hend⟩ := buildSegmentLeft m r (B.source (m + (r + 1)) elast)
    let ext : ∀ j : Fin (r + 2), B.Edge (m + j.1) := fun j ↦
      if hj : j.1 < r + 1 then prev ⟨j.1, hj⟩
      else cast (congrArg B.Edge (by omega)) elast
    refine ⟨ext, ?_, ?_⟩
    · intro j hj
      by_cases hjr : j = r
      · subst hjr
        have hev1 : ext ⟨j, Nat.lt_of_succ_lt hj⟩ = prev ⟨j, Nat.lt_succ_self j⟩ := by
          dsimp only [ext]; simp only [Nat.lt_succ_self j, ↓reduceDIte]
        have hev2 : ext ⟨j + 1, hj⟩ =
            cast (congrArg B.Edge (show m + (j + 1) = m + (j + 1) from rfl)) elast := by
          dsimp only [ext]; simp only [lt_self_iff_false, ↓reduceDIte]
        rw [hev1, hev2, cast_eq]
        exact hend
      · have hj1 : j + 1 < r + 1 := by omega
        have hj0 : j < r + 1 := Nat.lt_of_succ_lt hj1
        have hev1 : ext ⟨j, Nat.lt_of_succ_lt hj⟩ = prev ⟨j, hj0⟩ := by
          dsimp only [ext]; simp only [hj0, ↓reduceDIte]
        have hev2 : ext ⟨j + 1, hj⟩ = prev ⟨j + 1, hj1⟩ := by
          dsimp only [ext]; simp only [hj1, ↓reduceDIte]
        rw [hev1, hev2]
        exact hadj j hj1
    · have hev : ext ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ =
          cast (congrArg B.Edge (show m + (r + 1) = m + (r + 1) from rfl)) elast := by
        dsimp only [ext]; simp only [lt_self_iff_false, ↓reduceDIte]
      rw [hev, cast_eq]
      exact Classical.choose_spec hlast

private lemma finite_segment_endVertex (m : ℕ) :
    ∀ (d : ℕ) (u : B.Vertex (m + (d + 1))),
      {s : ∀ j : Fin (d + 1), B.Edge (m + j.1) |
        (∀ (j : ℕ) (hj : j + 1 < d + 1),
          B.range (m + j) (s ⟨j, Nat.lt_of_succ_lt hj⟩) =
            B.source (m + (j + 1)) (s ⟨j + 1, hj⟩)) ∧
        B.range (m + d) (s ⟨d, Nat.lt_succ_self d⟩) = u}.Finite := by
  intro d
  induction d with
  | zero =>
    intro u
    let proj : (∀ j : Fin 1, B.Edge (m + j.1)) → B.Edge m := fun s ↦ s ⟨0, Nat.zero_lt_one⟩
    have hproj_inj : Injective proj := fun s₁ s₂ h ↦ by
      ext j; fin_cases j; exact h
    refine Set.Finite.of_finite_image (f := proj)
      ((B.incomingFinset m u).finite_toSet.subset ?_) hproj_inj.injOn
    rintro _ ⟨s, hs, rfl⟩
    rw [Finset.mem_coe, GeneralizedBratteliDiagram.mem_incomingFinset]
    exact hs.2
  | succ d ih =>
    intro u
    let split : (∀ j : Fin (d + 2), B.Edge (m + j.1)) →
        B.Edge (m + (d + 1)) × (∀ j : Fin (d + 1), B.Edge (m + j.1)) :=
      fun s ↦ (s ⟨d + 1, Nat.lt_succ_self (d + 1)⟩, fun j ↦ s j.castSucc)
    have hsplit_inj : Injective split := by
      intro s₁ s₂ h
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · exact (Prod.mk.inj h).1
      · exact congrFun (Prod.mk.inj h).2 k
    let S_prev : Set (∀ j : Fin (d + 1), B.Edge (m + j.1)) :=
      ⋃ e ∈ B.incomingFinset (m + (d + 1)) u,
        {r : ∀ j : Fin (d + 1), B.Edge (m + j.1) |
          (∀ (j : ℕ) (hj : j + 1 < d + 1),
            B.range (m + j) (r ⟨j, Nat.lt_of_succ_lt hj⟩) =
              B.source (m + (j + 1)) (r ⟨j + 1, hj⟩)) ∧
          B.range (m + d) (r ⟨d, Nat.lt_succ_self d⟩) = B.source (m + (d + 1)) e}
    have hS_prev_fin : S_prev.Finite :=
      (B.incomingFinset (m + (d + 1)) u).finite_toSet.biUnion fun e _ ↦
        ih (B.source (m + (d + 1)) e)
    have hpairs_fin :
        ((B.incomingFinset (m + (d + 1)) u : Set (B.Edge (m + (d + 1)))) ×ˢ S_prev).Finite :=
      (B.incomingFinset (m + (d + 1)) u).finite_toSet.prod hS_prev_fin
    refine Set.Finite.of_finite_image (f := split) (hpairs_fin.subset ?_) hsplit_inj.injOn
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, mem_iUnion₂.mpr ⟨s ⟨d + 1, Nat.lt_succ_self (d + 1)⟩, ?_, ?_, ?_⟩⟩
    · rw [Finset.mem_coe, GeneralizedBratteliDiagram.mem_incomingFinset]
      exact hs.2
    · rw [GeneralizedBratteliDiagram.mem_incomingFinset]
      exact hs.2
    · intro j hj
      exact hs.1 j (Nat.lt_succ_of_lt hj)
    · exact hs.1 d (Nat.lt_succ_self (d + 1))

private lemma range_eq_of_idx_eq (m j₁ j₂ : ℕ) (hj : j₁ = j₂)
    (e₁ : B.Edge (m + j₁)) (e₂ : B.Edge (m + j₂))
    (he : cast (congrArg B.Edge (congrArg (m + ·) hj)) e₁ = e₂)
    (u : B.Vertex (m + j₂ + 1))
    (hu : cast (congrArg B.Vertex (by omega : m + j₁ + 1 = m + j₂ + 1))
      (B.range (m + j₁) e₁) = u) :
    B.range (m + j₂) e₂ = u := by
  subst hj; subst he; exact hu

private lemma edge_fin_cast {n : ℕ} (m : ℕ) (f : ∀ j : Fin n, B.Edge (m + j.1))
    (a b : Fin n) (hab : a = b) :
    cast (congrArg B.Edge (congrArg (m + ·) (congrArg Fin.val hab))) (f a) = f b := by
  subst hab; rfl

private lemma finite_telescopeEdge_rangeVertex (k : ℕ → ℕ) (hk : StrictMono k) (m : ℕ)
    (w : B.Vertex (k (m + 1))) :
    {e : B.TelescopeEdge k hk m | e.rangeVertex = w}.Finite := by
  let len := k (m + 1) - k m
  have hlen : 0 < len := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self m))
  obtain ⟨d, hd⟩ : ∃ d : ℕ, len = d + 1 := ⟨len - 1, by omega⟩
  have heq_vert : k m + (d + 1) = k (m + 1) := by omega
  let u : B.Vertex (k m + (d + 1)) := cast (congrArg B.Vertex heq_vert.symm) w
  let toSeg : B.TelescopeEdge k hk m → ∀ j : Fin (d + 1), B.Edge (k m + j.1) :=
    fun e j ↦ e.edge ⟨j.1, by omega⟩
  have htoSeg_inj : Injective toSeg := by
    intro e₁ e₂ h
    ext j
    exact congrFun h ⟨j.1, by omega⟩
  refine Set.Finite.of_finite_image (f := toSeg)
    ((finite_segment_endVertex B (k m) d u).subset ?_) htoSeg_inj.injOn
  rintro _ ⟨e, he, rfl⟩
  refine ⟨fun j hj ↦ e.range_eq_source' j (by omega), ?_⟩
  have h1 : e.rangeVertex = w := he
  dsimp only [TelescopeEdge.rangeVertex, toSeg, u] at h1 ⊢
  have hj : k (m + 1) - k m - 1 = d := by omega
  have heq_end : k m + (k (m + 1) - k m - 1) + 1 = k (m + 1) := by
    have := hk (Nat.lt_succ_self m); simp only [Nat.succ_eq_add_one] at this; omega
  have hcast : ∀ (a b c : ℕ) (hab : a = b) (hbc : b = c) (hac : a = c) (x : B.Vertex a),
      cast (congrArg B.Vertex hac) x =
      cast (congrArg B.Vertex hbc) (cast (congrArg B.Vertex hab) x) := by
    rintro a _ _ rfl rfl _ x; rfl
  have hfin_idx : k (m + 1) - k m - 1 < k (m + 1) - k m :=
    Nat.sub_lt (Nat.sub_pos_of_lt (hk (Nat.lt_succ_self m))) zero_lt_one
  refine range_eq_of_idx_eq B (k m) (k (m + 1) - k m - 1) d hj
    (e.edge ⟨k (m + 1) - k m - 1, hfin_idx⟩)
    (e.edge ⟨d, by omega⟩)
    (edge_fin_cast B (k m) e.edge
      ⟨k (m + 1) - k m - 1, hfin_idx⟩ ⟨d, by omega⟩ (Fin.ext hj)) _ ?_
  exact (hcast _ (k (m + 1)) (k m + (d + 1)) heq_end heq_vert.symm (by omega) _).trans
    (congrArg (cast (congrArg B.Vertex heq_vert.symm)) h1)

/-- The telescoped generalized Bratteli diagram `B.telescope k hk` along a strictly increasing
level sequence `k : ℕ → ℕ`. -/
noncomputable def telescope (k : ℕ → ℕ) (hk : StrictMono k) :
    GeneralizedBratteliDiagram.{u, v} where
  Vertex m := B.Vertex (k m)
  Edge m := B.TelescopeEdge k hk m
  source _ e := e.sourceVertex
  range _ e := e.rangeVertex
  countable_vertex m := B.countable_vertex (k m)
  infinite_vertex m := B.infinite_vertex (k m)
  countable_edge m :=
    Function.Injective.countable (f := fun e : B.TelescopeEdge k hk m ↦ e.edge) fun e₁ e₂ h ↦ by
      ext j; exact congrFun h j
  nonempty_outgoing m w := by
    let len := k (m + 1) - k m
    have hlen : 0 < len := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self m))
    obtain ⟨d, hd⟩ : ∃ d : ℕ, len = d + 1 := ⟨len - 1, by omega⟩
    obtain ⟨seg, hstart, hadj⟩ := extendSegmentRight B (k m) d w
    refine ⟨⟨fun j ↦ seg ⟨j.1, by omega⟩, fun j hj ↦ hadj j (by omega)⟩, ?_⟩
    dsimp only [TelescopeEdge.sourceVertex]
    convert hstart
  nonempty_incoming m w := by
    have hlen : 0 < k (m + 1) - k m := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self m))
    let d := k (m + 1) - k m - 1
    have hd : k (m + 1) - k m = d + 1 := by omega
    have heq_vert : k m + (d + 1) = k (m + 1) := by omega
    let u : B.Vertex (k m + (d + 1)) := cast (congrArg B.Vertex heq_vert.symm) w
    obtain ⟨s, hadj, hend⟩ := buildSegmentLeft B (k m) d u
    refine ⟨⟨fun j ↦ s ⟨j.1, by omega⟩, fun j hj ↦ hadj j (by omega)⟩, ?_⟩
    dsimp only [TelescopeEdge.rangeVertex]
    have heq_end : k m + (k (m + 1) - k m - 1) + 1 = k (m + 1) := by
      have := hk (Nat.lt_succ_self m); omega
    have hcast : ∀ (a : ℕ) (hab : a = k (m + 1)) (x : B.Vertex a),
        x = cast (congrArg B.Vertex hab.symm) w → cast (congrArg B.Vertex hab) x = w := by
      rintro a rfl x hx; exact hx
    exact hcast _ heq_end _ hend
  finite_incoming m w := finite_telescopeEdge_rangeVertex B k hk m w

private noncomputable def telescopeLevel {k : ℕ → ℕ} (hk : StrictMono k) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨i, lt_of_le_of_lt (hk.id_le i) (hk (Nat.lt_succ_self i))⟩ :
    ∃ m : ℕ, i < k (m + 1))

private lemma lt_telescopeLevel_succ {k : ℕ → ℕ} (hk : StrictMono k) (i : ℕ) :
    i < k (telescopeLevel hk i + 1) := by
  classical
  exact Nat.find_spec (⟨i, lt_of_le_of_lt (hk.id_le i) (hk (Nat.lt_succ_self i))⟩ :
    ∃ m : ℕ, i < k (m + 1))

private lemma telescopeLevel_le {k : ℕ → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0) (i : ℕ) :
    k (telescopeLevel hk i) ≤ i := by
  classical
  let hex : ∃ m : ℕ, i < k (m + 1) :=
    ⟨i, lt_of_le_of_lt (hk.id_le i) (hk (Nat.lt_succ_self i))⟩
  have hdef : telescopeLevel hk i = Nat.find hex := by
    simp only [telescopeLevel]
  cases h : Nat.find hex with
  | zero =>
    rw [hdef, h, hk0]
    exact Nat.zero_le i
  | succ m =>
    rw [hdef, h]
    have hlt : m < Nat.find hex := by omega
    exact not_lt.mp (Nat.find_min hex hlt)

private lemma telescopeLevel_eq_of_bounds {k : ℕ → ℕ} (hk : StrictMono k)
    {i m : ℕ} (hlo : k m ≤ i) (hhi : i < k (m + 1)) :
    telescopeLevel hk i = m := by
  classical
  let hex : ∃ n : ℕ, i < k (n + 1) :=
    ⟨i, lt_of_le_of_lt (hk.id_le i) (hk (Nat.lt_succ_self i))⟩
  have hdef : telescopeLevel hk i = Nat.find hex := by
    simp only [telescopeLevel]
  rw [hdef]
  apply le_antisymm
  · exact Nat.find_min' hex hhi
  · by_contra hlt
    have hspec : i < k (Nat.find hex + 1) := Nat.find_spec hex
    have hle : k (Nat.find hex + 1) ≤ k m := hk.monotone (by omega)
    omega

private noncomputable def telescopeBlock {k : ℕ → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0) (i : ℕ) :
    Σ m : ℕ, Fin (k (m + 1) - k m) :=
  let m := telescopeLevel hk i
  have hm_hi : i < k (m + 1) := lt_telescopeLevel_succ hk i
  have hm_lo : k m ≤ i := telescopeLevel_le hk hk0 i
  ⟨m, ⟨i - k m, by omega⟩⟩

private lemma telescopeBlock_fst_add_snd {k : ℕ → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0) (i : ℕ) :
    k (telescopeBlock hk hk0 i).1 + (telescopeBlock hk hk0 i).2.1 = i := by
  have hm_lo : k (telescopeLevel hk i) ≤ i := telescopeLevel_le hk hk0 i
  dsimp only [telescopeBlock]
  omega

private lemma telescopeBlock_eq_of_bounds {k : ℕ → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {i m : ℕ} (hlo : k m ≤ i) (hhi : i < k (m + 1)) :
    telescopeBlock hk hk0 i = ⟨m, ⟨i - k m, by omega⟩⟩ := by
  have hm_eq : telescopeLevel hk i = m := telescopeLevel_eq_of_bounds hk hlo hhi
  dsimp only [telescopeBlock]
  generalize_proofs hp1 hp2
  subst hm_eq
  rfl

private lemma telescopeBlock_add {k : ℕ → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    (m : ℕ) (j : Fin (k (m + 1) - k m)) :
    telescopeBlock hk hk0 (k m + j.1) = ⟨m, j⟩ := by
  have hb := telescopeBlock_eq_of_bounds hk hk0 (i := k m + j.1) (m := m)
    (by omega) (by have := j.isLt; omega)
  rw [hb]
  ext <;> simp

private lemma telescope_last_step (k : ℕ → ℕ) (hk : StrictMono k)
    (z : PathSpace (B.telescope k hk)) (m : ℕ) (j : Fin (k (m + 1) - k m))
    (hj : j.1 = k (m + 1) - k m - 1) :
    cast (congrArg B.Vertex (show k m + j.1 + 1 = k (m + 1) by
        have := hk (Nat.lt_succ_self m); omega))
      (B.range (k m + j.1) ((z m).edge j)) =
    B.source (k (m + 1)) ((z (m + 1)).edge
      ⟨0, Nat.sub_pos_of_lt (hk (Nat.lt_succ_self (m + 1)))⟩) := by
  have hlt : k m < k (m + 1) := hk (Nat.lt_succ_self m)
  have hj_eq : j = ⟨k (m + 1) - k m - 1, Nat.sub_lt (Nat.sub_pos_of_lt hlt) zero_lt_one⟩ :=
    Fin.ext hj
  subst hj_eq
  exact z.range_eq_source m

private lemma telescope_inv_adj_aux (k : ℕ → ℕ) (hk : StrictMono k) (hk0 : k 0 = 0)
    (z : PathSpace (B.telescope k hk)) (i : ℕ)
    (b b1 : Σ m : ℕ, Fin (k (m + 1) - k m))
    (hb1_def : b1 = telescopeBlock hk hk0 (i + 1))
    (hb_eq : k b.1 + b.2.1 = i)
    (hb1_eq : k b1.1 + b1.2.1 = i + 1) :
    cast (congrArg B.Vertex (congrArg (· + 1) hb_eq))
      (B.range (k b.1 + b.2.1) ((z b.1).edge b.2)) =
    cast (congrArg B.Vertex hb1_eq)
      (B.source (k b1.1 + b1.2.1) ((z b1.1).edge b1.2)) := by
  have hm_lo : k b.1 ≤ i := by omega
  have hm_hi : i < k (b.1 + 1) := by have := b.2.isLt; omega
  by_cases hstep : i + 1 < k (b.1 + 1)
  · have hlt_sub : b.2.1 + 1 < k (b.1 + 1) - k b.1 := by
      have := hk (Nat.lt_succ_self b.1); simp only [Nat.succ_eq_add_one] at this; omega
    have hb1_eq' : telescopeBlock hk hk0 (i + 1) = ⟨b.1, ⟨b.2.1 + 1, hlt_sub⟩⟩ := by
      rw [telescopeBlock_eq_of_bounds hk hk0 (i := i + 1) (m := b.1) (by omega) hstep]
      ext
      · rfl
      · exact heq_of_eq (Fin.ext (by dsimp; omega))
    have hb1_val : b1 = ⟨b.1, ⟨b.2.1 + 1, hlt_sub⟩⟩ := hb1_def.trans hb1_eq'
    subst hb1_val
    have hsrc := (z b.1).range_eq_source' b.2.1 (by omega)
    have hidx : (⟨b.2.1, Nat.lt_of_succ_lt (by omega : b.2.1 + 1 < k (b.1 + 1) - k b.1)⟩ :
        Fin (k (b.1 + 1) - k b.1)) = b.2 := by ext; rfl
    have hsrc' : B.range (k b.1 + b.2.1) ((z b.1).edge b.2) =
        B.source (k b.1 + (b.2.1 + 1)) ((z b.1).edge ⟨b.2.1 + 1, by omega⟩) := by
      cases hidx; exact hsrc
    have hcast : ∀ (u v : ℕ) (hu : u = i + 1) (hv : v = i + 1) (huv : u = v) (x : B.Vertex u),
        cast (congrArg B.Vertex hu) x =
        cast (congrArg B.Vertex hv) (cast (congrArg B.Vertex huv) x) := by
      rintro u _ rfl hv rfl x; rfl
    exact (hcast _ _ (congrArg (· + 1) hb_eq) hb1_eq (by omega) _).trans
      (congrArg (cast (congrArg B.Vertex hb1_eq)) hsrc')
  · have hi1 : i + 1 = k (b.1 + 1) := by omega
    have hlen1 : 0 < k (b.1 + 1 + 1) - k (b.1 + 1) :=
      Nat.sub_pos_of_lt (hk (Nat.lt_succ_self (b.1 + 1)))
    have hb1_eq' : telescopeBlock hk hk0 (i + 1) = ⟨b.1 + 1, ⟨0, hlen1⟩⟩ := by
      rw [telescopeBlock_eq_of_bounds hk hk0 (i := i + 1) (m := b.1 + 1)
        (by omega) (by omega)]
      ext
      · rfl
      · exact heq_of_eq (Fin.ext (by dsimp; omega))
    have hb1_val : b1 = ⟨b.1 + 1, ⟨0, hlen1⟩⟩ := hb1_def.trans hb1_eq'
    subst hb1_val
    have hzr' := telescope_last_step B k hk z b.1 b.2 (by omega)
    have hcast2 : ∀ (u v w_n : ℕ) (huv : u = v) (hvw : v = w_n) (huw : u = w_n) (x : B.Vertex u),
        cast (congrArg B.Vertex huw) x =
        cast (congrArg B.Vertex hvw) (cast (congrArg B.Vertex huv) x) := by
      rintro u _ _ rfl rfl _ x; rfl
    exact (hcast2 _ (k (b.1 + 1)) (i + 1) (by omega) (by omega) (congrArg (· + 1) hb_eq) _).trans
      (congrArg (cast (congrArg B.Vertex (by omega))) hzr')

private lemma telescope_inv_adj (k : ℕ → ℕ) (hk : StrictMono k) (hk0 : k 0 = 0)
    (z : PathSpace (B.telescope k hk)) (i : ℕ) :
    B.range i (cast (congrArg B.Edge (telescopeBlock_fst_add_snd hk hk0 i))
      ((z (telescopeBlock hk hk0 i).1).edge (telescopeBlock hk hk0 i).2)) =
    B.source (i + 1) (cast (congrArg B.Edge (telescopeBlock_fst_add_snd hk hk0 (i + 1)))
      ((z (telescopeBlock hk hk0 (i + 1)).1).edge (telescopeBlock hk hk0 (i + 1)).2)) := by
  have hb_eq : k (telescopeBlock hk hk0 i).1 + (telescopeBlock hk hk0 i).2.1 = i :=
    telescopeBlock_fst_add_snd hk hk0 i
  have hb1_eq : k (telescopeBlock hk hk0 (i + 1)).1 + (telescopeBlock hk hk0 (i + 1)).2.1 = i + 1 :=
    telescopeBlock_fst_add_snd hk hk0 (i + 1)
  rw [range_cast_edge hb_eq, source_cast_edge hb1_eq]
  exact telescope_inv_adj_aux B k hk hk0 z i
    (telescopeBlock hk hk0 i) (telescopeBlock hk hk0 (i + 1)) rfl hb_eq hb1_eq

/-- Canonical homeomorphism `PathSpace B ≃ₜ PathSpace (B.telescope k hk)` whenever `k 0 = 0` and
`StrictMono k`. -/
noncomputable def telescopeHomeomorph (k : ℕ → ℕ) (hk : StrictMono k) (hk0 : k 0 = 0) :
    PathSpace B ≃ₜ PathSpace (B.telescope k hk) where
  toFun y :=
    { edge := fun m ↦ PathSpace.toTelescopeEdge B y m
      range_eq_source' := fun m ↦ by
        dsimp only [telescope, TelescopeEdge.rangeVertex, TelescopeEdge.sourceVertex,
          PathSpace.toTelescopeEdge]
        have hlt := hk (Nat.lt_succ_self m)
        simp only [Nat.succ_eq_add_one] at hlt
        have heq : k m + (k (m + 1) - k m - 1) + 1 = k (m + 1) := by omega
        rw [y.range_eq_source (k m + (k (m + 1) - k m - 1))]
        exact cast_vertex_apply B heq (fun n ↦ B.source n (y n)) }
  invFun z :=
    { edge := fun i ↦
        let b := telescopeBlock hk hk0 i
        cast (congrArg B.Edge (telescopeBlock_fst_add_snd hk hk0 i)) ((z b.1).edge b.2)
      range_eq_source' := telescope_inv_adj B k hk hk0 z }
  left_inv y := by
    ext i
    dsimp only [PathSpace.toTelescopeEdge]
    exact cast_edge_apply B (telescopeBlock_fst_add_snd hk hk0 i) y.edge
  right_inv z := by
    ext m
    exact TelescopeEdge.ext (funext fun j ↦ by
      dsimp only [PathSpace.toTelescopeEdge]
      have hb := telescopeBlock_add hk hk0 m j
      have hpair : ∀ (p q : Σ m : ℕ, Fin (k (m + 1) - k m)) (hpq : p = q)
          (h_eq : k q.1 + q.2.1 = k m + j.1),
          cast (congrArg B.Edge (show k p.1 + p.2.1 = k m + j.1 by rw [hpq]; exact h_eq))
            ((z p.1).edge p.2) =
          cast (congrArg B.Edge h_eq) ((z q.1).edge q.2) := by
        rintro p q rfl _; rfl
      exact (hpair _ _ hb rfl).trans (cast_eq _ _))
  continuous_toFun := by
    rw [PathSpace.continuous_iff_forall_discrete]
    intro m
    let _ : TopologicalSpace ((B.telescope k hk).Edge m) := ⊥
    let _ : DiscreteTopology ((B.telescope k hk).Edge m) := ⟨rfl⟩
    rw [@continuous_discrete_rng _ _ _ ⊥]
    intro e
    change IsOpen ({y : PathSpace B | PathSpace.toTelescopeEdge B y m = e})
    have heq : {y : PathSpace B | PathSpace.toTelescopeEdge B y m = e} =
        ⋂ j : Fin (k (m + 1) - k m),
          (fun y : PathSpace B ↦ y (k m + j.1)) ⁻¹' {e.edge j} := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
      exact ⟨fun h j ↦ congrFun (congrArg TelescopeEdge.edge h) j,
        fun h ↦ TelescopeEdge.ext (funext h)⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ by
      let _ : TopologicalSpace (B.Edge (k m + j.1)) := ⊥
      let _ : DiscreteTopology (B.Edge (k m + j.1)) := ⟨rfl⟩
      exact (isOpen_discrete _).preimage (PathSpace.continuous_edge_eval (k m + j.1))
  continuous_invFun := by
    rw [PathSpace.continuous_iff_forall_discrete]
    intro i
    let _ : TopologicalSpace (B.Edge i) := ⊥
    let _ : TopologicalSpace ((B.telescope k hk).Edge (telescopeBlock hk hk0 i).1) := ⊥
    let _ : DiscreteTopology ((B.telescope k hk).Edge (telescopeBlock hk hk0 i).1) := ⟨rfl⟩
    have hcont_z : @Continuous (PathSpace (B.telescope k hk))
        ((B.telescope k hk).Edge (telescopeBlock hk hk0 i).1) _ ⊥
        (fun z ↦ z (telescopeBlock hk hk0 i).1) :=
      PathSpace.continuous_edge_eval (telescopeBlock hk hk0 i).1
    exact (continuous_of_discreteTopology
      (f := fun e : (B.telescope k hk).Edge (telescopeBlock hk hk0 i).1 ↦
        cast (congrArg B.Edge (telescopeBlock_fst_add_snd hk hk0 i))
          (e.edge (telescopeBlock hk hk0 i).2))).comp hcont_z

end Telescoping

/-! ### 6. Local Compactness under Finite Outgoing Degree -/

section LocalCompactness

variable (B : GeneralizedBratteliDiagram.{u, v})

private noncomputable def finiteOutgoingBoundSet
    (hfout : ∀ (i : ℕ) (v : B.Vertex i), {e : B.Edge i | B.source i e = v}.Finite)
    (e₀ : B.Edge 0) : ∀ n : ℕ, Finset (B.Edge n)
  | 0 => {e₀}
  | n + 1 => by
    classical
    exact (finiteOutgoingBoundSet hfout e₀ n).biUnion fun e ↦
      (hfout (n + 1) (B.range n e)).toFinset

/-- If every vertex `v : B.Vertex i` has finitely many outgoing edges in `B.Edge i`, then
`PathSpace B` is locally compact. -/
theorem locallyCompactSpace_pathSpace_of_finite_outgoing
    (hfout : ∀ (i : ℕ) (v : B.Vertex i), {e : B.Edge i | B.source i e = v}.Finite) :
    LocallyCompactSpace (PathSpace B) := by
  classical
  refine LocallyCompactSpace.mk fun x U hU ↦ ?_
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen x hxV
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  let p : B.PrefixPath (N + 1) := PathSpace.prefixOf x (N + 1)
  let K : Set (PathSpace B) := prefixCylinder p
  refine ⟨K, ?_, ?_, ?_⟩
  · exact (isClopen_prefixCylinder p).isOpen.mem_nhds fun j ↦ rfl
  · intro y hy
    apply hVU
    apply hball
    rw [Metric.mem_ball]
    let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
    let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
    let _ : MetricSpace (∀ i : ℕ, B.Edge i) := @PiNat.metricSpace B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩)
    change dist y.edge x.edge < ε
    have hy' : ∀ j : Fin (N + 1), y j = p.edge j := hy
    have hcyl : y.edge ∈ PiNat.cylinder x.edge (N + 1) := fun i hi ↦ by
      have hi' : i < N + 1 := hi
      exact hy' ⟨i, hi'⟩
    exact lt_of_le_of_lt ((PiNat.mem_cylinder_iff_dist_le).mp hcyl)
      (lt_trans (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self N)) hN)
  · have hbound : ∀ (y : PathSpace B) (n : ℕ), y ∈ K →
        y n ∈ finiteOutgoingBoundSet B hfout (p.edge ⟨0, Nat.succ_pos N⟩) n := by
      intro y n hy
      have hy' : ∀ j : Fin (N + 1), y j = p.edge j := hy
      induction n with
      | zero =>
        simp only [finiteOutgoingBoundSet, Finset.mem_singleton]
        exact hy' ⟨0, Nat.succ_pos N⟩
      | succ n ih =>
        dsimp only [finiteOutgoingBoundSet]
        rw [Finset.mem_biUnion]
        refine ⟨y n, ih, ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact (y.range_eq_source n).symm
    let F : ∀ n : ℕ, Type v := fun n ↦
      {e : B.Edge n // e ∈ finiteOutgoingBoundSet B hfout (p.edge ⟨0, Nat.succ_pos N⟩) n}
    let _ : ∀ n : ℕ, TopologicalSpace (F n) := fun _ ↦ ⊥
    have _ : ∀ n : ℕ, DiscreteTopology (F n) := fun _ ↦ ⟨rfl⟩
    have _ : ∀ n : ℕ, Finite (F n) := fun n ↦
      Finset.finite_toSet (finiteOutgoingBoundSet B hfout (p.edge ⟨0, Nat.succ_pos N⟩) n)
    have _ : ∀ n : ℕ, CompactSpace (F n) := fun _ ↦ Finite.compactSpace
    let incl : (∀ n : ℕ, F n) → (∀ n : ℕ, B.Edge n) := fun f n ↦ (f n).1
    let _ : ∀ n : ℕ, TopologicalSpace (B.Edge n) := fun _ ↦ ⊥
    have hincl_cont : Continuous incl :=
      continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)
    have hK_sub : PathSpace.edge '' K ⊆ Set.range incl := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨fun n ↦ ⟨y n, hbound y n hy⟩, rfl⟩
    have hcomp_range : IsCompact (Set.range incl) := isCompact_range hincl_cont
    have hK_closed : IsClosed K := (isClopen_prefixCylinder p).isClosed
    have hK_img_closed : IsClosed (PathSpace.edge '' K) :=
      PathSpace.isClosedEmbedding_edge.isClosedMap K hK_closed
    have hK_img_comp : IsCompact (PathSpace.edge '' K) :=
      hcomp_range.of_isClosed_subset hK_img_closed hK_sub
    exact PathSpace.isClosedEmbedding_edge.isInducing.isCompact_iff.mpr hK_img_comp

end LocalCompactness

end GeneralizedBratteliDiagram

end Dynamics

