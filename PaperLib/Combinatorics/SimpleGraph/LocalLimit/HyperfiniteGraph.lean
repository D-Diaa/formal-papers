module

public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.BenjaminiSchramm
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure

/-!
# Graph Percolations, Finitary Exhaustions, Hyperfiniteness, and Sampling

Formalizes random graph percolations, finitary percolations, finitary exhaustions, hyperfinite
unimodular random graphs, rooted and local-weak finitary sampling theorems, Angel–Hutchcroft
component-root uniformity, and concrete hyperfinite and non-finitary witnesses on
`SimpleGraph.intLineGraph` under standard Lean axioms.

## Main declarations

* `SimpleGraph.GraphPercolation`, `SimpleGraph.percolationGraph`,
  `SimpleGraph.percolationComponent`, `SimpleGraph.boolToReal`, `SimpleGraph.percolationVEGraph`:
  consistent vertex-edge percolations, open subgraphs, rooted components, and real encodings.
* `SimpleGraph.IsGraphPercolation`, `SimpleGraph.IsUnmarkedGraphPercolation`,
  `SimpleGraph.IsFinitaryPercolation`, `SimpleGraph.IsFinitaryExhaustion`,
  `SimpleGraph.IsHyperfiniteGraph`, `SimpleGraph.IsHyperfiniteUnmarkedGraph`:
  unimodular percolations, a.s. finite components, monotone exhaustions, and hyperfinite graphs.
* `SimpleGraph.tendsto_percolationComponent_ae`, `SimpleGraph.tendsto_percolationComponent_dist`:
  rooted a.s. and distributional convergence along a finitary exhaustion.
* `SimpleGraph.IsFinitaryPercolation.integral_empiricalAverage_eq_of_measurable`,
  `SimpleGraph.IsFinitaryPercolation.integral_empiricalAverage_eq`:
  Angel–Hutchcroft component-root uniformity via the mass-transport principle.
* `SimpleGraph.finitePercolationComponent`,
  `SimpleGraph.tendstoLocalWeakDist_percolationComponent`,
  `SimpleGraph.tendstoLocalWeakDist_finitePercolationComponent`:
  local weak convergence of finitary component approximations (marked and unmarked).
* `SimpleGraph.exists_hyperfinite_intLineGraph`,
  `SimpleGraph.isGraphPercolation_top_intLineGraph`,
  `SimpleGraph.not_isFinitaryPercolation_top_intLineGraph`:
  dyadic hyperfiniteness of `intLineGraph` and a non-finitary all-open unimodular witness.
-/

public section

universe u v w

open Filter Set MeasureTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace SimpleGraph

open LocalLimit

/-! ### 1. Graph Percolations, Finitary Percolations, and Hyperfiniteness -/

section PercolationDefs

/-- A consistent vertex-edge percolation configuration on `G : SimpleGraph V`: keeping an edge
requires keeping both endpoints. -/
structure GraphPercolation {V : Type v} (G : SimpleGraph V) where
  /-- Vertex keep/delete indicator (`true` = kept, `false` = deleted). -/
  vMark : V → Bool
  /-- Edge keep/delete indicator (`true` = kept, `false` = deleted). -/
  eMark : G.edgeSet → Bool
  /-- Endpoint consistency: any kept edge has both endpoints kept. -/
  consistent : ∀ e : G.edgeSet, eMark e = true → ∀ u ∈ e.1, vMark u = true

@[ext]
theorem GraphPercolation.ext {V : Type v} {G : SimpleGraph V} {ξ₁ ξ₂ : GraphPercolation G}
    (hv : ∀ v, ξ₁.vMark v = ξ₂.vMark v) (he : ∀ e, ξ₁.eMark e = ξ₂.eMark e) : ξ₁ = ξ₂ := by
  cases ξ₁; cases ξ₂; congr 1 <;> exact funext (by assumption)

/-- Pointwise inclusion preorder on `GraphPercolation G`. -/
instance instPreorderGraphPercolation {V : Type v} (G : SimpleGraph V) :
    Preorder (GraphPercolation G) where
  le ξ₁ ξ₂ := (∀ v, ξ₁.vMark v = true → ξ₂.vMark v = true) ∧
    (∀ e, ξ₁.eMark e = true → ξ₂.eMark e = true)
  le_refl _ := ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  le_trans _ _ _ h12 h23 := ⟨fun v hv ↦ h23.1 v (h12.1 v hv), fun e he ↦ h23.2 e (h12.2 e he)⟩

/-- Characterization of `ξ₁ ≤ ξ₂` in `GraphPercolation G`. -/
theorem GraphPercolation.le_iff {V : Type v} {G : SimpleGraph V} {ξ₁ ξ₂ : GraphPercolation G} :
    ξ₁ ≤ ξ₂ ↔ (∀ v, ξ₁.vMark v = true → ξ₂.vMark v = true) ∧
      (∀ e, ξ₁.eMark e = true → ξ₂.eMark e = true) := by rfl

/-- The all-open percolation keeping every vertex and every edge of `G`. -/
def GraphPercolation.top {V : Type v} (G : SimpleGraph V) : GraphPercolation G where
  vMark _ := true; eMark _ := true; consistent _ _ _ _ := rfl

@[simp] theorem GraphPercolation.top_vMark {V : Type v} (G : SimpleGraph V) (v : V) :
    (GraphPercolation.top G).vMark v = true := by rfl

@[simp] theorem GraphPercolation.top_eMark {V : Type v} (G : SimpleGraph V) (e : G.edgeSet) :
    (GraphPercolation.top G).eMark e = true := by rfl

/-- The open subgraph `H_ξ ≤ G` obtained by keeping precisely the edges with `ξ.eMark = true`. -/
def percolationGraph {V : Type v} (G : SimpleGraph V) (ξ : GraphPercolation G) :
    SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, ξ.eMark ⟨s(u, v), h⟩ = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp] theorem percolationGraph_adj {V : Type v} (G : SimpleGraph V) (ξ : GraphPercolation G)
    (u v : V) :
    (percolationGraph G ξ).Adj u v ↔ ∃ h : G.Adj u v, ξ.eMark ⟨s(u, v), h⟩ = true := by rfl

/-- Every percolation subgraph `percolationGraph G ξ` is a subgraph of `G`. -/
theorem percolationGraph_le {V : Type v} (G : SimpleGraph V) (ξ : GraphPercolation G) :
    percolationGraph G ξ ≤ G := fun _ _ h ↦ ((percolationGraph_adj G ξ _ _).mp h).1

/-- Monotonicity of `percolationGraph` with respect to pointwise percolation inclusion. -/
theorem percolationGraph_mono {V : Type v} {G : SimpleGraph V} {ξ₁ ξ₂ : GraphPercolation G}
    (h : ξ₁ ≤ ξ₂) : percolationGraph G ξ₁ ≤ percolationGraph G ξ₂ := fun _ _ huv ↦
  let ⟨hadj, he⟩ := (percolationGraph_adj G ξ₁ _ _).mp huv
  (percolationGraph_adj G ξ₂ _ _).mpr ⟨hadj, h.2 _ he⟩

@[simp] theorem percolationGraph_top {V : Type v} (G : SimpleGraph V) :
    percolationGraph G (GraphPercolation.top G) = G := by
  ext u v; rw [percolationGraph_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, GraphPercolation.top_eMark G _⟩⟩

/-- Local finiteness of `percolationGraph G ξ` inherited from `[G.LocallyFinite]`. -/
noncomputable instance instLocallyFinitePercolationGraph {V : Type v} (G : SimpleGraph V)
    [G.LocallyFinite] (ξ : GraphPercolation G) : (percolationGraph G ξ).LocallyFinite :=
  fun v ↦ Set.Finite.fintype ((G.neighborFinset v).finite_toSet.subset fun _ hw ↦
    (G.mem_neighborFinset _ _).mpr (percolationGraph_le G ξ hw))

/-- The rooted marked connected component of `o` in `percolationGraph G ξ`. -/
noncomputable def percolationComponent {V : Type v} {X : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (ξ : GraphPercolation G) (o : V) (x : V → X) :
    MarkedRootedGraphClass X := (percolationGraph G ξ).markedComponent x o

/-- Definitional unfolding of `percolationComponent`. -/
theorem percolationComponent_def {V : Type v} {X : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (ξ : GraphPercolation G) (o : V) (x : V → X) :
    percolationComponent G ξ o x = (percolationGraph G ξ).markedComponent x o := by rfl

/-- Real-valued `{0, 1}` indicator encoding of a `Bool` mark. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem boolToReal_true : boolToReal true = 1 := by rfl

@[simp] theorem boolToReal_false : boolToReal false = 0 := by rfl

private lemma boolToReal_eq_zero_or_one (b : Bool) : boolToReal b = 0 ∨ boolToReal b = 1 := by
  cases b <;> simp

private lemma half_le_boolToReal_iff (b : Bool) : (1 / 2 : ℝ) ≤ boolToReal b ↔ b = true := by
  cases b <;> norm_num

/-- Encodes `(G, o, x, ξ)` into `VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ` via `boolToReal`. -/
noncomputable def percolationVEGraph {V : Type v} {X : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X)
    (ξ : GraphPercolation G) : VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ :=
  VertexEdgeMarkedRootedGraphClass.mk G hconn o
    (fun v ↦ (x v, boolToReal (ξ.vMark v))) (fun e ↦ boolToReal (ξ.eMark e))

/-- Definitional unfolding of `percolationVEGraph`. -/
theorem percolationVEGraph_def {V : Type v} {X : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (o : V) (x : V → X) (ξ : GraphPercolation G) :
    percolationVEGraph G hconn o x ξ = VertexEdgeMarkedRootedGraphClass.mk G hconn o
      (fun v ↦ (x v, boolToReal (ξ.vMark v))) (fun e ↦ boolToReal (ξ.eMark e)) := by rfl

/-- A random vertex-edge percolation `ξ` on `(G, x)` is a graph percolation if the encoded
random graph is `Q`-a.e. measurable and has a unimodular law. -/
def IsGraphPercolation {X : Type u} [PseudoMetricSpace X] {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite]
    (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω) (x : ∀ ω, V ω → X)
    (ξ : ∀ ω, GraphPercolation (G ω)) : Prop :=
  AEMeasurable (fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ ω)) Q ∧
    VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure
      (Q.map fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ ω))

/-- Definitional unfolding of `IsGraphPercolation`. -/
theorem isGraphPercolation_def {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] (Q : Measure Ω) (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω))
    [∀ ω, (G ω).LocallyFinite] (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω)
    (x : ∀ ω, V ω → X) (ξ : ∀ ω, GraphPercolation (G ω)) :
    IsGraphPercolation Q V G hconn o x ξ =
      (AEMeasurable (fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ ω)) Q ∧
        VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure
          (Q.map fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ ω))) := by rfl

/-- Unmarked specialization of `IsGraphPercolation`. -/
def IsUnmarkedGraphPercolation {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (V : Ω → Type v)
    (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite] (hconn : ∀ ω, (G ω).Connected)
    (o : ∀ ω, V ω) (ξ : ∀ ω, GraphPercolation (G ω)) : Prop :=
  IsGraphPercolation Q V G hconn o (fun _ _ ↦ ()) ξ

/-- Definitional unfolding of `IsUnmarkedGraphPercolation`. -/
theorem isUnmarkedGraphPercolation_def {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite]
    (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω) (ξ : ∀ ω, GraphPercolation (G ω)) :
    IsUnmarkedGraphPercolation Q V G hconn o ξ =
      IsGraphPercolation Q V G hconn o (fun _ _ ↦ ()) ξ := by rfl

/-- A graph percolation `ξ` is *finitary* if `Q`-a.s. every connected component of
`percolationGraph (G ω) (ξ ω)` is finite. -/
def IsFinitaryPercolation {X : Type u} [PseudoMetricSpace X] {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite]
    (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω) (x : ∀ ω, V ω → X)
    (ξ : ∀ ω, GraphPercolation (G ω)) : Prop :=
  IsGraphPercolation Q V G hconn o x ξ ∧
    ∀ᵐ ω ∂Q, ∀ u : V ω, Finite {w : V ω | (percolationGraph (G ω) (ξ ω)).Reachable u w}

/-- Definitional unfolding of `IsFinitaryPercolation`. -/
theorem isFinitaryPercolation_def {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] (Q : Measure Ω) (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω))
    [∀ ω, (G ω).LocallyFinite] (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω)
    (x : ∀ ω, V ω → X) (ξ : ∀ ω, GraphPercolation (G ω)) :
    IsFinitaryPercolation Q V G hconn o x ξ = (IsGraphPercolation Q V G hconn o x ξ ∧
      ∀ᵐ ω ∂Q, ∀ u : V ω,
        Finite {w : V ω | (percolationGraph (G ω) (ξ ω)).Reachable u w}) := by rfl

/-- A *finitary exhaustion* of `(G, o, x)` is a sequence `(ξ n)` of finitary percolations that
`Q`-a.s. increases pointwise and exhausts all vertices and edges of `G`. -/
def IsFinitaryExhaustion {X : Type u} [PseudoMetricSpace X] {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite]
    (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω) (x : ∀ ω, V ω → X)
    (ξ : ℕ → ∀ ω, GraphPercolation (G ω)) : Prop :=
  (∀ n, IsFinitaryPercolation Q V G hconn o x (ξ n)) ∧
    (∀ᵐ ω ∂Q, Monotone fun n ↦ ξ n ω) ∧ (∀ᵐ ω ∂Q, (∀ u : V ω, ∃ n, (ξ n ω).vMark u = true) ∧
      ∀ e : (G ω).edgeSet, ∃ n, (ξ n ω).eMark e = true)

/-- Definitional unfolding of `IsFinitaryExhaustion`. -/
theorem isFinitaryExhaustion_def {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] (Q : Measure Ω) (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω))
    [∀ ω, (G ω).LocallyFinite] (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω)
    (x : ∀ ω, V ω → X) (ξ : ℕ → ∀ ω, GraphPercolation (G ω)) :
    IsFinitaryExhaustion Q V G hconn o x ξ = ((∀ n, IsFinitaryPercolation Q V G hconn o x (ξ n)) ∧
      (∀ᵐ ω ∂Q, Monotone fun n ↦ ξ n ω) ∧ (∀ᵐ ω ∂Q, (∀ u : V ω, ∃ n, (ξ n ω).vMark u = true) ∧
        ∀ e : (G ω).edgeSet, ∃ n, (ξ n ω).eMark e = true)) := by rfl

/-- A unimodular random marked graph `(G, o, x)` is *hyperfinite* if it admits a finitary
exhaustion on `(Ω, Q)`. -/
def IsHyperfiniteGraph {X : Type u} [PseudoMetricSpace X] {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite]
    (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω) (x : ∀ ω, V ω → X) : Prop :=
  MarkedRootedGraphClass.IsUnimodularMeasure
      (Q.map fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) ∧
    ∃ ξ : ℕ → ∀ ω, GraphPercolation (G ω), IsFinitaryExhaustion Q V G hconn o x ξ

/-- Definitional unfolding of `IsHyperfiniteGraph`. -/
theorem isHyperfiniteGraph_def {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] (Q : Measure Ω) (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω))
    [∀ ω, (G ω).LocallyFinite] (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω)
    (x : ∀ ω, V ω → X) :
    IsHyperfiniteGraph Q V G hconn o x = (MarkedRootedGraphClass.IsUnimodularMeasure
        (Q.map fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) ∧
      ∃ ξ : ℕ → ∀ ω, GraphPercolation (G ω), IsFinitaryExhaustion Q V G hconn o x ξ) := by rfl

/-- Unmarked specialization of `IsHyperfiniteGraph`. -/
def IsHyperfiniteUnmarkedGraph {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (V : Ω → Type v)
    (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite] (hconn : ∀ ω, (G ω).Connected)
    (o : ∀ ω, V ω) : Prop := IsHyperfiniteGraph Q V G hconn o (fun _ _ ↦ ())

/-- Definitional unfolding of `IsHyperfiniteUnmarkedGraph`. -/
theorem isHyperfiniteUnmarkedGraph_def {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (V : Ω → Type v) (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite]
    (hconn : ∀ ω, (G ω).Connected) (o : ∀ ω, V ω) :
    IsHyperfiniteUnmarkedGraph Q V G hconn o =
      IsHyperfiniteGraph Q V G hconn o (fun _ _ ↦ ()) := by rfl

private lemma map_map_aemeasurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {f : α → β} {g : β → γ} (hg : Measurable g)
    (hf : AEMeasurable f μ) : (μ.map f).map g = μ.map (g ∘ f) := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_map hg hf.measurable_mk]
  exact Measure.map_congr (hf.ae_eq_mk.mono fun _ hω ↦ congrArg g hω.symm)

private lemma comp_percolationVEGraph {X : Type u} {Ω : Type*} {V : Ω → Type v}
    (G : ∀ ω, SimpleGraph (V ω)) [∀ ω, (G ω).LocallyFinite] (hconn : ∀ ω, (G ω).Connected)
    (o : ∀ ω, V ω) (x : ∀ ω, V ω → X) (ξ : ∀ ω, GraphPercolation (G ω)) :
    (fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) =
      (MarkedRootedGraphClass.mapMarks (Prod.fst : X × ℝ → X) ∘
        VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks) ∘
        fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ ω) := by
  ext ω; simp only [Function.comp_apply, percolationVEGraph_def,
    VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mk, MarkedRootedGraphClass.mapMarks_mk]; rfl

private lemma aemeasurable_base_of_percolation {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω}
    {x : ∀ ω, V ω → X} {ξ : ∀ ω, GraphPercolation (G ω)}
    (hξ : IsGraphPercolation Q V G hconn o x ξ) :
    AEMeasurable (fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) Q :=
  comp_percolationVEGraph G hconn o x ξ ▸ ((MarkedRootedGraphClass.continuous_mapMarks
    (continuous_fst : Continuous (Prod.fst : X × ℝ → X))).measurable.comp
      VertexEdgeMarkedRootedGraphClass.measurable_forgetEdgeMarks).comp_aemeasurable hξ.1

/-- Unimodularity of the underlying marked graph follows from any graph percolation on it. -/
theorem IsGraphPercolation.isUnimodularMeasure {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω}
    {x : ∀ ω, V ω → X} {ξ : ∀ ω, GraphPercolation (G ω)}
    (hξ : IsGraphPercolation Q V G hconn o x ξ) :
    MarkedRootedGraphClass.IsUnimodularMeasure
      (Q.map fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) := by
  have h1 := (hξ.2.forgetEdgeMarks).mapMarks (continuous_fst : Continuous (Prod.fst : X × ℝ → X))
  rwa [Measure.map_map (MarkedRootedGraphClass.continuous_mapMarks continuous_fst).measurable
      VertexEdgeMarkedRootedGraphClass.measurable_forgetEdgeMarks,
    map_map_aemeasurable ((MarkedRootedGraphClass.continuous_mapMarks continuous_fst).measurable
      |>.comp VertexEdgeMarkedRootedGraphClass.measurable_forgetEdgeMarks) hξ.1,
    ← comp_percolationVEGraph G hconn o x ξ] at h1

/-- Extracting unimodularity of the base graph from `IsHyperfiniteGraph`. -/
theorem IsHyperfiniteGraph.isUnimodularMeasure {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω}
    {x : ∀ ω, V ω → X} (hH : IsHyperfiniteGraph Q V G hconn o x) :
    MarkedRootedGraphClass.IsUnimodularMeasure
      (Q.map fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) := hH.1

/-- Forgetting vertex marks preserves hyperfiniteness. -/
theorem IsHyperfiniteGraph.forgetMarks {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω}
    {x : ∀ ω, V ω → X} (hH : IsHyperfiniteGraph Q V G hconn o x) :
    IsHyperfiniteUnmarkedGraph Q V G hconn o := by
  obtain ⟨hU, ξ, hξ1, hξ2, hξ3⟩ := hH
  refine ⟨?_, ξ, fun n ↦ ?_, hξ2, hξ3⟩
  · have hU' := hU.mapMarks (continuous_const : Continuous fun _ : X ↦ ())
    rw [map_map_aemeasurable (MarkedRootedGraphClass.continuous_mapMarks
        continuous_const).measurable (aemeasurable_base_of_percolation (hξ1 0).1)] at hU'
    rwa [show (fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (fun _ ↦ ())) =
        MarkedRootedGraphClass.mapMarks (fun _ : X ↦ ()) ∘
          fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω) from funext fun ω ↦ by
      simp only [Function.comp_apply, MarkedRootedGraphClass.mapMarks_mk]]
  · obtain ⟨hgn, hfin⟩ := hξ1 n
    have hfX : Continuous (fun p : X × ℝ ↦ ((), p.2)) := continuous_const.prodMk continuous_snd
    have hm := VertexEdgeMarkedRootedGraphClass.measurable_mapMarks hfX (continuous_id (X := ℝ))
    have hcomp : (fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (fun _ ↦ ()) (ξ n ω)) =
        VertexEdgeMarkedRootedGraphClass.mapMarks (fun p : X × ℝ ↦ ((), p.2)) id ∘
          fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ n ω) := funext fun _ ↦ by
      simp only [Function.comp_apply, percolationVEGraph_def,
        VertexEdgeMarkedRootedGraphClass.mapMarks_mk]; rfl
    exact ⟨⟨hcomp ▸ hm.comp_aemeasurable hgn.1, by
      rw [hcomp, ← map_map_aemeasurable hm hgn.1]
      exact hgn.2.mapMarks hfX (continuous_id (X := ℝ))⟩, hfin⟩

end PercolationDefs

/-! ### 2. Measurability of Percolation Components and Borel Encoding Helpers -/

section MeasurabilityHelpers

private def veOpenSubgraph {V : Type*} (G : SimpleGraph V) (ye : G.edgeSet → ℝ) :
    SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, (1 / 2 : ℝ) ≤ ye ⟨s(u, v), h⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private lemma veOpenSubgraph_le {V : Type*} (G : SimpleGraph V) (ye : G.edgeSet → ℝ) :
    veOpenSubgraph G ye ≤ G := fun _ _ h ↦ h.1

private lemma veOpenSubgraph_boolToReal {V : Type*} (G : SimpleGraph V) (ξ : GraphPercolation G) :
    veOpenSubgraph G (fun e ↦ boolToReal (ξ.eMark e)) = percolationGraph G ξ := by
  ext u v; rw [percolationGraph_adj]; exact exists_congr fun _ ↦ half_le_boolToReal_iff _

@[instance_reducible]
private noncomputable def instLocallyFiniteVeOpenSubgraph {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (ye : G.edgeSet → ℝ) : (veOpenSubgraph G ye).LocallyFinite := fun v ↦
  Set.Finite.fintype ((G.neighborFinset v).finite_toSet.subset fun _ h ↦
    (G.mem_neighborFinset _ _).mpr h.1)

private lemma markedComponent_eq_of_eq {V : Type*} {X : Type u} {H₁ H₂ : SimpleGraph V}
    (hH : H₁ = H₂) [H₁.LocallyFinite] [H₂.LocallyFinite] (x : V → X) (o : V) :
    H₁.markedComponent x o = H₂.markedComponent x o := by
  subst hH; congr 1; exact Subsingleton.elim _ _

private lemma eq_of_zero_one_of_dist_lt_half {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hd : Dist.dist a b < 1 / 2) : a = b := by
  rw [Real.dist_eq] at hd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | norm_num at hd

private def veOpenSubgraphIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {ye₁ : G₁.edgeSet → ℝ} {ye₂ : G₂.edgeSet → ℝ} (φ : G₁ ≃g G₂)
    (he : ∀ u v (h : G₁.Adj u v), ye₂ ⟨s(φ u, φ v), φ.map_rel_iff.mpr h⟩ = ye₁ ⟨s(u, v), h⟩) :
    veOpenSubgraph G₁ ye₁ ≃g veOpenSubgraph G₂ ye₂ where
  toEquiv := φ.toEquiv
  map_rel_iff' := @fun a b ↦ ⟨fun ⟨hadj, hy⟩ ↦ have h1 := φ.map_rel_iff.mp hadj
    ⟨h1, by simpa [he a b h1] using hy⟩,
    fun ⟨h1, hy⟩ ↦ ⟨φ.map_rel_iff.mpr h1, by simpa [he a b h1] using hy⟩⟩

private lemma isZeroOneEdgeMarked_inv {X : Type u} {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {o₁ : V₁} {x₁ : V₁ → X × ℝ} {y₁ : G₁.edgeSet → ℝ} {G₂ : SimpleGraph V₂} {o₂ : V₂}
    {x₂ : V₂ → X × ℝ} {y₂ : G₂.edgeSet → ℝ}
    (h : ∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ (∀ v, x₂ (φ v) = x₁ v) ∧ ∀ u v (hadj : G₁.Adj u v),
      y₂ ⟨s(φ u, φ v), φ.map_rel_iff.mpr hadj⟩ = y₁ ⟨s(u, v), hadj⟩) :
    (∀ e : G₁.edgeSet, y₁ e = 0 ∨ y₁ e = 1) = (∀ e : G₂.edgeSet, y₂ e = 0 ∨ y₂ e = 1) := by
  obtain ⟨φ, _, _, he⟩ := h; refine propext ⟨fun h1 ⟨e, hm⟩ ↦ ?_, fun h2 ⟨e, hm⟩ ↦ ?_⟩
  · induction e using Sym2.ind with | _ a b =>
      have heq := he (φ.symm a) (φ.symm b) (φ.symm.map_rel_iff.mpr hm)
      simp only [RelIso.apply_symm_apply] at heq
      rw [heq]; exact h1 ⟨s(φ.symm a, φ.symm b), φ.symm.map_rel_iff.mpr hm⟩
  · induction e using Sym2.ind with | _ a b =>
      rw [← he a b hm]; exact h2 ⟨s(φ a, φ b), φ.map_rel_iff.mpr hm⟩

private def isZeroOneEdgeMarked {X : Type u}
    (q : VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ) : Prop :=
  q.lift (fun G _ _ _ _ ye ↦ ∀ e : G.edgeSet, ye e = 0 ∨ ye e = 1) isZeroOneEdgeMarked_inv

private lemma isZeroOneEdgeMarked_mk_iff {X : Type u} {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (o : V) (xv : V → X × ℝ) (ye : G.edgeSet → ℝ) :
    isZeroOneEdgeMarked (VertexEdgeMarkedRootedGraphClass.mk G hconn o xv ye) ↔
      ∀ e : G.edgeSet, ye e = 0 ∨ ye e = 1 := by
  obtain ⟨S, H, hLF, hc, r, xv', ye', heq⟩ :=
    (VertexEdgeMarkedRootedGraphClass.mk G hconn o xv ye).exists_nat_rep
  let _ : H.LocallyFinite := hLF
  rw [← heq, isZeroOneEdgeMarked, VertexEdgeMarkedRootedGraphClass.lift_mk]
  exact (isZeroOneEdgeMarked_inv (VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mp heq)).to_iff

private lemma isClosed_isZeroOneEdgeMarked {X : Type u} [PseudoMetricSpace X] :
    IsClosed {q : VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ | isZeroOneEdgeMarked q} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro q hq
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o xv ye =>
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, isZeroOneEdgeMarked_mk_iff] at hq; push Not at hq
    obtain ⟨⟨e, hemem⟩, hne0, hne1⟩ := hq
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨p₁⟩ := hconn.preconnected o u; obtain ⟨p₂⟩ := hconn.preconnected o v
    let k := max p₁.length p₂.length + 1
    let ε := min |ye ⟨s(u, v), hemem⟩| |ye ⟨s(u, v), hemem⟩ - 1|
    have hε : 0 < ε := lt_min (abs_pos.mpr hne0) (abs_pos.mpr (sub_ne_zero.mpr hne1))
    refine ⟨(2 : ℝ)⁻¹ ^ (k + 1) * min ε 1, mul_pos (by positivity) (lt_min hε zero_lt_one),
      fun q' hq' ↦ ?_⟩
    induction q' using VertexEdgeMarkedRootedGraphClass.ind with | _ V' G' hconn' o' xv' ye' =>
      obtain ⟨φ, _, _, he⟩ := (VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff hε).mp
        (VertexEdgeMarkedRootedGraphClass.approxBallIso_of_dist_lt hε hq')
      have hmem {z : V} (p : G.Walk o z) (hp : p.length ≤ k) : z ∈ G.metricBall o k :=
        mem_metricBall_iff.mpr ((G.edist_le p).trans (Nat.cast_le.mpr hp))
      let a := φ.symm ⟨u, hmem p₁ (by omega)⟩; let b := φ.symm ⟨v, hmem p₂ (by omega)⟩
      have hadj' : G'.Adj a.1 b.1 := φ.symm.map_rel_iff.mpr hemem
      have hd : |ye' ⟨s(a.1, b.1), hadj'⟩ - ye ⟨s(u, v), hemem⟩| < min ε 1 := by
        simpa [a, b, RelIso.apply_symm_apply, Real.dist_eq] using he a b hadj'
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, isZeroOneEdgeMarked_mk_iff]; intro hall
      rcases hall ⟨s(a.1, b.1), hadj'⟩ with h0 | h1
      · rw [h0, zero_sub, abs_neg] at hd
        exact (min_le_left _ _ |>.trans (min_le_left _ _)).not_gt hd
      · rw [h1, abs_sub_comm] at hd
        exact (min_le_left _ _ |>.trans (min_le_right _ _)).not_gt hd

private lemma veOpenSubgraph_markedComponent_eq {X : Type u} {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {o₁ : V₁} {o₂ : V₂} {xv₁ : V₁ → X × ℝ} {xv₂ : V₂ → X × ℝ} {ye₁ : G₁.edgeSet → ℝ}
    {ye₂ : G₂.edgeSet → ℝ} (φ : G₁ ≃g G₂) (ho : φ o₁ = o₂) (hv : ∀ v, xv₂ (φ v) = xv₁ v)
    (he : ∀ u v (h : G₁.Adj u v), ye₂ ⟨s(φ u, φ v), φ.map_rel_iff.mpr h⟩ = ye₁ ⟨s(u, v), h⟩) :
    (let _ := instLocallyFiniteVeOpenSubgraph G₁ ye₁;
      (veOpenSubgraph G₁ ye₁).markedComponent (fun v ↦ (xv₁ v).1) o₁) =
    (let _ := instLocallyFiniteVeOpenSubgraph G₂ ye₂;
      (veOpenSubgraph G₂ ye₂).markedComponent (fun v ↦ (xv₂ v).1) o₂) := by
  let _ := instLocallyFiniteVeOpenSubgraph G₁ ye₁; let _ := instLocallyFiniteVeOpenSubgraph G₂ ye₂
  let ψ := veOpenSubgraphIso φ he
  simp only [markedComponent_def, MarkedRootedGraphClass.mk_eq_iff]
  refine ⟨⟨⟨fun w ↦ ⟨ψ w.1, let ⟨p⟩ := w.2; ⟨p.map ψ.toHom |>.copy ho rfl⟩⟩, fun w ↦ ⟨ψ.symm w.1,
    let ⟨p⟩ := w.2; ⟨p.map ψ.symm.toHom |>.copy ((RelIso.symm_apply_eq ψ).mpr ho.symm) rfl⟩⟩,
    fun _ ↦ Subtype.ext (RelIso.symm_apply_apply ψ _),
    fun _ ↦ Subtype.ext (RelIso.apply_symm_apply ψ _)⟩, @fun _ _ ↦ ψ.map_rel_iff'⟩,
    Subtype.ext ho, fun w ↦ congrArg Prod.fst (hv w.1)⟩

private noncomputable def vePercolationComponentRaw {X : Type u}
    (q : VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ) : MarkedRootedGraphClass X :=
  q.lift (fun G _ _ o xv ye ↦ let _ := instLocallyFiniteVeOpenSubgraph G ye
    (veOpenSubgraph G ye).markedComponent (fun v ↦ (xv v).1) o)
    fun ⟨φ, ho, hv, he⟩ ↦ veOpenSubgraph_markedComponent_eq φ ho hv he

private lemma vePercolationComponentRaw_mk {X : Type u} {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (o : V) (xv : V → X × ℝ) (ye : G.edgeSet → ℝ) :
    vePercolationComponentRaw (VertexEdgeMarkedRootedGraphClass.mk G hconn o xv ye) =
      (let _ := instLocallyFiniteVeOpenSubgraph G ye;
      (veOpenSubgraph G ye).markedComponent (fun v ↦ (xv v).1) o) := by
  obtain ⟨_, H, hLF, _, _, _, _, heq⟩ :=
    (VertexEdgeMarkedRootedGraphClass.mk G hconn o xv ye).exists_nat_rep
  let _ : H.LocallyFinite := hLF
  obtain ⟨φ, ho, hv, he⟩ := VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mp heq
  rw [← heq, vePercolationComponentRaw, VertexEdgeMarkedRootedGraphClass.lift_mk _
    fun ⟨φ, ho, hv, he⟩ ↦ veOpenSubgraph_markedComponent_eq φ ho hv he]
  exact veOpenSubgraph_markedComponent_eq φ ho hv he

private noncomputable def walkInduceReachableLift {V : Type*} {G : SimpleGraph V} {o u : V}
    (p : G.Walk o u) : (G.induce {w : V | G.Reachable o w}).Walk ⟨o, Reachable.refl o⟩ ⟨u, ⟨p⟩⟩ :=
  by classical exact p.induce {w : V | G.Reachable o w} fun _ hz ↦ ⟨p.takeUntil _ hz⟩

private lemma walkInduceReachableLift_length {V : Type*} {G : SimpleGraph V} {o u : V}
    (p : G.Walk o u) : (walkInduceReachableLift p).length = p.length :=
  let hlen : ∀ {a b : V} (w : G.Walk a b) (hw : ∀ x ∈ w.support, x ∈ {w | G.Reachable o w}),
      (w.induce _ hw).length = w.length := fun w hw ↦ by
    induction w with | nil => rfl | @cons _ _ _ _ _ ih => exact congrArg Nat.succ (ih _)
  hlen p _

private lemma exists_walk_of_induce_iso {V₁ V₂ : Type*} {G₁ H₁ : SimpleGraph V₁}
    {G₂ H₂ : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂} (φ : G₁.induce S₁ ≃g G₂.induce S₂)
    (he : ∀ a b : S₁, H₁.Adj a.1 b.1 → H₂.Adj (φ a).1 (φ b).1) {u v : V₁} (p : H₁.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ S₁) :
    ∃ p₂ : H₂.Walk (φ ⟨u, hp u p.start_mem_support⟩).1 (φ ⟨v, hp v p.end_mem_support⟩).1,
      p₂.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b _ hadj _ ih =>
    obtain ⟨q₂, hq₂⟩ := ih fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)
    exact ⟨Walk.cons (he ⟨a, hp a (Walk.start_mem_support _)⟩
      ⟨b, hp b (List.mem_cons_of_mem _ (Walk.start_mem_support _))⟩ hadj) q₂, by simp [hq₂]⟩

private lemma mem_metricBall_of_walk_support {V : Type*} {G H : SimpleGraph V} (hH : H ≤ G)
    {o u : V} (k : ℕ) (p : H.Walk o u) (hp : p.length ≤ k) :
    ∀ z ∈ p.support, z ∈ G.metricBall o k := fun z hz ↦ by
  classical exact mem_metricBall_iff_exists_walk.mpr ⟨(p.takeUntil z hz).map (Hom.ofLE hH),
    by simpa only [Walk.length_map] using (p.length_takeUntil_le_length hz).trans hp⟩

private lemma mem_metricBall_of_le {W : Type*} {A B : SimpleGraph W} (hAB : B ≤ A) {r : W}
    {k : ℕ} (u : (B.induce {w | B.Reachable r w}).metricBall ⟨r, Reachable.refl r⟩ k) :
    u.1.1 ∈ A.metricBall r k :=
  let ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp u.2
  mem_metricBall_iff_exists_walk.mpr ⟨(p.map (Embedding.induce _).toHom).map (Hom.ofLE hAB),
    (Walk.length_map _ _).trans_le ((Walk.length_map _ _).trans_le hp)⟩

private lemma mem_metricBall_induce_of_iso {W₁ W₂ : Type*} {A₁ B₁ : SimpleGraph W₁}
    {A₂ B₂ : SimpleGraph W₂} (hB₁ : B₁ ≤ A₁) {r₁ : W₁} {r₂ : W₂} {k : ℕ}
    (ψ : A₁.induce (A₁.metricBall r₁ k) ≃g A₂.induce (A₂.metricBall r₂ k))
    (hψr : ψ ⟨r₁, A₁.self_mem_metricBall r₁ k⟩ = ⟨r₂, A₂.self_mem_metricBall r₂ k⟩)
    (hψe : ∀ a b : A₁.metricBall r₁ k, B₁.Adj a.1 b.1 → B₂.Adj (ψ a).1 (ψ b).1)
    (u : (B₁.induce {w | B₁.Reachable r₁ w}).metricBall ⟨r₁, Reachable.refl r₁⟩ k) :
    ∃ hreach : B₂.Reachable r₂ (ψ ⟨u.1.1, mem_metricBall_of_le hB₁ u⟩).1,
      (⟨(ψ ⟨u.1.1, mem_metricBall_of_le hB₁ u⟩).1, hreach⟩ : {w | B₂.Reachable r₂ w}) ∈
        (B₂.induce {w | B₂.Reachable r₂ w}).metricBall ⟨r₂, Reachable.refl r₂⟩ k := by
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp u.2
  let p' : B₁.Walk r₁ u.1.1 := p.map (Embedding.induce _).toHom
  have hp' : p'.length ≤ k := (Walk.length_map _ _).trans_le hp
  obtain ⟨p₂, hp₂⟩ := exists_walk_of_induce_iso (H₂ := B₂) ψ hψe p'
    (mem_metricBall_of_walk_support hB₁ k p' hp')
  let p₂' := p₂.copy (congrArg Subtype.val hψr) (congrArg (fun z ↦ (ψ z).1) (Subtype.ext rfl))
  exact ⟨⟨p₂'⟩, mem_metricBall_iff_exists_walk.mpr ⟨walkInduceReachableLift p₂',
    by rw [walkInduceReachableLift_length, Walk.length_copy, hp₂]; exact hp'⟩⟩

private lemma approxBallIso_vePercolationComponentRaw {X : Type u} [PseudoMetricSpace X]
    {q q₀ : VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ} (hq : isZeroOneEdgeMarked q)
    (hq₀ : isZeroOneEdgeMarked q₀) {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : q.ApproxBallIso q₀ k (min ε (1 / 2))) :
    (vePercolationComponentRaw q).ApproxBallIso (vePercolationComponentRaw q₀) k ε := by
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hc o xv ye =>
    induction q₀ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₀ G₀ hc₀ o₀ xv₀ ye₀ =>
      rw [isZeroOneEdgeMarked_mk_iff] at hq hq₀
      rw [vePercolationComponentRaw_mk, vePercolationComponentRaw_mk]
      let _ := instLocallyFiniteVeOpenSubgraph G ye
      let _ := instLocallyFiniteVeOpenSubgraph G₀ ye₀
      obtain ⟨φ, hr, hv, he⟩ :=
        (VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff (lt_min hε (by norm_num))).mp h
      have he_eq (a b : G.metricBall o k) (hab : G.Adj a.1 b.1) :
          ye₀ ⟨s((φ a).1, (φ b).1), φ.map_rel_iff.mpr hab⟩ = ye ⟨s(a.1, b.1), hab⟩ :=
        (eq_of_zero_one_of_dist_lt_half (hq _) (hq₀ _)
          ((he a b hab).trans_le ((min_le_left _ 1).trans (min_le_right _ _)))).symm
      have hfwd := mem_metricBall_induce_of_iso (B₂ := veOpenSubgraph G₀ ye₀)
        (veOpenSubgraph_le G ye) φ hr
        fun a b hab ↦ ⟨φ.map_rel_iff.mpr hab.1, (he_eq a b hab.1).symm ▸ hab.2⟩
      have hbwd := mem_metricBall_induce_of_iso (B₂ := veOpenSubgraph G ye)
        (veOpenSubgraph_le G₀ ye₀) φ.symm ((RelIso.symm_apply_eq φ).mpr hr.symm)
        fun a b hab ↦ ⟨φ.symm.map_rel_iff.mpr hab.1, by
          have := (he_eq (φ.symm a) (φ.symm b) (φ.symm.map_rel_iff.mpr hab.1)).symm
          simp only [RelIso.apply_symm_apply] at this; exact this ▸ hab.2⟩
      let memG := @mem_metricBall_of_le _ _ _ (veOpenSubgraph_le G ye) o k
      let memG₀ := @mem_metricBall_of_le _ _ _ (veOpenSubgraph_le G₀ ye₀) o₀ k
      simp only [markedComponent_def]
      refine MarkedRootedGraphClass.approxBallIso_mk_iff.mpr ⟨⟨⟨
        fun u ↦ ⟨⟨(φ ⟨u.1.1, memG u⟩).1, (hfwd u).1⟩, (hfwd u).2⟩,
        fun u₀ ↦ ⟨⟨(φ.symm ⟨u₀.1.1, memG₀ u₀⟩).1, (hbwd u₀).1⟩, (hbwd u₀).2⟩,
        fun _ ↦ Subtype.ext (Subtype.ext (by simp)), fun _ ↦ Subtype.ext (Subtype.ext (by simp))⟩,
        @fun a b ↦ ⟨fun ⟨h0, hy0⟩ ↦ ⟨φ.map_rel_iff.mp h0,
          he_eq ⟨a.1.1, memG a⟩ ⟨b.1.1, memG b⟩ (φ.map_rel_iff.mp h0) ▸ hy0⟩,
        fun ⟨hG, hy⟩ ↦ ⟨φ.map_rel_iff.mpr hG,
          (he_eq ⟨a.1.1, memG a⟩ ⟨b.1.1, memG b⟩ hG).symm ▸ hy⟩⟩⟩,
        Subtype.ext (Subtype.ext (by
          change (φ ⟨o, G.self_mem_metricBall o k⟩).1 = o₀; exact congrArg Subtype.val hr)),
        fun u ↦ (le_max_left _ _).trans_lt ((hv ⟨u.1.1, memG u⟩).trans_le
          ((min_le_left _ 1).trans (min_le_left ε (1 / 2))))⟩

private lemma continuous_vePercolationComponentRaw_subtype {X : Type u} [PseudoMetricSpace X] :
    Continuous (fun q : {q : VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ //
      isZeroOneEdgeMarked q} ↦ vePercolationComponentRaw q.1) := by
  rw [Metric.continuous_iff]; intro q₀ ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let η := min (min (ε / 2) 1) (1 / 2)
  have hη : 0 < η := lt_min (lt_min (half_pos hε) zero_lt_one) (by norm_num)
  refine ⟨(2 : ℝ)⁻¹ ^ (N + 2) * min η 1, mul_pos (by positivity) (lt_min hη zero_lt_one),
    fun q hq ↦ ?_⟩
  have hdisc := (MarkedRootedGraphClass.ballDiscrepancy_lt_iff _ _ (N + 1) (min_le_right _ _)).mpr
    (approxBallIso_vePercolationComponentRaw q.2 q₀.2 (lt_min (half_pos hε) zero_lt_one)
      (VertexEdgeMarkedRootedGraphClass.approxBallIso_of_dist_lt hη hq))
  linarith [(MarkedRootedGraphClass.dist_le_of_ballDiscrepancy_le hdisc.le).trans_lt
    (add_lt_add_of_le_of_lt (min_le_left _ _)
      (hN.trans_le' (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N))))]

private noncomputable def vePercolationComponent {X : Type u}
    (q : VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ) : MarkedRootedGraphClass X := by
  classical exact if isZeroOneEdgeMarked q then vePercolationComponentRaw q
    else (MarkedRootedGraphClass.mk (⊥ : SimpleGraph Unit) connected_bot_unit ()
      fun _ ↦ q.forgetEdgeMarks.rootMark.1)

private lemma vePercolationComponent_of_mem {X : Type u}
    {q : VertexEdgeMarkedRootedGraphClass (X × ℝ) ℝ} (hq : isZeroOneEdgeMarked q) :
    vePercolationComponent q = vePercolationComponentRaw q := by classical exact ite_eq_left hq

private lemma vePercolationComponent_percolationVEGraph {V : Type*} {X : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X)
    (ξ : GraphPercolation G) :
    vePercolationComponent (percolationVEGraph G hconn o x ξ) = percolationComponent G ξ o x := by
  have hmem : isZeroOneEdgeMarked (percolationVEGraph G hconn o x ξ) := by
    rw [percolationVEGraph_def, isZeroOneEdgeMarked_mk_iff]
    exact fun e ↦ boolToReal_eq_zero_or_one (ξ.eMark e)
  rw [vePercolationComponent_of_mem hmem, percolationVEGraph_def, vePercolationComponentRaw_mk,
    percolationComponent_def]
  let _ := instLocallyFiniteVeOpenSubgraph G (fun e ↦ boolToReal (ξ.eMark e))
  exact markedComponent_eq_of_eq (veOpenSubgraph_boolToReal G ξ) _ o

private lemma measurable_ite_subtype {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {P : α → Prop} (hP : MeasurableSet {a | P a}) {f₁ : {a | P a} → β} (hf₁ : Continuous f₁)
    {f₂ : α → β} (hf₂ : Continuous f₂) {F : α → β} (h1 : ∀ a (ha : P a), F a = f₁ ⟨a, ha⟩)
    (h2 : ∀ a, ¬P a → F a = f₂ a) : Measurable F := by
  classical refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hf₁.isOpen_preimage U hU)
  rw [show F ⁻¹' U = ({a | P a} ∩ V) ∪ ({a | P a}ᶜ ∩ f₂ ⁻¹' U) by
    ext a; by_cases ha : P a
    · simp [ha, h1 a ha, show a ∈ V ↔ f₁ ⟨a, ha⟩ ∈ U from Set.ext_iff.mp hV_eq ⟨a, ha⟩]
    · simp [ha, h2 a ha]]
  exact (hP.inter hV_open.measurableSet).union
    (hP.compl.inter (hf₂.isOpen_preimage U hU).measurableSet)

private lemma measurable_vePercolationComponent {X : Type u} [PseudoMetricSpace X] :
    Measurable (@vePercolationComponent X) := by
  classical
  refine measurable_ite_subtype isClosed_isZeroOneEdgeMarked.measurableSet
    (f₁ := fun q : {q | isZeroOneEdgeMarked q} ↦ vePercolationComponentRaw q.1)
    continuous_vePercolationComponentRaw_subtype ?_ (fun _ h ↦ vePercolationComponent_of_mem h)
    (fun _ h ↦ ite_eq_right h)
  rw [Metric.continuous_iff]; intro q₀ ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp (continuous_fst.comp
    (MarkedRootedGraphClass.continuous_rootMark.comp
      VertexEdgeMarkedRootedGraphClass.continuous_forgetEdgeMarks)) q₀ ε hε
  exact ⟨δ, hδ, fun q hq ↦ (MarkedRootedGraphClass.dist_mk_le_of_forall_dist_le
    (⊥ : SimpleGraph Unit) connected_bot_unit () (fun _ ↦ q.forgetEdgeMarks.rootMark.1)
    (fun _ ↦ q₀.forgetEdgeMarks.rootMark.1) (fun _ ↦ le_rfl)).trans_lt (hball q hq)⟩

private def isBiOpenReachableIn {X : Type u} (R : ℕ)
    (b : VertexEdgeMarkedBiRootedGraphClass (X × ℝ) ℝ) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (hc : G.Connected) (o₁ o₂ : V)
    (xv : V → X × ℝ) (ye : G.edgeSet → ℝ),
    b = VertexEdgeMarkedBiRootedGraphClass.mk G hc o₁ o₂ xv ye ∧
      (veOpenSubgraph G ye).edist o₁ o₂ ≤ R

private lemma isBiOpenReachableIn_mk_iff {X : Type u} {V : Type*} (R : ℕ) (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V) (xv : V → X × ℝ) (ye : G.edgeSet → ℝ) :
    isBiOpenReachableIn R (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ xv ye) ↔
      (veOpenSubgraph G ye).edist o₁ o₂ ≤ R := by
  constructor
  · rintro ⟨_, G', hLF', _, o₁', o₂', _, ye', heq, hle⟩; let _ : G'.LocallyFinite := hLF'
    obtain ⟨φ, ho1, ho2, _, he⟩ := VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mp heq
    rw [← (veOpenSubgraphIso φ he).edist_eq o₁ o₂]
    change (veOpenSubgraph G' ye').edist (φ o₁) (φ o₂) ≤ R; rwa [ho1, ho2]
  · intro hle
    obtain ⟨S, H, hLF, hc, r₁, r₂, xv', ye', heq⟩ :=
      (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ xv ye).exists_nat_rep
    let _ : H.LocallyFinite := hLF
    obtain ⟨φ, ho1, ho2, _, he⟩ := VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mp heq
    refine ⟨S, H, hLF, hc, r₁, r₂, xv', ye', heq.symm, ?_⟩
    rw [← (veOpenSubgraphIso φ he).edist_eq r₁ r₂]
    change (veOpenSubgraph G ye).edist (φ r₁) (φ r₂) ≤ R; rwa [ho1, ho2]

private lemma measurableSet_isZeroOneAndReachable {X : Type u} [PseudoMetricSpace X] :
    MeasurableSet {b : VertexEdgeMarkedBiRootedGraphClass (X × ℝ) ℝ |
      isZeroOneEdgeMarked b.firstRoot ∧ ∃ R : ℕ, isBiOpenReachableIn R b} := by
  let S : Set (VertexEdgeMarkedBiRootedGraphClass (X × ℝ) ℝ) :=
    VertexEdgeMarkedBiRootedGraphClass.firstRoot ⁻¹' {q | isZeroOneEdgeMarked q}
  have hS : MeasurableSet S := isClosed_isZeroOneEdgeMarked.measurableSet.preimage
    VertexEdgeMarkedBiRootedGraphClass.measurable_firstRoot
  rw [show {b : VertexEdgeMarkedBiRootedGraphClass (X × ℝ) ℝ |
      isZeroOneEdgeMarked b.firstRoot ∧ ∃ R : ℕ, isBiOpenReachableIn R b} =
      ⋃ R : ℕ, S ∩ {b | isBiOpenReachableIn R b} from Set.ext fun b ↦ by simp [S, and_comm]]
  refine MeasurableSet.iUnion fun R ↦ ?_
  have hopenS : IsOpen ((Subtype.val : S → _) ⁻¹' {b | isBiOpenReachableIn R b}) := by
    rw [Metric.isOpen_iff]; rintro ⟨b, hb⟩ hmem
    induction b using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V G hc o₁ o₂ xv ye =>
      rw [Set.mem_preimage, Set.mem_ofPred_eq, isBiOpenReachableIn_mk_iff] at hmem
      simp only [S, Set.mem_preimage, VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk,
        Set.mem_ofPred_eq, isZeroOneEdgeMarked_mk_iff] at hb
      obtain ⟨p₀, hp₀⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hmem)
      refine ⟨(2 : ℝ)⁻¹ ^ (R + 2) * (1 / 2), by positivity, fun ⟨b', hb'⟩ hb'_ball ↦ ?_⟩
      induction b' using VertexEdgeMarkedBiRootedGraphClass.ind with
        | _ V' G' hc' o₁' o₂' xv' ye' =>
        rw [Metric.mem_ball, Subtype.dist_eq, ← min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          at hb'_ball
        simp only [S, Set.mem_preimage, VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk,
          Set.mem_ofPred_eq, isZeroOneEdgeMarked_mk_iff] at hb'
        obtain ⟨φ, hr1, hr2, _, he⟩ := (VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_mk_iff
          (by norm_num : (0 : ℝ) < 1 / 2)).mp
          (VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_of_dist_lt (by norm_num) hb'_ball)
        have he_eq (a b : G.biBallSet o₁ o₂ (R + 1)) (hab : G.Adj a.1 b.1) :
            ye' ⟨s((φ.symm a).1, (φ.symm b).1), φ.symm.map_rel_iff.mpr hab⟩ =
              ye ⟨s(a.1, b.1), hab⟩ := by
          have hd := he (φ.symm a) (φ.symm b) (φ.symm.map_rel_iff.mpr hab)
          simp only [RelIso.apply_symm_apply] at hd
          exact eq_of_zero_one_of_dist_lt_half (hb' _) (hb _) (hd.trans_le (min_le_left _ _))
        have hp₀_len : p₀.length ≤ R := Nat.cast_le.mp (hp₀.le.trans hmem)
        obtain ⟨p', hp'⟩ := exists_walk_of_induce_iso (H₁ := veOpenSubgraph G ye)
          (H₂ := veOpenSubgraph G' ye') φ.symm
          (fun a b hab ↦ ⟨φ.symm.map_rel_iff.mpr hab.1, (he_eq a b hab.1).symm ▸ hab.2⟩) p₀
          fun z hz ↦ mem_biBallSet_iff.mpr (Or.inl (mem_metricBall_of_walk_support
            (veOpenSubgraph_le G ye) (R + 1) p₀ (hp₀_len.trans (Nat.le_succ R)) z hz))
        rw [Set.mem_preimage, Set.mem_ofPred_eq, isBiOpenReachableIn_mk_iff]
        exact (p'.copy (congrArg Subtype.val ((RelIso.symm_apply_eq φ).mpr hr1.symm))
          (congrArg Subtype.val ((RelIso.symm_apply_eq φ).mpr hr2.symm))).edist_le.trans
          (by simpa only [Walk.length_copy, hp'] using Nat.cast_le (α := ℕ∞).mpr hp₀_len)
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopenS
  rw [show S ∩ {b | isBiOpenReachableIn R b} = S ∩ U from
    Set.ext fun b ↦ and_congr_right fun hbS ↦ (Set.ext_iff.mp hU_eq ⟨b, hbS⟩).symm]
  exact hS.inter hU_open.measurableSet

end MeasurabilityHelpers

/-! ### 3. Sampling Theorems and Angel–Hutchcroft Component-Root Uniformity -/

section SamplingAndUniformity

/-- Under `IsGraphPercolation`, `percolationComponent` is `Q`-a.e. measurable. -/
theorem aemeasurable_percolationComponent {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω} {x : ∀ ω, V ω → X}
    {ξ : ∀ ω, GraphPercolation (G ω)} (hξ : IsGraphPercolation Q V G hconn o x ξ) :
    AEMeasurable (fun ω ↦ percolationComponent (G ω) (ξ ω) (o ω) (x ω)) Q := by
  rw [show (fun ω ↦ percolationComponent (G ω) (ξ ω) (o ω) (x ω)) = vePercolationComponent ∘
      fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ ω) from
    funext fun ω ↦ (vePercolationComponent_percolationVEGraph _ _ _ _ _).symm]
  exact measurable_vePercolationComponent.comp_aemeasurable hξ.1

/-- Canonical finite-graph version of `percolationComponent`, returning `unroot` when the
component is finite and a single-vertex fallback otherwise. -/
noncomputable def finitePercolationComponent {V : Type v} {X : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (ξ : GraphPercolation G) (o : V) (x : V → X) :
    MarkedFiniteGraphClass X := by
  classical exact if hfin : (percolationComponent G ξ o x).IsFiniteGraph then
    (percolationComponent G ξ o x).unroot hfin
  else MarkedFiniteGraphClass.mk (⊥ : SimpleGraph Unit) (fun _ ↦ x o)

/-- Unfolding `finitePercolationComponent` when the component is finite. -/
theorem finitePercolationComponent_of_isFiniteGraph {V : Type v} {X : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (ξ : GraphPercolation G) (o : V) (x : V → X)
    (hfin : (percolationComponent G ξ o x).IsFiniteGraph) :
    finitePercolationComponent G ξ o x = (percolationComponent G ξ o x).unroot hfin := by
  classical exact dite_eq_left hfin

private noncomputable def unrootOrUnit {X : Type u} (q : MarkedRootedGraphClass X) :
    MarkedFiniteGraphClass X := by
  classical exact if hfin : q.IsFiniteGraph then q.unroot hfin
    else MarkedFiniteGraphClass.mk (⊥ : SimpleGraph Unit) (fun _ ↦ q.rootMark)

private lemma measurable_unrootOrUnit {X : Type u} [PseudoMetricSpace X] :
    Measurable (@unrootOrUnit X) := by
  classical
  refine measurable_ite_subtype MarkedRootedGraphClass.isOpen_isFiniteGraph.measurableSet
    (f₁ := fun q : {q : MarkedRootedGraphClass X | q.IsFiniteGraph} ↦ q.1.unroot q.2)
    MarkedRootedGraphClass.continuous_unroot ?_ (fun _ h ↦ dite_eq_left h)
    (fun _ h ↦ dite_eq_right h)
  rw [Metric.continuous_iff]; intro q₀ ε hε
  obtain ⟨δ, hδ, hb⟩ :=
    Metric.continuous_iff.mp MarkedRootedGraphClass.continuous_rootMark q₀ ε hε
  exact ⟨δ, hδ, fun q hq ↦ (MarkedFiniteGraphClass.dist_mk_le_of_forall_dist_le _
    (fun _ ↦ q.rootMark) (fun _ ↦ q₀.rootMark) fun _ ↦ le_rfl).trans_lt (hb q hq)⟩

/-- Under `IsGraphPercolation`, `finitePercolationComponent` is `Q`-a.e. measurable. -/
theorem aemeasurable_finitePercolationComponent {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω} {x : ∀ ω, V ω → X}
    {ξ : ∀ ω, GraphPercolation (G ω)} (hξ : IsGraphPercolation Q V G hconn o x ξ) :
    AEMeasurable (fun ω ↦ finitePercolationComponent (G ω) (ξ ω) (o ω) (x ω)) Q := by
  rw [show (fun ω ↦ finitePercolationComponent (G ω) (ξ ω) (o ω) (x ω)) =
      unrootOrUnit ∘ fun ω ↦ percolationComponent (G ω) (ξ ω) (o ω) (x ω) from funext fun ω ↦ by
    classical simp only [Function.comp_apply, finitePercolationComponent, unrootOrUnit]
    split_ifs <;> simp [percolationComponent_def, SimpleGraph.rootMark_markedComponent]]
  exact measurable_unrootOrUnit.comp_aemeasurable (aemeasurable_percolationComponent hξ)

/-- Under `IsFinitaryPercolation`, `finitePercolationComponent` coincides `Q`-a.e. with
`unroot` of `percolationComponent`. -/
theorem finitePercolationComponent_ae_eq_unroot {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω} {x : ∀ ω, V ω → X}
    {ξ : ∀ ω, GraphPercolation (G ω)} (hξ : IsFinitaryPercolation Q V G hconn o x ξ) :
    ∀ᵐ ω ∂Q, ∃ hfin : (percolationComponent (G ω) (ξ ω) (o ω) (x ω)).IsFiniteGraph,
      finitePercolationComponent (G ω) (ξ ω) (o ω) (x ω) =
        (percolationComponent (G ω) (ξ ω) (o ω) (x ω)).unroot hfin := by
  filter_upwards [hξ.2] with ω hfin_all
  have hfin : (percolationComponent (G ω) (ξ ω) (o ω) (x ω)).IsFiniteGraph := by
    rw [percolationComponent_def, markedComponent_def,
      MarkedRootedGraphClass.isFiniteGraph_mk_iff]; exact hfin_all (o ω)
  exact ⟨hfin, finitePercolationComponent_of_isFiniteGraph _ _ _ _ hfin⟩

/-- **Rooted Finitary Sampling (Almost Sure Convergence)**: along any monotone exhaustion of `G`,
the rooted percolation component converges `Q`-a.e. in `MarkedRootedGraphClass X` to
`(G ω, o ω, x ω)`. -/
theorem tendsto_percolationComponent_ae {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω} {x : ∀ ω, V ω → X}
    {ξ : ℕ → ∀ ω, GraphPercolation (G ω)} (hξ : IsFinitaryExhaustion Q V G hconn o x ξ) :
    ∀ᵐ ω ∂Q, Filter.Tendsto (fun n ↦ percolationComponent (G ω) (ξ n ω) (o ω) (x ω))
      Filter.atTop (nhds (MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω))) := by
  filter_upwards [hξ.2.1, hξ.2.2] with ω hmono ⟨_, he_exh⟩
  rw [MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally,
    MarkedRootedGraphClass.tendstoLocally_def]; intro k ε hε; classical
  let B := ((G ω).finite_metricBall (o ω) k).toFinset
  let E := (B ×ˢ B).filter fun p ↦ (G ω).Adj p.1 p.2
  have hex (p : E) : ∃ n : ℕ, ∃ h : (G ω).Adj p.1.1 p.1.2,
      (ξ n ω).eMark ⟨s(p.1.1, p.1.2), h⟩ = true :=
    let ⟨n, hn⟩ := he_exh ⟨s(p.1.1, p.1.2), (Finset.mem_filter.mp p.2).2⟩
    ⟨n, (Finset.mem_filter.mp p.2).2, hn⟩
  refine Filter.eventually_atTop.mpr ⟨E.attach.sup fun p ↦ (hex p).choose, fun n hn ↦ ?_⟩
  have hkeep {u v : V ω} (hu : u ∈ (G ω).metricBall (o ω) k)
      (hv : v ∈ (G ω).metricBall (o ω) k) (hadj : (G ω).Adj u v) :
      (percolationGraph (G ω) (ξ n ω)).Adj u v :=
    have hpE : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨((G ω).finite_metricBall (o ω) k).mem_toFinset.mpr hu,
       ((G ω).finite_metricBall (o ω) k).mem_toFinset.mpr hv⟩, hadj⟩
    (percolationGraph_adj _ _ _ _).mpr ⟨hadj, (hmono ((Finset.le_sup (f := fun p ↦ (hex p).choose)
      (Finset.mem_attach E ⟨(u, v), hpE⟩)).trans hn)).2 _ (hex ⟨(u, v), hpE⟩).choose_spec.2⟩
  let H := percolationGraph (G ω) (ξ n ω); have hH_le : H ≤ G ω := percolationGraph_le _ _
  have hfwd (u : (G ω).metricBall (o ω) k) : ∃ hr : H.Reachable (o ω) u.1,
      (⟨u.1, hr⟩ : {w | H.Reachable (o ω) w}) ∈
        (H.induce {w | H.Reachable (o ω) w}).metricBall ⟨o ω, Reachable.refl (o ω)⟩ k := by
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp u.2
    obtain ⟨pH, hpH⟩ := exists_walk_of_induce_iso (H₂ := H)
      (Iso.refl : (G ω).induce _ ≃g (G ω).induce _) (fun a b ↦ hkeep a.2 b.2) p
      (mem_metricBall_of_walk_support le_rfl k p hp)
    exact ⟨⟨pH.copy rfl rfl⟩, mem_metricBall_iff_exists_walk.mpr
      ⟨walkInduceReachableLift (pH.copy rfl rfl), (walkInduceReachableLift_length _).trans_le
        ((Walk.length_copy _ _ _).trans_le (hpH.trans_le hp))⟩⟩
  rw [percolationComponent_def, markedComponent_def]
  refine MarkedRootedGraphClass.approxBallIso_mk_iff.mpr ⟨⟨⟨
    fun u ↦ ⟨u.1.1, mem_metricBall_of_le hH_le u⟩, fun u ↦ ⟨⟨u.1, (hfwd u).1⟩, (hfwd u).2⟩,
    fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩, @fun a b ↦
    ⟨fun h ↦ hkeep (mem_metricBall_of_le hH_le a) (mem_metricBall_of_le hH_le b) h,
     fun h ↦ hH_le h⟩⟩, rfl, fun _ ↦ (_root_.dist_self _).trans_lt hε⟩

/-- **Rooted Finitary Sampling (Distributional Convergence)**: along any finitary exhaustion,
`percolationComponent` converges in distribution to `(G, o, x)`. -/
theorem tendsto_percolationComponent_dist {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {V : Ω → Type v}
    {G : ∀ ω, SimpleGraph (V ω)} [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected}
    {o : ∀ ω, V ω} {x : ∀ ω, V ω → X} {ξ : ℕ → ∀ ω, GraphPercolation (G ω)}
    (hξ : IsFinitaryExhaustion Q V G hconn o x ξ) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ percolationComponent (G ω) (ξ n ω) (o ω) (x ω)) Filter.atTop
      (fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) (fun _ ↦ Q) Q :=
  MeasureTheory.tendstoInDistribution_of_ae_tendsto
    (fun n ↦ aemeasurable_percolationComponent (hξ.1 n).1)
    (aemeasurable_base_of_percolation (hξ.1 0).1) (tendsto_percolationComponent_ae hξ)

/-- Unmarked specialization of `tendsto_percolationComponent_ae`. -/
theorem tendsto_rootedPercolationComponent_ae {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)} [∀ ω, (G ω).LocallyFinite]
    {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω} {ξ : ℕ → ∀ ω, GraphPercolation (G ω)}
    (hξ : IsFinitaryExhaustion Q V G hconn o (fun _ _ ↦ ()) ξ) :
    ∀ᵐ ω ∂Q, Filter.Tendsto (fun n ↦ (percolationGraph (G ω) (ξ n ω)).rootedComponent (o ω))
      Filter.atTop (nhds (CountableRootedGraphClass.mk (G ω) (hconn ω) (o ω))) := by
  filter_upwards [tendsto_percolationComponent_ae hξ] with ω hω
  simpa only [percolationComponent_def, rootedComponent_def, CountableRootedGraphClass.mk_def]
    using hω

/-- Unmarked specialization of `tendsto_percolationComponent_dist`. -/
theorem tendsto_rootedPercolationComponent_dist {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω}
    {ξ : ℕ → ∀ ω, GraphPercolation (G ω)}
    (hξ : IsFinitaryExhaustion Q V G hconn o (fun _ _ ↦ ()) ξ) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ (percolationGraph (G ω) (ξ n ω)).rootedComponent (o ω)) Filter.atTop
      (fun ω ↦ CountableRootedGraphClass.mk (G ω) (hconn ω) (o ω)) (fun _ ↦ Q) Q := by
  simpa only [percolationComponent_def, rootedComponent_def, CountableRootedGraphClass.mk_def]
    using tendsto_percolationComponent_dist hξ

private lemma nonneg_add_of_abs_le {α : Type*} {f : α → ℝ} {B : ℝ}
    (hB : ∀ a, |f a| ≤ B) (a : α) : 0 ≤ f a + B := by linarith [(abs_le.mp (hB a)).1]

private lemma unroot_eq_of_eq {X : Type u} {q₁ q₂ : MarkedRootedGraphClass X}
    (hq : q₁ = q₂) (h₁ : q₁.IsFiniteGraph) (h₂ : q₂.IsFiniteGraph) :
    q₁.unroot h₁ = q₂.unroot h₂ := by subst hq; rfl

private lemma empiricalAverage_unroot_eq {V : Type*} {X : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (ξ : GraphPercolation G) (o : V) (x : V → X)
    (hfin : (percolationComponent G ξ o x).IsFiniteGraph) (h : MarkedRootedGraphClass X → ℝ) :
    ((percolationComponent G ξ o x).unroot hfin).empiricalAverage h =
      let H := percolationGraph G ξ
      (Nat.card {u : V | H.Reachable o u} : ℝ)⁻¹ *
        ∑' v : {u : V | H.Reachable o u}, h (H.markedComponent x v.1) := by
  let H := percolationGraph G ξ
  have _ : Finite {u : V | H.Reachable o u} := by rwa [percolationComponent_def,
    markedComponent_def, MarkedRootedGraphClass.isFiniteGraph_mk_iff] at hfin
  let _ : Fintype {u : V | H.Reachable o u} := Fintype.ofFinite _
  have hfin' : (MarkedRootedGraphClass.mk (H.induce {u : V | H.Reachable o u})
      (H.connected_induce_setOf_reachable o) ⟨o, Reachable.refl o⟩
      (fun v ↦ x v.1)).IsFiniteGraph := by rwa [MarkedRootedGraphClass.isFiniteGraph_mk_iff]
  dsimp only; rw [unroot_eq_of_eq (by rw [percolationComponent_def, markedComponent_def]) hfin
    hfin', MarkedRootedGraphClass.unroot_mk, MarkedFiniteGraphClass.empiricalAverage_mk,
    Nat.card_eq_fintype_card, tsum_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun v _ ↦ congrArg h ?_)
  rw [H.markedComponent_def, markedComponent_eq_mk_of_connected (H.induce {u | H.Reachable o u})
    (H.connected_induce_setOf_reachable o) _ v, MarkedRootedGraphClass.mk_eq_iff]
  exact ⟨⟨⟨fun w ↦ ⟨w.1, v.2.symm.trans w.2⟩, fun w ↦ ⟨w.1, v.2.trans w.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩, rfl, fun _ ↦ rfl⟩

private lemma measurable_empiricalAverage_of_bounded {X : Type u} [PseudoMetricSpace X]
    {h : MarkedRootedGraphClass X → ℝ} (hh : Measurable h) {B : ℝ} (hB : ∀ q, |h q| ≤ B) :
    Measurable (MarkedFiniteGraphClass.empiricalAverage h) := by
  by_cases hX : Nonempty X
  · have hm : Measurable fun q ↦ ENNReal.ofReal (h q + B) :=
      ENNReal.continuous_ofReal.measurable.comp (hh.add measurable_const)
    rw [show MarkedFiniteGraphClass.empiricalAverage h =
        fun g ↦ (∫⁻ q, ENNReal.ofReal (h q + B) ∂g.empiricalMeasure).toReal - B from
      funext fun g ↦ by
        induction g using MarkedFiniteGraphClass.ind with | _ V G x =>
          classical
          rw [MarkedFiniteGraphClass.lintegral_empiricalMeasure G x hm, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
          simp_rw [ENNReal.toReal_ofReal (nonneg_add_of_abs_le hB _), Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
            one_mul, add_sub_cancel_right, MarkedFiniteGraphClass.empiricalAverage_mk]]
    exact (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hm).comp
      MarkedFiniteGraphClass.measurable_empiricalMeasure)).sub measurable_const
  · intro U _; convert MeasurableSet.empty; ext g
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    induction g using MarkedFiniteGraphClass.ind with | _ V _ x =>
      exact absurd ⟨x (Classical.arbitrary V)⟩ hX

private noncomputable def percolationMassKernel {X : Type u}
    (h : MarkedRootedGraphClass X → ℝ) (B : ℝ)
    (b : VertexEdgeMarkedBiRootedGraphClass (X × ℝ) ℝ) : ℝ≥0∞ := by
  classical exact
    if b ∈ {b | isZeroOneEdgeMarked b.firstRoot ∧ ∃ R : ℕ, isBiOpenReachableIn R b} ∧
        (vePercolationComponent b.firstRoot).IsFiniteGraph then
      ENNReal.ofReal ((h (vePercolationComponent b.firstRoot) + B) /
        ((unrootOrUnit (vePercolationComponent b.firstRoot)).card : ℝ))
    else 0

private lemma measurable_percolationMassKernel {X : Type u} [PseudoMetricSpace X]
    {h : MarkedRootedGraphClass X → ℝ} (hh : Measurable h) (B : ℝ) :
    Measurable (percolationMassKernel h B) := by
  classical
  have hq : Measurable fun b : VertexEdgeMarkedBiRootedGraphClass (X × ℝ) ℝ ↦
      vePercolationComponent b.firstRoot :=
    measurable_vePercolationComponent.comp VertexEdgeMarkedBiRootedGraphClass.measurable_firstRoot
  refine Measurable.ite (measurableSet_isZeroOneAndReachable.inter
    (MarkedRootedGraphClass.isOpen_isFiniteGraph.measurableSet.preimage hq)) ?_ measurable_const
  exact ENNReal.continuous_ofReal.measurable.comp (((hh.comp hq).add measurable_const).div
    (measurable_from_top.comp (MarkedFiniteGraphClass.continuous_card.measurable.comp
      (measurable_unrootOrUnit.comp hq))))

private lemma percolationMassKernel_mk_eq {V : Type*} {X : Type u}
    (h : MarkedRootedGraphClass X → ℝ) (B : ℝ) (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (u v : V) (x : V → X) (ξ : GraphPercolation G)
    (hfin : ((percolationGraph G ξ).markedComponent x u).IsFiniteGraph) :
    percolationMassKernel h B (VertexEdgeMarkedBiRootedGraphClass.mk G hconn u v
        (fun w ↦ (x w, boolToReal (ξ.vMark w))) (fun e ↦ boolToReal (ξ.eMark e))) =
      (by classical exact if (percolationGraph G ξ).Reachable u v then
        ENNReal.ofReal ((h ((percolationGraph G ξ).markedComponent x u) + B) /
          (Nat.card {w : V | (percolationGraph G ξ).Reachable u w} : ℝ)) else 0) := by
  classical
  let H := percolationGraph G ξ
  let b := VertexEdgeMarkedBiRootedGraphClass.mk G hconn u v
    (fun w ↦ (x w, boolToReal (ξ.vMark w))) (fun e ↦ boolToReal (ξ.eMark e))
  have h01 : isZeroOneEdgeMarked b.firstRoot := by
    rw [VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk, isZeroOneEdgeMarked_mk_iff]
    exact fun e ↦ boolToReal_eq_zero_or_one (ξ.eMark e)
  have hqr : vePercolationComponent b.firstRoot = H.markedComponent x u := by
    rw [VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk]
    exact vePercolationComponent_percolationVEGraph G hconn u x ξ
  have hreach : (∃ R : ℕ, isBiOpenReachableIn R b) ↔ H.Reachable u v := by
    simp_rw [b, isBiOpenReachableIn_mk_iff, veOpenSubgraph_boolToReal]
    exact ⟨fun ⟨_, hR⟩ ↦ edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hR),
      fun ⟨p⟩ ↦ ⟨p.length, H.edist_le p⟩⟩
  have _ : Finite {w : V | H.Reachable u w} := by
    rwa [markedComponent_def, MarkedRootedGraphClass.isFiniteGraph_mk_iff] at hfin
  have _ : Nonempty {w : V | H.Reachable u w} := ⟨⟨u, Reachable.refl u⟩⟩
  have hfin' : (MarkedRootedGraphClass.mk (H.induce {w : V | H.Reachable u w})
      (H.connected_induce_setOf_reachable u) ⟨u, Reachable.refl u⟩
      (fun w ↦ x w.1)).IsFiniteGraph := by rwa [MarkedRootedGraphClass.isFiniteGraph_mk_iff]
  have hcard : (unrootOrUnit (H.markedComponent x u)).card =
      Nat.card {w : V | H.Reachable u w} := by
    rw [unrootOrUnit, dite_eq_left hfin, unroot_eq_of_eq (H.markedComponent_def x u) hfin hfin',
      MarkedRootedGraphClass.unroot_mk, MarkedFiniteGraphClass.card_mk]
  by_cases hr : H.Reachable u v
  · rw [percolationMassKernel, ite_eq_left ⟨⟨h01, hreach.mpr hr⟩, by rwa [hqr]⟩,
      ite_eq_left hr, hqr, hcard]
  · rw [percolationMassKernel, ite_eq_right fun ⟨h1, _⟩ ↦ hr (hreach.mp h1.2), ite_eq_right hr]

private lemma tsum_ite_eq_sum_subtype {V : Type*} (r : V → Prop) [DecidablePred r]
    [Fintype {u | r u}] (f : V → ℝ≥0∞) :
    ∑' u, (if r u then f u else 0) = ∑ u : {u | r u}, f u.1 := by
  let S : Finset V := (Finset.univ : Finset {u | r u}).map ⟨Subtype.val, Subtype.val_injective⟩
  rw [tsum_eq_sum (s := S) fun u hu ↦ ite_eq_right (by simpa [S] using hu), Finset.sum_map]
  exact Finset.sum_congr rfl fun u _ ↦ ite_eq_left u.2

/-- **Angel–Hutchcroft Component-Root Uniformity (Bounded Measurable)**: under a finitary
percolation `ξ`, any `Q`-a.e. measurable finite-graph approximation `Gn` matching
`(percolationComponent (G ω) (ξ ω) (o ω) (x ω)).unroot` `Q`-a.e. satisfies
`∫ ω, (Gn ω).empiricalAverage h ∂Q = ∫ ω, h (percolationComponent (G ω) (ξ ω) (o ω) (x ω)) ∂Q`.
-/
theorem IsFinitaryPercolation.integral_empiricalAverage_eq_of_measurable {X : Type u}
    [PseudoMetricSpace X] {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω} {x : ∀ ω, V ω → X}
    {ξ : ∀ ω, GraphPercolation (G ω)} (hξ : IsFinitaryPercolation Q V G hconn o x ξ)
    {Gn : Ω → MarkedFiniteGraphClass X} (hGn : AEMeasurable Gn Q)
    (hunroot : ∀ᵐ ω ∂Q, ∃ hfin : (percolationComponent (G ω) (ξ ω) (o ω) (x ω)).IsFiniteGraph,
      Gn ω = (percolationComponent (G ω) (ξ ω) (o ω) (x ω)).unroot hfin)
    {h : MarkedRootedGraphClass X → ℝ} (hh : Measurable h) {B : ℝ} (hB : ∀ q, |h q| ≤ B) :
    ∫ ω, (Gn ω).empiricalAverage h ∂Q =
      ∫ ω, h (percolationComponent (G ω) (ξ ω) (o ω) (x ω)) ∂Q := by
  by_cases hΩ : Nonempty Ω
  · have hF : Measurable (percolationMassKernel h B) := measurable_percolationMassKernel hh B
    have hmtp := ((VertexEdgeMarkedRootedGraphClass.isUnimodularMeasure_def _).mp hξ.1.2).2
      (percolationMassKernel h B) hF
    have hLHS : ∫⁻ q, outgoingMass (percolationMassKernel h B) q
          ∂(Q.map fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ ω)) =
        ∫⁻ ω, ENNReal.ofReal (h (percolationComponent (G ω) (ξ ω) (o ω) (x ω)) + B) ∂Q := by
      rw [lintegral_map' (measurable_outgoingMass hF).aemeasurable hξ.1.1]
      refine lintegral_congr_ae ?_; filter_upwards [hξ.2] with ω hfin_all; classical
      let H := percolationGraph (G ω) (ξ ω); have hfinO := hfin_all (o ω)
      let _ : Fintype {u : V ω | H.Reachable (o ω) u} := Fintype.ofFinite _
      have _ : Nonempty {u : V ω | H.Reachable (o ω) u} := ⟨⟨o ω, Reachable.refl (o ω)⟩⟩
      rw [percolationVEGraph_def, outgoingMass_mk]
      simp_rw [percolationMassKernel_mk_eq h B (G ω) (hconn ω) (o ω) _ (x ω) (ξ ω) (by
          rw [markedComponent_def, MarkedRootedGraphClass.isFiniteGraph_mk_iff]; exact hfinO),
        tsum_ite_eq_sum_subtype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (@Nat.card_pos _ _ hfinO).ne'),
        percolationComponent_def]
    have hRHS : ∫⁻ q, incomingMass (percolationMassKernel h B) q
          ∂(Q.map fun ω ↦ percolationVEGraph (G ω) (hconn ω) (o ω) (x ω) (ξ ω)) =
        ∫⁻ ω, ENNReal.ofReal ((Gn ω).empiricalAverage h + B) ∂Q := by
      rw [lintegral_map' (measurable_incomingMass hF).aemeasurable hξ.1.1]
      refine lintegral_congr_ae ?_
      filter_upwards [hξ.2, hunroot] with ω hfin_all ⟨hfin, hGn_eq⟩; classical
      let H := percolationGraph (G ω) (ξ ω); have _ := hfin_all (o ω)
      let _ : Fintype {u : V ω | H.Reachable (o ω) u} := Fintype.ofFinite _
      have _ : Nonempty {u : V ω | H.Reachable (o ω) u} := ⟨⟨o ω, Reachable.refl (o ω)⟩⟩
      rw [percolationVEGraph_def, incomingMass_mk]
      have hterm (u : V ω) : percolationMassKernel h B (VertexEdgeMarkedBiRootedGraphClass.mk
            (G ω) (hconn ω) u (o ω) (fun w ↦ (x ω w, boolToReal ((ξ ω).vMark w)))
            (fun e ↦ boolToReal ((ξ ω).eMark e))) =
          if H.Reachable (o ω) u then ENNReal.ofReal ((h (H.markedComponent (x ω) u) + B) /
            (Nat.card {w : V ω | H.Reachable (o ω) w} : ℝ)) else 0 := by
        rw [percolationMassKernel_mk_eq h B (G ω) (hconn ω) u (o ω) (x ω) (ξ ω)
          (by rw [markedComponent_def, MarkedRootedGraphClass.isFiniteGraph_mk_iff]
              exact hfin_all u)]
        by_cases hr : H.Reachable (o ω) u
        · rw [ite_eq_left hr.symm, ite_eq_left hr, show {w : V ω | H.Reachable u w} =
            {w : V ω | H.Reachable (o ω) w} from Set.ext fun _ ↦ ⟨hr.trans, hr.symm.trans⟩]
        · rw [ite_eq_right (fun h' ↦ hr h'.symm), ite_eq_right hr]
      simp_rw [hterm, tsum_ite_eq_sum_subtype]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ div_nonneg (nonneg_add_of_abs_le hB _)
        (Nat.cast_nonneg _)), hGn_eq, empiricalAverage_unroot_eq (G ω) (ξ ω) (o ω) (x ω) hfin h]
      dsimp only; rw [Nat.card_eq_fintype_card, tsum_fintype, ← Finset.sum_div,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), div_eq_inv_mul]
    have hint1 : Integrable (fun ω ↦ (Gn ω).empiricalAverage h) Q := Integrable.of_bound
      ((measurable_empiricalAverage_of_bounded hh hB).comp_aemeasurable hGn).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun ω ↦
        Real.norm_eq_abs _ ▸ MarkedFiniteGraphClass.abs_empiricalAverage_le h hB (Gn ω))
    have hint2 : Integrable (fun ω ↦ h (percolationComponent (G ω) (ξ ω) (o ω) (x ω))) Q :=
      Integrable.of_bound (hh.comp_aemeasurable
        (aemeasurable_percolationComponent hξ.1)).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun _ ↦ Real.norm_eq_abs _ ▸ hB _)
    have hnn1 : ∀ᵐ ω ∂Q, 0 ≤ (Gn ω).empiricalAverage h + B := Filter.Eventually.of_forall
      (nonneg_add_of_abs_le fun ω ↦ MarkedFiniteGraphClass.abs_empiricalAverage_le h hB (Gn ω))
    have hnn2 : ∀ᵐ ω ∂Q, 0 ≤ h (percolationComponent (G ω) (ξ ω) (o ω) (x ω)) + B :=
      Filter.Eventually.of_forall fun _ ↦ nonneg_add_of_abs_le hB _
    have heq := (ofReal_integral_eq_lintegral_ofReal (hint1.add (integrable_const B)) hnn1).trans
      ((hRHS.symm.trans (hmtp.symm.trans hLHS)).trans
        (ofReal_integral_eq_lintegral_ofReal (hint2.add (integrable_const B)) hnn2).symm)
    rw [Pi.add_def, Pi.add_def, ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg_of_ae hnn1) (integral_nonneg_of_ae hnn2),
      integral_add hint1 (integrable_const B), integral_add hint2 (integrable_const B)] at heq
    exact add_right_cancel heq
  · rw [not_nonempty_iff] at hΩ; simp [MeasureTheory.integral_of_isEmpty]

/-- **Angel–Hutchcroft Component-Root Uniformity (Bounded Continuous)**: specialization to
`h : MarkedRootedGraphClass X →ᵇ ℝ`. -/
theorem IsFinitaryPercolation.integral_empiricalAverage_eq {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {V : Ω → Type v}
    {G : ∀ ω, SimpleGraph (V ω)} [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected}
    {o : ∀ ω, V ω} {x : ∀ ω, V ω → X} {ξ : ∀ ω, GraphPercolation (G ω)}
    (hξ : IsFinitaryPercolation Q V G hconn o x ξ) {Gn : Ω → MarkedFiniteGraphClass X}
    (hGn : AEMeasurable Gn Q)
    (hunroot : ∀ᵐ ω ∂Q, ∃ hfin : (percolationComponent (G ω) (ξ ω) (o ω) (x ω)).IsFiniteGraph,
      Gn ω = (percolationComponent (G ω) (ξ ω) (o ω) (x ω)).unroot hfin)
    (h : MarkedRootedGraphClass X →ᵇ ℝ) :
    ∫ ω, (Gn ω).empiricalAverage h ∂Q =
      ∫ ω, h (percolationComponent (G ω) (ξ ω) (o ω) (x ω)) ∂Q :=
  hξ.integral_empiricalAverage_eq_of_measurable hGn hunroot h.continuous.measurable
    fun q ↦ Real.norm_eq_abs (h q) ▸ h.norm_coe_le_norm q

/-- **Local Weak Finitary Sampling (Marked)**: along a finitary exhaustion `ξ`, any measurable
random finite marked graphs `Gn n` matching `(percolationComponent ...).unroot` `Q`-a.e. converge
in distribution in the local weak sense to `(G, o, x)`. -/
theorem tendstoLocalWeakDist_percolationComponent {X : Type u} [PseudoMetricSpace X] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {V : Ω → Type v}
    {G : ∀ ω, SimpleGraph (V ω)} [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected}
    {o : ∀ ω, V ω} {x : ∀ ω, V ω → X} {ξ : ℕ → ∀ ω, GraphPercolation (G ω)}
    (hξ : IsFinitaryExhaustion Q V G hconn o x ξ) {Gn : ℕ → Ω → MarkedFiniteGraphClass X}
    (hGn : ∀ n, AEMeasurable (Gn n) Q) (hunroot : ∀ n, ∀ᵐ ω ∂Q,
      ∃ hfin : (percolationComponent (G ω) (ξ n ω) (o ω) (x ω)).IsFiniteGraph,
        Gn n ω = (percolationComponent (G ω) (ξ n ω) (o ω) (x ω)).unroot hfin) :
    TendstoLocalWeakDist Q Gn Q
      (fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) := by
  rw [tendstoLocalWeakDist_def]; intro h
  simp_rw [(hξ.1 _).integral_empiricalAverage_eq (hGn _) (hunroot _) h]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖h‖)
    (fun n ↦ (h.continuous.measurable.comp_aemeasurable
      (aemeasurable_percolationComponent (hξ.1 n).1)).aestronglyMeasurable)
    (integrable_const ‖h‖) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ h.norm_coe_le_norm _)
    ((tendsto_percolationComponent_ae hξ).mono
      fun _ hω ↦ h.continuous.continuousAt.tendsto.comp hω)

/-- **Local Weak Finitary Sampling (Canonical `finitePercolationComponent`)**: the canonical
finitary component sequence converges in distribution in the local weak sense to `(G, o, x)`. -/
theorem tendstoLocalWeakDist_finitePercolationComponent {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {V : Ω → Type v}
    {G : ∀ ω, SimpleGraph (V ω)} [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected}
    {o : ∀ ω, V ω} {x : ∀ ω, V ω → X} {ξ : ℕ → ∀ ω, GraphPercolation (G ω)}
    (hξ : IsFinitaryExhaustion Q V G hconn o x ξ) :
    TendstoLocalWeakDist Q (fun n ω ↦ finitePercolationComponent (G ω) (ξ n ω) (o ω) (x ω)) Q
      (fun ω ↦ MarkedRootedGraphClass.mk (G ω) (hconn ω) (o ω) (x ω)) :=
  tendstoLocalWeakDist_percolationComponent hξ
    (fun n ↦ aemeasurable_finitePercolationComponent (hξ.1 n).1)
    (fun n ↦ finitePercolationComponent_ae_eq_unroot (hξ.1 n))

/-- **Local Weak Finitary Sampling (Unmarked)**: specialization of
`tendstoLocalWeakDist_finitePercolationComponent` to `FiniteGraphClass` and
`CountableRootedGraphClass`. -/
theorem tendstoLocalWeakDist_finiteUnmarkedPercolationComponent {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {V : Ω → Type v} {G : ∀ ω, SimpleGraph (V ω)}
    [∀ ω, (G ω).LocallyFinite] {hconn : ∀ ω, (G ω).Connected} {o : ∀ ω, V ω}
    {ξ : ℕ → ∀ ω, GraphPercolation (G ω)}
    (hξ : IsFinitaryExhaustion Q V G hconn o (fun _ _ ↦ ()) ξ) :
    TendstoLocalWeakDist Q (fun n ω ↦ finitePercolationComponent (G ω) (ξ n ω) (o ω) (fun _ ↦ ()))
      Q (fun ω ↦ CountableRootedGraphClass.mk (G ω) (hconn ω) (o ω)) := by
  simpa only [CountableRootedGraphClass.mk_def] using
    tendstoLocalWeakDist_finitePercolationComponent hξ

end SamplingAndUniformity

/-! ### 4. Concrete Positive and Negative Witnesses on `intLineGraph` -/

section IntLineWitnesses

private def intLineEdgeLeft : Sym2 ℤ → ℤ :=
  Sym2.lift ⟨fun a b ↦ min a b, fun a b ↦ min_comm a b⟩

private lemma intLineEdgeLeft_shift (k a b : ℤ) :
    intLineEdgeLeft s(a + k, b + k) = intLineEdgeLeft s(a, b) + k := min_add_add_right a b k

private def binPrefix : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, ω => binPrefix n ω + if ω n then 2 ^ n else 0

private lemma binPrefix_lt (n : ℕ) (ω : ℕ → Bool) : binPrefix n ω < 2 ^ n := by
  induction n with
  | zero => simp [binPrefix]
  | succ n ih => simp only [binPrefix, pow_succ]; cases ω n <;> simp <;> omega

private lemma binPrefix_mod_eq {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → Bool) :
    binPrefix n ω % 2 ^ m = binPrefix m ω := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Nat.mod_eq_of_lt (binPrefix_lt _ _)
    · have hmn' := Nat.le_of_lt_succ hlt
      simp only [binPrefix]; cases ω n
      · simpa using ih hmn'
      · simp only [↓reduceIte, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hmn'),
          add_zero, Nat.mod_mod]; exact ih hmn'

private lemma binPrefix_eq_set (n r : ℕ) (hr : r < 2 ^ n) :
    ∃ t : ℕ → Bool, {ω : ℕ → Bool | binPrefix n ω = r} =
      (Finset.range n : Set ℕ).pi fun i ↦ {t i} := by
  induction n generalizing r with
  | zero => obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
            exact ⟨fun _ ↦ false, by ext; simp [binPrefix]⟩
  | succ m ih =>
    have hbit (ω) : binPrefix (m + 1) ω = r ↔ (ω m = decide (2 ^ m ≤ r) ∧
        binPrefix m ω = r - if 2 ^ m ≤ r then 2 ^ m else 0) := by
      have hlt := binPrefix_lt m ω
      simp only [binPrefix]; cases ω m <;> by_cases hle : 2 ^ m ≤ r <;> simp [hle] <;> omega
    have hr' : r - (if 2 ^ m ≤ r then 2 ^ m else 0) < 2 ^ m := by
      rw [pow_succ, mul_two] at hr; by_cases hle : 2 ^ m ≤ r <;> simp [hle] <;> omega
    obtain ⟨t, ht⟩ := ih _ hr'; refine ⟨Function.update t m (decide (2 ^ m ≤ r)), ?_⟩
    ext ω; rw [Set.mem_ofPred_eq, hbit ω, Finset.coe_range, Set.mem_pi,
      show (binPrefix m ω = r - if 2 ^ m ≤ r then 2 ^ m else 0) ↔
        ∀ i < m, ω i ∈ ({t i} : Set Bool) by simpa [Set.mem_pi] using Set.ext_iff.mp ht ω]
    refine ⟨fun ⟨hm, hall⟩ i hi ↦ ?_, fun hall ↦ ⟨by simpa using hall m (Nat.lt_succ_self m),
      fun i him ↦ by simpa [Function.update_of_ne him.ne] using hall i (Nat.lt_succ_of_lt him)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
    · simpa [Function.update_of_ne him.ne] using hall i him
    · simpa using hm

private noncomputable def fairCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private lemma bernoulli_half_singleton (b : Bool) :
    ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num⟩ {b} =
      (2 : ℝ≥0∞)⁻¹ := by
  have hhalf : (↑(unitInterval.toNNReal ⟨1 / 2, by norm_num⟩) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      show (↑(⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hp : unitInterval.symm ⟨1 / 2, by norm_num⟩ = ⟨1 / 2, by norm_num⟩ :=
    Subtype.ext (by simp only [unitInterval.coe_symm_eq]; norm_num)
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by decide) rfl, hp, hhalf]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      rfl (by decide), hhalf]

private lemma measurableSet_and_fairCoinMeasure_binPrefix_eq (n r : ℕ) (hr : r < 2 ^ n) :
    MeasurableSet {ω : ℕ → Bool | binPrefix n ω = r} ∧
      fairCoinMeasure {ω : ℕ → Bool | binPrefix n ω = r} = (2 : ℝ≥0∞)⁻¹ ^ n := by
  obtain ⟨t, hset⟩ := binPrefix_eq_set n r hr; rw [hset]
  refine ⟨MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _, ?_⟩
  rw [fairCoinMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton _)]
  simp only [bernoulli_half_singleton, Finset.prod_const, Finset.card_range]

private def shiftModPow (n : ℕ) (v : ℤ) (r : ℕ) : ℕ := Int.toNat (((r : ℤ) - v) % (2 ^ n : ℤ))

private lemma shiftModPow_lt (n : ℕ) (v : ℤ) (r : ℕ) : shiftModPow n v r < 2 ^ n :=
  (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr
    (by exact_mod_cast Int.emod_lt_of_pos ((r : ℤ) - v) (by positivity : (0 : ℤ) < 2 ^ n))

private lemma shiftModPow_inv (n : ℕ) (v : ℤ) {r : ℕ} (hr : r < 2 ^ n) :
    shiftModPow n (-v) (shiftModPow n v r) = r := by
  have hm : ((shiftModPow n v r : ℕ) : ℤ) = ((r : ℤ) - v) % (2 ^ n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hmod : (((shiftModPow n v r : ℕ) : ℤ) - (-v)) % (2 ^ n : ℤ) = (r : ℤ) := by
    rw [hm, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, sub_neg_eq_add, sub_add_cancel]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
  exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))).trans hmod

private def intLineDyadicPercolation (n r : ℕ) : GraphPercolation intLineGraph where
  vMark _ := true
  eMark e := decide ((intLineEdgeLeft e.1 - (r : ℤ)) % (2 ^ n : ℤ) ≠ 0)
  consistent _ _ _ _ := rfl

private lemma measurable_binPrefix (n : ℕ) : Measurable (binPrefix n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (Measurable.ite
      ((measurableSet_singleton true).preimage (measurable_pi_apply n))
      measurable_const measurable_const)

private lemma intLineDyadicPercolation_isGraphPercolation (n : ℕ) :
    IsUnmarkedGraphPercolation fairCoinMeasure (fun _ ↦ ℤ) (fun _ ↦ intLineGraph)
      (fun _ ↦ connected_intLineGraph) (fun _ ↦ 0)
      (fun ω ↦ intLineDyadicPercolation n (binPrefix n ω)) := by
  classical
  have _ : IsProbabilityMeasure fairCoinMeasure := by rw [fairCoinMeasure]; infer_instance
  let g (r : ℕ) := percolationVEGraph intLineGraph connected_intLineGraph 0 (fun _ ↦ ())
    (intLineDyadicPercolation n r)
  have hmeas : Measurable fun ω ↦ g (binPrefix n ω) :=
    (measurable_of_countable g).comp (measurable_binPrefix n)
  refine ⟨hmeas.aemeasurable, (VertexEdgeMarkedRootedGraphClass.isUnimodularMeasure_def _).mpr
    ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance, fun F hF ↦ ?_⟩⟩
  have hlint_sum (φ : ℕ → ℝ≥0∞) : ∫⁻ ω, φ (binPrefix n ω) ∂fairCoinMeasure =
      ((2 : ℝ≥0∞)⁻¹ ^ n) * ∑ r ∈ Finset.range (2 ^ n), φ r := by
    rw [show (fun ω ↦ φ (binPrefix n ω)) = fun ω ↦ ∑ r ∈ Finset.range (2 ^ n),
        ({ω : ℕ → Bool | binPrefix n ω = r}).indicator (fun _ ↦ φ r) ω from funext fun ω ↦ by
      rw [Finset.sum_eq_single (binPrefix n ω) (fun _ _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd (Finset.mem_range.mpr (binPrefix_lt n ω)) h), Set.indicator_of_mem rfl],
      MeasureTheory.lintegral_finsetSum _ (fun r hr ↦ measurable_const.indicator
        (measurableSet_and_fairCoinMeasure_binPrefix_eq n r (Finset.mem_range.mp hr)).1),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have hm := measurableSet_and_fairCoinMeasure_binPrefix_eq n r (Finset.mem_range.mp hr)
      rw [lintegral_indicator hm.1, setLIntegral_const, hm.2, mul_comm]
  have hcomm (f : ℕ → ℤ → ℝ≥0∞) : ∑ r ∈ Finset.range (2 ^ n), ∑' v : ℤ, f r v =
      ∑' v : ℤ, ∑ r ∈ Finset.range (2 ^ n), f r v :=
    (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
  rw [lintegral_map (measurable_outgoingMass hF) hmeas,
    lintegral_map (measurable_incomingMass hF) hmeas,
    hlint_sum (fun r ↦ outgoingMass F (g r)), hlint_sum (fun r ↦ incomingMass F (g r))]
  congr 1
  simp_rw [g, percolationVEGraph_def, outgoingMass_mk, incomingMass_mk]; rw [hcomm, hcomm]
  let B (u v : ℤ) (r : ℕ) := VertexEdgeMarkedBiRootedGraphClass.mk intLineGraph
    connected_intLineGraph u v (fun w ↦ ((), boolToReal ((intLineDyadicPercolation n r).vMark w)))
    (fun e ↦ boolToReal ((intLineDyadicPercolation n r).eMark e))
  have hshift_eq (r : ℕ) (v : ℤ) : B 0 v r = B (-v) 0 (shiftModPow n v r) := by
    refine VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨intLineGraphShift (-v),
      by simp [intLineGraphShift_apply], by simp [intLineGraphShift_apply], fun _ ↦ rfl,
      fun a b _ ↦ ?_⟩
    simp only [intLineGraphShift_apply, intLineDyadicPercolation]; congr 2
    rw [show ((shiftModPow n v r : ℕ) : ℤ) = ((r : ℤ) - v) % (2 ^ n : ℤ) from
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
      intLineEdgeLeft_shift, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
      show intLineEdgeLeft s(a, b) + -v - (r - v) = intLineEdgeLeft s(a, b) - r by ring]
  have hfin_bij (v : ℤ) : ∑ r ∈ Finset.range (2 ^ n), F (B (-v) 0 (shiftModPow n v r)) =
      ∑ r ∈ Finset.range (2 ^ n), F (B (-v) 0 r) :=
    Finset.sum_bij (fun r _ ↦ shiftModPow n v r)
      (fun _ _ ↦ Finset.mem_range.mpr (shiftModPow_lt n v _))
      (fun _ hr₁ _ hr₂ h ↦ by
        simpa [shiftModPow_inv n v (Finset.mem_range.mp hr₁),
          shiftModPow_inv n v (Finset.mem_range.mp hr₂)] using congrArg (shiftModPow n (-v)) h)
      (fun r' hr' ↦ ⟨shiftModPow n (-v) r', Finset.mem_range.mpr (shiftModPow_lt n (-v) r'),
        by simpa using shiftModPow_inv n (-v) (Finset.mem_range.mp hr')⟩) (fun _ _ ↦ rfl)
  rw [tsum_congr fun v ↦ Finset.sum_congr rfl fun r _ ↦ congrArg F (hshift_eq r v),
    tsum_congr hfin_bij]
  exact (Equiv.neg ℤ).tsum_eq (fun v ↦ ∑ r ∈ Finset.range (2 ^ n), F (B v 0 r))

private lemma intLineDyadicPercolation_finitary (n r : ℕ) (u : ℤ) : Finite
    {w : ℤ | (percolationGraph intLineGraph (intLineDyadicPercolation n r)).Reachable u w} := by
  let H := percolationGraph intLineGraph (intLineDyadicPercolation n r)
  let m : ℤ := (u - r - 1) / (2 ^ n : ℤ)
  let lo : ℤ := (r : ℤ) + m * (2 ^ n : ℤ) + 1; let hi : ℤ := (r : ℤ) + (m + 1) * (2 ^ n : ℤ)
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  have hrem1 := Int.emod_nonneg (u - r - 1) hpos.ne'
  have hrem2 := Int.emod_lt_of_pos (u - r - 1) hpos
  have hdiv : (2 ^ n : ℤ) * m + (u - r - 1) % (2 ^ n : ℤ) = u - r - 1 := Int.mul_ediv_add_emod _ _
  have hcut (k : ℤ) : ¬ H.Adj ((r : ℤ) + k * (2 ^ n : ℤ)) ((r : ℤ) + k * (2 ^ n : ℤ) + 1) := by
    rintro ⟨_, he⟩; simp only [intLineDyadicPercolation, decide_eq_true_eq] at he
    rw [show intLineEdgeLeft s((r : ℤ) + k * 2 ^ n, (r : ℤ) + k * 2 ^ n + 1) =
        (r : ℤ) + k * 2 ^ n from min_eq_left (by omega),
      show (r : ℤ) + k * 2 ^ n - r = k * 2 ^ n by ring, Int.mul_emod_left] at he; exact he rfl
  refine (Set.finite_Icc lo hi).subset fun w ⟨p⟩ ↦ ?_
  suffices hwalk : ∀ a b : ℤ, lo ≤ a → a ≤ hi → H.Walk a b → lo ≤ b ∧ b ≤ hi from
    hwalk u w (by dsimp [lo]; linarith) (by dsimp [hi]; linarith) p
  intro a b ha1 ha2 q; induction q with
  | nil => exact ⟨ha1, ha2⟩
  | @cons a c _ hac _ ih =>
    have hadj : c ∈ intLineGraph.neighborSet a := percolationGraph_le _ _ hac
    rw [intLineGraph_neighborSet] at hadj; rcases hadj with rfl | rfl
    · refine ih ?_ (by omega); by_contra; obtain rfl : a = lo := by omega
      exact hcut m (by simpa [lo] using hac.symm)
    · refine ih (by omega) ?_; by_contra; obtain rfl : a = hi := by omega
      exact hcut (m + 1) (by simpa [hi] using hac)

/-- **Positive Hyperfinite Witness**: the two-way infinite integer line graph `intLineGraph`
is hyperfinite (via dyadic uniform random periodic cuts). -/
theorem exists_hyperfinite_intLineGraph :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω), IsProbabilityMeasure Q ∧
      IsHyperfiniteUnmarkedGraph Q (fun _ ↦ ℤ) (fun _ ↦ intLineGraph)
        (fun _ ↦ connected_intLineGraph) (fun _ ↦ 0) := by
  have _ : IsProbabilityMeasure fairCoinMeasure := by rw [fairCoinMeasure]; infer_instance
  refine ⟨ℕ → Bool, inferInstance, fairCoinMeasure, inferInstance,
    by rw [Measure.map_const, measure_univ, one_smul]; simpa only
      [CountableRootedGraphClass.mk_def] using isUnimodularMeasure_dirac_intLineGraph,
    fun n ω ↦ intLineDyadicPercolation n (binPrefix n ω),
    fun n ↦ ⟨intLineDyadicPercolation_isGraphPercolation n, Filter.Eventually.of_forall
      fun ω u ↦ intLineDyadicPercolation_finitary n (binPrefix n ω) u⟩,
    Filter.Eventually.of_forall fun ω m n hmn ↦ ⟨fun _ h ↦ h, fun e he ↦ ?_⟩, ?_⟩
  · simp only [intLineDyadicPercolation, decide_eq_true_eq] at he ⊢; intro hzero
    have hmod : (binPrefix n ω : ℤ) % (2 ^ m : ℤ) = (binPrefix m ω : ℤ) % (2 ^ m : ℤ) := by
      exact_mod_cast (binPrefix_mod_eq hmn ω).trans (Nat.mod_eq_of_lt (binPrefix_lt m ω)).symm
    apply he; rw [Int.sub_emod, ← hmod, ← Int.sub_emod]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 hmn)
      (Int.dvd_of_emod_eq_zero hzero))
  · have hnull_k (k : ℤ) : fairCoinMeasure {ω : ℕ → Bool |
        ∀ n : ℕ, (k - (binPrefix n ω : ℤ)) % (2 ^ n : ℤ) = 0} = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      have hlt_pow : (2 : ℝ≥0∞)⁻¹ ^ n < ε := by
        rw [← ENNReal.inv_pow]; norm_cast; exact (ENNReal.inv_le_inv.mpr
          (by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le)).trans_lt hn
      have hpos : (0 : ℤ) < 2 ^ n := by positivity
      let r := Int.toNat (k % (2 ^ n : ℤ))
      have hr : r < 2 ^ n := (Int.toNat_lt (Int.emod_nonneg _ hpos.ne')).mpr
        (by exact_mod_cast Int.emod_lt_of_pos k hpos)
      have hsub : {ω : ℕ → Bool | ∀ m : ℕ, (k - (binPrefix m ω : ℤ)) % (2 ^ m : ℤ) = 0} ⊆
          {ω : ℕ → Bool | binPrefix n ω = r} := fun ω hω ↦ by
        have hdiff : (k % (2 ^ n : ℤ) - (binPrefix n ω : ℤ)) % (2 ^ n : ℤ) = 0 := by
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]; exact hω n
        rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
        have hkr : (r : ℤ) = k % (2 ^ n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
        have h1 : (binPrefix n ω : ℤ) < 2 ^ n ∧ (0 : ℤ) ≤ binPrefix n ω :=
          ⟨by exact_mod_cast binPrefix_lt n ω, Nat.cast_nonneg _⟩
        have h2 := And.intro (Int.emod_nonneg k hpos.ne') (Int.emod_lt_of_pos k hpos)
        have hq0 : q = 0 := by
          by_contra hqne; rcases lt_or_gt_of_ne hqne with hql | hqg <;> nlinarith
        subst hq0; exact_mod_cast (show (binPrefix n ω : ℤ) = r by linarith)
      exact ((measure_mono hsub).trans_eq
        (measurableSet_and_fairCoinMeasure_binPrefix_eq n r hr).2).trans
        (by simpa using hlt_pow.le)
    rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hnull_k)
    simp only [Set.mem_ofPred_eq, not_and, not_forall, not_exists] at hω
    obtain ⟨e, he⟩ := hω (fun _ ↦ ⟨0, rfl⟩)
    exact Set.mem_iUnion.mpr ⟨intLineEdgeLeft e.1, fun n ↦ by
      simpa [intLineDyadicPercolation] using he n⟩

/-- **Unimodularity of All-Open Percolation on `intLineGraph`**: `GraphPercolation.top`
on `intLineGraph` is a valid graph percolation on `intLineGraph`. -/
theorem isGraphPercolation_top_intLineGraph :
    IsUnmarkedGraphPercolation (Measure.dirac ()) (fun _ ↦ ℤ) (fun _ ↦ intLineGraph)
      (fun _ ↦ connected_intLineGraph) (fun _ ↦ 0)
      (fun _ ↦ GraphPercolation.top intLineGraph) := by
  refine ⟨aemeasurable_const, ?_⟩; rw [Measure.map_const, measure_univ, one_smul]
  have h1 := ((MarkedRootedGraphClass.isUnimodularMeasure_iff _).mp (by simpa only
    [CountableRootedGraphClass.mk_def] using isUnimodularMeasure_dirac_intLineGraph)).mapMarks
    (fX := fun u : Unit ↦ (u, (1 : ℝ))) (fY := fun _ : Unit ↦ (1 : ℝ))
    (continuous_id.prodMk continuous_const) continuous_const
  rw [Measure.map_dirac, Measure.map_dirac] at h1; convert h1 using 2
  rw [percolationVEGraph_def, VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mk,
    VertexEdgeMarkedRootedGraphClass.mapMarks_mk]; rfl

/-- **Negative Witness (Non-Finitary Percolation)**: the all-open percolation
`GraphPercolation.top intLineGraph` is unimodular yet fails to be finitary, witnessing that
`IsFinitaryPercolation` is strictly stronger than `IsGraphPercolation`. -/
theorem not_isFinitaryPercolation_top_intLineGraph :
    ¬ IsFinitaryPercolation (Measure.dirac ()) (fun _ ↦ ℤ) (fun _ ↦ intLineGraph)
      (fun _ ↦ connected_intLineGraph) (fun _ ↦ 0) (fun _ _ ↦ ())
      (fun _ ↦ GraphPercolation.top intLineGraph) := by
  rintro ⟨_, hfin⟩; obtain ⟨_, h0⟩ := hfin.exists; have hfinZ := h0 0
  rw [percolationGraph_top, show {w : ℤ | intLineGraph.Reachable 0 w} = Set.univ from
    Set.eq_univ_iff_forall.mpr fun w ↦ connected_intLineGraph.preconnected 0 w] at hfinZ
  exact (Set.infinite_univ (α := ℤ)).not_finite hfinZ

end IntLineWitnesses

end SimpleGraph

end
