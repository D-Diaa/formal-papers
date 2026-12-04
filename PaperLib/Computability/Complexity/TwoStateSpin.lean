module

public import CslibFrontier.Computability.Complexity.Classes.FPRAS
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sym.Sym2

/-!
# Two-State Spin Systems, Holant Problems, and Approximation Complexity Carriers

This module defines canonical textbook carriers for two-state spin systems on finite undirected
multigraphs (permitting self-loops and parallel edges), Boolean Holant problems (including parity
constraints and McQuillan's windability and strict-terracedness criteria), minimum cardinality
`(s, t)`-cut counting, and rational-valued approximation/sign complexity classes (`HasRatFPTAS`,
`HasRatQPTAS`, `HasRatFPRAS`, `SignSharpPHard`) built on `Cslib.Complexity`.

All definitions and theorems in this module are proved strictly under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.Complexity.Multigraph`,
  `PaperLib.Computability.Complexity.encMultigraph`: finite undirected multigraphs allowing
  self-loops and parallel edges, with unary vertex count and binary edge list encoding.
* `PaperLib.Computability.Complexity.BoundedDegreeMultigraph`: multigraphs of maximum degree at
  most `Δ`.
* `PaperLib.Computability.Complexity.STGraph`: multigraphs with distinguished source and sink
  vertices for minimum cardinality `(s, t)`-cut counting (`minSTCutSize`, `countMinSTCut`).
* `PaperLib.Computability.Complexity.TwoStateSpin.partitionFunction`,
  `partitionFunctionPoly`, `activityVec`, `activityRatio`, `pairMatrix`: partition function,
  univariate partition polynomial, activity vector/ratio, and pair interaction matrix of a
  two-state spin system with interaction matrix `[[β, 1], [1, γ]]`.
* `PaperLib.Computability.Complexity.HasRatFPTAS`, `HasRatQPTAS`, `HasRatFPRAS`, `signOracle`,
  `SignSharpPHard`: rational-valued deterministic/randomized approximation schemes and `#P`-hardness
  of sign determination on `Cslib.Complexity`.
* `PaperLib.Computability.Complexity.Holant.Constraint`, `Holant.Instance`,
  `Holant.partitionFunction`, `Holant.evenConstraint`, `Holant.IsWindable`,
  `Holant.IsStrictlyTerraced`: Boolean Holant instances, parity constraints, windability, and
  strict terracedness.

## Main results

* `PaperLib.Computability.Complexity.TwoStateSpin.eval_partitionFunctionPoly`: evaluating the
  univariate partition polynomial at `x` recovers the uniform external-field partition function.
* `PaperLib.Computability.Complexity.TwoStateSpin.partitionFunction_swap`: swapping `β` and `γ`
  preserves the uniform partition function.
* `PaperLib.Computability.Complexity.TwoStateSpin.activityVec_sum`:
  `[Z_{G,v}]_0 + [Z_{G,v}]_1 = Z_G`.
* `PaperLib.Computability.Complexity.TwoStateSpin.pairMatrix_sum_left`: summing `pairMatrix`
  over the first spin yields `activityVec`.
* `PaperLib.Computability.Complexity.HasRatFPTAS.toQPTAS`: every FPTAS is a QPTAS.

## References

* M. Jerrum and A. Sinclair, *Polynomial-time approximation algorithms for the Ising model*,
  SIAM J. Comput. **22** (1993), no. 5, 1087–1116.
* A. Barvinok, *Combinatorics and Complexity of Partition Functions*, Algorithms and
  Combinatorics, vol. 30, Springer, 2016.
* V. Patel and G. Regts, *Deterministic polynomial-time approximation algorithms for partition
  functions and graph polynomials*, SIAM J. Comput. **46** (2017), no. 6, 1893–1919.
* C. McQuillan, *Approximating Holant problems by winding*, arXiv:1301.2880 (2013).
-/

public section

namespace PaperLib.Computability.Complexity

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM Finset

/-! ### Finite undirected multigraphs -/

/-- A finite undirected multigraph on vertex set `Fin numVertices`, permitting self-loops and
parallel edges. -/
@[ext]
structure Multigraph where
  /-- Number of vertices `|V(G)|`. -/
  numVertices : ℕ
  /-- Edge list `E(G)` as pairs of vertex indices in `0, …, numVertices - 1`. -/
  edges : List (ℕ × ℕ)
  /-- Every edge endpoint is a valid vertex index. -/
  valid : ∀ e ∈ edges, e.1 < numVertices ∧ e.2 < numVertices
  deriving DecidableEq

namespace Multigraph

/-- Canonical encoding of a `Multigraph`: vertex count in unary, edge list as binary pairs. -/
@[expose] def encMultigraph : Multigraph ↪ List Bool where
  toFun G := encPair encUnary (encList (encPair encNat encNat)) (G.numVertices, G.edges)
  inj' G₁ G₂ h := by
    have hpair := (encPair encUnary (encList (encPair encNat encNat))).injective h
    exact Multigraph.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

theorem encMultigraph_apply (G : Multigraph) :
    encMultigraph G = encPair encUnary (encList (encPair encNat encNat)) (G.numVertices, G.edges) :=
  rfl

/-- The empty multigraph with no vertices and no edges. -/
@[expose] def empty : Multigraph where
  numVertices := 0
  edges := []
  valid _ h := by cases h

instance : Inhabited Multigraph := ⟨empty⟩

/-- Degree of vertex `v` in `G` (a self-loop at `v` contributes `2`). -/
@[expose] def vertexDegree (G : Multigraph) (v : ℕ) : ℕ :=
  (G.edges.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum

theorem vertexDegree_eq_sum (G : Multigraph) (v : ℕ) :
    G.vertexDegree v =
      (G.edges.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum :=
  rfl

/-- `G` has maximum degree at most `Δ`. -/
@[expose] def maxDegreeLe (G : Multigraph) (Δ : ℕ) : Prop :=
  ∀ v < G.numVertices, G.vertexDegree v ≤ Δ

/-- The underlying `Sym2`-valued endpoint map of `G`. -/
@[expose] def toEnds (G : Multigraph) (e : Fin G.edges.length) : Sym2 (Fin G.numVertices) :=
  let h := G.valid G.edges[e] (List.getElem_mem e.isLt)
  s(⟨G.edges[e].1, h.1⟩, ⟨G.edges[e].2, h.2⟩)

/-- `G.numVertices` is at most the encoded length of `G`. -/
theorem numVertices_le_encLength (G : Multigraph) :
    G.numVertices ≤ (encMultigraph G).length := by
  have h := length_le_encPair_left encUnary (encList (encPair encNat encNat))
    (G.numVertices, G.edges)
  change G.numVertices ≤
    (encPair encUnary (encList (encPair encNat encNat)) (G.numVertices, G.edges)).length
  simpa only [encUnary_apply, List.length_replicate] using h

/-- `G.edges.length` is at most the encoded length of `G`. -/
theorem length_edges_le_encLength (G : Multigraph) :
    G.edges.length ≤ (encMultigraph G).length := by
  have h1 := length_le_length_encList (encPair encNat encNat) G.edges
  have h2 := length_le_encPair_right encUnary (encList (encPair encNat encNat))
    (G.numVertices, G.edges)
  exact h1.trans h2

/-- Projecting `numVertices` from an encoded multigraph is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_numVertices :
    ComputableInPolyTime Multigraph.numVertices encMultigraph encUnary :=
  (ComputableInPolyTime.fst encUnary (encList (encPair encNat encNat))).comp
    (ComputableInPolyTime.of_eq (f := fun G : Multigraph => (G.numVertices, G.edges)) fun _ => rfl)

/-- Projecting `edges` from an encoded multigraph is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_edges :
    ComputableInPolyTime Multigraph.edges encMultigraph (encList (encPair encNat encNat)) :=
  (ComputableInPolyTime.snd encUnary (encList (encPair encNat encNat))).comp
    (ComputableInPolyTime.of_eq (f := fun G : Multigraph => (G.numVertices, G.edges)) fun _ => rfl)

end Multigraph

/-- A finite undirected multigraph of maximum degree at most `Δ`. -/
@[ext]
structure BoundedDegreeMultigraph (Δ : ℕ) extends Multigraph where
  /-- Every vertex has degree at most `Δ`. -/
  deg_le : ∀ v < numVertices,
    (edges.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum ≤ Δ

namespace BoundedDegreeMultigraph

/-- Canonical encoding of a bounded-degree multigraph via its underlying `Multigraph`. -/
@[expose] def enc (Δ : ℕ) : BoundedDegreeMultigraph Δ ↪ List Bool where
  toFun G := Multigraph.encMultigraph G.toMultigraph
  inj' G₁ G₂ h := by
    have hM := Multigraph.encMultigraph.injective h
    cases G₁; cases G₂; cases hM; rfl

end BoundedDegreeMultigraph

/-- A finite undirected multigraph with distinguished source and sink vertices `s ≠ t`. -/
@[ext]
structure STGraph extends Multigraph where
  /-- Source vertex index. -/
  source : ℕ
  /-- Sink vertex index. -/
  sink : ℕ
  /-- The source is a valid vertex. -/
  source_lt : source < numVertices
  /-- The sink is a valid vertex. -/
  sink_lt : sink < numVertices
  /-- The source and sink are distinct. -/
  source_ne_sink : source ≠ sink
  deriving DecidableEq

namespace STGraph

/-- Canonical encoding of an `STGraph` as `(toMultigraph, (source, sink))`. -/
@[expose] def encSTGraph : STGraph ↪ List Bool where
  toFun G := encPair Multigraph.encMultigraph (encPair encNat encNat)
    (G.toMultigraph, (G.source, G.sink))
  inj' G₁ G₂ h := by
    have hp := (encPair Multigraph.encMultigraph (encPair encNat encNat)).injective h
    have hM := congrArg Prod.fst hp
    have hst := congrArg Prod.snd hp
    have hs := congrArg Prod.fst hst
    have ht := congrArg Prod.snd hst
    cases G₁; cases G₂; cases hM; cases hs; cases ht; rfl

/-- Extend a spin assignment on `Fin n` to `ℕ` by defaulting to `false` out of range. -/
@[expose] def extendSpin {n : ℕ} (σ : Fin n → Bool) (v : ℕ) : Bool :=
  if h : v < n then σ ⟨v, h⟩ else false

@[simp]
theorem extendSpin_of_lt {n : ℕ} (σ : Fin n → Bool) {v : ℕ} (h : v < n) :
    extendSpin σ v = σ ⟨v, h⟩ := by
  simp only [extendSpin, h, ↓reduceDIte]

@[simp]
theorem extendSpin_of_ge {n : ℕ} (σ : Fin n → Bool) {v : ℕ} (h : n ≤ v) :
    extendSpin σ v = false := by
  simp only [extendSpin, not_lt.mpr h, ↓reduceDIte]

theorem extendSpin_eq_dite {n : ℕ} (σ : Fin n → Bool) (v : ℕ) :
    extendSpin σ v = if h : v < n then σ ⟨v, h⟩ else false :=
  rfl

/-- Whether `σ` is an `(s, t)`-cut configuration (`σ(s) = false`, `σ(t) = true`). -/
@[expose] def IsSTCut (G : STGraph) (σ : Fin G.numVertices → Bool) : Prop :=
  σ ⟨G.source, G.source_lt⟩ = false ∧ σ ⟨G.sink, G.sink_lt⟩ = true

instance instDecidablePredIsSTCut (G : STGraph) : DecidablePred G.IsSTCut := fun σ =>
  inferInstanceAs (Decidable (σ ⟨G.source, G.source_lt⟩ = false ∧ σ ⟨G.sink, G.sink_lt⟩ = true))

/-- Number of edges cut by spin configuration `σ` in `G`. -/
@[expose] def cutSize (G : Multigraph) (σ : Fin G.numVertices → Bool) : ℕ :=
  (G.edges.filter fun e => extendSpin σ e.1 != extendSpin σ e.2).length

theorem cutSize_eq_length (G : Multigraph) (σ : Fin G.numVertices → Bool) :
    cutSize G σ = (G.edges.filter fun e => extendSpin σ e.1 != extendSpin σ e.2).length :=
  rfl

/-- There always exists at least one `(s, t)`-cut (pin `t` to `true`, all others to `false`). -/
theorem exists_isSTCut (G : STGraph) : ∃ σ : Fin G.numVertices → Bool, G.IsSTCut σ := by
  refine ⟨fun v => decide (v.1 = G.sink), ?_, ?_⟩
  · simp [G.source_ne_sink]
  · simp

/-- Minimum cardinality of an `(s, t)`-cut in `G`. -/
@[expose] noncomputable def minSTCutSize (G : STGraph) : ℕ :=
  sInf {k | ∃ σ : Fin G.numVertices → Bool, G.IsSTCut σ ∧ cutSize G.toMultigraph σ = k}

/-- Number of minimum-cardinality `(s, t)`-cuts in `G`. -/
@[expose] noncomputable def countMinSTCut (G : STGraph) : ℕ :=
  (Finset.univ.filter fun σ : Fin G.numVertices → Bool =>
    G.IsSTCut σ ∧ cutSize G.toMultigraph σ = minSTCutSize G).card

theorem countMinSTCut_eq_card (G : STGraph) :
    countMinSTCut G = (Finset.univ.filter fun σ : Fin G.numVertices → Bool =>
      G.IsSTCut σ ∧ cutSize G.toMultigraph σ = minSTCutSize G).card :=
  rfl

theorem minSTCutSize_le (G : STGraph) {σ : Fin G.numVertices → Bool} (hσ : G.IsSTCut σ) :
    minSTCutSize G ≤ cutSize G.toMultigraph σ :=
  Nat.sInf_le ⟨σ, hσ, rfl⟩

theorem exists_minSTCut (G : STGraph) :
    ∃ σ : Fin G.numVertices → Bool, G.IsSTCut σ ∧ cutSize G.toMultigraph σ = minSTCutSize G := by
  obtain ⟨σ, hσ⟩ := G.exists_isSTCut
  have hne : {k | ∃ τ : Fin G.numVertices →
    Bool, G.IsSTCut τ ∧ cutSize G.toMultigraph τ = k}.Nonempty :=
    ⟨_, σ, hσ, rfl⟩
  exact Nat.sInf_mem hne

theorem countMinSTCut_pos (G : STGraph) : 0 < countMinSTCut G := by
  obtain ⟨σ, hσ, hmin⟩ := G.exists_minSTCut
  exact Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ, hmin⟩⟩

end STGraph

/-! ### Two-state spin system partition functions -/

namespace TwoStateSpin

/-- Symmetric `2 × 2` interaction matrix entry `A_{a, b}` for `[[β, 1], [1, γ]]`. -/
@[expose] def edgeWeight {R : Type*} [One R] (β γ : R) : Bool → Bool → R
  | false, false => β
  | true, true => γ
  | _, _ => 1

@[simp]
theorem edgeWeight_false_false {R : Type*} [One R] (β γ : R) :
    edgeWeight β γ false false = β := rfl

@[simp]
theorem edgeWeight_false_true {R : Type*} [One R] (β γ : R) :
    edgeWeight β γ false true = 1 := rfl

@[simp]
theorem edgeWeight_true_false {R : Type*} [One R] (β γ : R) :
    edgeWeight β γ true false = 1 := rfl

@[simp]
theorem edgeWeight_true_true {R : Type*} [One R] (β γ : R) :
    edgeWeight β γ true true = γ := rfl

theorem edgeWeight_comm {R : Type*} [One R] (β γ : R) (a b : Bool) :
    edgeWeight β γ a b = edgeWeight β γ b a := by
  cases a <;> cases b <;> rfl

theorem edgeWeight_not {R : Type*} [One R] (β γ : R) (a b : Bool) :
    edgeWeight β γ (!a) (!b) = edgeWeight γ β a b := by
  cases a <;> cases b <;> rfl

/-- Product of edge interaction weights along `G.edges` under spin configuration `σ`. -/
@[expose] def edgeProd {R : Type*} [CommMonoid R] (G : Multigraph) (β γ : R)
    (σ : Fin G.numVertices → Bool) : R :=
  (G.edges.map fun e => edgeWeight β γ (STGraph.extendSpin σ e.1) (STGraph.extendSpin σ e.2)).prod

/-- Configuration weight `∏_{e ∈ E} A_{σ(u),σ(v)} · ∏_{v ∈ V} λ_v^{σ(v)}`. -/
@[expose] def configWeight {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R)
    (lam : Fin G.numVertices → R) (σ : Fin G.numVertices → Bool) : R :=
  edgeProd G β γ σ * ∏ v : Fin G.numVertices, if σ v then lam v else 1

/-- Partition function `Z_G(λ)` of the two-state spin system `[[β, 1], [1, γ]]` with external
fields `λ : Fin G.numVertices → R`. -/
@[expose] def partitionFunction {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R)
    (lam : Fin G.numVertices → R) : R :=
  ∑ σ : Fin G.numVertices → Bool, configWeight G β γ lam σ

/-- Uniform partition function `Z_G = Z_G(1)`. -/
@[expose] def partitionFunctionUnif {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R) : R :=
  partitionFunction G β γ (fun _ => 1)

theorem partitionFunctionUnif_eq {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R) :
    partitionFunctionUnif G β γ = partitionFunction G β γ (fun _ => 1) :=
  rfl

/-- Partition function `Z_G(x)` with constant external field `x` at every vertex. -/
@[expose] def partitionFunctionConst {R : Type*} [CommSemiring R] (G : Multigraph) (β γ x : R) :
    R :=
  partitionFunction G β γ (fun _ => x)

/-- Univariate partition polynomial `Z_G(X) ∈ R[X]`. -/
@[expose] noncomputable def partitionFunctionPoly {R : Type*} [CommSemiring R] (G : Multigraph)
    (β γ : R) : Polynomial R :=
  ∑ σ : Fin G.numVertices → Bool,
    Polynomial.C (edgeProd G β γ σ) *
      Polynomial.X ^ (Finset.univ.filter fun v : Fin G.numVertices => σ v = true).card

/-- Activity vector coordinate `[Z_{G,v}(λ)]_b` for `b ∈ {false, true}`. -/
@[expose] def activityVec {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R)
    (lam : Fin G.numVertices → R) (v : Fin G.numVertices) (b : Bool) : R :=
  ∑ σ : Fin G.numVertices → Bool, if σ v = b then configWeight G β γ lam σ else 0

/-- Activity ratio `R_{G,v}(λ) = [Z_{G,v}(λ)]_1 / [Z_{G,v}(λ)]_0`. -/
@[expose] def activityRatio {R : Type*} [Field R] (G : Multigraph) (β γ : R)
    (lam : Fin G.numVertices → R) (v : Fin G.numVertices) : R :=
  activityVec G β γ lam v true / activityVec G β γ lam v false

/-- Pair interaction matrix entry `[Z_{G,u,v}(λ)]_{a, b}`. -/
@[expose] def pairMatrix {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R)
    (lam : Fin G.numVertices → R) (u v : Fin G.numVertices) (a b : Bool) : R :=
  ∑ σ : Fin G.numVertices → Bool, if σ u = a ∧ σ v = b then configWeight G β γ lam σ else 0

theorem map_edgeProd {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (G : Multigraph) (β γ : R) (σ : Fin G.numVertices → Bool) :
    f (edgeProd G β γ σ) = edgeProd G (f β) (f γ) σ := by
  simp only [edgeProd, map_list_prod, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  cases STGraph.extendSpin σ e.1 <;> cases STGraph.extendSpin σ e.2 <;> simp [edgeWeight]

theorem map_configWeight {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (G : Multigraph) (β γ : R) (lam : Fin G.numVertices → R) (σ : Fin G.numVertices → Bool) :
    f (configWeight G β γ lam σ) = configWeight G (f β) (f γ) (fun v => f (lam v)) σ := by
  simp only [configWeight, map_mul, map_edgeProd, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  cases σ v <;> simp

theorem map_partitionFunction {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (G : Multigraph) (β γ : R) (lam : Fin G.numVertices → R) :
    f (partitionFunction G β γ lam) = partitionFunction G (f β) (f γ) (fun v => f (lam v)) := by
  simp only [partitionFunction, map_sum, map_configWeight]

theorem eval_partitionFunctionPoly {R : Type*} [CommSemiring R] (G : Multigraph) (β γ x : R) :
    (partitionFunctionPoly G β γ).eval x = partitionFunctionConst G β γ x := by
  simp only [partitionFunctionPoly, partitionFunctionConst, partitionFunction, configWeight]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

theorem partitionFunction_swap {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R) :
    partitionFunctionUnif G β γ = partitionFunctionUnif G γ β := by
  unfold partitionFunctionUnif partitionFunction configWeight
  let eNot : Bool ≃ Bool := ⟨fun b => !b, fun b => !b, Bool.not_not, Bool.not_not⟩
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => eNot) _ _ fun σ => ?_
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one]
  simp only [edgeProd]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hvalid := G.valid e he
  simp only [STGraph.extendSpin, hvalid.1, hvalid.2, ↓reduceDIte, Equiv.piCongrRight_apply,
    Pi.map_apply, eNot, Equiv.coe_fn_mk, edgeWeight_not]

theorem activityVec_sum {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R)
    (lam : Fin G.numVertices → R) (v : Fin G.numVertices) :
    activityVec G β γ lam v false + activityVec G β γ lam v true =
      partitionFunction G β γ lam := by
  simp only [activityVec, partitionFunction, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  cases σ v <;> simp

theorem pairMatrix_sum_left {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R)
    (lam : Fin G.numVertices → R) (u v : Fin G.numVertices) (b : Bool) :
    pairMatrix G β γ lam u v false b + pairMatrix G β γ lam u v true b =
      activityVec G β γ lam v b := by
  simp only [pairMatrix, activityVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  cases σ u <;> cases σ v <;> cases b <;> simp

theorem pairMatrix_sum_right {R : Type*} [CommSemiring R] (G : Multigraph) (β γ : R)
    (lam : Fin G.numVertices → R) (u v : Fin G.numVertices) (a : Bool) :
    pairMatrix G β γ lam u v a false + pairMatrix G β γ lam u v a true =
      activityVec G β γ lam u a := by
  simp only [pairMatrix, activityVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  cases σ u <;> cases σ v <;> cases a <;> simp

end TwoStateSpin

/-! ### Rational approximation schemes and sign `#P`-hardness -/

/-- A rational-valued function `f : α → ℚ` admits an FPTAS (fully polynomial-time approximation
scheme) with respect to `enc` if a deterministic polynomial-time algorithm on `(x, p)` (`p` in
unary) outputs a rational estimate within relative error `1 / p` of `f x` for every `p > 0`. -/
@[expose] def HasRatFPTAS {α : Type} (enc : α ↪ List Bool) (f : α → ℚ) : Prop :=
  ∃ solve : α × ℕ → ℚ,
    ComputableInPolyTime solve (encPair enc encUnary) encRat ∧
      ∀ x p, 0 < p →
        |((solve (x, p) : ℚ) : ℝ) - (f x : ℝ)| ≤ |(f x : ℝ)| / (p : ℝ)

/-- A rational-valued function `f : α → ℚ` admits a QPTAS (quasi-polynomial-time approximation
scheme) with respect to `enc` if a deterministic algorithm on `(x, p)` (`p` in unary) runs in
quasi-polynomial time `c * (n + 2) ^ (c * (log₂ (n + 2)) ^ d + 1)` and outputs a rational estimate
within relative error `1 / p` of `f x` for every `p > 0`. -/
@[expose] def HasRatQPTAS {α : Type} (enc : α ↪ List Bool) (f : α → ℚ) : Prop :=
  ∃ solve : α × ℕ → ℚ, ∃ c d : ℕ, ∃ s : ℕ → ℕ,
    ComputableInTimeAndSpace solve (encPair enc encUnary) encRat
      (fun y =>
        let n := (encPair enc encUnary y).length
        c * (n + 2) ^ (c * (Nat.clog 2 (n + 2)) ^ d + 1))
      (fun y => s (encPair enc encUnary y).length) ∧
      ∀ x p, 0 < p →
        |((solve (x, p) : ℚ) : ℝ) - (f x : ℝ)| ≤ |(f x : ℝ)| / (p : ℝ)

/-- Every FPTAS is a QPTAS. -/
theorem HasRatFPTAS.toQPTAS {α : Type} {enc : α ↪ List Bool} {f : α → ℚ}
    (h : HasRatFPTAS enc f) : HasRatQPTAS enc f := by
  obtain ⟨solve, ⟨t, s, ht, -, hts⟩, happrox⟩ := h
  obtain ⟨c, d, htd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  let C : ℕ := max c 1 + max d 1
  refine ⟨solve, C, 0, s, hts.mono (fun y => ?_) (fun _ => le_rfl), happrox⟩
  set n := (encPair enc encUnary y).length
  have h1 := htd n
  have hbase : n + 1 ≤ n + 2 := by omega
  have hexp : d ≤ C * (Nat.clog 2 (n + 2)) ^ 0 + 1 := by
    simp only [pow_zero, mul_one, C]
    omega
  have hc : c ≤ C := by dsimp [C]; omega
  calc t n ≤ c * (n + 1) ^ d := h1
    _ ≤ C * (n + 2) ^ (C * (Nat.clog 2 (n + 2)) ^ 0 + 1) :=
      Nat.mul_le_mul hc ((Nat.pow_le_pow_left hbase d).trans
        (Nat.pow_le_pow_right (by omega) hexp))

/-- A rational-valued function `f : α → ℚ` admits an FPRAS (fully polynomial randomized
approximation scheme) with respect to `enc` if a strict PPT program on `(x, p, t)` (`p, t` in
unary) outputs a rational estimate within relative error `1 / p` of `f x` with probability at
least `1 - 2 ^ (-t)` for every `p > 0`. -/
@[expose] def HasRatFPRAS {α : Type} (enc : α ↪ List Bool) (f : α → ℚ) : Prop :=
  ∃ A : α → ℕ → ℕ → Cslib.ProbComp ℚ,
    IsPPTOn (encPair enc (encPair encUnary encUnary)) encRat
      (Function.uncurry fun x => Function.uncurry (A x)) ∧
      ∀ x p t, 0 < p →
        1 - (1 / 2 : ℝ) ^ t ≤
          ((Cslib.ProbComp.eval (A x p t)).toOuterMeasure
            {q | |((q : ℚ) : ℝ) - (f x : ℝ)| ≤ |(f x : ℝ)| / (p : ℝ)}).toReal

/-- Encoded 3-valued sign oracle language for `f : α → ℚ`: `(x, true)` iff `f x > 0`,
`(x, false)` iff `f x < 0`. -/
@[expose] def signOracle {α : Type} (enc : α ↪ List Bool) (f : α → ℚ) : Set (List Bool) :=
  encPair enc encBool '' {xb : α × Bool | if xb.2 then (0 : ℚ) < f xb.1 else f xb.1 < 0}

theorem mem_signOracle_iff {α : Type} (enc : α ↪ List Bool) (f : α → ℚ) (x : α) (b : Bool) :
    encPair enc encBool (x, b) ∈ signOracle enc f ↔
      if b then (0 : ℚ) < f x else f x < 0 := by
  simp only [signOracle, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x', b'⟩, h, hEq⟩
    have hp := (encPair enc encBool).injective hEq
    cases congrArg Prod.fst hp; cases congrArg Prod.snd hp; exact h
  · intro h; exact ⟨(x, b), h, rfl⟩

/-- Determining the sign of `f : α → ℚ` is `#P`-hard (under polynomial-time Turing reductions)
if every counting function in `#P` is computable in polynomial time relative to
`signOracle enc f`. -/
@[expose] def SignSharpPHard {α : Type} (enc : α ↪ List Bool) (f : α → ℚ) : Prop :=
  ∀ ⦃γ : Type⦄ (encγ : γ ↪ List Bool) (h : γ → ℕ),
    h ∈ SharpP encγ → ComputableInPolyTimeWithOracle (signOracle enc f) h encγ encNat

/-! ### Boolean Holant problems, windability, and strict terracedness -/

namespace Holant

/-- A Boolean constraint function of arity `k`. -/
abbrev ConstraintFn (k : ℕ) : Type := (Fin k → Bool) → ℚ

/-- A finite class of Boolean constraint functions (represented as a family indexed by `Fin r`). -/
structure FiniteFamily where
  /-- Number of constraint functions in the family. -/
  size : ℕ
  /-- Arity of the `i`-th constraint function. -/
  arity : Fin size → ℕ
  /-- The `i`-th constraint function. -/
  fn : (i : Fin size) → ConstraintFn (arity i)

/-- A Boolean Holant instance over a finite family `F` (optionally augmented with parity
constraints `Even_k` when `allowEven = true`). -/
structure Instance (F : FiniteFamily) (allowEven : Bool) where
  /-- Number of edge variables. -/
  numEdges : ℕ
  /-- Each vertex specifies `(constraintId, incidentEdges)`. With `allowEven = true`,
  `constraintId = F.size` selects the parity constraint `Even` of arity `incidentEdges.length`;
  otherwise `constraintId < F.size` selects `F.fn`. -/
  vertices : List (ℕ × List ℕ)
  /-- Every incident edge index is `< numEdges`. -/
  edges_valid : ∀ v ∈ vertices, ∀ e ∈ v.2, e < numEdges
  /-- Every constraint id and arity matches `F` (or `Even` when `allowEven = true`). -/
  constraints_valid : ∀ v ∈ vertices,
    (∃ h : v.1 < F.size, v.2.length = F.arity ⟨v.1, h⟩) ∨
      (allowEven = true ∧ v.1 = F.size ∧ 1 ≤ v.2.length)
  /-- Every edge variable appears with total incidence degree `2` across all vertex half-edges
  (so the incidence structure is a graph, permitting parallel edges and self-loops). -/
  edge_deg_two : ∀ e < numEdges, (vertices.flatMap Prod.snd).count e = 2

/-- Canonical encoding of a Holant instance. -/
@[expose] def encInstance (F : FiniteFamily) (allowEven : Bool)
  : Instance F allowEven ↪ List Bool where
  toFun I := encPair encUnary (encList (encPair encNat (encList encNat))) (I.numEdges, I.vertices)
  inj' I₁ I₂ h := by
    have hp := (encPair encUnary (encList (encPair encNat (encList encNat)))).injective h
    cases I₁; cases I₂
    simp only at hp
    cases congrArg Prod.fst hp
    cases congrArg Prod.snd hp
    rfl

/-- Parity constraint `Even_k`: `1` if the number of `true` inputs is even, `0` otherwise. -/
@[expose] def evenConstraint (k : ℕ) (x : Fin k → Bool) : ℚ :=
  if Even (Finset.univ.filter fun i : Fin k => x i = true).card then 1 else 0

theorem evenConstraint_apply (k : ℕ) (x : Fin k → Bool) :
    evenConstraint k x =
      if Even (Finset.univ.filter fun i : Fin k => x i = true).card then 1 else 0 :=
  rfl

theorem evenConstraint_nonneg (k : ℕ) (x : Fin k → Bool) : 0 ≤ evenConstraint k x := by
  unfold evenConstraint; split_ifs <;> norm_num

/-- Evaluate a single vertex constraint of a Holant instance under edge assignment `σ`. -/
@[expose] def evalVertex {F : FiniteFamily} {allowEven : Bool} (I : Instance F allowEven)
    (σ : Fin I.numEdges → Bool) (v : ℕ × List ℕ) (_hv : v ∈ I.vertices) : ℚ :=
  let x : Fin v.2.length → Bool := fun i => STGraph.extendSpin σ v.2[i]
  if h : v.1 < F.size then
    if har : v.2.length = F.arity ⟨v.1, h⟩ then
      F.fn ⟨v.1, h⟩ (fun j => x (Fin.cast har.symm j))
    else 0
  else if allowEven then evenConstraint v.2.length x else 0

theorem evalVertex_eq {F : FiniteFamily} {allowEven : Bool} (I : Instance F allowEven)
    (σ : Fin I.numEdges → Bool) (v : ℕ × List ℕ) (hv : v ∈ I.vertices) :
    evalVertex I σ v hv =
      let x : Fin v.2.length → Bool := fun i => STGraph.extendSpin σ v.2[i]
      if h : v.1 < F.size then
        if har : v.2.length = F.arity ⟨v.1, h⟩ then
          F.fn ⟨v.1, h⟩ (fun j => x (Fin.cast har.symm j))
        else 0
      else if allowEven then evenConstraint v.2.length x else 0 :=
  rfl

/-- Partition function `∑_{σ ∈ {0,1}^E} ∏_{v ∈ V} F_v(σ|_{J_v})` of a Holant instance. -/
@[expose] def partitionFunction {F : FiniteFamily} {allowEven : Bool} (I : Instance F allowEven)
  : ℚ :=
  ∑ σ : Fin I.numEdges → Bool,
    (I.vertices.attach.map fun ⟨v, hv⟩ => evalVertex I σ v hv).prod

theorem partitionFunction_eq_sum {F : FiniteFamily} {allowEven : Bool}
    (I : Instance F allowEven) :
    partitionFunction I =
      ∑ σ : Fin I.numEdges → Bool,
        (I.vertices.attach.map fun ⟨v, hv⟩ => evalVertex I σ v hv).prod :=
  rfl

/-- Bitwise XOR of two Boolean configurations. -/
@[expose] def configXor {J : Type*} (x y : J → Bool) : J → Bool :=
  fun i => xor (x i) (y i)

theorem configXor_apply {J : Type*} (x y : J → Bool) (i : J) :
    configXor x y i = xor (x i) (y i) :=
  rfl

/-- Flipping the coordinates of `x` belonging to a `Finset S`. -/
@[expose] def configFlip {J : Type*} [DecidableEq J] (x : J → Bool) (S : Finset J) : J → Bool :=
  fun i => if i ∈ S then !x i else x i

theorem configFlip_apply {J : Type*} [DecidableEq J] (x : J → Bool) (S : Finset J) (i : J) :
    configFlip x S i = if i ∈ S then !x i else x i :=
  rfl

@[simp]
theorem configFlip_mem {J : Type*} [DecidableEq J] (x : J → Bool) {S : Finset J} {i : J}
    (h : i ∈ S) : configFlip x S i = !x i := by
  simp only [configFlip, h, ↓reduceIte]

@[simp]
theorem configFlip_notMem {J : Type*} [DecidableEq J] (x : J → Bool) {S : Finset J} {i : J}
    (h : i ∉ S) : configFlip x S i = x i := by
  simp only [configFlip, h, ↓reduceIte]

/-- A partition `M` of the `1`-entries of `z : J → Bool` into pairs and at most one singleton
(McQuillan's `M_z`). -/
@[expose] def IsWindPartition {J : Type*} [Fintype J] [DecidableEq J] (z : J → Bool)
    (M : Finset (Finset J)) : Prop :=
  (∀ S ∈ M, S.card = 1 ∨ S.card = 2) ∧
    (M.filter fun S => S.card = 1).card ≤ 1 ∧
    (M : Set (Finset J)).PairwiseDisjoint id ∧
    M.biUnion id = Finset.univ.filter fun i => z i = true

instance instDecidableIsWindPartition {J : Type*} [Fintype J] [DecidableEq J] (z : J → Bool)
    (M : Finset (Finset J)) : Decidable (IsWindPartition z M) := by
  have hiff : (M : Set (Finset J)).PairwiseDisjoint id ↔
      ∀ S ∈ M, ∀ T ∈ M, S ≠ T → Disjoint S T := by
    simp [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]
  exact decidable_of_iff
    ((∀ S ∈ M, S.card = 1 ∨ S.card = 2) ∧ (M.filter fun S => S.card = 1).card ≤ 1 ∧
      (∀ S ∈ M, ∀ T ∈ M, S ≠ T → Disjoint S T) ∧
      M.biUnion id = Finset.univ.filter fun i => z i = true)
    (by simp [IsWindPartition, hiff])

/-- McQuillan's windability predicate (McQuillan 2013, Definition 2). -/
@[expose] def IsWindable {J : Type*} [Fintype J] [DecidableEq J] (F : (J → Bool) → ℚ) : Prop :=
  (∀ x, 0 ≤ F x) ∧
    ∃ B : (J → Bool) → (J → Bool) → Finset (Finset J) → ℚ,
      (∀ x y M, 0 ≤ B x y M) ∧
      (∀ x y, F x * F y =
        ∑ M ∈ Finset.univ.filter (IsWindPartition (configXor x y)), B x y M) ∧
      (∀ x y M, IsWindPartition (configXor x y) M →
        ∀ S ∈ M, B x y M = B (configFlip x S) (configFlip y S) M)

/-- McQuillan's strict terracedness predicate (McQuillan 2013). -/
@[expose] def IsStrictlyTerraced {J : Type*} [DecidableEq J] (F : (J → Bool) → ℚ) : Prop :=
  (∀ x, 0 ≤ F x) ∧
    ∀ x : J → Bool, F x = 0 → ∀ i j : J,
      F (configFlip x {i}) = F (configFlip x {j})

end Holant

end PaperLib.Computability.Complexity
